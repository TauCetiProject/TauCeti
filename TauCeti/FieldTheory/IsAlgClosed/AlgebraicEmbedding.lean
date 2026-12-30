/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.GroupAction.AlgHom
import Mathlib.Algebra.Algebra.Hom.Rat
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.FieldTheory.Normal.Closure
import TauCeti.FieldTheory.Normal.Embeddings

/-!
# Extending embeddings of algebraic subfields to automorphisms

Let `Ω` be an algebraically closed field over `F` and `K` an intermediate field of `Ω / F`,
algebraic over `F`. Every `F`-embedding `φ : K → Ω` extends to an `F`-automorphism of `Ω`. The
embedding takes values in the relative algebraic closure `A` of `F` in `Ω`, which is normal
over `F`, so an automorphism of `A` carries the inclusion `K ⊆ A` to it
(`AlgEquiv.isPretransitiveAlgHom`), and an automorphism of `A` extends to `Ω`
(`AlgEquiv.exists_algEquiv_apply_algebraMap`). For `Ω = ℂ`, every complex embedding of a subfield
of `ℂ` of finite degree over `ℚ` is the restriction of an automorphism of `ℂ`.

## Main results

* `IntermediateField.exists_algEquiv_apply_eq_of_isAlgebraic`: an `F`-embedding into `Ω` of an
  algebraic intermediate field of `Ω / F` extends to an `F`-automorphism of `Ω`.
* `IntermediateField.exists_ringEquiv_apply_eq_of_isAlgebraic`: the same for ring
  homomorphisms of algebraic subfields of a field of characteristic zero, over `ℚ`.
* `IntermediateField.normal_iff_forall_map_le_of_isAlgebraic`: an algebraic intermediate field of
  `Ω / F` is normal over `F` iff every `F`-automorphism of `Ω` maps it into itself.
* `AlgHom.exists_algEquiv_comp_eq_of_isAlgebraic`: any two `F`-embeddings into `Ω` of an algebraic
  extension of `F` differ by an `F`-automorphism of `Ω`
  (`AlgEquiv.isPretransitiveAlgHom_of_isAlgClosed` as an instance), and
  `RingHom.exists_ringEquiv_comp_eq_of_isAlgebraic` is the same over `ℚ` for ring homomorphisms. For
  `Ω = ℂ`, `Aut(ℂ)` acts transitively on the complex embeddings of a number field.
-/

public section

namespace IntermediateField

variable {F Ω : Type*} [Field F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]

/-- **Embeddings extend to automorphisms.** An `F`-embedding into an algebraically closed field
`Ω` of an intermediate field `K` of `Ω / F`, algebraic over `F`, is the restriction of an
`F`-automorphism of `Ω`. -/
theorem exists_algEquiv_apply_eq_of_isAlgebraic (K : IntermediateField F Ω)
    [Algebra.IsAlgebraic F K] (φ : K →ₐ[F] Ω) : ∃ τ : Ω ≃ₐ[F] Ω, ∀ x : K, τ x = φ x := by
  let A := algebraicClosure F Ω
  have hKA : K ≤ A := le_algebraicClosure F Ω K
  -- `φ` takes values in `A`, since `K / F` is algebraic.
  have hmem (x : K) : φ x ∈ A.toSubalgebra :=
    mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic x).algHom φ)
  -- `A / F` is normal, so `Aut(A/F)` moves the inclusion `K ⊆ A` to `φ`.
  obtain ⟨e, he⟩ := MulAction.exists_smul_eq (A ≃ₐ[F] A) (inclusion hKA)
    (φ.codRestrict A.toSubalgebra hmem)
  -- Extend the automorphism of `A` to `Ω`.
  obtain ⟨τ, hτ⟩ := AlgEquiv.exists_algEquiv_apply_algebraMap (R := A) (Ω := Ω) (K := F) e
  refine ⟨τ, fun x ↦ ?_⟩
  have := hτ (inclusion hKA x)
  simp only [← AlgEquiv.smul_algHom_apply, he, algebraMap_apply, coe_inclusion] at this
  -- The right side is the coercion to `Ω` of the codomain restriction of `φ`.
  exact this.trans (AlgHom.coe_codRestrict φ A.toSubalgebra hmem x)

/-- **Ring embeddings extend to automorphisms.** In an algebraically closed field `Ω` of
characteristic zero, a ring homomorphism into `Ω` of a subfield `K` algebraic over `ℚ`, such as a
complex embedding of a number field contained in `ℂ`, is the restriction of a ring automorphism
of `Ω`. -/
theorem exists_ringEquiv_apply_eq_of_isAlgebraic [CharZero Ω] (K : IntermediateField ℚ Ω)
    [Algebra.IsAlgebraic ℚ K] (φ : K →+* Ω) : ∃ τ : Ω ≃+* Ω, ∀ x : K, τ x = φ x := by
  obtain ⟨τ, hτ⟩ := exists_algEquiv_apply_eq_of_isAlgebraic K φ.toRatAlgHom
  exact ⟨τ.toRingEquiv, hτ⟩

/-- **Normality inside an algebraically closed field.** An intermediate field `K` of `Ω / F`,
algebraic over `F`, is normal over `F` exactly when every `F`-automorphism of `Ω` maps `K` into
itself. For `Ω = ℂ`, a subfield of `ℂ` of finite degree over `ℚ` is normal over `ℚ` iff it is
stable under `Aut(ℂ)`. Unlike `IntermediateField.normal_iff_forall_map_le'`, `Ω` need not be
normal (that is, algebraic) over `F`. -/
theorem normal_iff_forall_map_le_of_isAlgebraic (K : IntermediateField F Ω)
    [Algebra.IsAlgebraic F K] : Normal F K ↔ ∀ σ : Ω ≃ₐ[F] Ω, K.map (σ : Ω →ₐ[F] Ω) ≤ K := by
  refine ⟨fun _ σ ↦ ?_, fun h ↦ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [← AlgHom.fieldRange_of_normal ((σ : Ω →ₐ[F] Ω).comp K.val)]
    exact ⟨⟨y, hy⟩, rfl⟩
  · -- `K` is its own normal closure in `Ω`, since every `F`-embedding of `K` extends to `Ω`.
    have hK : normalClosure F K Ω = K := by
      refine le_antisymm (normalClosure_le_iff.mpr fun f ↦ ?_) (le_normalClosure K)
      obtain ⟨σ, hσ⟩ := exists_algEquiv_apply_eq_of_isAlgebraic K f
      rintro _ ⟨y, rfl⟩
      exact hσ y ▸ h σ ⟨y, y.property, rfl⟩
    exact hK ▸ TauCeti.normal_normalClosure_of_isAlgClosed

end IntermediateField

namespace AlgHom

variable {F Ω : Type*} [Field F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]

/-- **Embeddings of an algebraic extension are conjugate.** Two `F`-embeddings of an algebraic
extension `K` of `F` into an algebraically closed field `Ω` differ by an `F`-automorphism of
`Ω`. -/
theorem exists_algEquiv_comp_eq_of_isAlgebraic {K : Type*} [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (φ ψ : K →ₐ[F] Ω) :
    ∃ τ : Ω ≃ₐ[F] Ω, (τ : Ω →ₐ[F] Ω).comp φ = ψ := by
  have : Algebra.IsAlgebraic F φ.fieldRange := φ.equivFieldRange.isAlgebraic
  obtain ⟨τ, hτ⟩ := IntermediateField.exists_algEquiv_apply_eq_of_isAlgebraic φ.fieldRange
    (ψ.comp φ.equivFieldRange.symm.toAlgHom)
  exact ⟨τ, AlgHom.ext fun x ↦ by simpa using hτ (φ.equivFieldRange x)⟩

end AlgHom

/-- The automorphisms over `F` of an algebraically closed field `Ω` act transitively on the
`F`-embeddings into `Ω` of an algebraic extension of `F`. Unlike `AlgEquiv.isPretransitiveAlgHom`,
`Ω` need not be algebraic over `F`. -/
instance AlgEquiv.isPretransitiveAlgHom_of_isAlgClosed {F Ω K : Type*} [Field F] [Field Ω]
    [IsAlgClosed Ω] [Algebra F Ω] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K] :
    MulAction.IsPretransitive (Ω ≃ₐ[F] Ω) (K →ₐ[F] Ω) where
  exists_smul_eq φ ψ := by
    simpa only [smul_algHom_def] using φ.exists_algEquiv_comp_eq_of_isAlgebraic ψ

namespace RingHom

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

/-- **Ring embeddings of an algebraic extension of `ℚ` are conjugate.** Two ring homomorphisms
from a field algebraic over `ℚ` to an algebraically closed field `Ω` of characteristic zero differ
by a ring automorphism of `Ω`. For `Ω = ℂ`, the automorphisms of `ℂ` act transitively on the
complex embeddings of a number field. -/
theorem exists_ringEquiv_comp_eq_of_isAlgebraic {K : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (φ ψ : K →+* Ω) : ∃ τ : Ω ≃+* Ω, (τ : Ω →+* Ω).comp φ = ψ := by
  obtain ⟨τ, hτ⟩ := φ.toRatAlgHom.exists_algEquiv_comp_eq_of_isAlgebraic ψ.toRatAlgHom
  exact ⟨τ.toRingEquiv, RingHom.ext fun x ↦ AlgHom.congr_fun hτ x⟩

end RingHom
