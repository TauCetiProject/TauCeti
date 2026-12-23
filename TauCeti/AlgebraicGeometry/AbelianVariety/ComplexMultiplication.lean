/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
public import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange
public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Matrix
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Coefficient
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension

/-!
# Abelian varieties with complex multiplication

An abelian variety `A` of dimension `g` over a field `K` has *complex multiplication* when
its rational endomorphism algebra `End⁰(A) = ℚ ⊗ End(A)` contains a commutative semisimple
`ℚ`-subalgebra of dimension `2g` sharing its identity. This is a property of `A`: no such
subalgebra is chosen, and the definition makes sense in every characteristic. Having complex
multiplication *geometrically* means having it after extension to an algebraic closure.

## Main definitions

* `AbelianVariety.HasCM`: `End⁰(A)` contains a commutative semisimple `ℚ`-subalgebra of
  dimension `2 * dim A` with the same identity, given as the image of an injective unital
  `ℚ`-algebra map `E →ₐ[ℚ] End⁰(A)`.
* `AbelianVariety.HasGeometricCM`: `HasCM` of the base change of `A` to `AlgebraicClosure K`.

## Main results

* `AbelianVariety.HasCM.of_injective`: an injective `ℚ`-algebra map of rational endomorphism
  algebras between abelian varieties of the same dimension transports `HasCM`, possibly over
  another field.
* `AbelianVariety.IsIsogeny.hasCM_iff`: `HasCM` is invariant under isogeny, which identifies the
  rational endomorphism algebras (`AbelianVariety.IsIsogeny.end0AlgEquiv`); in particular under
  isomorphism (`AbelianVariety.hasCM_iff_of_iso`).
* `AbelianVariety.HasCM.baseChange`: `HasCM` is preserved by extension of the ground field, since
  `End⁰(A) → End⁰(A_L)` is injective (`AbelianVariety.end0_baseChange_injective`) and extension
  of the field does not change the dimension. Hence `HasCM` implies `HasGeometricCM`
  (`AbelianVariety.HasCM.hasGeometricCM`), and `HasGeometricCM` is invariant under isogeny
  (`AbelianVariety.IsIsogeny.hasGeometricCM_iff`).
* `AbelianVariety.HasCM.piObj_const`: a finite power of an abelian variety with complex
  multiplication has complex multiplication.
* `AbelianVariety.hasCM_of_dim_eq_zero`: the zero-dimensional abelian variety has complex
  multiplication, since `End⁰(A)` is the zero ring.

## References

* J. S. Milne, *Complex multiplication*, Chapter I, Section 3.
* J. S. Milne, *Abelian varieties*, Section 12 (endomorphism algebras).
-/

@[expose] public section

universe u v

open CategoryTheory Limits TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K]

/-- An abelian variety `A` over a field **has complex multiplication** when its rational
endomorphism algebra `End⁰(A)` contains a commutative semisimple `ℚ`-subalgebra of dimension
`2 * dim A` with the same identity. It is phrased with an injective unital `ℚ`-algebra map
`φ : E →ₐ[ℚ] End⁰(A)` from an abstract commutative semisimple `ℚ`-algebra `E`, whose image is the
subalgebra. -/
def HasCM (A : AbelianVariety K) : Prop :=
  ∃ (E : Type) (_ : CommRing E) (_ : Algebra ℚ E) (φ : E →ₐ[ℚ] End0 A), Function.Injective φ ∧
    IsSemisimpleRing E ∧ FiniteDimensional ℚ E ∧ (Module.finrank ℚ E : WithBot ℕ∞) = 2 * A.dim

/-- An abelian variety over `K` **has geometric complex multiplication** when its base change to
an algebraic closure of `K` has complex multiplication. -/
def HasGeometricCM (A : AbelianVariety K) : Prop :=
  HasCM (A.baseChange (AlgebraicClosure K))

/-- **Transport of complex multiplication along an injective algebra map.** If `End⁰(A)` maps
injectively into `End⁰(B)` by a `ℚ`-algebra map and `A` and `B` have the same dimension, then
`B` has complex multiplication when `A` does. The abelian varieties may live over different
fields. -/
theorem HasCM.of_injective {K' : Type u} [Field K'] {A : AbelianVariety K}
    {B : AbelianVariety K'} (hA : HasCM A) (ψ : End0 A →ₐ[ℚ] End0 B)
    (hψ : Function.Injective ψ) (hdim : A.dim = B.dim) : HasCM B := by
  obtain ⟨E, _, _, φ, hφ, hss, hfin, hrank⟩ := hA
  exact ⟨E, _, _, ψ.comp φ, hψ.comp hφ, hss, hfin, hdim ▸ hrank⟩

/-- Abelian varieties of the same dimension with isomorphic rational endomorphism algebras
either both have complex multiplication or neither does. -/
theorem hasCM_iff_of_algEquiv {K' : Type u} [Field K'] {A : AbelianVariety K}
    {B : AbelianVariety K'} (e : End0 A ≃ₐ[ℚ] End0 B) (hdim : A.dim = B.dim) :
    HasCM A ↔ HasCM B :=
  ⟨fun h ↦ h.of_injective e.toAlgHom (by exact e.injective) hdim,
    fun h ↦ h.of_injective e.symm.toAlgHom (by exact e.symm.injective) hdim.symm⟩

/-- **Complex multiplication is invariant under isogeny**: an isogeny becomes invertible with
rational coefficients, so it identifies the rational endomorphism algebras, and it preserves the
dimension. -/
theorem IsIsogeny.hasCM_iff {A B : AbelianVariety K} {f : A ⟶ B} (hf : IsIsogeny f) :
    HasCM A ↔ HasCM B :=
  hasCM_iff_of_algEquiv hf.end0AlgEquiv hf.dim_eq

/-- Isomorphic abelian varieties either both have complex multiplication or neither does. -/
theorem hasCM_iff_of_iso {A B : AbelianVariety K} (e : A ≅ B) : HasCM A ↔ HasCM B :=
  (isIsogeny_of_isIso e.hom).hasCM_iff

/-- Extension of the ground field is injective on rational endomorphism algebras: it is the
scalar extension to `ℚ` of the injective map `End.baseChange`, and `ℚ` is flat over `ℤ`. -/
theorem end0_baseChange_injective (A : AbelianVariety K) (L : Type u) [Field L]
    [Algebra K L] :
    Function.Injective
      (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) (End.baseChange A L).toIntAlgHom) := by
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  exact Module.Flat.lTensor_preserves_injective_linearMap
    (End.baseChange A L).toIntAlgHom.toLinearMap (End.baseChange_injective (A := A) (L := L))

/-- **Complex multiplication is preserved by extension of the ground field**, since
`End⁰(A) → End⁰(A_L)` is an injective unital ring map and the dimension does not change. -/
theorem HasCM.baseChange {A : AbelianVariety K} (hA : HasCM A) (L : Type u) [Field L]
    [Algebra K L] : HasCM (A.baseChange L) :=
  hA.of_injective _ (end0_baseChange_injective A L) (A.dim_baseChange L).symm

/-- An abelian variety with complex multiplication over `K` has geometric complex
multiplication. -/
theorem HasCM.hasGeometricCM {A : AbelianVariety K} (hA : HasCM A) : HasGeometricCM A :=
  hA.baseChange (AlgebraicClosure K)

/-- **Geometric complex multiplication is invariant under isogeny**, since an isogeny base
changes to an isogeny. -/
theorem IsIsogeny.hasGeometricCM_iff {A B : AbelianVariety K} {f : A ⟶ B} (hf : IsIsogeny f) :
    HasGeometricCM A ↔ HasGeometricCM B :=
  (hf.baseChange (AlgebraicClosure K)).hasCM_iff

/-- **A power of an abelian variety with complex multiplication has complex multiplication.** If
`E` embeds in `End⁰(A)` with `[E : ℚ] = 2 * dim A`, then `Eⁿ` embeds diagonally in the matrix
algebra `End⁰(Aⁿ) = Mₙ(End⁰(A))`, and `[Eⁿ : ℚ] = 2 * dim Aⁿ`. -/
theorem HasCM.piObj_const {A : AbelianVariety K} (hA : HasCM A) (ι : Type v) [Finite ι] :
    HasCM (∏ᶜ fun _ : ι ↦ A) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨E, _, _, φ, hφ, _, _, hrank⟩ := hA
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let ψ : (Fin (Fintype.card ι) → E) →ₐ[ℚ] End0 (∏ᶜ fun _ : ι ↦ A) :=
    (end0PiAlgEquivMatrix A ι).symm.toAlgHom.comp <| (Matrix.diagonalAlgHom ℚ).comp <|
      (φ.compLeft ι).comp (AlgEquiv.piCongrLeft ℚ (fun _ : ι ↦ E) e).toAlgHom
  refine ⟨Fin (Fintype.card ι) → E, _, _, ψ, ?_, inferInstance, inferInstance, ?_⟩
  · have hφι : Function.Injective (φ.compLeft ι) := fun x y h ↦ funext fun i ↦ hφ (congr_fun h i)
    exact (end0PiAlgEquivMatrix A ι).symm.injective.comp <| Matrix.diagonal_injective.comp <|
      hφι.comp (AlgEquiv.piCongrLeft ℚ (fun _ : ι ↦ E) e).injective
  · rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, dim_piObj_const, Nat.card_eq_fintype_card, Nat.cast_mul, hrank,
      mul_left_comm]

/-- **The zero-dimensional abelian variety has complex multiplication**: its rational
endomorphism algebra is the zero ring, which is a commutative semisimple `ℚ`-algebra of
dimension `0 = 2 * 0`. -/
theorem hasCM_of_dim_eq_zero {A : AbelianVariety K} (hA : A.dim = 0) : HasCM A := by
  have hz := (isZero_iff_dim_eq_zero (A := A)).mpr hA
  have : Subsingleton (End A) := ⟨fun x y ↦ End.toHom_injective (hz.eq_of_src _ _)⟩
  have : Subsingleton (End0 A) := inferInstance
  let φ : PUnit →ₐ[ℚ] End0 A :=
    { toFun := 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ ↦ Subsingleton.elim _ _
      commutes' := fun _ ↦ Subsingleton.elim _ _ }
  refine ⟨PUnit, _, _, φ, fun _ _ _ ↦ Subsingleton.elim _ _, inferInstance, inferInstance, ?_⟩
  rw [Module.finrank_zero_of_subsingleton, hA]
  simp

end TauCeti.AlgebraicGeometry.AbelianVariety
