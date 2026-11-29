/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.FieldTheory.PrimitiveElement
import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# Embeddings of a number field

Let `F` be a field of characteristic zero receiving all `[K : ℚ]` embeddings of a number field
`K`. Composing with `F → AlgebraicClosure F` then matches the embeddings `K →+* F` with the
`ℚ`-algebra maps `K →ₐ[ℚ] AlgebraicClosure F`, the indexing used by Mathlib's embeddings
matrices. For an algebraic extension of `ℚ`, composing with an embedding of the algebraic
closure of `ℚ` into `ℂ` likewise identifies the embeddings into that closure with the complex
embeddings.

The image of a number field under a ring homomorphism `σ : K →+* A` into an algebra `A` over a
field `L` generates a finite dimensional `L`-subalgebra `L(σ K)`, spanned by the images of a
`ℚ`-basis of `K`. Over a complete nontrivially normed field `L`, such as `ℚ_[p]`, this subalgebra
of a normed `L`-algebra is therefore complete (Mathlib's `FiniteDimensional.completeSpace`), which
is how embeddings of a number field into a `p`-adic normed field that need not be complete extend
to completions.

## Main declarations

* `TauCeti.NumberField.ringHomEquivAlgHomAlgebraicClosure`: the equivalence
  `(K →+* F) ≃ (K →ₐ[ℚ] AlgebraicClosure F)`.
* `RingHom.complexEmbeddingsEquiv`: the equivalence `(K →+* AlgebraicClosure ℚ) ≃ (K →+* ℂ)`.
* `RingHom.finiteDimensional_adjoin_range`: the image of a number field generates a finite
  dimensional subalgebra over any field.
-/

public section

open Module

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] {F : Type*} [Field F] [CharZero F]

/-- When `F` receives all `[K : ℚ]` embeddings of `K`, composing with `F → AlgebraicClosure F`
matches the embeddings `K →+* F` with the `ℚ`-algebra maps `K →ₐ[ℚ] AlgebraicClosure F`. -/
noncomputable def ringHomEquivAlgHomAlgebraicClosure
    (hF : Fintype.card (K →+* F) = finrank ℚ K) :
    (K →+* F) ≃ (K →ₐ[ℚ] AlgebraicClosure F) :=
  Equiv.ofBijective (fun σ ↦ RingHom.equivRatAlgHom K _ ((algebraMap F _).comp σ)) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun σ τ h ↦ RingHom.ext fun x ↦ (algebraMap F (AlgebraicClosure F)).injective <| by
        simpa [RingHom.equivRatAlgHom_apply] using DFunLike.congr_fun h x,
        by rw [hF, AlgHom.card]⟩

/-- `ringHomEquivAlgHomAlgebraicClosure hF σ` is `σ` followed by `F → AlgebraicClosure F`. -/
@[simp]
theorem ringHomEquivAlgHomAlgebraicClosure_apply
    (hF : Fintype.card (K →+* F) = finrank ℚ K) (σ : K →+* F) (x : K) :
    ringHomEquivAlgHomAlgebraicClosure hF σ x = algebraMap F (AlgebraicClosure F) (σ x) :=
  (rfl)

end TauCeti.NumberField

namespace RingHom

section ComplexEmbeddings

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

/-- Composing with an embedding of the algebraic closure of `ℚ` into `ℂ` gives all complex
embeddings of an algebraic extension of `ℚ`, each exactly once. -/
noncomputable def complexEmbeddingsEquiv (ι : AlgebraicClosure ℚ →+* ℂ) :
    (K →+* AlgebraicClosure ℚ) ≃ (K →+* ℂ) := by
  let := ι.toAlgebra
  let : IsScalarTower ℚ (AlgebraicClosure ℚ) ℂ := .of_algebraMap_eq fun _ ↦ by simp
  exact (RingHom.equivRatAlgHom K _).trans <|
    (Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits ℂ (AlgebraicClosure ℚ)
      (fun _ : K ↦ IsAlgClosed.splits _)).trans (RingHom.equivRatAlgHom K ℂ).symm

/-- The equivalence on complex embeddings acts by postcomposition. -/
@[simp]
theorem complexEmbeddingsEquiv_apply (ι : AlgebraicClosure ℚ →+* ℂ)
    (σ : K →+* AlgebraicClosure ℚ) :
    ι.complexEmbeddingsEquiv σ = ι.comp σ :=
  (rfl)

/-- Postcomposing the inverse image of a complex embedding recovers that embedding. -/
@[simp]
theorem comp_complexEmbeddingsEquiv_symm (ι : AlgebraicClosure ℚ →+* ℂ) (ρ : K →+* ℂ) :
    ι.comp (ι.complexEmbeddingsEquiv.symm ρ) = ρ := by
  rw [← complexEmbeddingsEquiv_apply, Equiv.apply_symm_apply]

/-- The inverse image of a complex embedding agrees with it after applying `ι`. -/
@[simp]
theorem apply_complexEmbeddingsEquiv_symm_apply (ι : AlgebraicClosure ℚ →+* ℂ)
    (ρ : K →+* ℂ) (x : K) :
    ι (ι.complexEmbeddingsEquiv.symm ρ x) = ρ x :=
  RingHom.congr_fun (ι.comp_complexEmbeddingsEquiv_symm ρ) x

end ComplexEmbeddings

variable {K : Type*} [Field K] [NumberField K]

/-- The image of a number field `K` in an `L`-algebra `A` generates a finite dimensional
`L`-subalgebra: it is spanned by the images of a `ℚ`-basis of `K`. -/
theorem finiteDimensional_adjoin_range {L A : Type*} [Field L] [Ring A] [Algebra L A]
    (σ : K →+* A) : FiniteDimensional L (Algebra.adjoin L (Set.range σ)) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · infer_instance
  have : CharZero A := (RingHom.charZero_iff σ.injective).mp inferInstance
  have : CharZero L := (algebraMap L A).charZero
  -- the two maps `ℚ → A`, through `K` and through `L`, agree
  have hq (q : ℚ) : σ q = algebraMap L A q := by
    simpa using DFunLike.congr_fun
      (RingHom.ext_rat (σ.comp (Rat.castHom K)) ((algebraMap L A).comp (Rat.castHom L))) q
  let b := Module.finBasis ℚ K
  have := FiniteDimensional.span_of_finite L (Set.finite_range (σ ∘ b))
  rw [← Subalgebra.finiteDimensional_toSubmodule, ← σ.coe_range, Algebra.adjoin_coe_eq_span]
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span L (Set.range (σ ∘ b)))
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨x, rfl⟩
  rw [← b.sum_repr x, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [Rat.smul_def, map_mul, hq, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end RingHom
