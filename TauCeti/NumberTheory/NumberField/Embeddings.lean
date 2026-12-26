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
import TauCeti.RingTheory.Norm.Embeddings

/-!
# Embeddings of a number field

Let `F` be a field of characteristic zero receiving all `[K : ℚ]` embeddings of a number field
`K`. Composing with `F → AlgebraicClosure F` then matches the embeddings `K →+* F` with the
`ℚ`-algebra maps `K →ₐ[ℚ] AlgebraicClosure F`, the indexing used by Mathlib's embeddings
matrices.

The image of a number field under a ring homomorphism `σ : K →+* A` into an algebra `A` over a
field `L` generates a finite dimensional `L`-subalgebra `L(σ K)`, spanned by the images of a
`ℚ`-basis of `K`. Over a complete nontrivially normed field `L`, such as `ℚ_[p]`, this subalgebra
of a normed `L`-algebra is therefore complete (Mathlib's `FiniteDimensional.completeSpace`), which
is how embeddings of a number field into a `p`-adic normed field that need not be complete extend
to completions.

## Main declarations

* `TauCeti.NumberField.ringHomEquivAlgHomAlgebraicClosure`: the equivalence
  `(K →+* F) ≃ (K →ₐ[ℚ] AlgebraicClosure F)`.
* `TauCeti.NumberField.algebraMap_norm_eq_prod_embeddings`: `N_{K/ℚ} x = ∏_φ φ x` over the complex
  embeddings `φ`.
* `RingHom.finiteDimensional_adjoin_range`: the image of a number field generates a finite
  dimensional subalgebra over any field.
* `RingHom.finiteDimensional_intermediateFieldAdjoin_range`: the image of a number field in a field
  extension of `L` generates an intermediate field finite dimensional over `L`.
* `RingHom.comp_left_bijective` and `RingHom.compLeftEquiv`: a ring homomorphism from an
  algebraically closed field of characteristic zero to a field induces an equivalence on the
  embeddings of a number field.
* `Module.finrank_mul_finrank_of_numberField`: degrees multiply over a number field even if the
  three embeddings do not form a commuting triangle.
* `AlgHom.numberField_fieldRange`: the image of a number field in a field extension is a number
  field.
-/

public section

open Module

/-- Over a number field `K`, the dimension formula for a division ring `L` acting on `M` holds
without compatibility of the scalar actions. In particular, for fields `L` and `M`, the degree
`[M : L]` can be computed using any embeddings of `K` into `L` and `M` when `[L : K]` is finite.
As usual, `finrank` is zero in infinite dimension. -/
theorem Module.finrank_mul_finrank_of_numberField (K L M : Type*) [Field K] [DivisionRing L]
    [AddCommMonoid M] [NumberField K] [Module K L] [Module L M] [Module K M] :
    finrank K L * finrank L M = finrank K M := by
  -- Both scalar actions restrict to the unique rational action. Comparing dimensions here
  -- avoids typeclass timeouts when applying the tower law directly to concrete class fields.
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup K
  let := Module.compHom L (algebraMap ℚ K)
  let := Module.compHom M (algebraMap ℚ K)
  apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := ℚ) (M := K))
  rw [← mul_assoc, Module.finrank_mul_finrank, Module.finrank_mul_finrank,
    Module.finrank_mul_finrank]

/-- The image of a number field `K` under a homomorphism of field extensions of `F` is a number
field. -/
instance AlgHom.numberField_fieldRange {F K L : Type*} [Field F] [Field K] [NumberField K]
    [Field L] [Algebra F K] [Algebra F L] (f : K →ₐ[F] L) : NumberField f.fieldRange :=
  .of_ringEquiv K _ f.equivFieldRange.toRingEquiv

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

/-- The norm of a number field over `ℚ` is the product of its images under the complex
embeddings. -/
theorem algebraMap_norm_eq_prod_embeddings (x : K) :
    algebraMap ℚ ℂ (Algebra.norm ℚ x) = ∏ φ : K →+* ℂ, φ x := by
  rw [(algebraMap ℚ ℂ).apply_norm_eq_finprod_comp_algebraMap_eq, ← finprod_eq_prod_of_fintype]
  -- Every complex embedding restricts to the unique ring map `ℚ →+* ℂ`.
  exact finprod_congr fun φ ↦ by simp [RingHom.ext_rat (φ.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ)]

end TauCeti.NumberField

namespace RingHom

variable {K : Type*} [Field K] [NumberField K]

/-- A ring homomorphism `ι : A →+* B` from an algebraically closed field of characteristic zero to
a field induces a bijection `σ ↦ ι ∘ σ` from the embeddings of a number field `K` into `A` to those
into `B`. -/
theorem comp_left_bijective {A B : Type*} [Field A] [CharZero A] [IsAlgClosed A] [Field B]
    (ι : A →+* B) : Function.Bijective fun σ : K →+* A ↦ ι.comp σ := by
  have : CharZero B := (RingHom.charZero_iff ι.injective).mp inferInstance
  let j := algebraMap B (AlgebraicClosure B)
  -- Composition with the injective `ι` is injective. For surjectivity, compare in the algebraic
  -- closure of `B`: the embeddings of `K` into `A` and into it are both `[K : ℚ]` in number, so
  -- every `K →+* B →+* AlgebraicClosure B` factors through `ι`.
  refine ⟨fun σ τ h ↦ RingHom.ext fun x ↦ ι.injective (DFunLike.congr_fun h x), fun σ ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := ((Fintype.bijective_iff_injective_and_card
    fun σ : K →+* A ↦ (j.comp ι).comp σ).mpr
      ⟨fun σ τ h ↦ RingHom.ext fun x ↦ (j.comp ι).injective (DFunLike.congr_fun h x),
        by rw [NumberField.Embeddings.card, NumberField.Embeddings.card]⟩).2 (j.comp σ)
  exact ⟨τ, RingHom.ext fun x ↦ j.injective (DFunLike.congr_fun hτ x)⟩

/-- Composition with a field homomorphism from an algebraically closed characteristic-zero
field gives an equivalence on the embeddings of a number field. -/
noncomputable def compLeftEquiv {A B : Type*} [Field A] [CharZero A] [IsAlgClosed A] [Field B]
    (ι : A →+* B) : (K →+* A) ≃ (K →+* B) :=
  Equiv.ofBijective _ (ι.comp_left_bijective (K := K))

@[simp]
theorem compLeftEquiv_apply {A B : Type*} [Field A] [CharZero A] [IsAlgClosed A] [Field B]
    (ι : A →+* B) (σ : K →+* A) :
    ι.compLeftEquiv σ = ι.comp σ := by
  simp only [compLeftEquiv, Equiv.ofBijective_apply]

@[simp]
theorem compLeftEquiv_symm_apply_comp {A B : Type*} [Field A] [CharZero A] [IsAlgClosed A]
    [Field B] (ι : A →+* B) (σ : K →+* A) :
    (ι.compLeftEquiv (K := K)).symm (ι.comp σ) = σ := by
  rw [← compLeftEquiv_apply, Equiv.symm_apply_apply]

@[simp]
theorem comp_compLeftEquiv_symm_apply {A B : Type*} [Field A] [CharZero A] [IsAlgClosed A]
    [Field B] (ι : A →+* B) (σ : K →+* B) :
    ι.comp ((ι.compLeftEquiv (K := K)).symm σ) = σ := by
  rw [← compLeftEquiv_apply, Equiv.apply_symm_apply]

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

/-- The image of a number field `K` in a field extension `A` of `L` generates an intermediate field
finite dimensional over `L`: it is the subalgebra of `RingHom.finiteDimensional_adjoin_range`,
whose elements are algebraic over `L`. -/
theorem finiteDimensional_intermediateFieldAdjoin_range {L A : Type*} [Field L] [Field A]
    [Algebra L A] (σ : K →+* A) :
    FiniteDimensional L (IntermediateField.adjoin L (Set.range σ)) := by
  have := σ.finiteDimensional_adjoin_range (L := L)
  have h (x : A) (hx : x ∈ Set.range σ) : IsAlgebraic L x :=
    ((Algebra.IsIntegral.isIntegral (R := L)
      (⟨x, Algebra.subset_adjoin hx⟩ : Algebra.adjoin L (Set.range σ))).map
        (Algebra.adjoin L (Set.range σ)).val).isAlgebraic
  rwa [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic h] at this

/-- The compositum of the fields generated by a finite family of images of a number field
is finite dimensional over the base field. -/
theorem finiteDimensional_iSup_intermediateFieldAdjoin_range {L A T : Type*}
    [Field L] [Field A] [Algebra L A] [_root_.Finite T] (σ : T → K →+* A) :
    FiniteDimensional L (⨆ τ, IntermediateField.adjoin L (Set.range (σ τ)) :
      IntermediateField L A) := by
  have (τ : T) := (σ τ).finiteDimensional_intermediateFieldAdjoin_range (L := L)
  exact IntermediateField.finiteDimensional_iSup_of_finite

end RingHom
