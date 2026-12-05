/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Coproduct

import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.Algebra.DirectSum.HomogeneousExtend
import TauCeti.Algebra.FreeAlgebra
import TauCeti.Algebra.Star.Free
import TauCeti.LinearAlgebra.FreeAlgebra

/-!
# Braided antipode and braided Hopf structure on the half quantum algebra

Over any commutative ring `R` and matrix `χ : I → I → R`, the braided antipode
`freeBraidedAntipode χ : T →ₗ[R] T` on `T = FreeAlgebra R I` is defined recursively on words by
`S(1) = 1` and `S(θᵢ x) = -((χ i) · S(x)) θᵢ`. This file establishes:

* `freeBraidedAntipode_ι`, `freeBraidedAntipode_mul_of_mem`: `S(θᵢ) = -θᵢ` and braided
  anti-multiplicativity `S(x y) = halfBichar χ α β • (S y * S x)` on homogeneous elements.
* `mul_comp_freeBraidedAntipode_rTensor_freeHalfDelta` and
  `mul_comp_freeBraidedAntipode_lTensor_freeHalfDelta`: both antipode convolution identities
  `μ ∘ (S ⊗ id) ∘ r = η ∘ ε` and `μ ∘ (id ⊗ S) ∘ r = η ∘ ε`.
* `freeBraidedFlip` and `freeHalfDelta_freeBraidedAntipode`: braided coalgebra
  anti-multiplicativity `r (S x) = (S ⊗ S) (τ (r x))`.
* `freeBraidedAntipodeEquiv`, `freeBraidedAntipode_bijective_of_isUnit`: when every entry of `χ`
  has an inverse partner `ψ` with `χ j i * ψ i j = 1`, `freeBraidedAntipode χ` and
  `freeBraidedAntipode ψ` are mutual inverses.
* `freeRemoveRight_freeBraidedAntipode`, `freeRemove_freeBraidedAntipode`, and
  `freeBraidedAntipode_mem_halfRadical`: for symmetric `χ`, `S` intertwines the left and right skew
  derivatives and preserves `halfRadical χ`.
* `halfRadical_eq_of_mul_eq_one`: if `χ` is symmetric and `χ i j * ψ i j = 1`, then
  `halfRadical ψ = halfRadical χ`, giving an algebra isomorphism `halfEquivOfMulEqOne`.
* Descent of `S` and `τ` to `halfBraidedAntipode χ hχ` and `halfBraidedFlip χ hχ` on `Half χ hχ`,
  with braided anti-multiplicativity, unit-entry bijectivity, both convolution identities, and
  braided coalgebra anti-multiplicativity.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2.
* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), 2130–2182.
* S. Majid, *Foundations of Quantum Group Theory*, Cambridge University Press, 1995, §9.2.
-/

public section

noncomputable section

open DirectSum FreeAlgebra TensorProduct
open scoped DirectSum TensorProduct

namespace TauCeti

/-! ### Braided antipode on the free algebra -/

section FreeAntipode

variable {R I : Type*} [CommRing R]

private def freeBraidedAntipodeWord (χ : I → I → R) : List I → FreeAlgebra R I
  | [] => 1
  | i :: t => -(freeHalfScale (χ i) (freeBraidedAntipodeWord χ t) * ι R i)

/-- The braided antipode `S : T →ₗ[R] T` on the free algebra, characterized by `S(1) = 1`,
`S(θᵢ) = -θᵢ`, and `S(x y) = χ(|x|, |y|) S(y) S(x)` on homogeneous elements. -/
def freeBraidedAntipode (χ : I → I → R) : FreeAlgebra R I →ₗ[R] FreeAlgebra R I :=
  (FreeAlgebra.basisFreeMonoid R I).constr R fun w => freeBraidedAntipodeWord χ w.toList

private theorem freeBraidedAntipode_word (χ : I → I → R) (l : List I) :
    freeBraidedAntipode χ (l.map (ι R)).prod = freeBraidedAntipodeWord χ l := by
  let w : FreeMonoid I := FreeMonoid.ofList l
  change freeBraidedAntipode χ ((w.toList.map (ι R)).prod) = freeBraidedAntipodeWord χ w.toList
  rw [← TauCeti.basisFreeMonoid_apply, freeBraidedAntipode, Module.Basis.constr_basis]

@[simp]
theorem freeBraidedAntipode_one (χ : I → I → R) :
    freeBraidedAntipode χ 1 = 1 := by
  simpa [freeBraidedAntipodeWord] using freeBraidedAntipode_word χ []

@[simp]
theorem freeBraidedAntipode_algebraMap (χ : I → I → R) (r : R) :
    freeBraidedAntipode χ (algebraMap R (FreeAlgebra R I) r) =
      algebraMap R (FreeAlgebra R I) r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, freeBraidedAntipode_one]

@[simp]
theorem freeBraidedAntipode_ι (χ : I → I → R) (i : I) :
    freeBraidedAntipode χ (ι R i) = -(ι R i) := by
  simpa [freeBraidedAntipodeWord] using freeBraidedAntipode_word χ [i]

/-- Recursive formula for the braided antipode on left multiplication by a generator:
`S(θᵢ x) = -((χ i) · S(x)) θᵢ`. -/
theorem freeBraidedAntipode_ι_mul (χ : I → I → R) (i : I) (x : FreeAlgebra R I) :
    freeBraidedAntipode χ (ι R i * x) =
      -(freeHalfScale (χ i) (freeBraidedAntipode χ x) * ι R i) := by
  let f : FreeAlgebra R I →ₗ[R] FreeAlgebra R I :=
    (freeBraidedAntipode χ).comp (LinearMap.mulLeft R (ι R i))
  let g : FreeAlgebra R I →ₗ[R] FreeAlgebra R I :=
    -((LinearMap.mulRight R (ι R i)).comp
      ((freeHalfScale (χ i)).toLinearMap.comp (freeBraidedAntipode χ)))
  suffices h : f = g from LinearMap.congr_fun h x
  apply (FreeAlgebra.basisFreeMonoid R I).ext
  intro w
  rw [TauCeti.basisFreeMonoid_apply]
  change freeBraidedAntipode χ (ι R i * (w.toList.map (ι R)).prod) =
    -(freeHalfScale (χ i) (freeBraidedAntipode χ (w.toList.map (ι R)).prod) * ι R i)
  rw [← List.prod_cons, ← List.map_cons, freeBraidedAntipode_word, freeBraidedAntipode_word,
    freeBraidedAntipodeWord]

/-- The braided antipode preserves every multidegree piece of `FreeAlgebra R I`. -/
theorem freeBraidedAntipode_mem_freeGrading (χ : I → I → R) {β : I →₀ ℕ} {x : FreeAlgebra R I}
    (hx : x ∈ freeGrading R I β) :
    freeBraidedAntipode χ x ∈ freeGrading R I β := by
  induction hx using freeGrading_induction with
  | word l hl =>
    induction l generalizing β with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil] at hl ⊢
      subst hl
      rw [freeBraidedAntipode_one]
      exact SetLike.one_mem_graded (freeGrading R I)
    | cons i t ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons] at hl ⊢
      rw [freeBraidedAntipode_ι_mul]
      refine Submodule.neg_mem _ ?_
      rw [← hl, add_comm]
      exact SetLike.mul_mem_graded
        (freeHalfScale_mem_freeGrading (χ i) (ih rfl)) (ι_mem_freeGrading i)
  | zero => simp [zero_mem]
  | add _ _ _ _ ha hb => simpa only [map_add] using add_mem ha hb
  | smul r _ _ ha => simpa only [map_smul] using Submodule.smul_mem _ r ha

/-- The braided antipode commutes with every diagonal scaling. -/
theorem freeBraidedAntipode_freeHalfScale (χ : I → I → R) (c : I → R) (x : FreeAlgebra R I) :
    freeBraidedAntipode χ (freeHalfScale c x) = freeHalfScale c (freeBraidedAntipode χ x) := by
  induction x using FreeAlgebra.induction_ι_mul with
  | one => simp
  | smul r a ha => simp [ha]
  | add a b ha hb => simp [ha, hb]
  | ι_mul i a ha =>
    rw [map_mul, freeHalfScale_ι, Algebra.smul_mul_assoc, map_smul, freeBraidedAntipode_ι_mul, ha,
      freeHalfScale_comm, freeBraidedAntipode_ι_mul, map_neg, map_mul, freeHalfScale_ι,
      Algebra.mul_smul_comm, smul_neg]

/-- **Braided anti-multiplicativity of `freeBraidedAntipode`**:
on homogeneous elements `x ∈ freeGrading α` and `y ∈ freeGrading β`,
`S(x y) = halfBichar χ α β • (S y * S x)`. -/
theorem freeBraidedAntipode_mul_of_mem (χ : I → I → R) {α β : I →₀ ℕ} {x y : FreeAlgebra R I}
    (hx : x ∈ freeGrading R I α) (hy : y ∈ freeGrading R I β) :
    freeBraidedAntipode χ (x * y) =
      halfBichar χ α β • (freeBraidedAntipode χ y * freeBraidedAntipode χ x) := by
  induction hx using freeGrading_induction generalizing β y with
  | word l hl =>
    induction l generalizing α β y with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil] at hl ⊢
      subst hl
      simp
    | cons i t ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons] at hl ⊢
      set γ := (t.map fun k => Finsupp.single k 1).sum
      rw [mul_assoc, freeBraidedAntipode_ι_mul, ih rfl hy, map_smul, map_mul,
        freeHalfScale_of_mem_freeGrading (χ i) (freeBraidedAntipode_mem_freeGrading χ hy),
        ← halfChar_apply, ← halfBichar_single_left, freeBraidedAntipode_ι_mul,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_smul, mul_neg, smul_neg, mul_assoc,
        ← hl, AddChar.map_add_eq_mul, mul_apply, mul_comm (halfBichar χ _ β)]
  | zero => simp
  | add _ _ _ _ ha hb => simp only [add_mul, mul_add, map_add, smul_add, ha hy, hb hy]
  | smul r _ _ ha =>
    rw [Algebra.smul_mul_assoc, map_smul, ha hy, smul_comm r, ← mul_smul_comm, ← map_smul]

/-- Formula for the braided antipode on right multiplication by a generator on a homogeneous
element: `S(x θᵢ) = -(halfBichar χ α (single i 1) • (θᵢ S(x)))`. -/
theorem freeBraidedAntipode_mul_ι_of_mem (χ : I → I → R) (i : I) {α : I →₀ ℕ}
    {x : FreeAlgebra R I} (hx : x ∈ freeGrading R I α) :
    freeBraidedAntipode χ (x * ι R i) =
      -(halfBichar χ α (Finsupp.single i 1) • (ι R i * freeBraidedAntipode χ x)) := by
  rw [freeBraidedAntipode_mul_of_mem χ hx (ι_mem_freeGrading i), freeBraidedAntipode_ι,
    neg_mul, smul_neg]

section BraidedHopfRelations

variable [DecidableEq I]

private theorem mul_rTensor_antipode_mul_right (χ : I → I → R) {α γ₁ : I →₀ ℕ}
    {z₁ : FreeAlgebra R I} (hz₁ : z₁ ∈ freeGrading R I γ₁) (z₂ : FreeAlgebra R I)
    {u : BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ)}
    (hu : u ∈ BraidedTensorProduct.grading (freeGrading R I) (freeGrading R I) (halfBichar χ) α) :
    LinearMap.mul' R (FreeAlgebra R I)
        ((freeBraidedAntipode χ).rTensor (FreeAlgebra R I)
          (u * BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ)
            z₁ z₂).toTensorProduct) =
      halfBichar χ α γ₁ •
        (freeBraidedAntipode χ z₁ *
          LinearMap.mul' R (FreeAlgebra R I)
            ((freeBraidedAntipode χ).rTensor (FreeAlgebra R I) u.toTensorProduct) * z₂) := by
  refine BraidedTensorProduct.grading_induction hu ?_ (by simp) fun u₁ u₂ h₁ h₂ => by
    simp only [add_mul, mul_add, BraidedTensorProduct.toTensorProduct_add, map_add, h₁, h₂,
      smul_add]
  intro α₁ α₂ hα a₁ ha₁ a₂ ha₂
  rw [BraidedTensorProduct.tmul_mul_tmul_of_mem _ _ _ _ ha₂ hz₁ _,
    BraidedTensorProduct.toTensorProduct_smul, map_smul, map_smul,
    BraidedTensorProduct.toTensorProduct_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
    BraidedTensorProduct.toTensorProduct_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
    freeBraidedAntipode_mul_of_mem χ ha₁ hz₁, smul_mul_assoc, smul_smul,
    ← mul_apply, ← AddChar.map_add_eq_mul, add_comm α₂ α₁, hα]
  simp only [mul_assoc]

private theorem mul_lTensor_antipode_mul_left (χ : I → I → R) {α₂ γ : I →₀ ℕ}
    {y₁ : FreeAlgebra R I} {y₂ : FreeAlgebra R I} (hy₂ : y₂ ∈ freeGrading R I α₂)
    {v : BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ)}
    (hv : v ∈ BraidedTensorProduct.grading (freeGrading R I) (freeGrading R I) (halfBichar χ) γ) :
    LinearMap.mul' R (FreeAlgebra R I)
        ((freeBraidedAntipode χ).lTensor (FreeAlgebra R I)
          (BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ) y₁ y₂ *
            v).toTensorProduct) =
      halfBichar χ α₂ γ •
        (y₁ *
          LinearMap.mul' R (FreeAlgebra R I)
            ((freeBraidedAntipode χ).lTensor (FreeAlgebra R I) v.toTensorProduct) *
          freeBraidedAntipode χ y₂) := by
  refine BraidedTensorProduct.grading_induction hv ?_ (by simp) fun v₁ v₂ h₁ h₂ => by
    simp only [mul_add, add_mul, BraidedTensorProduct.toTensorProduct_add, map_add, h₁, h₂,
      smul_add]
  intro γ₁ γ₂ hγ z₁ hz₁ z₂ hz₂
  rw [BraidedTensorProduct.tmul_mul_tmul_of_mem _ _ _ _ hy₂ hz₁ _,
    BraidedTensorProduct.toTensorProduct_smul, map_smul, map_smul,
    BraidedTensorProduct.toTensorProduct_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
    BraidedTensorProduct.toTensorProduct_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
    freeBraidedAntipode_mul_of_mem χ hy₂ hz₂, mul_smul_comm, smul_smul,
    ← AddChar.map_add_eq_mul, hγ]
  simp only [mul_assoc]

private theorem mul_rTensor_antipode_freeHalfDelta_ι_mul (χ : I → I → R) (i : I)
    (w : BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ)) :
    LinearMap.mul' R (FreeAlgebra R I)
        ((freeBraidedAntipode χ).rTensor (FreeAlgebra R I)
          (freeHalfDelta χ (ι R i) * w).toTensorProduct) = 0 := by
  have hi_deg : freeHalfDelta χ (ι R i) ∈
      BraidedTensorProduct.grading (freeGrading R I) (freeGrading R I) (halfBichar χ)
        (Finsupp.single i 1) :=
    freeHalfDelta_mem_grading χ (ι_mem_freeGrading i)
  have hi_zero :
      LinearMap.mul' R (FreeAlgebra R I)
        ((freeBraidedAntipode χ).rTensor (FreeAlgebra R I)
          (freeHalfDelta χ (ι R i)).toTensorProduct) = 0 := by
    simp [freeHalfDelta_ι]
  induction w using BraidedTensorProduct.inductionOn with
  | add w₁ w₂ h₁ h₂ =>
    simp only [mul_add, BraidedTensorProduct.toTensorProduct_add, map_add, h₁, h₂, add_zero]
  | tmul z₁ z₂ =>
    induction z₁ using DirectSum.Decomposition.inductionOn (freeGrading R I) with
    | zero => simp
    | add a b ha hb =>
      simp only [BraidedTensorProduct.add_tmul, mul_add, BraidedTensorProduct.toTensorProduct_add,
        map_add, ha, hb, add_zero]
    | @homogeneous γ₁ z₁ =>
      rw [mul_rTensor_antipode_mul_right χ z₁.property z₂ hi_deg, hi_zero, mul_zero, zero_mul,
        smul_zero]

private theorem mul_lTensor_antipode_mul_freeHalfDelta_ι (χ : I → I → R) (i : I)
    (w : BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ)) :
    LinearMap.mul' R (FreeAlgebra R I)
        ((freeBraidedAntipode χ).lTensor (FreeAlgebra R I)
          (w * freeHalfDelta χ (ι R i)).toTensorProduct) = 0 := by
  have hi_deg : freeHalfDelta χ (ι R i) ∈
      BraidedTensorProduct.grading (freeGrading R I) (freeGrading R I) (halfBichar χ)
        (Finsupp.single i 1) :=
    freeHalfDelta_mem_grading χ (ι_mem_freeGrading i)
  have hi_zero :
      LinearMap.mul' R (FreeAlgebra R I)
        ((freeBraidedAntipode χ).lTensor (FreeAlgebra R I)
          (freeHalfDelta χ (ι R i)).toTensorProduct) = 0 := by
    simp [freeHalfDelta_ι]
  induction w using BraidedTensorProduct.inductionOn with
  | add w₁ w₂ h₁ h₂ =>
    simp only [add_mul, BraidedTensorProduct.toTensorProduct_add, map_add, h₁, h₂, add_zero]
  | tmul y₁ y₂ =>
    induction y₂ using DirectSum.Decomposition.inductionOn (freeGrading R I) with
    | zero => simp
    | add a b ha hb =>
      simp only [BraidedTensorProduct.tmul_add, add_mul, BraidedTensorProduct.toTensorProduct_add,
        map_add, ha, hb, add_zero]
    | @homogeneous α₂ y₂ =>
      rw [mul_lTensor_antipode_mul_left χ y₂.property hi_deg, hi_zero, mul_zero, zero_mul,
        smul_zero]

/-- **Left antipode convolution identity on `FreeAlgebra`**:
`μ ((S ⊗ id) (r x)) = ε(x) • 1`. -/
theorem mul_comp_freeBraidedAntipode_rTensor_freeHalfDelta (χ : I → I → R) (x : FreeAlgebra R I) :
    LinearMap.mul' R (FreeAlgebra R I)
        ((freeBraidedAntipode χ).rTensor (FreeAlgebra R I) (freeHalfDelta χ x).toTensorProduct) =
      algebraMap R (FreeAlgebra R I) (algebraMapInv x) := by
  induction x using FreeAlgebra.induction_ι_mul with
  | one => simp [Algebra.TensorProduct.one_def]
  | smul r a ha =>
    simp only [map_smul, BraidedTensorProduct.toTensorProduct_smul, ha,
      Algebra.algebraMap_eq_smul_one, smul_eq_mul, smul_smul]
  | add a b ha hb =>
    simp only [map_add, BraidedTensorProduct.toTensorProduct_add, ha, hb]
  | ι_mul i a _ =>
    rw [map_mul, mul_rTensor_antipode_freeHalfDelta_ι_mul, map_mul, algebraMapInv_ι, zero_mul,
      map_zero]

/-- **Right antipode convolution identity on `FreeAlgebra`**:
`μ ((id ⊗ S) (r x)) = ε(x) • 1`. -/
theorem mul_comp_freeBraidedAntipode_lTensor_freeHalfDelta (χ : I → I → R) (x : FreeAlgebra R I) :
    LinearMap.mul' R (FreeAlgebra R I)
        ((freeBraidedAntipode χ).lTensor (FreeAlgebra R I) (freeHalfDelta χ x).toTensorProduct) =
      algebraMap R (FreeAlgebra R I) (algebraMapInv x) := by
  suffices h : ∀ y : FreeAlgebra R I,
      LinearMap.mul' R (FreeAlgebra R I)
          ((freeBraidedAntipode χ).lTensor (FreeAlgebra R I)
            (freeHalfDelta χ (star y)).toTensorProduct) =
        algebraMap R (FreeAlgebra R I) (algebraMapInv (star y)) by
    simpa only [star_star] using h (star x)
  intro y
  induction y using FreeAlgebra.induction_ι_mul with
  | one => simp [Algebra.TensorProduct.one_def]
  | smul r a ha =>
    simp only [FreeAlgebra.star_smul, map_smul, BraidedTensorProduct.toTensorProduct_smul, ha,
      Algebra.algebraMap_eq_smul_one, smul_eq_mul, smul_smul]
  | add a b ha hb =>
    simp only [star_add, map_add, BraidedTensorProduct.toTensorProduct_add, ha, hb]
  | ι_mul i a _ =>
    rw [star_mul, star_ι, map_mul, mul_lTensor_antipode_mul_freeHalfDelta_ι, map_mul,
      algebraMapInv_ι, mul_zero, map_zero]

private def gradedBraidedFlipPiece {A : Type*} [Semiring A] [Algebra R A]
    (𝒜 : (I →₀ ℕ) → Submodule R A) [GradedAlgebra 𝒜] (χ : I → I → R) (α : I →₀ ℕ) :
    𝒜 α →ₗ[R] A →ₗ[R] BraidedTensorProduct R 𝒜 𝒜 (halfBichar χ) where
  toFun a :=
    (BraidedTensorProduct.tmulBilinear 𝒜 𝒜 (halfBichar χ)).flip (a : A) ∘ₗ
      (TauCeti.GradedAlgebra.rescale 𝒜 (halfBichar χ α)).toAlgHom.toLinearMap
  map_add' x y := by
    ext b
    simp
  map_smul' r x := by
    ext b
    simp

private def gradedBraidedFlip {A : Type*} [Semiring A] [Algebra R A]
    (𝒜 : (I →₀ ℕ) → Submodule R A) [GradedAlgebra 𝒜] (χ : I → I → R) :
    BraidedTensorProduct R 𝒜 𝒜 (halfBichar χ) →ₗ[R]
      BraidedTensorProduct R 𝒜 𝒜 (halfBichar χ) :=
  TensorProduct.lift (DirectSum.homogeneousExtend 𝒜 (gradedBraidedFlipPiece 𝒜 χ)) ∘ₗ
    (BraidedTensorProduct.ofLinearEquiv 𝒜 𝒜 (halfBichar χ)).symm.toLinearMap

private theorem gradedBraidedFlip_tmul_of_mem {A : Type*} [Semiring A] [Algebra R A]
    (𝒜 : (I →₀ ℕ) → Submodule R A) [GradedAlgebra 𝒜] (χ : I → I → R)
    {α β : I →₀ ℕ} {a b : A} (ha : a ∈ 𝒜 α) (hb : b ∈ 𝒜 β) :
    gradedBraidedFlip 𝒜 χ (BraidedTensorProduct.tmul 𝒜 𝒜 (halfBichar χ) a b) =
      halfBichar χ α β • BraidedTensorProduct.tmul 𝒜 𝒜 (halfBichar χ) b a := by
  simp only [gradedBraidedFlip, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    BraidedTensorProduct.ofLinearEquiv_symm_apply, BraidedTensorProduct.toTensorProduct_tmul,
    TensorProduct.lift.tmul, DirectSum.homogeneousExtend_of_mem 𝒜 _ ha]
  simp [gradedBraidedFlipPiece, TauCeti.GradedAlgebra.rescale_of_mem 𝒜 _ hb]

private theorem mapGraded_comp_gradedBraidedFlip {A B : Type*} [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] {𝒜 : (I →₀ ℕ) → Submodule R A}
    {ℬ : (I →₀ ℕ) → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    (χ : I → I → R) (f : 𝒜 →ₐᵍ[R] ℬ)
    (u : BraidedTensorProduct R 𝒜 𝒜 (halfBichar χ)) :
    BraidedTensorProduct.mapGraded (halfBichar χ) f f (gradedBraidedFlip 𝒜 χ u) =
      gradedBraidedFlip ℬ χ (BraidedTensorProduct.mapGraded (halfBichar χ) f f u) := by
  let F : BraidedTensorProduct R 𝒜 𝒜 (halfBichar χ) →ₗ[R]
      BraidedTensorProduct R ℬ ℬ (halfBichar χ) :=
    (BraidedTensorProduct.mapGraded (halfBichar χ) f f).toAlgHom.toLinearMap
  change (F ∘ₗ gradedBraidedFlip 𝒜 χ) u = (gradedBraidedFlip ℬ χ ∘ₗ F) u
  refine LinearMap.congr_fun
    (BraidedTensorProduct.linearMap_ext_of_mem 𝒜 𝒜 (halfBichar χ)
      (f := F ∘ₗ gradedBraidedFlip 𝒜 χ) (g := gradedBraidedFlip ℬ χ ∘ₗ F)
      fun α β a ha b hb => ?_) u
  simp only [F, LinearMap.comp_apply, AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom,
    gradedBraidedFlip_tmul_of_mem 𝒜 χ ha hb, map_smul, BraidedTensorProduct.mapGraded_tmul,
    gradedBraidedFlip_tmul_of_mem ℬ χ (Graded.map_mem f ha) (Graded.map_mem f hb)]

/-- The braided tensor flip `τ : T ⊗_χ T →ₗ[R] T ⊗_χ T` sending `a ⊗ₜ b` (for homogeneous
`a ∈ freeGrading α` and `b ∈ freeGrading β`) to `halfBichar χ α β • (b ⊗ₜ a)`. -/
def freeBraidedFlip (χ : I → I → R) :
    BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ) →ₗ[R]
      BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ) :=
  gradedBraidedFlip (freeGrading R I) χ

theorem freeBraidedFlip_tmul_of_mem (χ : I → I → R) {α β : I →₀ ℕ} {a b : FreeAlgebra R I}
    (ha : a ∈ freeGrading R I α) (hb : b ∈ freeGrading R I β) :
    freeBraidedFlip χ
        (BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ) a b) =
      halfBichar χ α β •
        BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ) b a :=
  gradedBraidedFlip_tmul_of_mem (freeGrading R I) χ ha hb

@[simp]
theorem freeBraidedFlip_tmul_one (χ : I → I → R) (a : FreeAlgebra R I) :
    freeBraidedFlip χ
        (BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ) a 1) =
      BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ) 1 a := by
  induction a using DirectSum.Decomposition.inductionOn (freeGrading R I) with
  | zero => simp
  | add x y hx hy => simp [BraidedTensorProduct.add_tmul, BraidedTensorProduct.tmul_add, hx, hy]
  | @homogeneous α a =>
    rw [freeBraidedFlip_tmul_of_mem χ a.property (SetLike.one_mem_graded (freeGrading R I))]
    simp

@[simp]
theorem freeBraidedFlip_one_tmul (χ : I → I → R) (b : FreeAlgebra R I) :
    freeBraidedFlip χ
        (BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ) 1 b) =
      BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ) b 1 := by
  induction b using DirectSum.Decomposition.inductionOn (freeGrading R I) with
  | zero => simp
  | add x y hx hy => simp [BraidedTensorProduct.tmul_add, BraidedTensorProduct.add_tmul, hx, hy]
  | @homogeneous β b =>
    rw [freeBraidedFlip_tmul_of_mem χ (SetLike.one_mem_graded (freeGrading R I)) b.property]
    simp

@[simp]
theorem freeBraidedFlip_one (χ : I → I → R) : freeBraidedFlip χ 1 = 1 := by
  rw [← BraidedTensorProduct.tmul_one_one, freeBraidedFlip_one_tmul]

omit [DecidableEq I] in
private def freeAntipodeTensor (χ : I → I → R) :
    BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ) →ₗ[R]
      BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ) :=
  (BraidedTensorProduct.ofLinearEquiv (freeGrading R I) (freeGrading R I)
      (halfBichar χ)).toLinearMap ∘ₗ
    TensorProduct.map (freeBraidedAntipode χ) (freeBraidedAntipode χ) ∘ₗ
    (BraidedTensorProduct.ofLinearEquiv (freeGrading R I) (freeGrading R I)
      (halfBichar χ)).symm.toLinearMap

omit [DecidableEq I] in
private theorem freeAntipodeTensor_eq (χ : I → I → R)
    (u : BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ)) :
    (BraidedTensorProduct.ofLinearEquiv (freeGrading R I) (freeGrading R I)
        (halfBichar χ)).toLinearMap
        (TensorProduct.map (freeBraidedAntipode χ) (freeBraidedAntipode χ) u.toTensorProduct) =
      freeAntipodeTensor χ u := by
  simp [freeAntipodeTensor]

omit [DecidableEq I] in
@[simp]
private theorem freeAntipodeTensor_tmul (χ : I → I → R) (a b : FreeAlgebra R I) :
    freeAntipodeTensor χ
        (BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ) a b) =
      BraidedTensorProduct.tmul (freeGrading R I) (freeGrading R I) (halfBichar χ)
        (freeBraidedAntipode χ a) (freeBraidedAntipode χ b) := by
  simp [freeAntipodeTensor]

omit [DecidableEq I] in
@[simp]
private theorem freeAntipodeTensor_one (χ : I → I → R) : freeAntipodeTensor χ 1 = 1 := by
  rw [← BraidedTensorProduct.tmul_one_one, freeAntipodeTensor_tmul, freeBraidedAntipode_one]

private theorem freeAntipodeTensor_comp_flip_mul_of_mem (χ : I → I → R) {α β : I →₀ ℕ}
    {u v : BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ)}
    (hu : u ∈ BraidedTensorProduct.grading (freeGrading R I) (freeGrading R I) (halfBichar χ) α)
    (hv : v ∈ BraidedTensorProduct.grading (freeGrading R I) (freeGrading R I) (halfBichar χ) β) :
    freeAntipodeTensor χ (freeBraidedFlip χ (u * v)) =
      halfBichar χ α β •
        (freeAntipodeTensor χ (freeBraidedFlip χ v) *
          freeAntipodeTensor χ (freeBraidedFlip χ u)) := by
  refine BraidedTensorProduct.grading_induction hu ?_ (by simp) fun u₁ u₂ h₁ h₂ => by
    simp only [add_mul, map_add, h₁, h₂, mul_add, smul_add]
  intro α₁ α₂ hα a₁ ha₁ a₂ ha₂
  refine BraidedTensorProduct.grading_induction hv ?_ (by simp) fun v₁ v₂ h₁ h₂ => by
    simp only [mul_add, map_add, h₁, h₂, add_mul, smul_add]
  intro β₁ β₂ hβ b₁ hb₁ b₂ hb₂
  have hab₁ : a₁ * b₁ ∈ freeGrading R I (α₁ + β₁) := SetLike.mul_mem_graded ha₁ hb₁
  have hab₂ : a₂ * b₂ ∈ freeGrading R I (α₂ + β₂) := SetLike.mul_mem_graded ha₂ hb₂
  have hSa₂ := freeBraidedAntipode_mem_freeGrading χ ha₂
  have hSb₁ := freeBraidedAntipode_mem_freeGrading χ hb₁
  rw [BraidedTensorProduct.tmul_mul_tmul_of_mem _ _ _ _ ha₂ hb₁ _, map_smul, map_smul,
    freeBraidedFlip_tmul_of_mem χ hab₁ hab₂, map_smul, freeAntipodeTensor_tmul,
    freeBraidedAntipode_mul_of_mem χ ha₂ hb₂, freeBraidedAntipode_mul_of_mem χ ha₁ hb₁,
    BraidedTensorProduct.smul_tmul, BraidedTensorProduct.tmul_smul,
    freeBraidedFlip_tmul_of_mem χ ha₁ ha₂, freeBraidedFlip_tmul_of_mem χ hb₁ hb₂,
    map_smul, map_smul, freeAntipodeTensor_tmul, freeAntipodeTensor_tmul,
    smul_mul_assoc, mul_smul_comm,
    BraidedTensorProduct.tmul_mul_tmul_of_mem _ _ _ _ hSb₁ hSa₂ _]
  simp only [smul_smul]
  congr 1
  have hlhs : halfBichar χ α₂ β₁ * (halfBichar χ (α₁ + β₁) (α₂ + β₂) *
      (halfBichar χ α₂ β₂ * halfBichar χ α₁ β₁)) =
      halfBichar χ α₁ α₂ * halfBichar χ β₁ β₂ * halfBichar χ α₁ β₁ * halfBichar χ α₁ β₂ *
        halfBichar χ α₂ β₁ * halfBichar χ α₂ β₂ * halfBichar χ β₁ α₂ := by
    simp only [AddChar.map_add_eq_mul, mul_apply]
    ring
  have hrhs : halfBichar χ α β * (halfBichar χ β₁ β₂ *
      (halfBichar χ α₁ α₂ * halfBichar χ β₁ α₂)) =
      halfBichar χ α₁ α₂ * halfBichar χ β₁ β₂ * halfBichar χ α₁ β₁ * halfBichar χ α₁ β₂ *
        halfBichar χ α₂ β₁ * halfBichar χ α₂ β₂ * halfBichar χ β₁ α₂ := by
    rw [← hα, ← hβ]
    simp only [AddChar.map_add_eq_mul, mul_apply]
    ring
  rw [hlhs, hrhs]

/-- **Braided coalgebra anti-multiplicativity of `freeBraidedAntipode`**:
`r (S x) = (S ⊗ S) (τ (r x))`. -/
theorem freeHalfDelta_freeBraidedAntipode (χ : I → I → R) (x : FreeAlgebra R I) :
    freeHalfDelta χ (freeBraidedAntipode χ x) =
      (BraidedTensorProduct.ofLinearEquiv (freeGrading R I) (freeGrading R I)
        (halfBichar χ)).toLinearMap
        (TensorProduct.map (freeBraidedAntipode χ) (freeBraidedAntipode χ)
          (freeBraidedFlip χ (freeHalfDelta χ x)).toTensorProduct) := by
  rw [freeAntipodeTensor_eq]
  let f : FreeAlgebra R I →ₗ[R]
      BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ) :=
    (freeHalfDelta χ).toLinearMap ∘ₗ freeBraidedAntipode χ
  let g : FreeAlgebra R I →ₗ[R]
      BraidedTensorProduct R (freeGrading R I) (freeGrading R I) (halfBichar χ) :=
    freeAntipodeTensor χ ∘ₗ freeBraidedFlip χ ∘ₗ (freeHalfDelta χ).toLinearMap
  suffices h : f = g from LinearMap.congr_fun h x
  apply (FreeAlgebra.basisFreeMonoid R I).ext
  intro w
  rw [TauCeti.basisFreeMonoid_apply]
  induction w.toList with
  | nil => simp [f, g]
  | cons i t ih =>
    simp only [List.map_cons, List.prod_cons]
    have hmul := freeBraidedAntipode_mul_of_mem χ (ι_mem_freeGrading i) (prod_mem_freeGrading t)
    have hr := freeAntipodeTensor_comp_flip_mul_of_mem χ
      (freeHalfDelta_mem_grading χ (ι_mem_freeGrading i))
      (freeHalfDelta_mem_grading χ (prod_mem_freeGrading t))
    have hi : f (ι R i) = g (ι R i) := by
      simp [f, g, freeHalfDelta_ι, map_add, add_comm]
    change f (ι R i * (t.map (ι R)).prod) = g (ι R i * (t.map (ι R)).prod)
    simp only [f, g, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hi ih ⊢
    rw [hmul, map_smul, map_mul, ih, hi, map_mul, hr]

end BraidedHopfRelations

/-- Applying `freeBraidedAntipode` for paired matrices `χ` and `ψ` satisfying `χ j i * ψ i j = 1`
gives the identity. -/
theorem freeBraidedAntipode_comp_freeBraidedAntipode {χ ψ : I → I → R}
    (hχψ : ∀ i j, χ j i * ψ i j = 1) :
    (freeBraidedAntipode ψ).comp (freeBraidedAntipode χ) = LinearMap.id := by
  apply (FreeAlgebra.basisFreeMonoid R I).ext
  intro w
  rw [TauCeti.basisFreeMonoid_apply, LinearMap.comp_apply, LinearMap.id_apply]
  induction w.toList with
  | nil => simp
  | cons i t ih =>
    set γ := (t.map fun k => Finsupp.single k 1).sum
    have ht_deg : (t.map (ι R)).prod ∈ freeGrading R I γ := prod_mem_freeGrading t
    have hSt_deg : freeBraidedAntipode χ (t.map (ι R)).prod ∈ freeGrading R I γ :=
      freeBraidedAntipode_mem_freeGrading χ ht_deg
    simp only [List.map_cons, List.prod_cons]
    rw [freeBraidedAntipode_ι_mul, map_neg, freeHalfScale_of_mem_freeGrading (χ i) hSt_deg,
      ← halfChar_apply, Algebra.smul_mul_assoc, map_smul,
      freeBraidedAntipode_mul_ι_of_mem ψ i hSt_deg, ih, smul_neg, neg_neg, smul_smul]
    have hmul : halfChar (χ i) γ * halfBichar ψ γ (Finsupp.single i 1) = 1 := by
      rw [← halfBichar_single_left χ i γ]
      exact halfBichar_mul_swap_inv hχψ (Finsupp.single i 1) γ
    rw [hmul, one_smul]

@[simp]
theorem freeBraidedAntipode_freeBraidedAntipode {χ ψ : I → I → R}
    (hχψ : ∀ i j, χ j i * ψ i j = 1) (x : FreeAlgebra R I) :
    freeBraidedAntipode ψ (freeBraidedAntipode χ x) = x :=
  LinearMap.congr_fun (freeBraidedAntipode_comp_freeBraidedAntipode hχψ) x

/-- When `χ` and `ψ` satisfy `∀ i j, χ j i * ψ i j = 1`, `freeBraidedAntipode χ` is a linear
equivalence with inverse `freeBraidedAntipode ψ`. -/
def freeBraidedAntipodeEquiv {χ ψ : I → I → R} (hχψ : ∀ i j, χ j i * ψ i j = 1) :
    FreeAlgebra R I ≃ₗ[R] FreeAlgebra R I :=
  LinearEquiv.ofLinearMap (freeBraidedAntipode χ) (freeBraidedAntipode ψ)
    (freeBraidedAntipode_comp_freeBraidedAntipode fun i j => mul_comm (ψ j i) (χ i j) ▸ hχψ j i)
    (freeBraidedAntipode_comp_freeBraidedAntipode hχψ)

@[simp]
theorem freeBraidedAntipodeEquiv_apply {χ ψ : I → I → R} (hχψ : ∀ i j, χ j i * ψ i j = 1)
    (x : FreeAlgebra R I) :
    freeBraidedAntipodeEquiv hχψ x = freeBraidedAntipode χ x :=
  (rfl)

@[simp]
theorem freeBraidedAntipodeEquiv_symm_apply {χ ψ : I → I → R} (hχψ : ∀ i j, χ j i * ψ i j = 1)
    (x : FreeAlgebra R I) :
    (freeBraidedAntipodeEquiv hχψ).symm x = freeBraidedAntipode ψ x :=
  (rfl)

/-- If every entry `χ i j` is a unit, then `freeBraidedAntipode χ` is bijective. -/
theorem freeBraidedAntipode_bijective_of_isUnit {χ : I → I → R}
    (hχu : ∀ i j, IsUnit (χ i j)) :
    Function.Bijective (freeBraidedAntipode χ) := by
  let ψ : I → I → R := fun i j => ↑(hχu j i).unit⁻¹
  have hχψ : ∀ i j, χ j i * ψ i j = 1 := fun i j => (hχu j i).mul_val_inv
  exact (freeBraidedAntipodeEquiv hχψ).bijective

/-- Word reversal conjugates `freeBraidedAntipode χ` to `freeBraidedAntipode` of the transposed
matrix. -/
theorem star_freeBraidedAntipode_transpose (χ : I → I → R) (x : FreeAlgebra R I) :
    star (freeBraidedAntipode χ x) = freeBraidedAntipode (fun i j => χ j i) (star x) := by
  let f : FreeAlgebra R I →ₗ[R] FreeAlgebra R I :=
    { toFun := fun a => star (freeBraidedAntipode χ a)
      map_add' := fun a b => by simp
      map_smul' := fun r a => by simp }
  let g : FreeAlgebra R I →ₗ[R] FreeAlgebra R I :=
    { toFun := fun a => freeBraidedAntipode (fun i j => χ j i) (star a)
      map_add' := fun a b => by simp
      map_smul' := fun r a => by simp }
  suffices h : f = g from LinearMap.congr_fun h x
  apply (FreeAlgebra.basisFreeMonoid R I).ext
  intro w
  rw [TauCeti.basisFreeMonoid_apply]
  induction w.toList with
  | nil => simp [f, g]
  | cons i t ih =>
    set γ := (t.map fun k => Finsupp.single k 1).sum
    have hdeg : freeBraidedAntipode (fun i j => χ j i) (star (t.map (ι R)).prod) ∈
        freeGrading R I γ :=
      freeBraidedAntipode_mem_freeGrading _ (star_mem_freeGrading (prod_mem_freeGrading t))
    simp only [List.map_cons, List.prod_cons]
    change star (freeBraidedAntipode χ (ι R i * (t.map (ι R)).prod)) =
      freeBraidedAntipode (fun i j => χ j i) (star (ι R i * (t.map (ι R)).prod))
    change star (freeBraidedAntipode χ (t.map (ι R)).prod) =
      freeBraidedAntipode (fun i j => χ j i) (star (t.map (ι R)).prod) at ih
    rw [freeBraidedAntipode_ι_mul, star_neg, star_mul, star_ι, star_freeHalfScale, ih,
      freeHalfScale_of_mem_freeGrading (χ i) hdeg, ← halfChar_apply, mul_smul_comm, star_mul,
      star_ι, freeBraidedAntipode_mul_ι_of_mem (fun i j => χ j i) i
        (star_mem_freeGrading (prod_mem_freeGrading t)),
      halfBichar_transpose χ γ (Finsupp.single i 1), halfBichar_single_left χ i γ]

/-- When `χ` is symmetric, `freeBraidedAntipode χ` commutes with word reversal `star`. -/
theorem star_freeBraidedAntipode {χ : I → I → R} (hχ : ∀ i j, χ i j = χ j i)
    (x : FreeAlgebra R I) :
    star (freeBraidedAntipode χ x) = freeBraidedAntipode χ (star x) := by
  rw [star_freeBraidedAntipode_transpose]
  congr 2
  ext i j
  exact (hχ i j).symm

section SkewAndRadicalCompat

variable [DecidableEq I]

/-- For symmetric `χ`, `Rₖ (S x) = -(χ k) · S (Lₖ x)`. -/
theorem freeRemoveRight_freeBraidedAntipode {χ : I → I → R} (hχ : ∀ i j, χ i j = χ j i)
    (k : I) (x : FreeAlgebra R I) :
    freeRemoveRight χ k (freeBraidedAntipode χ x) =
      -freeHalfScale (χ k) (freeBraidedAntipode χ (freeRemove χ k x)) := by
  induction x using FreeAlgebra.induction_ι_mul with
  | one => simp
  | smul r a ha => simp [ha]
  | add a b ha hb => simp [ha, hb, add_comm]
  | ι_mul i a ha =>
    rw [freeBraidedAntipode_ι_mul, map_neg, freeRemoveRight_mul_ι,
      freeRemoveRight_freeHalfScale, ha, freeRemove_ι_mul, map_add, map_smul,
      freeBraidedAntipode_ι_mul]
    simp only [map_neg, smul_neg, neg_mul, neg_add, neg_neg, map_add, map_smul, map_mul,
      freeHalfScale_ι]
    congr 1
    · by_cases hki : k = i <;> simp [hki]
    · rw [smul_mul_assoc, mul_smul_comm, freeHalfScale_comm, hχ i k]

/-- For symmetric `χ`, `Lₖ (S x) = -(χ k) · S (Rₖ x)`. -/
theorem freeRemove_freeBraidedAntipode {χ : I → I → R} (hχ : ∀ i j, χ i j = χ j i)
    (k : I) (x : FreeAlgebra R I) :
    freeRemove χ k (freeBraidedAntipode χ x) =
      -freeHalfScale (χ k) (freeBraidedAntipode χ (freeRemoveRight χ k x)) := by
  calc
    freeRemove χ k (freeBraidedAntipode χ x)
      = freeRemove χ k (star (freeBraidedAntipode χ (star x))) := by
        rw [star_freeBraidedAntipode hχ, star_star]
    _ = star (freeRemoveRight χ k (freeBraidedAntipode χ (star x))) := by
        rw [freeRemove_star]
    _ = star (-freeHalfScale (χ k) (freeBraidedAntipode χ (freeRemove χ k (star x)))) := by
        rw [freeRemoveRight_freeBraidedAntipode hχ]
    _ = -freeHalfScale (χ k) (freeBraidedAntipode χ (freeRemoveRight χ k x)) := by
        rw [star_neg, star_freeHalfScale, star_freeBraidedAntipode hχ, freeRemove_star, star_star]

/-- If `∀ j, χ i j * ψ i j = 1`, then `Lᵢ^{χ} = (χ i) · Rᵢ^{ψ}`. -/
theorem freeRemove_eq_freeHalfScale_freeRemoveRight {χ ψ : I → I → R} {i : I}
    (hχψ : ∀ j, χ i j * ψ i j = 1) (z : FreeAlgebra R I) :
    freeRemove χ i z = freeHalfScale (χ i) (freeRemoveRight ψ i z) := by
  suffices h : ∀ y : FreeAlgebra R I,
      freeRemove χ i (star y) = freeHalfScale (χ i) (freeRemoveRight ψ i (star y)) by
    simpa only [star_star] using h (star z)
  intro y
  induction y using FreeAlgebra.induction_ι_mul with
  | one => simp
  | smul r a ha => simp [ha]
  | add a b ha hb => simp [ha, hb]
  | ι_mul a b hb =>
    rw [star_mul, star_ι, SigmaDerivation.leibniz, freeRemove_ι, freeRemoveRight_mul_ι,
      map_add, map_smul, map_mul, freeHalfScale_ι, mul_smul_comm, smul_smul,
      mul_comm (ψ i a) (χ i a), hχψ a, one_smul, ← hb]
    split_ifs with hia
    · subst hia
      simp
    · simp

/-- **Dual pairing identity**: for symmetric `χ` and `χ i j * ψ i j = 1`,
`B_ψ((-1) · S_χ x, z) = B_χ(x, z)`. -/
theorem freePairing_freeHalfScale_neg_one_freeBraidedAntipode {χ ψ : I → I → R}
    (hχ : ∀ i j, χ i j = χ j i) (hχψ : ∀ i j, χ i j * ψ i j = 1)
    (x z : FreeAlgebra R I) :
    freePairing ψ (freeHalfScale (-1 : I → R) (freeBraidedAntipode χ x)) z =
      freePairing χ x z := by
  have hψ : ∀ i j, ψ i j = ψ j i := halfBichar_inv_symm hχ hχψ
  induction x using FreeAlgebra.induction_ι_mul generalizing z with
  | one => simp
  | smul r a ha => simp [ha]
  | add a b ha hb => simp [ha, hb]
  | ι_mul i a ha =>
    rw [freeBraidedAntipode_ι_mul, map_neg, map_mul, freeHalfScale_ι, Pi.neg_apply, Pi.one_apply,
      neg_one_smul, mul_neg, neg_neg, freeHalfScale_freeHalfScale,
      freePairing_mul_ι_left ψ (hψ i)]
    have hcomm : (-1 : I → R) * χ i = χ i * (-1 : I → R) := mul_comm _ _
    rw [hcomm, ← freeHalfScale_freeHalfScale, freePairing_freeHalfScale_left,
      ← freeRemove_eq_freeHalfScale_freeRemoveRight (hχψ i), ha, freePairing_ι_mul_left]

omit [DecidableEq I] in
@[simp]
theorem algebraMapInv_freeBraidedAntipode (χ : I → I → R) (x : FreeAlgebra R I) :
    (algebraMapInv (freeBraidedAntipode χ x) : R) = algebraMapInv x := by
  induction x using FreeAlgebra.induction_ι_mul with
  | one => simp
  | smul r a ha => simp [ha]
  | add a b ha hb => simp [ha, hb]
  | ι_mul i a _ => simp [freeBraidedAntipode_ι_mul]

private theorem freeBraidedAntipode_mem_halfRadical_of_mem {χ : I → I → R}
    (hχ : ∀ i j, χ i j = χ j i) :
    ∀ n : ℕ, ∀ {β : I →₀ ℕ}, β.sum (fun _ m => m) = n → ∀ {x : FreeAlgebra R I},
      x ∈ freeGrading R I β → x ∈ halfRadical χ → freeBraidedAntipode χ x ∈ halfRadical χ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro β hβ x hx hrad
    by_cases hβ0 : β = 0
    · subst hβ0
      obtain ⟨r, rfl⟩ := (freeGrading_zero (R := R) (I := I)).le hx
      simpa using hrad
    · have hconst : algebraMapInv (freeBraidedAntipode χ x) = (0 : R) :=
        algebraMapInv_eq_zero_of_mem_freeGrading hβ0 (freeBraidedAntipode_mem_freeGrading χ hx)
      have hiff := (forall_freeRemove_mem_halfRadical_iff hχ (x := freeBraidedAntipode χ x)).mp
      rw [hconst, map_zero, sub_zero] at hiff
      refine hiff fun k => ?_
      rw [freeRemove_freeBraidedAntipode hχ k x]
      refine Submodule.neg_mem _ (freeHalfScale_mem_halfRadical (χ k) ?_)
      by_cases hβk : β k = 0
      · rw [freeRemoveRight_eq_zero_of_apply_eq_zero χ hβk hx, map_zero]
        exact (halfRadical χ).zero_mem
      · have hlt : (β - Finsupp.single k 1).sum (fun _ m => m) < n := by
          have hpos : 0 < β k := Nat.pos_of_ne_zero hβk
          have hadd : Finsupp.single k 1 + (β - Finsupp.single k 1) = β := by
            ext j
            by_cases hj : j = k
            · subst hj
              simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
              omega
            · simp [Finsupp.single_eq_of_ne hj]
          have hsum := congrArg (fun γ : I →₀ ℕ => γ.sum fun _ m => m) hadd
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl, hβ] at hsum
          omega
        exact ih _ hlt rfl (freeRemoveRight_mem_freeGrading_sub χ hβk hx)
          (freeRemoveRight_mem_halfRadical hrad)

/-- For symmetric `χ`, `freeBraidedAntipode χ` preserves the radical `halfRadical χ`. -/
theorem freeBraidedAntipode_mem_halfRadical {χ : I → I → R} (hχ : ∀ i j, χ i j = χ j i)
    {x : FreeAlgebra R I} (hx : x ∈ halfRadical χ) :
    freeBraidedAntipode χ x ∈ halfRadical χ := by
  classical
  rw [← DirectSum.sum_support_decompose (freeGrading R I) x, map_sum]
  refine Submodule.sum_mem _ fun β _ => ?_
  have hmem : (DirectSum.decompose (freeGrading R I) x β : FreeAlgebra R I) ∈ halfRadical χ :=
    (mem_halfIdeal χ hχ).mp ((isHomogeneous_halfIdeal χ hχ) β ((mem_halfIdeal χ hχ).mpr hx))
  exact freeBraidedAntipode_mem_halfRadical_of_mem hχ (β.sum fun _ m => m) rfl
    (Submodule.coe_mem _) hmem

/-- **Inverse-bicharacter invariance of the radical**: if `χ` is symmetric and
`∀ i j, χ i j * ψ i j = 1`, then the forms `freePairing ψ` and `freePairing χ` have the same
radical `halfRadical ψ = halfRadical χ`. -/
theorem halfRadical_eq_of_mul_eq_one {χ ψ : I → I → R}
    (hχ : ∀ i j, χ i j = χ j i) (hχψ : ∀ i j, χ i j * ψ i j = 1) :
    halfRadical ψ = halfRadical χ := by
  have hψ : ∀ i j, ψ i j = ψ j i := halfBichar_inv_symm hχ hχψ
  have hle : ∀ {χ₁ ψ₁ : I → I → R},
      (∀ i j, χ₁ i j = χ₁ j i) → (∀ i j, χ₁ i j * ψ₁ i j = 1) →
      halfRadical χ₁ ≤ halfRadical ψ₁ := by
    intro χ₁ ψ₁ hχ₁ h₁₂ x hx
    have hψ₁ : ∀ i j, ψ₁ i j = ψ₁ j i := halfBichar_inv_symm hχ₁ h₁₂
    have hu : freeHalfScale (-1 : I → R) (freeBraidedAntipode χ₁ x) ∈ halfRadical ψ₁ := by
      rw [mem_halfRadical] at hx ⊢
      intro z
      rw [freePairing_freeHalfScale_neg_one_freeBraidedAntipode hχ₁ h₁₂, hx]
    have hv : freeBraidedAntipode ψ₁ (freeHalfScale (-1 : I → R)
        (freeHalfScale (-1 : I → R) (freeBraidedAntipode χ₁ x))) ∈ halfRadical ψ₁ :=
      freeBraidedAntipode_mem_halfRadical hψ₁ (freeHalfScale_mem_halfRadical (-1 : I → R) hu)
    have hmul : (-1 : I → R) * (-1 : I → R) = 1 := funext fun _ => by simp
    have h₁₂' : ∀ i j, χ₁ j i * ψ₁ i j = 1 := fun i j => by rw [← hχ₁ i j, h₁₂ i j]
    simpa only [freeHalfScale_freeHalfScale, hmul, freeHalfScale_one, AlgHom.id_apply,
      freeBraidedAntipode_freeBraidedAntipode h₁₂'] using hv
  exact le_antisymm
    (hle hψ (fun i j => mul_comm (ψ i j) (χ i j) ▸ hχψ i j))
    (hle hχ hχψ)

end SkewAndRadicalCompat

end FreeAntipode

/-! ### Descent of the braided antipode and braiding to `Half` -/

section HalfAntipode

section CommRing

variable {R I : Type*} [CommRing R] [DecidableEq I]
  (χ : I → I → R) (hχ : ∀ i j, χ i j = χ j i)

/-- The braided antipode `S : f →ₗ[R] f` descended to the half quantum algebra. -/
def halfBraidedAntipode : Half χ hχ →ₗ[R] Half χ hχ :=
  (LinearMap.ker (halfMk χ hχ).toLinearMap).liftQ
      ((halfMk χ hχ).toLinearMap.comp (freeBraidedAntipode χ)) (fun x hx => by
        rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, halfMk_eq_zero_iff] at hx
        simp [LinearMap.mem_ker, freeBraidedAntipode_mem_halfRadical hχ hx]) ∘ₗ
    ((halfMk χ hχ).toLinearMap.quotKerEquivOfSurjective (halfMk_surjective χ hχ)).symm.toLinearMap

@[simp]
theorem halfBraidedAntipode_halfMk (x : FreeAlgebra R I) :
    halfBraidedAntipode χ hχ (halfMk χ hχ x) = halfMk χ hχ (freeBraidedAntipode χ x) := by
  dsimp only [halfBraidedAntipode, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← AlgHom.toLinearMap_apply (halfMk χ hχ) x,
    LinearMap.quotKerEquivOfSurjective_symm_apply (halfMk χ hχ).toLinearMap
      (halfMk_surjective χ hχ) x,
    Submodule.liftQ_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply]

@[simp]
theorem halfBraidedAntipode_one : halfBraidedAntipode χ hχ 1 = 1 := by
  simpa only [map_one, freeBraidedAntipode_one] using
    halfBraidedAntipode_halfMk χ hχ (1 : FreeAlgebra R I)

@[simp]
theorem halfBraidedAntipode_algebraMap (r : R) :
    halfBraidedAntipode χ hχ (algebraMap R (Half χ hχ) r) = algebraMap R (Half χ hχ) r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, halfBraidedAntipode_one]

@[simp]
theorem halfBraidedAntipode_generator (i : I) :
    halfBraidedAntipode χ hχ (halfGenerator χ hχ i) = -halfGenerator χ hχ i := by
  rw [← halfMk_ι, halfBraidedAntipode_halfMk, freeBraidedAntipode_ι, map_neg]

@[simp]
theorem halfAugmentation_halfBraidedAntipode (x : Half χ hχ) :
    halfAugmentation χ hχ (halfBraidedAntipode χ hχ x) = halfAugmentation χ hχ x := by
  obtain ⟨a, rfl⟩ := halfMk_surjective χ hχ x
  rw [halfBraidedAntipode_halfMk, halfAugmentation_halfMk, halfAugmentation_halfMk,
    algebraMapInv_freeBraidedAntipode]

theorem halfBraidedAntipode_mem_halfGrading {β : I →₀ ℕ} {x : Half χ hχ}
    (hx : x ∈ halfGrading χ hχ β) :
    halfBraidedAntipode χ hχ x ∈ halfGrading χ hχ β := by
  obtain ⟨a, ha, rfl⟩ := (mem_halfGrading_iff χ hχ).mp hx
  rw [halfBraidedAntipode_halfMk]
  exact halfMk_mem_halfGrading χ hχ (freeBraidedAntipode_mem_freeGrading χ ha)

theorem halfBraidedAntipode_halfScale (c : I → R) (x : Half χ hχ) :
    halfBraidedAntipode χ hχ (halfScale χ hχ c x) =
      halfScale χ hχ c (halfBraidedAntipode χ hχ x) := by
  obtain ⟨a, rfl⟩ := halfMk_surjective χ hχ x
  simp [freeBraidedAntipode_freeHalfScale]

/-- **Braided anti-multiplicativity of `halfBraidedAntipode`**:
on homogeneous elements `x ∈ halfGrading α` and `y ∈ halfGrading β`,
`S(x y) = halfBichar χ α β • (S y * S x)`. -/
theorem halfBraidedAntipode_mul_of_mem {α β : I →₀ ℕ} {x y : Half χ hχ}
    (hx : x ∈ halfGrading χ hχ α) (hy : y ∈ halfGrading χ hχ β) :
    halfBraidedAntipode χ hχ (x * y) =
      halfBichar χ α β • (halfBraidedAntipode χ hχ y * halfBraidedAntipode χ hχ x) := by
  obtain ⟨a, ha, rfl⟩ := (mem_halfGrading_iff χ hχ).mp hx
  obtain ⟨b, hb, rfl⟩ := (mem_halfGrading_iff χ hχ).mp hy
  rw [← map_mul, halfBraidedAntipode_halfMk, freeBraidedAntipode_mul_of_mem χ ha hb, map_smul,
    map_mul, halfBraidedAntipode_halfMk, halfBraidedAntipode_halfMk]

theorem halfRemoveRight_halfBraidedAntipode (k : I) (x : Half χ hχ) :
    halfRemoveRight χ hχ k (halfBraidedAntipode χ hχ x) =
      -halfScale χ hχ (χ k) (halfBraidedAntipode χ hχ (halfRemove χ hχ k x)) := by
  obtain ⟨a, rfl⟩ := halfMk_surjective χ hχ x
  simp [freeRemoveRight_freeBraidedAntipode hχ]

theorem halfRemove_halfBraidedAntipode (k : I) (x : Half χ hχ) :
    halfRemove χ hχ k (halfBraidedAntipode χ hχ x) =
      -halfScale χ hχ (χ k) (halfBraidedAntipode χ hχ (halfRemoveRight χ hχ k x)) := by
  obtain ⟨a, rfl⟩ := halfMk_surjective χ hχ x
  simp [freeRemove_freeBraidedAntipode hχ]

/-- The descended braided tensor flip `τ : f ⊗_χ f →ₗ[R] f ⊗_χ f` sending `a ⊗ₜ b`
(for homogeneous `a ∈ halfGrading α` and `b ∈ halfGrading β`) to `halfBichar χ α β • (b ⊗ₜ a)`. -/
def halfBraidedFlip :
    BraidedTensorProduct R (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ) →ₗ[R]
      BraidedTensorProduct R (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ) :=
  gradedBraidedFlip (halfGrading χ hχ) χ

theorem halfBraidedFlip_tmul_of_mem {α β : I →₀ ℕ} {a b : Half χ hχ}
    (ha : a ∈ halfGrading χ hχ α) (hb : b ∈ halfGrading χ hχ β) :
    halfBraidedFlip χ hχ
        (BraidedTensorProduct.tmul (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ) a b) =
      halfBichar χ α β •
        BraidedTensorProduct.tmul (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ) b a :=
  gradedBraidedFlip_tmul_of_mem (halfGrading χ hχ) χ ha hb

@[simp]
theorem halfBraidedFlip_tmul_one (a : Half χ hχ) :
    halfBraidedFlip χ hχ
        (BraidedTensorProduct.tmul (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ) a 1) =
      BraidedTensorProduct.tmul (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ) 1 a := by
  induction a using DirectSum.Decomposition.inductionOn (halfGrading χ hχ) with
  | zero => simp
  | add x y hx hy => simp [BraidedTensorProduct.add_tmul, BraidedTensorProduct.tmul_add, hx, hy]
  | @homogeneous α a =>
    rw [halfBraidedFlip_tmul_of_mem χ hχ a.property (SetLike.one_mem_graded (halfGrading χ hχ))]
    simp

@[simp]
theorem halfBraidedFlip_one_tmul (b : Half χ hχ) :
    halfBraidedFlip χ hχ
        (BraidedTensorProduct.tmul (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ) 1 b) =
      BraidedTensorProduct.tmul (halfGrading χ hχ) (halfGrading χ hχ) (halfBichar χ) b 1 := by
  induction b using DirectSum.Decomposition.inductionOn (halfGrading χ hχ) with
  | zero => simp
  | add x y hx hy => simp [BraidedTensorProduct.tmul_add, BraidedTensorProduct.add_tmul, hx, hy]
  | @homogeneous β b =>
    rw [halfBraidedFlip_tmul_of_mem χ hχ (SetLike.one_mem_graded (halfGrading χ hχ)) b.property]
    simp

@[simp]
theorem halfBraidedFlip_one : halfBraidedFlip χ hχ 1 = 1 := by
  rw [← BraidedTensorProduct.tmul_one_one, halfBraidedFlip_one_tmul]

variable {χ hχ}

/-- For symmetric `χ` and `ψ` satisfying `∀ i j, χ i j * ψ i j = 1`, `Half χ hχ` and
`Half ψ hψ` are canonically isomorphic as `R`-algebras via the identity on generators. -/
def halfEquivOfMulEqOne {ψ : I → I → R} (hψ : ∀ i j, ψ i j = ψ j i)
    (hχψ : ∀ i j, χ i j * ψ i j = 1) : Half χ hχ ≃ₐ[R] Half ψ hψ :=
  AlgEquiv.ofAlgHom
    (halfLift χ hχ (halfMk ψ hψ) fun x hx => by
      rw [halfMk_eq_zero_iff, halfRadical_eq_of_mul_eq_one hχ hχψ]
      exact hx)
    (halfLift ψ hψ (halfMk χ hχ) fun x hx => by
      rw [halfMk_eq_zero_iff, ← halfRadical_eq_of_mul_eq_one hχ hχψ]
      exact hx)
    (by ext i; simp)
    (by ext i; simp)

@[simp]
theorem halfEquivOfMulEqOne_halfMk {ψ : I → I → R} (hψ : ∀ i j, ψ i j = ψ j i)
    (hχψ : ∀ i j, χ i j * ψ i j = 1) (x : FreeAlgebra R I) :
    halfEquivOfMulEqOne hψ hχψ (halfMk χ hχ x) = halfMk ψ hψ x := by
  simp [halfEquivOfMulEqOne]

@[simp]
theorem halfEquivOfMulEqOne_symm_halfMk {ψ : I → I → R} (hψ : ∀ i j, ψ i j = ψ j i)
    (hχψ : ∀ i j, χ i j * ψ i j = 1) (x : FreeAlgebra R I) :
    (halfEquivOfMulEqOne hψ hχψ).symm (halfMk ψ hψ x) = halfMk χ hχ x := by
  simp [halfEquivOfMulEqOne]

/-- When `χ` is symmetric and `ψ` satisfies `∀ i j, χ i j * ψ i j = 1`,
`halfBraidedAntipode χ hχ` is a linear equivalence with inverse conjugated by
`halfEquivOfMulEqOne`. -/
def halfBraidedAntipodeEquiv {ψ : I → I → R} (hχψ : ∀ i j, χ i j * ψ i j = 1) :
    Half χ hχ ≃ₗ[R] Half χ hχ :=
  let hψ := halfBichar_inv_symm hχ hχψ
  let e := halfEquivOfMulEqOne (χ := χ) (hχ := hχ) hψ hχψ
  LinearEquiv.ofLinearMap (halfBraidedAntipode χ hχ)
    (e.symm.toLinearMap ∘ₗ halfBraidedAntipode ψ hψ ∘ₗ e.toLinearMap)
    (by
      ext x
      obtain ⟨a, rfl⟩ := halfMk_surjective χ hχ x
      have hswap : ∀ i j, ψ j i * χ i j = 1 := fun i j => by
        rw [hψ j i, mul_comm, hχψ i j]
      simp [e, freeBraidedAntipode_freeBraidedAntipode hswap])
    (by
      ext x
      obtain ⟨a, rfl⟩ := halfMk_surjective χ hχ x
      have hswap : ∀ i j, χ j i * ψ i j = 1 := fun i j => by
        rw [hχ j i, hχψ i j]
      simp [e, freeBraidedAntipode_freeBraidedAntipode hswap])

@[simp]
theorem halfBraidedAntipodeEquiv_apply {ψ : I → I → R} (hχψ : ∀ i j, χ i j * ψ i j = 1)
    (x : Half χ hχ) :
    halfBraidedAntipodeEquiv (hχ := hχ) hχψ x = halfBraidedAntipode χ hχ x :=
  (rfl)

/-- If every entry `χ i j` is a unit, then `halfBraidedAntipode χ hχ` is bijective. -/
theorem halfBraidedAntipode_bijective_of_isUnit (hχu : ∀ i j, IsUnit (χ i j)) :
    Function.Bijective (halfBraidedAntipode χ hχ) := by
  let ψ : I → I → R := fun i j => ↑(hχu i j).unit⁻¹
  have hχψ : ∀ i j, χ i j * ψ i j = 1 := fun i j => (hχu i j).mul_val_inv
  exact (halfBraidedAntipodeEquiv (hχ := hχ) hχψ).bijective

end CommRing

section Field

variable {K I : Type*} [Field K] [DecidableEq I]
  (χ : I → I → K) (hχ : ∀ i j, χ i j = χ j i)

/-- **Left antipode convolution identity on `Half`**:
`μ ((S ⊗ id) (r x)) = ε(x) • 1`. -/
theorem mul_comp_halfBraidedAntipode_rTensor_halfDelta (x : Half χ hχ) :
    LinearMap.mul' K (Half χ hχ)
        ((halfBraidedAntipode χ hχ).rTensor (Half χ hχ) (halfDelta χ hχ x).toTensorProduct) =
      algebraMap K (Half χ hχ) (halfAugmentation χ hχ x) := by
  obtain ⟨a, rfl⟩ := halfMk_surjective χ hχ x
  rw [halfDelta_halfMk, halfAugmentation_halfMk]
  set u := freeHalfDelta χ a
  have hcompat :
      LinearMap.mul' K (Half χ hχ)
          ((halfBraidedAntipode χ hχ).rTensor (Half χ hχ)
            (BraidedTensorProduct.mapGraded (halfBichar χ)
              (halfMkGraded χ hχ) (halfMkGraded χ hχ) u).toTensorProduct) =
        halfMk χ hχ
          (LinearMap.mul' K (FreeAlgebra K I)
            ((freeBraidedAntipode χ).rTensor (FreeAlgebra K I) u.toTensorProduct)) := by
    induction u using BraidedTensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ => simp only [map_add, BraidedTensorProduct.toTensorProduct_add]; rw [h₁, h₂]
    | tmul p q =>
      simp [BraidedTensorProduct.mapGraded_tmul, halfMkGraded_apply]
  rw [hcompat, mul_comp_freeBraidedAntipode_rTensor_freeHalfDelta, AlgHom.commutes]

/-- **Right antipode convolution identity on `Half`**:
`μ ((id ⊗ S) (r x)) = ε(x) • 1`. -/
theorem mul_comp_halfBraidedAntipode_lTensor_halfDelta (x : Half χ hχ) :
    LinearMap.mul' K (Half χ hχ)
        ((halfBraidedAntipode χ hχ).lTensor (Half χ hχ) (halfDelta χ hχ x).toTensorProduct) =
      algebraMap K (Half χ hχ) (halfAugmentation χ hχ x) := by
  obtain ⟨a, rfl⟩ := halfMk_surjective χ hχ x
  rw [halfDelta_halfMk, halfAugmentation_halfMk]
  set u := freeHalfDelta χ a
  have hcompat :
      LinearMap.mul' K (Half χ hχ)
          ((halfBraidedAntipode χ hχ).lTensor (Half χ hχ)
            (BraidedTensorProduct.mapGraded (halfBichar χ)
              (halfMkGraded χ hχ) (halfMkGraded χ hχ) u).toTensorProduct) =
        halfMk χ hχ
          (LinearMap.mul' K (FreeAlgebra K I)
            ((freeBraidedAntipode χ).lTensor (FreeAlgebra K I) u.toTensorProduct)) := by
    induction u using BraidedTensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ => simp only [map_add, BraidedTensorProduct.toTensorProduct_add]; rw [h₁, h₂]
    | tmul p q =>
      simp [BraidedTensorProduct.mapGraded_tmul, halfMkGraded_apply]
  rw [hcompat, mul_comp_freeBraidedAntipode_lTensor_freeHalfDelta, AlgHom.commutes]

private theorem halfBraidedFlip_mapGraded
    (u : BraidedTensorProduct K (freeGrading K I) (freeGrading K I) (halfBichar χ)) :
    BraidedTensorProduct.mapGraded (halfBichar χ) (halfMkGraded χ hχ) (halfMkGraded χ hχ)
        (freeBraidedFlip χ u) =
      halfBraidedFlip χ hχ
        (BraidedTensorProduct.mapGraded (halfBichar χ) (halfMkGraded χ hχ)
          (halfMkGraded χ hχ) u) :=
  mapGraded_comp_gradedBraidedFlip χ (halfMkGraded χ hχ) u

/-- **Braided coalgebra anti-multiplicativity of `halfBraidedAntipode`**:
`r (S x) = (S ⊗ S) (τ (r x))`. -/
theorem halfDelta_halfBraidedAntipode (x : Half χ hχ) :
    halfDelta χ hχ (halfBraidedAntipode χ hχ x) =
      (BraidedTensorProduct.ofLinearEquiv (halfGrading χ hχ) (halfGrading χ hχ)
        (halfBichar χ)).toLinearMap
        (TensorProduct.map (halfBraidedAntipode χ hχ) (halfBraidedAntipode χ hχ)
          (halfBraidedFlip χ hχ (halfDelta χ hχ x)).toTensorProduct) := by
  obtain ⟨a, rfl⟩ := halfMk_surjective χ hχ x
  rw [halfBraidedAntipode_halfMk, halfDelta_halfMk, halfDelta_halfMk,
    freeHalfDelta_freeBraidedAntipode, ← halfBraidedFlip_mapGraded χ hχ]
  set v := freeBraidedFlip χ (freeHalfDelta χ a)
  induction v using BraidedTensorProduct.inductionOn with
  | add v₁ v₂ h₁ h₂ => simp only [map_add, BraidedTensorProduct.toTensorProduct_add]; rw [h₁, h₂]
  | tmul p q =>
    simp [BraidedTensorProduct.mapGraded_tmul, halfMkGraded_apply]

end Field

end HalfAntipode

end TauCeti
