/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.OperatorMean
import Mathlib.Algebra.Order.Star.Conjugate
import TauCeti.Analysis.Matrix.OperatorJensen
import TauCeti.Analysis.Matrix.OperatorMonotone.ChoiDavisJensen
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt.Basic

/-!
# Operator perspectives

For a real function `f` and positive definite matrices `C` and `D`, the operator perspective of
`f` at `(C, D)` is `D^(1/2) f(D^(-1/2) C D^(-1/2)) D^(1/2)`, which is the operator mean
`TauCeti.opMean f D C`.

## Main results

* `TauCeti.IsOperatorConvexOn.opMean_sum_smul_le`: for `f` operator convex on `(0, ∞)` and
  weights `θ j ≥ 0`, `opMean f (∑ θ j • D j) (∑ θ j • C j) ≤ ∑ θ j • opMean f (D j) (C j)`.
* `TauCeti.isOperatorConvexOn_Ioi_iff_opMean`: the Effros–Ebadian–Nikoufar–Gharakhanlu theorem,
  `f` is operator convex on `(0, ∞)` iff its operator perspective is jointly convex on pairs of
  positive definite matrices of every size.
* `TauCeti.isOperatorConvexOn_mul_comp_inv_iff`: the transpose `x ↦ x * f x⁻¹` is operator convex on
  `(0, ∞)` iff `f` is.
* `TauCeti.opMean_map_le_map_opMean`: for `f` operator convex on `(0, ∞)`, a positive linear
  map `Φ` and positive definite `A`, `B` with `Φ A` positive definite,
  `opMean f (Φ A) (Φ B) ≤ Φ (opMean f A B)`.
* `TauCeti.IsOperatorConcaveOn.sum_smul_opMean_le`, `TauCeti.IsOperatorConcaveOn.map_opMean_le`: the
  reversed inequalities for `f` operator concave on `(0, ∞)`.

## Implementation notes

Joint convexity is Simon's proof: with `D = ∑ θ j • D j`, the matrices
`K j = √(θ j) • D j ^ (1/2) D ^ (-1/2)` satisfy `∑ (K j)ᴴ K j = 1`, and the Jensen operator
inequality `TauCeti.IsOperatorConvexOn.cfc_sum_conjTranspose_mul_mul_le` for the matrices
`D j ^ (-1/2) C j D j ^ (-1/2)`, conjugated by `D ^ (1/2)`, is the claim. The converse takes
`D₀ = D₁ = 1`, where the operator perspective is `cfc f C`.

For positive maps, with `X = A ^ (-1/2) B A ^ (-1/2)`, the map
`Ψ Y = (Φ A) ^ (-1/2) Φ (A ^ (1/2) Y A ^ (1/2)) (Φ A) ^ (-1/2)` is positive and unital, and
`Ψ X = (Φ A) ^ (-1/2) Φ B (Φ A) ^ (-1/2)`. The Choi–Davis–Jensen inequality
`TauCeti.IsOperatorConvexOn.cfc_map_le_map_cfc` gives `f (Ψ X) ≤ Ψ (f X)`, and conjugating by
`(Φ A) ^ (1/2)` gives the claim.

## References

* B. Simon, *Loewner's Theorem on Monotone Matrix Functions*, Grundlehren der mathematischen
  Wissenschaften 354, Springer, 2019, Theorem 39.1, p. 393.
-/

public section

open CFC Matrix Ring Set
open scoped MatrixOrder ComplexOrder

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ℝ → ℝ}

/-- The joint convexity of the operator perspective when `∑ θ j • D j` is strictly positive. -/
private theorem opMean_sum_smul_le_of_isStrictlyPositive (hf : IsOperatorConvexOn f (Ioi 0))
    {J : Type*} [Fintype J] {θ : J → ℝ} (hθ : ∀ j, 0 ≤ θ j) {C D : J → Matrix ι ι ℂ}
    (hC : ∀ j, (C j).PosDef) (hD : ∀ j, (D j).PosDef)
    (hDs : IsStrictlyPositive (∑ j, θ j • D j)) :
    opMean f (∑ j, θ j • D j) (∑ j, θ j • C j) ≤ ∑ j, θ j • opMean f (D j) (C j) := by
  -- `K j = √(θ j) • √(D j) * √(∑ θ j • D j)⁻¹` conjugates by `√(D j)`, scales by `θ j` and
  -- conjugates by `√(∑ θ j • D j)⁻¹`.
  set K : J → Matrix ι ι ℂ := fun j ↦ √(θ j) • (sqrt (D j) * sqrt (∑ j, θ j • D j)⁻¹ʳ)
  have hst (X : Matrix ι ι ℂ) : star (sqrt X) = sqrt X := (sqrt_nonneg X).isSelfAdjoint.star_eq
  have hconj (j : J) (Y : Matrix ι ι ℂ) :
      (K j)ᴴ * Y * K j = θ j • conjSqrt (∑ j, θ j • D j)⁻¹ʳ (conjSqrt (D j) Y) := by
    simp only [K, conjSqrt_apply, ← star_eq_conjTranspose, star_smul, star_trivial, star_mul,
      hst, smul_mul_assoc, mul_smul_comm, smul_smul, Real.mul_self_sqrt (hθ j), mul_assoc]
  have hsum (Y : J → Matrix ι ι ℂ) : ∑ j, θ j • conjSqrt (∑ j, θ j • D j)⁻¹ʳ (Y j) =
      conjSqrt (∑ j, θ j • D j)⁻¹ʳ (∑ j, θ j • Y j) := by
    simp only [map_sum, map_smul]
  have hK : ∑ j, (K j)ᴴ * K j = 1 := by
    have h1 (j : J) : (K j)ᴴ * K j = θ j • conjSqrt (∑ j, θ j • D j)⁻¹ʳ (D j) := by
      simpa only [mul_one, conjSqrt_one _ (hD j).posSemidef.nonneg] using hconj j 1
    rw [Finset.sum_congr rfl fun j _ ↦ h1 j, hsum, conjSqrt_ringInverse_self _ hDs]
  -- The Jensen operator inequality for the strictly positive `conjSqrt (D j)⁻¹ (C j)`.
  have hJ := hf.cfc_sum_conjTranspose_mul_mul_le
    (fun j ↦ (isStrictlyPositive_conjSqrt_ringInverse (hD j).isStrictlyPositive
      (hC j).isStrictlyPositive).isSelfAdjoint.isHermitian)
    (fun j ↦ spectrum_conjSqrt_ringInverse_subset_Ioi (hD j).isStrictlyPositive
      (hC j).isStrictlyPositive) hK
  simp only [hconj, conjSqrt_conjSqrt_ringInverse _ _ (hD _).isStrictlyPositive, hsum,
    ← opMean_def] at hJ
  rw [opMean_def]
  exact (conjSqrt_le_iff hDs).2 hJ

/-- **Joint convexity of the operator perspective.** For `f` operator convex on `(0, ∞)`,
positive definite `C j` and `D j` and weights `θ j ≥ 0`,
`opMean f (∑ θ j • D j) (∑ θ j • C j) ≤ ∑ θ j • opMean f (D j) (C j)`. -/
theorem IsOperatorConvexOn.opMean_sum_smul_le (hf : IsOperatorConvexOn f (Ioi 0)) {J : Type*}
    [Fintype J] {θ : J → ℝ} (hθ : ∀ j, 0 ≤ θ j) {C D : J → Matrix ι ι ℂ}
    (hC : ∀ j, (C j).PosDef) (hD : ∀ j, (D j).PosDef) :
    opMean f (∑ j, θ j • D j) (∑ j, θ j • C j) ≤ ∑ j, θ j • opMean f (D j) (C j) := by
  classical
  -- If every weight vanishes, both sides are `0`.
  by_cases hθ0 : ∀ j, θ j = 0
  · simp [hθ0]
  obtain ⟨j₀, hj₀⟩ := not_forall.1 hθ0
  refine opMean_sum_smul_le_of_isStrictlyPositive hf hθ hC hD (PosDef.isStrictlyPositive ?_)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  exact ((hD j₀).smul (lt_of_le_of_ne (hθ j₀) (Ne.symm hj₀))).add_posSemidef
    (posSemidef_sum _ fun j _ ↦ (hD j).posSemidef.smul (hθ j))

/-- **Joint concavity of the operator perspective.** For `f` operator concave on `(0, ∞)`,
positive definite `C j` and `D j` and weights `θ j ≥ 0`,
`∑ θ j • opMean f (D j) (C j) ≤ opMean f (∑ θ j • D j) (∑ θ j • C j)`. -/
theorem IsOperatorConcaveOn.sum_smul_opMean_le (hf : IsOperatorConcaveOn f (Ioi 0)) {J : Type*}
    [Fintype J] {θ : J → ℝ} (hθ : ∀ j, 0 ≤ θ j) {C D : J → Matrix ι ι ℂ}
    (hC : ∀ j, (C j).PosDef) (hD : ∀ j, (D j).PosDef) :
    ∑ j, θ j • opMean f (D j) (C j) ≤ opMean f (∑ j, θ j • D j) (∑ j, θ j • C j) := by
  simpa only [opMean_neg, smul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] using
    (isOperatorConcaveOn_iff.1 hf).opMean_sum_smul_le hθ hC hD

/-- **The Effros–Ebadian–Nikoufar–Gharakhanlu theorem.** `f` is operator convex on `(0, ∞)` iff
its operator perspective `(C, D) ↦ D^(1/2) f(D^(-1/2) C D^(-1/2)) D^(1/2) = opMean f D C` is
jointly convex on pairs of positive definite matrices of every size. -/
theorem isOperatorConvexOn_Ioi_iff_opMean :
    IsOperatorConvexOn f (Ioi 0) ↔
      ∀ (n : ℕ) (C₀ C₁ D₀ D₁ : Matrix (Fin n) (Fin n) ℂ), C₀.PosDef → C₁.PosDef → D₀.PosDef →
        D₁.PosDef → ∀ t ∈ Icc (0 : ℝ) 1,
          opMean f ((1 - t) • D₀ + t • D₁) ((1 - t) • C₀ + t • C₁) ≤
            (1 - t) • opMean f D₀ C₀ + t • opMean f D₁ C₁ := by
  refine ⟨fun hf n C₀ C₁ D₀ D₁ hC₀ hC₁ hD₀ hD₁ t ht ↦ ?_, fun h ↦ isOperatorConvexOn_iff.2 fun n ↦
    isMatrixConvexOn_iff.2 fun A B hA hB hAI hBI t ht ↦ ?_⟩
  · simpa [Fin.sum_univ_two] using hf.opMean_sum_smul_le (θ := ![1 - t, t])
      (Fin.forall_fin_two.2 ⟨sub_nonneg.2 ht.2, ht.1⟩) (C := ![C₀, C₁]) (D := ![D₀, D₁])
      (Fin.forall_fin_two.2 ⟨hC₀, hC₁⟩) (Fin.forall_fin_two.2 ⟨hD₀, hD₁⟩)
  -- The converse at `D₀ = D₁ = 1`, where `opMean f 1 C = cfc f C`.
  have hpd {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian) (hXI : spectrum ℝ X ⊆ Ioi 0) :
      X.PosDef :=
    ((StarOrderedRing.isStrictlyPositive_iff_spectrum_pos X hX.isSelfAdjoint).2 hXI).posDef
  simpa [← add_smul] using h n A B 1 1 (hpd hA hAI) (hpd hB hBI) PosDef.one PosDef.one t ht

/-- **Operator convexity of the transpose.** For every function `f`, its transpose `x ↦ x * f x⁻¹`
is operator convex on `(0, ∞)` iff `f` is operator convex on `(0, ∞)`: the operator perspective of
the transpose is that of `f` with the two arguments exchanged. -/
theorem isOperatorConvexOn_mul_comp_inv_iff :
    IsOperatorConvexOn (fun x ↦ x * f x⁻¹) (Ioi 0) ↔ IsOperatorConvexOn f (Ioi 0) := by
  have hs {n : ℕ} {C D : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosDef) (hD : D.PosDef) :
      opMean f D C = opMean (fun x ↦ x * f x⁻¹) C D :=
    opMean_swap f hC.isStrictlyPositive hD.isStrictlyPositive
  rw [isOperatorConvexOn_Ioi_iff_opMean, isOperatorConvexOn_Ioi_iff_opMean]
  constructor <;> intro h n C₀ C₁ D₀ D₁ hC₀ hC₁ hD₀ hD₁ t ht <;>
    have h := h n D₀ D₁ C₀ C₁ hD₀ hD₁ hC₀ hC₁ t ht <;>
    have hC := hC₀.one_sub_smul_add_smul hC₁ ht <;>
    have hD := hD₀.one_sub_smul_add_smul hD₁ ht
  · rwa [hs hC hD, hs hC₀ hD₀, hs hC₁ hD₁]
  · rwa [← hs hD hC, ← hs hD₀ hC₀, ← hs hD₁ hC₁]

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **The operator perspective under positive maps.** For `f` operator convex on `(0, ∞)`, a
positive linear map `Φ` and positive definite `A`, `B` with `Φ A` positive definite,
`opMean f (Φ A) (Φ B) ≤ Φ (opMean f A B)`. -/
theorem opMean_map_le_map_opMean (hf : IsOperatorConvexOn f (Ioi 0))
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hΦ : ∀ X, X.PosSemidef → (Φ X).PosSemidef)
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) (hΦA : (Φ A).PosDef) :
    opMean f (Φ A) (Φ B) ≤ Φ (opMean f A B) := by
  have hA' := hA.isStrictlyPositive
  have hΦA' := hΦA.isStrictlyPositive
  -- `Φ` as a positive map. `PositiveLinearMap.mk₀` has no apply lemma in Mathlib; it keeps the
  -- underlying linear map, so `Φp X = Φ X` holds by `rfl`.
  let Φp : Matrix n n ℂ →ₚ[ℂ] Matrix m m ℂ :=
    PositiveLinearMap.mk₀ Φ fun X hX ↦ (hΦ X (nonneg_iff_posSemidef.1 hX)).nonneg
  have hΦp (X : Matrix n n ℂ) : Φp X = Φ X := rfl
  -- The positive unital map `Ψ Y = conjSqrt (Φ A)⁻¹ (Φ (conjSqrt A Y))`, built from Mathlib's
  -- ℂ-linear conjugations because `conjSqrt` is only ℝ-linear.
  let Ψ : Matrix n n ℂ →ₚ[ℂ] Matrix m m ℂ :=
    (StarOrderedRing.conjPositiveLinearMap ℂ (sqrt (Φ A)⁻¹ʳ)).comp
      (Φp.comp (StarOrderedRing.conjPositiveLinearMap ℂ (sqrt A)))
  have hΨ (Y : Matrix n n ℂ) : Ψ Y = conjSqrt (Φ A)⁻¹ʳ (Φ (conjSqrt A Y)) := by
    simp [Ψ, hΦp, conjSqrt_apply, LinearMap.mulLeftRight_apply, (sqrt_nonneg A).star_eq,
      (sqrt_nonneg (Φ A)⁻¹ʳ).star_eq]
  have hΨ1 : Ψ 1 = 1 := by
    rw [hΨ, conjSqrt_one A hA'.nonneg, conjSqrt_ringInverse_self (Φ A) hΦA']
  -- Choi–Davis–Jensen for `X = conjSqrt A⁻¹ B`, then conjugation by `√(Φ A)`.
  have h := hf.cfc_map_le_map_cfc Ψ hΨ1
    (isStrictlyPositive_conjSqrt_ringInverse hA' hB.isStrictlyPositive).isSelfAdjoint.isHermitian
    (spectrum_conjSqrt_ringInverse_subset_Ioi hA' hB.isStrictlyPositive)
  rw [hΨ, hΨ, conjSqrt_conjSqrt_ringInverse A B hA'] at h
  rw [opMean_def, opMean_def]
  exact (conjSqrt_le_iff hΦA').2 h

/-- **Operator concave perspectives under positive maps.** For `f` operator concave on `(0, ∞)`, a
positive linear map `Φ` and positive definite `A`, `B` with `Φ A` positive definite,
`Φ (opMean f A B) ≤ opMean f (Φ A) (Φ B)`. -/
theorem IsOperatorConcaveOn.map_opMean_le (hf : IsOperatorConcaveOn f (Ioi 0))
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hΦ : ∀ X, X.PosSemidef → (Φ X).PosSemidef)
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) (hΦA : (Φ A).PosDef) :
    Φ (opMean f A B) ≤ opMean f (Φ A) (Φ B) := by
  simpa only [opMean_neg, map_neg, neg_le_neg_iff] using
    opMean_map_le_map_opMean (isOperatorConcaveOn_iff.1 hf) Φ hΦ hA hB hΦA

end TauCeti
