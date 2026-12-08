/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Coefficient
public import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Euclidean.Dual
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Weights whose logarithm has unbounded gradient

Conjugating the second-order operator `∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼ + bⁱ ∂ᵢ + c` on `ℝⁿ = EuclideanSpace ℝ ι` by
a weight `w = exp ℓ` keeps the principal coefficients and replaces `c` by the potential

`c_w = c + ∑ᵢⱼ aⁱʲ (∂ᵢ∂ⱼℓ + ∂ᵢℓ ∂ⱼℓ) + ∑ᵢ bⁱ ∂ᵢℓ`

(`TauCeti.PDE.exp_mul_sum_mul_fderiv_fderiv_add_fderiv_add_mul_eq`, and
`TauCeti.ParabolicC2HolderSpace.exp_mul_euclideanParabolicOperatorL_eq` for the parabolic
operator). The theory of spatially weighted parabolic Hölder classes assumes that the first and
second partial derivatives of `ℓ` are bounded, so that `c_w` is again a bounded coefficient. This
file shows that the bound on the gradient cannot be dropped. For uniformly elliptic bounded
coefficients and a Hessian of `ℓ` with bounded entries, `c_w` is bounded above exactly when the
gradient of `ℓ` is bounded, since the term `∑ᵢⱼ aⁱʲ ∂ᵢℓ ∂ⱼℓ` is at least `λ ‖∇ℓ‖²`.

The weight `w = exp ‖x‖²` is the basic example. Its logarithm has the constant Hessian `2 I`
and the gradient `2 x`, and its conjugated potential is `c + 2 tr a + 4 ∑ᵢⱼ aⁱʲ xᵢ xⱼ + 2 ⟪x, b⟫`,
which contains `4 a x²` on the line. This potential is unbounded above at every time at which `a`
is uniformly elliptic, and no bounded Hölder functions are the partial derivatives of `‖x‖²`, so
the weighted Schauder estimate `TauCeti.ParabolicC2HolderSpace.exists_norm_le_of_eq_exp_mul`,
whose constant depends on a bound for these partial derivatives, does not apply to this weight.

## Main declarations

* `TauCeti.PDE.mul_norm_sq_sub_le_add_sum_sum_mul_add_apply` and
  `TauCeti.PDE.add_sum_sum_mul_add_apply_le`: pointwise lower and upper bounds for the conjugated
  potential in terms of `‖∇ℓ‖`.
* `TauCeti.PDE.bddAbove_range_add_sum_sum_mul_add_fderiv_iff`: for uniformly elliptic bounded
  coefficients and `ℓ` with bounded second derivatives, the conjugated potential is bounded
  above if and only if `∇ℓ` is bounded.
* `TauCeti.ParabolicC2HolderSpace.bddAbove_range_add_sum_sum_mul_add_sum_mul_iff`: the same for
  the parabolic Hölder coefficients at a fixed time.
* `TauCeti.PDE.not_exists_holderSpace_forall_fderiv_eq`: if `∇ℓ` is unbounded, the partial
  derivatives of `ℓ` are not bounded Hölder functions.
* `TauCeti.PDE.add_sum_sum_mul_add_fderiv_norm_sq`: the conjugated potential of `exp ‖x‖²`.
* `TauCeti.ParabolicC2HolderSpace.not_bddAbove_range_add_sum_sum_mul_add_sum_mul_norm_sq` and
  `TauCeti.PDE.not_exists_holderSpace_forall_fderiv_norm_sq_eq`: the weight `exp ‖x‖²` is
  excluded.

## References

* A. Friedman, *Partial Differential Equations of Parabolic Type*, Chapter 2 (the substitution
  `u = w v` by a positive weight).
-/

public section

noncomputable section

namespace TauCeti

open Set Matrix ParabolicSpaceTime RealInnerProductSpace
open scoped NNReal

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `|∑ᵢⱼ Aᵢⱼ H(eᵢ, eⱼ)| ≤ (∑ᵢⱼ |Aᵢⱼ|) L` when every `|H(eᵢ, eⱼ)| ≤ L`. -/
private theorem abs_sum_sum_mul_le (A : Matrix ι ι ℝ)
    (H : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) {L : ℝ}
    (hH : ∀ i j, |H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ L) :
    |∑ i, ∑ j, A i j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      (∑ i, ∑ j, |A i j|) * L := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hH i j) (abs_nonneg _)

/-- **Lower bound for the conjugated potential.** Let `λ ‖ξ‖² ≤ ξᵀ A ξ` for every `ξ`, and let the
second-derivative values satisfy `|H(eᵢ, eⱼ)| ≤ L`. Then the potential
`c + ∑ᵢⱼ Aᵢⱼ (H(eᵢ, eⱼ) + φ(eᵢ) φ(eⱼ)) + φ(b)` of the operator with coefficients `A`, `b`, `c`
conjugated by a weight with gradient `φ` and Hessian `H` is at least
`λ ‖φ‖² - ‖b‖ ‖φ‖ + c - (∑ᵢⱼ |Aᵢⱼ|) L`. -/
theorem mul_norm_sq_sub_le_add_sum_sum_mul_add_apply {A : Matrix ι ι ℝ} {lam : ℝ}
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (b : EuclideanSpace ℝ ι) (c : ℝ) (φ : EuclideanSpace ℝ ι →L[ℝ] ℝ)
    {H : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ} {L : ℝ}
    (hH : ∀ i j, |H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ L) :
    lam * ‖φ‖ ^ 2 - ‖b‖ * ‖φ‖ + c - (∑ i, ∑ j, |A i j|) * L ≤
      c + ∑ i, ∑ j, A i j * (H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        φ (EuclideanSpace.single i 1) * φ (EuclideanSpace.single j 1)) + φ b := by
  have hq := hA ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm φ)
  rw [LinearIsometryEquiv.norm_map, toQuadraticForm'_toDual_symm] at hq
  have hH' := neg_abs_le (∑ i, ∑ j, A i j * H (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1))
  have hφ : -(‖b‖ * ‖φ‖) ≤ φ b := by
    have := (abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (φ.le_opNorm b))).1
    linarith [mul_comm ‖φ‖ ‖b‖]
  simp only [mul_add, Finset.sum_add_distrib]
  linarith [abs_sum_sum_mul_le A H hH]

/-- **Upper bound for the conjugated potential.** If the second-derivative values satisfy
`|H(eᵢ, eⱼ)| ≤ L`, the potential `c + ∑ᵢⱼ Aᵢⱼ (H(eᵢ, eⱼ) + φ(eᵢ) φ(eⱼ)) + φ(b)` is at most
`c + (∑ᵢⱼ |Aᵢⱼ|) (L + ‖φ‖²) + ‖b‖ ‖φ‖`. -/
theorem add_sum_sum_mul_add_apply_le (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ)
    (φ : EuclideanSpace ℝ ι →L[ℝ] ℝ)
    {H : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ} {L : ℝ}
    (hH : ∀ i j, |H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ L) :
    c + ∑ i, ∑ j, A i j * (H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        φ (EuclideanSpace.single i 1) * φ (EuclideanSpace.single j 1)) + φ b ≤
      c + (∑ i, ∑ j, |A i j|) * (L + ‖φ‖ ^ 2) + ‖b‖ * ‖φ‖ := by
  have hq := A.toQuadraticForm'_le_sum_abs_mul_sq
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm φ)
  rw [LinearIsometryEquiv.norm_map, toQuadraticForm'_toDual_symm] at hq
  have hH' := le_abs_self (∑ i, ∑ j, A i j * H (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1))
  have hφ : φ b ≤ ‖b‖ * ‖φ‖ := by
    have := (abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (φ.le_opNorm b))).2
    linarith [mul_comm ‖φ‖ ‖b‖]
  simp only [mul_add, Finset.sum_add_distrib]
  linarith [abs_sum_sum_mul_le A H hH]

/-- **The conjugated potential is bounded exactly when the gradient is.** Let `A`, `b`, `c` be
coefficients on `ℝⁿ` with `|Aᵢⱼ| ≤ K`, `‖b‖ ≤ K` and `|c| ≤ K`, uniformly elliptic with constant
`λ > 0`, and let the second partial derivatives of `ℓ` be bounded by `L`. The potential
`c + ∑ᵢⱼ Aᵢⱼ (∂ᵢ∂ⱼℓ + ∂ᵢℓ ∂ⱼℓ) + ∂_b ℓ` of the operator conjugated by `exp ℓ` is bounded above if
and only if `∇ℓ` is bounded. -/
theorem bddAbove_range_add_sum_sum_mul_add_fderiv_iff
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} {ℓ : EuclideanSpace ℝ ι → ℝ} {lam K L : ℝ} (hlam : 0 < lam)
    (hA : ∀ x (ξ : EuclideanSpace ℝ ι), lam * ‖ξ‖ ^ 2 ≤ (A x).toQuadraticForm' ξ)
    (hAK : ∀ x i j, |A x i j| ≤ K) (hbK : ∀ x, ‖b x‖ ≤ K) (hcK : ∀ x, |c x| ≤ K)
    (hℓ : ∀ x i j, |fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)| ≤ L) :
    BddAbove (range fun x ↦ c x + ∑ i, ∑ j, A x i j *
        (fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ ℓ x (EuclideanSpace.single i 1) * fderiv ℝ ℓ x (EuclideanSpace.single j 1)) +
        fderiv ℝ ℓ x (b x)) ↔
      BddAbove (range fun x ↦ ‖fderiv ℝ ℓ x‖) := by
  -- The entries of `A` sum to at most `S = n² K` in absolute value. The Hessian bound is used
  -- through `L' = max L 0`, which is also a bound when `ι` is empty.
  set S : ℝ := ∑ _i : ι, ∑ _j : ι, K
  set L' : ℝ := max L 0
  have hS : ∀ x, ∑ i, ∑ j, |A x i j| ≤ S := fun x ↦
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hAK x i j
  have hS₀ : ∀ x, 0 ≤ ∑ i, ∑ j, |A x i j| := fun x ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hℓ' : ∀ x i j, |fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)| ≤ L' := fun x i j ↦ (hℓ x i j).trans (le_max_left _ _)
  have hL' : 0 ≤ L' := le_max_right _ _
  have hK : 0 ≤ K := (norm_nonneg _).trans (hbK 0)
  constructor
  · -- With `r = ‖∇ℓ(x)‖` and `M₀ = |M| + K + S L'`, the lower bound gives `λ r² ≤ M₀ + K r`,
    -- which forces `r ≤ 1 + (M₀ + K) / λ`.
    rintro ⟨M, hM⟩
    refine ⟨1 + (|M| + K + S * L' + K) / lam, forall_mem_range.2 fun x ↦ ?_⟩
    have hlow := mul_norm_sq_sub_le_add_sum_sum_mul_add_apply (hA x) (b x) (c x)
      (fderiv ℝ ℓ x) (hℓ' x)
    have hMx := hM (mem_range_self x)
    set r := ‖fderiv ℝ ℓ x‖
    have hr : 0 ≤ r := norm_nonneg _
    have hbr : ‖b x‖ * r ≤ K * r := mul_le_mul_of_nonneg_right (hbK x) hr
    have hSL : (∑ i, ∑ j, |A x i j|) * L' ≤ S * L' := mul_le_mul_of_nonneg_right (hS x) hL'
    have hSL₀ : 0 ≤ S * L' := ((hS₀ x).trans (hS x)) |> (mul_nonneg · hL')
    have hc := (abs_le.1 (hcK x)).1
    have hquad : lam * r ^ 2 ≤ (|M| + K + S * L') + K * r := by
      linarith [le_abs_self M]
    by_contra! hlt
    have h1 : lam + (|M| + K + S * L' + K) < lam * r := by
      have := mul_lt_mul_of_pos_left hlt hlam
      rwa [mul_add, mul_one, mul_div_cancel₀ _ hlam.ne'] at this
    have hr1 : 1 < r := lt_of_le_of_lt (le_add_of_nonneg_right
      (div_nonneg (by positivity) hlam.le)) hlt
    nlinarith [abs_nonneg M, hr1]
  · -- `‖∇ℓ‖ ≤ G` gives `c_w ≤ K + S (L + G²) + K G`.
    rintro ⟨G, hG⟩
    refine ⟨K + S * (L' + G ^ 2) + K * G, forall_mem_range.2 fun x ↦ ?_⟩
    have hup := add_sum_sum_mul_add_apply_le (A x) (b x) (c x) (fderiv ℝ ℓ x) (hℓ' x)
    have hr := norm_nonneg (fderiv ℝ ℓ x)
    have hrG : ‖fderiv ℝ ℓ x‖ ≤ G := hG (mem_range_self x)
    have h1 : (∑ i, ∑ j, |A x i j|) * (L' + ‖fderiv ℝ ℓ x‖ ^ 2) ≤ S * (L' + G ^ 2) :=
      mul_le_mul (hS x) (by gcongr) (by positivity) ((hS₀ x).trans (hS x))
    have h2 : ‖b x‖ * ‖fderiv ℝ ℓ x‖ ≤ K * G := mul_le_mul (hbK x) hrG hr hK
    linarith [(abs_le.1 (hcK x)).2]

/-- **The partial derivatives of `ℓ` are not bounded Hölder functions when `∇ℓ` is unbounded.**
If `‖∇ℓ‖` is unbounded on `ℝⁿ`, there are no `dℓ i` in the bounded Hölder space with
`∂ᵢℓ = dℓ i`. So a weight `exp ℓ` with such a logarithm satisfies the hypotheses of none of the
results on spatially weighted Hölder classes, which ask for these `dℓ i`. -/
theorem not_exists_holderSpace_forall_fderiv_eq {α : ℝ≥0} {ℓ : EuclideanSpace ℝ ι → ℝ}
    (hℓ : ¬BddAbove (range fun x ↦ ‖fderiv ℝ ℓ x‖)) :
    ¬∃ dℓ : ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ,
      ∀ i x, fderiv ℝ ℓ x (EuclideanSpace.single i 1) = dℓ i x := by
  rintro ⟨dℓ, hdℓ⟩
  -- `‖∇ℓ(x)‖² = ∑ᵢ (∂ᵢℓ(x))² ≤ ∑ᵢ ‖dℓ i‖²`.
  refine hℓ ⟨√(∑ i, ‖dℓ i‖ ^ 2), forall_mem_range.2 fun x ↦ ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq_sum_apply_single_sq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [hdℓ, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (HolderSpace.abs_apply_le_norm _ _) 2

/-! ### The weight `exp ‖x‖²` -/

omit [DecidableEq ι] in
/-- The gradient of `‖x‖²` has norm `2 ‖x‖`. -/
private theorem norm_fderiv_norm_sq (x : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) x‖ = 2 * ‖x‖ := by
  rw [fderiv_norm_sq_apply, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, innerSL_apply_norm]
  norm_num

omit [DecidableEq ι] in
/-- On `ℝⁿ` with `n ≥ 1`, the gradient `2 x` of `‖x‖²` is unbounded. -/
private theorem not_bddAbove_range_norm_fderiv_norm_sq [Nonempty ι] :
    ¬BddAbove (range fun x : EuclideanSpace ℝ ι ↦
      ‖fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) x‖) := by
  rintro ⟨G, hG⟩
  classical
  have h := hG (mem_range_self ((|G| + 1) • EuclideanSpace.single (Classical.arbitrary ι) 1))
  simp only [norm_fderiv_norm_sq, norm_smul, PiLp.norm_single, norm_one, mul_one,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < |G| + 1)] at h
  linarith [le_abs_self G, abs_nonneg G]

/-- The second partial derivatives of `‖x‖²` are `2 δᵢⱼ`, bounded by `2`. -/
private theorem abs_fderiv_fderiv_norm_sq_single_le (x : EuclideanSpace ℝ ι) (i j : ι) :
    |fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)| ≤ 2 := by
  rw [fderiv_fderiv_norm_sq_apply, EuclideanSpace.inner_single_left]
  by_cases hij : i = j <;> simp [hij]

/-- **The conjugated potential of the weight `exp ‖x‖²`.** Conjugating `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ + ∂_b + c` by
`exp ‖x‖²` gives the potential `c + 2 tr A + 4 xᵀ A x + 2 ⟪x, b⟫`. On the line with `A = a` this
is `c + 2 a + 4 a x² + 2 b x`. -/
theorem add_sum_sum_mul_add_fderiv_norm_sq (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ)
    (x : EuclideanSpace ℝ ι) :
    c + ∑ i, ∑ j, A i j *
        (fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) +
          fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) x (EuclideanSpace.single i 1) *
            fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) x (EuclideanSpace.single j 1)) +
        fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) x b =
      c + 2 * A.trace + 4 * A.toQuadraticForm' x + 2 * ⟪x, b⟫ := by
  have h := sum_mul_fderiv_fderiv_add_fderiv_norm_sq (A := A) (x := x) (v := b)
  have hφ : ∀ i, fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) x (EuclideanSpace.single i 1) =
      2 * x i := fun i ↦ by
    simp [fderiv_norm_sq_apply, EuclideanSpace.inner_single_right]
  have hq : ∑ i, ∑ j, A i j * (2 * x i * (2 * x j)) = 4 * A.toQuadraticForm' x := by
    simp only [toQuadraticForm'_apply, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [mul_add, Finset.sum_add_distrib, hφ, hq]
  linarith

/-- **The weight `exp ‖x‖²` is excluded: its partial derivatives are not bounded Hölder
functions.** On `ℝⁿ` with `n ≥ 1`, no `dℓ i` in the bounded Hölder space equal the partial
derivatives `2 xᵢ` of `‖x‖²`. -/
theorem not_exists_holderSpace_forall_fderiv_norm_sq_eq [Nonempty ι] {α : ℝ≥0} :
    ¬∃ dℓ : ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ, ∀ i x,
      fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) x (EuclideanSpace.single i 1) = dℓ i x :=
  not_exists_holderSpace_forall_fderiv_eq not_bddAbove_range_norm_fderiv_norm_sq

end PDE

namespace ParabolicC2HolderSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ℝ≥0} {t₀ t₁ : ℝ}

/-- **The conjugated parabolic potential is bounded exactly when the gradient is.** Let the
parabolic Hölder coefficients `aⁱʲ`, `bⁱ`, `c` on the slab be uniformly elliptic with constant
`λ > 0` at the time `t`, and let the second partial derivatives of `ℓ` be bounded. The zeroth-order
coefficient `c_w = c + ∑ᵢⱼ aⁱʲ (∂ᵢ∂ⱼℓ + ∂ᵢℓ ∂ⱼℓ) + ∑ᵢ bⁱ ∂ᵢℓ` of the operator conjugated by
`exp ℓ`, at the time `t`, is bounded above if and only if `∇ℓ` is bounded. -/
theorem bddAbove_range_add_sum_sum_mul_add_sum_mul_iff
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) (t : Icc t₀ t₁)
    {ℓ : EuclideanSpace ℝ ι → ℝ} {lam L : ℝ} (hlam : 0 < lam)
    (ha : ∀ x (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j (slabMk x t)).toQuadraticForm' ξ)
    (hℓ : ∀ x i j, |fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)| ≤ L) :
    BddAbove (range fun x ↦ c (slabMk x t) + ∑ i, ∑ j, a i j (slabMk x t) *
        (fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ ℓ x (EuclideanSpace.single i 1) * fderiv ℝ ℓ x (EuclideanSpace.single j 1)) +
        ∑ i, b i (slabMk x t) * fderiv ℝ ℓ x (EuclideanSpace.single i 1)) ↔
      BddAbove (range fun x ↦ ‖fderiv ℝ ℓ x‖) := by
  -- The drift term is `∂_v ℓ` for the drift vector `v = ∑ᵢ bⁱ eᵢ`.
  have hb : ∀ x, ∑ i, b i (slabMk x t) * fderiv ℝ ℓ x (EuclideanSpace.single i 1) =
      fderiv ℝ ℓ x (∑ i, b i (slabMk x t) • EuclideanSpace.single i 1) := fun x ↦ by
    simp [map_sum, map_smul, smul_eq_mul]
  simp only [hb]
  set K : ℝ := ∑ i, ∑ j, ‖a i j‖ + ∑ i, ‖b i‖ + ‖c‖
  have hn : ∀ i, 0 ≤ ∑ j, ‖a i j‖ := fun i ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  refine PDE.bddAbove_range_add_sum_sum_mul_add_fderiv_iff (K := K) hlam ha (fun x i j ↦ ?_)
    (fun x ↦ ?_) (fun x ↦ ?_) hℓ
  · have := HolderSpace.abs_apply_le_sum_sum_norm a (slabMk x t) i j
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (b i), norm_nonneg c]
  · have := HolderSpace.norm_sum_apply_smul_single_le_sum_norm b (slabMk x t)
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hn i, norm_nonneg c]
  · have := HolderSpace.abs_apply_le_norm c (slabMk x t)
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hn i,
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (b i)]

/-- **The weight `exp ‖x‖²` is excluded: its conjugated potential is unbounded.** On `ℝⁿ` with
`n ≥ 1`, let the parabolic Hölder coefficients be uniformly elliptic with constant `λ > 0` at the
time `t`. Then the zeroth-order coefficient
`c_w = c + 2 tr a + 4 ∑ᵢⱼ aⁱʲ xᵢ xⱼ + 2 ∑ᵢ bⁱ xᵢ` of the operator conjugated by `exp ‖x‖²` is
unbounded above at the time `t`. -/
theorem not_bddAbove_range_add_sum_sum_mul_add_sum_mul_norm_sq [Nonempty ι]
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) (t : Icc t₀ t₁) {lam : ℝ}
    (hlam : 0 < lam)
    (ha : ∀ x (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j (slabMk x t)).toQuadraticForm' ξ) :
    ¬BddAbove (range fun x ↦ c (slabMk x t) + ∑ i, ∑ j, a i j (slabMk x t) *
        (fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) +
          fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) x (EuclideanSpace.single i 1) *
            fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) x (EuclideanSpace.single j 1)) +
        ∑ i, b i (slabMk x t) *
          fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) x (EuclideanSpace.single i 1)) := by
  rw [bddAbove_range_add_sum_sum_mul_add_sum_mul_iff a b c t hlam ha
    (PDE.abs_fderiv_fderiv_norm_sq_single_le)]
  exact PDE.not_bddAbove_range_norm_fderiv_norm_sq

end ParabolicC2HolderSpace

end TauCeti
