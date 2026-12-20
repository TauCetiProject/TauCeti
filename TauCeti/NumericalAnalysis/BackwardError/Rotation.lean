/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.Error
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Givens

/-!
# Rounding errors in plane rotations

A plane (Givens) rotation in the coordinates `p ≠ q` changes only the entries `p` and `q` of a
vector, by `x_p ↦ c x_p + s x_q` and `x_q ↦ -s x_p + c x_q`, with `c² + s² = 1`. In practice it
is applied with computed `c'`, `s'` close to `c`, `s`, by two rounded products and a rounded sum
in each of the two coordinates. If `|c' - c| ≤ η |c|`, `|s' - s| ≤ η |s|` and `2 u < 1`, each of
the four entries of the rotated block carries a relative error at most
`(1 + η)(1 + γ₂) - 1`, and the computed `y` satisfies
`‖y - G x‖₂ ≤ √2 ((1 + η)(1 + γ₂) - 1) ‖x‖₂`. Applied to each column, this bounds the error of
a rotation step in the form that `TauCeti.exists_eq_prod_mul_of_column_steps` accumulates over a
sequence of steps.

The norm bound also holds when `p = q`. Both rounded sums then constrain the same output
`y p`, which the bound compares with `c x_p`.

The exact rotation `TauCeti.givens` is defined in
`TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Givens`.

## Main definitions

* `TauCeti.IsComputedRotation u p q c s x y`: `y` is a computed value of the rotation of `x` with
  the computed `c`, `s`.

## Main results

* `TauCeti.IsComputedRotation.norm_sub_givens_mulVec_le`: a rotation applied with computed `c`
  and `s`.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  Lemmas 18.6–18.7, p. 373. The rotation here is applied with given `c'`, `s'`; their computation
  from the data, Higham's Lemma 18.6, is not modelled, and its accuracy enters through `η`.
-/

public section

open Matrix

namespace TauCeti

variable {ι : Type*}

/-- `y` is a computed value of the rotation of `x` in the plane `(p, q)` with the computed `c`,
`s`, under the standard model with unit roundoff `u`: the entries `p` and `q` are the rounded
sums of the rounded products `c x_p`, `s x_q`, respectively `-(s x_p)`, `c x_q`, and the other
entries are copied. -/
def IsComputedRotation (u : ℝ) (p q : ι) (c s : ℝ) (x y : ι → ℝ) : Prop :=
  (∃ α β, HasRelativeError u (c * x p) α ∧ HasRelativeError u (s * x q) β ∧
      HasRelativeError u (α + β) (y p)) ∧
    (∃ α β, HasRelativeError u (-(s * x p)) α ∧ HasRelativeError u (c * x q) β ∧
      HasRelativeError u (α + β) (y q)) ∧
    ∀ i, i ≠ p → i ≠ q → y i = x i

/-- Unfolding `IsComputedRotation`. -/
theorem isComputedRotation_iff {u : ℝ} {p q : ι} {c s : ℝ} {x y : ι → ℝ} :
    IsComputedRotation u p q c s x y ↔
      (∃ α β, HasRelativeError u (c * x p) α ∧ HasRelativeError u (s * x q) β ∧
          HasRelativeError u (α + β) (y p)) ∧
        (∃ α β, HasRelativeError u (-(s * x p)) α ∧ HasRelativeError u (c * x q) β ∧
          HasRelativeError u (α + β) (y q)) ∧
        ∀ i, i ≠ p → i ≠ q → y i = x i := Iff.rfl

/-- Sum of squared errors from the two coordinate bounds, including coincident indices. -/
private theorem sum_sq_sub_givens_mulVec_le {K c s : ℝ} [Fintype ι] [DecidableEq ι]
    {p q : ι}
    {x y : ι → ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hp : |y p - (c * x p + s * x q)| ≤ K * (|c| * |x p| + |s| * |x q|))
    (hq : |y q - (-s * x p + c * x q)| ≤ K * (|s| * |x p| + |c| * |x q|))
    (hrest : ∀ i, i ≠ p → i ≠ q → y i = x i) :
    ∑ i, (y - givens p q c s *ᵥ x) i ^ 2 ≤ 2 * K ^ 2 * ∑ i, x i ^ 2 := by
  have hsq {e T : ℝ} (he : |e| ≤ K * T) : e ^ 2 ≤ K ^ 2 * T ^ 2 := by
    rw [← mul_pow, ← sq_abs e]
    exact pow_le_pow_left₀ (abs_nonneg e) he 2
  have hc2 := sq_abs c
  have hs2 := sq_abs s
  rcases eq_or_ne p q with rfl | hpq
  · rw [Fintype.sum_eq_single p fun i hi ↦ by simp [hrest i hi hi, hi]]
    simp only [Pi.sub_apply, givens_self_mulVec_apply_self]
    -- `y p - c x p` is the mean of the two coordinate errors.
    have hmean : |y p - c * x p| ≤ K * ((|c| + |s|) * |x p|) := by
      rw [show y p - c * x p = ((y p - (c * x p + s * x p)) + (y p - (-s * x p + c * x p))) / 2
        by ring, abs_div, abs_two]
      linarith [abs_add_le (y p - (c * x p + s * x p)) (y p - (-s * x p + c * x p))]
    have hx := Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ p)
    have h₁ := hsq hmean
    rw [mul_pow, sq_abs] at h₁
    have h₂ : (|c| + |s|) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (|c| - |s|)]
    calc _ ≤ K ^ 2 * ((|c| + |s|) ^ 2 * x p ^ 2) := h₁
      _ ≤ K ^ 2 * (2 * ∑ i, x i ^ 2) := by gcongr
      _ = _ := by ring
  · rw [Fintype.sum_eq_add p q hpq fun i hi ↦ by
      simp [hrest i hi.1 hi.2, givens_mulVec_apply_of_ne _ _ _ hi.1 hi.2]]
    simp only [Pi.sub_apply, givens_mulVec_apply_left _ _ _ hpq,
      givens_mulVec_apply_right _ _ _ hpq, ← neg_mul]
    have hx : x p ^ 2 + x q ^ 2 ≤ ∑ i, x i ^ 2 :=
      (Finset.sum_pair hpq).symm.trans_le <| Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun i _ _ ↦ sq_nonneg (x i)
    -- Cauchy–Schwarz in the plane, with `c² + s² = 1`.
    have h₁ : (|c| * |x p| + |s| * |x q|) ^ 2 ≤ x p ^ 2 + x q ^ 2 := by
      nlinarith [sq_nonneg (|c| * |x q| - |s| * |x p|), sq_abs (x p), sq_abs (x q)]
    have h₂ : (|s| * |x p| + |c| * |x q|) ^ 2 ≤ x p ^ 2 + x q ^ 2 := by
      nlinarith [sq_nonneg (|s| * |x q| - |c| * |x p|), sq_abs (x p), sq_abs (x q)]
    calc _ ≤ K ^ 2 * (|c| * |x p| + |s| * |x q|) ^ 2 +
          K ^ 2 * (|s| * |x p| + |c| * |x q|) ^ 2 := add_le_add (hsq hp) (hsq hq)
      _ ≤ K ^ 2 * (x p ^ 2 + x q ^ 2) + K ^ 2 * (x p ^ 2 + x q ^ 2) := by gcongr
      _ ≤ K ^ 2 * (∑ i, x i ^ 2) + K ^ 2 * (∑ i, x i ^ 2) := by gcongr
      _ = _ := by ring

/-- **A rotation applied with computed `c` and `s`.** Let `c² + s² = 1` and let `c'`, `s'` satisfy
`|c' - c| ≤ η |c|` and `|s' - s| ≤ η |s|`. If `y` is a computed rotation of `x` in the plane
`(p, q)` with `c'`, `s'` and `2 u < 1`, then `‖y - G x‖₂ ≤ √2 ((1 + η)(1 + γ₂) - 1) ‖x‖₂` for the
matrix `G = givens p q c s`. When `p = q`, the bound compares `y` with `x` scaled by `c` at
coordinate `p` alone. -/
theorem IsComputedRotation.norm_sub_givens_mulVec_le [Fintype ι] [DecidableEq ι] {u η c s c' s' : ℝ}
    {p q : ι} {x y : ι → ℝ} (h : IsComputedRotation u p q c' s' x y)
    (hcs : c ^ 2 + s ^ 2 = 1) (hc : |c' - c| ≤ η * |c|) (hs : |s' - s| ≤ η * |s|)
    (h2 : 2 * u < 1) :
    ‖WithLp.toLp 2 (y - givens p q c s *ᵥ x)‖ ≤
      Real.sqrt 2 * ((1 + η) * (1 + roundingGamma u 2) - 1) * ‖WithLp.toLp 2 x‖ := by
  obtain ⟨⟨α, β, hα, hβ, hp⟩, ⟨α', β', hα', hβ', hq⟩, hrest⟩ := h
  set κ := (1 + η) * (1 + roundingGamma u 2) - 1
  have hu : 0 ≤ u := hα.nonneg
  have hη : 0 ≤ η := by
    rcases eq_or_ne c 0 with rfl | hc0
    · have hs0 : s ≠ 0 := by
        rintro rfl
        norm_num at hcs
      exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hs) (abs_pos.2 hs0)
    · exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hc) (abs_pos.2 hc0)
  have hκ : 0 ≤ κ := by
    have := roundingGamma_nonneg (n := 2) hu (by push_cast; linarith)
    nlinarith
  have hs' : |-s' - -s| ≤ η * |-s| := by rwa [neg_sub_neg, abs_neg, abs_sub_comm]
  have hq' := abs_sub_mul_add_mul_le_of_hasRelativeError h2 hs' hc (by rwa [neg_mul]) hβ' hq
  rw [abs_neg] at hq'
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
    WithLp.ofLp_toLp, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
    EuclideanSpace.real_norm_sq_eq, WithLp.ofLp_toLp]
  exact sum_sq_sub_givens_mulVec_le hcs
    (abs_sub_mul_add_mul_le_of_hasRelativeError h2 hc hs hα hβ hp) hq' hrest

end TauCeti
