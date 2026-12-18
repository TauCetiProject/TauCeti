/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.Error
public import Mathlib.Analysis.InnerProductSpace.PiL2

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

## Main definitions

* `TauCeti.givens p q c s`: the plane rotation matrix in the coordinates `p`, `q`.
* `TauCeti.IsComputedRotation u p q c s x y`: `y` is a computed value of the rotation of `x` with
  the computed `c`, `s`.

## Main results

* `TauCeti.givens_mulVec_apply_left`, `TauCeti.givens_mulVec_apply_right`,
  `TauCeti.givens_mulVec_apply_of_ne`: the action of a plane rotation.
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

variable {ι R : Type*}

section Givens

variable [DecidableEq ι]

/-- The plane (Givens) rotation in the coordinates `p ≠ q`: the identity matrix except for the
`(p, p)` and `(q, q)` entries `c`, the `(p, q)` entry `s` and the `(q, p)` entry `-s`. -/
def givens [Ring R] (p q : ι) (c s : R) : Matrix ι ι R :=
  Matrix.of fun i j ↦
    if i = p ∧ j = p ∨ i = q ∧ j = q then c
    else if i = p ∧ j = q then s
    else if i = q ∧ j = p then -s
    else if i = j then 1 else 0

/-- The entries of `givens p q c s`. -/
theorem givens_apply [Ring R] (p q : ι) (c s : R) (i j : ι) :
    givens p q c s i j =
      if i = p ∧ j = p ∨ i = q ∧ j = q then c
      else if i = p ∧ j = q then s
      else if i = q ∧ j = p then -s
      else if i = j then 1 else 0 := (rfl)

section MulVec

variable [Fintype ι] [Ring R] {p q : ι} (c s : R) (x : ι → R)

/-- A plane rotation replaces the entry `p` by `c x_p + s x_q`. -/
@[simp]
theorem givens_mulVec_apply_left (hpq : p ≠ q) :
    (givens p q c s *ᵥ x) p = c * x p + s * x q := by
  rw [mulVec, dotProduct, Fintype.sum_eq_add p q hpq fun j hj ↦ ?_]
  · simp [givens_apply, hpq, Ne.symm hpq]
  · simp [givens_apply, hpq, hj.1, hj.2, Ne.symm hj.1]

/-- A plane rotation replaces the entry `q` by `-s x_p + c x_q`. -/
@[simp]
theorem givens_mulVec_apply_right (hpq : p ≠ q) :
    (givens p q c s *ᵥ x) q = -(s * x p) + c * x q := by
  rw [mulVec, dotProduct, Fintype.sum_eq_add p q hpq fun j hj ↦ ?_]
  · simp [givens_apply, hpq, Ne.symm hpq]
  · simp [givens_apply, Ne.symm hpq, hj.1, hj.2, Ne.symm hj.2]

/-- A plane rotation fixes the entries other than `p` and `q`. -/
@[simp]
theorem givens_mulVec_apply_of_ne {i : ι} (hp : i ≠ p) (hq : i ≠ q) :
    (givens p q c s *ᵥ x) i = x i := by
  rw [mulVec, dotProduct, Fintype.sum_eq_single i fun j hj ↦ ?_]
  · simp [givens_apply, hp, hq]
  · simp [givens_apply, hp, hq, Ne.symm hj]

end MulVec

end Givens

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

/-- A coefficient `a'` within `η |a|` of `a`, multiplied by two rounding factors, is within
`((1 + η)(1 + γ₂) - 1) |a|` of `a`. -/
private theorem abs_mul_one_add_mul_one_add_sub_le {u η a a' δ₁ δ₂ : ℝ} (h2 : 2 * u < 1)
    (ha : |a' - a| ≤ η * |a|) (hδ₁ : |δ₁| ≤ u) (hδ₂ : |δ₂| ≤ u) :
    |a' * (1 + δ₁) * (1 + δ₂) - a| ≤ ((1 + η) * (1 + roundingGamma u 2) - 1) * |a| := by
  have hu1 : u ≤ roundingGamma u 1 := le_roundingGamma_one (by linarith [abs_nonneg δ₁])
  have hγ : |(1 + δ₁) * (1 + δ₂) - 1| ≤ roundingGamma u 2 :=
    abs_one_add_mul_one_add_sub_one_le (k := 1) (j := 1) (by norm_num; linarith)
      (hδ₁.trans hu1) (hδ₂.trans hu1)
  have hγ' : |(1 + δ₁) * (1 + δ₂)| ≤ 1 + roundingGamma u 2 := by
    have := abs_add_le ((1 + δ₁) * (1 + δ₂) - 1) 1
    rw [sub_add_cancel, abs_one] at this
    linarith
  rw [show a' * (1 + δ₁) * (1 + δ₂) - a =
      (a' - a) * ((1 + δ₁) * (1 + δ₂)) + a * ((1 + δ₁) * (1 + δ₂) - 1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (a' - a), abs_mul a]
  nlinarith [mul_le_mul ha hγ' (abs_nonneg _) ((abs_nonneg _).trans ha),
    mul_le_mul_of_nonneg_left hγ (abs_nonneg a)]

/-- One rotated entry: the rounded sum `r` of rounded products `a' w` and `b' z`, with `a'`, `b'`
within `η |a|`, `η |b|` of `a`, `b`, is within `((1 + η)(1 + γ₂) - 1) (|a| |w| + |b| |z|)` of
`a w + b z`. -/
private theorem abs_sub_add_le {u η a a' b b' w z α β r : ℝ} (h2 : 2 * u < 1)
    (ha : |a' - a| ≤ η * |a|) (hb : |b' - b| ≤ η * |b|) (hα : HasRelativeError u (a' * w) α)
    (hβ : HasRelativeError u (b' * z) β) (hr : HasRelativeError u (α + β) r) :
    |r - (a * w + b * z)| ≤ ((1 + η) * (1 + roundingGamma u 2) - 1) * (|a| * |w| + |b| * |z|) := by
  obtain ⟨δ₁, hδ₁, rfl⟩ := hα
  obtain ⟨δ₂, hδ₂, rfl⟩ := hβ
  obtain ⟨δ₃, hδ₃, rfl⟩ := hr
  have h₁ := abs_mul_one_add_mul_one_add_sub_le h2 ha hδ₁ hδ₃
  have h₂ := abs_mul_one_add_mul_one_add_sub_le h2 hb hδ₂ hδ₃
  rw [show (a' * w * (1 + δ₁) + b' * z * (1 + δ₂)) * (1 + δ₃) - (a * w + b * z) =
      (a' * (1 + δ₁) * (1 + δ₃) - a) * w + (b' * (1 + δ₂) * (1 + δ₃) - b) * z by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg w))
    (mul_le_mul_of_nonneg_right h₂ (abs_nonneg z))).trans_eq (by ring)

/-- **A rotation applied with computed `c` and `s`.** Let `c² + s² = 1` and let `c'`, `s'` satisfy
`|c' - c| ≤ η |c|` and `|s' - s| ≤ η |s|`. If `y` is a computed rotation of `x` in the plane
`(p, q)` with `c'`, `s'` and `2 u < 1`, then `‖y - G x‖₂ ≤ √2 ((1 + η)(1 + γ₂) - 1) ‖x‖₂` for the
exact rotation `G = givens p q c s`. -/
theorem IsComputedRotation.norm_sub_givens_mulVec_le [Fintype ι] [DecidableEq ι] {u η c s c' s' : ℝ}
    {p q : ι} {x y : ι → ℝ} (h : IsComputedRotation u p q c' s' x y) (hpq : p ≠ q)
    (hcs : c ^ 2 + s ^ 2 = 1) (hc : |c' - c| ≤ η * |c|) (hs : |s' - s| ≤ η * |s|)
    (h2 : 2 * u < 1) :
    ‖WithLp.toLp 2 (y - givens p q c s *ᵥ x)‖ ≤
      Real.sqrt 2 * ((1 + η) * (1 + roundingGamma u 2) - 1) * ‖WithLp.toLp 2 x‖ := by
  obtain ⟨⟨α, β, hα, hβ, hp⟩, ⟨α', β', hα', hβ', hq⟩, hrest⟩ := h
  set κ := (1 + η) * (1 + roundingGamma u 2) - 1
  have hu : 0 ≤ u := hα.nonneg
  have hη : 0 ≤ η := by
    by_contra! hη
    have hc0 := (abs_nonneg _).trans hc
    have hs0 := (abs_nonneg _).trans hs
    have : |c| = 0 := le_antisymm (nonpos_of_mul_nonneg_right hc0 hη) (abs_nonneg c)
    have : |s| = 0 := le_antisymm (nonpos_of_mul_nonneg_right hs0 hη) (abs_nonneg s)
    simp_all
  have hκ : 0 ≤ κ := by
    have := roundingGamma_nonneg (n := 2) hu (by push_cast; linarith)
    nlinarith
  -- The two changed entries, each against `c² + s² = 1` by Cauchy–Schwarz in the plane.
  have hep : |y p - (givens p q c s *ᵥ x) p| ≤ κ * (|c| * |x p| + |s| * |x q|) := by
    rw [givens_mulVec_apply_left _ _ _ hpq]
    exact abs_sub_add_le h2 hc hs hα hβ hp
  have heq : |y q - (givens p q c s *ᵥ x) q| ≤ κ * (|s| * |x p| + |c| * |x q|) := by
    rw [givens_mulVec_apply_right _ _ _ hpq, ← neg_mul]
    have hs' : |-s' - -s| ≤ η * |-s| := by rwa [neg_sub_neg, abs_neg, abs_sub_comm]
    simpa using abs_sub_add_le h2 hs' hc (by rwa [neg_mul]) hβ' hq
  have hcs' (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
      (|a| * |x p| + |b| * |x q|) ^ 2 ≤ x p ^ 2 + x q ^ 2 := by
    nlinarith [sq_nonneg (|a| * |x q| - |b| * |x p|), sq_abs a, sq_abs b, sq_abs (x p),
      sq_abs (x q)]
  have hpq2 : x p ^ 2 + x q ^ 2 ≤ ∑ i, x i ^ 2 := by
    rw [← Finset.sum_pair (f := fun i ↦ x i ^ 2) hpq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ ↦ sq_nonneg _
  have hsum : ∑ i, (y - givens p q c s *ᵥ x) i ^ 2 =
      (y p - (givens p q c s *ᵥ x) p) ^ 2 + (y q - (givens p q c s *ᵥ x) q) ^ 2 := by
    refine Fintype.sum_eq_add p q hpq fun i hi ↦ ?_
    rw [Pi.sub_apply, hrest i hi.1 hi.2, givens_mulVec_apply_of_ne _ _ _ hi.1 hi.2, sub_self,
      sq, zero_mul]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
    WithLp.ofLp_toLp, hsum, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
    EuclideanSpace.real_norm_sq_eq, WithLp.ofLp_toLp]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hep 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) heq 2
  rw [sq_abs, mul_pow] at h1 h2
  have h3 := mul_le_mul_of_nonneg_left (hcs' c s hcs) (sq_nonneg κ)
  have h4 := mul_le_mul_of_nonneg_left (hcs' s c (by linarith)) (sq_nonneg κ)
  nlinarith [mul_le_mul_of_nonneg_left hpq2 (sq_nonneg κ)]

end TauCeti
