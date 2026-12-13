/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.SumTree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Basic

/-!
# Backward error of a residual evaluated in any order

A residual `c - ∑ aᵢ bᵢ` is the inner operation of forward and back substitution and of the
Doolittle formulas for the entries of the LU and Cholesky factors. In floating-point arithmetic
it is computed by rounding the `k` products `aᵢ bᵢ` and adding the `k + 1` terms
`c, -∘(a₀ b₀), …, -∘(a_(k-1) b_(k-1))` on an arbitrary summation tree, so that `c` may enter
the sum at any point. Whatever the tree, the computed `y` is the exact residual of slightly
perturbed products, up to a factor on `y` itself: `y (1 + θ₀) = c - ∑ aᵢ bᵢ (1 + θᵢ)` with every
`|θ| ≤ γ_k`. Dividing by a pivot `d` costs one more rounding.

Moving the rounding factors of `c` onto `y` cancels those that `c` shares with a product on their
paths to the root (`FreeAddMagma.exists_roundedEval_mul_eq_sum_map_leaves_mul`). This leaves at
most `k` factors on each term, one fewer than the `k + 1` that a product can carry in the plain
backward error of the sum.

## Main definitions

* `TauCeti.residualTerms rnd c a b`: the terms `c, -∘(a₀ b₀), …` of a residual.
* `TauCeti.IsComputedResidual rnd u c a b y`: `y` is a computed value of `c - ∑ aᵢ bᵢ` under the
  standard model, with the additions in any order.
* `TauCeti.IsComputedResidualQuotient rnd u c a b d y`: `y` is a computed value of
  `(c - ∑ aᵢ bᵢ) / d`.

## Main results

* `TauCeti.IsComputedResidual.exists_eq`: for `k u < 1`,
  `y (1 + θ₀) = c - ∑ aᵢ bᵢ (1 + θᵢ)` with all `|θ| ≤ γ_k`.
* `TauCeti.IsComputedResidualQuotient.exists_eq`: for `(k + 1) u < 1` and `d ≠ 0`,
  `d y (1 + θ₀) = c - ∑ aᵢ bᵢ (1 + θᵢ)` with all `|θ| ≤ γ_(k+1)`.
* `TauCeti.abs_sum_add_sub_le`: from `y (1 + θ₀) = c - ∑ aᵢ bᵢ (1 + θᵢ)` with all `|θ| ≤ g`,
  the residual bound `|∑ aᵢ bᵢ + y - c| ≤ g (∑ |aᵢ| |bᵢ| + |y|)`.
* `TauCeti.abs_sum_mul_sub_le`: the same bound when `y` is the last product `aₖ bₖ` of a sum
  whose products vanish beyond `k`, `|∑ aᵢ bᵢ - c| ≤ g ∑ |aᵢ| |bᵢ|`.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  Lemma 8.4, p. 154 (stated there with `k - 1` products).
-/

public section

noncomputable section

namespace TauCeti

open FreeAddMagma

/-- The terms `c, -∘(a₀ b₀), …, -∘(a_(k-1) b_(k-1))` of a residual `c - ∑ aᵢ bᵢ` whose
products are rounded by `rnd`. -/
def residualTerms (rnd : ℝ → ℝ) (c : ℝ) {k : ℕ} (a b : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.cons c fun i ↦ -rnd (a i * b i)

/-- The first residual term is `c`. -/
@[simp]
theorem residualTerms_zero (rnd : ℝ → ℝ) (c : ℝ) {k : ℕ} (a b : Fin k → ℝ) :
    residualTerms rnd c a b 0 = c := (rfl)

/-- The other residual terms are the negated rounded products. -/
@[simp]
theorem residualTerms_succ (rnd : ℝ → ℝ) (c : ℝ) {k : ℕ} (a b : Fin k → ℝ) (i : Fin k) :
    residualTerms rnd c a b i.succ = -rnd (a i * b i) := (rfl)

/-- `y` is a computed value of the residual `c - ∑ aᵢ bᵢ`: the products are rounded, and the
`k + 1` terms `residualTerms rnd c a b` are added on a summation tree that uses each of them
once, under the standard model with unit roundoff `u` at every multiplication and addition. -/
def IsComputedResidual (rnd : ℝ → ℝ) (u : ℝ) {k : ℕ} (c : ℝ) (a b : Fin k → ℝ) (y : ℝ) :
    Prop :=
  ∃ t : FreeAddMagma (Fin (k + 1)), t.leaves.Perm (List.finRange (k + 1)) ∧
    (∀ i, HasRelativeError u (a i * b i) (rnd (a i * b i))) ∧
    t.HasStableEvaluation rnd (residualTerms rnd c a b) u ∧
    y = t.roundedEval rnd (residualTerms rnd c a b)

/-- Unfolding `IsComputedResidual`. -/
theorem isComputedResidual_iff {rnd : ℝ → ℝ} {u c y : ℝ} {k : ℕ} {a b : Fin k → ℝ} :
    IsComputedResidual rnd u c a b y ↔
      ∃ t : FreeAddMagma (Fin (k + 1)), t.leaves.Perm (List.finRange (k + 1)) ∧
        (∀ i, HasRelativeError u (a i * b i) (rnd (a i * b i))) ∧
        t.HasStableEvaluation rnd (residualTerms rnd c a b) u ∧
        y = t.roundedEval rnd (residualTerms rnd c a b) :=
  Iff.rfl

/-- `y` is a computed value of `(c - ∑ aᵢ bᵢ) / d`: a computed residual divided by `d` with one
more rounding under the standard model. -/
def IsComputedResidualQuotient (rnd : ℝ → ℝ) (u : ℝ) {k : ℕ} (c : ℝ) (a b : Fin k → ℝ)
    (d y : ℝ) : Prop :=
  ∃ s, IsComputedResidual rnd u c a b s ∧ HasRelativeError u (s / d) y

/-- Unfolding `IsComputedResidualQuotient`. -/
theorem isComputedResidualQuotient_iff {rnd : ℝ → ℝ} {u c d y : ℝ} {k : ℕ} {a b : Fin k → ℝ} :
    IsComputedResidualQuotient rnd u c a b d y ↔
      ∃ s, IsComputedResidual rnd u c a b s ∧ HasRelativeError u (s / d) y :=
  Iff.rfl

/-- Exact arithmetic computes the residual, for every `0 ≤ u`. -/
theorem isComputedResidual_id {u : ℝ} (hu : 0 ≤ u) (c : ℝ) {k : ℕ} (a b : Fin k → ℝ) :
    IsComputedResidual id u c a b (c - ∑ i, a i * b i) := by
  refine ⟨leftComb k, by simp, fun i ↦ hasRelativeError_self hu, hasStableEvaluation_id _ _ hu,
    ?_⟩
  rw [roundedEval_id, leaves_leftComb, ← Fin.sum_univ_def, Fin.sum_univ_succ]
  simp [sub_eq_add_neg]

/-- **Backward error of a residual.** If `k u < 1`, a computed residual `y` of
`c - ∑_(i<k) aᵢ bᵢ`, with the additions in any order, satisfies
`y (1 + θ₀) = c - ∑ aᵢ bᵢ (1 + θᵢ)` with `|θ₀| ≤ γ_k` and every `|θᵢ| ≤ γ_k`. -/
theorem IsComputedResidual.exists_eq {rnd : ℝ → ℝ} {u c y : ℝ} {k : ℕ} {a b : Fin k → ℝ}
    (h : IsComputedResidual rnd u c a b y) (hk : (k : ℝ) * u < 1) :
    ∃ (θ₀ : ℝ) (θ : Fin k → ℝ), |θ₀| ≤ roundingGamma u k ∧ (∀ i, |θ i| ≤ roundingGamma u k) ∧
      y * (1 + θ₀) = c - ∑ i, a i * b i * (1 + θ i) := by
  obtain ⟨t, hperm, hprod, ht, rfl⟩ := h
  have hlen : t.length = k + 1 := by simpa using hperm.length_eq
  obtain ⟨θ₀, ε, hθ₀, hε₀, hε, heq⟩ := t.exists_roundedEval_mul_eq_sum_map_leaves_mul
    (hperm.nodup_iff.2 (List.nodup_finRange _)) (hperm.mem_iff.2 (List.mem_finRange 0))
    (by simpa [hlen] using hk) ht
  simp only [hlen, Nat.add_sub_cancel] at hθ₀ hε
  choose δ hδ hrnd using hprod
  -- The factor on the `i`-th product is its own rounding times the factor `1 + ε` of its leaf.
  refine ⟨θ₀, fun i ↦ (1 + δ i) * (1 + ε i.succ) - 1, hθ₀, fun i ↦ ?_, ?_⟩
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
    have := abs_one_add_mul_one_add_sub_one_le (k := 1) (j := k - 1)
      (by rwa [Nat.add_sub_cancel' hk1])
      ((hδ i).trans (le_roundingGamma_one (lt_one_of_natCast_mul_lt_one hk1 hk)))
      (hε i.succ (Fin.succ_ne_zero i))
    simpa [Nat.add_sub_cancel' hk1] using this
  · rw [heq, sum_map_leaves_eq_sum hperm, Fin.sum_univ_succ]
    simp only [residualTerms_zero, residualTerms_succ, hε₀, hrnd]
    simp only [add_zero, mul_one, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Backward error of a residual quotient.** If `(k + 1) u < 1` and `d ≠ 0`, a computed
quotient `y` of `(c - ∑_(i<k) aᵢ bᵢ) / d`, with the additions in any order, satisfies
`d y (1 + θ₀) = c - ∑ aᵢ bᵢ (1 + θᵢ)` with `|θ₀| ≤ γ_(k+1)` and every `|θᵢ| ≤ γ_(k+1)`. -/
theorem IsComputedResidualQuotient.exists_eq {rnd : ℝ → ℝ} {u c d y : ℝ} {k : ℕ}
    {a b : Fin k → ℝ} (h : IsComputedResidualQuotient rnd u c a b d y) (hd : d ≠ 0)
    (hk : ((k + 1 : ℕ) : ℝ) * u < 1) :
    ∃ (θ₀ : ℝ) (θ : Fin k → ℝ), |θ₀| ≤ roundingGamma u (k + 1) ∧
      (∀ i, |θ i| ≤ roundingGamma u (k + 1)) ∧
      d * y * (1 + θ₀) = c - ∑ i, a i * b i * (1 + θ i) := by
  obtain ⟨s, hs, δ, hδ, rfl⟩ := h
  have hu := (abs_nonneg δ).trans hδ
  have hu1 : u < 1 := lt_one_of_natCast_mul_lt_one (by omega) hk
  have hδ0 : 1 + δ ≠ 0 := by linarith [(abs_le.1 hδ).1]
  obtain ⟨θ₀, θ, hθ₀, hθ, heq⟩ := hs.exists_eq (natCast_mul_lt_one_of_le (by omega) hk)
  -- The rounding of the division joins the factor on `y` as `(1 + δ)⁻¹`.
  refine ⟨(1 + θ₀) * (1 + δ)⁻¹ - 1, θ, abs_one_add_mul_inv_one_add_sub_one_le hk hθ₀ hδ,
    fun i ↦ (hθ i).trans (roundingGamma_mono hu k.le_succ hk), ?_⟩
  rw [← heq, add_sub_cancel]
  field_simp

/-- If `y (1 + θ₀) = c - ∑ aₚ bₚ (1 + θₚ)` with all `|θ| ≤ g`, then
`|∑ aₚ bₚ + y - c| ≤ g (∑ |aₚ| |bₚ| + |y|)`. -/
theorem abs_sum_add_sub_le {ι : Type*} [Fintype ι] {a b θ : ι → ℝ} {c y θ₀ g : ℝ}
    (hθ₀ : |θ₀| ≤ g) (hθ : ∀ p, |θ p| ≤ g)
    (heq : y * (1 + θ₀) = c - ∑ p, a p * b p * (1 + θ p)) :
    |∑ p, a p * b p + y - c| ≤ g * (∑ p, |a p| * |b p| + |y|) := by
  have hc : ∑ p, a p * b p + y - c = -(y * θ₀) - ∑ p, a p * b p * θ p := by
    have : ∑ p, a p * b p * (1 + θ p) = ∑ p, a p * b p + ∑ p, a p * b p * θ p := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    linarith
  rw [hc, mul_add, Finset.mul_sum]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul, add_comm]
  refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_))
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hθ₀ (abs_nonneg _))
  rw [abs_mul, abs_mul, mul_comm g]
  exact mul_le_mul_of_nonneg_left (hθ p) (by positivity)

/-- If the products `aₚ bₚ` vanish for `p > k` and
`aₖ bₖ (1 + θ₀) = c - ∑_{p<k} aₚ bₚ (1 + θₚ)` with all `|θ| ≤ g`, then
`|∑ aₚ bₚ - c| ≤ g ∑ |aₚ| |bₚ|`. -/
theorem abs_sum_mul_sub_le {n : ℕ} (k : Fin n) {a b : Fin n → ℝ} {θ : Fin k → ℝ}
    {c θ₀ g : ℝ} (hab : ∀ p, k < p → a p * b p = 0) (hθ₀ : |θ₀| ≤ g) (hθ : ∀ p, |θ p| ≤ g)
    (heq : a k * b k * (1 + θ₀) =
      c - ∑ p : Fin k, a (Fin.castLE k.isLt.le p) * b (Fin.castLE k.isLt.le p) * (1 + θ p)) :
    |∑ p, a p * b p - c| ≤ g * ∑ p, |a p| * |b p| := by
  have habs (p : Fin n) (hp : k < p) : |a p| * |b p| = 0 := by
    rw [← abs_mul, hab p hp, abs_zero]
  rw [Fin.sum_univ_eq_sum_castLE_add k _ hab, Fin.sum_univ_eq_sum_castLE_add k _ habs,
    ← abs_mul]
  exact abs_sum_add_sub_le hθ₀ hθ heq

end TauCeti
