/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm

/-!
# Quantitative Sobolev assembly from directional derivatives

Given `W^{k,p}` witnesses for the weak derivatives of an `Lᵖ` function along an orthonormal
basis, quantitative assembly produces a `W^{k+1,p}` witness with the same `Lᵖ` value.
In dimension `n`, the highest weak derivative is bounded by `n^k` times the sum of the
witness norms. The graph norm is bounded by the value norm plus that sum multiplied by
`1 + n + ⋯ + n^k`. These bounds apply for `1 ≤ p ≤ ∞` and give the reconstruction
estimate needed for uniform bounds on Sobolev products and quotients.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti.Wkp

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]

private theorem norm_iteratedLineDerivZeroL_basis_le (b : OrthonormalBasis ι ℝ E) (k : ℕ)
    (r : Fin k → ι) (u : Wkp μ Ω p k) :
    ‖iteratedLineDerivZeroL k (b ∘ r) u‖ ≤ ‖u‖ := by
  cases k with
  | zero => simp
  | succ k =>
    refine (norm_iteratedLineDerivZeroL_succ_apply_le k (b ∘ r) u).trans ?_
    simpa only [Function.comp_apply, b.orthonormal.1, Finset.prod_const_one, one_mul] using
      norm_iteratedGradient_le k u

/-- The highest derivative of an order-`k+1` Sobolev function is bounded by the sum of the
order-`k` norms of its first directional derivatives, with factor `n^k` in dimension `n`.
The estimate holds for every `1 ≤ p ≤ ∞`. -/
theorem norm_iteratedGradient_le_sum_norm_lineDerivL (b : OrthonormalBasis ι ℝ E) (k : ℕ)
    (u : Wkp μ Ω p (k + 1)) :
    ‖iteratedGradient k u‖ ≤
      (Fintype.card ι : ℝ) ^ k * ∑ i, ‖lineDerivL (b i) k u‖ := by
  classical
  calc
    _ ≤ ∑ r : Fin (k + 1) → ι, ‖iteratedLineDerivZeroL (k + 1) (b ∘ r) u‖ :=
      norm_iteratedGradient_le_sum_norm_iteratedLineDerivZeroL k b u
    _ ≤ ∑ r : Fin (k + 1) → ι, ‖lineDerivL (b (r 0)) k u‖ := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [iteratedLineDerivZeroL_succ, ContinuousLinearMap.comp_apply]
      exact norm_iteratedLineDerivZeroL_basis_le b k (Fin.tail r) _
    _ = ∑ q : ι × (Fin k → ι), ‖lineDerivL (b q.1) k u‖ := by
      symm
      apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => ι))
      intro q
      simp only [Fin.consEquiv_apply, Fin.cons_zero]
    _ = _ := by simp [Fintype.sum_prod_type, nsmul_eq_mul, Finset.mul_sum]

/-- The full order-`k+1` Sobolev norm is bounded by the `Lᵖ` norm of the value plus the sum of
the order-`k` norms of its first directional derivatives. The latter sum has coefficient
`1 + n + ⋯ + n^k`, with `n` the size of the orthonormal basis. -/
theorem norm_le_norm_value_add_sum_norm_lineDerivL (b : OrthonormalBasis ι ℝ E) :
    ∀ (k : ℕ) (u : Wkp μ Ω p (k + 1)),
      ‖u‖ ≤ ‖value (k + 1) u‖ +
        (∑ j ∈ Finset.range (k + 1), (Fintype.card ι : ℝ) ^ j) * ∑ i, ‖lineDerivL (b i) k u‖
  | 0, u => by
      have h := add_le_add_right (norm_iteratedGradient_le_sum_norm_lineDerivL b 0 u)
        ‖lowerOrder 0 u‖
      refine (norm_le_norm_lowerOrder_add_norm_iteratedGradient 0 u).trans ?_
      simpa only [value_succ, value_zero, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
        pow_zero] using h
  | k + 1, u => by
      have hs : (∑ j ∈ Finset.range (k + 1), (Fintype.card ι : ℝ) ^ j) ≥ 0 :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hD : ∑ i, ‖lineDerivL (b i) k (lowerOrder (k + 1) u)‖ ≤
          ∑ i, ‖lineDerivL (b i) (k + 1) u‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← lowerOrder_lineDerivL]
        exact norm_lowerOrder_le k _
      have hlow := (norm_le_norm_value_add_sum_norm_lineDerivL b k (lowerOrder (k + 1) u)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left hD hs) _)
      refine (norm_le_norm_lowerOrder_add_norm_iteratedGradient (k + 1) u).trans
        ((add_le_add hlow (norm_iteratedGradient_le_sum_norm_lineDerivL b (k + 1) u)).trans_eq ?_)
      have hsum := Finset.sum_range_succ (fun j => (Fintype.card ι : ℝ) ^ j) (k + 1)
      rw [← value_succ (k + 1) u, hsum, add_mul, add_assoc]

/-- If the weak first derivatives of an `Lᵖ` function along an orthonormal basis have order-`k`
Sobolev witnesses `d i`, the function has an order-`k+1` witness. Its highest derivative and graph
norm are controlled by the norms of the given witnesses, with constants depending only on the
dimension and order. -/
theorem exists_value_eq_and_norm_le_of_forall_hasWeakLineDerivOn
    (b : OrthonormalBasis ι ℝ E) (u : Lp ℝ p (μ.restrict Ω)) (k : ℕ) (d : ι → Wkp μ Ω p k)
    (hd : ∀ i, HasWeakLineDerivOn μ Ω u (value k (d i)) (b i)) :
    ∃ w : Wkp μ Ω p (k + 1), value (k + 1) w = u ∧
      ‖iteratedGradient k w‖ ≤ (Fintype.card ι : ℝ) ^ k * ∑ i, ‖d i‖ ∧
      ‖w‖ ≤ ‖u‖ + (∑ j ∈ Finset.range (k + 1), (Fintype.card ι : ℝ) ^ j) *
        ∑ i, ‖d i‖ := by
  obtain ⟨w, hw⟩ := exists_value_eq_of_forall_hasWeakLineDerivOn b u k fun i => ⟨d i, hd i⟩
  have heq (i : ι) : lineDerivL (b i) k w = d i := by
    apply lineDerivL_eq_of_hasWeakLineDerivOn
    rw [hw]
    exact hd i
  refine ⟨w, hw, ?_, ?_⟩
  · simpa only [heq] using norm_iteratedGradient_le_sum_norm_lineDerivL b k w
  · simpa only [heq, hw] using norm_le_norm_value_add_sum_norm_lineDerivL b k w

end TauCeti.Wkp
