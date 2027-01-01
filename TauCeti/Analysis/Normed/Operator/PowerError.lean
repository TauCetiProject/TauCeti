/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.Ring.GeomSum

/-!
# Bounds for powers and products of operators, and for the iterates of two operators along an orbit

Let `c` and `e` be bounded operators on a seminormed space and `x` a vector. If the powers
`c ^ k`, `k < n`, are bounded by `K` and the one-step error `c y - e y` is at most `δ` at every
point `y = e ^ k x`, `k < n`, of the `e`-orbit of `x`, then
`‖c ^ n x - e ^ n x‖ ≤ n K δ` (`ContinuousLinearMap.norm_pow_apply_sub_pow_apply_le`).

The proof applies each term of the telescoping identity
`c ^ n - e ^ n = ∑_{k < n} c ^ (n - 1 - k) * (c - e) * e ^ k`
(`TauCeti.sum_range_pow_mul_sub_mul_pow`) to `x`. Only the errors along the single orbit of `x`
enter, not the operator norm of `c - e`. For a time-stepping scheme `c = C τ` approximating the
exact step `e = S τ` of an evolution, this is the estimate that turns a bound on the local
(one-step) error into a bound on the global error after `n` steps.

The powers of a single operator with `‖c‖ ≤ K` satisfy `‖c ^ n‖ ≤ K ^ n` for every `n`, also on the
trivial space (`ContinuousLinearMap.norm_pow_le_pow`).

Let `D i`, `i ∈ ι`, be operators, and let each operator in a list `Ks` commute with every `D i` and
satisfy `‖K w‖ ≤ c b` whenever `‖D i w‖ ≤ b` for all `i ∈ s`. Then `‖Ks.prod u‖ ≤ c ^ n B`, where
`n` is the length of `Ks` and `B` bounds every product of `n` operators `D i` with `i ∈ s` at `u`
(`ContinuousLinearMap.norm_list_prod_apply_le`). For instance, operators controlled by first
differences have products controlled by mixed differences.

## References

* L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential
  Equations*, 1996, Theorem 4.2 (stated there without proof).
-/

public section

namespace ContinuousLinearMap

open Finset

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- An operator with `‖S‖ ≤ c` satisfies `‖S ^ n‖ ≤ c ^ n` for every `n`, also on the trivial space,
where Mathlib's `norm_pow_le` does not apply. -/
theorem norm_pow_le_pow {S : E →L[𝕜] E} {c : ℝ} (hS : ‖S‖ ≤ c) (n : ℕ) : ‖S ^ n‖ ≤ c ^ n := by
  obtain rfl | hn := n.eq_zero_or_pos
  · rw [pow_zero, pow_zero, one_def]
    exact norm_id_le
  · exact (norm_pow_le' S hn).trans (pow_le_pow_left₀ (norm_nonneg S) hS n)

/-- **Accumulation of one-step errors.** If `‖c ^ k‖ ≤ K` for `k < n` and
`‖c (e ^ k x) - e (e ^ k x)‖ ≤ δ` for `k < n`, then `‖c ^ n x - e ^ n x‖ ≤ n * (K * δ)`. -/
theorem norm_pow_apply_sub_pow_apply_le (c e : E →L[𝕜] E) (x : E) (n : ℕ) {K δ : ℝ}
    (hc : ∀ k < n, ‖c ^ k‖ ≤ K) (he : ∀ k < n, ‖c ((e ^ k) x) - e ((e ^ k) x)‖ ≤ δ) :
    ‖(c ^ n) x - (e ^ n) x‖ ≤ n * (K * δ) := by
  have hterm : ∀ k ∈ range n, ‖(c ^ k * (c - e) * e ^ (n - 1 - k)) x‖ ≤ K * δ := fun k hk ↦ by
    have hk : k < n := mem_range.mp hk
    have hj : n - 1 - k < n := by omega
    calc ‖(c ^ k * (c - e) * e ^ (n - 1 - k)) x‖
        = ‖(c ^ k) (c ((e ^ (n - 1 - k)) x) - e ((e ^ (n - 1 - k)) x))‖ := by
          simp only [mul_apply_eq_comp, sub_apply]
      _ ≤ ‖c ^ k‖ * ‖c ((e ^ (n - 1 - k)) x) - e ((e ^ (n - 1 - k)) x)‖ := le_opNorm _ _
      _ ≤ K * δ := mul_le_mul (hc k hk) (he _ hj) (norm_nonneg _)
          ((norm_nonneg _).trans (hc k hk))
  calc ‖(c ^ n) x - (e ^ n) x‖ = ‖∑ k ∈ range n, (c ^ k * (c - e) * e ^ (n - 1 - k)) x‖ := by
        rw [← sum_apply, TauCeti.sum_range_pow_mul_sub_mul_pow, sub_apply]
    _ ≤ ∑ k ∈ range n, ‖(c ^ k * (c - e) * e ^ (n - 1 - k)) x‖ := norm_sum_le _ _
    _ ≤ n * (K * δ) := by
        simpa only [card_range, nsmul_eq_mul] using sum_le_card_nsmul _ _ _ hterm

/-- **Products of operators controlled by a commuting family.** If each operator `K` in the list
`Ks` commutes with every `D i` and satisfies `‖K w‖ ≤ c b` whenever `‖D i w‖ ≤ b` for all `i ∈ s`,
then `‖Ks.prod u‖ ≤ c ^ n B`, where `n` is the length of `Ks` and `B` bounds `‖(D i₁ ⋯ D iₙ) u‖`
for all `i₁, …, iₙ ∈ s`. -/
theorem norm_list_prod_apply_le {R ι : Type*} [Semiring R] [Module R E] {D : ι → E →L[R] E}
    {s : Set ι} {c : ℝ} {Ks : List (E →L[R] E)} (hcomm : ∀ K ∈ Ks, ∀ i, Commute K (D i))
    (hKs : ∀ K ∈ Ks, ∀ (w : E) (b : ℝ), (∀ i ∈ s, ‖D i w‖ ≤ b) → ‖K w‖ ≤ c * b) {u : E} {B : ℝ}
    (hB : ∀ l : List ι, l.length = Ks.length → (∀ i ∈ l, i ∈ s) → ‖(l.map D).prod u‖ ≤ B) :
    ‖Ks.prod u‖ ≤ c ^ Ks.length * B := by
  induction Ks generalizing u with
  | nil => simpa using hB [] rfl (by simp)
  | cons K Ks ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hcomm hKs
    rw [List.prod_cons, mul_apply_eq_comp, List.length_cons, pow_succ', mul_assoc]
    refine hKs.1 _ _ fun i hi ↦ ?_
    rw [← mul_apply_eq_comp, ← (Commute.list_prod_left _ _ fun K hK ↦ hcomm.2 K hK i).eq,
      mul_apply_eq_comp]
    refine ih hcomm.2 hKs.2 fun l hl hls ↦ ?_
    have := hB (l ++ [i]) (by simp [hl]) (by
      simpa [or_imp, forall_and] using ⟨hls, hi⟩)
    simpa using this

end ContinuousLinearMap
