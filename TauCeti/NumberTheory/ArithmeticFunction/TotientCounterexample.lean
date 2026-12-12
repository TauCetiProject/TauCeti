/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Failure of the totient comparison without monotonicity

A cost c spread over all divisors n of M gives each n the weight c n/M.
The totient-weighted sum of the block is exactly c, whereas the unweighted
sum is c times the sum of reciprocals of the divisors of M. Factorials
make this factor arbitrarily large. Adding overlapping blocks with geometric
cost gives a null sequence. Its ratio to n even decreases along multiples.

This is the divisor construction behind the failure of the unrestricted
Khinchin criterion without monotonicity.

## References

* R. J. Duffin and A. C. Schaeffer, *Khintchine's problem in metric
  Diophantine approximation*, Duke Math. J. 8 (1941), 243–255.
-/

open Filter Topology Finset

namespace TotientBlock

theorem large (B : ℝ) : ∃ M : ℕ, 0 < M ∧ B < ∑ n ∈ M.divisors, (n : ℝ) / M := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, B < ∑ n ∈ range N, 1 / (n : ℝ) := by
    by_contra! h
    exact Real.not_summable_one_div_natCast
      (summable_of_sum_range_le (fun _ ↦ by positivity) h)
  let M := N.factorial
  have hm : 0 < M := Nat.factorial_pos _
  refine ⟨M, hm, hN.trans_le ?_⟩
  rw [← Nat.sum_div_divisors M (fun n ↦ (n : ℝ) / M)]
  have he (n : ℕ) (hn : n ∈ M.divisors) : ((M / n : ℕ) : ℝ) / M = 1 / n := by
    have hp := Nat.pos_of_mem_divisors hn
    rw [Nat.cast_div (Nat.mem_divisors.mp hn).1 (by positivity)]
    field_simp
  have hz : ∑ n ∈ (range N).erase 0, 1 / (n : ℝ) = ∑ n ∈ range N, 1 / (n : ℝ) := by
    refine sum_subset (erase_subset _ _) ?_
    intro n hn h
    have : n = 0 := by_contra fun ht ↦ h (mem_erase.mpr ⟨ht, hn⟩)
    simp [this]
  rw [sum_congr rfl he, ← hz]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
  intro n hn
  obtain ⟨h,hh⟩ := mem_erase.mp hn
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial (Nat.pos_of_ne_zero h)
    (mem_range.mp hh).le, hm.ne'⟩

noncomputable def cost (i : ℕ) : ℝ := (1 / 2 : ℝ)^i / 4

theorem cost_pos (i : ℕ) : 0 < cost i := by unfold cost; positivity
theorem costs : Summable cost := summable_geometric_two.div_const _
theorem total : ∑' i, cost i = 1 / 2 := by
  unfold cost
  rw [tsum_div_const, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

noncomputable def radius (M : ℕ → ℕ) (n i : ℕ) : ℝ :=
  if n ∈ (M i).divisors then cost i / M i else 0

theorem nn (M : ℕ → ℕ) (n i : ℕ) : 0 ≤ radius M n i := by
  unfold radius
  split
  · exact div_nonneg (cost_pos _).le (by positivity)
  exact le_rfl

theorem small (M : ℕ → ℕ) (n i : ℕ) : n * radius M n i ≤ cost i := by
  unfold radius
  split
  · rename_i h
    obtain ⟨hd,hp⟩ := Nat.mem_divisors.mp h
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (M i : ℝ)), mul_comm]
    have hu := Nat.le_of_dvd (Nat.pos_of_ne_zero hp) hd
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (cost_pos i).le
  simpa using (cost_pos i).le

theorem finite (M : ℕ → ℕ) (n : ℕ) : Summable (radius M n) := by
  refine Summable.of_nonneg_of_le (nn M n) (fun i ↦ ?_) costs
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simpa [radius, hn] using (cost_pos i).le
  exact (le_mul_of_one_le_left (nn M n i) (by exact_mod_cast hn)).trans (small M n i)

theorem decreasing (M : ℕ → ℕ) {q n : ℕ} (h : q ∣ n) :
    ∑' i, radius M n i ≤ ∑' i, radius M q i := by
  refine (finite M n).tsum_le_tsum (fun i ↦ ?_) (finite M q)
  by_cases hn : n ∈ (M i).divisors
  · obtain ⟨hd,hp⟩ := Nat.mem_divisors.mp hn
    simp [radius, hn, Nat.mem_divisors.mpr ⟨h.trans hd,hp⟩]
  simpa only [radius, ite_eq_right hn] using nn M q i

noncomputable def weight (M : ℕ → ℕ) (n : ℕ) : ℝ := n * ∑' i, radius M n i

theorem bounds (M : ℕ → ℕ) (n : ℕ) : 0 ≤ weight M n ∧ weight M n ≤ 1 / 2 := by
  refine ⟨mul_nonneg (by positivity) (tsum_nonneg (nn M n)), ?_⟩
  rw [weight, ← (finite M n).tsum_mul_left, ← total]
  exact ((finite M n).mul_left _).tsum_le_tsum (small M n) costs

theorem vanishes (M : ℕ → ℕ) : Tendsto (weight M) atTop (𝓝 0) := by
  have he (n : ℕ) : weight M n = ∑' i, n * radius M n i :=
    ((finite M n).tsum_mul_left _).symm
  simp_rw [show weight M = _ from funext he]
  have h := tendsto_tsum_of_dominated_convergence (f := fun n i ↦ n * radius M n i)
    (𝓕 := atTop) (g := fun _ ↦ (0 : ℝ)) costs
  rw [tsum_zero] at h
  apply h
  · intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (M i)] with n hn
    have hh : n ∉ (M i).divisors := fun h ↦ hn.not_ge (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp h).2) (Nat.mem_divisors.mp h).1)
    simp [radius, hh]
  exact Eventually.of_forall fun n i ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (nn M n i))]
    exact small M n i

theorem block_price (M : ℕ → ℕ) (h : ∀ i, 0 < M i) (i : ℕ) :
    ∑ n ∈ (M i).divisors, (n.totient : ℝ) * radius M n i = cost i := by
  have hp := h i
  have he (n : ℕ) (hn : n ∈ (M i).divisors) : (n.totient : ℝ) * radius M n i =
      (n.totient : ℝ) * (cost i / M i) := by simp [radius, hn]
  rw [sum_congr rfl he, ← sum_mul, ← Nat.cast_sum, Nat.sum_totient,
    mul_div_cancel₀ _ (by positivity)]

theorem priced (M : ℕ → ℕ) (h : ∀ i, 0 < M i) :
    Summable fun n : ℕ ↦ (n.totient : ℝ) * ∑' i, radius M n i := by
  refine summable_of_sum_le (c := 1/2)
    (fun n ↦ mul_nonneg (by positivity) (tsum_nonneg (nn M n))) ?_
  intro S
  have hs (n : ℕ) (_ : n ∈ S) := (finite M n).mul_left (n.totient : ℝ)
  simp_rw [← (finite M _).tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs, ← total]
  refine (summable_sum hs).tsum_le_tsum (fun i ↦ ?_) costs
  rw [← block_price M h i]
  classical
  calc
    _ = ∑ n ∈ S ∩ (M i).divisors, (n.totient : ℝ) * radius M n i := by
      symm
      refine sum_subset inter_subset_left ?_
      intro n hn hne
      have hh : n ∉ (M i).divisors := fun h ↦ hne (mem_inter.mpr ⟨hn, h⟩)
      simp [radius, hh]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun n _ _ ↦ mul_nonneg (by positivity) (nn M n i))

theorem divergent (M : ℕ → ℕ)
    (h : ∀ i : ℕ, (i : ℝ) / cost i < ∑ n ∈ (M i).divisors, (n : ℝ) / M i) :
    ¬ Summable (weight M) := by
  intro hs
  obtain ⟨i, hi⟩ := exists_nat_gt (∑' n, weight M n)
  apply hi.not_ge
  refine ((hs.sum_le_tsum (M i).divisors (fun n _ ↦ (bounds M n).1)).trans' ?_)
  have hu := (div_lt_iff₀ (cost_pos i)).mp (h i)
  rw [sum_mul] at hu
  refine hu.le.trans (sum_le_sum fun n hn ↦ ?_)
  have he : (n : ℝ) / M i * cost i = n * radius M n i := by
    rw [radius, ite_eq_left hn]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left ((finite M n).le_tsum i (fun j _ ↦ nn M n j)) (by positivity)

theorem weight_div (M : ℕ → ℕ) (n : ℕ) :
    weight M n / n = ∑' i, radius M n i := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h, radius]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem weighted_series (M : ℕ → ℕ) (h : ∀ i, 0 < M i) :
    Summable (fun n : ℕ ↦ weight M n * n.totient / n) := by
  refine (priced M h).congr fun n ↦ ?_
  rw [← weight_div, mul_comm (weight M n), mul_div_assoc]

end TotientBlock

open TotientBlock in
/-- Even decay to zero and monotonicity of the normalized radii along multiples
do not suffice for divergence to transfer to the totient-weighted sum. -/
public theorem Nat.exists_not_summable_summable_mul_totient_div :
    ∃ ψ : ℕ → ℝ, (∀ n, 0 ≤ ψ n ∧ ψ n ≤ 1 / 2) ∧ Tendsto ψ atTop (𝓝 0) ∧
      (∀ q n : ℕ, q ∣ n → ψ n / n ≤ ψ q / q) ∧
      ¬ Summable ψ ∧ Summable (fun n : ℕ ↦ ψ n * n.totient / n) := by
  choose M hp hu using fun i : ℕ ↦ large ((i : ℝ) / cost i)
  refine ⟨weight M, bounds M, vanishes M, ?_, divergent M hu, weighted_series M hp⟩
  intro q n h
  rw [weight_div, weight_div]
  exact decreasing M h
