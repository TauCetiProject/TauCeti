/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Central
public import TauCeti.Probability.RandomWalk.Group.Basic

/-!
# The spectral radius of a nearest-neighbour walk along an element of infinite order

Let `g` be an element of infinite order of a group, and let the step function give weight `a` to
`g` and `b` to `g⁻¹`. A product of `n` steps is `1` exactly when `g` and `g⁻¹` are used equally
often, so the walk returns only at even times, with `p_{2n} = C(2n, n) (a b)ⁿ`. As `C(2n, n)` is
`4ⁿ` up to a factor polynomial in `n`, the spectral radius is `2 √(a b)` for nonnegative `a` and
`b`.

For `a + b = 1` this is the nearest-neighbour walk on a copy of `ℤ` that steps forward with
probability `a`. Its spectral radius is `1` for `a = 1 / 2` and less than `1` otherwise, although
`ℤ` is amenable: Kesten's criterion is about symmetric steps.

The step function is the coefficient function of `single g a + single g⁻¹ b` in the real group
algebra, so that its convolution powers are given by the binomial theorem.

## Main results

* `TauCeti.returnProb_single_add_single_inv_two_mul`: `p_{2n} = C(2n, n) (a b)ⁿ`.
* `TauCeti.returnProb_single_add_single_inv_two_mul_add_one`: `p_{2n+1} = 0`.
* `TauCeti.walkSpectralRadius_single_add_single_inv`: the spectral radius is `2 √(a b)`.
* `TauCeti.not_tendsto_returnProb_single_add_single_inv_rpow`: for positive `a` and `b` the roots
  `p_n^(1/n)` have no limit, so the `limsup` in the definition of the spectral radius is needed.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Proposition 6.6 and its proof, pp. 184–185, for the spectral radius of a walk.
-/

public section

open Filter Finset MonoidAlgebra Topology

namespace TauCeti

variable {G : Type*} [Group G] {g : G}

/-- The binomial expansion of the return probabilities: a product of `n` steps `g` or `g⁻¹` is `1`
exactly when half of them are `g`. -/
private theorem returnProb_single_add_single_inv (hg : ¬IsOfFinOrder g) (a b : ℝ) (n : ℕ) :
    returnProb ⇑(single g a + single g⁻¹ b).coeff n =
      ∑ m ∈ range (n + 1), if 2 * m = n then a ^ m * b ^ (n - m) * n.choose m else 0 := by
  classical
  have hcomm : Commute (single g a) (single g⁻¹ b) := by
    simp [Commute, SemiconjBy, single_mul_single, mul_comm a b]
  rw [returnProb_coeff, hcomm.add_pow, coeff_sum, sum_apply]
  refine sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
  -- `g ^ m * g⁻¹ ^ (n - m) = 1` only for `m = n - m`, as `g` has infinite order
  have h1 : 1 = g ^ m * g⁻¹ ^ (n - m) ↔ 2 * m = n := by
    rw [eq_comm, inv_pow, mul_inv_eq_one, (injective_pow_iff_not_isOfFinOrder.2 hg).eq_iff]
    omega
  rw [single_pow, single_pow, single_mul_single, ← nsmul_eq_mul', coeff_smul_apply,
    coeff_single, Finsupp.single_apply]
  simp only [h1, nsmul_eq_mul]
  split_ifs <;> ring

/-- **Return probabilities at even times.** If `g` has infinite order, the walk with weight `a` at
`g` and `b` at `g⁻¹` has `p_{2n} = C(2n, n) (a b)ⁿ`. -/
theorem returnProb_single_add_single_inv_two_mul (hg : ¬IsOfFinOrder g) (a b : ℝ) (n : ℕ) :
    returnProb ⇑(single g a + single g⁻¹ b).coeff (2 * n) = n.centralBinom * (a * b) ^ n := by
  rw [returnProb_single_add_single_inv hg, sum_eq_single_of_mem n (by simp; omega)
    fun m _ hm ↦ ite_eq_right (by omega), ite_eq_left rfl, Nat.centralBinom, two_mul,
    Nat.add_sub_cancel]
  ring

/-- **No return at odd times.** If `g` has infinite order, a walk with steps `g` and `g⁻¹` has
`p_{2n+1} = 0`. -/
theorem returnProb_single_add_single_inv_two_mul_add_one (hg : ¬IsOfFinOrder g) (a b : ℝ) (n : ℕ) :
    returnProb ⇑(single g a + single g⁻¹ b).coeff (2 * n + 1) = 0 := by
  rw [returnProb_single_add_single_inv hg]
  exact sum_eq_zero fun m _ ↦ ite_eq_right (by omega)

private theorem coeff_single_add_single_inv_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : G) :
    0 ≤ (single g a + single g⁻¹ b).coeff x := by
  classical
  rw [coeff_add, add_apply, coeff_single, Finsupp.single_apply, coeff_single, Finsupp.single_apply]
  split_ifs <;> positivity

/-- **The spectral radius of a nearest-neighbour walk.** If `g` has infinite order and
`a, b ≥ 0`, the walk with weight `a` at `g` and `b` at `g⁻¹` has spectral radius `2 √(a b)`. -/
theorem walkSpectralRadius_single_add_single_inv (hg : ¬IsOfFinOrder g) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    walkSpectralRadius ⇑(single g a + single g⁻¹ b).coeff = 2 * √(a * b) := by
  set μ : G → ℝ := ⇑(single g a + single g⁻¹ b).coeff
  have h0 : ∀ x, 0 ≤ μ x := coeff_single_add_single_inv_nonneg ha hb
  have hsq (n : ℕ) : (2 * √(a * b)) ^ (2 * n) = 4 ^ n * (a * b) ^ n := by
    rw [pow_mul, mul_pow, Real.sq_sqrt (by positivity), mul_pow]
    norm_num
  refine le_antisymm (walkSpectralRadius_le_of_returnProb_le_mul_pow (K := 1) h0 (by positivity)
    (.of_forall fun n ↦ ?_)) ?_
  · -- `C(2n, n) ≤ 4ⁿ`
    rw [one_mul]
    obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
    · rw [returnProb_single_add_single_inv_two_mul hg, hsq]
      gcongr
      exact_mod_cast k.centralBinom_le_four_pow
    · rw [returnProb_single_add_single_inv_two_mul_add_one hg]
      positivity
  · -- If `ρ < 2 √(a b)`, then `4ⁿ ≤ 2 n C(2n, n)` and `p_{2n} ≤ ρ^{2n}` give `1 ≤ 2 n qⁿ` for the
    -- number `q = (ρ / (2 √(a b)))² < 1`, but `n qⁿ → 0`.
    by_contra! hlt
    have hρ := walkSpectralRadius_nonneg h0
    have hr : 0 < 2 * √(a * b) := hρ.trans_lt hlt
    set q := (walkSpectralRadius μ / (2 * √(a * b))) ^ 2
    have hq : q < 1 := pow_lt_one₀ (by positivity) ((div_lt_one hr).2 hlt) two_ne_zero
    have hlim : Tendsto (fun n : ℕ ↦ 2 * (n * q ^ n)) atTop (𝓝 0) := by
      simpa using (tendsto_self_mul_const_pow_of_lt_one (sq_nonneg _) hq).const_mul 2
    obtain ⟨n, hn, hn0⟩ := ((hlim.eventually_lt_const one_pos).and (eventually_gt_atTop 0)).exists
    refine hn.not_ge ?_
    have hp := returnProb_le_walkSpectralRadius_pow h0
      (summable_of_hasFiniteSupport (Finsupp.hasFiniteSupport _)) (2 * n)
    rw [returnProb_single_add_single_inv_two_mul hg] at hp
    have h4 : (4 : ℝ) ^ n ≤ 2 * n * n.centralBinom := by
      exact_mod_cast Nat.four_pow_le_two_mul_self_mul_centralBinom n hn0
    rw [← pow_mul, div_pow, ← mul_assoc, mul_div_assoc', one_le_div (by positivity), hsq]
    calc 4 ^ n * (a * b) ^ n ≤ 2 * n * n.centralBinom * (a * b) ^ n := by gcongr
      _ = 2 * n * (n.centralBinom * (a * b) ^ n) := by ring
      _ ≤ 2 * n * walkSpectralRadius μ ^ (2 * n) := by gcongr

/-- **The roots of the return probabilities need not converge.** If `g` has infinite order and
`a, b > 0`, then `p_n^(1/n)` has no limit for the walk with weight `a` at `g` and `b` at `g⁻¹`: it
is `0` at odd times, while its `limsup` is `2 √(a b) > 0`. -/
theorem not_tendsto_returnProb_single_add_single_inv_rpow (hg : ¬IsOfFinOrder g) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (l : ℝ) :
    ¬Tendsto (fun n : ℕ ↦ returnProb ⇑(single g a + single g⁻¹ b).coeff n ^ (n : ℝ)⁻¹) atTop
      (𝓝 l) := by
  intro h
  have hl : l = 2 * √(a * b) := by
    rw [← walkSpectralRadius_single_add_single_inv hg ha.le hb.le, walkSpectralRadius_def,
      h.limsup_eq]
  have hodd : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ show n ≤ 2 * n + 1 by omega) tendsto_id
  have h0 : l = 0 := by
    refine tendsto_nhds_unique (h.comp hodd) (tendsto_const_nhds.congr fun n ↦ ?_)
    rw [Function.comp_apply, returnProb_single_add_single_inv_two_mul_add_one hg,
      Real.zero_rpow (by positivity)]
  have : 0 < 2 * √(a * b) := by positivity
  exact this.ne' (hl.symm.trans h0)

end TauCeti
