/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Central
public import TauCeti.Probability.RandomWalk.Group.Basic
import TauCeti.Analysis.SpecificLimits.NatPowLe

/-!
# The spectral radius of a symmetric nearest-neighbour walk along an element of infinite order

Let `g` be an element of infinite order of a group, and let the step function give the same weight
`a` to `g` and to `g⁻¹`. A product of `n` steps is `1` exactly when `g` and `g⁻¹` are used equally
often, so the walk returns only at even times, with `p_{2n} = C(2n, n) a^{2n}`. As `C(2n, n)` is
`4ⁿ` up to a factor polynomial in `n`, the spectral radius is `2 a` for nonnegative `a`.

For `a = 1 / 2` this is the simple random walk on a copy of `ℤ`, with spectral radius `1`.

The step function is the coefficient function of `single g a + single g⁻¹ a` in the real group
algebra, so that its convolution powers are given by the binomial theorem.

## Main results

* `TauCeti.returnProb_single_add_single_inv_two_mul`: `p_{2n} = C(2n, n) a^{2n}`.
* `TauCeti.returnProb_single_add_single_inv_two_mul_add_one`: `p_{2n+1} = 0`.
* `TauCeti.walkSpectralRadius_single_add_single_inv`: the spectral radius is `2 a`.
* `TauCeti.not_tendsto_returnProb_single_add_single_inv_rpow`: for positive `a` the roots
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
private theorem returnProb_single_add_single_inv (hg : ¬IsOfFinOrder g) (a : ℝ) (n : ℕ) :
    returnProb ⇑(single g a + single g⁻¹ a).coeff n =
      ∑ m ∈ range (n + 1), if 2 * m = n then a ^ n * n.choose m else 0 := by
  classical
  have hcomm : Commute (single g a) (single g⁻¹ a) :=
    single_commute_single (Commute.refl g).inv_right (.refl a)
  rw [returnProb_coeff, hcomm.add_pow, coeff_sum, sum_apply]
  refine sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
  -- `g ^ m * g⁻¹ ^ (n - m) = 1` only for `m = n - m`, as `g` has infinite order
  have h1 : 1 = g ^ m * g⁻¹ ^ (n - m) ↔ 2 * m = n := by
    rw [eq_comm, inv_pow, mul_inv_eq_one, (injective_pow_iff_not_isOfFinOrder.2 hg).eq_iff]
    omega
  rw [single_pow, single_pow, single_mul_single, pow_mul_pow_sub a hmn, ← nsmul_eq_mul',
    coeff_smul_apply, coeff_single, Finsupp.single_apply]
  simp only [h1, nsmul_eq_mul]
  split_ifs <;> ring

/-- **Return probabilities at even times.** If `g` has infinite order, the walk with weight `a` at
each of `g` and `g⁻¹` has `p_{2n} = C(2n, n) a^{2n}`. -/
theorem returnProb_single_add_single_inv_two_mul (hg : ¬IsOfFinOrder g) (a : ℝ) (n : ℕ) :
    returnProb ⇑(single g a + single g⁻¹ a).coeff (2 * n) = n.centralBinom * a ^ (2 * n) := by
  rw [returnProb_single_add_single_inv hg, sum_eq_single_of_mem n (by simp; omega)
    fun m _ hm ↦ ite_eq_right (by omega), ite_eq_left rfl, Nat.centralBinom, mul_comm]

/-- **No return at odd times.** If `g` has infinite order, a walk with steps `g` and `g⁻¹` has
`p_{2n+1} = 0`. -/
theorem returnProb_single_add_single_inv_two_mul_add_one (hg : ¬IsOfFinOrder g) (a : ℝ) (n : ℕ) :
    returnProb ⇑(single g a + single g⁻¹ a).coeff (2 * n + 1) = 0 := by
  rw [returnProb_single_add_single_inv hg]
  exact sum_eq_zero fun m _ ↦ ite_eq_right (by omega)

/-- **The spectral radius of a nearest-neighbour walk.** If `g` has infinite order and
`a ≥ 0`, the walk with weight `a` at each of `g` and `g⁻¹` has spectral radius `2 a`. -/
theorem walkSpectralRadius_single_add_single_inv (hg : ¬IsOfFinOrder g) {a : ℝ} (ha : 0 ≤ a) :
    walkSpectralRadius ⇑(single g a + single g⁻¹ a).coeff = 2 * a := by
  set μ : G → ℝ := ⇑(single g a + single g⁻¹ a).coeff
  have h0 (x : G) : 0 ≤ μ x := by
    simp only [μ, coeff_add, coeff_single, add_apply]
    exact add_nonneg (Finsupp.single_nonneg.2 ha x) (Finsupp.single_nonneg.2 ha x)
  have hsq (n : ℕ) : (2 * a) ^ (2 * n) = 4 ^ n * a ^ (2 * n) := by
    rw [mul_pow, pow_mul 2]
    norm_num
  have hsum : HasSum μ (2 * a) := by
    classical
    simp only [μ, coeff_add, coeff_single, FunLike.coe_add, Finsupp.coe_single, two_mul]
    exact (hasSum_pi_single g a).add (hasSum_pi_single g⁻¹ a)
  -- the spectral radius is at most the total mass `2 a`
  refine le_antisymm (walkSpectralRadius_le h0 hsum) ?_
  -- `4ⁿ ≤ 2 n C(2n, n)` and `p_{2n} ≤ ρ^{2n}` give `(2 a)^{2n} ≤ 2 n ρ^{2n}`, and the
  -- factor `2 n` cannot make up for a larger base.
  refine le_of_sq_le_sq (Real.le_of_eventually_pow_le_mul_pow_mul_pow (C := 2) (k := 1)
    (sq_nonneg _) ((eventually_gt_atTop 0).mono fun n hn0 ↦ ?_)) (walkSpectralRadius_nonneg h0)
  have hp := returnProb_le_walkSpectralRadius_pow h0 hsum.summable (2 * n)
  rw [returnProb_single_add_single_inv_two_mul hg] at hp
  have h4 : (4 : ℝ) ^ n ≤ 2 * n * n.centralBinom := by
    exact_mod_cast Nat.four_pow_le_two_mul_self_mul_centralBinom n hn0
  rw [← pow_mul, ← pow_mul, pow_one, hsq]
  calc 4 ^ n * a ^ (2 * n) ≤ 2 * n * n.centralBinom * a ^ (2 * n) := by gcongr
    _ = 2 * n * (n.centralBinom * a ^ (2 * n)) := by ring
    _ ≤ 2 * n * walkSpectralRadius μ ^ (2 * n) := by gcongr

/-- **The roots of the return probabilities need not converge.** If `g` has infinite order and
`a > 0`, then `p_n^(1/n)` has no limit for the walk with weight `a` at each of `g` and `g⁻¹`: it is
`0` at odd times, while its `limsup` is `2 a > 0`. -/
theorem not_tendsto_returnProb_single_add_single_inv_rpow (hg : ¬IsOfFinOrder g) {a : ℝ}
    (ha : 0 < a) (l : ℝ) :
    ¬Tendsto (fun n : ℕ ↦ returnProb ⇑(single g a + single g⁻¹ a).coeff n ^ (n : ℝ)⁻¹) atTop
      (𝓝 l) := by
  intro h
  have hl : l = 2 * a := by
    rw [← walkSpectralRadius_single_add_single_inv hg ha.le, walkSpectralRadius_def,
      h.limsup_eq]
  have hodd : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ show n ≤ 2 * n + 1 by omega) tendsto_id
  have h0 : l = 0 := by
    refine tendsto_nhds_unique (h.comp hodd) (tendsto_const_nhds.congr fun n ↦ ?_)
    rw [Function.comp_apply, returnProb_single_add_single_inv_two_mul_add_one hg,
      Real.zero_rpow (by positivity)]
  have : 0 < 2 * a := by positivity
  exact this.ne' (hl.symm.trans h0)

end TauCeti
