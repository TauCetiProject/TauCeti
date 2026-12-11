/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.Circle.PowerRecurrence
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Normed.Field.Inversion
import TauCeti.Analysis.Normed.Ring.PowerPerturbation
import TauCeti.NumberTheory.LFunctions.Zeros.BombieriLagarias

/-!
# The Bombieri–Lagarias multiset criterion

The transformation `w = z / (z - 1)` sends points to the right of the critical line
outside the unit disc. For a multiset omitting the pole, nonnegativity of all the
weighted sums of `(1 - w ^ n).re` detects exactly whether such a point occurs.

Under the summability condition of `TauCeti.bombieriLagarias`, the first-order real part
and the quadratic remainder of each power are separately summable. If the largest
modulus is `M > 1`, all smaller moduli have a common bound `r < M`. Their total
contribution grows at most as `n² rⁿ`, while arbitrarily large powers bring all the
maximal phases close to one simultaneously.

## References

* E. Bombieri and J. C. Lagarias, *Complements to Li's criterion for the Riemann hypothesis*,
  J. Number Theory 77 (1999), 274–287, Theorem 1.
-/

public section

open Complex Filter Function Metric Set
open scoped Topology

namespace TauCeti

private noncomputable abbrev dilation (z : ℂ) := z / (z - 1)

private noncomputable abbrev errorWeight (z : ℂ) :=
  |(dilation z - 1).re| + ‖dilation z - 1‖ ^ 2

variable {m : ℂ → ℕ}
  (hs : Summable fun z : ℂ ↦ (m z : ℝ) * (1 + |z.re|) / (1 + ‖z‖) ^ 2)

include hs in
private theorem finite_support_inter_ball (R : ℝ) : (support m ∩ closedBall 1 R).Finite := by
  let B := 2 + |R|
  have hB : 0 < B := by dsimp [B]; positivity
  have hev := hs.tendsto_cofinite_zero.eventually_lt_const (one_div_pos.mpr (sq_pos_of_pos hB))
  refine (eventually_cofinite.mp hev).subset fun z ⟨hm, hz⟩ hlt ↦ ?_
  have hzR := mem_closedBall_iff_norm.mp hz
  have hzB : 1 + ‖z‖ ≤ B := by
    dsimp [B]
    linarith [le_abs_self R, norm_le_norm_add_norm_sub' z 1, norm_one (α := ℂ)]
  have hm₁ : (1 : ℝ) ≤ m z := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have hnum : 1 ≤ (m z : ℝ) * (1 + |z.re|) :=
    one_le_mul_of_one_le_of_one_le hm₁ (by linarith [abs_nonneg z.re])
  exact hlt.not_ge (div_le_div₀ (by positivity) hnum (by positivity)
    (pow_le_pow_left₀ (by positivity) hzB 2))

include hs in
private theorem summable_errorWeight : Summable fun z ↦ (m z : ℝ) * errorWeight z := by
  refine (hs.mul_left 18).of_norm_bounded_eventually ?_
  filter_upwards [(finite_support_inter_ball hs 1).eventually_cofinite_notMem] with z hz
  by_cases hm : m z = 0
  · simp [hm]
  have hd : 1 < ‖z - 1‖ := lt_of_not_ge fun h ↦ hz ⟨hm, mem_closedBall_iff_norm.mpr h⟩
  have hne : z - 1 ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hd)
  have hw : dilation z - 1 = (z - 1)⁻¹ := by
    rw [dilation, div_sub_one hne]
    simp [div_eq_mul_inv]
  have hlin := Complex.abs_inv_re_le_div_norm_sq (z := z - 1) (B := |z.re| + 1)
    (by simpa using abs_sub (z.re) 1)
  have hden : 1 + ‖z‖ ≤ 3 * ‖z - 1‖ := by
    linarith [norm_le_norm_add_norm_sub' z 1, norm_one (α := ℂ)]
  have hsq : (1 + ‖z‖) ^ 2 ≤ 9 * ‖z - 1‖ ^ 2 := by
    convert pow_le_pow_left₀ (by positivity) hden 2 using 1
    ring
  have hsmall : errorWeight z ≤ 18 * (1 + |z.re|) / (1 + ‖z‖) ^ 2 := by
    rw [errorWeight, hw, norm_inv, inv_pow]
    calc
      _ ≤ (|z.re| + 1 + 1) / ‖z - 1‖ ^ 2 := by
        simpa only [add_div, one_div] using add_le_add hlin (le_refl (‖z - 1‖ ^ 2)⁻¹)
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          _ ≤ (|z.re| + 1 + 1) * (9 * ‖z - 1‖ ^ 2) := by gcongr
          _ ≤ _ := by nlinarith only [mul_nonneg (abs_nonneg z.re) (sq_nonneg ‖z - 1‖)]
  rw [Real.norm_of_nonneg (by dsimp [errorWeight]; positivity)]
  calc
    _ ≤ (m z : ℝ) * (18 * (1 + |z.re|) / (1 + ‖z‖) ^ 2) := by gcongr
    _ = _ := by ring

private theorem abs_re_one_sub_dilation_pow_le {r : ℝ} (hr : 1 ≤ r) {z : ℂ}
    (hz : ‖dilation z‖ ≤ r) (n : ℕ) :
    |(1 - dilation z ^ n).re| ≤ (n : ℝ) ^ 2 * r ^ n * errorWeight z := by
  have h := norm_pow_sub_one_sub_nsmul_le (dilation z) hr hz n
  have hlin : (n : ℝ) ≤ (n : ℝ) ^ 2 * r ^ n := by
    calc
      _ ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr)
  let t := dilation z ^ n - 1 - n • (dilation z - 1)
  have hid : dilation z ^ n - 1 = t + n • (dilation z - 1) := by simp [t]
  rw [← abs_neg, ← neg_re, neg_sub, hid, add_re]
  calc
    _ ≤ |t.re| + |(n • (dilation z - 1)).re| := abs_add_le ..
    _ ≤ (n : ℝ) ^ 2 * r ^ n * ‖dilation z - 1‖ ^ 2 + n * |(dilation z - 1).re| := by
      simpa [nsmul_eq_mul, mul_re, abs_mul] using
        add_le_add_right ((abs_re_le_norm t).trans h) ((n : ℝ) * |(dilation z - 1).re|)
    _ ≤ _ := by rw [errorWeight, mul_add, add_comm]; gcongr

include hs in
/-- The Bombieri–Lagarias real-part sums converge absolutely for every natural exponent. -/
theorem summable_mul_re_one_sub_div_sub_one_pow (n : ℕ) :
    Summable fun z : ℂ ↦ (m z : ℝ) * (1 - (z / (z - 1)) ^ n).re := by
  refine ((summable_errorWeight hs).mul_left ((n : ℝ) ^ 2 * 2 ^ n)).of_norm_bounded_eventually ?_
  filter_upwards [(finite_support_inter_ball hs 1).eventually_cofinite_notMem] with z hz
  by_cases hm : m z = 0
  · simp [hm]
  have hw : ‖dilation z‖ ≤ 2 := by
    by_contra! h
    have hball := setOf_le_norm_div_sub_one_subset_closedBall (by norm_num : (1 : ℝ) < 2) h.le
    norm_num at hball
    exact hz ⟨hm, hball⟩
  simpa only [Real.norm_eq_abs, abs_mul, Nat.abs_cast, mul_left_comm] using
    mul_le_mul_of_nonneg_left (abs_re_one_sub_dilation_pow_le (by norm_num) hw n)
      (Nat.cast_nonneg (m z))

include hs in
private theorem tsum_le_of_dilation_gap (s : Finset ℂ) {r M : ℝ} (hr : 1 ≤ r)
    (hgap : ∀ z ∉ s, m z ≠ 0 → ‖dilation z‖ ≤ r) {n : ℕ}
    (hphase : ∀ z ∈ s, M ^ n / 2 ≤ (dilation z ^ n).re) :
    (∑' z, (m z : ℝ) * (1 - dilation z ^ n).re) ≤
      (∑ z ∈ s, (m z : ℝ)) * (1 - M ^ n / 2) +
      (n : ℝ) ^ 2 * r ^ n * ∑' z : {z // z ∉ s}, (m z : ℝ) * errorWeight z := by
  rw [← (summable_mul_re_one_sub_div_sub_one_pow hs n).sum_add_tsum_subtype_compl s, Finset.sum_mul,
    ← tsum_mul_left]
  refine add_le_add (Finset.sum_le_sum fun z hz ↦ ?_) ?_
  · simp only [sub_re, one_re]
    gcongr
    exact hphase z hz
  · refine ((summable_mul_re_one_sub_div_sub_one_pow hs n).subtype _).tsum_le_tsum (fun z ↦ ?_)
      (((summable_errorWeight hs).subtype _).mul_left _)
    by_cases hm : m z = 0
    · simp [hm]
    have hb := (le_abs_self _).trans (abs_re_one_sub_dilation_pow_le hr
      (hgap z z.property hm) n)
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (m z))

include hs in
private theorem frequently_tsum_neg_of_maximal_dilation (s : Finset ℂ) {r M : ℝ}
    (hr : 1 < r) (hrM : r < M) (hmass : 0 < ∑ z ∈ s, (m z : ℝ))
    (hmax : ∀ z ∈ s, ‖dilation z‖ = M) (hgap : ∀ z ∉ s, m z ≠ 0 → ‖dilation z‖ ≤ r) :
    ∃ᶠ n : ℕ in atTop, (∑' z, (m z : ℝ) * (1 - dilation z ^ n).re) < 0 := by
  let A := ∑ z ∈ s, (m z : ℝ)
  let C := ∑' z : {z // z ∉ s}, (m z : ℝ) * errorWeight z
  have hM := hr.trans hrM
  have hM₀ := zero_lt_one.trans hM
  -- After division by Mⁿ, the constant and the entire smaller-modulus tail tend to zero.
  have hlim : Tendsto (fun n : ℕ ↦ A * (M ^ n)⁻¹ + ((n : ℝ) ^ 2 * (r / M) ^ n) * C)
      atTop (𝓝 0) := by
    have hi := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hM)
    have ht := tendsto_pow_const_mul_const_pow_of_lt_one 2
      (div_nonneg (zero_le_one.trans hr.le) hM₀.le) ((div_lt_one hM₀).mpr hrM)
    simpa using (hi.const_mul A).add (ht.mul_const C)
  have hsmall := hlim.eventually_lt_const (half_pos hmass)
  have hrec := Complex.frequently_mul_norm_pow_le_re_pow (fun z : s ↦ dilation z)
    (c := 1 / 2) (by norm_num)
  refine (hrec.and_eventually hsmall).mono fun n ⟨hn, htail⟩ ↦ ?_
  have hphase (z : ℂ) (hz : z ∈ s) : M ^ n / 2 ≤ (dilation z ^ n).re := by
    simpa only [hmax z hz, one_div, inv_mul_eq_div] using hn ⟨z, hz⟩
  refine (tsum_le_of_dilation_gap hs s hr.le hgap hphase).trans_lt ?_
  have hbound : A + (n : ℝ) ^ 2 * r ^ n * C < A / 2 * M ^ n := by
    apply (div_lt_iff₀ (pow_pos hM₀ n)).mp
    rw [add_div]
    rw [div_pow] at htail
    simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using htail
  dsimp only [A, C] at hbound
  linarith only [hbound]

/-- **The Bombieri–Lagarias criterion.** For a multiset omitting one with summable weights
`m z * (1 + |z.re|) / (1 + ‖z‖)²`, the real-part power sums converge absolutely. All of them
are nonnegative exactly when the multiset is supported in the half-plane `re z ≤ 1/2`. -/
theorem bombieriLagarias (m : ℂ → ℕ) (h₁ : m 1 = 0)
    (hs : Summable fun z : ℂ ↦ (m z : ℝ) * (1 + |z.re|) / (1 + ‖z‖) ^ 2) :
    (∀ n : ℕ, Summable fun z : ℂ ↦ (m z : ℝ) * (1 - (z / (z - 1)) ^ n).re) ∧
      ((∀ z, m z ≠ 0 → z.re ≤ 1 / 2) ↔
        ∀ n : ℕ, 0 ≤ ∑' z, (m z : ℝ) * (1 - (z / (z - 1)) ^ n).re) := by
  classical
  refine ⟨summable_mul_re_one_sub_div_sub_one_pow hs, ?_, ?_⟩
  · intro h n
    refine tsum_nonneg fun z ↦ ?_
    rcases eq_or_ne (m z) 0 with hm | hm
    · simp [hm]
    have hw : ‖dilation z‖ ≤ 1 := not_lt.mp fun hlt ↦
      ((Complex.one_lt_norm_div_sub_one_iff z).mp hlt).2.not_ge (h z hm)
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    rw [sub_re, one_re, sub_nonneg]
    refine (re_le_norm _).trans ?_
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hw
  · intro h z hz
    by_contra! hright
    obtain ⟨r, M, hr, hrM, hgreat, hfin, hgap⟩ :=
      (support m).exists_finite_maximal_norm_div_sub_one (finite_support_inter_ball hs)
        ⟨z, hz, fun heq ↦ hz (heq ▸ h₁), hright⟩
    let s := hfin.toFinset
    have hmem (u : ℂ) : u ∈ s ↔ m u ≠ 0 ∧ ‖dilation u‖ = M := hfin.mem_toFinset
    obtain ⟨u, hu, huM⟩ := hgreat.1
    have hmass : 0 < ∑ z ∈ s, (m z : ℝ) :=
      Finset.sum_pos' (fun i _ ↦ Nat.cast_nonneg _) ⟨u, (hmem u).2 ⟨hu, huM⟩,
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu)⟩
    obtain ⟨n, hn⟩ := (frequently_tsum_neg_of_maximal_dilation hs s hr hrM hmass
      (fun i hi ↦ ((hmem i).1 hi).2)
      (fun i hi hm ↦ hgap i hm fun he ↦ hi ((hmem i).2 ⟨hm, he⟩))).exists
    exact hn.not_ge (h n)

end TauCeti
