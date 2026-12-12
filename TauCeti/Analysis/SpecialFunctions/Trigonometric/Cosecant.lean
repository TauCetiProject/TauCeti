/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.HermiteHadamard
import TauCeti.Analysis.Convex.Integral
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Order.Interval.Set.Disjoint

/-!
# Cosecant sums and integrals

The sum of `1 / sin (π k / q)` over the nonzero frequencies `1 ≤ k < q` is bounded
by `(2q / π) log (4q / π)`. The leading constant `2 / π` is used in explicit
Pólya–Vinogradov bounds for character interval sums. For squared cosecant we give convexity,
an integral formula, and a comparison of weighted sums at separated points with an interval
integral.

The midpoint integral comparison is from C. Pomerance, *Remarks on the Pólya–Vinogradov
inequality*, Integers 11 (2011), 531–542, proof of Lemma 4. Here the symmetric integral is
bounded directly by `x < tan x`, so no positive inverse-square correction is needed.
-/

public section

open Set MeasureTheory intervalIntegral
namespace Real

/-- Cosecant is convex on `(0, π)`: it is the decreasing convex reciprocal composed with
positive concave sine. -/
theorem convexOn_inv_sin_Ioo : ConvexOn ℝ (Ioo 0 π) (fun x ↦ (sin x)⁻¹) := by
  have hsin := strictConcaveOn_sin_Icc.concaveOn.subset Ioo_subset_Icc_self (convex_Ioo 0 π)
  have hinv : ConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ x⁻¹) := by
    simpa only [zpow_neg_one] using (convexOn_zpow (𝕜 := ℝ) (-1))
  have himg : sin '' Ioo 0 π ⊆ Ioi 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hconv : Convex ℝ (sin '' Ioo 0 π) :=
    (isPreconnected_Ioo.image sin continuous_sin.continuousOn).convex
  exact (hinv.subset himg hconv).comp_concaveOn hsin (inv_antitoneOn_Ioi.mono himg)

/-- The derivative of `log (tan (x / 2))` is cosecant wherever `sin x` is nonzero. -/
theorem hasDerivAt_log_tan_half {x : ℝ} (hx : sin x ≠ 0) :
    HasDerivAt (fun t ↦ log (tan (t / 2))) (sin x)⁻¹ x := by
  have hs : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    rw [← sin_two_mul, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hs' : sin (x / 2) ≠ 0 := fun h ↦ hx (by simp [hs, h])
  have hc : cos (x / 2) ≠ 0 := fun h ↦ hx (by simp [hs, h])
  have ht : tan (x / 2) ≠ 0 := by rw [tan_eq_sin_div_cos]; exact div_ne_zero hs' hc
  have h : HasDerivAt (fun t ↦ tan (t / 2)) (1 / cos (x / 2) ^ 2 * (1 / 2)) x := by
    simpa only [Function.comp_def, id_eq, smul_eq_mul, mul_comm] using
      (hasDerivAt_tan hc).scomp x ((hasDerivAt_id x).div_const 2)
  convert h.log ht using 1
  rw [hs, tan_eq_sin_div_cos]
  field_simp

/-- The integral of cosecant on an interval not containing a zero of sine. -/
theorem integral_inv_sin {a b : ℝ} (hne : ∀ x ∈ uIcc a b, sin x ≠ 0) :
    (∫ x in a..b, (sin x)⁻¹) = log (tan (b / 2)) - log (tan (a / 2)) :=
  integral_eq_sub_of_hasDerivAt (fun x hx ↦ hasDerivAt_log_tan_half (hne x hx))
    ((continuous_sin.continuousOn.inv₀ hne).intervalIntegrable)

/-- Cosecant is continuous between its consecutive poles at `0` and `π`. -/
theorem continuousOn_inv_sin_Ioo : ContinuousOn (fun x ↦ (sin x)⁻¹) (Ioo 0 π) :=
  continuous_sin.continuousOn.inv₀ fun _ hx ↦ (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'

private theorem intervalIntegrable_inv_sin_of_mem_Ioo {a b : ℝ}
    (ha : a ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π) :
    IntervalIntegrable (fun x ↦ (sin x)⁻¹) volume a b :=
  (continuousOn_inv_sin_Ioo.mono (ordConnected_Ioo.uIcc_subset ha hb)).intervalIntegrable

/-- The squared cosecant is convex between `0` and `π`. -/
theorem convexOn_inv_sin_sq_Ioo : ConvexOn ℝ (Ioo 0 π) (fun x ↦ (sin x ^ 2)⁻¹) := by
  convert convexOn_inv_sin_Ioo.pow
    (fun x hx ↦ inv_nonneg.mpr (sin_pos_of_pos_of_lt_pi hx.1 hx.2).le) 2 using 1
  ext x
  simp only [Pi.pow_apply, inv_pow]

/-- Integrating squared cosecant away from the poles gives a difference of cotangents. -/
theorem integral_inv_sin_sq {a b : ℝ} (h : ∀ x ∈ uIcc a b, sin x ≠ 0) :
    (∫ x in a..b, (sin x ^ 2)⁻¹) = cot a - cot b := by
  rw [← neg_sub_neg]
  have hc : ContinuousOn (fun x ↦ (sin x ^ 2)⁻¹) (uIcc a b) :=
    (continuous_sin.pow 2).continuousOn.inv₀ fun x hx ↦ pow_ne_zero _ (h x hx)
  refine integral_eq_sub_of_hasDerivAt (f := fun x ↦ -cot x) (fun x hx ↦ ?_)
    hc.intervalIntegrable
  have hcot : HasDerivAt cot (-1 / sin x ^ 2) x := by
    exact mod_cast (Complex.hasDerivAt_cot (by exact_mod_cast h x hx)).real_of_complex
  simpa only [neg_div, neg_neg, one_div] using hcot.fun_neg

private theorem mul_sum_inv_sin_le_integral (q : ℕ) :
    (π / q) * (∑ k ∈ Finset.Ico 1 q, (sin (π * k / q))⁻¹) ≤
      ∫ x in π / (2 * q)..π - π / (2 * q), (sin x)⁻¹ := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simpa using (integral_nonneg (a := 0) (b := π) (f := fun x ↦ (sin x)⁻¹) pi_pos.le
      (fun _ hx ↦ inv_nonneg.mpr (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)))
  let h : ℝ := π / q
  let a (k : ℕ) := h * ((k : ℝ) - 1 / 2)
  have hq₀ : (0 : ℝ) < q := by positivity
  have hh : 0 < h := div_pos pi_pos hq₀
  have hmul : h * q = π := div_mul_cancel₀ _ hq₀.ne'
  have hstep (k : ℕ) : a (k + 1) - a k = h := by simp [a]; ring
  have hmid (k : ℕ) : (a k + a (k + 1)) / 2 = π * k / q := by simp [a, h]; ring
  have hlt (k : ℕ) : a k < a (k + 1) := by linarith only [hstep k, hh]
  have hends (k : ℕ) (hk : k ∈ Finset.Ico 1 q) :
      a k ∈ Ioo 0 π ∧ a (k + 1) ∈ Ioo 0 π := by
    have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    have hkq : ((k + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Ico.mp hk).2
    have ha : 0 < a k := mul_pos hh (by linarith)
    have hb : a (k + 1) < π := by
      rw [← hmul]
      exact mul_lt_mul_of_pos_left (by linarith) hh
    exact ⟨⟨ha, (hlt k).trans hb⟩, ⟨ha.trans (hlt k), hb⟩⟩
  have ha₁ : a 1 = π / (2 * q) := by simp [a, h]; ring
  have haq : a q = π - π / (2 * q) := calc
    a q = h * q - a 1 := by simp [a]; ring
    _ = _ := by rw [hmul, ha₁]
  rw [← haq, ← ha₁, Finset.mul_sum,
    ← sum_integral_adjacent_intervals_Ico (a := a) (by omega : 1 ≤ q)]
  · refine Finset.sum_le_sum fun k hk ↦ ?_
    obtain ⟨ha, hb⟩ := hends k hk
    have hsub : Icc (a k) (a (k + 1)) ⊆ Ioo 0 π := ordConnected_Ioo.out ha hb
    have hconv := convexOn_inv_sin_Ioo.subset hsub (convex_Icc _ _)
    simpa only [hstep k, hmid k] using hconv.sub_mul_le_intervalIntegral_midpoint (hlt k).le
  · intro k hk
    obtain ⟨ha, hb⟩ := hends k (Finset.mem_Ico.mpr hk)
    exact intervalIntegrable_inv_sin_of_mem_Ioo ha hb

/-- The sum of cosecants at the nonzero frequencies of level `q` is strictly less than
`(2q / π) log (4q / π)`. This includes the empty sum at `q = 1`. -/
theorem sum_inv_sin_pi_mul_div_lt {q : ℕ} (hq : 0 < q) :
    ∑ k ∈ Finset.Ico 1 q, (sin (π * k / q))⁻¹ <
      (2 * q / π) * log (4 * q / π) := by
  have hq₀ : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let t : ℝ := π / (4 * q)
  have ht : 0 < t := by positivity
  have ht' : t < π / 2 := by
    rw [div_lt_div_iff_of_pos_left pi_pos (by positivity) (by norm_num)]
    linarith
  have hleft : π / (2 * q) = 2 * t := by dsimp only [t]; ring
  have hright : (π - π / (2 * q)) / 2 = π / 2 - t := by rw [hleft]; ring
  have hmid : π / (2 * q) < π := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * q)]
    nlinarith only [pi_pos, mul_nonneg pi_pos.le (sub_nonneg.mpr hq₁)]
  have hsub : uIcc (π / (2 * q)) (π - π / (2 * q)) ⊆ Ioo 0 π :=
    (ordConnected_Ioo (a := 0) (b := π)).uIcc_subset
      ⟨by positivity, hmid⟩ ⟨sub_pos.mpr hmid, sub_lt_self _ (by positivity)⟩
  have hI := integral_inv_sin fun x hx ↦ (sin_pos_of_pos_of_lt_pi (hsub hx).1 (hsub hx).2).ne'
  have hval : (∫ x in π / (2 * q)..π - π / (2 * q), (sin x)⁻¹) = 2 * log (tan t)⁻¹ := by
    have ht₂ : (π / (2 * q)) / 2 = t := by rw [hleft]; ring
    simp only [hI, hright, tan_pi_div_two_sub, ht₂, log_inv]
    ring
  have hlog := log_lt_log (inv_pos.mpr (ht.trans (lt_tan ht ht')))
    (inv_strictAnti₀ ht (lt_tan ht ht'))
  have hinv : t⁻¹ = 4 * q / π := by simp [t]
  rw [hinv] at hlog
  have h := mul_sum_inv_sin_le_integral q
  rw [hval] at h
  have hscale_pos : 0 < (q : ℝ) / π := div_pos hq₀ pi_pos
  calc
    _ = (q / π) * ((π / q) * ∑ k ∈ Finset.Ico 1 q, (sin (π * k / q))⁻¹) := by
      field_simp
    _ ≤ (q / π) * (2 * log (tan t)⁻¹) := mul_le_mul_of_nonneg_left h hscale_pos.le
    _ < (q / π) * (2 * log (4 * q / π)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlog (by norm_num)) hscale_pos
    _ = _ := by ring

end Real

namespace TauCeti

open Real

/-- The sum of squared cosecants at centers `z j`, weighted by `r j`, is bounded by the
integral of squared cosecant over `[a, b] ⊂ (0, π)`. The left and right endpoints of each centered
interval satisfy the respective cutoff bounds, and each width `r j` is at most the distance to
every other center. Nonpositive weights contribute nonpositively. This is the interval comparison
used by Montgomery and Vaughan in *Hilbert's inequality* (1974), Lemma 2. -/
theorem sum_spacing_mul_inv_sin_sq_le_integral {ι : Type*} (s : Finset ι)
    {z r : ι → ℝ} {a b : ℝ} (ha : 0 < a) (hb : b < π) (hab : a ≤ b)
    (hends : ∀ j ∈ s, a ≤ z j - r j / 2 ∧ z j + r j / 2 ≤ b)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → r j ≤ |z j - z k|) :
    ∑ j ∈ s, r j * (sin (z j) ^ 2)⁻¹ ≤ ∫ t in a..b, (sin t ^ 2)⁻¹ := by
  let l j := z j - r j / 2
  let u j := z j + r j / 2
  let f (t : ℝ) := (sin t ^ 2)⁻¹
  have hsub (j) (hj : j ∈ s) : Icc (l j) (u j) ⊆ Icc a b :=
    Icc_subset_Icc (hends j hj).1 (hends j hj).2
  have hdisj : (s : Set ι).PairwiseDisjoint (fun j ↦ Ioc (l j) (u j)) := by
    intro j hj k hk hjk
    have hjk' := hsep j hj k hk hjk
    have hkj' := hsep k hk j hj hjk.symm
    rw [abs_sub_comm] at hkj'
    exact Ioc_disjoint_Ioc_of_add_le_abs_sub (r := r j / 2) (s := r k / 2) (by linarith)
  have hconv := convexOn_inv_sin_sq_Ioo.subset (Icc_subset_Ioo ha hb) (convex_Icc a b)
  have hint : IntegrableOn f (Ioc a b) := hconv.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsubIoc (j) (hj : j ∈ s) : Ioc (l j) (u j) ⊆ Ioc a b :=
    Ioc_subset_Ioc (hends j hj).1 (hends j hj).2
  have hcover : (⋃ j ∈ s, Ioc (l j) (u j)) ⊆ Ioc a b := iUnion₂_subset hsubIoc
  rw [integral_of_le hab]
  calc
    _ ≤ ∑ j ∈ s, ∫ t in Ioc (l j) (u j), f t := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hw : u j - l j = r j := by dsimp only [u, l]; ring
      rcases lt_or_ge (l j) (u j) with hlu | hlu
      · have hconv' := hconv.subset (hsub j hj) (convex_Icc _ _)
        have hz : (l j + u j) / 2 = z j := by dsimp only [u, l]; ring
        simpa only [hw, hz, integral_of_le hlu.le] using
          hconv'.sub_mul_le_intervalIntegral_midpoint hlu.le
      · rw [Ioc_eq_empty (not_lt.mpr hlu), setIntegral_empty]
        exact mul_nonpos_of_nonpos_of_nonneg (hw ▸ sub_nonpos.mpr hlu) (by positivity)
    _ = ∫ t in ⋃ j ∈ s, Ioc (l j) (u j), f t :=
      (integral_biUnion_finset s (fun _ _ ↦ measurableSet_Ioc) hdisj fun j hj ↦
        hint.mono_set (hsubIoc j hj)).symm
    _ ≤ _ := setIntegral_mono_set hint (.of_forall fun t ↦ inv_nonneg.mpr (sq_nonneg (sin t)))
      (.of_forall fun _ hx ↦ hcover hx)

end TauCeti
