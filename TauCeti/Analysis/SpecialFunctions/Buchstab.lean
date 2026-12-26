/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Log.Bounds

/-!
# The Buchstab function

The **Buchstab function** `ω : ℝ → ℝ` is the unique function that vanishes on `(-∞, 1)`, is
continuous on `[1, ∞)`, and satisfies the delay integral equation

`u ω(u) = 1 + ∫_1^{u - 1} ω(t) dt`   (`1 ≤ u`).

Equivalently, `ω(u) = 1 / u` on `[1, 2]`, and for `u > 2` it satisfies the delay differential
equation `(u ω(u))' = ω(u - 1)`, i.e. `u ω'(u) = ω(u - 1) - ω(u)`. For fixed `u > 1`, the number
of positive integers `n ≤ x` free of prime factors below `y = x ^ (1 / u)` is asymptotic to
`ω(u) x / log y` as `x → ∞`.

The function is constructed by the method of steps: `ω₀ = 0`, and for `k ≥ 0`, `ω_{k + 1}(u) = 0`
for `u < 1` and `ω_{k + 1}(u) = (1 + ∫_1^{max (u - 1) 1} ω_k(t) dt) / u` for `u ≥ 1`. Each
approximant `ω_k` (`k ≥ 1`) already agrees with `ω` on `(-∞, k + 1]`. The construction and the
continuity, integrability, and non-differentiability proofs follow those of `TauCeti.dickman` in
`TauCeti.Analysis.SpecialFunctions.Dickman`.

## Main definitions

* `TauCeti.buchstab`: the Buchstab function `ω`.

## Main results

* `TauCeti.buchstab_of_lt_one`, `TauCeti.buchstab_of_le_two`, `TauCeti.buchstab_of_le_three`:
  `ω(u) = 0` for `u < 1`, `ω(u) = 1 / u` on `[1, 2]`, and `ω(u) = (1 + log (u - 1)) / u` on
  `[2, 3]`.
* `TauCeti.mul_buchstab_eq_one_add_integral`: `u ω(u) = 1 + ∫_1^{u - 1} ω(t) dt` for `1 ≤ u`.
* `TauCeti.continuousOn_buchstab`, `TauCeti.intervalIntegrable_buchstab`: continuity on `[1, ∞)`
  and interval integrability on every bounded interval.
* `TauCeti.eq_buchstab`, `TauCeti.eq_buchstab_iff`: uniqueness characterization of `ω`.
* `TauCeti.hasDerivAt_mul_buchstab`, `TauCeti.hasDerivAt_buchstab`,
  `TauCeti.hasDerivAt_buchstab_of_lt_two`, `TauCeti.not_differentiableAt_buchstab_two`:
  differentiability on `(1, 2)` and `(2, ∞)`, the delay differential equation, and
  non-differentiability at `2`.
* `TauCeti.buchstab_le_of_forall_le_Icc`, `TauCeti.le_buchstab_of_forall_le_Icc`,
  `TauCeti.sSup_buchstab_Icc_le`, `TauCeti.sInf_buchstab_Icc_le`: maximum and minimum principles
  on unit intervals.
* `TauCeti.half_le_buchstab`, `TauCeti.buchstab_le_one`: `1 / 2 ≤ ω(u) ≤ 1` for `1 ≤ u`.
* `TauCeti.buchstab_le_of_three_le`: `ω(u) ≤ (1 + log 2) / 3` for all `3 ≤ u`.

## References

* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., AMS
  Graduate Studies in Mathematics **163** (2015), Chapter III.6.
* A. A. Buchstab, *Asymptotic estimates of a general number-theoretic function*, Mat. Sb.
  **44** (1937), 1239–1246.
-/

public section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

namespace TauCeti

/-! ### Construction by the method of steps -/

/-- The step-method approximants of the Buchstab function: `buchstabAux k` agrees with `buchstab`
on `(-∞, k + 1]` for every `k ≥ 1`. -/
private noncomputable def buchstabAux : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, u => if u < 1 then 0 else (1 + ∫ t in (1 : ℝ)..max (u - 1) 1, buchstabAux k t) / u

private theorem buchstabAux_of_lt_one (k : ℕ) {u : ℝ} (hu : u < 1) : buchstabAux k u = 0 := by
  cases k with
  | zero => rfl
  | succ k => simp [buchstabAux, hu]

private theorem buchstabAux_of_le_two {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (h₁ : 1 ≤ u) (h₂ : u ≤ 2) :
    buchstabAux k u = 1 / u := by
  cases k with
  | zero => omega
  | succ k =>
    rw [buchstabAux, ite_eq_right (not_lt.2 h₁), max_eq_right (by linarith), integral_same,
      add_zero]

private theorem buchstabAux_succ {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : u ≤ k + 1) :
    buchstabAux (k + 1) u = buchstabAux k u := by
  induction k, hk using Nat.le_induction generalizing u with
  | base =>
    rcases lt_or_ge u 1 with h₁ | h₁
    · rw [buchstabAux_of_lt_one _ h₁, buchstabAux_of_lt_one _ h₁]
    · have h₂ : u ≤ 2 := by norm_num at hu ⊢; linarith
      rw [buchstabAux_of_le_two (by omega) h₁ h₂, buchstabAux_of_le_two le_rfl h₁ h₂]
  | succ k _ ih =>
    rcases lt_or_ge u 1 with h₁ | h₁
    · rw [buchstabAux_of_lt_one _ h₁, buchstabAux_of_lt_one _ h₁]
    · rw [buchstabAux, buchstabAux, ite_eq_right (not_lt.2 h₁), ite_eq_right (not_lt.2 h₁)]
      congr 2
      refine integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (le_max_right (u - 1) 1)] at ht
      have ht' : t ≤ (k : ℝ) + 1 := by
        have hmax : max (u - 1) 1 ≤ (k : ℝ) + 1 :=
          max_le (by push_cast at hu; linarith) (by exact_mod_cast Nat.le_add_left 1 k)
        exact ht.2.trans hmax
      exact ih ht'

private theorem buchstabAux_of_le {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) {u : ℝ}
    (hu : u ≤ k + 1) : buchstabAux m u = buchstabAux k u := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    rw [buchstabAux_succ (hk.trans hkm) (hu.trans (by exact_mod_cast Nat.succ_le_succ hkm)), ih]

/-- The **Buchstab function** `ω`: zero on `(-∞, 1)`, continuous on `[1, ∞)`, and satisfying
`u ω(u) = 1 + ∫_1^{u - 1} ω(t) dt` for all `u ≥ 1`. -/
noncomputable def buchstab (u : ℝ) : ℝ :=
  buchstabAux (⌊u⌋₊ + 1) u

private theorem buchstab_eq_buchstabAux {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : u ≤ k + 1) :
    buchstab u = buchstabAux k u := by
  have h1 : 1 ≤ ⌊u⌋₊ + 1 := Nat.succ_pos _
  have hu' : u ≤ ((⌊u⌋₊ + 1 : ℕ) : ℝ) + 1 := by
    push_cast
    linarith [(Nat.lt_floor_add_one u).le]
  rw [buchstab, ← buchstabAux_of_le h1 (le_max_left _ k) hu',
    buchstabAux_of_le hk (le_max_right _ k) hu]

/-! ### Elementary values and the integral equation -/

/-- The Buchstab function vanishes on `(-∞, 1)`. -/
@[simp]
theorem buchstab_of_lt_one {u : ℝ} (hu : u < 1) : buchstab u = 0 := by
  rw [buchstab_eq_buchstabAux le_rfl (by linarith), buchstabAux_of_lt_one 1 hu]

/-- On `[1, 2]`, `ω(u) = 1 / u`. -/
theorem buchstab_of_le_two {u : ℝ} (h₁ : 1 ≤ u) (h₂ : u ≤ 2) : buchstab u = 1 / u := by
  rw [buchstab_eq_buchstabAux le_rfl (by norm_num; linarith), buchstabAux_of_le_two le_rfl h₁ h₂]

/-- `ω(1) = 1`. -/
@[simp]
theorem buchstab_one : buchstab 1 = 1 := by
  rw [buchstab_of_le_two le_rfl one_le_two, div_one]

/-- `ω(2) = 1 / 2`. -/
theorem buchstab_two : buchstab 2 = 1 / 2 :=
  buchstab_of_le_two one_le_two le_rfl

private theorem mul_buchstab_eq_one_add_integral_max {u : ℝ} (hu : 1 ≤ u) :
    u * buchstab u = 1 + ∫ t in (1 : ℝ)..max (u - 1) 1, buchstab t := by
  set k := ⌊u⌋₊ + 1
  have hk : 1 ≤ k := Nat.succ_pos _
  have hu' : u ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
    push_cast [k]
    linarith [(Nat.lt_floor_add_one u).le]
  rw [buchstab_eq_buchstabAux (by omega : 1 ≤ k + 1) hu', buchstabAux,
    ite_eq_right (not_lt.2 hu), mul_div_cancel₀ _ (zero_lt_one.trans_le hu).ne']
  congr 1
  refine integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le (le_max_right (u - 1) 1)] at ht
  have htk : t ≤ (k : ℝ) + 1 := by
    have hmax : max (u - 1) 1 ≤ (k : ℝ) + 1 :=
      max_le (by push_cast [k]; linarith [(Nat.lt_floor_add_one u).le])
        (by exact_mod_cast Nat.le_add_left 1 k)
    exact ht.2.trans hmax
  exact (buchstab_eq_buchstabAux hk htk).symm

private theorem integral_one_eq_zero_of_eq_zero_lt_one {f : ℝ → ℝ} (hf : ∀ t < 1, f t = 0)
    {a : ℝ} (ha : a ≤ 1) : ∫ t in (1 : ℝ)..a, f t = 0 := by
  rw [integral_symm, integral_of_le ha, integral_Ioc_eq_integral_Ioo,
    setIntegral_eq_zero_of_forall_eq_zero fun t (ht : t ∈ Ioo _ _) ↦ hf t ht.2, neg_zero]

/-- The delay integral equation of the Buchstab function: for every `1 ≤ u`,
`u ω(u) = 1 + ∫_1^{u - 1} ω(t) dt`. For `1 ≤ u ≤ 2`, the integral vanishes because `ω` vanishes
on `(-∞, 1)`. -/
theorem mul_buchstab_eq_one_add_integral {u : ℝ} (hu : 1 ≤ u) :
    u * buchstab u = 1 + ∫ t in (1 : ℝ)..(u - 1), buchstab t := by
  rcases le_total 2 u with h₂ | h₂
  · simpa [max_eq_left (show (1 : ℝ) ≤ u - 1 by linarith)] using
      mul_buchstab_eq_one_add_integral_max hu
  · rw [integral_one_eq_zero_of_eq_zero_lt_one (fun _ ↦ buchstab_of_lt_one) (by linarith),
      add_zero, buchstab_of_le_two hu h₂, mul_one_div_cancel (zero_lt_one.trans_le hu).ne']

/-- On `[2, 3]`, `ω(u) = (1 + log (u - 1)) / u`. -/
theorem buchstab_of_le_three {u : ℝ} (h₂ : 2 ≤ u) (h₃ : u ≤ 3) :
    buchstab u = (1 + Real.log (u - 1)) / u := by
  have hu : 0 < u := by linarith
  have hint : ∫ t in (1 : ℝ)..(u - 1), buchstab t = ∫ t in (1 : ℝ)..(u - 1), t⁻¹ :=
    integral_congr fun t ht ↦ by
      rw [uIcc_of_le (by linarith)] at ht
      rw [buchstab_of_le_two ht.1 (by linarith [ht.2]), one_div]
  have heq := mul_buchstab_eq_one_add_integral (by linarith : 1 ≤ u)
  rw [hint, integral_inv_of_pos one_pos (by linarith), div_one] at heq
  exact eq_div_of_mul_eq hu.ne' (by linarith)

/-- `ω(3) = (1 + log 2) / 3`. -/
theorem buchstab_three : buchstab 3 = (1 + Real.log 2) / 3 := by
  simpa [show (3 : ℝ) - 1 = 2 by norm_num] using buchstab_of_le_three (by norm_num) le_rfl

/-! ### Continuity, integrability, and uniqueness -/

private theorem continuousOn_buchstabAux (k : ℕ) : ContinuousOn (buchstabAux k) (Ici 1) := by
  induction k with
  | zero => exact continuousOn_const
  | succ k ih =>
    have hG : Continuous fun t : ℝ ↦ buchstabAux k (max t 1) :=
      ih.comp_continuous (by fun_prop) fun t ↦ le_max_right t 1
    have hP : Continuous fun u : ℝ ↦
        (1 + ∫ t in (1 : ℝ)..max (u - 1) 1, buchstabAux k (max t 1)) / max u 1 :=
      (continuous_const.add
        ((continuous_primitive (fun a b ↦ hG.intervalIntegrable a b) 1).comp (by fun_prop))).div
        (by fun_prop) fun u ↦ (zero_lt_one.trans_le (le_max_right u 1)).ne'
    refine hP.continuousOn.congr fun u hu ↦ ?_
    dsimp only
    rw [buchstabAux, ite_eq_right (not_lt.2 hu), max_eq_left hu]
    congr 2
    refine integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (le_max_right (u - 1) 1)] at ht
    simp only [max_eq_left ht.1]

/-- The Buchstab function is continuous on `[1, ∞)`. It is discontinuous at `1` on `ℝ`, since it
vanishes on `(-∞, 1)` and satisfies `ω(1) = 1`. -/
theorem continuousOn_buchstab : ContinuousOn buchstab (Ici 1) := by
  intro u hu
  have hlt : u < ((⌊u⌋₊ + 1 : ℕ) : ℝ) + 1 := by
    push_cast
    linarith [Nat.lt_floor_add_one u]
  refine ((continuousOn_buchstabAux (⌊u⌋₊ + 1)) u hu).congr_of_eventuallyEq ?_
    (buchstab_eq_buchstabAux (Nat.succ_pos _) hlt.le)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with v hv
  exact buchstab_eq_buchstabAux (Nat.succ_pos _) hv.le

private theorem continuous_buchstabClamp : Continuous fun t : ℝ ↦ buchstab (max t 1) :=
  continuousOn_buchstab.comp_continuous (by fun_prop) fun t ↦ le_max_right t 1

/-- The Buchstab function is integrable on every bounded interval. -/
theorem intervalIntegrable_buchstab (a b : ℝ) : IntervalIntegrable buchstab volume a b := by
  have h : buchstab = (Ici (1 : ℝ)).indicator fun u ↦ buchstab (max u 1) := by
    funext u
    by_cases hu : 1 ≤ u
    · rw [indicator_of_mem (mem_Ici.2 hu), max_eq_left hu]
    · rw [indicator_of_notMem (by simpa using hu), buchstab_of_lt_one (not_le.1 hu)]
  rw [h, intervalIntegrable_iff]
  exact (intervalIntegrable_iff.1 (continuous_buchstabClamp.intervalIntegrable a b)).indicator
    measurableSet_Ici

/-- Uniqueness of the Buchstab function from its vanishing on `(-∞, 1)` and its delay integral
equation on `[1, ∞)`; continuity on `[1, ∞)` is not required. -/
theorem eq_buchstab {ω : ℝ → ℝ} (h₀ : ∀ u < 1, ω u = 0)
    (hI : ∀ u, 1 ≤ u → u * ω u = 1 + ∫ t in (1 : ℝ)..(u - 1), ω t) : ω = buchstab := by
  have hstep : ∀ n : ℕ, ∀ u ≤ (n : ℝ) + 1, ω u = buchstab u := by
    intro n
    induction n with
    | zero =>
      intro u hu
      have hu1 : u ≤ 1 := by simpa using hu
      rcases hu1.eq_or_lt with rfl | hlt
      · have h0 : ∫ t in (1 : ℝ)..(1 - 1), ω t = 0 :=
          integral_one_eq_zero_of_eq_zero_lt_one h₀ (by norm_num)
        have h1 := hI 1 le_rfl
        rw [one_mul, h0, add_zero] at h1
        rw [h1, buchstab_one]
      · rw [h₀ u hlt, buchstab_of_lt_one hlt]
    | succ n ih =>
      intro u hu
      rcases lt_or_ge u 1 with hlt | hge
      · rw [h₀ u hlt, buchstab_of_lt_one hlt]
      · have h1 := hI u hge
        have h2 := mul_buchstab_eq_one_add_integral hge
        have hint : ∫ t in (1 : ℝ)..(u - 1), ω t = ∫ t in (1 : ℝ)..(u - 1), buchstab t :=
          integral_congr fun t ht ↦ ih t <| by
            have ht2 : t ≤ max 1 (u - 1) := ht.2
            have hmax : max 1 (u - 1) ≤ (n : ℝ) + 1 :=
              max_le (by exact_mod_cast Nat.le_add_left 1 n) (by push_cast at hu; linarith)
            exact ht2.trans hmax
        exact mul_left_cancel₀ (zero_lt_one.trans_le hge).ne' (by linarith)
  funext u
  exact hstep ⌊u⌋₊ u (Nat.lt_floor_add_one u).le

/-- Characterization of the Buchstab function: `ω = buchstab` if and only if `ω` vanishes on
`(-∞, 1)`, is continuous on `[1, ∞)`, and satisfies `u ω(u) = 1 + ∫_1^{u - 1} ω(t) dt` for all
`1 ≤ u`. -/
theorem eq_buchstab_iff (ω : ℝ → ℝ) :
    ω = buchstab ↔ (∀ u < 1, ω u = 0) ∧ ContinuousOn ω (Ici 1) ∧
      ∀ u, 1 ≤ u → u * ω u = 1 + ∫ t in (1 : ℝ)..(u - 1), ω t :=
  ⟨fun h ↦ h ▸ ⟨fun _ hu ↦ buchstab_of_lt_one hu, continuousOn_buchstab,
      fun _ hu ↦ mul_buchstab_eq_one_add_integral hu⟩,
    fun h ↦ eq_buchstab h.1 h.2.2⟩

/-! ### Differentiability and the delay differential equation -/

private theorem integral_buchstabClamp {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∫ t in a..b, buchstab (max t 1) = ∫ t in a..b, buchstab t :=
  integral_congr fun _ ht ↦ by simp only [max_eq_left ((le_min ha hb).trans ht.1)]

private theorem hasDerivAt_one_add_integral_buchstabClamp (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ 1 + ∫ t in (1 : ℝ)..(v - 1), buchstab (max t 1))
      (buchstab (max (u - 1) 1)) u := by
  have hi := (continuous_buchstabClamp.integral_hasStrictDerivAt 1 (u - 1)).hasDerivAt
  simpa using (hi.comp u ((hasDerivAt_id' u).sub_const 1)).const_add 1

/-- For `u ≠ 1, 2`, `(u ω(u))' = ω(u - 1)`. On `(-∞, 1)` and `(1, 2)` both sides are `0`; for
`u > 2` this differentiates the delay integral equation. -/
theorem hasDerivAt_mul_buchstab {u : ℝ} (h₁ : u ≠ 1) (h₂ : u ≠ 2) :
    HasDerivAt (fun t ↦ t * buchstab t) (buchstab (u - 1)) u := by
  rcases lt_or_gt_of_ne h₂ with hu2 | hu2
  · rw [buchstab_of_lt_one (by linarith)]
    rcases lt_or_gt_of_ne h₁ with hu1 | hu1
    · refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hu1] with v hv
      rw [buchstab_of_lt_one (mem_Iio.1 hv), mul_zero]
    · refine (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hu1 hu2] with v hv
      rw [buchstab_of_le_two hv.1.le hv.2.le, mul_one_div_cancel (by linarith [hv.1])]
  · have h1 := hasDerivAt_one_add_integral_buchstabClamp u
    rw [max_eq_left (by linarith : (1 : ℝ) ≤ u - 1)] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu2] with v hv
    have hv2 : 2 < v := mem_Ioi.1 hv
    rw [mul_buchstab_eq_one_add_integral (by linarith),
      integral_buchstabClamp le_rfl (by linarith)]

/-- The delay differential equation of the Buchstab function: for `u ≠ 1, 2`,
`ω'(u) = (ω(u - 1) - ω(u)) / u`. On `(-∞, 1)` both sides are `0` (including at `0` by `0 / 0 = 0`),
on `(1, 2)` both sides equal `-u⁻²`, and for `u > 2` this is the delay differential equation. -/
theorem hasDerivAt_buchstab {u : ℝ} (h₁ : u ≠ 1) (h₂ : u ≠ 2) :
    HasDerivAt buchstab ((buchstab (u - 1) - buchstab u) / u) u := by
  rcases lt_or_gt_of_ne h₁ with hu1 | hu1
  · rw [buchstab_of_lt_one (by linarith), buchstab_of_lt_one hu1, sub_self, zero_div]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu1] with v hv
    exact buchstab_of_lt_one (mem_Iio.1 hv)
  · have hu0 : u ≠ 0 := by linarith
    have hdiv := (hasDerivAt_mul_buchstab h₁ h₂).div (hasDerivAt_id' u) hu0
    have hval : (buchstab (u - 1) * u - u * buchstab u * 1) / u ^ 2 =
        (buchstab (u - 1) - buchstab u) / u := by field_simp
    rw [hval] at hdiv
    refine hdiv.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu1] with v hv
    have hv1 : 1 < v := mem_Ioi.1 hv
    exact (mul_div_cancel_left₀ (buchstab v) (by linarith : v ≠ 0)).symm

/-- On `(1, 2)`, `ω'(u) = -(u ^ 2)⁻¹`. -/
theorem hasDerivAt_buchstab_of_lt_two {u : ℝ} (h₁ : 1 < u) (h₂ : u < 2) :
    HasDerivAt buchstab (-(u ^ 2)⁻¹) u := by
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(u ^ 2)⁻¹) u := by
    simpa [one_div] using hasDerivAt_inv (by linarith : u ≠ 0)
  refine hinv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h₁ h₂] with v hv
  exact buchstab_of_le_two hv.1.le hv.2.le

/-- The Buchstab function is not differentiable at `2`: its left derivative is `-1 / 4` while its
right derivative is `1 / 4`. -/
theorem not_differentiableAt_buchstab_two : ¬DifferentiableAt ℝ buchstab 2 := by
  intro h
  have hl : HasDerivWithinAt buchstab (-1 / 4) (Icc 1 2) 2 := by
    have hinv : HasDerivWithinAt (fun t : ℝ ↦ 1 / t) (-1 / 4) (Icc 1 2) 2 := by
      have := (hasDerivAt_inv (two_ne_zero (α := ℝ))).hasDerivWithinAt (s := Icc 1 2)
      convert this using 1 <;> [funext t; norm_num]
      exact one_div t
    exact hinv.congr (fun v hv ↦ buchstab_of_le_two hv.1 hv.2) buchstab_two
  have hr : HasDerivWithinAt buchstab (1 / 4) (Icc 2 3) 2 := by
    have hmul : HasDerivAt (fun v : ℝ ↦ 1 + ∫ t in (1 : ℝ)..(v - 1), buchstab (max t 1)) 1 2 := by
      simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
        hasDerivAt_one_add_integral_buchstabClamp 2
    have hdiv : HasDerivWithinAt
        (fun v : ℝ ↦ (1 + ∫ t in (1 : ℝ)..(v - 1), buchstab (max t 1)) / v) (1 / 4)
        (Icc 2 3) 2 := by
      have h' := (hmul.div (hasDerivAt_id' (2 : ℝ)) two_ne_zero).hasDerivWithinAt (s := Icc 2 3)
      have hnum : (1 * (2 : ℝ) - (1 + ∫ t in (1 : ℝ)..(2 - 1), buchstab (max t 1)) * 1) /
          (2 : ℝ) ^ 2 = 1 / 4 := by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, integral_same]; norm_num
      rwa [hnum] at h'
    refine hdiv.congr (fun v hv ↦ ?_) ?_
    · have heq := mul_buchstab_eq_one_add_integral (by linarith [hv.1] : 1 ≤ v)
      rw [integral_buchstabClamp le_rfl (by linarith [hv.1])]
      exact eq_div_of_mul_eq (by linarith [hv.1]) (by linarith)
    · rw [show (2 : ℝ) - 1 = 1 by norm_num, integral_same, add_zero, buchstab_two]
  have hl' := (uniqueDiffOn_Icc one_lt_two 2 ⟨one_le_two, le_rfl⟩).eq_deriv _
    h.hasDerivAt.hasDerivWithinAt hl
  have hr' := (uniqueDiffOn_Icc (by norm_num : (2 : ℝ) < 3) 2 ⟨le_rfl, by norm_num⟩).eq_deriv _
    h.hasDerivAt.hasDerivWithinAt hr
  linarith

/-! ### Integral difference identity, maximum principle, and global bounds -/

/-- For all `1 ≤ u₀` and `1 ≤ u`, `u ω(u) - u₀ ω(u₀) = ∫_{u₀ - 1}^{u - 1} ω(t) dt`. -/
theorem mul_buchstab_sub_mul_buchstab {u₀ u : ℝ} (hu₀ : 1 ≤ u₀) (hu : 1 ≤ u) :
    u * buchstab u - u₀ * buchstab u₀ = ∫ t in (u₀ - 1)..(u - 1), buchstab t := by
  have h1 := mul_buchstab_eq_one_add_integral hu₀
  have h2 := mul_buchstab_eq_one_add_integral hu
  have hadd := integral_add_adjacent_intervals (intervalIntegrable_buchstab 1 (u₀ - 1))
    (intervalIntegrable_buchstab (u₀ - 1) (u - 1))
  linarith

/-- One-step upper maximum principle: if `1 ≤ u₀` and `ω ≤ M` on `[u₀ - 1, u₀]`, then `ω ≤ M` on
`[u₀, u₀ + 1]`. -/
private theorem buchstab_le_Icc_succ {u₀ M : ℝ} (hu₀ : 1 ≤ u₀)
    (hM : ∀ t ∈ Icc (u₀ - 1) u₀, buchstab t ≤ M) {u : ℝ} (hu : u ∈ Icc u₀ (u₀ + 1)) :
    buchstab u ≤ M := by
  have hu1 : 1 ≤ u := hu₀.trans hu.1
  have hdiff := mul_buchstab_sub_mul_buchstab hu₀ hu1
  have hint : ∫ t in (u₀ - 1)..(u - 1), buchstab t ≤ (u - u₀) * M := by
    have hle : ∫ t in (u₀ - 1)..(u - 1), buchstab t ≤ ∫ _t in (u₀ - 1)..(u - 1), M :=
      integral_mono_on (by linarith [hu.1]) (intervalIntegrable_buchstab _ _)
        intervalIntegrable_const fun t ht ↦ hM t ⟨ht.1, by linarith [ht.2, hu.2]⟩
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
  have h0 : u₀ * buchstab u₀ ≤ u₀ * M :=
    mul_le_mul_of_nonneg_left (hM u₀ ⟨by linarith, le_rfl⟩) (by linarith)
  have hmul : u * buchstab u ≤ u * M := by linarith
  exact le_of_mul_le_mul_left hmul (by linarith)

/-- One-step lower minimum principle: if `1 ≤ u₀` and `m ≤ ω` on `[u₀ - 1, u₀]`, then `m ≤ ω` on
`[u₀, u₀ + 1]`. -/
private theorem le_buchstab_Icc_succ {u₀ m : ℝ} (hu₀ : 1 ≤ u₀)
    (hm : ∀ t ∈ Icc (u₀ - 1) u₀, m ≤ buchstab t) {u : ℝ} (hu : u ∈ Icc u₀ (u₀ + 1)) :
    m ≤ buchstab u := by
  have hu1 : 1 ≤ u := hu₀.trans hu.1
  have hdiff := mul_buchstab_sub_mul_buchstab hu₀ hu1
  have hint : (u - u₀) * m ≤ ∫ t in (u₀ - 1)..(u - 1), buchstab t := by
    have hle : ∫ _t in (u₀ - 1)..(u - 1), m ≤ ∫ t in (u₀ - 1)..(u - 1), buchstab t :=
      integral_mono_on (by linarith [hu.1]) intervalIntegrable_const
        (intervalIntegrable_buchstab _ _) fun t ht ↦ hm t ⟨ht.1, by linarith [ht.2, hu.2]⟩
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
  have h0 : u₀ * m ≤ u₀ * buchstab u₀ :=
    mul_le_mul_of_nonneg_left (hm u₀ ⟨by linarith, le_rfl⟩) (by linarith)
  have hmul : u * m ≤ u * buchstab u := by linarith
  exact le_of_mul_le_mul_left hmul (by linarith)

/-- Unit-interval induction: if `P` holds on `[u₀ - 1, u₀]` and propagates from `[v - 1, v]` to
`[v, v + 1]` for every `v ≥ u₀`, then `P` holds on `[u₀, ∞)`. -/
private theorem forall_of_forall_Icc_step {P : ℝ → Prop} {u₀ : ℝ}
    (hbase : ∀ t ∈ Icc (u₀ - 1) u₀, P t)
    (hstep : ∀ v ≥ u₀, (∀ t ∈ Icc (v - 1) v, P t) → ∀ t ∈ Icc v (v + 1), P t)
    {u : ℝ} (hu : u₀ ≤ u) : P u := by
  have hind : ∀ n : ℕ, ∀ t ∈ Icc (u₀ - 1) (u₀ + n), P t := by
    intro n
    induction n with
    | zero => simpa using hbase
    | succ n ih =>
      intro t ht
      rcases le_total t (u₀ + n) with h | h
      · exact ih t ⟨ht.1, h⟩
      · exact hstep (u₀ + n) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (fun s hs ↦ ih s ⟨by linarith [hs.1, Nat.cast_nonneg (α := ℝ) n], hs.2⟩)
          t ⟨h, by push_cast at ht; linarith [ht.2]⟩
  exact hind ⌈u - u₀⌉₊ u ⟨by linarith, by linarith [Nat.le_ceil (u - u₀)]⟩

/-- **Maximum principle** for the Buchstab function: if `1 ≤ u₀` and `ω ≤ M` on `[u₀ - 1, u₀]`,
then `ω(u) ≤ M` for all `u ≥ u₀`. -/
theorem buchstab_le_of_forall_le_Icc {u₀ M : ℝ} (hu₀ : 1 ≤ u₀)
    (hM : ∀ t ∈ Icc (u₀ - 1) u₀, buchstab t ≤ M) {u : ℝ} (hu : u₀ ≤ u) :
    buchstab u ≤ M :=
  forall_of_forall_Icc_step hM
    (fun _ hv h _ ↦ buchstab_le_Icc_succ (hu₀.trans hv) h) hu

private theorem le_buchstab_of_forall_le_Icc_of_one_le {u₀ m : ℝ} (hu₀ : 1 ≤ u₀)
    (hm : ∀ t ∈ Icc (u₀ - 1) u₀, m ≤ buchstab t) {u : ℝ} (hu : u₀ ≤ u) :
    m ≤ buchstab u :=
  forall_of_forall_Icc_step hm
    (fun _ hv h _ ↦ le_buchstab_Icc_succ (hu₀.trans hv) h) hu

/-- `ω(u) ≤ 1` for every real `u`. -/
theorem buchstab_le_one (u : ℝ) : buchstab u ≤ 1 := by
  rcases lt_or_ge u 1 with h₁ | h₁
  · rw [buchstab_of_lt_one h₁]; exact zero_le_one
  rcases le_total u 2 with h₂ | h₂
  · rw [buchstab_of_le_two h₁ h₂]; exact div_le_one_of_le₀ h₁ (by linarith)
  · refine buchstab_le_of_forall_le_Icc one_le_two (fun t ht ↦ ?_) h₂
    rw [buchstab_of_le_two (by linarith [ht.1]) ht.2]
    exact div_le_one_of_le₀ (by linarith [ht.1]) (by linarith [ht.1])

/-- `1 / 2 ≤ ω(u)` for every `1 ≤ u`. -/
theorem half_le_buchstab {u : ℝ} (hu : 1 ≤ u) : 1 / 2 ≤ buchstab u := by
  rcases le_total u 2 with h₂ | h₂
  · rw [buchstab_of_le_two hu h₂]
    exact one_div_le_one_div_of_le (by linarith) h₂
  · refine le_buchstab_of_forall_le_Icc_of_one_le one_le_two (fun t ht ↦ ?_) h₂
    rw [buchstab_of_le_two (by linarith [ht.1]) ht.2]
    exact one_div_le_one_div_of_le (by linarith [ht.1]) ht.2

/-- The Buchstab function is nonnegative everywhere. -/
theorem buchstab_nonneg (u : ℝ) : 0 ≤ buchstab u := by
  rcases lt_or_ge u 1 with h₁ | h₁
  · rw [buchstab_of_lt_one h₁]
  · exact le_trans (by norm_num) (half_le_buchstab h₁)

/-- **Minimum principle** for the Buchstab function: if `m ≤ ω` on `[u₀ - 1, u₀]`, then
`m ≤ ω(u)` for all `u ≥ u₀`. -/
theorem le_buchstab_of_forall_le_Icc {u₀ m : ℝ}
    (hm : ∀ t ∈ Icc (u₀ - 1) u₀, m ≤ buchstab t) {u : ℝ} (hu : u₀ ≤ u) :
    m ≤ buchstab u := by
  rcases lt_or_ge u₀ 1 with hu₀ | hu₀
  · have hm0 : m ≤ 0 := by
      have := hm u₀ ⟨by linarith, le_rfl⟩
      rwa [buchstab_of_lt_one hu₀] at this
    exact hm0.trans (buchstab_nonneg u)
  · exact le_buchstab_of_forall_le_Icc_of_one_le hu₀ hm hu

/-- Supremum monotonicity on unit intervals: for `1 ≤ u`,
`sup_{[u, u + 1]} ω ≤ sup_{[u - 1, u]} ω`. -/
theorem sSup_buchstab_Icc_le {u : ℝ} (hu : 1 ≤ u) :
    sSup (buchstab '' Icc u (u + 1)) ≤ sSup (buchstab '' Icc (u - 1) u) := by
  have hne₁ : (buchstab '' Icc u (u + 1)).Nonempty :=
    ⟨buchstab u, u, ⟨le_rfl, by linarith⟩, rfl⟩
  have hbdd : BddAbove (buchstab '' Icc (u - 1) u) :=
    ⟨1, fun _ ⟨t, _, ht⟩ ↦ ht ▸ buchstab_le_one t⟩
  refine csSup_le hne₁ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact buchstab_le_Icc_succ hu (fun t ht ↦ le_csSup hbdd ⟨t, ht, rfl⟩) hv

/-- Infimum monotonicity on unit intervals: for every real `u`,
`inf_{[u - 1, u]} ω ≤ inf_{[u, u + 1]} ω`. -/
theorem sInf_buchstab_Icc_le (u : ℝ) :
    sInf (buchstab '' Icc (u - 1) u) ≤ sInf (buchstab '' Icc u (u + 1)) := by
  have hne₁ : (buchstab '' Icc u (u + 1)).Nonempty :=
    ⟨buchstab u, u, ⟨le_rfl, by linarith⟩, rfl⟩
  have hbdd : BddBelow (buchstab '' Icc (u - 1) u) :=
    ⟨0, fun _ ⟨t, _, ht⟩ ↦ ht ▸ buchstab_nonneg t⟩
  refine le_csInf hne₁ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact le_buchstab_of_forall_le_Icc (fun t ht ↦ csInf_le hbdd ⟨t, ht, rfl⟩) hv.1

/-! ### The sharp bound `ω(u) ≤ ω(3)` for `3 ≤ u` -/

/-- Numerical integral bound `∫_2^3 ω(t) dt < (1 + log 2) / 3`. -/
private theorem integral_buchstab_two_three_lt :
    ∫ t in (2 : ℝ)..3, buchstab t < (1 + Real.log 2) / 3 := by
  let Q : ℝ → ℝ := fun t ↦ t ^ 2 / 3 - 5 * t / 2 + 7 - 17 / (3 * t)
  have hQcont : ContinuousOn Q (Icc 2 3) := by
    have hid := continuousOn_id' (Icc (2 : ℝ) 3)
    refine (((hid.pow 2 |>.div_const 3).sub ((continuousOn_const.mul hid).div_const 2)).add
      continuousOn_const).sub ?_
    exact continuousOn_const.div (continuousOn_const.mul hid) fun t ht ↦
      mul_ne_zero three_ne_zero (by linarith [ht.1])
  have hle : ∫ t in (2 : ℝ)..3, buchstab t ≤ ∫ t in (2 : ℝ)..3, Q t := by
    refine integral_mono_on (by norm_num) (intervalIntegrable_buchstab 2 3)
      (hQcont.intervalIntegrable_of_Icc (by norm_num)) fun t ht ↦ ?_
    rw [buchstab_of_le_three ht.1 ht.2]
    have hlog := Real.log_one_add_le_cubic (x := t - 2) (by linarith [ht.1])
    have ht0 : 0 < t := by linarith [ht.1]
    rw [show 1 + (t - 2) = t - 1 by ring] at hlog
    have hQ : t * Q t = 1 + (t - 2) - (t - 2) ^ 2 / 2 + (t - 2) ^ 3 / 3 := by
      dsimp only [Q]; field_simp; ring
    exact (div_le_iff₀ ht0).2 (by linarith)
  have hQint : ∫ t in (2 : ℝ)..3, Q t = 103 / 36 - 17 / 3 * Real.log (3 / 2) := by
    let F : ℝ → ℝ := fun t ↦ t ^ 3 / 9 - 5 * t ^ 2 / 4 + 7 * t - 17 / 3 * Real.log t
    have hF : ∀ t ∈ uIcc (2 : ℝ) 3, HasDerivAt F (Q t) t := by
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h := ((((hasDerivAt_pow 3 t).div_const 9).sub
        (((hasDerivAt_pow 2 t).const_mul 5).div_const 4)).add
        ((hasDerivAt_id' t).const_mul 7)).sub ((Real.hasDerivAt_log ht0).const_mul (17 / 3))
      have hval : (3 : ℕ) * t ^ (3 - 1) / 9 - 5 * ((2 : ℕ) * t ^ (2 - 1)) / 4 + 7 * 1 -
          17 / 3 * t⁻¹ = Q t := by dsimp only [Q]; push_cast; field_simp; ring
      rwa [hval] at h
    have hFTC := integral_eq_sub_of_hasDerivAt hF
      (hQcont.intervalIntegrable_of_Icc (by norm_num))
    rw [hFTC]
    dsimp only [F]
    rw [Real.log_div (by norm_num) (by norm_num)]
    ring
  have hlog32 : (0.4054 : ℝ) < Real.log (3 / 2) := TauCeti.lt_log_three_halves
  linarith [Real.log_two_gt_d9]

private theorem buchstab_sub_div_eq_of_le_three {x : ℝ} (h₂ : 2 ≤ x) (h₃ : x ≤ 3) :
    (buchstab (x - 1) - buchstab x) / x = (1 / (x - 1) - Real.log (x - 1)) / x ^ 2 := by
  rw [buchstab_of_le_two (by linarith) (by linarith), buchstab_of_le_three h₂ h₃]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Any crossing `c ∈ (2, 3)` where `ω(c) = ω(3)` has strictly positive derivative `ω'(c) > 0`. -/
private theorem buchstab_deriv_pos_of_eq_three {c : ℝ} (hc2 : 2 < c) (hc3 : c < 3)
    (hωc : buchstab c = (1 + Real.log 2) / 3) :
    0 < (buchstab (c - 1) - buchstab c) / c := by
  have h1 : 0 < 1 / (c - 1) - Real.log (c - 1) := by
    by_contra hle
    push Not at hle
    have hanti : StrictAntiOn buchstab (Icc c 3) :=
      strictAntiOn_of_deriv_neg (convex_Icc c 3)
        (continuousOn_buchstab.mono fun t ht ↦ mem_Ici.2 (by linarith [ht.1])) fun t ht ↦ by
          rw [interior_Icc] at ht
          have ht2 : 2 < t := hc2.trans ht.1
          rw [(hasDerivAt_buchstab (by linarith) ht2.ne').deriv,
            buchstab_sub_div_eq_of_le_three ht2.le ht.2.le]
          have hinv : 1 / (t - 1) < 1 / (c - 1) :=
            one_div_lt_one_div_of_lt (by linarith) (by linarith [ht.1])
          have hlog : Real.log (c - 1) < Real.log (t - 1) :=
            Real.log_lt_log (by linarith) (by linarith [ht.1])
          exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    have hlt := hanti ⟨le_rfl, hc3.le⟩ ⟨hc3.le, le_rfl⟩ hc3
    rw [buchstab_three, ← hωc] at hlt
    exact hlt.false
  rw [buchstab_sub_div_eq_of_le_three hc2.le hc3.le]
  positivity

/-- On `[2, 3]`, `∫_2^s ω(t) dt ≤ (s - 2) ω(3)`. -/
private theorem integral_buchstab_two_le_mul {s : ℝ} (h₂ : 2 ≤ s) (h₃ : s ≤ 3) :
    ∫ t in (2 : ℝ)..s, buchstab t ≤ (s - 2) * ((1 + Real.log 2) / 3) := by
  set M : ℝ := (1 + Real.log 2) / 3
  let g : ℝ → ℝ := fun u ↦ (∫ t in (2 : ℝ)..u, buchstab t) - (u - 2) * M
  have hg_cont : ContinuousOn g (Icc 2 3) := by
    have hG : Continuous fun u : ℝ ↦ (∫ t in (2 : ℝ)..u, buchstab (max t 1)) - (u - 2) * M :=
      (continuous_primitive (fun a b ↦ continuous_buchstabClamp.intervalIntegrable a b) 2).sub
        (by fun_prop)
    exact hG.continuousOn.congr fun u hu ↦ by
      dsimp only [g]; rw [integral_buchstabClamp (by norm_num) (by linarith [hu.1])]
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨2, ⟨le_rfl, by norm_num⟩⟩ hg_cont
  suffices hgc : g c ≤ 0 by
    have hle : g s ≤ g c := hmax ⟨h₂, h₃⟩; dsimp only [g] at hle hgc; linarith
  by_contra hpos; push Not at hpos
  have hc2 : 2 < c := lt_of_le_of_ne hc.1 fun h ↦ by
    subst h; simp only [g, integral_same, sub_self, zero_mul] at hpos; linarith
  have hc3 : c < 3 := lt_of_le_of_ne hc.2 fun h ↦ by
    subst h; have := integral_buchstab_two_three_lt; dsimp only [g, M] at hpos; linarith
  have hg_deriv : HasDerivAt g (buchstab c - M) c := by
    have h1 := (continuous_buchstabClamp.integral_hasStrictDerivAt 2 c).hasDerivAt
      |>.congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hc2] with v hv
        exact (integral_buchstabClamp (by norm_num) (by linarith [mem_Ioi.1 hv])).symm)
    rw [max_eq_left (by linarith : (1 : ℝ) ≤ c)] at h1
    exact h1.sub (by simpa using ((hasDerivAt_id' c).sub_const 2).mul_const M)
  have hωc : buchstab c = M := by
    linarith [(hmax.isLocalMax (Icc_mem_nhds hc2 hc3)).hasDerivAt_eq_zero hg_deriv]
  have hd_pos : 0 < (buchstab (c - 1) - M) / c :=
    hωc ▸ buchstab_deriv_pos_of_eq_three hc2 hc3 hωc
  obtain ⟨ε, hε, hε'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 <|
    (hωc ▸ (hasDerivAt_buchstab (by linarith) hc2.ne').tendsto_slope_zero_right).eventually
      (Ioi_mem_nhds hd_pos)
  set δ := min ε (3 - c)
  have hδ : 0 < δ := lt_min hε (by linarith)
  have hgt : ∀ t ∈ Ioo c (c + δ), 0 < buchstab t - M := fun t ht ↦ by
    have hpos' : 0 < (t - c)⁻¹ * (buchstab (c + (t - c)) - M) :=
      hε' ⟨by linarith [ht.1], by linarith [ht.2, min_le_left ε (3 - c)]⟩
    rw [add_sub_cancel] at hpos'
    exact pos_of_mul_pos_right hpos' (inv_nonneg.2 (sub_nonneg.2 ht.1.le))
  have hint_pos : 0 < ∫ t in c..(c + δ), (buchstab t - M) :=
    intervalIntegral_pos_of_pos_on
      ((intervalIntegrable_buchstab c (c + δ)).sub intervalIntegrable_const) hgt (by linarith)
  have hdiff : g (c + δ) - g c = ∫ t in c..(c + δ), (buchstab t - M) := by
    dsimp only [g]
    rw [integral_sub (intervalIntegrable_buchstab c (c + δ)) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, ← integral_add_adjacent_intervals
        (intervalIntegrable_buchstab 2 c) (intervalIntegrable_buchstab c (c + δ))]
    ring
  have hle_max : g (c + δ) ≤ g c := hmax ⟨by linarith, by linarith [min_le_right ε (3 - c)]⟩
  linarith

/-- **Upper bound on `[3, ∞)`**: `ω(u) ≤ ω(3) = (1 + log 2) / 3` for every `3 ≤ u`. -/
theorem buchstab_le_of_three_le {u : ℝ} (hu : 3 ≤ u) :
    buchstab u ≤ (1 + Real.log 2) / 3 := by
  have h34 : ∀ t ∈ Icc (3 : ℝ) 4, buchstab t ≤ (1 + Real.log 2) / 3 := by
    intro t ht
    have hdiff := mul_buchstab_sub_mul_buchstab (u₀ := 3) (u := t) (by norm_num)
      (by linarith [ht.1])
    have hint := integral_buchstab_two_le_mul (s := t - 1) (by linarith [ht.1]) (by linarith [ht.2])
    rw [show (3 : ℝ) - 1 = 2 by norm_num, buchstab_three] at hdiff
    have hmul : t * buchstab t ≤ t * ((1 + Real.log 2) / 3) := by linarith
    exact le_of_mul_le_mul_left hmul (by linarith [ht.1])
  rcases le_total u 4 with hu4 | hu4
  · exact h34 u ⟨hu, hu4⟩
  · exact buchstab_le_of_forall_le_Icc (by norm_num : (1 : ℝ) ≤ 4)
      (fun t ht ↦ h34 t ⟨by linarith [ht.1], ht.2⟩) hu4

/-! ### Examples -/

example : buchstab 0 = 0 := buchstab_of_lt_one zero_lt_one

example : buchstab (3 / 2) = 2 / 3 := by
  rw [buchstab_of_le_two (by norm_num) (by norm_num)]
  norm_num

end TauCeti
