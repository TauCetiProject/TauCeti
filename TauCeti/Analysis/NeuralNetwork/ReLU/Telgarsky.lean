/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.NeuralNetwork.ReLU.AffinePieces
public import TauCeti.Analysis.NeuralNetwork.ReLU.Tent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Telgarsky's depth separation for ReLU networks

A function `g : ℝ → ℝ` with few affine pieces cannot approximate a high iterate `tent^[m]` of the
tent map closely in `L¹([0, 1])`: on every dyadic interval `[k / 2 ^ m, (k + 1) / 2 ^ m]` with
`k < 2 ^ m`, the iterate `tent^[m]` spends one half below `1 / 2` and the other half above `1 / 2`,
each contributing `1 / 2 ^ (m + 3)` to `∫ |tent^[m] - 1 / 2|`. If `g` is affine off a finite set
`s`, then `s` together with at most `s.card + 1` sign changes of `g - 1 / 2` meets at most
`2 * s.card + 1` of these `2 ^ m` disjoint open dyadic intervals. On every remaining dyadic
interval, `g` stays on one side of `1 / 2`, so `∫ |tent^[m] - g| ≥ 1 / 2 ^ (m + 3)` there,
yielding the lower bound `(2 ^ m - 1 - 2 * s.card) / 2 ^ (m + 3)` (and in particular
`(2 ^ (m - 1) - 1 - 2 * s.card) / 2 ^ (m + 3)`).

Combined with the piece-counting bound `TauCeti.exists_affineOffFinset_card_lt_prod` and the
width-`3` realization `TauCeti.reluNetComputes_tent_iterate`, this proves Telgarsky's depth
separation: any univariate ReLU network of depth `L' ≤ L` with at most `2 ^ L` hidden units in
total has fewer than `2 ^ (L ^ 2 - 1)` breakpoints and therefore stays at `L¹([0, 1])` distance at
least `1 / 32` from `tent^[L ^ 2 + 2]`, while a network of depth `L ^ 2 + 3` and hidden width `3`
(`3 * L ^ 2 + 6` hidden units) computes `tent^[L ^ 2 + 2]` exactly.

## Main statements

* `TauCeti.continuous_tent`, `TauCeti.continuous_tent_iterate`: continuity of the tent map and its
  iterates.
* `TauCeti.AffineOffFinset.intervalIntegrable`: every function affine off a finite set is interval
  integrable on every interval `[a, b]` (with no continuity assumption).
* `TauCeti.two_pow_sub_div_le_integral_abs_tent_iterate_sub`: sharper dyadic lower bound
  `(2 ^ m - 1 - 2 * s.card) / 2 ^ (m + 3) ≤ ∫ x in 0..1, |tent^[m] x - g x|`.
* `TauCeti.integral_abs_tent_iterate_sub_ge`: the counting lower bound
  `(2 ^ (m - 1) - 1 - 2 * s.card) / 2 ^ (m + 3) ≤ ∫ x in 0..1, |tent^[m] x - g x|`.
* `TauCeti.prod_add_one_hiddenLayers_le_pow`, `TauCeti.prod_add_one_hiddenLayers_le_two_pow`:
  upper bounds on `∏ i ∈ hiddenLayers L', (d i + 1)` from the total hidden-unit count.
* `TauCeti.integral_abs_tent_iterate_sub_ge_of_reluNetComputes`: explicit `L¹([0, 1])` separation
  between `tent^[m]` and any univariate ReLU network of given widths `d`.
* `TauCeti.one_div_32_le_integral_abs_tent_iterate_sub`: Telgarsky's depth separation,
  `1 / 32 ≤ ∫ x in 0..1, |tent^[L ^ 2 + 2] x - g x|` for depth `L' ≤ L` and at most `2 ^ L`
  hidden units.
* `TauCeti.sum_hiddenLayers_tent_iterate`, `TauCeti.tent_iterate_succ_eq_sum_tent`,
  `TauCeti.reluNetComputes_depth_two_tent_iterate`: exact hidden-unit count `3 * m` of the deep
  network and a depth-`2` realization of `tent^[m + 1]` using `3 * 2 ^ m` hidden units.

## References

* Matus Telgarsky, *Benefits of depth in neural networks*, COLT 2016, Lemma 3.1 and Theorem 1.1.
* Matus Telgarsky, *Deep learning theory lecture notes*, 2021, Theorem 5.1.
-/

public section

namespace TauCeti

open Set MeasureTheory

/-! ### Continuity and interval integrability -/

/-- The tent map is continuous on `ℝ`. -/
theorem continuous_tent : Continuous tent := by
  have h : tent = fun x => 2 * max 0 x - 4 * max 0 (x - 1 / 2) + 2 * max 0 (x - 1) :=
    funext tent_def
  rw [h]
  fun_prop

/-- Every iterate of the tent map is continuous on `ℝ`. -/
theorem continuous_tent_iterate (m : ℕ) : Continuous tent^[m] :=
  continuous_tent.iterate m

/-- Auxiliary induction for `AffineOffFinset.intervalIntegrable`: if `g` is affine off `s` and
every point of `s` inside `(a, b)` lies in `t`, then `g` is interval integrable on `[a, b]`. -/
private theorem AffineOffFinset.intervalIntegrable_of_subset {g : ℝ → ℝ} {s : Finset ℝ}
    (hg : AffineOffFinset g s) (t : Finset ℝ) :
    ∀ {a b : ℝ}, a ≤ b → (∀ z ∈ s, z ∈ Ioo a b → z ∈ t) → IntervalIntegrable g volume a b := by
  induction t using Finset.induction_on_min with
  | empty =>
    intro a b hab hsub
    obtain ⟨c, e, hce⟩ := hg.exists_eq_mul_add fun z hz hzab =>
      Finset.notMem_empty z (hsub z hz hzab)
    have hcont : Continuous (fun x : ℝ => c * x + e) := by fun_prop
    refine (hcont.intervalIntegrable a b).congr_uIoo ?_
    rw [uIoo_of_le hab]
    exact fun x hx => (hce x hx).symm
  | insert z t hzt ih =>
    intro a b hab hsub
    by_cases hz : z ∈ Ioo a b
    · obtain ⟨c, e, hce⟩ := hg.exists_eq_mul_add fun w hw hwaz => by
        have hwab : w ∈ Ioo a b := ⟨hwaz.1, hwaz.2.trans hz.2⟩
        rcases Finset.mem_insert.1 (hsub w hw hwab) with rfl | hwt
        · exact lt_irrefl _ hwaz.2
        · exact (hwaz.2.trans (hzt w hwt)).false
      have hleft : IntervalIntegrable g volume a z := by
        have hcont : Continuous (fun x : ℝ => c * x + e) := by fun_prop
        refine (hcont.intervalIntegrable a z).congr_uIoo ?_
        rw [uIoo_of_le hz.1.le]
        exact fun x hx => (hce x hx).symm
      have hright : IntervalIntegrable g volume z b := ih hz.2.le fun w hw hwzb => by
        have hwab : w ∈ Ioo a b := ⟨hz.1.trans hwzb.1, hwzb.2⟩
        rcases Finset.mem_insert.1 (hsub w hw hwab) with rfl | hwt
        · exact (lt_irrefl _ hwzb.1).elim
        · exact hwt
      exact hleft.trans hright
    · exact ih hab fun w hw hwab =>
        (Finset.mem_insert.1 (hsub w hw hwab)).resolve_left fun h => hz (h ▸ hwab)

/-- Every function that is affine off a finite set is interval integrable on every interval
`[a, b]`. Continuity at the breakpoints is not required, since finite sets have measure zero. -/
theorem AffineOffFinset.intervalIntegrable {g : ℝ → ℝ} {s : Finset ℝ}
    (hg : AffineOffFinset g s) (a b : ℝ) : IntervalIntegrable g volume a b := by
  rcases le_total a b with hab | hba
  · exact hg.intervalIntegrable_of_subset s hab fun _ hz _ => hz
  · exact (hg.intervalIntegrable_of_subset s hba fun _ hz _ => hz).symm

/-- For `g` affine off `s`, the integrand `x ↦ |tent^[m] x - g x|` is interval integrable on every
interval. -/
private theorem AffineOffFinset.intervalIntegrable_abs_tent_iterate_sub {m : ℕ} {g : ℝ → ℝ}
    {s : Finset ℝ} (hg : AffineOffFinset g s) (a b : ℝ) :
    IntervalIntegrable (fun x => |tent^[m] x - g x|) volume a b :=
  (((continuous_tent_iterate m).intervalIntegrable a b).sub (hg.intervalIntegrable a b)).abs

/-! ### Dyadic oscillation integrals and counting lower bound -/

/-- The integral of the identity function on `[a, b]`, obtained directly by reflection about the
midpoint `(a + b) / 2`. -/
private theorem integral_id_eq (a b : ℝ) : ∫ x in a..b, x = (b - a) * (a + b) / 2 := by
  have hsym : ∫ x in a..b, (a + b - x) = ∫ x in a..b, x := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => x) (a + b)]
    simp
  have hsum : (∫ x in a..b, x) + ∫ x in a..b, (a + b - x) = (b - a) * (a + b) := by
    rw [← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ => x).intervalIntegrable a b)
      ((by fun_prop : Continuous fun x : ℝ => a + b - x).intervalIntegrable a b)]
    simp [intervalIntegral.integral_const]
    ring
  linarith

/-- The integral of an affine function on `[a, b]` equals the length times the midpoint value. -/
private theorem integral_affine_eq (c e a b : ℝ) :
    ∫ x in a..b, (c * x + e) = (b - a) * (c * (a + b) / 2 + e) := by
  rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ => c * x).intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b),
    intervalIntegral.integral_const_mul, integral_id_eq, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

/-- The integral of `|tent^[m] x - 1 / 2|` over the left half of the `k`-th dyadic interval
`[k / 2 ^ m, (k + 1) / 2 ^ m]` equals `1 / 2 ^ (m + 3)`. -/
private theorem integral_left_half_dyadic (m k : ℕ) :
    ∫ x in (k : ℝ) / 2 ^ m..((k : ℝ) + 1 / 2) / 2 ^ m,
      (-(2 : ℝ) ^ m * x + ((k : ℝ) + 1 / 2)) = (1 : ℝ) / 2 ^ (m + 3) := by
  rw [integral_affine_eq]
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [pow_add]
  norm_num
  field_simp
  ring

/-- The integral of `|tent^[m] x - 1 / 2|` over the right half of the `k`-th dyadic interval
`[k / 2 ^ m, (k + 1) / 2 ^ m]` equals `1 / 2 ^ (m + 3)`. -/
private theorem integral_right_half_dyadic (m k : ℕ) :
    ∫ x in ((k : ℝ) + 1 / 2) / 2 ^ m..((k : ℝ) + 1) / 2 ^ m,
      ((2 : ℝ) ^ m * x + (-(k : ℝ) - 1 / 2)) = (1 : ℝ) / 2 ^ (m + 3) := by
  rw [integral_affine_eq]
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [pow_add]
  norm_num
  field_simp
  ring

/-- On the left half of the `k`-th dyadic interval, if `g` stays on the opposite side of `1 / 2`
from `tent^[m]`, then `|tent^[m] x - g x|` dominates the linear profile `k + 1 / 2 - 2 ^ m * x`. -/
private theorem le_abs_tent_iterate_sub_left_half {m k : ℕ} (hk : k < 2 ^ m) {g : ℝ → ℝ}
    {x : ℝ} (hx : x ∈ Ioo ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1 / 2) / 2 ^ m))
    (hside : (Even k ∧ 1 / 2 ≤ g x) ∨ (¬ Even k ∧ g x ≤ 1 / 2)) :
    -(2 : ℝ) ^ m * x + ((k : ℝ) + 1 / 2) ≤ |tent^[m] x - g x| := by
  have hmem : x ∈ Icc ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m) :=
    ⟨hx.1.le, hx.2.le.trans (by gcongr; norm_num)⟩
  have htent := tent_iterate_of_mem_Icc hk hmem
  rcases hside with ⟨he, hg⟩ | ⟨ho, hg⟩
  · rw [ite_eq_left he] at htent
    have h1 : -(2 : ℝ) ^ m * x + ((k : ℝ) + 1 / 2) ≤ g x - tent^[m] x := by linarith
    exact h1.trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · rw [ite_eq_right ho] at htent
    have h1 : -(2 : ℝ) ^ m * x + ((k : ℝ) + 1 / 2) ≤ tent^[m] x - g x := by linarith
    exact h1.trans (le_abs_self _)

/-- On the right half of the `k`-th dyadic interval, if `g` stays on the opposite side of `1 / 2`
from `tent^[m]`, then `|tent^[m] x - g x|` dominates the linear profile `2 ^ m * x - k - 1 / 2`. -/
private theorem le_abs_tent_iterate_sub_right_half {m k : ℕ} (hk : k < 2 ^ m) {g : ℝ → ℝ}
    {x : ℝ} (hx : x ∈ Ioo (((k : ℝ) + 1 / 2) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m))
    (hside : (Even k ∧ g x ≤ 1 / 2) ∨ (¬ Even k ∧ 1 / 2 ≤ g x)) :
    (2 : ℝ) ^ m * x + (-(k : ℝ) - 1 / 2) ≤ |tent^[m] x - g x| := by
  have hmem : x ∈ Icc ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m) :=
    ⟨(by gcongr; norm_num : (k : ℝ) / 2 ^ m ≤ ((k : ℝ) + 1 / 2) / 2 ^ m).trans hx.1.le, hx.2.le⟩
  have htent := tent_iterate_of_mem_Icc hk hmem
  rcases hside with ⟨he, hg⟩ | ⟨ho, hg⟩
  · rw [ite_eq_left he] at htent
    have h1 : (2 : ℝ) ^ m * x + (-(k : ℝ) - 1 / 2) ≤ tent^[m] x - g x := by linarith
    exact h1.trans (le_abs_self _)
  · rw [ite_eq_right ho] at htent
    have h1 : (2 : ℝ) ^ m * x + (-(k : ℝ) - 1 / 2) ≤ g x - tent^[m] x := by linarith
    exact h1.trans (by rw [abs_sub_comm]; exact le_abs_self _)

/-- Monotonicity of a nonnegative integral when restricted to a subinterval `[c, d] ⊆ [a, b]` on
whose open interior `f ≤ h`. -/
private theorem le_integral_of_le_on_subinterval {a b c d : ℝ} {f h : ℝ → ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hf : IntervalIntegrable f volume c d) (hh : IntervalIntegrable h volume a b)
    (hnonneg : ∀ x, 0 ≤ h x) (hle : ∀ x ∈ Ioo c d, f x ≤ h x) :
    ∫ x in c..d, f x ≤ ∫ x in a..b, h x := by
  have hsub : uIcc c d ⊆ uIcc a b := by
    rw [uIcc_of_le hcd, uIcc_of_le (hac.trans (hcd.trans hdb))]
    exact Icc_subset_Icc hac hdb
  calc ∫ x in c..d, f x
      ≤ ∫ x in c..d, h x :=
        intervalIntegral.integral_mono_on_of_le_Ioo hcd hf (hh.mono_set hsub) hle
    _ ≤ ∫ x in a..b, h x :=
        intervalIntegral.integral_mono_interval hac hcd hdb (Filter.Eventually.of_forall hnonneg) hh

/-- On any dyadic interval `[k / 2 ^ m, (k + 1) / 2 ^ m]` where `g` stays on one side of `1 / 2`
throughout the open interior, `∫ |tent^[m] - g| ≥ 1 / 2 ^ (m + 3)`. -/
private theorem one_div_two_pow_le_integral_dyadic {m k : ℕ} (hk : k < 2 ^ m) {g : ℝ → ℝ}
    (hint : IntervalIntegrable (fun x => |tent^[m] x - g x|) volume
      ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m))
    (hside : (∀ x ∈ Ioo ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m), 1 / 2 ≤ g x) ∨
      ∀ x ∈ Ioo ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m), g x ≤ 1 / 2) :
    (1 : ℝ) / 2 ^ (m + 3) ≤
      ∫ x in (k : ℝ) / 2 ^ m..((k : ℝ) + 1) / 2 ^ m, |tent^[m] x - g x| := by
  set a : ℝ := (k : ℝ) / 2 ^ m
  set mid : ℝ := ((k : ℝ) + 1 / 2) / 2 ^ m
  set b : ℝ := ((k : ℝ) + 1) / 2 ^ m
  have ham : a < mid := by dsimp [a, mid]; gcongr; norm_num
  have hmb : mid < b := by dsimp [mid, b]; gcongr; norm_num
  have hL (h : ∀ x ∈ Ioo a mid, -(2 : ℝ) ^ m * x + ((k : ℝ) + 1 / 2) ≤ |tent^[m] x - g x|) :
      (1 : ℝ) / 2 ^ (m + 3) ≤ ∫ x in a..b, |tent^[m] x - g x| :=
    (integral_left_half_dyadic m k).symm.trans_le <|
      le_integral_of_le_on_subinterval le_rfl ham.le hmb.le
        ((by fun_prop : Continuous fun x : ℝ => -(2 : ℝ) ^ m * x + ((k : ℝ) + 1 / 2))
          |>.intervalIntegrable a mid) hint (fun _ => abs_nonneg _) h
  have hR (h : ∀ x ∈ Ioo mid b, (2 : ℝ) ^ m * x + (-(k : ℝ) - 1 / 2) ≤ |tent^[m] x - g x|) :
      (1 : ℝ) / 2 ^ (m + 3) ≤ ∫ x in a..b, |tent^[m] x - g x| :=
    (integral_right_half_dyadic m k).symm.trans_le <|
      le_integral_of_le_on_subinterval ham.le hmb.le le_rfl
        ((by fun_prop : Continuous fun x : ℝ => (2 : ℝ) ^ m * x + (-(k : ℝ) - 1 / 2))
          |>.intervalIntegrable mid b) hint (fun _ => abs_nonneg _) h
  by_cases he : Even k
  · rcases hside with hge | hle
    · exact hL fun x hx => le_abs_tent_iterate_sub_left_half hk hx
        (Or.inl ⟨he, hge x ⟨hx.1, hx.2.trans hmb⟩⟩)
    · exact hR fun x hx => le_abs_tent_iterate_sub_right_half hk hx
        (Or.inl ⟨he, hle x ⟨ham.trans hx.1, hx.2⟩⟩)
  · rcases hside with hge | hle
    · exact hR fun x hx => le_abs_tent_iterate_sub_right_half hk hx
        (Or.inr ⟨he, hge x ⟨ham.trans hx.1, hx.2⟩⟩)
    · exact hL fun x hx => le_abs_tent_iterate_sub_left_half hk hx
        (Or.inr ⟨he, hle x ⟨hx.1, hx.2.trans hmb⟩⟩)

/-- Because the `2 ^ m` open dyadic intervals `(k / 2 ^ m, (k + 1) / 2 ^ m)` are pairwise
disjoint, a finite set `B` can meet at most `B.card` of them. -/
private theorem card_filter_exists_mem_Ioo_dyadic_le (m : ℕ) (B : Finset ℝ) :
    ((Finset.range (2 ^ m)).filter fun k : ℕ =>
      ∃ z ∈ B, z ∈ Ioo ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m)).card ≤ B.card := by
  classical
  set bad := (Finset.range (2 ^ m)).filter fun k : ℕ =>
    ∃ z ∈ B, z ∈ Ioo ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m)
  have hmaps : ∀ k ∈ bad, ∃ z ∈ B, z ∈ Ioo ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m) :=
    fun k hk => (Finset.mem_filter.1 hk).2
  let f : ℕ → ℝ := fun k =>
    if h : ∃ z ∈ B, z ∈ Ioo ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m) then h.choose else 0
  refine Finset.card_le_card_of_injOn f (fun k hk => ?_) (fun k₁ hk₁ k₂ hk₂ heq => ?_)
  · simp only [f, dite_eq_left (hmaps k hk), Finset.mem_coe]
    exact (hmaps k hk).choose_spec.1
  · have h₁ := (hmaps k₁ hk₁).choose_spec.2
    have h₂ := (hmaps k₂ hk₂).choose_spec.2
    simp only [f, dite_eq_left (hmaps k₁ hk₁), dite_eq_left (hmaps k₂ hk₂)] at heq
    rw [heq] at h₁
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((k₁ : ℝ) + 1) / 2 ^ m ≤ (k₂ : ℝ) / 2 ^ m := by gcongr; exact_mod_cast hlt
      linarith [h₁.2, h₂.1]
    · have hle : ((k₂ : ℝ) + 1) / 2 ^ m ≤ (k₁ : ℝ) / 2 ^ m := by gcongr; exact_mod_cast hgt
      linarith [h₂.2, h₁.1]

/-- Splitting the integral over `[0, 1]` into the `2 ^ m` dyadic subintervals of length
`2 ^ (-m)`. -/
private theorem sum_integral_dyadic_eq {m : ℕ} {g : ℝ → ℝ} {s : Finset ℝ}
    (hs : AffineOffFinset g s) :
    ∑ k ∈ Finset.range (2 ^ m),
        ∫ x in (k : ℝ) / 2 ^ m..((k + 1 : ℕ) : ℝ) / 2 ^ m, |tent^[m] x - g x| =
      ∫ x in (0 : ℝ)..1, |tent^[m] x - g x| := by
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun x => |tent^[m] x - g x|) (a := fun k : ℕ => (k : ℝ) / 2 ^ m) (n := 2 ^ m)
    (fun k _ => hs.intervalIntegrable_abs_tent_iterate_sub _ _)
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  simpa [div_self h2] using h

/-- Sharper dyadic counting lower bound: if `g : ℝ → ℝ` is affine off a finite set `s`, then
`∫₀¹ |tent^[m] - g| ≥ (2 ^ m - 1 - 2 * s.card) / 2 ^ (m + 3)` for every `m : ℕ`. -/
theorem two_pow_sub_div_le_integral_abs_tent_iterate_sub {m : ℕ} {g : ℝ → ℝ} {s : Finset ℝ}
    (hs : AffineOffFinset g s) :
    ((2 : ℝ) ^ m - 1 - 2 * s.card) / 2 ^ (m + 3) ≤
      ∫ x in (0 : ℝ)..1, |tent^[m] x - g x| := by
  classical
  obtain ⟨u, hu_card, -, hsign⟩ := (hs.add_const (-(1 / 2))).exists_card_le_nonneg_or_nonpos
  set B : Finset ℝ := s ∪ u
  have hB_card : B.card ≤ 2 * s.card + 1 := (Finset.card_union_le s u).trans (by omega)
  let p : ℕ → Prop := fun k => ∃ z ∈ B, z ∈ Ioo ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m)
  set bad := (Finset.range (2 ^ m)).filter p
  set good := (Finset.range (2 ^ m)).filter fun k => ¬ p k
  have hbad_card : bad.card ≤ 2 * s.card + 1 :=
    (card_filter_exists_mem_Ioo_dyadic_le m B).trans hB_card
  have hsplit : bad.card + good.card = 2 ^ m := by
    simpa [bad, good] using Finset.card_filter_add_card_filter_not (s := Finset.range (2 ^ m)) p
  have hgood_real : (2 : ℝ) ^ m - 1 - 2 * s.card ≤ good.card := by
    have h1 : (bad.card : ℝ) + (good.card : ℝ) = (2 : ℝ) ^ m := by exact_mod_cast hsplit
    have h2 : (bad.card : ℝ) ≤ 2 * (s.card : ℝ) + 1 := by exact_mod_cast hbad_card
    linarith
  have hgood_le : ∑ _k ∈ good, ((1 : ℝ) / 2 ^ (m + 3)) ≤
      ∑ k ∈ good, ∫ x in (k : ℝ) / 2 ^ m..((k + 1 : ℕ) : ℝ) / 2 ^ m, |tent^[m] x - g x| := by
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hkr, hnp⟩ := Finset.mem_filter.1 hk
    have hside : (∀ x ∈ Ioo ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m), 1 / 2 ≤ g x) ∨
        ∀ x ∈ Ioo ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m), g x ≤ 1 / 2 := by
      rcases hsign _ _ (fun z hz hmem => hnp ⟨z, hz, hmem⟩) with hge | hle
      · exact Or.inl fun x hx => by linarith [hge x hx]
      · exact Or.inr fun x hx => by linarith [hle x hx]
    simpa [Nat.cast_add, Nat.cast_one] using one_div_two_pow_le_integral_dyadic
      (Finset.mem_range.1 hkr) (hs.intervalIntegrable_abs_tent_iterate_sub _ _) hside
  have hsub_le : ∑ k ∈ good, ∫ x in (k : ℝ) / 2 ^ m..((k + 1 : ℕ) : ℝ) / 2 ^ m, |tent^[m] x - g x| ≤
      ∑ k ∈ Finset.range (2 ^ m),
        ∫ x in (k : ℝ) / 2 ^ m..((k + 1 : ℕ) : ℝ) / 2 ^ m, |tent^[m] x - g x| := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => ?_
    refine intervalIntegral.integral_nonneg_of_forall ?_ fun _ => abs_nonneg _
    gcongr
    exact_mod_cast Nat.le_succ k
  calc ((2 : ℝ) ^ m - 1 - 2 * s.card) / 2 ^ (m + 3)
      ≤ (good.card : ℝ) / 2 ^ (m + 3) := by gcongr
    _ = ∑ _k ∈ good, ((1 : ℝ) / 2 ^ (m + 3)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ ∫ x in (0 : ℝ)..1, |tent^[m] x - g x| :=
        hgood_le.trans (hsub_le.trans (sum_integral_dyadic_eq hs).le)

/-- Counting lemma (Telgarsky, Lemma 3.1): a function `g : ℝ → ℝ` affine off a finite set `s`
stays at `L¹([0, 1])` distance at least `(2 ^ (m - 1) - 1 - 2 * s.card) / 2 ^ (m + 3)` from the
`m`-fold tent map `tent^[m]`. For `m = 0` the bound is nonpositive. -/
theorem integral_abs_tent_iterate_sub_ge {m : ℕ} {g : ℝ → ℝ} {s : Finset ℝ}
    (hs : AffineOffFinset g s) :
    ((2 : ℝ) ^ (m - 1) - 1 - 2 * s.card) / 2 ^ (m + 3) ≤
      ∫ x in (0 : ℝ)..1, |tent^[m] x - g x| := by
  refine le_trans ?_ (two_pow_sub_div_le_integral_abs_tent_iterate_sub hs)
  gcongr
  · norm_num
  · exact Nat.sub_le m 1

/-! ### Width-product bounds and Telgarsky's depth separation -/

/-- If the hidden layers of a network of depth `L'` contain at most `W` units in total, then the
piece bound `∏ i ∈ hiddenLayers L', (d i + 1)` is at most `(W + 1) ^ (L' - 1)`. -/
theorem prod_add_one_hiddenLayers_le_pow {L' W : ℕ} {d : Fin (L' + 1) → ℕ}
    (hd : ∑ i ∈ hiddenLayers L', d i ≤ W) :
    ∏ i ∈ hiddenLayers L', (d i + 1) ≤ (W + 1) ^ (L' - 1) := by
  calc ∏ i ∈ hiddenLayers L', (d i + 1)
      ≤ ∏ _i ∈ hiddenLayers L', (W + 1) := by
        refine Finset.prod_le_prod fun i hi => ?_
        exact Nat.add_le_add_right ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi).trans hd) 1
    _ = (W + 1) ^ (L' - 1) := by rw [Finset.prod_const, card_hiddenLayers]

/-- For depth `L' ≤ L` and at most `2 ^ L` hidden units in total, the piece bound
`∏ i ∈ hiddenLayers L', (d i + 1)` is at most `2 ^ (L ^ 2 - 1)` for every `L : ℕ`. -/
theorem prod_add_one_hiddenLayers_le_two_pow {L L' : ℕ} (hL' : L' ≤ L)
    {d : Fin (L' + 1) → ℕ} (hd : ∑ i ∈ hiddenLayers L', d i ≤ 2 ^ L) :
    ∏ i ∈ hiddenLayers L', (d i + 1) ≤ 2 ^ (L ^ 2 - 1) := by
  have hbase : 2 ^ L + 1 ≤ 2 ^ (L + 1) := by
    rw [pow_succ, mul_two]
    exact Nat.add_le_add_left Nat.one_le_two_pow _
  have hexp : (L + 1) * (L - 1) = L ^ 2 - 1 := by
    cases L with
    | zero => rfl
    | succ k =>
      have h : (k + 1) ^ 2 = (k + 1 + 1) * k + 1 := by ring
      rw [Nat.add_sub_cancel]
      omega
  calc ∏ i ∈ hiddenLayers L', (d i + 1)
      ≤ (2 ^ L + 1) ^ (L' - 1) := prod_add_one_hiddenLayers_le_pow hd
    _ ≤ (2 ^ (L + 1)) ^ (L' - 1) := Nat.pow_le_pow_left hbase _
    _ ≤ (2 ^ (L + 1)) ^ (L - 1) :=
        Nat.pow_le_pow_right (by positivity) (Nat.sub_le_sub_right hL' 1)
    _ = 2 ^ ((L + 1) * (L - 1)) := (pow_mul 2 (L + 1) (L - 1)).symm
    _ = 2 ^ (L ^ 2 - 1) := by rw [hexp]

/-- Any function `g : ℝ → ℝ` computed by a ReLU network of widths `d` stays at `L¹([0, 1])`
distance at least `(2 ^ m + 1 - 2 * ∏ i ∈ hiddenLayers L', (d i + 1)) / 2 ^ (m + 3)` from
`tent^[m]`. -/
theorem integral_abs_tent_iterate_sub_ge_of_reluNetComputes {m L' : ℕ}
    {d : Fin (L' + 1) → ℕ} {g : ℝ → ℝ}
    (hg : ReLUNetComputes d (fun x : Fin 1 → ℝ => g (x 0))) :
    ((2 : ℝ) ^ m + 1 - 2 * ((∏ i ∈ hiddenLayers L', (d i + 1) : ℕ) : ℝ)) / 2 ^ (m + 3) ≤
      ∫ x in (0 : ℝ)..1, |tent^[m] x - g x| := by
  obtain ⟨s, hs, hcard⟩ := exists_affineOffFinset_card_lt_prod hg
  refine le_trans ?_ (two_pow_sub_div_le_integral_abs_tent_iterate_sub hs)
  have hle : (s.card : ℝ) + 1 ≤ ((∏ i ∈ hiddenLayers L', (d i + 1) : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have h2 : (0 : ℝ) < 2 ^ (m + 3) := by positivity
  rw [div_le_div_iff_of_pos_right h2]
  linarith

/-- Telgarsky's depth separation (Telgarsky, Theorem 1.1; lecture notes, Theorem 5.1): a ReLU
network of depth `L' ≤ L` with at most `2 ^ L` hidden units in total stays at `L¹([0, 1])`
distance at least `1 / 32` from the `(L ^ 2 + 2)`-fold tent map `tent^[L ^ 2 + 2]`, while
`TauCeti.reluNetComputes_tent_iterate` computes `tent^[L ^ 2 + 2]` with depth `L ^ 2 + 3` and
hidden width `3`. -/
theorem one_div_32_le_integral_abs_tent_iterate_sub {L L' : ℕ} (hL' : L' ≤ L)
    {d : Fin (L' + 1) → ℕ} (hd : ∑ i ∈ hiddenLayers L', d i ≤ 2 ^ L) {g : ℝ → ℝ}
    (hg : ReLUNetComputes d (fun x : Fin 1 → ℝ => g (x 0))) :
    (1 : ℝ) / 32 ≤ ∫ x in (0 : ℝ)..1, |tent^[L ^ 2 + 2] x - g x| := by
  obtain ⟨s, hs, hcard⟩ := exists_affineOffFinset_card_lt_prod hg
  have hprod : ∏ i ∈ hiddenLayers L', (d i + 1) ≤ 2 ^ (L ^ 2 - 1) :=
    prod_add_one_hiddenLayers_le_two_pow hL' hd
  have hs_le : 2 * s.card + 1 ≤ 2 ^ (L ^ 2) := by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp only [zero_pow two_ne_zero, Nat.zero_sub, pow_zero] at hprod
      omega
    · have hsq : L ^ 2 - 1 + 1 = L ^ 2 := Nat.sub_add_cancel (Nat.one_le_pow 2 L hL)
      have h2 : 2 * 2 ^ (L ^ 2 - 1) = 2 ^ (L ^ 2) := by
        rw [← pow_succ', hsq]
      omega
  refine le_trans ?_ (integral_abs_tent_iterate_sub_ge (m := L ^ 2 + 2) hs)
  have hs_real : (2 : ℝ) * s.card + 1 ≤ (2 : ℝ) ^ (L ^ 2) := by exact_mod_cast hs_le
  have hnum : (2 : ℝ) ^ (L ^ 2 + 2 - 1) = 2 * (2 : ℝ) ^ (L ^ 2) := by
    rw [show L ^ 2 + 2 - 1 = L ^ 2 + 1 by omega, pow_succ']
  have hden : (2 : ℝ) ^ (L ^ 2 + 2 + 3) = 32 * (2 : ℝ) ^ (L ^ 2) := by
    rw [show L ^ 2 + 2 + 3 = L ^ 2 + 5 by omega, pow_add]
    norm_num
    ring
  rw [hnum, hden, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 32) (by positivity)]
  linarith

/-! ### Exact hidden-unit count and depth-2 width comparison -/

/-- The width-`3` network of depth `m + 1` from `TauCeti.reluNetComputes_tent_iterate` has `3 * m`
hidden units in total; for `m = L ^ 2 + 2` this is `3 * L ^ 2 + 6` hidden units at depth
`L ^ 2 + 3`. -/
theorem sum_hiddenLayers_tent_iterate (m : ℕ) :
    ∑ i ∈ hiddenLayers (m + 1),
      (if i = 0 ∨ i = Fin.last (m + 1) then 1 else 3) = 3 * m := by
  have h : ∀ i ∈ hiddenLayers (m + 1),
      (if i = 0 ∨ i = Fin.last (m + 1) then 1 else 3) = 3 := by
    intro i hi
    obtain ⟨h0, hlast⟩ := mem_hiddenLayers.1 hi
    simp [h0, hlast]
  rw [Finset.sum_congr rfl h, Finset.sum_const, card_hiddenLayers, smul_eq_mul]
  omega

/-- The iterate `tent^[m + 1]` decomposes on all of `ℝ` as the sum of `2 ^ m` shifted copies of
`tent` compressed by `2 ^ m`. -/
theorem tent_iterate_succ_eq_sum_tent (m : ℕ) (x : ℝ) :
    tent^[m + 1] x = ∑ k ∈ Finset.range (2 ^ m), tent ((2 : ℝ) ^ m * x - k) := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have h2 : (0 : ℝ) < 2 ^ m := by positivity
    set j : ℕ := ⌊(2 : ℝ) ^ m * x⌋₊
    have hj_lt : j < 2 ^ m := (Nat.floor_lt (by positivity)).2 (by
      have : (2 : ℝ) ^ m * x < (2 : ℝ) ^ m := by nlinarith
      exact_mod_cast this)
    have hsum : ∑ k ∈ Finset.range (2 ^ m), tent ((2 : ℝ) ^ m * x - k) =
        tent ((2 : ℝ) ^ m * x - j) := by
      refine Finset.sum_eq_single j (fun k _ hkj => ?_)
        (fun h => (h (Finset.mem_range.2 hj_lt)).elim)
      refine tent_eq_zero_of_notMem_Ioo fun hmem => ?_
      have hj_le : (j : ℝ) ≤ (2 : ℝ) ^ m * x := Nat.floor_le (by positivity)
      have hlt_j : (2 : ℝ) ^ m * x < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        linarith [hmem.2]
      · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hgt
        linarith [hmem.1]
    rw [hsum, tent_iterate_succ_eq_tent_fract m (Ioo_subset_Icc_self hx)]
    have hj_mem : (2 : ℝ) ^ m * x ∈ Icc ((j : ℤ) : ℝ) ((j : ℤ) + 1) := by
      push_cast
      exact ⟨Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩
    simpa using tent_fract_of_mem_Icc hj_mem
  · rw [tent_iterate_eq_zero_of_notMem_Ioo (Nat.succ_ne_zero m) hx]
    symm
    refine Finset.sum_eq_zero fun k hk => tent_eq_zero_of_notMem_Ioo fun hmem => ?_
    have hk_le : (k : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast Finset.mem_range.1 hk
    have h2 : (0 : ℝ) < 2 ^ m := by positivity
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rcases hx with h0 | h1
    · have : (2 : ℝ) ^ m * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2.le h0
      linarith [hmem.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    · have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ m * x := by nlinarith
      linarith [hmem.2]

/-- A single shifted, scaled copy `x ↦ tent (a * x + b)` is computed at depth `2` with `3` hidden
units. -/
private theorem reluNetComputes_tent_comp_affine (a b : ℝ) :
    ReLUNetComputes ![1, 3, 1] fun x : Fin 1 → ℝ => tent (a * x 0 + b) := by
  refine reluNetComputes_depth_two_iff.2
    ⟨fun _ _ => a, ![b, b - 1 / 2, b - 1], ![2, -4, 2], 0, fun x => ?_⟩
  simp [Fin.sum_univ_three, dotProduct, tent_def, sub_eq_add_neg, add_assoc]

/-- Adding two univariate depth-`2` networks sums their hidden widths. -/
private theorem reluNetComputes_add_depth_two {k₁ k₂ : ℕ} {f₁ f₂ : (Fin 1 → ℝ) → ℝ}
    (h₁ : ReLUNetComputes ![1, k₁, 1] f₁) (h₂ : ReLUNetComputes ![1, k₂, 1] f₂) :
    ReLUNetComputes ![1, k₁ + k₂, 1] fun x => f₁ x + f₂ x := by
  have h := h₁.mul_add_mul_add_const h₂ two_ne_zero 1 1 0
  have hfun : (fun x => (1 : ℝ) * f₁ x + 1 * f₂ x + 0) = fun x => f₁ x + f₂ x := by
    funext x
    ring
  rw [hfun] at h
  refine reluNetComputes_iff_reluNetRealizes.2
    ((reluNetComputes_iff_reluNetRealizes.1 h).congr_widths rfl fun i => ?_)
  fin_cases i <;> simp

/-- Every partial sum of `n` shifted copies of `tent` is computed at depth `2` with `3 * n` hidden
units. -/
private theorem reluNetComputes_sum_range_tent (a : ℝ) (n : ℕ) :
    ReLUNetComputes ![1, 3 * n, 1]
      fun x : Fin 1 → ℝ => ∑ k ∈ Finset.range n, tent (a * x 0 - k) := by
  induction n with
  | zero =>
    refine reluNetComputes_depth_two_iff.2
      ⟨Fin.elim0, Fin.elim0, Fin.elim0, 0, fun x => by simp⟩
  | succ n ih =>
    have hstep := reluNetComputes_add_depth_two ih (reluNetComputes_tent_comp_affine a (-(n : ℝ)))
    have hfun : (fun x : Fin 1 → ℝ =>
        (∑ k ∈ Finset.range n, tent (a * x 0 - k)) + tent (a * x 0 + -(n : ℝ))) =
        fun x : Fin 1 → ℝ => ∑ k ∈ Finset.range (n + 1), tent (a * x 0 - k) := by
      funext x
      rw [Finset.sum_range_succ, sub_eq_add_neg]
    rw [hfun] at hstep
    refine reluNetComputes_iff_reluNetRealizes.2
      ((reluNetComputes_iff_reluNetRealizes.1 hstep).congr_widths rfl fun i => ?_)
    fin_cases i <;> simp [Nat.mul_succ]

/-- Every positive iterate `tent^[m + 1]` is computed by a one-hidden-layer (depth-`2`) ReLU
network with `3 * 2 ^ m` hidden units, matching the exponential width required when depth is fixed
at `2`. -/
theorem reluNetComputes_depth_two_tent_iterate (m : ℕ) :
    ReLUNetComputes ![1, 3 * 2 ^ m, 1] fun x : Fin 1 → ℝ => tent^[m + 1] (x 0) := by
  have hfun : (fun x : Fin 1 → ℝ => ∑ k ∈ Finset.range (2 ^ m), tent ((2 : ℝ) ^ m * x 0 - k)) =
      fun x : Fin 1 → ℝ => tent^[m + 1] (x 0) :=
    funext fun x => (tent_iterate_succ_eq_sum_tent m (x 0)).symm
  simpa only [hfun] using reluNetComputes_sum_range_tent ((2 : ℝ) ^ m) (2 ^ m)

/-! ### Worked checks and sharpness examples -/

/-- Check (`m = 0`, `s = ∅`): the counting lower bound equals `0` and is attained by `g = id`. -/
example : ((2 : ℝ) ^ 0 - 1 - 2 * (∅ : Finset ℝ).card) / 2 ^ (0 + 3) =
    ∫ x in (0 : ℝ)..1, |tent^[0] x - x| := by
  simp

/-- Check (`m = 2`, `s = ∅`): every affine function stays at `L¹([0, 1])` distance at least `1 / 32`
(and in fact `3 / 32`) from `tent^[2]`. -/
example (c e : ℝ) : (3 : ℝ) / 32 ≤ ∫ x in (0 : ℝ)..1, |tent^[2] x - (c * x + e)| := by
  have h := two_pow_sub_div_le_integral_abs_tent_iterate_sub (m := 2) (AffineOffFinset.affine c e ∅)
  norm_num at h
  exact h

/-- Check (`L = 0`, `L' = 0`): the depth-`0` network realizes the identity `x ↦ x`, and
`one_div_32_le_integral_abs_tent_iterate_sub` yields `1 / 32 ≤ ∫₀¹ |tent^[2] x - x| dx`. -/
example : (1 : ℝ) / 32 ≤ ∫ x in (0 : ℝ)..1, |tent^[2] x - x| := by
  have hid : ReLUNetComputes (![1] : Fin 1 → ℕ) fun x : Fin 1 → ℝ => x 0 := by
    refine reluNetComputes_iff_reluNetRealizes.2 (reluNetRealizes_depth_zero_iff.2 ⟨rfl, rfl, ?_⟩)
    intro x
    funext i
    obtain rfl := Subsingleton.elim i 0
    rfl
  simpa using one_div_32_le_integral_abs_tent_iterate_sub (L := 0) (L' := 0) le_rfl (by simp) hid

/-- Check (`L = 2`, `L' = 2`): a network with one hidden layer of `4` units (`≤ 2 ^ 2`) stays at
`L¹([0, 1])` distance at least `55 / 512` (hence at least `23 / 512` and `1 / 32`) from
`tent^[6]`. -/
example {g : ℝ → ℝ} (hg : ReLUNetComputes ![1, 4, 1] fun x : Fin 1 → ℝ => g (x 0)) :
    (55 : ℝ) / 512 ≤ ∫ x in (0 : ℝ)..1, |tent^[6] x - g x| := by
  have hhid : hiddenLayers 2 = {1} := by
    ext i
    fin_cases i <;> simp
  have h := integral_abs_tent_iterate_sub_ge_of_reluNetComputes (m := 6) hg
  rw [hhid] at h
  norm_num at h
  exact h

/-- Check (`L = 2`, `L' = 2`): applying `one_div_32_le_integral_abs_tent_iterate_sub` directly to a
depth-`2` network with `4` hidden units. -/
example {g : ℝ → ℝ} (hg : ReLUNetComputes ![1, 4, 1] fun x : Fin 1 → ℝ => g (x 0)) :
    (1 : ℝ) / 32 ≤ ∫ x in (0 : ℝ)..1, |tent^[6] x - g x| := by
  have hhid : hiddenLayers 2 = {1} := by
    ext i
    fin_cases i <;> simp
  have hd : ∑ i ∈ hiddenLayers 2, (![1, 4, 1] : Fin 3 → ℕ) i ≤ 2 ^ 2 := by
    rw [hhid]
    simp
  simpa using one_div_32_le_integral_abs_tent_iterate_sub (L := 2) (L' := 2) le_rfl hd hg

/-- Sharpness of `hs : AffineOffFinset g s` in `integral_abs_tent_iterate_sub_ge`: at `m = 2`,
`s = ∅`, and `g = tent^[2]`, the `AffineOffFinset` hypothesis fails and the `L¹([0, 1])` distance
is `0 < 1 / 32`. -/
example : ¬ AffineOffFinset tent^[2] ∅ ∧
    ∫ x in (0 : ℝ)..1, |tent^[2] x - tent^[2] x| <
      ((2 : ℝ) ^ (2 - 1) - 1 - 2 * (∅ : Finset ℝ).card) / 2 ^ (2 + 3) := by
  refine ⟨fun h => ?_, by norm_num⟩
  have hcard := le_card_of_affineOffFinset_tent_iterate (m := 2) two_ne_zero h
  norm_num at hcard

/-- Sharpness of the depth bound `hL' : L' ≤ L` in `one_div_32_le_integral_abs_tent_iterate_sub`:
at `L = 8`, the deep width-`3` network of depth `L' = 67 > 8` computing `tent^[66]` uses only
`3 * 66 = 198 ≤ 2 ^ 8` hidden units in total yet achieves `L¹([0, 1])` error `0 < 1 / 32`. -/
example : ∃ (L' : ℕ) (d : Fin (L' + 1) → ℕ) (g : ℝ → ℝ),
    ∑ i ∈ hiddenLayers L', d i ≤ 2 ^ 8 ∧
    ReLUNetComputes d (fun x : Fin 1 → ℝ => g (x 0)) ∧
    ∫ x in (0 : ℝ)..1, |tent^[8 ^ 2 + 2] x - g x| < (1 : ℝ) / 32 := by
  refine ⟨67, fun i => if i = 0 ∨ i = Fin.last 67 then 1 else 3, tent^[66], ?_,
    reluNetComputes_tent_iterate 66, by norm_num⟩
  rw [sum_hiddenLayers_tent_iterate 66]
  norm_num

/-- Sharpness of the hidden-unit budget `hd : ∑ i ∈ hiddenLayers L', d i ≤ 2 ^ L` in
`one_div_32_le_integral_abs_tent_iterate_sub`: at `L = 2`, `L' = 2 ≤ 2`, a depth-`2` network with
`96` hidden units computes `tent^[6]` exactly, achieving `L¹([0, 1])` error `0 < 1 / 32`. -/
example : ∃ (d : Fin (2 + 1) → ℕ) (g : ℝ → ℝ),
    ReLUNetComputes d (fun x : Fin 1 → ℝ => g (x 0)) ∧
    ∫ x in (0 : ℝ)..1, |tent^[2 ^ 2 + 2] x - g x| < (1 : ℝ) / 32 :=
  ⟨![1, 96, 1], tent^[6], reluNetComputes_depth_two_tent_iterate 5, by norm_num⟩

/-- Sharpness of `hg : ReLUNetComputes d ...` in `one_div_32_le_integral_abs_tent_iterate_sub`:
at `L = 0`, `L' = 0`, `d = ![1]`, both `L' ≤ L` and `∑ i ∈ hiddenLayers 0, d i ≤ 2 ^ 0` hold, yet
`g = tent^[2]` (which is not computed at depth `0`) has `L¹([0, 1])` error `0 < 1 / 32`. -/
example : (0 : ℕ) ≤ 0 ∧ ∑ i ∈ hiddenLayers 0, (![1] : Fin 1 → ℕ) i ≤ 2 ^ 0 ∧
    ∫ x in (0 : ℝ)..1, |tent^[0 ^ 2 + 2] x - tent^[2] x| < (1 : ℝ) / 32 := by
  refine ⟨le_rfl, by simp, by norm_num⟩

end TauCeti
