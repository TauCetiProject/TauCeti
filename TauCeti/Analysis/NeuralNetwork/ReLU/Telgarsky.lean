/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.NeuralNetwork.ReLU.Tent
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.Analysis.NeuralNetwork.ReLU.AffinePieces
import TauCeti.Analysis.NeuralNetwork.ReLU.OneHiddenLayer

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
  integrable on every interval `[a, b]` with respect to every locally finite measure on `ℝ` (with
  no continuity assumption).
* `TauCeti.two_pow_sub_div_le_integral_abs_tent_iterate_sub`: sharper dyadic lower bound
  `(2 ^ m - 1 - 2 * s.card) / 2 ^ (m + 3) ≤ ∫ x in 0..1, |tent^[m] x - g x|`.
* `TauCeti.integral_abs_tent_iterate_sub_ge`: the counting lower bound
  `(2 ^ (m - 1) - 1 - 2 * s.card) / 2 ^ (m + 3) ≤ ∫ x in 0..1, |tent^[m] x - g x|`.
* `TauCeti.prod_add_one_hiddenLayers_le_pow`, `TauCeti.prod_add_one_hiddenLayers_le_two_pow`:
  upper bounds on `∏ i ∈ hiddenLayers L', (d i + 1)` from the total hidden-unit count.
* `TauCeti.le_integral_abs_tent_iterate_sub_of_reluNetComputes`: explicit `L¹([0, 1])` separation
  between `tent^[m]` and any univariate ReLU network of given widths `d`.
* `TauCeti.one_div_32_le_integral_abs_tent_iterate_sub`: Telgarsky's depth separation,
  `1 / 32 ≤ ∫ x in 0..1, |tent^[L ^ 2 + 2] x - g x|` for depth `L' ≤ L` and at most `2 ^ L`
  hidden units.
* `TauCeti.sum_hiddenLayers_tent_iterate`, `TauCeti.reluNetComputes_depth_two_tent_iterate`: exact
  hidden-unit count `3 * m` of the deep network and a depth-`2` realization of `tent^[m]` using
  `2 ^ m + 2` hidden units.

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

/-- A function agreeing on `(a, b)` with a continuous function is interval integrable on `[a, b]`
for every locally finite measure, regardless of its values at the endpoints `a` and `b`. -/
private theorem intervalIntegrable_of_eqOn_Ioo {g f : ℝ → ℝ} {μ : Measure ℝ}
    [IsLocallyFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hfg : EqOn g f (Ioo a b)) : IntervalIntegrable g μ a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hIoo : IntegrableOn g (Ioo a b) μ :=
    (hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun x hx => (hfg hx).symm) measurableSet_Ioo
  have hb : IntegrableOn g {b} μ := by
    rw [integrableOn_singleton_iff]
    exact Or.inr isCompact_singleton.measure_lt_top
  exact (hIoo.union hb).mono_set fun x hx =>
    hx.2.lt_or_eq.imp (fun hlt => ⟨hx.1, hlt⟩) id

/-- Every function that is affine off a finite set is interval integrable on every interval
`[a, b]` with respect to every locally finite measure on `ℝ`. Continuity at the breakpoints is not
required, since singletons have finite measure under a locally finite measure. -/
theorem AffineOffFinset.intervalIntegrable {g : ℝ → ℝ} {s : Finset ℝ}
    (hg : AffineOffFinset g s) {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] (a b : ℝ) :
    IntervalIntegrable g μ a b := by
  have aux : ∀ (t : Finset ℝ) {a b : ℝ}, a ≤ b →
      (∀ z ∈ s, z ∈ Ioo a b → z ∈ t) → IntervalIntegrable g μ a b := by
    intro t
    induction t using Finset.induction_on_min with
    | empty =>
      intro a b hab hsub
      obtain ⟨c, e, hce⟩ := hg.exists_eq_mul_add fun z hz hzab =>
        Finset.notMem_empty z (hsub z hz hzab)
      exact intervalIntegrable_of_eqOn_Ioo hab (by fun_prop) fun x hx => hce x hx
    | insert z t hzt ih =>
      intro a b hab hsub
      by_cases hz : z ∈ Ioo a b
      · obtain ⟨c, e, hce⟩ := hg.exists_eq_mul_add fun w hw hwaz => by
          have hwab : w ∈ Ioo a b := ⟨hwaz.1, hwaz.2.trans hz.2⟩
          rcases Finset.mem_insert.1 (hsub w hw hwab) with rfl | hwt
          · exact lt_irrefl _ hwaz.2
          · exact (hwaz.2.trans (hzt w hwt)).false
        have hleft : IntervalIntegrable g μ a z :=
          intervalIntegrable_of_eqOn_Ioo hz.1.le (by fun_prop) fun x hx => hce x hx
        have hright : IntervalIntegrable g μ z b := ih hz.2.le fun w hw hwzb => by
          have hwab : w ∈ Ioo a b := ⟨hz.1.trans hwzb.1, hwzb.2⟩
          rcases Finset.mem_insert.1 (hsub w hw hwab) with rfl | hwt
          · exact (lt_irrefl _ hwzb.1).elim
          · exact hwt
        exact hleft.trans hright
      · exact ih hab fun w hw hwab =>
          (Finset.mem_insert.1 (hsub w hw hwab)).resolve_left fun h => hz (h ▸ hwab)
  rcases le_total a b with hab | hba
  · exact aux s hab fun _ hz _ => hz
  · exact (aux s hba fun _ hz _ => hz).symm

/-- For `g` affine off `s`, the integrand `x ↦ |tent^[m] x - g x|` is interval integrable on every
interval for every locally finite measure on `ℝ`. -/
private theorem AffineOffFinset.intervalIntegrable_abs_tent_iterate_sub {m : ℕ} {g : ℝ → ℝ}
    {s : Finset ℝ} (hg : AffineOffFinset g s) {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (a b : ℝ) : IntervalIntegrable (fun x => |tent^[m] x - g x|) μ a b :=
  (((continuous_tent_iterate m).intervalIntegrable a b).sub (hg.intervalIntegrable a b)).abs

/-! ### Dyadic oscillation integrals and counting lower bound -/

/-- The integral of an affine function on `[a, b]` equals the length times the midpoint value. -/
private theorem integral_affine (c e a b : ℝ) :
    ∫ x in a..b, (c * x + e) = (b - a) * (c * (a + b) / 2 + e) := by
  rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ => c * x).intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

/-- The integral of `|tent^[m] x - 1 / 2|` over the left half of the `k`-th dyadic interval
`[k / 2 ^ m, (k + 1) / 2 ^ m]` equals `1 / 2 ^ (m + 3)`. -/
private theorem integral_left_half_dyadic (m k : ℕ) :
    ∫ x in (k : ℝ) / 2 ^ m..((k : ℝ) + 1 / 2) / 2 ^ m,
      (-(2 : ℝ) ^ m * x + ((k : ℝ) + 1 / 2)) = (1 : ℝ) / 2 ^ (m + 3) := by
  rw [integral_affine]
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
  rw [integral_affine]
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [pow_add]
  norm_num
  field_simp
  ring

/-- On the `k`-th dyadic interval, if `y` lies on the opposite side of `1 / 2` from the left half
of `tent^[m]`, then `|tent^[m] x - y|` dominates the linear profile `k + 1 / 2 - 2 ^ m * x`. -/
private theorem le_abs_tent_iterate_sub_left_half {m k : ℕ} (hk : k < 2 ^ m) {x y : ℝ}
    (hx : x ∈ Icc ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m))
    (hside : (Even k ∧ 1 / 2 ≤ y) ∨ (¬ Even k ∧ y ≤ 1 / 2)) :
    -(2 : ℝ) ^ m * x + ((k : ℝ) + 1 / 2) ≤ |tent^[m] x - y| := by
  have htent := tent_iterate_of_mem_Icc hk hx
  rcases hside with ⟨he, hy⟩ | ⟨ho, hy⟩
  · rw [ite_eq_left he] at htent
    have h1 : -(2 : ℝ) ^ m * x + ((k : ℝ) + 1 / 2) ≤ y - tent^[m] x := by linarith
    exact h1.trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · rw [ite_eq_right ho] at htent
    have h1 : -(2 : ℝ) ^ m * x + ((k : ℝ) + 1 / 2) ≤ tent^[m] x - y := by linarith
    exact h1.trans (le_abs_self _)

/-- On the `k`-th dyadic interval, if `y` lies on the opposite side of `1 / 2` from the right half
of `tent^[m]`, then `|tent^[m] x - y|` dominates the linear profile `2 ^ m * x - k - 1 / 2`. -/
private theorem le_abs_tent_iterate_sub_right_half {m k : ℕ} (hk : k < 2 ^ m) {x y : ℝ}
    (hx : x ∈ Icc ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m))
    (hside : (Even k ∧ y ≤ 1 / 2) ∨ (¬ Even k ∧ 1 / 2 ≤ y)) :
    (2 : ℝ) ^ m * x + (-(k : ℝ) - 1 / 2) ≤ |tent^[m] x - y| := by
  have htent := tent_iterate_of_mem_Icc hk hx
  rcases hside with ⟨he, hy⟩ | ⟨ho, hy⟩
  · rw [ite_eq_left he] at htent
    have h1 : (2 : ℝ) ^ m * x + (-(k : ℝ) - 1 / 2) ≤ tent^[m] x - y := by linarith
    exact h1.trans (le_abs_self _)
  · rw [ite_eq_right ho] at htent
    have h1 : (2 : ℝ) ^ m * x + (-(k : ℝ) - 1 / 2) ≤ y - tent^[m] x := by linarith
    exact h1.trans (by rw [abs_sub_comm]; exact le_abs_self _)

/-- Monotonicity of a nonnegative integral when restricted to a subinterval `[c, d] ⊆ [a, b]` on
whose open interior `f ≤ h`. -/
private theorem le_integral_of_le_on_subinterval {a b c d : ℝ} {f h : ℝ → ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hh : IntervalIntegrable h volume a b)
    (hnonneg : 0 ≤ᵐ[volume.restrict (Ioc a b)] h) (hle : ∀ x ∈ Ioo c d, f x ≤ h x) :
    ∫ x in c..d, f x ≤ ∫ x in a..b, h x := by
  by_cases hf : IntervalIntegrable f volume c d
  · have hsub : uIcc c d ⊆ uIcc a b := by
      rw [uIcc_of_le hcd, uIcc_of_le (hac.trans (hcd.trans hdb))]
      exact Icc_subset_Icc hac hdb
    calc ∫ x in c..d, f x
        ≤ ∫ x in c..d, h x :=
          intervalIntegral.integral_mono_on_of_le_Ioo hcd hf (hh.mono_set hsub) hle
      _ ≤ ∫ x in a..b, h x :=
          intervalIntegral.integral_mono_interval hac hcd hdb hnonneg hh
  · rw [intervalIntegral.integral_undef hf,
      intervalIntegral.integral_of_le (hac.trans (hcd.trans hdb))]
    exact setIntegral_nonneg_of_ae_restrict hnonneg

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
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun x => |tent^[m] x - g x| :=
    Filter.Eventually.of_forall fun _ => abs_nonneg _
  have hL (h : ∀ x ∈ Ioo a mid, -(2 : ℝ) ^ m * x + ((k : ℝ) + 1 / 2) ≤ |tent^[m] x - g x|) :
      (1 : ℝ) / 2 ^ (m + 3) ≤ ∫ x in a..b, |tent^[m] x - g x| :=
    (integral_left_half_dyadic m k).symm.trans_le <|
      le_integral_of_le_on_subinterval le_rfl ham.le hmb.le hint hnn h
  have hR (h : ∀ x ∈ Ioo mid b, (2 : ℝ) ^ m * x + (-(k : ℝ) - 1 / 2) ≤ |tent^[m] x - g x|) :
      (1 : ℝ) / 2 ^ (m + 3) ≤ ∫ x in a..b, |tent^[m] x - g x| :=
    (integral_right_half_dyadic m k).symm.trans_le <|
      le_integral_of_le_on_subinterval ham.le hmb.le le_rfl hint hnn h
  by_cases he : Even k
  · rcases hside with hge | hle
    · exact hL fun x hx => le_abs_tent_iterate_sub_left_half hk
        ⟨hx.1.le, (hx.2.trans hmb).le⟩ (Or.inl ⟨he, hge x ⟨hx.1, hx.2.trans hmb⟩⟩)
    · exact hR fun x hx => le_abs_tent_iterate_sub_right_half hk
        ⟨(ham.trans hx.1).le, hx.2.le⟩ (Or.inl ⟨he, hle x ⟨ham.trans hx.1, hx.2⟩⟩)
  · rcases hside with hge | hle
    · exact hR fun x hx => le_abs_tent_iterate_sub_right_half hk
        ⟨(ham.trans hx.1).le, hx.2.le⟩ (Or.inr ⟨he, hge x ⟨ham.trans hx.1, hx.2⟩⟩)
    · exact hL fun x hx => le_abs_tent_iterate_sub_left_half hk
        ⟨hx.1.le, (hx.2.trans hmb).le⟩ (Or.inr ⟨he, hle x ⟨hx.1, hx.2.trans hmb⟩⟩)

/-- Because the `2 ^ m` open dyadic intervals `(k / 2 ^ m, (k + 1) / 2 ^ m)` are pairwise
disjoint, a finite set `B` can meet at most `B.card` of them. -/
private theorem card_filter_exists_mem_Ioo_dyadic_le (m : ℕ) (B : Finset ℝ) :
    ((Finset.range (2 ^ m)).filter fun k : ℕ =>
      ∃ z ∈ B, z ∈ Ioo ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m)).card ≤ B.card := by
  have hmono : Monotone fun k : ℕ => (k : ℝ) / 2 ^ m := fun a b hab => by dsimp only; gcongr
  have hdisj := hmono.pairwise_disjoint_on_Ioo_succ
  refine Finset.card_le_card_of_forall_subsingleton
    (fun (k : ℕ) (z : ℝ) => z ∈ Ioo ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m))
    (fun k hk => (Finset.mem_filter.1 hk).2) fun z _ k₁ hk₁ k₂ hk₂ => ?_
  by_contra hne
  exact Set.disjoint_left.1 (hdisj hne)
    (by simpa [Order.succ_eq_add_one] using hk₁.2)
    (by simpa [Order.succ_eq_add_one] using hk₂.2)

/-- Splitting the integral over `[0, 1]` into the `2 ^ m` dyadic subintervals of length
`2 ^ (-m)`. -/
private theorem sum_integral_dyadic_eq (m : ℕ) {f : ℝ → ℝ}
    (hf : ∀ k : ℕ, k < 2 ^ m →
      IntervalIntegrable f volume ((k : ℝ) / 2 ^ m) (((k + 1 : ℕ) : ℝ) / 2 ^ m)) :
    ∑ k ∈ Finset.range (2 ^ m),
        ∫ x in (k : ℝ) / 2 ^ m..((k + 1 : ℕ) : ℝ) / 2 ^ m, f x =
      ∫ x in (0 : ℝ)..1, f x := by
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  simpa [div_self h2] using intervalIntegral.sum_integral_adjacent_intervals
    (f := f) (a := fun k : ℕ => (k : ℝ) / 2 ^ m) (n := 2 ^ m) hf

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
        hgood_le.trans (hsub_le.trans (sum_integral_dyadic_eq m fun _ _ =>
          hs.intervalIntegrable_abs_tent_iterate_sub _ _).le)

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

/-- If the hidden layers of a network of depth `L` contain at most `W` units in total, then the
piece bound `∏ i ∈ hiddenLayers L, (d i + 1)` is at most `(W + 1) ^ (L - 1)`. -/
theorem prod_add_one_hiddenLayers_le_pow {L W : ℕ} {d : Fin (L + 1) → ℕ}
    (hd : ∑ i ∈ hiddenLayers L, d i ≤ W) :
    ∏ i ∈ hiddenLayers L, (d i + 1) ≤ (W + 1) ^ (L - 1) := by
  rw [← card_hiddenLayers L]
  exact Finset.prod_le_pow_card _ _ (W + 1) fun i hi =>
    Nat.add_le_add_right ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi).trans hd) 1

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
distance at least `(2 ^ m + 1 - 2 * ∏ i ∈ hiddenLayers L, (d i + 1)) / 2 ^ (m + 3)` from
`tent^[m]`. -/
theorem le_integral_abs_tent_iterate_sub_of_reluNetComputes {m L : ℕ}
    {d : Fin (L + 1) → ℕ} {g : ℝ → ℝ}
    (hg : ReLUNetComputes d (fun x : Fin 1 → ℝ => g (x 0))) :
    ((2 : ℝ) ^ m + 1 - 2 * ((∏ i ∈ hiddenLayers L, (d i + 1) : ℕ) : ℝ)) / 2 ^ (m + 3) ≤
      ∫ x in (0 : ℝ)..1, |tent^[m] x - g x| := by
  obtain ⟨s, hs, hcard⟩ := exists_affineOffFinset_card_lt_prod hg
  refine le_trans ?_ (two_pow_sub_div_le_integral_abs_tent_iterate_sub hs)
  have hle : (s.card : ℝ) + 1 ≤ ((∏ i ∈ hiddenLayers L, (d i + 1) : ℕ) : ℝ) := by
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
  refine le_trans ?_ (le_integral_abs_tent_iterate_sub_of_reluNetComputes (m := L ^ 2 + 2) hg)
  have hprod : ((∏ i ∈ hiddenLayers L', (d i + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (L ^ 2) := by
    exact_mod_cast (prod_add_one_hiddenLayers_le_two_pow hL' hd).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ 1))
  have hnum : (2 : ℝ) ^ (L ^ 2 + 2) = 4 * (2 : ℝ) ^ (L ^ 2) := by
    rw [pow_add]
    norm_num
    ring
  have hden : (2 : ℝ) ^ (L ^ 2 + 2 + 3) = 32 * (2 : ℝ) ^ (L ^ 2) := by
    rw [show L ^ 2 + 2 + 3 = L ^ 2 + 5 by omega, pow_add]
    norm_num
    ring
  rw [hnum, hden, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 32) (by positivity)]
  have h2 : (0 : ℝ) < 2 ^ (L ^ 2) := by positivity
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

/-- Every iterate `tent^[m]` is computed by a one-hidden-layer (depth-`2`) ReLU network with
`2 ^ m + 2` hidden units, obtained directly from `TauCeti.reluNetComputes_of_affineOffFinset` on
the `2 ^ m + 1` dyadic breakpoints of `tent^[m]`. -/
theorem reluNetComputes_depth_two_tent_iterate (m : ℕ) :
    ReLUNetComputes ![1, 2 ^ m + 2, 1] fun x : Fin 1 → ℝ => tent^[m] (x 0) := by
  have hinj : Function.Injective fun k : ℕ => (k : ℝ) / 2 ^ m :=
    fun a b h => Nat.cast_injective ((div_left_inj₀ (by positivity)).1 h)
  have hcard : ((Finset.range (2 ^ m + 1)).image fun k : ℕ => (k : ℝ) / 2 ^ m).card =
      2 ^ m + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  simpa only [hcard] using reluNetComputes_of_affineOffFinset
    (continuous_tent_iterate m) (affineOffFinset_tent_iterate m) (by simp)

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
`L¹([0, 1])` distance at least `55 / 512` (hence at least `1 / 32`) from `tent^[6]`. -/
example {g : ℝ → ℝ} (hg : ReLUNetComputes ![1, 4, 1] fun x : Fin 1 → ℝ => g (x 0)) :
    (55 : ℝ) / 512 ≤ ∫ x in (0 : ℝ)..1, |tent^[6] x - g x| := by
  have hhid : hiddenLayers 2 = {1} := by
    ext i
    fin_cases i <;> simp
  have h := le_integral_abs_tent_iterate_sub_of_reluNetComputes (m := 6) hg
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
`66` hidden units computes `tent^[6]` exactly, achieving `L¹([0, 1])` error `0 < 1 / 32`. -/
example : ∃ (d : Fin (2 + 1) → ℕ) (g : ℝ → ℝ),
    ReLUNetComputes d (fun x : Fin 1 → ℝ => g (x 0)) ∧
    ∫ x in (0 : ℝ)..1, |tent^[2 ^ 2 + 2] x - g x| < (1 : ℝ) / 32 :=
  ⟨![1, 66, 1], tent^[6], reluNetComputes_depth_two_tent_iterate 6, by norm_num⟩

/-- Sharpness of `hg : ReLUNetComputes d ...` in `one_div_32_le_integral_abs_tent_iterate_sub`:
at `L = 0`, `L' = 0`, `d = ![1]`, both `L' ≤ L` and `∑ i ∈ hiddenLayers 0, d i ≤ 2 ^ 0` hold, yet
`g = tent^[2]` (which is not computed at depth `0`) has `L¹([0, 1])` error `0 < 1 / 32`. -/
example : (0 : ℕ) ≤ 0 ∧ ∑ i ∈ hiddenLayers 0, (![1] : Fin 1 → ℕ) i ≤ 2 ^ 0 ∧
    ∫ x in (0 : ℝ)..1, |tent^[0 ^ 2 + 2] x - tent^[2] x| < (1 : ℝ) / 32 := by
  refine ⟨le_rfl, by simp, by norm_num⟩

end TauCeti
