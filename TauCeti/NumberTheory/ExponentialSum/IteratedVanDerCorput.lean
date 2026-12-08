/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.FiniteDifference.Basic
public import TauCeti.NumberTheory.ExponentialSum.VanDerCorput
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.Fin.Tuple.Finset

/-!
# The iterated van der Corput inequality

Let `X` be real, `f : ℝ → ℝ`, and let `H₀, …, H_{d-1} ≥ 1` be integers with
`H₀ + ⋯ + H_{d-1} ≤ Y`. For a tuple of lags `a = (a₀, …, a_{d-1})` with `1 ≤ a_r < H_r` let
`f_a = Δ_{a₀} ⋯ Δ_{a_{d-1}} f` be the iterated forward difference
(`TauCeti.fwdDiffList`, so `f_a x = f (x + a₀) - f x` for `d = 1`), and let

  `T = (Y H₀ ⋯ H_{d-1})⁻¹ ∑_a ‖∑_{X < n ≤ X + Y - (a₀ + ⋯ + a_{d-1})} e(f_a(n))‖`.

Arias de Reyna's iterated van der Corput inequality bounds the normalised exponential sum,
with no hypothesis on the derivatives of `f`:

  `‖∑_{X < n ≤ X + Y} e(f(n))‖ / Y ≤`
    `B max(H₀^{-1/2}, H₁^{-1/4}, …, H_{d-1}^{-1/2^d}, B^{-1/2^d} T^{1/2^d})`

with `B = 2 + 2√2`. For `d = 0` the right side is `T`, which equals the left side.

## Main results

* `TauCeti.norm_intervalExpSum_div_le_fwdDiffList`: the iterated van der Corput inequality.

## Implementation notes

The induction on `d` applies the normalised van der Corput inequality
(`TauCeti.norm_intervalExpSum_div_sq_le`) with the first lag range `H₀`, and then the
inequality for `d` to each difference `Δ_{a₀} f` over the shorter interval of length `Y - a₀`.
The maximum on the right does not average well over `a₀`, so the induction carries the
nested bound `√(4 / H₀ + 4 √(4 / H₁ + ⋯ √(4 / H_{d-1} + 4 T)))` instead. It is concave and
monotone in `T`, so Jensen's inequality moves the average over `a₀` inside it. Only at the end
is it compared with the maximum, one layer at a time, through the inequality
`4 u + 4 t ≤ max(B² u, B t)` for real `u` and `t`, which holds because `(B² - 4)(B - 4) = 16`.

## References

* J. Arias de Reyna, *Explicit van der Corput's d-th derivative estimate*, arXiv:2407.02094
  (2024), Theorem 7.
-/

public section

open Finset

namespace TauCeti

/-- `4 u + 4 t ≤ max(B² u, B t)` with `B = 2 + 2√2`. If `4 u ≤ (B - 4) t` the right term
dominates; otherwise the left one does, because `(B² - 4)(B - 4) = 16`. -/
private theorem four_mul_add_four_mul_le_max (u t : ℝ) :
    4 * u + 4 * t ≤ max ((2 + 2 * √2) ^ 2 * u) ((2 + 2 * √2) * t) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hu2 : √2 ^ 2 * u = 2 * u := by rw [h2]
  have ht2 : √2 ^ 2 * t = 2 * t := by rw [h2]
  by_cases h : 4 * u ≤ (2 * √2 - 2) * t
  · exact le_max_of_le_right (by nlinarith)
  · refine le_max_of_le_left ?_
    push Not at h
    -- multiply `(2√2 - 2) t < 4 u` by `√2 + 1`, using `(2√2 - 2)(√2 + 1) = 2`
    nlinarith [mul_lt_mul_of_pos_right h (by linarith : (0 : ℝ) < √2 + 1)]

/-- The nested bound `√(4 / H₀ + 4 √(4 / H₁ + ⋯ √(4 / H_{d-1} + 4 T)))` carried through the
induction. -/
private noncomputable def nestBound : (d : ℕ) → (Fin d → ℕ) → ℝ → ℝ
  | 0, _, T => T
  | d + 1, H, T => √(4 / H 0 + 4 * nestBound d (Fin.tail H) T)

/-- The nested bound is concave, monotone and nonnegative on `[0, ∞)`. -/
private theorem nestBound_props (d : ℕ) (H : Fin d → ℕ) :
    ConcaveOn ℝ (Set.Ici 0) (nestBound d H) ∧ MonotoneOn (nestBound d H) (Set.Ici 0) ∧
      ∀ T, 0 ≤ T → 0 ≤ nestBound d H T := by
  induction d with
  | zero => exact ⟨concaveOn_id (convex_Ici 0), monotoneOn_id, fun T hT ↦ hT⟩
  | succ d ih =>
    obtain ⟨hc, hm, hn⟩ := ih (Fin.tail H)
    have hc0 : (0 : ℝ) ≤ 4 / H 0 := by positivity
    refine ⟨⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩, fun x hx y hy hxy ↦ ?_,
      fun T _ ↦ Real.sqrt_nonneg _⟩
    · simp only [nestBound, smul_eq_mul]
      have hx' : 4 / (H 0 : ℝ) + 4 * nestBound d (Fin.tail H) x ∈ Set.Ici (0 : ℝ) :=
        Set.mem_Ici.mpr (by linarith [hn x hx])
      have hy' : 4 / (H 0 : ℝ) + 4 * nestBound d (Fin.tail H) y ∈ Set.Ici (0 : ℝ) :=
        Set.mem_Ici.mpr (by linarith [hn y hy])
      have hφ := hc.2 hx hy ha hb hab
      simp only [smul_eq_mul] at hφ
      have hconst : a * (4 / (H 0 : ℝ)) + b * (4 / H 0) = 4 / H 0 := by
        rw [← add_mul, hab, one_mul]
      refine (Real.strictConcaveOn_sqrt.concaveOn.2 hx' hy' ha hb hab).trans
        (Real.sqrt_le_sqrt ?_)
      simp only [smul_eq_mul]
      nlinarith
    · simp only [nestBound]
      gcongr
      exact hm hx hy hxy

/-- Jensen's inequality for the nested bound, with weights of total mass at most `1`. -/
private theorem sum_mul_nestBound_le (d : ℕ) (H : Fin d → ℕ) {s : Finset ℕ} {w x : ℕ → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i ≤ 1) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, w i * nestBound d H (x i) ≤ nestBound d H (∑ i ∈ s, w i * x i) := by
  obtain ⟨hc, -, hn⟩ := nestBound_props d H
  -- the missing mass `1 - ∑ w` goes to the point `0`, where the bound is nonnegative
  have h := hc.map_add_sum_le (t := s) (w := w) (p := x) (v := 1 - ∑ i ∈ s, w i) (q := 0) hw
    (by ring) hx (by linarith) Set.self_mem_Ici
  simp only [smul_eq_mul, mul_zero, zero_add] at h
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - ∑ i ∈ s, w i) (hn 0 le_rfl)]

/-- The normalised lag average `T = (Y H₀ ⋯ H_{d-1})⁻¹ ∑_a ‖S_{f_a}‖` of the iterated van der
Corput inequality. -/
private noncomputable def lagAverage (d : ℕ) (f : ℝ → ℝ) (X Y : ℝ) (H : Fin d → ℕ) : ℝ :=
  (Y * ∏ r, (H r : ℝ))⁻¹ * ∑ a ∈ Fintype.piFinset fun r ↦ Ico 1 (H r),
    ‖intervalExpSum (fwdDiffList (List.ofFn fun r ↦ (a r : ℝ)) f) (⌊X⌋ + 1)
      (X + Y - ∑ r, (a r : ℝ))‖

private theorem lagAverage_nonneg (d : ℕ) (f : ℝ → ℝ) (X : ℝ) {Y : ℝ} (hY : 0 ≤ Y)
    (H : Fin d → ℕ) : 0 ≤ lagAverage d f X Y H := by
  unfold lagAverage
  positivity

/-- The lag average for `d + 1` lags is the weighted average over the first lag `h` of the lag
averages for the remaining `d` lags of `Δ_h f`, over the interval of length `Y - h`. -/
private theorem lagAverage_succ (d : ℕ) (f : ℝ → ℝ) (X Y : ℝ) (H : Fin (d + 1) → ℕ)
    (hH : ∀ r, 1 ≤ H r) (hHY : (H 0 : ℝ) ≤ Y) :
    lagAverage (d + 1) f X Y H = ∑ h ∈ Ico 1 (H 0),
      (Y - h) / (H 0 * Y) * lagAverage d (fwdDiff (h : ℝ) f) X (Y - h) (Fin.tail H) := by
  have hsplit := Finset.filter_piFinset_eq_map_consEquiv (fun r ↦ Ico 1 (H r)) (fun _ ↦ True)
  simp only [Finset.filter_true] at hsplit
  unfold lagAverage
  rw [hsplit, sum_map, sum_product, Fin.prod_univ_succ, mul_sum]
  refine sum_congr rfl fun h hh ↦ ?_
  have hhH : (h : ℝ) < H 0 := by exact_mod_cast (mem_Ico.mp hh).2
  have hYh : 0 < Y - h := by linarith
  have hH0 : (0 : ℝ) < H 0 := by exact_mod_cast hH 0
  have hP : (0 : ℝ) < ∏ r, (Fin.tail H r : ℝ) :=
    prod_pos fun r _ ↦ by exact_mod_cast hH r.succ
  -- the first difference `Δ_h` may be taken innermost, since differences commute
  have hswap : ∀ l : List ℝ, fwdDiffList ((h : ℝ) :: l) f = fwdDiffList l (fwdDiff (h : ℝ) f) :=
    fun l ↦ by
      rw [← fwdDiffList_eq_of_perm (List.perm_append_singleton _ l), fwdDiffList_append,
        fwdDiffList_cons, fwdDiffList_nil]
  have hend : ∀ s : ℝ, X + Y - (h + s) = X + (Y - h) - s := fun s ↦ by ring
  simp only [Equiv.toEmbedding_apply, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.sum_univ_succ, hswap, hend]
  simp only [Fin.tail_def] at hP ⊢
  field_simp

/-- The weights `(Y - h) / (H Y)` of the lags `1 ≤ h < H` have total mass at most `1`: each is at
most `1 / H`, and there are `H - 1` of them. -/
private theorem sum_Ico_sub_div_mul_le_one {H : ℕ} {Y : ℝ} (hH : (0 : ℝ) < H) (hY : 0 < Y) :
    ∑ h ∈ Ico 1 H, (Y - h) / (H * Y) ≤ 1 := by
  refine (sum_le_sum fun (h : ℕ) _ ↦ (div_le_div_iff_of_pos_right (by positivity)).mpr
    (by linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)] : Y - h ≤ Y)).trans ?_
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, div_mul_cancel_right₀ hY.ne', ← div_eq_mul_inv,
    div_le_one hH]
  exact_mod_cast Nat.sub_le _ _

/-- **The induction.** The normalised exponential sum is at most the nested bound evaluated at
the lag average. -/
private theorem norm_intervalExpSum_div_le_nestBound (d : ℕ) :
    ∀ (f : ℝ → ℝ) (X Y : ℝ) (H : Fin d → ℕ), (∀ r, 1 ≤ H r) → ∑ r, (H r : ℝ) ≤ Y → 0 < Y →
      ‖intervalExpSum f (⌊X⌋ + 1) (X + Y)‖ / Y ≤ nestBound d H (lagAverage d f X Y H) := by
  induction d with
  | zero =>
    intro f X Y H _ _ _
    simp [nestBound, lagAverage, div_eq_inv_mul]
  | succ d ih =>
    intro f X Y H hH hHY hY
    set H' := Fin.tail H
    have hsum : ∑ r, (H r : ℝ) = H 0 + ∑ r, (H' r : ℝ) := Fin.sum_univ_succ _
    have hH' : 0 ≤ ∑ r, (H' r : ℝ) := by positivity
    have hH0 : (0 : ℝ) < H 0 := by exact_mod_cast hH 0
    have hH0Y : (H 0 : ℝ) ≤ Y := by linarith
    have hlt : ∀ h ∈ Ico 1 (H 0), (h : ℝ) < H 0 := fun h hh ↦ by exact_mod_cast (mem_Ico.mp hh).2
    set w : ℕ → ℝ := fun h ↦ (Y - h) / (H 0 * Y)
    set x : ℕ → ℝ := fun h ↦ lagAverage d (fwdDiff (h : ℝ) f) X (Y - h) H'
    -- the inequality for `d` lags, applied to each `Δ_h f` over `(X, X + Y - h]`
    have hstep : ∀ h ∈ Ico 1 (H 0),
        4 / (H 0 * Y) * ‖intervalExpSum (fun x ↦ f (x + h) - f x) (⌊X⌋ + 1) (X + Y - h)‖ ≤
          4 * (w h * nestBound d H' (x h)) := by
      intro h hh
      have hpos : 0 < Y - h := by linarith [hlt h hh]
      -- `fwdDiff h f` is by definition `fun x ↦ f (x + h) - f x`
      have hih : ‖intervalExpSum (fun x ↦ f (x + h) - f x) (⌊X⌋ + 1) (X + Y - h)‖ / (Y - h) ≤
          nestBound d H' (x h) := by
        rw [add_sub_assoc]
        exact ih (fwdDiff (h : ℝ) f) X (Y - h) H' (fun r ↦ hH r.succ)
          (by linarith [hlt h hh]) hpos
      calc 4 / (H 0 * Y) * ‖intervalExpSum (fun x ↦ f (x + h) - f x) (⌊X⌋ + 1) (X + Y - h)‖
          = 4 * (w h * (‖intervalExpSum (fun x ↦ f (x + h) - f x) (⌊X⌋ + 1) (X + Y - h)‖ /
              (Y - h))) := by
            simp only [w]
            field_simp
        _ ≤ 4 * (w h * nestBound d H' (x h)) := by gcongr
    -- Jensen's inequality for the concave nested bound, with total weight at most `1`
    have hw : ∀ h ∈ Ico 1 (H 0), 0 ≤ w h := fun h hh ↦
      div_nonneg (by linarith [hlt h hh]) (by positivity)
    have hjensen := sum_mul_nestBound_le d H' hw (sum_Ico_sub_div_mul_le_one hH0 hY)
      fun h hh ↦ lagAverage_nonneg d (fwdDiff (h : ℝ) f) X (Y := Y - h)
        (by linarith [hlt h hh]) H'
    rw [lagAverage_succ d f X Y H hH hH0Y]
    -- assemble `(‖S‖ / Y)² ≤ 4 / H₀ + 4 ∑_h w h φ(x h) ≤ 4 / H₀ + 4 φ(T)` and take square roots
    have hsq : (‖intervalExpSum f (⌊X⌋ + 1) (X + Y)‖ / Y) ^ 2 ≤
        4 / H 0 + 4 * ∑ h ∈ Ico 1 (H 0), w h * nestBound d H' (x h) := by
      refine (norm_intervalExpSum_div_sq_le f X Y (hH 0) hH0Y).trans ?_
      rw [mul_sum, mul_sum]
      exact add_le_add le_rfl (sum_le_sum hstep)
    rw [nestBound]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))

/-- The nested bound is at most `B max(α, B^{-1/2^d} T^{1/2^d})` whenever `α ≥ 0` dominates
every `H_r^{-1/2^{r+1}}`. -/
private theorem nestBound_le (d : ℕ) (H : Fin d → ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∀ {α : ℝ}, 0 ≤ α → (∀ r, (H r : ℝ) ^ (-1 / 2 ^ (r.val + 1) : ℝ) ≤ α) →
      nestBound d H T ≤
        (2 + 2 * √2) * max α ((2 + 2 * √2) ^ (-1 / 2 ^ d : ℝ) * T ^ (1 / 2 ^ d : ℝ)) := by
  have hB : 0 < 2 + 2 * √2 := by positivity
  -- squaring halves the depth of the root: `(y ^ (c / 2 ^ (k + 1))) ^ 2 = y ^ (c / 2 ^ k)`
  have hsq (y : ℝ) (hy : 0 ≤ y) (k : ℕ) (c : ℝ) :
      (y ^ (c / 2 ^ (k + 1)) : ℝ) ^ 2 = y ^ (c / 2 ^ k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    congr 1
    field_simp
    ring
  induction d with
  | zero =>
    intro α _ _
    simp only [nestBound, pow_zero, div_one, Real.rpow_neg_one, Real.rpow_one]
    calc T = (2 + 2 * √2) * ((2 + 2 * √2)⁻¹ * T) := by field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _
  | succ d ih =>
    intro α hα hαH
    set B := 2 + 2 * √2
    set H' := Fin.tail H
    have hα' : ∀ r : Fin d, (H' r : ℝ) ^ (-1 / 2 ^ (r.val + 1) : ℝ) ≤ α ^ 2 := fun r ↦ by
      rw [← hsq _ (by positivity)]
      have := hαH r.succ
      simp only [Fin.val_succ] at this
      gcongr
      exact this
    have hu : 1 / (H 0 : ℝ) ≤ α ^ 2 := by
      have hH0 : (0 : ℝ) ≤ H 0 := by positivity
      have h := hαH 0
      simp only [Fin.val_zero] at h
      have h2 := pow_le_pow_left₀ (by positivity) h 2
      rwa [hsq _ hH0 0, pow_zero, div_one, Real.rpow_neg_one, ← one_div] at h2
    have hih := ih H' (sq_nonneg α) hα'
    set s := B ^ (-1 / 2 ^ (d + 1) : ℝ) * T ^ (1 / 2 ^ (d + 1) : ℝ)
    have hs : 0 ≤ s := by positivity
    have hs2 : s ^ 2 = B ^ (-1 / 2 ^ d : ℝ) * T ^ (1 / 2 ^ d : ℝ) := by
      rw [mul_pow, hsq _ hB.le, hsq _ hT]
    have hmax : max α s ^ 2 = max (α ^ 2) (s ^ 2) := by
      rcases le_total α s with h | h
      · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ hα h 2)]
      · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hs h 2)]
    simp only [nestBound]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, hmax, hs2]
    have hkey := four_mul_add_four_mul_le_max (1 / (H 0 : ℝ)) (nestBound d H' T)
    rw [mul_one_div] at hkey
    refine hkey.trans (max_le ?_ ?_)
    · calc B ^ 2 * (1 / H 0) ≤ B ^ 2 * α ^ 2 := by gcongr
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · calc B * nestBound d H' T ≤ B * (B * max (α ^ 2) _) := by gcongr
        _ = _ := by ring

/-- **The iterated van der Corput inequality** (Arias de Reyna). Let `X` be real, `f : ℝ → ℝ`,
and `H₀, …, H_{d-1} ≥ 1` integers with `H₀ + ⋯ + H_{d-1} ≤ Y`. For lags `a` with
`1 ≤ a_r < H_r`, let `f_a = Δ_{a₀} ⋯ Δ_{a_{d-1}} f` be the iterated forward difference and
`T = (Y H₀ ⋯ H_{d-1})⁻¹ ∑_a ‖∑_{X < n ≤ X + Y - ∑ a_r} e(f_a(n))‖`. With `B = 2 + 2√2`,

  `‖∑_{X < n ≤ X + Y} e(f(n))‖ / Y ≤ B max(H₀^{-1/2}, …, H_{d-1}^{-1/2^d}, B^{-1/2^d} T^{1/2^d})`.

Here `H` is indexed by `Fin d`, so `H r` carries the exponent `-1/2^{r+1}`. -/
theorem norm_intervalExpSum_div_le_fwdDiffList (f : ℝ → ℝ) (X Y : ℝ) {d : ℕ} (H : Fin d → ℕ)
    (hH : ∀ r, 1 ≤ H r) (hHY : ∑ r, (H r : ℝ) ≤ Y) :
    ‖intervalExpSum f (⌊X⌋ + 1) (X + Y)‖ / Y ≤
      (2 + 2 * √2) * max (⨆ r, (H r : ℝ) ^ (-1 / 2 ^ (r.val + 1) : ℝ))
        ((2 + 2 * √2) ^ (-1 / 2 ^ d : ℝ) *
          ((Y * ∏ r, (H r : ℝ))⁻¹ * ∑ a ∈ Fintype.piFinset fun r ↦ Ico 1 (H r),
            ‖intervalExpSum (fwdDiffList (List.ofFn fun r ↦ (a r : ℝ)) f) (⌊X⌋ + 1)
              (X + Y - ∑ r, (a r : ℝ))‖) ^ (1 / 2 ^ d : ℝ)) := by
  have hY : 0 ≤ Y := (sum_nonneg fun r _ ↦ (H r).cast_nonneg).trans hHY
  have hα : 0 ≤ ⨆ r, (H r : ℝ) ^ (-1 / 2 ^ (r.val + 1) : ℝ) :=
    Real.iSup_nonneg fun r ↦ by positivity
  rcases hY.eq_or_lt with rfl | hY
  · rw [div_zero]
    exact mul_nonneg (by positivity) (hα.trans (le_max_left _ _))
  · exact (norm_intervalExpSum_div_le_nestBound d f X Y H hH hHY hY).trans
      (nestBound_le d H (lagAverage_nonneg d f X hY.le H) hα
        fun r ↦ le_ciSup (f := fun r : Fin d ↦ (H r : ℝ) ^ (-1 / 2 ^ (r.val + 1) : ℝ))
          (Finite.bddAbove_range _) r)

end TauCeti
