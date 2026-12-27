/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Burkholder.Envelope
import TauCeti.Algebra.Ring.Parity
import TauCeti.Analysis.Normed.Module.UMD.ScalarField
import TauCeti.Analysis.RCLike.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Normed.Module.UMD.MeanReflection
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Quasiconvex

/-!
# Common-sign splitting for UMD bounds on finite supremum spaces

The scalar staircase of Osękowski assigns a probability of reaching height `b` to each
coordinate. Moving two coordinates in opposite probability directions preserves the
sum of these probabilities. When the segments have the same slope this is a single
zigzag move of the vector, so a zigzag-concave function cannot increase at both ends.

Starting at the phase diagonal, this reduces a putative bound below `b` to a configuration
with at most two unfinished coordinates, necessarily on opposite slopes. One of them
must be on the final segment if the sum exceeds one. In particular, a sum above
`3 / 2` is impossible, giving the lower bound `2 + log (N / 6)`.
The scalar signs in this argument are shared by all coordinates.

## References

* A. Osękowski, *Sharp inequalities for martingales with values in ℓ∞ᴺ*,
  Electron. J. Probab. 18 (2013), paper 73, §4.2, steps 1–2 (scalar segments and
  hitting probabilities). The simultaneous same-slope move replaces the multisign
  splicing of §§4.3–4.4.
-/

public noncomputable section

open Finset Filter Real
open scoped ENNReal NNReal Topology

namespace TauCeti.UMD

variable {ι : Type*} {b δ : ℝ}

/- The segment with index `k` has slope `(-1)^k` and forward endpoint `tip δ k`
in the oriented input coordinate. Rank zero records a stopped coordinate. -/
private def tip (δ : ℝ) (k : ℕ) : ℝ := if k = 0 then 1 else δ

private def rate (δ : ℝ) (k : ℕ) : ℝ := ((1 - δ) / (1 + δ)) ^ k / 2

private def OnStep (b δ : ℝ) (r : ℕ) (x y w : ℝ) : Prop :=
  match r with
  | 0 => |x| = 1 ∧ (w = 0 ∨ (w = 1 ∧ y = b))
  | k + 1 => ∃ t : ℝ, -1 < t ∧ t < tip δ k ∧ x = (-1) ^ k * t ∧
      y = b - 1 - 2 * k * δ + t ∧ w = (1 + t) * rate δ k

private theorem rate_pos (hδ : 0 ≤ δ) (hd : δ < 1) (k : ℕ) : 0 < rate δ k := by
  unfold rate
  have := sub_pos.mpr hd
  positivity

private theorem OnStep.abs_le {r : ℕ} {x y w : ℝ} (h : OnStep b δ r x y w)
    (hd : δ < 1) : |x| ≤ 1 := by
  cases r with
  | zero => exact h.1.le
  | succ k =>
    obtain ⟨t, hl, hr, rfl, -, -⟩ := h
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    unfold tip at hr
    split at hr <;> exact _root_.abs_le.mpr ⟨hl.le, by linarith⟩

-- A forward endpoint is the same point on the next segment, with the same mass.
private theorem step_tip (hδ : 0 < δ) (hd : δ < 1) (k : ℕ) :
    OnStep b δ k ((-1) ^ k * tip δ k) (b - 1 - 2 * k * δ + tip δ k)
      ((1 + tip δ k) * rate δ k) := by
  cases k with
  | zero => norm_num [OnStep, tip, rate]
  | succ k =>
    refine ⟨-δ, by linarith, ?_, ?_, ?_, ?_⟩
    · unfold tip
      split <;> linarith
    · simp [tip, pow_succ]
    · simp only [tip, Nat.succ_ne_zero, ite_false, Nat.cast_succ]
      ring
    · simp only [tip, Nat.succ_ne_zero, ite_false, rate, pow_succ]
      field_simp
      ring

private theorem step_closed (hδ : 0 < δ) (hd : δ < 1) (k : ℕ) {t : ℝ}
    (hl : -1 ≤ t) (hr : t ≤ tip δ k) :
    ∃ r ≤ k + 1, OnStep b δ r ((-1) ^ k * t) (b - 1 - 2 * k * δ + t)
      ((1 + t) * rate δ k) ∧ (t = -1 ∨ t = tip δ k → r < k + 1) := by
  rcases hl.eq_or_lt with rfl | hl
  · exact ⟨0, by omega, by simp [OnStep], by omega⟩
  rcases hr.eq_or_lt with rfl | hr
  · exact ⟨k, by omega, step_tip hδ hd k, by omega⟩
  exact ⟨k + 1, le_rfl, ⟨t, hl, hr, rfl, rfl, rfl⟩, by grind⟩

-- Parametrize displacement by the change in hitting probability. Either endpoint
-- strictly lowers the rank, and the interior never increases it.
private theorem OnStep.move {k : ℕ} {x y w : ℝ} (h : OnStep b δ (k + 1) x y w)
    (hδ : 0 < δ) (hd : δ < 1) :
    ∃ L R v : ℝ, 0 < L ∧ 0 < R ∧ ∀ u : ℝ, -L ≤ u → u ≤ R →
      ∃ r ≤ k + 1, OnStep b δ r (x + u * v) (y + (-1) ^ k * (u * v)) (w + u) ∧
        (u = -L ∨ u = R → r < k + 1) := by
  obtain ⟨t, hl, hr, rfl, rfl, rfl⟩ := h
  have ha := rate_pos hδ.le hd k
  refine ⟨(1 + t) * rate δ k, (tip δ k - t) * rate δ k, (-1) ^ k / rate δ k,
    mul_pos (by linarith) ha, mul_pos (sub_pos.mpr hr) ha, ?_⟩
  intro u hu hu'
  have hl' : -1 ≤ t + u / rate δ k := by
    rw [← sub_le_iff_le_add', le_div_iff₀ ha]
    linarith
  have hr' : t + u / rate δ k ≤ tip δ k := by
    rwa [← le_sub_iff_add_le', div_le_iff₀ ha]
  obtain ⟨r, hrk, hs, he⟩ := step_closed (b := b) hδ hd k hl' hr'
  refine ⟨r, hrk, ?_, fun h ↦ he ?_⟩
  · rw [show (-1 : ℝ) ^ k * (u * ((-1) ^ k / rate δ k)) = u / rate δ k by
      rw [mul_left_comm, ← mul_div_assoc, neg_one_pow_mul_neg_one_pow,
        one_div, div_eq_mul_inv]]
    convert hs using 1 <;> field_simp <;> ring
  · rcases h with rfl | rfl
    · left
      field_simp
      ring
    · right
      field_simp
      ring

private theorem exists_nonpos_move {U : (ι → ℝ) → (ι → ℝ) → ℝ} (hU : ZigzagConcave ℝ U)
    {x y : ι → ℝ} (hxy : U x y ≤ 0) {c : ℝ} (hc : ‖c‖ = 1)
    (v : ι → ℝ) {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    ∃ u : ℝ, (u = -a ∨ u = d) ∧ U (x + u • v) (y + c • (u • v)) ≤ 0 := by
  have h := (quasiconcaveOn_iff_min_le.mp (hU.concaveOn x y hc).quasiconcaveOn).2
    (Set.mem_univ ((-a) • v)) (Set.mem_univ (d • v))
    (by positivity : 0 ≤ d / (a + d)) (by positivity : 0 ≤ a / (a + d))
    (by rw [← add_div, add_comm d, div_self (by positivity)])
  have hz : (d / (a + d)) • (-a) • v + (a / (a + d)) • d • v = 0 := by
    rw [smul_smul, smul_smul, ← add_smul, show d / (a + d) * -a + a / (a + d) * d = 0 by
      ring, zero_smul]
  rw [hz, smul_zero, add_zero, add_zero] at h
  rcases min_le_iff.mp (h.trans hxy) with h | h
  · exact ⟨-a, .inl rfl, h⟩
  · exact ⟨d, .inr rfl, h⟩

variable [Fintype ι] {U : (ι → ℝ) → (ι → ℝ) → ℝ}

-- Couple the moves on i and j up to the first endpoint in either direction.
private theorem lower_rank (hU : ZigzagConcave ℝ U) (hδ : 0 < δ) (hd : δ < 1)
    {x y w : ι → ℝ} {r : ι → ℕ} (h : ∀ l, OnStep b δ (r l) (x l) (y l) (w l))
    (hxy : U x y ≤ 0) {i j : ι} (hij : i ≠ j) {k m : ℕ}
    (hi : r i = k + 1) (hj : r j = m + 1) (hs : (-1 : ℝ) ^ k = (-1) ^ m) :
    ∃ r' : ι → ℕ, ∑ l, r' l < ∑ l, r l ∧
      ∃ x' y' w' : ι → ℝ, (∀ l, OnStep b δ (r' l) (x' l) (y' l) (w' l)) ∧
        U x' y' ≤ 0 ∧ ∑ l, w' l = ∑ l, w l := by
  classical
  obtain ⟨L, R, v, hL, hR, hv⟩ := OnStep.move (hi ▸ h i : OnStep b δ (k + 1) _ _ _) hδ hd
  obtain ⟨A, B, z, hA, hB, hz⟩ := OnStep.move (hj ▸ h j : OnStep b δ (m + 1) _ _ _) hδ hd
  let V : ι → ℝ := fun l ↦ (if l = i then v else 0) - (if l = j then z else 0)
  obtain ⟨u, hu, hU'⟩ := exists_nonpos_move hU hxy (by simp : ‖(-1 : ℝ) ^ k‖ = 1)
    V (lt_min hL hB) (lt_min hR hA)
  have h₁ : -L ≤ u ∧ u ≤ R ∧ -A ≤ -u ∧ -u ≤ B := by
    rcases hu with rfl | rfl
    · simp only [neg_neg, neg_le_neg_iff]
      exact ⟨min_le_left _ _, by linarith [lt_min hL hB], by linarith [lt_min hL hB],
        min_le_right _ _⟩
    · exact ⟨by linarith [lt_min hR hA], min_le_left _ _, neg_le_neg (min_le_right _ _),
        by linarith [lt_min hR hA]⟩
  let W : ι → ℝ := fun l ↦ w l + ((if l = i then u else 0) - (if l = j then u else 0))
  have hall (l : ι) : ∃ n ≤ r l, OnStep b δ n ((x + u • V) l)
      ((y + (-1 : ℝ) ^ k • (u • V)) l) (W l) ∧
      ((l = i ∧ (u = -L ∨ u = R)) ∨ (l = j ∧ (-u = -A ∨ -u = B)) → n < r l) := by
    by_cases hli : l = i
    · subst l
      simpa [hi, V, W, hij] using hv u h₁.1 h₁.2.1
    by_cases hlj : l = j
    · subst l
      simpa [hj, V, W, hli, hs, sub_eq_add_neg] using hz (-u) h₁.2.2.1 h₁.2.2.2
    exact ⟨r l, le_rfl, by simpa [V, W, hli, hlj] using h l, by simp [hli, hlj]⟩
  choose r' hr' hstep he using hall
  refine ⟨r', sum_lt_sum (fun l _ ↦ hr' l) ?_, _, _, W, hstep, hU', ?_⟩
  · have : (u = -L ∨ u = R) ∨ (-u = -A ∨ -u = B) := by
      rcases hu with rfl | rfl <;> simp only [neg_neg, neg_inj] <;> grind [min_choice]
    rcases this with hi' | hj'
    · exact ⟨i, mem_univ _, he i (.inl ⟨rfl, hi'⟩)⟩
    · exact ⟨j, mem_univ _, he j (.inr ⟨rfl, hj'⟩)⟩
  · simp [W, sum_add_distrib, sum_sub_distrib]

-- Among all nonpositive states of the same total mass, minimize the sum of ranks.
private theorem exists_irreducible (hU : ZigzagConcave ℝ U) (hδ : 0 < δ) (hd : δ < 1)
    {x y w : ι → ℝ} {r : ι → ℕ} (h : ∀ l, OnStep b δ (r l) (x l) (y l) (w l))
    (hxy : U x y ≤ 0) :
    ∃ (s : ι → ℕ) (X Y W : ι → ℝ), (∀ l, OnStep b δ (s l) (X l) (Y l) (W l)) ∧
      U X Y ≤ 0 ∧ ∑ l, W l = ∑ l, w l ∧
      ∀ i j k m, s i = k + 1 → s j = m + 1 → (-1 : ℝ) ^ k = (-1) ^ m → i = j := by
  let S : Set (ι → ℕ) := {s | ∃ X Y W : ι → ℝ,
    (∀ l, OnStep b δ (s l) (X l) (Y l) (W l)) ∧ U X Y ≤ 0 ∧ ∑ l, W l = ∑ l, w l}
  obtain ⟨s, ⟨X, Y, W, hs, hXY, hW⟩, hmin⟩ :=
    (Nat.lt_wfRel.wf.onFun (f := fun s : ι → ℕ ↦ ∑ l, s l)).has_min S
      ⟨r, x, y, w, h, hxy, rfl⟩
  refine ⟨s, X, Y, W, hs, hXY, hW, ?_⟩
  intro i j k m hi hj he
  by_contra hij
  obtain ⟨s', hlt, X', Y', W', hs', hXY', hW'⟩ := lower_rank hU hδ hd hs hXY hij hi hj he
  exact hmin s' ⟨X', Y', W', hs', hXY', hW'.trans hW⟩ hlt

-- Even at its forward tip a nonfinal segment has probability at most one half.
private theorem nonfinal_mass_le (hδ : 0 < δ) (hd : δ < 1) {k : ℕ} (hk : k ≠ 0)
    {t : ℝ} (ht : t ≤ δ) : (1 + t) * rate δ k ≤ 1 / 2 := by
  have hq : (1 - δ) / (1 + δ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hq₀ : 0 < (1 - δ) / (1 + δ) := div_pos (by linarith) (by positivity)
  calc
    _ ≤ (1 + δ) * rate δ k := by gcongr; exact (rate_pos hδ.le hd k).le
    _ ≤ (1 + δ) * ((1 - δ) / (1 + δ) / 2) := by
      unfold rate
      gcongr
      exact pow_le_of_le_one hq₀.le hq hk
    _ = (1 - δ) / 2 := by field_simp
    _ ≤ _ := by linarith

private theorem OnStep.mass_lt_one {r : ℕ} {x y w : ℝ} (h : OnStep b δ r x y w)
    (hδ : 0 < δ) (hd : δ < 1) (hy : y < b) : w < 1 := by
  cases r with
  | zero => simp [OnStep, hy.ne] at h; simp [h.2]
  | succ k =>
    obtain ⟨t, -, ht, -, -, rfl⟩ := h
    by_cases hk : k = 0
    · simp [tip, rate, hk] at ht ⊢
      linarith
    · exact lt_of_le_of_lt (nonfinal_mass_le hδ hd hk (by simpa [tip, hk] using ht.le))
        (by norm_num)

-- A minimal state has at most one active index per sign. Above unit mass it needs both.
private theorem active_pair {s : ι → ℕ} {w : ι → ℝ} (hw : ∀ l, w l < 1)
    (hz : ∀ l, s l = 0 → w l = 0) (hsum : 1 < ∑ l, w l)
    (hirr : ∀ i j k m, s i = k + 1 → s j = m + 1 → (-1 : ℝ) ^ k = (-1) ^ m → i = j) :
    ∃ i j k m, i ≠ j ∧ s i = k + 1 ∧ s j = m + 1 ∧ (-1 : ℝ) ^ k = 1 ∧
      (-1 : ℝ) ^ m = -1 ∧ (∀ l, l ≠ i → l ≠ j → s l = 0) ∧ ∑ l, w l = w i + w j := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
    by_contra! h
    norm_num [fun l ↦ hz l (h l)] at hsum
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ s j ≠ 0 := by
    by_contra! h
    rw [sum_eq_single i (fun l _ hli ↦ hz l (h l hli)) (by simp)] at hsum
    exact (hw i).not_ge hsum.le
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have hne := mt (hirr i j k m hk hm) hji.symm
  have hrest (l : ι) (hli : l ≠ i) (hlj : l ≠ j) : s l = 0 := by
    by_contra hl
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hl
    have := mt (hirr l i n k hn hk) hli
    have := mt (hirr l j n m hn hm) hlj
    grind [neg_one_pow_eq_or]
  have hsum' : ∑ l, w l = w i + w j := by
    rw [← add_sum_erase _ _ (mem_univ i), sum_eq_single j]
    · exact fun l hl hlj ↦ hz l (hrest l (mem_erase.mp hl).1 hlj)
    · simp [hji]
  rcases neg_one_pow_eq_or ℝ k with h | h
  · exact ⟨i, j, k, m, hji.symm, hk, hm, h, (neg_one_pow_eq_or ℝ m).resolve_left
      (fun he ↦ hne (h.trans he.symm)), hrest, hsum'⟩
  · exact ⟨j, i, m, k, hji, hm, hk, (neg_one_pow_eq_or ℝ m).resolve_right
      (fun he ↦ hne (h.trans he.symm)), h, fun l hl hl' ↦ hrest l hl' hl,
      hsum'.trans (add_comm _ _)⟩

variable {p : ℝ} {C : ℝ≥0}

private theorem envelope_coord_lt (hC : CubeBound ℝ (ι → ℝ) (.ofReal p) C)
    (hp : 0 < p) (hb : (C : ℝ) < b) {x y : ι → ℝ} (hx : ∀ l, |x l| ≤ 1)
    (hxy : burkholderEnvelope ℝ p C x y ≤ 0) (i : ι) : y i < b := by
  have hx' := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (fun l ↦ (Real.norm_eq_abs (x l)).trans_le (hx l))
  have hy := sub_nonpos.mp ((hC.le_burkholderEnvelope hp x y).trans hxy)
  have hy' : ‖y‖ ^ p ≤ (C : ℝ) ^ p := hy.trans (mul_le_of_le_one_right
    (by positivity) (Real.rpow_le_one (norm_nonneg _) hx' hp.le))
  have hyb := ((Real.rpow_le_rpow_iff (norm_nonneg _) C.coe_nonneg hp).mp hy').trans_lt hb
  exact (le_abs_self _).trans_lt ((Real.norm_eq_abs _).symm.trans_le
    (norm_le_pi_norm y i) |>.trans_lt hyb)

private theorem initial_steps (hC : CubeBound ℝ (ι → ℝ) (.ofReal p) C) (hp : 0 < p)
    (hδ : 0 < δ) (hd : δ < 1) (n : ℕ) (hb : b = 2 + 2 * n * δ) :
    ∃ (s : ι → ℕ) (x y w : ι → ℝ), (∀ l, OnStep b δ (s l) (x l) (y l) (w l)) ∧
      burkholderEnvelope ℝ p C x y ≤ 0 ∧
      ∑ l, w l = Fintype.card ι / 4 * ((1 - δ) / (1 + δ)) ^ n ∧
      ∀ i j k m, s i = k + 1 → s j = m + 1 → (-1 : ℝ) ^ k = (-1) ^ m → i = j := by
  let x : ι → ℝ := fun _ ↦ (-1) ^ n * (-1 / 2)
  let c : ℝ := -((-1) ^ n)
  have hc : ‖c‖ = 1 := by simp [c]
  have h (l : ι) : OnStep b δ (n + 1) (x l) ((c • x) l) (rate δ n / 2) := by
    refine ⟨-1 / 2, by norm_num, ?_, rfl, ?_, by ring⟩
    · unfold tip
      split <;> linarith
    · simp only [Pi.smul_apply, smul_eq_mul, c, x, neg_mul, neg_one_pow_mul_neg_one_pow_mul]
      linarith
  obtain ⟨s, X, Y, W, hs, hU, hw, hi⟩ := exists_irreducible
    (hC.zigzagConcave_burkholderEnvelope hp) hδ hd h
    (hC.burkholderEnvelope_nonpos_of_norm_eq_one hp x hc)
  refine ⟨s, X, Y, W, hs, hU, hw.trans ?_, hi⟩
  rw [sum_const, card_univ, nsmul_eq_mul, rate]
  ring

private theorem CubeBound.opposite_slopes_on_mesh (hC : CubeBound ℝ (ι → ℝ) (.ofReal p) C)
    (hp : 0 < p) (hδ : 0 < δ) (hd : δ < 1) (n : ℕ) (hb : b = 2 + 2 * n * δ)
    (hlt : (C : ℝ) < b) (hmass : 1 < Fintype.card ι / 4 * ((1 - δ) / (1 + δ)) ^ n) :
    ∃ (x y : ι → ℝ) (i j : ι) (m : ℕ), i ≠ j ∧ (-1 : ℝ) ^ m = -1 ∧
      (∀ l, l ≠ i → l ≠ j → |x l| = 1) ∧ 0 < x i ∧ x i < 1 ∧ -δ < x j ∧ x j < 1 ∧
      y i = b - 1 + x i ∧ y j = b - 1 - 2 * m * δ - x j ∧
      (1 + x i) / 2 + (1 - x j) * (((1 - δ) / (1 + δ)) ^ m / 2) =
        Fintype.card ι / 4 * ((1 - δ) / (1 + δ)) ^ n ∧
      burkholderEnvelope ℝ p C x y ≤ 0 := by
  obtain ⟨s, x, y, w, hs, hU, hw, hirr⟩ := initial_steps hC hp hδ hd n hb
  have hy := envelope_coord_lt hC hp hlt (fun l ↦ (hs l).abs_le hd) hU
  have hstop (l : ι) (hl : s l = 0) : |x l| = 1 ∧ w l = 0 := by
    simpa [hl, OnStep, (hy l).ne] using hs l
  obtain ⟨i, j, k, m, hij, hi, hj, hk, hm, hrest, hsum⟩ := active_pair
    (fun l ↦ (hs l).mass_lt_one hδ hd (hy l)) (fun l hl ↦ (hstop l hl).2)
    (hmass.trans_eq hw.symm) hirr
  obtain ⟨t, -, ht', hxi, hyi, hwi⟩ := (hi ▸ hs i : OnStep b δ (k + 1) _ _ _)
  obtain ⟨u, hu, hu', hxj, hyj, hwj⟩ := (hj ▸ hs j : OnStep b δ (m + 1) _ _ _)
  have hm₀ : m ≠ 0 := by rintro rfl; norm_num at hm
  simp only [tip, ite_eq_right hm₀] at hu'
  have hjle := nonfinal_mass_le hδ hd hm₀ hu'.le
  have htot := hsum.symm.trans hw
  rw [hwi, hwj] at htot
  have hk₀ : k = 0 := by
    by_contra hk₀
    simp only [tip, ite_eq_right hk₀] at ht'
    linarith [nonfinal_mass_le hδ hd hk₀ ht'.le]
  subst k
  simp only [tip, ite_true, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_mul,
    sub_zero] at hxi hyi ht'
  rw [hm, neg_one_mul] at hxj
  simp only [rate, pow_zero] at htot hjle
  refine ⟨x, y, i, j, m, hij, hm, fun l hli hlj ↦ (hstop l (hrest l hli hlj)).1,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, hU⟩
  rw [hxi, hxj, sub_neg_eq_add]
  linarith

/-- A real-sign bound below height `b > 2` forces two unfinished coordinates on
opposite slopes whenever `b < 2 + log (N / 4)`. More precisely, for every
`M ≥ 1` with `b < 2 + log (N / (4 M))` the sum of their hitting probabilities
exceeds `M`. All remaining inputs have modulus one. The envelope is nonpositive at
this configuration, so to exclude such a bound it suffices to prove positivity there. -/
theorem CubeBound.exists_opposite_slopes_of_lt_two_add_log
    (hC : CubeBound ℝ (ι → ℝ) (.ofReal p) C)
    (hp : 0 < p) (hb : 2 < b) (hlt : (C : ℝ) < b) {M : ℝ} (hM : 1 ≤ M)
    (hlog : b < 2 + log (Fintype.card ι / (4 * M))) :
    ∃ (x y : ι → ℝ) (i j : ι) (m : ℕ) (δ : ℝ), 0 < δ ∧ δ < 1 ∧ i ≠ j ∧
      (-1 : ℝ) ^ m = -1 ∧ (∀ l, l ≠ i → l ≠ j → |x l| = 1) ∧
      0 < x i ∧ x i < 1 ∧ -δ < x j ∧ x j < 1 ∧
      y i = b - 1 + x i ∧ y j = b - 1 - 2 * m * δ - x j ∧
      M < (1 + x i) / 2 + (1 - x j) * (((1 - δ) / (1 + δ)) ^ m / 2) ∧
      burkholderEnvelope ℝ p C x y ≤ 0 := by
  let a := (b - 2) / 2
  have ha : 0 < a := by unfold a; linarith
  have hM₀ : 0 < M := by linarith
  have hN : 0 < (Fintype.card ι : ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _), zero_div, log_zero] at hlog
    linarith
  -- The total initial probability tends to N exp(2 - b) / 4 as the mesh tends to zero.
  have hm : M < (Fintype.card ι : ℝ) / 4 * exp (-(2 * a)) := by
    rw [exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (exp_pos _)]
    have he := (lt_log_iff_exp_lt (by positivity : 0 < (Fintype.card ι : ℝ) / (4 * M))).mp
      (by unfold a; linarith : 2 * a < log (Fintype.card ι / (4 * M)))
    rw [lt_div_iff₀ (by positivity)] at he
    linarith
  have ht := ((Real.tendsto_one_add_div_pow_exp (-a)).div
    (Real.tendsto_one_add_div_pow_exp a) (exp_pos _).ne').const_mul ((Fintype.card ι : ℝ) / 4)
  rw [← exp_sub, show -a - a = -(2 * a) by ring] at ht
  obtain ⟨n, hn, h⟩ := ((tendsto_natCast_atTop_atTop.eventually_gt_atTop a).and
    (ht.eventually_const_lt hm)).exists
  have hn' := ha.trans hn
  have hδ := div_pos ha hn'
  have hd := (div_lt_one hn').mpr hn
  have he : b = 2 + 2 * n * (a / n) := by
    rw [mul_assoc, mul_div_cancel₀ _ hn'.ne']
    unfold a
    ring
  have hw : M < Fintype.card ι / 4 * ((1 - a / n) / (1 + a / n)) ^ n := by
    simpa only [Pi.div_apply, div_pow, neg_div, sub_eq_add_neg] using h
  obtain ⟨x, y, i, j, m, hij, hs, hr, hi, hi', hj, hj', hyi, hyj, hw', hU⟩ :=
    hC.opposite_slopes_on_mesh hp hδ hd n he hlt (hM.trans_lt hw)
  exact ⟨x, y, i, j, m, _, hδ, hd, hij, hs, hr, hi, hi', hj, hj', hyi, hyj,
    hw.trans_eq hw'.symm, hU⟩

private theorem log_bound_of_splitting (hC : CubeBound ℝ (ι → ℝ) (.ofReal p) C)
    (hp : 0 < p) (hN : 6 < (Fintype.card ι : ℝ)) :
    2 + log (Fintype.card ι / 6) ≤ (C : ℝ) := by
  by_contra! hlt
  have hpos : 0 < log (Fintype.card ι / 6) := Real.log_pos (by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_between (max_lt (by linarith : 2 < 2 + log
    (Fintype.card ι / 6)) hlt)
  obtain ⟨x, y, i, j, m, δ, hδ, hd, -, hm, -, -, hi, hj, -, -, -, hw, -⟩ :=
    hC.exists_opposite_slopes_of_lt_two_add_log hp (max_lt_iff.mp hb).1 (max_lt_iff.mp hb).2
      (by norm_num : (1 : ℝ) ≤ 3 / 2) (by norm_num; exact hb')
  have hm₀ : m ≠ 0 := by rintro rfl; norm_num at hm
  have hjle := nonfinal_mass_le hδ hd hm₀ (by linarith : -x j ≤ δ)
  rw [rate, ← sub_eq_add_neg] at hjle
  linarith

/-- At every positive finite exponent the UMD constant on a nonempty finite supremum
space is at least `2 + log (N / 6)`, with natural logarithm and leading coefficient one.
This uses a single scalar sign at each step, over both real and complex scalars. -/
theorem two_add_log_div_six_le_beta_pi {𝕜 : Type*} [RCLike 𝕜] [Nonempty ι] (hp : 0 < p) :
    ENNReal.ofReal (2 + log (Fintype.card ι / 6)) ≤ beta 𝕜 (ι → 𝕜) (.ofReal p) := by
  have hN : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rcases le_or_gt (Fintype.card ι) 6 with h | h
  · by_cases hsmall : Fintype.card ι ≤ 2
    · refine le_trans ?_ (one_le_beta (ENNReal.ofReal_pos.mpr hp).ne')
      rw [ENNReal.ofReal_le_one]
      have h₂ : (Fintype.card ι : ℝ) ≤ 2 := by exact_mod_cast hsmall
      have hl : log (Fintype.card ι / 6) ≤ -1 := by
        rw [log_le_iff_le_exp (by positivity), exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
        nlinarith [exp_one_lt_three]
      linarith
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (abs_three_sub_four_div_card_le_beta_pi hp)
    refine (add_le_add_right (log_le_sub_one_of_pos (by positivity :
      0 < (Fintype.card ι : ℝ) / 6)) _).trans ?_
    have h₃ : 3 ≤ Fintype.card ι := by omega
    interval_cases Fintype.card ι <;> norm_num
  refine le_trans ?_ (((piOfRealLI 𝕜 ι).beta_le _).trans beta_real_le)
  exact le_beta_iff.mpr fun _ hC ↦ ENNReal.ofReal_le_coe.mpr
    (log_bound_of_splitting hC hp (by exact_mod_cast h))

end TauCeti.UMD
