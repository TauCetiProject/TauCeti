/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DysonBrownianMotion.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.MetricSpace.Cauchy
import TauCeti.Analysis.Normed.Group.Pi

/-!
# Gap comparison for Dyson trajectories

With common additive forcing, the order of the initial particle gaps is preserved when the larger
gaps are initially positive. In particular,
opening the initial gaps by a decreasing staircase gives an ordered family of inverse gaps
for taking the limit towards a coincident start. The Rogers–Shi inverse-gap estimate makes the
limiting gaps positive for almost every time and allows passage to the limit in the integral
equation.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §4.3.1, Proposition 4.3.5.
* L. C. G. Rogers, Z. Shi, *Interacting Brownian particles and the Wigner law*, Probab. Theory
  Related Fields 95 (1993), 555–570.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

/-- If all ordered gaps of `y` dominate those of `x` and an adjacent pair has equal gaps, the
Dyson drift opens that gap in `y` at least as fast as in `x`. -/
theorem dysonDrift_gap_le_of_antitone_sub {n : ℕ} {x y : Fin (n + 1) → ℝ}
    (hx : StrictAnti x) (h : Antitone (y - x)) (i : Fin n)
    (hi : y i.castSucc - y i.succ = x i.castSucc - x i.succ) :
    dysonDrift (n + 1) x i.castSucc - dysonDrift (n + 1) x i.succ ≤
      dysonDrift (n + 1) y i.castSucc - dysonDrift (n + 1) y i.succ := by
  set a := i.castSucc
  set b := i.succ
  let g := x a - x b
  have hg : 0 < g := sub_pos.2 (hx i.castSucc_lt_succ)
  have hgap {j k : Fin (n + 1)} (hjk : j ≤ k) : x j - x k ≤ y j - y k := by
    have hh := h hjk
    simp only [Pi.sub_apply] at hh
    linarith
  have hkernel {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
      (u + g)⁻¹ - u⁻¹ ≤ (v + g)⁻¹ - v⁻¹ := by
    have hv := hu.trans_le huv
    rw [inv_sub_inv (by positivity : u + g ≠ 0) hu.ne',
      inv_sub_inv (by positivity : v + g ≠ 0) hv.ne']
    simp only [sub_add_cancel_left, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left hg.le (by positivity) (by gcongr))
  simp only [dysonDrift_eq_inv_mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  rcases lt_trichotomy k a with hka | rfl | hak
  · have hk : (x a - x k) = -(x k - x a) := by ring
    have hh : (y a - y k) = -(y k - y a) := by ring
    rw [hk, hh, show x b - x k = -(x k - x a + g) by dsimp [g]; ring,
      show y b - y k = -(y k - y a + g) by dsimp [g]; linarith [hi]]
    simpa only [inv_neg, neg_sub_neg] using hkernel (sub_pos.2 (hx hka)) (hgap hka.le)
  · simp only [sub_self, inv_zero, zero_sub]
    rw [← neg_sub (x a) (x b), ← neg_sub (y a) (y b), hi]
  have hbk : b ≤ k := by
    have hb : (b : ℕ) = (a : ℕ) + 1 := rfl
    rw [Fin.le_def, hb]
    exact Nat.succ_le_of_lt (Fin.lt_def.1 hak)
  rcases hbk.eq_or_lt with rfl | hbk
  · simp [hi]
  rw [show x a - x k = (x b - x k) + g by dsimp [g]; ring,
    show y a - y k = (y b - y k) + g by dsimp [g]; linarith [hi]]
  exact hkernel (sub_pos.2 (hx hbk)) (hgap hbk.le)

namespace IsDysonPath

variable {n : ℕ} {x y : Fin (n + 1) → ℝ} {w X Y : ℝ≥0 → Fin (n + 1) → ℝ}

private theorem exists_pos_le_gap_on_Iic (hY : IsDysonPath (n + 1) y w Y)
    (hy : StrictAnti (Y 0)) (T : ℝ≥0) :
    ∃ c > 0, ∀ t ≤ T, ∀ i j : Fin (n + 1), i < j → c ≤ Y t i - Y t j := by
  classical
  let gaps := ⋃ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2},
    (fun t ↦ Y t p.val.1 - Y t p.val.2) '' Icc 0 T
  have hgaps : IsCompact gaps := isCompact_iUnion fun p ↦
    isCompact_Icc.image (((continuous_apply _).comp hY.continuous).sub
      ((continuous_apply _).comp hY.continuous))
  obtain ⟨c, hc, hmin⟩ := (hgaps.insert 1).exists_isMinOn (insert_nonempty _ _)
    continuous_id.continuousOn
  refine ⟨c, ?_, fun t ht i j hij ↦ hmin (mem_insert_of_mem 1 ?_)⟩
  · rcases mem_insert_iff.1 hc with rfl | hc
    · exact zero_lt_one
    obtain ⟨p, hp⟩ := mem_iUnion.1 hc
    obtain ⟨t, _, rfl⟩ := hp
    rcases eq_zero_or_pos t with rfl | ht
    · exact sub_pos.2 (hy p.property)
    · exact sub_pos.2 (hY.strictAnti t ht p.property)
  · exact mem_iUnion.2 ⟨⟨(i, j), hij⟩, mem_image_of_mem _ ⟨bot_le, ht⟩⟩

private theorem abs_dysonDrift_add_staircase_sub_le {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    {z : Fin (n + 1) → ℝ} (hz : ∀ i j, i < j → c ≤ z i - z j) (i : Fin (n + 1)) :
    let stairs : Fin (n + 1) → ℝ := fun j ↦ -(j : ℝ)
    |dysonDrift (n + 1) (z + r • stairs) i - dysonDrift (n + 1) z i| ≤
      2 * c⁻¹ ^ 2 * ‖stairs‖ * r := by
  intro stairs
  have hshift (j k : Fin (n + 1)) (hjk : j < k) :
      c ≤ (z + r • stairs) j - (z + r • stairs) k := by
    have hcast : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk.le
    have hstep := mul_le_mul_of_nonneg_left hcast hr
    simp only [stairs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_neg]
    linarith only [hstep, hz j k hjk]
  refine (norm_le_pi_norm (dysonDrift (n + 1) (z + r • stairs) - dysonDrift (n + 1) z) i).trans ?_
  have hL : 0 ≤ 2 * c⁻¹ ^ 2 := by positivity
  have hLip := (lipschitzWith_truncatedDysonDrift hc (n + 1)).dist_le_mul (z + r • stairs) z
  rw [truncatedDysonDrift_eq_dysonDrift hshift, truncatedDysonDrift_eq_dysonDrift hz,
    Real.coe_toNNReal _ hL, dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hr] at hLip
  exact hLip.trans_eq (by ring)

private theorem hasDerivAt_sub_add_staircase_gap_pos (hX : IsDysonPath (n + 1) x w X)
    (hY : IsDysonPath (n + 1) y w Y) {p : ℝ → ℝ} {s c v : ℝ} (hs : 0 < s)
    (hc : 0 < c) (hgap : ∀ j k, j < k → c ≤ Y s.toNNReal j - Y s.toNNReal k)
    (hp : 0 ≤ p s) (hp' : HasDerivAt p v s) (i : Fin n) :
    let stairs : Fin (n + 1) → ℝ := fun j ↦ -(j : ℝ)
    let z := Y s.toNNReal + p s • stairs
    2 * (2 * c⁻¹ ^ 2 * ‖stairs‖ * p s) < v →
    Antitone (z - X s.toNNReal) →
    z i.castSucc - z i.succ = X s.toNNReal i.castSucc - X s.toNNReal i.succ →
    ∃ d > 0, HasDerivAt (fun r : ℝ ↦
      (Y r.toNNReal i.castSucc - X r.toNNReal i.castSucc) -
        (Y r.toNNReal i.succ - X r.toNNReal i.succ) + p r) d s := by
  intro stairs z hv horder heq
  have hsign := dysonDrift_gap_le_of_antitone_sub
    (hX.strictAnti _ (Real.toNNReal_pos.2 hs)) horder i heq
  have hbound := abs_dysonDrift_add_staircase_sub_le hc hp hgap
  have hleft := (abs_le.1 (hbound i.castSucc)).2
  have hright := (abs_le.1 (hbound i.succ)).1
  refine ⟨_, ?_, ((hY.hasDerivAt_sub hX i.castSucc hs).sub
    (hY.hasDerivAt_sub hX i.succ hs)).add hp'⟩
  dsimp only [z, stairs] at hsign hv
  linarith only [hsign, hv, hleft, hright]

/-- A staircase perturbation stays strictly ordered when each adjacent gap has positive derivative
at its first possible contact. -/
private theorem strictAnti_sub_add_staircase_of_deriv (hX : IsDysonPath (n + 1) x w X)
    (hY : IsDysonPath (n + 1) y w Y) (h₀ : Antitone (y - x)) (T : ℝ≥0)
    {p : ℝ → ℝ} (hp : Continuous p) (hp₀ : 0 < p 0) :
    let stairs : Fin (n + 1) → ℝ := fun i ↦ -(i : ℝ)
    let D (s : ℝ) := Y s.toNNReal + p s • stairs - X s.toNNReal
    let gap (s : ℝ) (i : Fin n) := D s i.castSucc - D s i.succ
    (∀ s ∈ Icc 0 (T : ℝ), 0 < s → ∀ i, Antitone (D s) → gap s i = 0 →
      ∃ v > 0, HasDerivAt (gap · i) v s) →
    StrictAnti (D T) := by
  intro stairs D gap hcross
  have hXc := hX.continuous
  have hYc := hY.continuous
  have hD : Continuous D := by dsimp only [D]; fun_prop
  have hcont (i : Fin n) : Continuous (gap · i) :=
    ((continuous_apply _).comp hD).sub ((continuous_apply _).comp hD)
  have hstart (i : Fin n) : 0 < gap 0 i := by
    have h := h₀ i.castSucc_lt_succ.le
    simp only [gap, D, stairs, Real.toNNReal_zero, hX.eval_zero_apply, hY.eval_zero_apply,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_succ] at *
    linarith only [h, hp₀]
  suffices h : ∀ i, 0 < gap (T : ℝ) i by
    exact Fin.strictAnti_iff_succ_lt.2 fun i ↦ sub_pos.1 (h i)
  -- At a first contact all adjacent gaps are nonnegative, and one is zero.
  -- Its strictly positive derivative would force a negative gap just before contact.
  by_contra! hbad
  let bad := Icc 0 (T : ℝ) ∩ ⋃ i : Fin n, {s | gap s i ≤ 0}
  have hclosed : IsClosed (⋃ i : Fin n, {s | gap s i ≤ 0}) :=
    isClosed_iUnion_of_finite fun i ↦ isClosed_le (hcont i) continuous_const
  obtain ⟨i, hi⟩ := hbad
  obtain ⟨u, ⟨hu, huBad⟩, hmin⟩ := (isCompact_Icc.inter_right hclosed).exists_isMinOn
    ⟨T, ⟨T.coe_nonneg, le_rfl⟩, mem_iUnion.2 ⟨i, hi⟩⟩ (continuous_id.continuousOn)
  obtain ⟨j, hj⟩ := mem_iUnion.1 huBad
  have hu₀ : 0 < u := hu.1.lt_of_ne fun he ↦ (not_le_of_gt (hstart j)) (he ▸ hj)
  have hbefore (v : ℝ) (hv : v ∈ Ioo 0 u) (k : Fin n) : 0 < gap v k := by
    exact lt_of_not_ge fun hk ↦ hv.2.not_ge (hmin (show v ∈ bad from
      ⟨⟨hv.1.le, hv.2.le.trans hu.2⟩, mem_iUnion.2 ⟨k, hk⟩⟩))
  have hnear (k : Fin n) : ∀ᶠ v in 𝓝[<] u, 0 < gap v k :=
    Filter.Eventually.mono (Ioo_mem_nhdsLT hu₀) fun v hv ↦ hbefore v hv k
  have hnonneg (k : Fin n) : 0 ≤ gap u k :=
    ge_of_tendsto (((hcont k).continuousAt).continuousWithinAt) ((hnear k).mono fun _ h ↦ h.le)
  have huAnti : Antitone (D u) := Fin.antitone_iff_succ_le.2 fun k ↦ sub_nonneg.1 (hnonneg k)
  have hj₀ : gap u j = 0 := le_antisymm hj (hnonneg j)
  obtain ⟨v, hv, hderiv⟩ := hcross u hu hu₀ j huAnti hj₀
  have hSlope := (hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left (nhdsLT_le_nhdsNE u)
  have hnonpos : ∀ᶠ s in 𝓝[<] u, slope (gap · j) u s ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin, hnear j] with s (hs : s < u) hpos
    rw [slope_def_field, hj₀, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.2 hs.le)
  exact hv.not_ge (le_of_tendsto hSlope hnonpos)

private theorem strictAnti_sub_add_staircase (hX : IsDysonPath (n + 1) x w X)
    (hY : IsDysonPath (n + 1) y w Y) (hy : StrictAnti (Y 0)) (h₀ : Antitone (y - x))
    (T : ℝ≥0) :
    ∃ K : ℝ, ∀ ε > 0, StrictAnti (fun i : Fin (n + 1) ↦
      Y T i - X T i - (ε * Real.exp (K * T)) * (i : ℝ)) := by
  obtain ⟨c, hc, hgap⟩ := hY.exists_pos_le_gap_on_Iic hy T
  let stairs : Fin (n + 1) → ℝ := fun i ↦ -(i : ℝ)
  let L : ℝ := 2 * c⁻¹ ^ 2 * ‖stairs‖
  let K : ℝ := 2 * L + 1
  refine ⟨K, fun ε hε ↦ ?_⟩
  let p : ℝ → ℝ := fun s ↦ ε * Real.exp (K * s)
  let Z : ℝ → Fin (n + 1) → ℝ := fun s ↦ Y s.toNNReal + p s • stairs
  let D : ℝ → Fin (n + 1) → ℝ := fun s ↦ Z s - X s.toNNReal
  let equivGap (s : ℝ) (i : Fin n) := D s i.castSucc - D s i.succ
  have hp (s : ℝ) : 0 < p s := mul_pos hε (Real.exp_pos _)
  have hgapFormula (s : ℝ) (i : Fin n) : equivGap s i =
      (Y s.toNNReal i.castSucc - X s.toNNReal i.castSucc) -
        (Y s.toNNReal i.succ - X s.toNNReal i.succ) + p s := by
    simp only [equivGap, D, Z, stairs, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.val_castSucc, Fin.val_succ, Nat.cast_succ]
    ring
  have hpert := hX.strictAnti_sub_add_staircase_of_deriv hY h₀ T
    (p := p) (by fun_prop) (hp 0)
  suffices h : StrictAnti (D T) by
    intro i j hij
    have hpairs := h hij
    simp only [D, Z, stairs, p, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_neg, Real.toNNReal_coe] at hpairs
    linarith only [hpairs]
  refine hpert fun s hs hs₀ i hh heq ↦ ?_
  have htouch : Z s i.castSucc - Z s i.succ =
      X s.toNNReal i.castSucc - X s.toNNReal i.succ := by
    simp only [Pi.sub_apply] at heq
    linarith
  have hd : HasDerivAt p (K * p s) s := by
    convert (((hasDerivAt_id s).const_mul K).exp.const_mul ε) using 1
    · simp [p, id]
    · simp [p]; ring
  have hbarrier : 2 * (L * p s) < K * p s := calc
    _ < 2 * (L * p s) + p s := lt_add_of_pos_right _ (hp s)
    _ = _ := by dsimp [K]; ring
  obtain ⟨v, hv, hderiv⟩ := hX.hasDerivAt_sub_add_staircase_gap_pos hY hs₀ hc
    (hgap _ (Real.toNNReal_le_iff_le_coe.2 hs.2)) (hp s).le hd i hbarrier hh htouch
  exact ⟨v, hv, hderiv.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ hgapFormula r i)⟩

/-- For two trajectories driven by the same forcing, a coordinatewise ordering of their
initial ordered gaps is preserved at all times, provided the larger gaps are initially positive. -/
theorem gap_le_gap {m : ℕ} {x y : Fin m → ℝ} {w X Y : ℝ≥0 → Fin m → ℝ}
    (hX : IsDysonPath m x w X) (hY : IsDysonPath m y w Y) (hy : StrictAnti (Y 0))
    (h₀ : ∀ i j : Fin m, i < j → X 0 i - X 0 j ≤ Y 0 i - Y 0 j)
    (t : ℝ≥0) {i j : Fin m} (hij : i < j) :
    X t i - X t j ≤ Y t i - Y t j := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hinit : Antitone (y - x) := antitone_iff_forall_lt.2 fun a b hab ↦ by
      have h := h₀ a b hab
      simp only [hX.eval_zero_apply, hY.eval_zero_apply] at h
      simp only [Pi.sub_apply]
      linarith
    obtain ⟨K, hK⟩ := hX.strictAnti_sub_add_staircase hY hy hinit t
    have hlim (k : Fin (n + 1)) : Tendsto
        (fun ε : ℝ ↦ Y t k - X t k - (ε * Real.exp (K * t)) * (k : ℝ))
        (𝓝[>] 0) (𝓝 (Y t k - X t k)) := by
      have hcont : Continuous (fun ε : ℝ ↦
        Y t k - X t k - (ε * Real.exp (K * t)) * (k : ℝ)) := by fun_prop
      have h := hcont.continuousAt.tendsto (x := (0 : ℝ))
      simpa only [zero_mul, sub_zero] using h.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have horder := le_of_tendsto_of_tendsto (hlim j) (hlim i) <|
      Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ (hK ε hε hij).le
    linarith

section Limit

variable {m : ℕ} {a : ℕ → Fin m → ℝ} {a₀ : Fin m → ℝ}
  {w : ℝ≥0 → Fin m → ℝ} {U : ℕ → ℝ≥0 → Fin m → ℝ}
  {V : ℝ≥0 → Fin m → ℝ}

/-- Dyson trajectories with the same forcing and convergent initial configurations converge
uniformly in time. The initial configurations may lie on the boundary of the chamber. -/
theorem exists_tendstoUniformly (hU : ∀ k, IsDysonPath m (a k) w (U k))
    (ha : Tendsto a atTop (𝓝 a₀)) : ∃ V, TendstoUniformly U V atTop := by
  have hc : UniformCauchySeqOn U atTop univ := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ ?_
    have hlim : Tendsto (fun k ↦ ∑ i : Fin m, (a k i - a₀ i) ^ 2) atTop (𝓝 0) := by
      have hcont : Continuous (fun b : Fin m → ℝ ↦ ∑ i, (b i - a₀ i) ^ 2) := by fun_prop
      simpa [Function.comp_def] using hcont.continuousAt.tendsto.comp ha
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds (by positivity :
      0 < ε ^ 2 / 4)))
    refine ⟨N, fun k hk l hl t _ ↦ ?_⟩
    have hle : (dist (U k t) (U l t)) ^ 2 ≤ ∑ i, (a k i - a l i) ^ 2 := by
      rw [dist_eq_norm]
      refine (Pi.norm_pow_le_sum_norm_pow _ two_ne_zero).trans ?_
      simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using (hU k).sum_sub_sq_le (hU l) t
    have hsum : (∑ i, (a k i - a l i) ^ 2) ≤
        2 * (∑ i, (a k i - a₀ i) ^ 2) + 2 * ∑ i, (a l i - a₀ i) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (a k i + a l i - 2 * a₀ i)]
    have hkl : (dist (U k t) (U l t)) ^ 2 < ε ^ 2 := by
      have hk' := mem_Iio.1 (hN k hk)
      have hl' := mem_Iio.1 (hN l hl)
      linarith only [hle, hsum, hk', hl']
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hkl
  have hpt (t : ℝ≥0) : CauchySeq (fun k ↦ U k t) :=
    Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 hc ε hε
      exact ⟨N, fun k hk l hl ↦ hN k hk l hl t (mem_univ t)⟩
  choose V hV using fun t ↦ cauchySeq_tendsto_of_complete (hpt t)
  exact ⟨V, tendstoUniformlyOn_univ.1 (hc.tendstoUniformlyOn_of_tendsto fun t _ ↦ hV t)⟩

private theorem integral_sub_inv_le_entrance_weight {b : Fin m → ℝ}
    {W : ℝ≥0 → Fin m → ℝ} (hW : IsDysonPath m b w W) (T : ℝ≥0) {i j : Fin m}
    (hij : i < j) :
    ∫ s in (0 : ℝ)..T, (W s.toNNReal i - W s.toNNReal j)⁻¹ ≤
      ((m : ℝ) / 2) * ∑ k : Fin m, ((m : ℝ) - 1 - 2 * (k : ℝ)) * (W T k - b k - w T k) := by
  have hint : IntervalIntegrable (fun s : ℝ ↦
      ∑ k : Fin m, ∑ l ∈ Finset.Ioi k, (W s.toNNReal k - W s.toNNReal l)⁻¹) volume 0 T :=
    (IntervalIntegrable.sum Finset.univ fun k _ ↦
      IntervalIntegrable.sum (Finset.Ioi k) fun l _ ↦
        hW.intervalIntegrable_sub_inv T k l).congr fun _ _ ↦ by simp only [Finset.sum_apply]
  refine le_trans (intervalIntegral.integral_mono_on T.coe_nonneg
    (hW.intervalIntegrable_sub_inv T i j) hint fun s _ ↦ ?_) (hW.integral_sum_Ioi_sub_inv_le T)
  have hnonneg (k l : Fin m) (hkl : l ∈ Finset.Ioi k) :
      0 ≤ (W s.toNNReal k - W s.toNNReal l)⁻¹ :=
    inv_nonneg.2 (sub_nonneg.2 (hW.antitone _ (Finset.mem_Ioi.1 hkl).le))
  exact (Finset.single_le_sum (hnonneg i) (Finset.mem_Ioi.2 hij)).trans
    (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg (hnonneg k)) (Finset.mem_univ i))

private theorem lintegral_inv_ordered_gap_lt_top {T : ℝ≥0}
    (hU : ∀ k, IsDysonPath m (a k) w (U k)) (ha : Tendsto a atTop (𝓝 a₀))
    (hlim : ∀ t, Tendsto (fun k ↦ U k t) atTop (𝓝 (V t))) {i j : Fin m} (hij : i < j)
    (hanti : ∀ s : ℝ, Antitone fun k ↦ U k s.toNNReal i - U k s.toNNReal j) :
    ∫⁻ s in Ioc 0 (T : ℝ), (ENNReal.ofReal (V s.toNNReal i - V s.toNNReal j))⁻¹ < ∞ := by
  let μ := volume.restrict (Ioc 0 (T : ℝ))
  let g (W : ℝ≥0 → Fin m → ℝ) (s : ℝ) := W s.toNNReal i - W s.toNNReal j
  let f (W : ℝ≥0 → Fin m → ℝ) (s : ℝ) := (ENNReal.ofReal (g W s))⁻¹
  have hg {W : ℝ≥0 → Fin m → ℝ} (hc : Continuous W) : Continuous (g W) :=
    (((continuous_apply i).comp hc).sub ((continuous_apply j).comp hc)).comp
      continuous_real_toNNReal
  have hpos (k : ℕ) (s : ℝ) (hs : 0 < s) : 0 < g (U k) s :=
    sub_pos.2 ((hU k).strictAnti _ (Real.toNNReal_pos.2 hs) hij)
  have hmono : ∀ᵐ s ∂μ, Monotone (fun k ↦ f (U k) s) :=
    Eventually.of_forall fun s _ _ hkl ↦
      ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal (hanti s hkl))
  have hlim' (s : ℝ) : Tendsto (fun k ↦ g (U k) s) atTop (𝓝 (g V s)) :=
    (((continuous_apply i).tendsto _).comp (hlim _)).sub
      (((continuous_apply j).tendsto _).comp (hlim _))
  have hmeas {W : ℝ≥0 → Fin m → ℝ} (hW : Continuous W) : Measurable (f W) :=
    (hg hW).measurable.ennreal_ofReal.inv
  have hMCT := lintegral_tendsto_of_tendsto_of_monotone
    (μ := μ) (fun k ↦ (hmeas (hU k).continuous).aemeasurable) hmono
    (Eventually.of_forall fun s ↦
      tendsto_inv_iff.2 (ENNReal.tendsto_ofReal (hlim' s)))
  have hconvert (k : ℕ) : (∫⁻ s, f (U k) s ∂μ) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..T, (g (U k) s)⁻¹) := by
    rw [intervalIntegral.integral_of_le T.coe_nonneg, ofReal_integral_eq_lintegral_ofReal]
    · exact lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        (ENNReal.ofReal_inv_of_pos (hpos k s hs.1)).symm)
    · exact (hU k).intervalIntegrable_sub_inv T i j |>.1
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        inv_nonneg.2 (hpos k s hs.1).le
  let bound (b : Fin m → ℝ × ℝ) : ℝ :=
    ((m : ℝ) / 2) * ∑ k : Fin m, ((m : ℝ) - 1 - 2 * (k : ℝ)) * ((b k).1 - (b k).2 - w T k)
  have hbound : Tendsto (fun k ↦ bound (fun l ↦ (U k T l, a k l))) atTop
      (𝓝 (bound (fun l ↦ (V T l, a₀ l)))) := by
    have hc : Continuous bound := by fun_prop
    exact (hc.tendsto _).comp (tendsto_pi_nhds.2 fun l ↦
      (((continuous_apply l).tendsto _).comp (hlim T)).prodMk_nhds
        (((continuous_apply l).tendsto _).comp ha))
  exact (le_of_tendsto_of_tendsto' hMCT (ENNReal.tendsto_ofReal hbound)
      (fun k ↦ (hconvert k).trans_le
        (ENNReal.ofReal_le_ofReal ((hU k).integral_sub_inv_le_entrance_weight T hij)))).trans_lt
      ENNReal.ofReal_lt_top

private theorem tendsto_intervalIntegral_ordered_inv_gap {T : ℝ≥0}
    (hU : ∀ k, IsDysonPath m (a k) w (U k)) (hopen : ∀ k, StrictAnti (U k 0))
    (ha : Tendsto a atTop (𝓝 a₀)) (hV : Continuous V)
    (hlim : ∀ t, Tendsto (fun k ↦ U k t) atTop (𝓝 (V t)))
    {i j : Fin m} (hij : i < j)
    (hgapAll : ∀ k l : Fin m, k < l → Antitone fun r ↦ U r 0 k - U r 0 l) :
    (∀ᵐ s ∂volume.restrict (Ioc 0 (T : ℝ)), V s.toNNReal j < V s.toNNReal i) ∧
    IntervalIntegrable (fun s : ℝ ↦ (V s.toNNReal i - V s.toNNReal j)⁻¹) volume 0 T ∧
    Tendsto (fun k ↦ ∫ s in (0 : ℝ)..T, (U k s.toNNReal i - U k s.toNNReal j)⁻¹) atTop
      (𝓝 (∫ s in (0 : ℝ)..T, (V s.toNNReal i - V s.toNNReal j)⁻¹)) := by
  let μ := volume.restrict (Ioc 0 (T : ℝ))
  let g (W : ℝ≥0 → Fin m → ℝ) (s : ℝ) := W s.toNNReal i - W s.toNNReal j
  let f (s : ℝ) := (ENNReal.ofReal (g V s))⁻¹
  have hg : Continuous (g V) :=
    (((continuous_apply i).comp hV).sub ((continuous_apply j).comp hV)).comp
      continuous_real_toNNReal
  have hanti (s : ℝ) : Antitone (fun k ↦ g (U k) s) := fun k l hkl ↦
    (hU l).gap_le_gap (hU k) (hopen k) (fun u v huv ↦ hgapAll u v huv hkl) _ hij
  have hfinite := lintegral_inv_ordered_gap_lt_top (T := T) hU ha hlim hij hanti
  -- Extended inverses are infinite at a collision, so finiteness excludes collisions a.e.
  have hae : ∀ᵐ s ∂μ, 0 < g V s := by
    have hmeas : Measurable f := hg.measurable.ennreal_ofReal.inv
    filter_upwards [ae_lt_top hmeas hfinite.ne] with s hs
    exact ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 (ENNReal.inv_ne_top.1 hs.ne))
  have hint : Integrable (fun s ↦ (g V s)⁻¹) μ := by
    refine ⟨hg.measurable.inv.aestronglyMeasurable, ?_⟩
    refine (lintegral_mono_ae (hae.mono fun s hs ↦ ?_)).trans_lt hfinite
    rw [Real.eNorm_eq_ofReal (inv_nonneg.2 hs.le), ENNReal.ofReal_inv_of_pos hs]
  refine ⟨hae.mono fun _ hs ↦ sub_pos.1 hs,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).2 hint, ?_⟩
  simp only [intervalIntegral.integral_of_le T.coe_nonneg]
  refine integral_tendsto_of_tendsto_of_monotone
    (fun k ↦ ((hU k).intervalIntegrable_sub_inv T i j).1) hint ?_ ?_
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs k l hkl ↦ ?_
    exact inv_anti₀ (sub_pos.2 ((hU l).strictAnti _ (Real.toNNReal_pos.2 hs.1) hij)) (hanti s hkl)
  · filter_upwards [hae] with s hs
    exact ((((continuous_apply i).tendsto _).comp (hlim _)).sub
      (((continuous_apply j).tendsto _).comp (hlim _))).inv₀ hs.ne'

private theorem intervalIntegrable_and_tendsto_integral_inv_gap
    (hU : ∀ k, IsDysonPath m (a k) w (U k)) (hopen : ∀ k, StrictAnti (U k 0))
    (ha : Tendsto a atTop (𝓝 a₀)) (hV : Continuous V)
    (hlim : ∀ t, Tendsto (fun k ↦ U k t) atTop (𝓝 (V t)))
    (hgap : ∀ i j : Fin m, i < j → Antitone fun k ↦ U k 0 i - U k 0 j)
    (T : ℝ≥0) (i j : Fin m) :
    IntervalIntegrable (fun s : ℝ ↦ (V s.toNNReal i - V s.toNNReal j)⁻¹) volume 0 T ∧
    Tendsto (fun k ↦ ∫ s in (0 : ℝ)..T, (U k s.toNNReal i - U k s.toNNReal j)⁻¹) atTop
      (𝓝 (∫ s in (0 : ℝ)..T, (V s.toNNReal i - V s.toNNReal j)⁻¹)) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (tendsto_intervalIntegral_ordered_inv_gap hU hopen ha hV hlim hij hgap).2
  · simp
  · obtain ⟨_, hVint, hlimInt⟩ :=
      tendsto_intervalIntegral_ordered_inv_gap (T := T) hU hopen ha hV hlim hji hgap
    have hswap (W : ℝ≥0 → Fin m → ℝ) :
        (fun s : ℝ ↦ (W s.toNNReal i - W s.toNNReal j)⁻¹) =
        fun s ↦ -(W s.toNNReal j - W s.toNNReal i)⁻¹ :=
      funext fun s ↦ by rw [← neg_sub (W s.toNNReal j) (W s.toNNReal i), inv_neg]
    simp_rw [hswap, intervalIntegral.integral_neg]
    exact ⟨hVint.neg, hlimInt.neg⟩

/-- Take Dyson trajectories driven by the same forcing, with convergent initial configurations in
the open chamber and decreasing initial gaps. Their uniform limit satisfies the integral equation
from the limiting configuration, has locally integrable repulsion, and is strictly ordered for
Lebesgue-almost every positive time. -/
theorem exists_tendstoUniformly_and_eq_integral
    (hU : ∀ k, IsDysonPath m (a k) w (U k)) (hopen : ∀ k, StrictAnti (U k 0))
    (ha : Tendsto a atTop (𝓝 a₀))
    (hgap : ∀ i j : Fin m, i < j → Antitone fun k ↦ U k 0 i - U k 0 j) :
    ∃ V, TendstoUniformly U V atTop ∧
      (∀ T : ℝ≥0, ∀ᵐ s ∂volume.restrict (Ioc 0 (T : ℝ)),
        StrictAnti (V s.toNNReal)) ∧
      (∀ (t : ℝ≥0) (i : Fin m),
        IntervalIntegrable (fun s : ℝ ↦ ∑ j ∈ Finset.univ.erase i,
          (V s.toNNReal i - V s.toNNReal j)⁻¹) volume 0 t ∧
        V t i = a₀ i + w t i + ∫ s in (0 : ℝ)..t, dysonDrift m (V s.toNNReal) i) := by
  obtain ⟨V, hV⟩ := exists_tendstoUniformly hU ha
  have hVc := hV.continuous (Frequently.of_forall fun k ↦ (hU k).continuous)
  have hpoint := hV.tendsto_at
  refine ⟨V, hV, fun T ↦ ?_, fun t i ↦ ?_⟩
  · simp only [StrictAnti, ae_all_iff]
    intro i j hij
    exact (tendsto_intervalIntegral_ordered_inv_gap (T := T) hU hopen ha hVc hpoint hij hgap).1
  have hp := intervalIntegrable_and_tendsto_integral_inv_gap hU hopen ha hVc hpoint hgap t i
  have hsum : IntervalIntegrable (fun s : ℝ ↦
      ∑ j ∈ Finset.univ.erase i, (V s.toNNReal i - V s.toNNReal j)⁻¹) volume 0 t :=
    (IntervalIntegrable.sum (Finset.univ.erase i) fun j _ ↦ (hp j).1).congr
      fun _ _ ↦ by simp only [Finset.sum_apply]
  refine ⟨hsum, tendsto_nhds_unique (((continuous_apply i).tendsto _).comp (hpoint t)) ?_⟩
  simp_rw [dysonDrift_apply, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun j _ ↦ (hp j).1)]
  have hUeq (k : ℕ) : U k t i = a k i + w t i +
      (m : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
        ∫ s in (0 : ℝ)..t, (U k s.toNNReal i - U k s.toNNReal j)⁻¹ := by
    rw [(hU k).eq_integral t i]
    simp_rw [dysonDrift_apply, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun j _ ↦ (hU k).intervalIntegrable_sub_inv t i j)]
  simp_rw [Function.comp_def, hUeq]
  exact ((((continuous_apply i).tendsto _).comp ha).add_const _).add
    ((tendsto_finsetSum _ fun j _ ↦ (hp j).2).const_mul _)

end Limit
end IsDysonPath
end TauCeti.Probability
