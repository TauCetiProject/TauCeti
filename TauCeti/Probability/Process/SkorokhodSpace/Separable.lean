/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.J1EDist

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Topology.Order.Cadlag.Jumps

/-!
# Separability of the Skorokhod space

For a separable pseudometric space `E`, the càdlàg paths `ℝ≥0 → E` contain a countable family
that is dense for the Ethier–Kurtz J1 distance `TauCeti.Cadlag.j1EDist`: the step paths with
finitely many jumps, at times of a countable dense subset of `ℝ≥0`, with values in a countable
dense subset of `E`. Completeness of `E` is not needed. This is the separability half of the
statement that the Skorokhod space of a complete separable metric space is Polish.

A path `x` is approximated as follows. Billingsley's partition lemma cuts `[0, T + 1]` into
finitely many cells on which `x` varies little; a time change of small log-slope moves the cut
points into the countable dense set of times; and the step path that jumps at the moved cut
points, with values close to those of `x` at the cut points, is J1-close to `x`. In the integral
defining `j1EDist`, a stopping time `u ≤ T` contributes little unless it lies between a cut point
and its image, and these stopping times have small total length.

## Main declarations

* `TauCeti.Cadlag.exists_countable_forall_exists_j1EDist_lt`: a countable family of càdlàg paths
  is dense for `j1EDist`.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, Theorem 5.6, p. 121, and its proof, p. 122.
* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §12,
  Lemma 1, p. 122.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal Topology

namespace TauCeti

namespace Cadlag

variable {E : Type*}

section StepPath

variable {v : ℕ} {r : Fin v → ℝ≥0} {a : Fin (v + 1) → E}

/-- The step function with values `a 0, …, a v` and jump times `r 0, …, r (v - 1)`: at time `t`
it takes the value `a k`, where `k` is the number of jump times at most `t`. -/
private noncomputable def stepFun (r : Fin v → ℝ≥0) (a : Fin (v + 1) → E) (t : ℝ≥0) : E :=
  a ⟨(Finset.univ.filter fun j ↦ r j ≤ t).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin v))⟩

/-- The step function takes the same value at two times that have the same jump times before
them. -/
private theorem stepFun_congr {t t' : ℝ≥0} (h : ∀ j, r j ≤ t ↔ r j ≤ t') :
    stepFun r a t = stepFun r a t' := by
  unfold stepFun
  congr 2
  exact congrArg Finset.card (Finset.filter_congr fun j _ ↦ h j)

/-- Between the jump times `r (i - 1)` and `r i`, the step function takes the value `a i`. -/
private theorem stepFun_eq_castSucc {t : ℝ≥0} {i : Fin v} (h₁ : ∀ j < i, r j ≤ t)
    (h₂ : ∀ j, i ≤ j → t < r j) : stepFun r a t = a i.castSucc := by
  have hfilter : (Finset.univ.filter fun j ↦ r j ≤ t) = Finset.Iio i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact ⟨fun hj ↦ lt_of_not_ge fun hij ↦ (h₂ j hij).not_ge hj, h₁ j⟩
  unfold stepFun
  congr 1
  ext
  simp [hfilter]

/-- The step function is constant on an interval containing none of its jump times. -/
private theorem stepFun_eq_of_forall_notMem_uIcc {u w t : ℝ≥0} (h : ∀ j, r j ∉ uIcc u w)
    (ht : t ∈ uIcc u w) : stepFun r a t = stepFun r a u :=
  stepFun_congr fun j ↦ by
    simp only [uIcc, mem_Icc, not_and_or, not_le] at h ht
    rcases h j with hj | hj
    · exact iff_of_true (hj.trans_le ht.1).le (hj.trans_le inf_le_left).le
    · exact iff_of_false (not_le.2 (ht.2.trans_lt hj)) (not_le.2 (le_sup_left.trans_lt hj))

/-- The step function is càdlàg: near each time, on either side, the jump times before the
current time do not change. -/
private theorem isCadlag_stepFun [TopologicalSpace E] (r : Fin v → ℝ≥0) (a : Fin (v + 1) → E) :
    IsCadlag (stepFun r a) where
  isRightContinuous t := by
    have hright : ∀ j, ∀ᶠ s in 𝓝[>] t, (r j ≤ t ↔ r j ≤ s) := fun j ↦ by
      rcases le_or_gt (r j) t with h | h
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact iff_of_true h (h.trans (le_of_lt hs))
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with s hs
        exact iff_of_false (not_le.2 h) (not_le.2 hs)
    refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
    filter_upwards [eventually_all.2 hright] with s hs
    exact (stepFun_congr hs).symm
  tendsto_nhdsLT t := by
    rcases (𝓝[<] t).eq_or_neBot with h | h
    · exact ⟨a 0, h ▸ tendsto_bot⟩
    have hleft : ∀ j, ∀ᶠ s in 𝓝[<] t, (r j ≤ s ↔ r j < t) := fun j ↦ by
      rcases lt_or_ge (r j) t with h | h
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with s hs
        exact iff_of_true hs.le h
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact iff_of_false (not_le.2 (mem_Iio.1 hs |>.trans_le h)) (not_lt.2 h)
    obtain ⟨s₀, hs₀⟩ := (eventually_all.2 hleft).exists
    refine ⟨stepFun r a s₀, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_all.2 hleft] with s hs
    exact stepFun_congr fun j ↦ (hs₀ j).trans (hs j).symm

/-- The càdlàg step path with values `a 0, …, a v` and jump times `r 0, …, r (v - 1)`. -/
private noncomputable def stepPath [TopologicalSpace E] (r : Fin v → ℝ≥0) (a : Fin (v + 1) → E) :
    Cadlag E :=
  ⟨stepFun r a, isCadlag_stepFun r a⟩

/-- The step path evaluates to the step function. -/
private theorem stepPath_apply [TopologicalSpace E] (r : Fin v → ℝ≥0) (a : Fin (v + 1) → E)
    (t : ℝ≥0) : stepPath r a t = stepFun r a t :=
  (rfl)

end StepPath

/-- The integral term of `j1EDist` is at most `c + volume B + exp (-T)` if `stoppedEDist` is at
most `c` at the stopping times `u ∈ (0, T]` outside a measurable set `B`. -/
private theorem lintegral_exp_neg_mul_stoppedEDist_le [PseudoEMetricSpace E] {x y : Cadlag E}
    {l : ℝ≥0 ≃o ℝ≥0} {T : ℝ} {c : ℝ≥0∞} {B : Set ℝ} (hB : MeasurableSet B)
    (h : ∀ u : ℝ, 0 < u → u ≤ T → u ∉ B → stoppedEDist x y l u.toNNReal ≤ c) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * stoppedEDist x y l u.toNNReal ≤
      c + volume B + ENNReal.ofReal (Real.exp (-T)) := by
  set g : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (Real.exp (-u))
  have hg : Measurable g := by fun_prop
  have hint : ∫⁻ u in Ioi (0 : ℝ), g u = 1 := by
    simpa [g] using lintegral_Ioi_ofReal_exp_neg_mul one_pos
  -- Bound the integrand by `c` away from `B`, by `1` on `B`, and by `exp (-u)` after `T`.
  calc _ ≤ ∫⁻ u in Ioi (0 : ℝ), (c * g u + B.indicator 1 u + (Ioi T).indicator g u) := by
        refine setLIntegral_mono (by fun_prop (disch := measurability)) fun u hu ↦ ?_
        have hg1 : g u ≤ 1 := ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2
          (neg_nonpos.2 (le_of_lt hu)))
        by_cases huB : u ∈ B
        · calc g u * _ ≤ 1 := mul_le_one' hg1 (stoppedEDist_le_one x y l _)
            _ ≤ _ := by
              rw [indicator_of_mem huB, Pi.one_apply]
              exact le_add_right (le_add_left le_rfl)
        by_cases huT : T < u
        · calc g u * _ ≤ g u := mul_le_of_le_one_right' (stoppedEDist_le_one x y l _)
            _ ≤ _ := by simp [huT]
        · calc g u * _ ≤ g u * c := mul_le_mul_right (h u hu (not_lt.1 huT) huB) _
            _ ≤ _ := by rw [mul_comm]; exact le_self_add.trans le_self_add
    _ ≤ c + volume B + ENNReal.ofReal (Real.exp (-T)) := by
        rw [lintegral_add_left (by fun_prop (disch := measurability)),
          lintegral_add_left (by fun_prop), lintegral_const_mul _ hg]
        gcongr
        · exact mul_le_of_le_one_right' hint.le
        · rw [lintegral_indicator_one hB]
          exact Measure.restrict_apply_le _ _
        · calc _ ≤ ∫⁻ u, (Ioi T).indicator g u := setLIntegral_le_lintegral _ _
            _ = ∫⁻ u in Ioi T, g u := lintegral_indicator measurableSet_Ioi _
            _ = _ := by
              rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi T)
                (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), integral_exp_neg_Ioi]

section Approximation

variable [PseudoMetricSpace E] {v : ℕ} {p : Fin (v + 1) → ℝ≥0}

/-- Up to the horizon of a partition `0 = p 0 ≤ ⋯ ≤ p v`, a path `x` of oscillation less than `η`
on each cell `[p i, p (i + 1))` is within `η + η'` of the step path that takes, on the image under
a time change `l` of each cell, a value `a i` within `η'` of `x (p i)`. -/
private theorem dist_stepPath_lt {x : Cadlag E} (hp0 : p 0 = 0) (hp : Monotone p) {η η' : ℝ}
    (hosc : ∀ i : Fin v, ∀ s ∈ Ico (p i.castSucc) (p i.succ), ∀ r ∈ Ico (p i.castSucc) (p i.succ),
      dist (x s) (x r) < η)
    {a : Fin (v + 1) → E} (ha : ∀ k, dist (x (p k)) (a k) < η') (l : ℝ≥0 ≃o ℝ≥0) {s : ℝ≥0}
    (hs : s < p (Fin.last v)) :
    dist (x s) (stepPath (fun j ↦ l (p j.succ)) a (l s)) < η + η' := by
  -- The time `s` lies in the cell `[p i, p (i + 1))` that starts at the last cut point `≤ s`.
  obtain ⟨k, hk, hkmax⟩ :=
    (Finset.univ.filter fun k ↦ p k ≤ s).exists_max_image id ⟨0, by simp [hp0]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hk hkmax
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (show k ≠ Fin.last v by
    rintro rfl
    exact hk.not_gt hs)
  have hsi : s < p i.succ := lt_of_not_ge fun h ↦ (hkmax _ h).not_gt Fin.castSucc_lt_succ
  rw [stepPath_apply, stepFun_eq_castSucc
    (fun j hj ↦ l.monotone ((hp (Fin.succ_le_castSucc_iff.2 hj)).trans hk))
    (fun j hj ↦ l.strictMono (hsi.trans_le (hp (Fin.succ_le_succ_iff.2 hj))))]
  exact (dist_triangle _ _ _).trans_lt (add_lt_add
    (hosc i s ⟨hk, hsi⟩ _ ⟨le_rfl, hk.trans_lt hsi⟩) (ha _))

/-- The step path that jumps at the images `l (p 1), …, l (p v)` is constant between `u` and
`l u` unless `u` lies between some cut point `p j` and its image `l (p j)`. -/
private theorem stepPath_eq_of_forall_notMem_uIcc {l : ℝ≥0 ≃o ℝ≥0} {u : ℝ≥0}
    (hu : ∀ j : Fin v, u ∉ uIcc (p j.succ) (l (p j.succ))) (a : Fin (v + 1) → E) {t : ℝ≥0}
    (ht : t ∈ uIcc u (l u)) :
    stepPath (fun j ↦ l (p j.succ)) a t = stepPath (fun j ↦ l (p j.succ)) a u :=
  stepFun_eq_of_forall_notMem_uIcc (fun j hj ↦ hu j <| by
    rcases mem_uIcc.1 hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact mem_uIcc.2 (.inl ⟨l.le_iff_le.1 h₂, h₁⟩)
    · exact mem_uIcc.2 (.inr ⟨h₂, l.le_iff_le.1 h₁⟩)) ht

/-- Under the hypotheses of `dist_stepPath_lt`, the stopped distance at a stopping time `u` before
the horizon is at most `η + η'` unless `u` lies between a cut point `p j` and its image
`l (p j)`. -/
private theorem stoppedEDist_stepPath_le {x : Cadlag E} (hp0 : p 0 = 0) (hp : Monotone p)
    {η η' : ℝ}
    (hosc : ∀ i : Fin v, ∀ s ∈ Ico (p i.castSucc) (p i.succ), ∀ r ∈ Ico (p i.castSucc) (p i.succ),
      dist (x s) (x r) < η)
    {a : Fin (v + 1) → E} (ha : ∀ k, dist (x (p k)) (a k) < η') (l : ℝ≥0 ≃o ℝ≥0) {u : ℝ≥0}
    (hu : u < p (Fin.last v)) (huB : ∀ j : Fin v, u ∉ uIcc (p j.succ) (l (p j.succ))) :
    stoppedEDist x (stepPath (fun j ↦ l (p j.succ)) a) l u ≤ ENNReal.ofReal (η + η') :=
  stoppedEDist_le_of_forall_le (fun _ ht ↦ stepPath_eq_of_forall_notMem_uIcc huB a ht)
    fun s hs ↦ by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (dist_stepPath_lt hp0 hp hosc ha l (hs.trans_lt hu)).le

/-- A time change of log-slope at most `log (1 + δ)` moves each of `v` times `q j ≤ T` by at most
`T δ`, so the intervals between them and their images have total length at most `v T δ`. -/
private theorem volume_iUnion_uIcc_le (q : Fin v → ℝ≥0) {T : ℝ≥0} (hq : ∀ j, q j ≤ T)
    {l : ℝ≥0 ≃o ℝ≥0} {δ : ℝ} (hδ : 0 < δ) (hl : l.logSlope ≤ ENNReal.ofReal (Real.log (1 + δ))) :
    volume (⋃ j, uIcc (q j : ℝ) (l (q j))) ≤ ENNReal.ofReal (v * (T * δ)) := by
  have hexp : Real.exp l.logSlope.toReal ≤ 1 + δ := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < 1 + δ)]
    exact Real.exp_le_exp.2 (ENNReal.toReal_le_of_le_ofReal
      (Real.log_nonneg (by linarith)) hl)
  have hfin : l.logSlope ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl
  calc _ ≤ ∑ j, volume (uIcc (q j : ℝ) (l (q j))) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin v, ENNReal.ofReal (T * δ) := Finset.sum_le_sum fun j _ ↦ by
        rw [Real.volume_interval]
        refine ENNReal.ofReal_le_ofReal ((l.abs_sub_le_mul_exp_logSlope hfin (q j)).trans ?_)
        exact mul_le_mul (NNReal.coe_le_coe.2 (hq j)) (by linarith) (by
          linarith [Real.add_one_le_exp l.logSlope.toReal, ENNReal.toReal_nonneg (a := l.logSlope)])
          T.coe_nonneg
    _ = _ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg v)]

/-- Every path is within `ε` in `j1EDist` of a step path with finitely many jumps, at times of
a dense set `S`, and with values in a dense set `A`. -/
private theorem exists_stepPath_j1EDist_le {S : Set ℝ≥0} (hS : Dense S) {A : Set E}
    (hA : Dense A) (x : Cadlag E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : ℕ) (r : Fin v → ℝ≥0) (a : Fin (v + 1) → E), (∀ j, r j ∈ S) ∧ (∀ k, a k ∈ A) ∧
      j1EDist x (stepPath r a) ≤ ENNReal.ofReal ε := by
  -- A horizon `T` with `exp (-T) ≤ ε / 3`.
  set T : ℝ≥0 := (Real.log (3 / ε)).toNNReal
  have hT : Real.exp (-T) ≤ ε / 3 :=
    calc Real.exp (-T) ≤ Real.exp (-Real.log (3 / ε)) :=
          Real.exp_le_exp.2 (neg_le_neg (Real.le_coe_toNNReal _))
      _ = ε / 3 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  -- Cut `[0, T + 1]` into cells of oscillation less than `ε / 6`, and pick values in `A`.
  obtain ⟨v, p, hp0, hpT, hp, hosc⟩ :=
    x.isCadlag.exists_partition_dist_lt (ε := ε / 6) (by positivity) (T + 1)
  choose a haA ha using fun k ↦ hA.exists_dist_lt (x (p k)) (by positivity : 0 < ε / 6)
  -- Move the cut points into `S` by a time change of log-slope less than `log (1 + δ)`.
  set D : ℝ := v * ((T : ℝ) + 1)
  have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg v) (by positivity)
  set δ : ℝ := ε / (3 * (D + 1))
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨l, hl, hlS⟩ := OrderIso.exists_logSlope_lt_forall_apply_mem hS
    (Finset.univ.image fun j : Fin v ↦ p j.succ)
    (by simpa [hp0] using fun j : Fin v ↦ hp (Fin.succ_pos j))
    (ENNReal.ofReal_pos.2 (Real.log_pos (lt_add_of_pos_right 1 hδ)))
  refine ⟨v, fun j ↦ l (p j.succ), a, fun j ↦ hlS _ (by simp), haA, ?_⟩
  -- Only the stopping times between a cut point and its image, of total length at most
  -- `v (T + 1) δ ≤ ε / 3`, contribute more than `ε / 3` to the integral term.
  have hB := volume_iUnion_uIcc_le (fun j : Fin v ↦ p j.succ) (T := T + 1)
    (fun j ↦ hpT ▸ hp.monotone (Fin.le_last _)) hδ hl.le
  have hint := lintegral_exp_neg_mul_stoppedEDist_le (x := x) (l := l) (T := T)
    (c := ENNReal.ofReal (ε / 6 + ε / 6)) (MeasurableSet.iUnion fun _ ↦ measurableSet_uIcc)
    fun u hu huT huB ↦ stoppedEDist_stepPath_le hp0 hp.monotone hosc ha l
      (hpT ▸ (Real.toNNReal_le_iff_le_coe.2 huT).trans_lt (lt_add_one T))
      fun j hj ↦ huB (mem_iUnion.2 ⟨j, by
        rw [← Real.coe_toNNReal u (le_of_lt hu)]
        rw [mem_uIcc] at hj ⊢
        exact_mod_cast hj⟩)
  have hvTδ : (v : ℝ) * (((T + 1 : ℝ≥0) : ℝ) * δ) ≤ ε / 3 := by
    rw [NNReal.coe_add, NNReal.coe_one, ← mul_assoc, mul_div_assoc',
      div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  refine (j1EDist_le x _ l).trans (max_le ?_ ?_)
  · refine hl.le.trans (ENNReal.ofReal_le_ofReal ?_)
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + δ),
      div_le_self hε.le (by linarith : (1 : ℝ) ≤ 3 * (D + 1))]
  · refine hint.trans ?_
    calc _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
          add_le_add (add_le_add (ENNReal.ofReal_le_ofReal (by linarith))
            (hB.trans (ENNReal.ofReal_le_ofReal hvTδ))) (ENNReal.ofReal_le_ofReal hT)
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf

/-- **Separability of the Skorokhod space.** For a separable pseudometric space `E`, some countable
family of càdlàg paths `ℝ≥0 → E` is dense for the Ethier–Kurtz J1 distance: every path is within
any `ε > 0` of a member of the family. -/
theorem exists_countable_forall_exists_j1EDist_lt [SeparableSpace E] :
    ∃ D : Set (Cadlag E), D.Countable ∧ ∀ x : Cadlag E, ∀ ε > 0, ∃ y ∈ D, j1EDist x y < ε := by
  obtain ⟨S, hSc, hS⟩ := exists_countable_dense ℝ≥0
  obtain ⟨A, hAc, hA⟩ := exists_countable_dense E
  have := hSc.to_subtype
  have := hAc.to_subtype
  -- The step paths with finitely many jumps at times of `S` and values in `A`.
  refine ⟨⋃ v : ℕ, range fun d : (Fin v → S) × (Fin (v + 1) → A) ↦
      stepPath (fun j ↦ (d.1 j : ℝ≥0)) fun k ↦ (d.2 k : E),
    countable_iUnion fun _ ↦ countable_range _, fun x ε hε ↦ ?_⟩
  obtain ⟨η, -, hη, hηε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  obtain ⟨v, r, a, hr, ha, hx⟩ := exists_stepPath_j1EDist_le hS hA x (ENNReal.ofReal_pos.1 hη)
  exact ⟨_, mem_iUnion.2 ⟨v, (fun j ↦ ⟨r j, hr j⟩, fun k ↦ ⟨a k, ha k⟩), rfl⟩, hx.trans_lt hηε⟩

end Approximation

end Cadlag

end TauCeti
