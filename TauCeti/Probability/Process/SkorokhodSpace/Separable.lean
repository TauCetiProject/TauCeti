/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.StepPath
public import TauCeti.Probability.Process.SkorokhodSpace.Topology

import TauCeti.Topology.EMetricSpace.Truncated
import TauCeti.Topology.Order.Cadlag.Jumps

/-!
# Separability of the Skorokhod space

For a separable extended pseudometric space `E`, the càdlàg paths `ℝ≥0 → E` contain a countable
family that is dense for the Ethier–Kurtz J1 distance `TauCeti.Cadlag.j1EDist`. The proof builds
this family from the step paths with finitely many jumps, at times of a countable dense subset of
`ℝ≥0`, with values in a countable dense subset of `E`; an extended distance is first truncated at
`1` (`TauCeti.PseudoEMetricSpace.truncatedPseudoMetricSpace`), which induces the same topology and
leaves `j1EDist` unchanged. The countable dense family gives a `SeparableSpace` instance; together
with pseudometrizability, it also gives second countability by typeclass inference. Completeness
of `E` is not needed. This is the separability half of the statement that the Skorokhod space of a
complete separable extended metric space is Polish.

A path `x` is approximated as follows. Billingsley's partition lemma cuts `[0, T + 1]` into
finitely many cells on which `x` varies little; a time change of small log-slope moves the cut
points into the countable dense set of times; and the step path that jumps at the moved cut
points, with values close to those of `x` at the cut points, is J1-close to `x`. In the integral
defining `j1EDist`, a stopping time `u ≤ T` contributes little unless it lies between a cut point
and its image, and these stopping times have small total length.

## Main declarations

* `TauCeti.Cadlag.exists_countable_forall_exists_j1EDist_lt`: a countable family of càdlàg paths
  is dense for `j1EDist`. The proof takes the family to consist of step paths
  `TauCeti.Cadlag.finStepPath` of `TauCeti.Probability.Process.SkorokhodSpace.StepPath`.
* `TauCeti.Cadlag.separableSpace`: the half-line J1 space is separable for every separable
  extended pseudometric state space, whether complete or not.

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

section Approximation

variable [PseudoMetricSpace E] {v : ℕ} {p : Fin (v + 1) → ℝ≥0}

/-- Up to the horizon of a partition `0 = p 0 ≤ ⋯ ≤ p v`, a path `x` of oscillation less than `η`
on each cell `[p i, p (i + 1))` is within `η + η'` of the step path that takes, on the image under
a time change `l` of each cell, a value `a i` within `η'` of `x (p i)`. -/
private theorem dist_finStepPath_lt {x : Cadlag E} (hp0 : p 0 = 0) (hp : Monotone p) {η η' : ℝ}
    (hosc : ∀ i : Fin v, ∀ s ∈ Ico (p i.castSucc) (p i.succ), ∀ r ∈ Ico (p i.castSucc) (p i.succ),
      dist (x s) (x r) < η)
    {a : Fin (v + 1) → E} (ha : ∀ k, dist (x (p k)) (a k) < η') (l : ℝ≥0 ≃o ℝ≥0) {s : ℝ≥0}
    (hs : s < p (Fin.last v)) :
    dist (x s) (finStepPath (fun j ↦ l (p j.succ)) a (l s)) < η + η' := by
  -- The time `s` lies in the cell `[p i, p (i + 1))` that starts at the last cut point `≤ s`.
  obtain ⟨k, hk, hkmax⟩ :=
    (Finset.univ.filter fun k ↦ p k ≤ s).exists_max_image id ⟨0, by simp [hp0]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hk hkmax
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (show k ≠ Fin.last v by
    rintro rfl
    exact hk.not_gt hs)
  have hsi : s < p i.succ := lt_of_not_ge fun h ↦ (hkmax _ h).not_gt Fin.castSucc_lt_succ
  rw [finStepPath_eq_castSucc
    (fun j hj ↦ l.monotone ((hp (Fin.succ_le_castSucc_iff.2 hj)).trans hk))
    (fun j hj ↦ l.strictMono (hsi.trans_le (hp (Fin.succ_le_succ_iff.2 hj))))]
  exact (dist_triangle _ _ _).trans_lt (add_lt_add
    (hosc i s ⟨hk, hsi⟩ _ ⟨le_rfl, hk.trans_lt hsi⟩) (ha _))

/-- The step path that jumps at the images `l (p 1), …, l (p v)` is constant between `u` and
`l u` unless `u` lies between some cut point `p j` and its image `l (p j)`. -/
private theorem finStepPath_map_eq_of_forall_notMem_uIcc {l : ℝ≥0 ≃o ℝ≥0} {u : ℝ≥0}
    (hu : ∀ j : Fin v, u ∉ uIcc (p j.succ) (l (p j.succ))) (a : Fin (v + 1) → E) {t : ℝ≥0}
    (ht : t ∈ uIcc u (l u)) :
    finStepPath (fun j ↦ l (p j.succ)) a t = finStepPath (fun j ↦ l (p j.succ)) a u :=
  finStepPath_eq_of_forall_notMem_uIcc (fun j hj ↦ hu j <| by
    rcases mem_uIcc.1 hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact mem_uIcc.2 (.inl ⟨l.le_iff_le.1 h₂, h₁⟩)
    · exact mem_uIcc.2 (.inr ⟨h₂, l.le_iff_le.1 h₁⟩)) ht

/-- Under the hypotheses of `dist_finStepPath_lt`, the stopped distance at a stopping time `u`
before the horizon is at most `η + η'` unless `u` lies between a cut point `p j` and its image
`l (p j)`. -/
private theorem stoppedEDist_finStepPath_le {x : Cadlag E} (hp0 : p 0 = 0) (hp : Monotone p)
    {η η' : ℝ}
    (hosc : ∀ i : Fin v, ∀ s ∈ Ico (p i.castSucc) (p i.succ), ∀ r ∈ Ico (p i.castSucc) (p i.succ),
      dist (x s) (x r) < η)
    {a : Fin (v + 1) → E} (ha : ∀ k, dist (x (p k)) (a k) < η') (l : ℝ≥0 ≃o ℝ≥0) {u : ℝ≥0}
    (hu : u < p (Fin.last v)) (huB : ∀ j : Fin v, u ∉ uIcc (p j.succ) (l (p j.succ))) :
    stoppedEDist x (finStepPath (fun j ↦ l (p j.succ)) a) l u ≤ ENNReal.ofReal (η + η') :=
  stoppedEDist_le_of_forall_le
    (fun _ ht ↦ finStepPath_map_eq_of_forall_notMem_uIcc huB a ht)
    fun s hs ↦ by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (dist_finStepPath_lt hp0 hp hosc ha l (hs.trans_lt hu)).le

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
private theorem exists_finStepPath_j1EDist_le {S : Set ℝ≥0} (hS : Dense S) {A : Set E}
    (hA : Dense A) (x : Cadlag E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : ℕ) (r : Fin v → ℝ≥0) (a : Fin (v + 1) → E), (∀ j, r j ∈ S) ∧ (∀ k, a k ∈ A) ∧
      j1EDist x (finStepPath r a) ≤ ENNReal.ofReal ε := by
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
  have hj1 := j1EDist_le_max_of_forall_stoppedEDist_le (x := x) (l := l) (T := T)
    (c := ENNReal.ofReal (ε / 6 + ε / 6)) (MeasurableSet.iUnion fun _ ↦ measurableSet_uIcc)
    fun u hu huT huB ↦ stoppedEDist_finStepPath_le hp0 hp.monotone hosc ha l
      (hpT ▸ (Real.toNNReal_le_iff_le_coe.2 huT).trans_lt (lt_add_one T))
      fun j hj ↦ huB (mem_iUnion.2 ⟨j, by
        rw [← Real.coe_toNNReal u (le_of_lt hu)]
        rw [mem_uIcc] at hj ⊢
        exact_mod_cast hj⟩)
  have hvTδ : (v : ℝ) * (((T + 1 : ℝ≥0) : ℝ) * δ) ≤ ε / 3 := by
    rw [NNReal.coe_add, NNReal.coe_one, ← mul_assoc, mul_div_assoc',
      div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  refine hj1.trans (max_le ?_ ?_)
  · refine hl.le.trans (ENNReal.ofReal_le_ofReal ?_)
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + δ),
      div_le_self hε.le (by linarith : (1 : ℝ) ≤ 3 * (D + 1))]
  · calc _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
          add_le_add (add_le_add (ENNReal.ofReal_le_ofReal (by linarith))
            (hB.trans (ENNReal.ofReal_le_ofReal hvTδ))) (ENNReal.ofReal_le_ofReal hT)
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf

/-- The pseudometric case of `exists_countable_forall_exists_j1EDist_lt`: some countable family of
càdlàg paths is dense for `j1EDist`. -/
private theorem exists_countable_forall_exists_j1EDist_lt_of_pseudoMetricSpace
    [SeparableSpace E] :
    ∃ D : Set (Cadlag E), D.Countable ∧ ∀ x : Cadlag E, ∀ ε > 0, ∃ y ∈ D, j1EDist x y < ε := by
  obtain ⟨S, hSc, hS⟩ := exists_countable_dense ℝ≥0
  obtain ⟨A, hAc, hA⟩ := exists_countable_dense E
  have := hSc.to_subtype
  have := hAc.to_subtype
  -- The step paths with finitely many jumps at times of `S` and values in `A`.
  refine ⟨⋃ v : ℕ, range fun d : (Fin v → S) × (Fin (v + 1) → A) ↦
      finStepPath (fun j ↦ (d.1 j : ℝ≥0)) fun k ↦ (d.2 k : E),
    countable_iUnion fun _ ↦ countable_range _, fun x ε hε ↦ ?_⟩
  obtain ⟨η, -, hη, hηε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  obtain ⟨v, r, a, hr, ha, hx⟩ := exists_finStepPath_j1EDist_le hS hA x (ENNReal.ofReal_pos.1 hη)
  exact ⟨_, mem_iUnion.2 ⟨v, (fun j ↦ ⟨r j, hr j⟩, fun k ↦ ⟨a k, ha k⟩), rfl⟩, hx.trans_lt hηε⟩

end Approximation

/-- The J1 distance computed from `truncatedPseudoMetricSpace E` agrees with the original one:
both truncate the state distance before taking the supremum. -/
private theorem j1EDist_truncatedPseudoMetricSpace [instE : PseudoEMetricSpace E] (x y : Cadlag E) :
    @j1EDist E (PseudoEMetricSpace.truncatedPseudoMetricSpace E).toPseudoEMetricSpace x y =
      j1EDist x y := by
  let tE := PseudoEMetricSpace.truncatedPseudoMetricSpace E
  have hdist (a b : E) :
      @edist E tE.toPseudoEMetricSpace.toEDist a b = min (edist a b) 1 := by
    let _ : PseudoMetricSpace E := tE
    rw [edist_dist, PseudoEMetricSpace.truncatedPseudoMetricSpace_dist,
      ENNReal.ofReal_toReal (by simp)]
  have hmin (d : ℝ≥0∞) : min 1 (min d 1) = min 1 d := by
    rw [min_comm d 1, ← min_assoc, min_self]
  have hstop (l : ℝ≥0 ≃o ℝ≥0) (u : ℝ≥0) :
      @stoppedEDist E tE.toPseudoEMetricSpace x y l u = stoppedEDist x y l u := by
    have heq (t : ℝ≥0) :
        min 1 (@edist E tE.toPseudoEMetricSpace.toEDist (x (min t u)) (y (min (l t) u))) =
          min 1 (edist (x (min t u)) (y (min (l t) u))) := by rw [hdist, hmin]
    apply le_antisymm
    · exact (@stoppedEDist_le_iff E tE.toPseudoEMetricSpace x y l u _).2 fun t ↦
        (heq t).le.trans (min_one_edist_le_stoppedEDist x y l u t)
    · exact (@stoppedEDist_le_iff E instE x y l u _).2 fun t ↦
        (heq t).ge.trans (@min_one_edist_le_stoppedEDist E tE.toPseudoEMetricSpace x y l u t)
  simp only [j1EDist_def, hstop]

/-- **Separability of the Skorokhod space.** For a separable extended pseudometric space `E`, some
countable family of càdlàg paths `ℝ≥0 → E` is dense for the Ethier–Kurtz J1 distance: every path
is within any `ε > 0` of a member of the family. -/
theorem exists_countable_forall_exists_j1EDist_lt [PseudoEMetricSpace E] [SeparableSpace E] :
    ∃ D : Set (Cadlag E), D.Countable ∧ ∀ x : Cadlag E, ∀ ε > 0, ∃ y ∈ D, j1EDist x y < ε := by
  -- The truncated pseudometric induces the topology of `E` (`PseudoMetricSpace.ofDistTopology`),
  -- so its càdlàg paths are the same type `Cadlag E`.
  let _ : PseudoMetricSpace E := PseudoEMetricSpace.truncatedPseudoMetricSpace E
  obtain ⟨D, hDc, hD⟩ := exists_countable_forall_exists_j1EDist_lt_of_pseudoMetricSpace (E := E)
  refine ⟨D, hDc, fun x ε hε ↦ ?_⟩
  obtain ⟨y, hyD, hxy⟩ := hD x ε hε
  exact ⟨y, hyD, by rwa [j1EDist_truncatedPseudoMetricSpace] at hxy⟩

/-- The half-line J1 space is separable for a separable extended pseudometric state space. -/
instance separableSpace [PseudoEMetricSpace E] [SeparableSpace E] : SeparableSpace (Cadlag E) := by
  obtain ⟨D, hDc, hD⟩ := exists_countable_forall_exists_j1EDist_lt (E := E)
  exact ⟨⟨D, hDc, fun x ↦ (mem_closure_iff_nhds_basis (nhds_basis_j1EDist x)).2 (hD x)⟩⟩

end Cadlag

end TauCeti
