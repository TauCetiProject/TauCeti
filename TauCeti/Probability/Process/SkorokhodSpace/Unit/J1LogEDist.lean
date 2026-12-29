/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.LogSlope.Unit
public import TauCeti.Probability.Process.SkorokhodSpace.Unit.Basic
import TauCeti.Probability.Process.SkorokhodSpace.LogSlope.Interpolation
import TauCeti.Probability.Process.SkorokhodSpace.Unit.Restriction
import TauCeti.Topology.EMetricSpace.Basic
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.Cadlag.UniformLimit
import TauCeti.Topology.UnitInterval.NNReal
import TauCeti.Topology.UnitInterval.OrderIso
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Billingsley's complete metric on càdlàg paths of the unit interval

The J1 metric `d` of `D([0,1]; E)` measures time changes by their uniform displacement. It is not
complete, except in trivial cases (`TauCeti.CadlagUnit.completeSpace_iff_subsingleton`). Billingsley
replaces the displacement of a time change `r` by its log-slope
`γ(r) = sup_{t < s} |log ((r s - r t) / (s - t))|` (`OrderIso.unitLogSlope`), which gives

`d°(f, g) = inf_r max (γ(r)) (sup_t ρ(f t, g (r t)))`.

This is `TauCeti.CadlagUnit.j1LogEDist`. It defines the same topology as `d`, and it is complete
exactly when the state space `E` is. It is defined for an extended pseudometric space `E`, and is
finite when the distances of `E` are (`TauCeti.CadlagUnit.j1LogEDist_ne_top`).

The instances on `TauCeti.CadlagUnit E` use the distance `d`. The structures given by `d°` are not
instances, so that the two distances do not compete; they are meant for local use, where
completeness is needed.

## Main declarations

* `TauCeti.CadlagUnit.j1LogEDist`: Billingsley's distance `d°`.
* `TauCeti.CadlagUnit.edist_le_exp_j1LogEDist_sub_one`: the comparison `d ≤ exp d° - 1`.
* `TauCeti.CadlagUnit.tendsto_iff_j1LogEDist_tendsto_zero`: J1 convergence is convergence for `d°`.
* `TauCeti.CadlagUnit.nhds_basis_j1LogEDist`: the balls of `d°` are a basis of J1 neighborhoods.
* `TauCeti.CadlagUnit.j1LogPseudoEMetricSpace`, `TauCeti.CadlagUnit.j1LogEMetricSpace`: the
  (pseudo-)emetric structures with distance `d°`.
* `TauCeti.CadlagUnit.j1LogPseudoEMetricSpace_toTopologicalSpace`: their topology is the J1
  topology.
* `TauCeti.CadlagUnit.completeSpace_j1LogPseudoEMetricSpace_iff`: `d°` is complete exactly when `E`
  is.
* `TauCeti.CadlagUnit.exists_tendsto_j1LogEDist_of_cauchy`: if `E` is complete, Cauchy sequences for
  `d°` converge.

## Implementation notes

The time changes are extended to the half-line by the identity after time `1`. This gives access to
the interpolation of time changes at finitely many times
(`Finset.exists_tendsto_logSlope_eqOn`), for the equivalence of the distances, and to the infinite
composites of time changes with summable log-slopes
(`OrderIso.exists_eq_trans_of_tsum_logSlope_ne_top`), for completeness.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §12,
  pp. 125–128, Theorems 12.1 and 12.2.
* The proof of completeness follows the one on the half-line in
  `TauCeti.Probability.Process.SkorokhodSpace.Complete`, which adapts S. N. Ethier and T. G. Kurtz,
  *Markov Processes: Characterization and Convergence*, Wiley, 1986, Chapter 3, Theorem 5.6,
  pp. 121–122, and `BGW/Skorokhod/CompleteMetricCompleteness.lean` of I. Kortchemski,
  *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean.
-/

public section

open Filter Set TauCeti.Cadlag Topology unitInterval
open scoped ENNReal NNReal

namespace TauCeti.CadlagUnit

variable {E : Type*}

section PseudoEMetric

variable [PseudoEMetricSpace E] {f g : CadlagUnit E} {c : ℝ≥0∞}

/-- Billingsley's distance `d°(f, g) = inf_r max (γ(r)) (sup_t ρ(f t, g (r t)))` on càdlàg paths of
the unit interval, where `r` ranges over the order automorphisms of `[0,1]` and `γ(r)` is the
log-slope `OrderIso.unitLogSlope`. -/
noncomputable def j1LogEDist (f g : CadlagUnit E) : ℝ≥0∞ :=
  ⨅ r : I ≃o I, max r.unitLogSlope (⨆ t, edist (f t) (g (r t)))

/-- The formula for the distance `j1LogEDist`. -/
theorem j1LogEDist_def (f g : CadlagUnit E) :
    j1LogEDist f g = ⨅ r : I ≃o I, max r.unitLogSlope (⨆ t, edist (f t) (g (r t))) := (rfl)

/-- Any time change bounds `j1LogEDist`. -/
theorem j1LogEDist_le_of_orderIso (r : I ≃o I) (hr : r.unitLogSlope ≤ c)
    (h : ∀ t, edist (f t) (g (r t)) ≤ c) : j1LogEDist f g ≤ c :=
  (iInf_le _ r).trans (max_le hr (iSup_le h))

/-- A strict bound on `j1LogEDist` is realized by a time change. -/
theorem j1LogEDist_lt_iff :
    j1LogEDist f g < c ↔
      ∃ r : I ≃o I, r.unitLogSlope < c ∧ ⨆ t, edist (f t) (g (r t)) < c := by
  simp only [j1LogEDist, iInf_lt_iff, max_lt_iff]

/-- The distance `j1LogEDist` is at most the uniform one. -/
theorem j1LogEDist_le_of_forall_edist_le (h : ∀ t, edist (f t) (g t) ≤ c) : j1LogEDist f g ≤ c :=
  j1LogEDist_le_of_orderIso (.refl I) (by simp) h

/-- A path is at distance zero from itself. -/
@[simp] theorem j1LogEDist_self (f : CadlagUnit E) : j1LogEDist f f = 0 :=
  nonpos_iff_eq_zero.1 (j1LogEDist_le_of_forall_edist_le (by simp))

private theorem j1LogEDist_comm_le (f g : CadlagUnit E) : j1LogEDist g f ≤ j1LogEDist f g := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  obtain ⟨r, hr, hfg⟩ := j1LogEDist_lt_iff.1 hc
  refine j1LogEDist_le_of_orderIso r.symm (r.unitLogSlope_symm.trans_le hr.le) fun t ↦ ?_
  simpa [edist_comm] using iSup_le_iff.1 hfg.le (r.symm t)

/-- The distance `j1LogEDist` is symmetric. -/
theorem j1LogEDist_comm (f g : CadlagUnit E) : j1LogEDist f g = j1LogEDist g f :=
  le_antisymm (j1LogEDist_comm_le g f) (j1LogEDist_comm_le f g)

/-- The triangle inequality for `j1LogEDist`. -/
theorem j1LogEDist_triangle (f g h : CadlagUnit E) :
    j1LogEDist f h ≤ j1LogEDist f g + j1LogEDist g h :=
  ENNReal.le_iInf_add_iInf fun r s ↦ j1LogEDist_le_of_orderIso (r.trans s)
    ((r.unitLogSlope_trans_le s).trans (add_le_add (le_max_left _ _) (le_max_left _ _))) fun t ↦
      (edist_triangle _ (g (r t)) _).trans <| add_le_add
        ((le_iSup (fun t ↦ edist (f t) (g (r t))) t).trans (le_max_right _ _))
        ((le_iSup (fun t ↦ edist (g t) (h (s t))) (r t)).trans (le_max_right _ _))

/-- **Comparison of Billingsley's two distances.** If `d° = j1LogEDist f g` is finite, then the J1
distance satisfies `d(f, g) ≤ exp d° - 1`. -/
theorem edist_le_exp_j1LogEDist_sub_one (h : j1LogEDist f g ≠ ∞) :
    edist f g ≤ ENNReal.ofReal (Real.exp (j1LogEDist f g).toReal - 1) := by
  have hlim : Tendsto (fun c : ℝ≥0∞ ↦ ENNReal.ofReal (Real.exp c.toReal - 1))
      (𝓝[>] j1LogEDist f g) (𝓝 (ENNReal.ofReal (Real.exp (j1LogEDist f g).toReal - 1))) :=
    ENNReal.tendsto_ofReal (((ENNReal.tendsto_toReal h).mono_left nhdsWithin_le_nhds).rexp.sub_const
      1)
  have : (𝓝[>] j1LogEDist f g).NeBot := nhdsGT_neBot_of_exists_gt ⟨∞, h.lt_top⟩
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT h.lt_top] with c hc
  obtain ⟨r, hr, hfg⟩ := j1LogEDist_lt_iff.1 hc.1
  refine edist_le_of_orderIso r (fun t ↦ ?_) fun t ↦ ?_
  · rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal ((r.dist_apply_le_exp_unitLogSlope_sub_one hr.ne_top t).trans
      (sub_le_sub_right (Real.exp_le_exp.2 (ENNReal.toReal_mono hc.2.ne hr.le)) 1))
  · refine (iSup_le_iff.1 hfg.le t).trans (ENNReal.le_ofReal_iff_toReal_le hc.2.ne ?_ |>.2 ?_)
    · exact sub_nonneg.2 (Real.one_le_exp ENNReal.toReal_nonneg)
    · linarith [Real.add_one_le_exp c.toReal]

/-- Paths are at `j1LogEDist` zero exactly when their values at each time are at distance zero. -/
theorem j1LogEDist_eq_zero_iff_forall : j1LogEDist f g = 0 ↔ ∀ t, edist (f t) (g t) = 0 := by
  refine ⟨fun h ↦ edist_apply_eq_zero ?_, fun h ↦ nonpos_iff_eq_zero.1
    (j1LogEDist_le_of_forall_edist_le fun t ↦ (h t).le)⟩
  simpa [h] using edist_le_exp_j1LogEDist_sub_one (f := f) (g := g) (by simp [h])

/-- The initial values of two paths are at most `j1LogEDist` apart. -/
theorem edist_apply_zero_le_j1LogEDist (f g : CadlagUnit E) :
    edist (f 0) (g 0) ≤ j1LogEDist f g :=
  le_iInf fun r ↦ le_max_of_le_right <| by
    have h0 : r 0 = 0 := r.map_bot
    simpa only [h0] using le_iSup (fun t ↦ edist (f t) (g (r t))) 0

/-- The final values of two paths are at most `j1LogEDist` apart. -/
theorem edist_apply_one_le_j1LogEDist (f g : CadlagUnit E) :
    edist (f 1) (g 1) ≤ j1LogEDist f g :=
  le_iInf fun r ↦ le_max_of_le_right <| by
    have h1 : r 1 = 1 := r.map_top
    simpa only [h1] using le_iSup (fun t ↦ edist (f t) (g (r t))) 1

/-- The distance `j1LogEDist` between constant paths is that of their values. -/
@[simp] theorem j1LogEDist_const_const (a b : E) : j1LogEDist (const a) (const b) = edist a b :=
  le_antisymm (j1LogEDist_le_of_forall_edist_le fun _ ↦ by simp)
    (by simpa using edist_apply_zero_le_j1LogEDist (const a) (const b))

/-- J1 convergence implies convergence for `j1LogEDist`. The time changes that realize J1
convergence are replaced by others of small log-slope which agree with them at finitely many times,
the cuts of a partition of small oscillation of the limit. -/
private theorem tendsto_j1LogEDist {ι : Type*} {l : Filter ι} {x : ι → CadlagUnit E}
    {y : CadlagUnit E} (h : Tendsto x l (𝓝 y)) :
    Tendsto (fun i ↦ j1LogEDist y (x i)) l (𝓝 0) := by
  classical
  obtain ⟨r, hr, hx⟩ := tendsto_iff_exists_orderIso.1 h
  choose φ hφ hφ1 using fun i ↦ (r i).exists_extend_unitInterval
  have hφt (t : ℝ≥0) : Tendsto (fun i ↦ φ i t) l (𝓝 t) := by
    rcases le_total 1 t with ht | ht
    · simpa only [hφ1 _ t ht] using tendsto_const_nhds
    obtain ⟨s, rfl⟩ := mem_range_toNNReal.2 ht
    simp only [hφ]
    exact (toNNReal_continuous.tendsto s).comp (tendsto_iff_edist_tendsto_0.2
      (tendsto_nhds_bot_mono' hr fun i ↦ le_iSup (fun s ↦ edist (r i s) s) s))
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨F, hF⟩ := exists_finset_edist_le_of_eqOn (extendUnit y) 1 (ENNReal.half_pos hε.ne')
  obtain ⟨m, hm, he⟩ := (insert 1 F).exists_tendsto_logSlope_eqOn (r := φ) fun t _ ↦ hφt t
  have hm1 (i : ι) : m i 1 = 1 := (he i (by simp)).trans (hφ1 i 1 le_rfl)
  choose q hq using fun i ↦ (m i).exists_restrict_unitInterval (hm1 i)
  simp only [one_mul] at hq
  filter_upwards [hm.eventually_le_const hε, hx.eventually_le_const (ENNReal.half_pos hε.ne')]
    with i hmi hxi
  refine j1LogEDist_le_of_orderIso (q i)
    ((OrderIso.unitLogSlope_le_logSlope fun s ↦ (hq i s).symm).trans hmi) fun t ↦ ?_
  -- The time `(r i)⁻¹ (q i t)` lies in the same cell of the partition as `t`.
  have hs : (φ i).symm (m i (toNNReal t)) = toNNReal ((r i).symm (q i t)) := by
    rw [(φ i).symm_apply_eq, hφ, (r i).apply_symm_apply, hq]
  have hy := (hF (φ i) (m i) ((he i).mono (by simp)) (toNNReal t) (toNNReal_le_one t)).2
  rw [hs] at hy
  simp only [extendUnit_apply, coe_toNNReal, projIcc_val] at hy
  have hxy := iSup_le_iff.1 hxi ((r i).symm (q i t))
  rw [(r i).apply_symm_apply] at hxy
  rw [edist_comm]
  exact (edist_triangle _ _ _).trans ((add_le_add hxy hy).trans_eq (ENNReal.add_halves ε))

/-- **Convergence for Billingsley's metric `d°`** (Billingsley, Theorem 12.1). Paths converge in the
J1 topology exactly when their distance `j1LogEDist` to the limit tends to zero. -/
theorem tendsto_iff_j1LogEDist_tendsto_zero {ι : Type*} {l : Filter ι} {x : ι → CadlagUnit E}
    {y : CadlagUnit E} :
    Tendsto x l (𝓝 y) ↔ Tendsto (fun i ↦ j1LogEDist (x i) y) l (𝓝 0) := by
  refine ⟨fun h ↦ by simpa only [j1LogEDist_comm] using tendsto_j1LogEDist h, fun h ↦ ?_⟩
  have hexp : Tendsto (fun i ↦ ENNReal.ofReal (Real.exp (j1LogEDist (x i) y).toReal - 1)) l
      (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).rexp.sub_const 1)
  refine tendsto_iff_edist_tendsto_0.2 <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hexp (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [h.eventually_lt_const ENNReal.zero_lt_top] with i hi
  exact edist_le_exp_j1LogEDist_sub_one hi.ne

/-- The positive-radius balls of `j1LogEDist` form a neighborhood basis of the J1 topology. -/
theorem nhds_basis_j1LogEDist (f : CadlagUnit E) :
    (𝓝 f).HasBasis (fun ε : ℝ≥0∞ ↦ 0 < ε) fun ε ↦ {g | j1LogEDist f g < ε} := by
  have h : 𝓝 f = comap (j1LogEDist f) (𝓝 0) := by
    refine le_antisymm (tendsto_iff_comap.1 (tendsto_j1LogEDist tendsto_id)) ?_
    refine tendsto_id'.1 (tendsto_iff_j1LogEDist_tendsto_zero.2 ?_)
    simpa only [id, j1LogEDist_comm _ f] using tendsto_comap
  exact h ▸ ENNReal.nhds_zero_basis.comap (j1LogEDist f)

/-- The extended pseudometric on càdlàg paths of the unit interval given by `j1LogEDist`, whose
topology is the J1 topology by definition. This is a non-instance definition for local use: the
instance has the J1 distance. -/
@[expose, instance_reducible] noncomputable def j1LogPseudoEMetricSpace :
    PseudoEMetricSpace (CadlagUnit E) :=
  .ofEDistOfTopology j1LogEDist j1LogEDist_self j1LogEDist_comm j1LogEDist_triangle
    nhds_basis_j1LogEDist

/-- The extended distance of `j1LogPseudoEMetricSpace` is `j1LogEDist`. -/
@[simp] theorem edist_j1LogPseudoEMetricSpace (f g : CadlagUnit E) :
    @edist _ j1LogPseudoEMetricSpace.toEDist f g = j1LogEDist f g := (rfl)

/-- **Billingsley's two distances define the same topology** (Billingsley, Theorem 12.1): the
topology of `j1LogEDist` is the J1 topology. -/
@[simp] theorem j1LogPseudoEMetricSpace_toTopologicalSpace :
    (j1LogPseudoEMetricSpace (E := E)).toUniformSpace.toTopologicalSpace =
      UniformSpace.toTopologicalSpace := (rfl)

/-- A sequence of paths with geometrically decaying consecutive distances converges. -/
private theorem exists_tendsto_of_controlled [CompleteSpace E] {x : ℕ → CadlagUnit E}
    (hx : ∀ k, j1LogEDist (x k) (x (k + 1)) < (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) :
    ∃ y, Tendsto x atTop (𝓝 y) := by
  have hsum : ∑' n, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) ≠ ∞ := by
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    finiteness
  choose r hr hxr using fun k ↦ j1LogEDist_lt_iff.1 (hx k)
  -- The infinite composites `μ k` of the time changes, extended to the half-line, fix `1`.
  choose φ hφ hφ1 using fun k ↦ (r k).exists_extend_unitInterval
  obtain ⟨μ, hμ, -, hμ0⟩ := OrderIso.exists_eq_trans_of_tsum_logSlope_ne_top φ <|
    ne_top_of_le_ne_top hsum <| tsum_le_tsum fun k ↦
      (OrderIso.logSlope_eq_unitLogSlope (hφ k) (hφ1 k)).trans_le (hr k).le
  have hμ1 (k : ℕ) : μ k 1 = 1 := by
    have hconst (n : ℕ) : μ n 1 = μ 0 1 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [← ih, hμ n, OrderIso.trans_apply, hφ1 n 1 le_rfl]
    have h := OrderIso.tendsto_apply_of_tendsto_logSlope hμ0 1
    simp only [hconst] at h
    rw [hconst, tendsto_nhds_unique tendsto_const_nhds h]
  choose q hq using fun k ↦ (μ k).exists_restrict_unitInterval (hμ1 k)
  simp only [one_mul] at hq
  have hqs (k : ℕ) (s : I) : q (k + 1) (r k s) = q k s :=
    toNNReal_inj.1 (by rw [hq, hq, hμ k, OrderIso.trans_apply, hφ])
  have hqr (k : ℕ) (t : I) : (q (k + 1)).symm t = r k ((q k).symm t) :=
    (q (k + 1)).symm_apply_eq.2 (by rw [hqs, (q k).apply_symm_apply])
  -- The realigned paths `x k ∘ (q k)⁻¹` converge uniformly.
  obtain ⟨y, -, hy⟩ := exists_tendstoLocallyUniformly_of_edist_le_of_tsum_ne_top
    (z := fun k t ↦ x k ((q k).symm t)) (fun _ ↦ isComplete_univ) (fun _ _ ↦ mem_univ _) hsum
    fun _ ↦ ⟨univ, univ_mem, .of_forall fun k t _ ↦ by
      rw [hqr]
      exact iSup_le_iff.1 (hxr k).le _⟩
  have hyc : IsCadlag y := hy.isCadlag <| .of_forall fun k ↦
    (x k).isCadlag.comp_strictMono (q k).symm.strictMono (q k).symm.continuous
  have hsup : Tendsto (fun k ↦ ⨆ t, edist (x k ((q k).symm t)) (y t)) atTop (𝓝 0) := by
    simpa using tendstoUniformlyOn_iff_tendsto_iSup_edist (s := univ) |>.1
      (tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.1 hy).tendstoUniformlyOn
  refine ⟨⟨y, hyc⟩, tendsto_iff_j1LogEDist_tendsto_zero.2 <|
    tendsto_nhds_bot_mono' (by simpa using hμ0.max hsup) fun k ↦ ?_⟩
  rw [j1LogEDist_comm]
  refine j1LogEDist_le_of_orderIso (q k).symm (le_max_of_le_left ?_) fun t ↦ le_max_of_le_right ?_
  · rw [OrderIso.unitLogSlope_symm]
    exact OrderIso.unitLogSlope_le_logSlope fun s ↦ (hq k s).symm
  · rw [edist_comm]
    exact le_iSup (fun t ↦ edist (x k ((q k).symm t)) (y t)) t

/-- **Completeness of Billingsley's metric `d°`** (Billingsley, Theorem 12.2). The càdlàg paths on
the unit interval are complete for `j1LogEDist` exactly when the state space is complete. -/
theorem completeSpace_j1LogPseudoEMetricSpace_iff :
    @CompleteSpace (CadlagUnit E) j1LogPseudoEMetricSpace.toUniformSpace ↔ CompleteSpace E := by
  let := j1LogPseudoEMetricSpace (E := E)
  refine ⟨fun _ ↦ EMetric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_, fun _ ↦
    EMetric.complete_of_convergent_controlled_sequences (fun k ↦ (2 : ℝ≥0∞)⁻¹ ^ (k + 1))
      (fun k ↦ ENNReal.pow_pos (by simp) _) fun x hx ↦ ?_⟩
  · have hiso : Isometry (const : E → CadlagUnit E) := fun a b ↦ by
      rw [edist_j1LogPseudoEMetricSpace, j1LogEDist_const_const]
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hiso.uniformContinuous.comp_cauchySeq hu)
    refine ⟨y 0, tendsto_iff_edist_tendsto_0.2 <|
      tendsto_nhds_bot_mono' (tendsto_iff_edist_tendsto_0.1 hy) fun n ↦ ?_⟩
    rw [edist_j1LogPseudoEMetricSpace]
    simpa using edist_apply_zero_le_j1LogEDist (const (u n)) y
  · obtain ⟨y, hy⟩ := exists_tendsto_of_controlled fun k ↦ by
      simpa only [edist_j1LogPseudoEMetricSpace] using hx k k (k + 1) le_rfl k.le_succ
    exact ⟨y, hy⟩

/-- If the state space is complete, every sequence of paths that is Cauchy for `j1LogEDist`
converges for `j1LogEDist`. -/
theorem exists_tendsto_j1LogEDist_of_cauchy [CompleteSpace E] {x : ℕ → CadlagUnit E}
    (hx : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, j1LogEDist (x m) (x n) < ε) :
    ∃ y, Tendsto (fun n ↦ j1LogEDist (x n) y) atTop (𝓝 0) := by
  let := j1LogPseudoEMetricSpace (E := E)
  have := completeSpace_j1LogPseudoEMetricSpace_iff (E := E).2 inferInstance
  have hc : CauchySeq x := EMetric.cauchySeq_iff.2 <| by
    simpa only [edist_j1LogPseudoEMetricSpace] using hx
  exact (cauchySeq_tendsto_of_complete hc).imp fun y hy ↦ by
    simpa only [edist_j1LogPseudoEMetricSpace] using tendsto_iff_edist_tendsto_0.1 hy

end PseudoEMetric

/-- For a state space whose distances are finite, so is `j1LogEDist`. -/
theorem j1LogEDist_ne_top [PseudoMetricSpace E] (f g : CadlagUnit E) : j1LogEDist f g ≠ ∞ :=
  ne_top_of_le_ne_top (f.isBounded_range.iSup_edist_ne_top g.isBounded_range)
    (j1LogEDist_le_of_forall_edist_le (le_iSup fun t ↦ edist (f t) (g t)))

section EMetric

variable [EMetricSpace E]

/-- If the state space is separated, only equal paths are at `j1LogEDist` zero. -/
@[simp] theorem j1LogEDist_eq_zero_iff {f g : CadlagUnit E} : j1LogEDist f g = 0 ↔ f = g := by
  simp only [j1LogEDist_eq_zero_iff_forall, edist_eq_zero, CadlagUnit.ext_iff]

/-- The extended metric on càdlàg paths of the unit interval given by `j1LogEDist`, for a separated
state space. This is a non-instance definition for local use. -/
@[expose, instance_reducible] noncomputable def j1LogEMetricSpace :
    EMetricSpace (CadlagUnit E) where
  toPseudoEMetricSpace := j1LogPseudoEMetricSpace
  eq_of_edist_eq_zero h :=
    j1LogEDist_eq_zero_iff.1 (by simpa only [edist_j1LogPseudoEMetricSpace] using h)

/-- The extended pseudometric underlying `j1LogEMetricSpace` is `j1LogPseudoEMetricSpace`. -/
@[simp] theorem j1LogEMetricSpace_toPseudoEMetricSpace :
    (j1LogEMetricSpace (E := E)).toPseudoEMetricSpace = j1LogPseudoEMetricSpace := (rfl)

end EMetric

end TauCeti.CadlagUnit
