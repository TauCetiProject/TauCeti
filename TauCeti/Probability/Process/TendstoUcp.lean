/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.AEStronglyAdapted
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Cauchy
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.UniformCauchy
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Topology.Order.Cadlag.UniformLimit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Order

/-!
# Convergence of processes uniformly on compacts in probability

A sequence of processes `Y n : ι → Ω → G`, with values in a seminormed group, converges to a process
`Z` *uniformly on compacts in probability* (ucp) if for every time `T` the pathwise suprema
`sup_{t ≤ T} ‖Y n t - Z t‖` converge to `0` in outer probability. This is the mode of convergence in
which stochastic integrals depend continuously on their integrand: the dominated convergence theorem
for stochastic integrals gives convergence in ucp, and an integral is determined by its values on
simple processes because limits in ucp are unique up to indistinguishability, for values in a normed
group and a directed time index with countably generated `atTop`, such as `ℕ` or `ℝ≥0`.

No measurability is assumed. The supremum over an uncountable set of times need not be measurable,
and the definition uses the outer measure of the events `{ε ≤ sup_{t ≤ T} ‖Y n t - Z t‖}`. The
suprema are taken in `[0, ∞]`. In the definition, the measure is arbitrary and the time index is any
preorder. The results on subsequences, on uniqueness of limits and on completeness need a directed
time index with countably generated `atTop`. The results on càdlàg paths need, in addition, a linear
order whose intervals `Ici T` are closed.

## Main definitions

* `TauCeti.TendstoUcp P Y Z`: the processes `Y n` converge to `Z` uniformly on compacts in
  probability.

## Main statements

* `TauCeti.TendstoUcp.tendstoInMeasure`: convergence in ucp implies convergence in measure at each
  time. The converse holds when the intervals `Iic T` are finite, in particular on `ℕ`:
  `TauCeti.tendstoUcp_iff_forall_tendstoInMeasure`.
* `TauCeti.tendstoUcp_iff_tendstoInMeasure_uniformFun`: convergence in ucp is convergence in
  measure, for every `T`, of the paths restricted to `Iic T`, in the space `Iic T →ᵤ G`.
* `TauCeti.tendstoUcp_iff_tendsto_measure_exists_lt_norm`: convergence in ucp in terms of the events
  `{∃ t ≤ T, ε < ‖Y n t - Z t‖}` for real `ε > 0`, the form in which maximal inequalities are used.
* `TauCeti.TendstoUcp.uniformContinuous_comp`, `TauCeti.TendstoUcp.prodMk`: convergence in ucp is
  preserved by uniformly continuous maps and by pairing, hence by sums, differences and continuous
  linear maps.
* `TauCeti.TendstoUcp.stoppedProcess`: convergence in ucp is preserved by stopping at a random time.
* `TauCeti.tendstoUcp_of_forall_le`: localization. Convergence in ucp follows from the convergence
  in ucp of processes which agree with the given ones up to random times tending to infinity.
* `TauCeti.TendstoUcp.exists_subseq_ae_tendstoUniformlyOn`: if the time index is directed and its
  `atTop` filter is countably generated, a sequence converging in ucp has a subsequence which
  converges almost surely, uniformly on every interval `Iic T`.
* `TauCeti.TendstoUcp.ae_forall_apply_eq`: under the same assumptions on the time index, let `Z` be
  a limit in ucp under `P` and `Z'` a limit in ucp under `P'`, for processes with values in a normed
  group. If `Q ≪ P` and `Q ≪ P'`, then along `Q`-almost every path, `Z` and `Z'` agree at the times
  at which all the terms of the two sequences agree.
* `TauCeti.TendstoUcp.indist`: under the same assumptions on the time index, limits in ucp of
  processes with values in a normed group are unique up to indistinguishability.
* `TauCeti.TendstoUcp.stronglyAdapted`: for a complete filtration and values in a second-countable
  seminormed group, a limit in ucp of strongly adapted processes is strongly adapted.
* `TauCeti.TendstoUcp.aestronglyAdapted`: for a directed time index with countably generated `atTop`
  and values in a complete space, a limit in ucp of processes which are indistinguishable from
  strongly adapted processes is indistinguishable from a strongly adapted process. The filtration
  need not be complete.
* `TauCeti.exists_subseq_ae_uniformCauchySeqOn`: for a directed time index with countably generated
  `atTop`, a sequence which is Cauchy in ucp has a subsequence which is almost surely uniformly
  Cauchy on every interval `Iic T`.
* `TauCeti.exists_tendstoUcp_iff`: under the same assumptions on the time index, a sequence of
  processes with values in a complete space converges in ucp if and only if it is Cauchy in ucp.
* `TauCeti.tendstoUcp_of_cauchy_of_ae_tendsto`: a sequence which is Cauchy in ucp converges in ucp
  to the almost sure pointwise limit of a subsequence.
* `TauCeti.TendstoUcp.ae_isCadlag`: for a linearly ordered time index with closed intervals `Ici T`
  and countably generated `atTop`, and values in a complete space, limits in ucp of processes with
  almost surely càdlàg paths have almost surely càdlàg paths.
* `TauCeti.exists_tendstoUcp_of_cauchy`: for the same time indices, a complete filtration and values
  in a separable complete space, a sequence of adapted processes with almost surely càdlàg paths
  which is Cauchy in ucp converges in ucp to an adapted process, all of whose paths are càdlàg.

## References

* P. Protter, *Stochastic Integration and Differential Equations*, second edition, Springer, 2005,
  Chapter II, §4.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Chapter IX, §4.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, files by
Rémy Degenne:
* `BrownianMotion/Integral/Lenglart.lean`, declarations `TendstoUcp`, `TendstoUcp.tendstoInMeasure`,
  `measure_le_iSup_enorm_le_of_ae_eq_comp`, `TendstoUcp.continuousLinearMap_comp`;
* `BrownianMotion/Integral/Characterization.lean`, declarations `TendstoUcp.congr`,
  `TendstoUcp.congr_right`, `TendstoUcp.ae_eq`, `TendstoUcp.exists_subseq_ae_tendstoUniformlyOn`;
* `BrownianMotion/SemimartingaleIntegral/Emery.lean`, declaration
  `exists_subseq_ae_uniformCauchySeqOn`;
* `BrownianMotion/SemimartingaleIntegral/EmeryCompleteness.lean`, declarations `TendstoUcp.add`,
  `exists_tendstoUcp_of_cauchy`;
* `BrownianMotion/SemimartingaleIntegral/ChangeOfMeasure.lean`, declaration
  `TendstoUcp.of_absolutelyContinuous`;
* `BrownianMotion/SemimartingaleIntegral/ChangeOfFiltration.lean`, declaration
  `TendstoUcp.stronglyAdapted`.

The proofs of the algebraic properties (through uniformly continuous maps) and of the uniqueness of
limits (through almost surely convergent subsequences) are different. The completeness for adapted
càdlàg processes is deduced here from the completeness for arbitrary processes.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace TauCeti

variable {ι Ω G G' : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section Seminormed

variable [SeminormedAddCommGroup G] [SeminormedAddCommGroup G'] {Y : ℕ → ι → Ω → G}
  {Z : ι → Ω → G}

/-- The uniform distance of two paths restricted to `Iic T`, as a supremum over `t ≤ T`. -/
private lemma edist_ofFun_Iic (X X' : ι → Ω → G) (T : ι) (ω : Ω) :
    edist (UniformFun.ofFun fun t : Iic T ↦ X t ω) (UniformFun.ofFun fun t : Iic T ↦ X' t ω) =
      ⨆ t ≤ T, ‖X t ω - X' t ω‖ₑ := by
  simp [UniformFun.edist_def, iSup_subtype, eDist_eq_eNorm_sub]

/-- The processes `Y n` converge to `Z` **uniformly on compacts in probability** (ucp): for every
time `T` and every `ε > 0`, `P (sup_{t ≤ T} ‖Y n t - Z t‖ ≥ ε) → 0`. The supremum is taken in
`[0, ∞]`, and `P` stands for the outer measure when the event is not measurable. -/
def TendstoUcp (P : Measure Ω) (Y : ℕ → ι → Ω → G) (Z : ι → Ω → G) : Prop :=
  ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε →
    Tendsto (fun n ↦ P {ω | ε ≤ ⨆ t ≤ T, ‖Y n t ω - Z t ω‖ₑ}) atTop (𝓝 0)

/-- Characterization of the convergence uniformly on compacts in probability, by definition. -/
theorem tendstoUcp_iff : TendstoUcp P Y Z ↔ ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε →
    Tendsto (fun n ↦ P {ω | ε ≤ ⨆ t ≤ T, ‖Y n t ω - Z t ω‖ₑ}) atTop (𝓝 0) :=
  Iff.rfl

/-- Convergence uniformly on compacts in probability is convergence in measure, for every time `T`,
of the paths restricted to `Iic T` in the space `Iic T →ᵤ G` of uniform convergence. -/
theorem tendstoUcp_iff_tendstoInMeasure_uniformFun : TendstoUcp P Y Z ↔ ∀ T : ι,
    TendstoInMeasure P (fun n ω ↦ UniformFun.ofFun fun t : Iic T ↦ Y n t ω) atTop
      (fun ω ↦ UniformFun.ofFun fun t : Iic T ↦ Z t ω) := by
  simp only [TendstoUcp, TendstoInMeasure, edist_ofFun_Iic]

/-- Convergence uniformly on compacts in probability in terms of the events that the paths differ by
more than a real `ε > 0` at some time `t ≤ T`. -/
theorem tendstoUcp_iff_tendsto_measure_exists_lt_norm : TendstoUcp P Y Z ↔
    ∀ (T : ι) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ P {ω | ∃ t ≤ T, ε < ‖Y n t ω - Z t ω‖}) atTop (𝓝 0) := by
  simp only [tendstoUcp_iff_tendstoInMeasure_uniformFun, TendstoInMeasure,
    TauCeti.MeasureTheory.tendsto_measure_le_edist_ofFun_iff, mem_Iic, dist_eq_norm]

/-- To prove the convergence uniformly on compacts in probability, it suffices to consider finite
levels `ε`. -/
theorem tendstoUcp_of_ne_top (h : ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε → ε ≠ ∞ →
    Tendsto (fun n ↦ P {ω | ε ≤ ⨆ t ≤ T, ‖Y n t ω - Z t ω‖ₑ}) atTop (𝓝 0)) :
    TendstoUcp P Y Z :=
  tendstoUcp_iff_tendstoInMeasure_uniformFun.2 fun T ↦ tendstoInMeasure_of_ne_top fun ε hε hε_top ↦
    by simpa only [edist_ofFun_Iic] using h T ε hε hε_top

/-- A constant sequence of processes converges uniformly on compacts in probability. -/
theorem tendstoUcp_const (Z : ι → Ω → G) : TendstoUcp P (fun _ ↦ Z) Z :=
  tendstoUcp_iff_tendstoInMeasure_uniformFun.2 fun _ ↦ tendstoInMeasure_const _

namespace TendstoUcp

/-- Convergence uniformly on compacts in probability implies convergence in measure at each
time. -/
protected theorem tendstoInMeasure (h : TendstoUcp P Y Z) (t : ι) :
    TendstoInMeasure P (fun n ↦ Y n t) atTop (Z t) :=
  (tendstoUcp_iff_tendstoInMeasure_uniformFun.1 h t).uniformContinuous_comp
    (UniformFun.uniformContinuous_eval G (⟨t, le_rfl⟩ : Iic t))

/-- Every sequence of indices tending to infinity, in particular every subsequence, preserves the
convergence uniformly on compacts in probability. -/
protected theorem comp (h : TendstoUcp P Y Z) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoUcp P (fun n ↦ Y (φ n)) Z :=
  fun T ε hε ↦ (h T ε hε).comp hφ

/-- Convergence uniformly on compacts in probability is unaffected by replacing the processes of
the sequence by indistinguishable ones. -/
protected theorem congr {Y' : ℕ → ι → Ω → G} (h : TendstoUcp P Y Z)
    (h_eq : ∀ n, Y n ≡ᵐ[P] Y' n) : TendstoUcp P Y' Z :=
  tendstoUcp_iff_tendstoInMeasure_uniformFun.2 fun T ↦
    (tendstoUcp_iff_tendstoInMeasure_uniformFun.1 h T).congr_left fun n ↦
      (h_eq n).ae_eq.fun_comp fun f ↦ UniformFun.ofFun fun t : Iic T ↦ f t

/-- Convergence uniformly on compacts in probability is unaffected by replacing the limit by an
indistinguishable process. -/
theorem congr_right {Z' : ι → Ω → G} (h : TendstoUcp P Y Z) (h_eq : Z ≡ᵐ[P] Z') :
    TendstoUcp P Y Z' :=
  tendstoUcp_iff_tendstoInMeasure_uniformFun.2 fun T ↦
    (tendstoUcp_iff_tendstoInMeasure_uniformFun.1 h T).congr_right <|
      h_eq.ae_eq.fun_comp fun f ↦ UniformFun.ofFun fun t : Iic T ↦ f t

/-- Convergence uniformly on compacts in probability under `P` implies the convergence under every
finite measure `Q ≪ P`. -/
theorem of_absolutelyContinuous {Q : Measure Ω} [IsFiniteMeasure Q] (h : TendstoUcp P Y Z)
    (hQP : Q ≪ P) : TendstoUcp Q Y Z :=
  fun T ε hε ↦ hQP.tendsto_measure_zero (h T ε hε)

/-! ### Uniformly continuous maps, pairs and algebraic operations -/

/-- Convergence uniformly on compacts in probability is preserved by uniformly continuous maps. -/
theorem uniformContinuous_comp {Φ : G → G'} (h : TendstoUcp P Y Z) (hΦ : UniformContinuous Φ) :
    TendstoUcp P (fun n t ω ↦ Φ (Y n t ω)) (fun t ω ↦ Φ (Z t ω)) :=
  tendstoUcp_iff_tendstoInMeasure_uniformFun.2 fun T ↦
    (tendstoUcp_iff_tendstoInMeasure_uniformFun.1 h T).uniformContinuous_comp
      (UniformFun.postcomp_uniformContinuous hΦ)

/-- If `Y n → Z` and `Y' n → Z'` uniformly on compacts in probability, then the processes of pairs
`(Y n, Y' n)` converge to `(Z, Z')` uniformly on compacts in probability. -/
theorem prodMk {Y' : ℕ → ι → Ω → G'} {Z' : ι → Ω → G'} (h : TendstoUcp P Y Z)
    (h' : TendstoUcp P Y' Z') :
    TendstoUcp P (fun n t ω ↦ (Y n t ω, Y' n t ω)) (fun t ω ↦ (Z t ω, Z' t ω)) := by
  refine tendstoUcp_iff_tendstoInMeasure_uniformFun.2 fun T ↦ ?_
  have hΦ : UniformContinuous fun p : UniformFun (Iic T) G × UniformFun (Iic T) G' ↦
      UniformFun.ofFun fun t ↦ (UniformFun.toFun p.1 t, UniformFun.toFun p.2 t) :=
    UniformFun.uniformEquivProdArrow.symm.uniformContinuous
  exact ((tendstoUcp_iff_tendstoInMeasure_uniformFun.1 h T).prodMk
    (tendstoUcp_iff_tendstoInMeasure_uniformFun.1 h' T)).uniformContinuous_comp hΦ

-- In the proofs of `add` and `sub`, `exact this` identifies the pointwise operation on processes
-- with the operation on their values.

/-- Sums of sequences converging uniformly on compacts in probability converge to the sum of the
limits. -/
protected theorem add {Y' : ℕ → ι → Ω → G} {Z' : ι → Ω → G} (h : TendstoUcp P Y Z)
    (h' : TendstoUcp P Y' Z') : TendstoUcp P (fun n ↦ Y n + Y' n) (Z + Z') := by
  have := (h.prodMk h').uniformContinuous_comp uniformContinuous_add
  exact this

/-- Opposites of processes converging uniformly on compacts in probability converge to the opposite
of the limit. -/
protected theorem neg (h : TendstoUcp P Y Z) : TendstoUcp P (fun n ↦ -Y n) (-Z) :=
  h.uniformContinuous_comp uniformContinuous_neg

/-- Differences of sequences converging uniformly on compacts in probability converge to the
difference of the limits. -/
protected theorem sub {Y' : ℕ → ι → Ω → G} {Z' : ι → Ω → G} (h : TendstoUcp P Y Z)
    (h' : TendstoUcp P Y' Z') : TendstoUcp P (fun n ↦ Y n - Y' n) (Z - Z') := by
  have := (h.prodMk h').uniformContinuous_comp uniformContinuous_sub
  exact this

/-- Multiples by a fixed scalar of processes converging uniformly on compacts in probability
converge to the multiple of the limit. -/
protected theorem const_smul {𝕜 : Type*} [SMul 𝕜 G] [UniformContinuousConstSMul 𝕜 G]
    (h : TendstoUcp P Y Z) (c : 𝕜) : TendstoUcp P (fun n ↦ c • Y n) (c • Z) :=
  h.uniformContinuous_comp (uniformContinuous_const_smul c)

end TendstoUcp

/-- When the intervals `Iic T` are finite, in particular on `ℕ`, convergence uniformly on compacts
in probability is convergence in measure at each time. -/
theorem tendstoUcp_iff_forall_tendstoInMeasure [LocallyFiniteOrderBot ι] :
    TendstoUcp P Y Z ↔ ∀ t, TendstoInMeasure P (fun n ↦ Y n t) atTop (Z t) := by
  refine ⟨fun h t ↦ h.tendstoInMeasure t, fun h T ε hε ↦ ?_⟩
  refine tendsto_measure_of_subset_biUnion_finset (Finset.Iic T)
    (A := fun t n ↦ {ω | ε ≤ edist (Y n t ω) (Z t ω)}) (fun t _ ↦ h t ε hε)
    (Eventually.of_forall fun n ω hω ↦ ?_)
  have hsup : ⨆ t ≤ T, ‖Y n t ω - Z t ω‖ₑ =
      (Finset.Iic T).sup fun t ↦ edist (Y n t ω) (Z t ω) := by
    simp [Finset.sup_eq_iSup, eDist_eq_eNorm_sub]
  rw [mem_ofPred_eq, hsup, Finset.le_sup_iff (by simpa using hε)] at hω
  simpa using hω

end Seminormed

/-! ### Stopping -/

/-- Convergence uniformly on compacts in probability is preserved by stopping at a random time. The
random time need not be a stopping time, nor be measurable. -/
theorem TendstoUcp.stoppedProcess {ι : Type*} [LinearOrder ι] [Nonempty ι]
    [SeminormedAddCommGroup G] {Y : ℕ → ι → Ω → G} {Z : ι → Ω → G} (h : TendstoUcp P Y Z)
    (τ : Ω → WithTop ι) :
    TendstoUcp P (fun n ↦ stoppedProcess (Y n) τ) (stoppedProcess Z τ) := by
  refine fun T ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h T ε hε)
    (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω (hω : ε ≤ _) ↦ hω.trans ?_
  have h_sup := biSup_eNorm_stoppedProcess (Y n - Z) τ T ω
  simp only [stoppedProcess_sub, Pi.sub_apply] at h_sup
  exact h_sup.trans_le (biSup_mono fun s hs ↦ hs.trans (WithTop.untopA_le (min_le_left _ _)))

/-- **Localization of the convergence uniformly on compacts in probability.** Let `τ m` be random
times with `P {τ m ≤ T} → 0` for every `T`, for example a localizing sequence for a finite measure
(`ProbabilityTheory.IsPreLocalizingSequence.tendsto_measure_le`). If for every `m` the processes
`U m n` converge to `W m`, and almost surely `U m n` and `W m` agree with `Y n` and `Z` up to the
time `τ m`, for all `m` and `n`, then `Y n` converges to `Z`. -/
theorem tendstoUcp_of_forall_le {ι : Type*} [LinearOrder ι] [SeminormedAddCommGroup G]
    {Y : ℕ → ι → Ω → G} {Z : ι → Ω → G} {U : ℕ → ℕ → ι → Ω → G} {W : ℕ → ι → Ω → G}
    {τ : ℕ → Ω → WithTop ι} (hτ : ∀ T : ι, Tendsto (fun m ↦ P {ω | τ m ω ≤ T}) atTop (𝓝 0))
    (h : ∀ m, TendstoUcp P (U m) (W m))
    (hU : ∀ᵐ ω ∂P, ∀ m (t : ι), (t : WithTop ι) ≤ τ m ω → ∀ n, U m n t ω = Y n t ω)
    (hW : ∀ᵐ ω ∂P, ∀ m (t : ι), (t : WithTop ι) ≤ τ m ω → W m t ω = Z t ω) :
    TendstoUcp P Y Z := by
  refine fun T ε hε ↦ ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  obtain ⟨m, hm⟩ := (ENNReal.tendsto_nhds_zero.1 (hτ T) _ (ENNReal.half_pos hδ.ne')).exists
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (h m T ε hε) _ (ENNReal.half_pos hδ.ne')] with n hn
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hm hn).trans_eq (ENNReal.add_halves δ)))
  filter_upwards [hU, hW] with ω hUω hWω (hω : ε ≤ _)
  refine (le_or_gt (τ m ω) T).imp id fun hT ↦ hω.trans (iSup₂_mono fun t ht ↦ ?_)
  have htm : (t : WithTop ι) ≤ τ m ω := (WithTop.coe_le_coe.2 ht).trans hT.le
  rw [hUω m t htm n, hWω m t htm]

/-! ### Continuous linear maps -/

section ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  [SeminormedAddCommGroup G'] [NormedSpace 𝕜 G']

/-- For a continuous linear map `L` and processes with `g = L ∘ f` up to indistinguishability,
`P (ε ≤ sup_{t ≤ T} ‖g_t‖) ≤ P (ε / ‖L‖ ≤ sup_{t ≤ T} ‖f_t‖)`. The bound is uniform over the pairs
`(f, g)`. For `L = 0` and `ε ≠ 0`, the level `ε / ‖L‖` is `∞`. -/
theorem _root_.ContinuousLinearMap.measure_le_iSup_eNorm_le_of_indist_comp (L : G →L[𝕜] G')
    {f : ι → Ω → G} {g : ι → Ω → G'} (h : g ≡ᵐ[P] fun t ω ↦ L (f t ω)) (T : ι) (ε : ℝ≥0∞) :
    P {ω | ε ≤ ⨆ t ≤ T, ‖g t ω‖ₑ} ≤ P {ω | ε / ‖L‖ₑ ≤ ⨆ t ≤ T, ‖f t ω‖ₑ} := by
  refine measure_mono_ae ?_
  filter_upwards [h] with ω hω hmem
  refine ENNReal.div_le_of_le_mul' (hmem.trans (iSup₂_le fun t ht ↦ ?_))
  rw [hω t]
  exact L.le_opENorm_of_le (le_iSup₂_of_le t ht le_rfl)

/-- Convergence uniformly on compacts in probability is preserved by continuous linear maps. -/
theorem TendstoUcp.continuousLinearMap_comp {Y : ℕ → ι → Ω → G} {Z : ι → Ω → G}
    (h : TendstoUcp P Y Z) (L : G →L[𝕜] G') :
    TendstoUcp P (fun n t ω ↦ L (Y n t ω)) (fun t ω ↦ L (Z t ω)) :=
  h.uniformContinuous_comp L.uniformContinuous

end ContinuousLinearMap

/-! ### Almost sure convergence along a subsequence and uniqueness of limits -/

section Subsequence

variable [IsDirectedOrder ι] [(atTop : Filter ι).IsCountablyGenerated]

/-- Subsequence extraction shared by the convergent and the Cauchy sequences: if the suprema
`sup_{t ≤ T} d n m t` tend to `0` in outer measure as `n` and `m` tend to infinity, then along a
subsequence the suprema of consecutive terms are almost surely eventually less than `2⁻ᵏ`. -/
private lemma exists_subseq_ae_eventually_iSup_lt {d : ℕ → ℕ → ι → Ω → ℝ≥0∞}
    (h : ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε →
      Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤ ⨆ t ≤ T, d p.1 p.2 t ω}) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, ∀ T, ∀ᶠ k in atTop, ⨆ t ≤ T, d (φ k) (φ (k + 1)) t ω < 2⁻¹ ^ k := by
  cases isEmpty_or_nonempty ι
  · exact ⟨id, strictMono_id, ae_of_all _ fun _ T ↦ isEmptyElim T⟩
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have he_pos (k : ℕ) : 0 < (2⁻¹ : ℝ≥0∞) ^ k := ENNReal.pow_pos (by norm_num) k
  -- a subsequence along which the event `2⁻ᵏ ≤ sup_{t ≤ u k} d (φ k) (φ (k + 1)) t` has probability
  -- at most `2⁻ᵏ`
  obtain ⟨φ, hφ, hφ_le⟩ := extraction_forall_of_eventually' fun k ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1
      ((h (u k) (2⁻¹ ^ k) (he_pos k)).eventually (ge_mem_nhds (he_pos k)))
    exact ⟨N, fun n hn m (hm : n ≤ m) ↦ hN n m hn (hn.trans hm)⟩
  refine ⟨φ, hφ, ?_⟩
  -- by the Borel-Cantelli lemma, almost surely only finitely many of these events occur
  filter_upwards [TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measure_le
    (tsum_geometric_lt_top.2 (by norm_num))
    (Eventually.of_forall fun k ↦ hφ_le k _ (hφ.monotone k.le_succ))] with ω hω T
  filter_upwards [hω, hu.eventually_ge_atTop T] with k hk hkT
  exact (biSup_mono fun t ht ↦ ht.trans hkT).trans_lt (not_le.1 hk)

/-- If the time index is directed and its `atTop` filter is countably generated, a sequence of
processes converging uniformly on compacts in probability has a subsequence which converges almost
surely, uniformly on every interval `Iic T`. The almost sure event does not depend on `T`. -/
theorem TendstoUcp.exists_subseq_ae_tendstoUniformlyOn [SeminormedAddCommGroup G]
    {Y : ℕ → ι → Ω → G} {Z : ι → Ω → G} (h : TendstoUcp P Y Z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, ∀ T, TendstoUniformlyOn (fun k t ↦ Y (φ k) t ω) (Z · ω) atTop (Iic T) := by
  obtain ⟨φ, hφ, hφ_lt⟩ := exists_subseq_ae_eventually_iSup_lt (P := P)
    (d := fun n _ t ω ↦ ‖Y n t ω - Z t ω‖ₑ) fun T ε hε ↦ by
      rw [← prod_atTop_atTop_eq]
      exact (h T ε hε).comp tendsto_fst
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hφ_lt] with ω hω T
  refine EMetric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [hω T, (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)).eventually_lt_const hε] with k hk hkε t ht
  rw [edist_comm, eDist_eq_eNorm_sub]
  exact (le_iSup₂ (f := fun s (_ : s ≤ T) ↦ ‖Y (φ k) s ω - Z s ω‖ₑ) t ht).trans_lt (hk.trans hkε)

/-- **Comparison of two limits along the paths**: for processes with values in a normed group, let
`Y n` converge to `Z` under `P` and `Y' n` converge to `Z'` under `P'`, uniformly on compacts in
probability, and let `Q` be absolutely continuous with respect to `P` and `P'`. If the time index is
directed and its `atTop` filter is countably generated, then for `Q`-almost every `ω`, `Z` and `Z'`
agree along `ω` at every time at which `Y n` and `Y' n` agree along `ω` for all `n`. The null set
does not depend on the time. -/
theorem TendstoUcp.ae_forall_apply_eq [NormedAddCommGroup G] {P' Q : Measure Ω}
    {Y Y' : ℕ → ι → Ω → G} {Z Z' : ι → Ω → G} (h : TendstoUcp P Y Z) (h' : TendstoUcp P' Y' Z')
    (hP : Q ≪ P) (hP' : Q ≪ P') :
    ∀ᵐ ω ∂Q, ∀ t, (∀ n, Y n t ω = Y' n t ω) → Z t ω = Z' t ω := by
  -- along a common subsequence, both sequences converge almost surely
  obtain ⟨φ, hφ, hφ_lim⟩ := h.exists_subseq_ae_tendstoUniformlyOn
  obtain ⟨ψ, hψ, hψ_lim⟩ := (h'.comp hφ.tendsto_atTop).exists_subseq_ae_tendstoUniformlyOn
  filter_upwards [hP.ae_le hφ_lim, hP'.ae_le hψ_lim] with ω h₁ h₂ t h_eq
  refine tendsto_nhds_unique (((h₁ t).tendsto_at self_mem_Iic).comp hψ.tendsto_atTop) ?_
  simpa only [Function.comp_def, h_eq] using (h₂ t).tendsto_at self_mem_Iic

/-- If the time index is directed and its `atTop` filter is countably generated, limits uniformly on
compacts in probability of processes with values in a normed group are unique up to
indistinguishability. -/
protected theorem TendstoUcp.indist [NormedAddCommGroup G] {Y : ℕ → ι → Ω → G}
    {Z Z' : ι → Ω → G} (h : TendstoUcp P Y Z) (h' : TendstoUcp P Y Z') : Z ≡ᵐ[P] Z' :=
  (h.ae_forall_apply_eq h' .rfl .rfl).mono fun _ hω t ↦ hω t fun _ ↦ rfl

/-- If the time index is directed and its `atTop` filter is countably generated, a limit uniformly
on compacts in probability of a.e. strongly adapted processes with values in a complete space is
a.e. strongly adapted. The filtration need not be complete, nor the space separable. -/
theorem TendstoUcp.aestronglyAdapted [NormedAddCommGroup G] [CompleteSpace G]
    {𝓕 : Filtration ι mΩ} {Y : ℕ → ι → Ω → G} {Z : ι → Ω → G} (h : TendstoUcp P Y Z)
    (hY : ∀ n, AEStronglyAdapted (Y n) 𝓕 P) : AEStronglyAdapted Z 𝓕 P := by
  obtain ⟨φ, -, hφ⟩ := h.exists_subseq_ae_tendstoUniformlyOn
  refine aestronglyAdapted_def.2 ⟨fun t ω ↦ limUnder atTop fun k ↦ (hY (φ k)).mk _ t ω,
    fun t ↦ @StronglyMeasurable.limUnder _ _ _ (𝓕 t) _ _ _ _ _ _ _ fun k ↦
      (hY (φ k)).stronglyAdapted_mk t, ?_⟩
  filter_upwards [hφ, ae_all_iff.2 fun n ↦ (hY n).indist_mk] with ω hω hYω t
  simp only [← hYω _ t]
  exact ((hω t).tendsto_at self_mem_Iic).limUnder_eq.symm

end Subsequence

/-- For a complete filtration and values in a second-countable seminormed group, a limit uniformly
on compacts in probability of strongly adapted processes is strongly adapted. -/
theorem TendstoUcp.stronglyAdapted [SeminormedAddCommGroup G] [SecondCountableTopology G]
    {𝓕 : Filtration ι mΩ} [𝓕.IsComplete P] {Y : ℕ → ι → Ω → G} {Z : ι → Ω → G}
    (h : TendstoUcp P Y Z) (hY : ∀ n, StronglyAdapted 𝓕 (Y n)) : StronglyAdapted 𝓕 Z := by
  intro t
  obtain ⟨φ, -, hφ⟩ := (h.tendstoInMeasure t).exists_seq_tendsto_ae
  -- by completeness, the almost sure convergence holds for the restriction of `P` to `𝓕 t`
  have hφ' : ∀ᵐ ω ∂P.trim (𝓕.le t), Tendsto (fun k ↦ Y (φ k) t ω) atTop (𝓝 (Z t ω)) := by
    rw [ae_iff] at hφ ⊢
    rwa [trim_measurableSet_eq _ (Filtration.IsComplete.measurableSet_of_null hφ t)]
  borelize G
  exact (aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hY (φ k) t).aestronglyMeasurable)
    hφ').aemeasurable.nullMeasurable.measurable_of_complete.stronglyMeasurable

/-! ### Completeness -/

section Cauchy

variable [SeminormedAddCommGroup G] {Y : ℕ → ι → Ω → G} {Z : ι → Ω → G}

/-- A sequence converging uniformly on compacts in probability is Cauchy uniformly on compacts in
probability. For values in a complete space, `TauCeti.exists_tendstoUcp_iff` gives the converse. -/
theorem TendstoUcp.tendsto_measure_iSup_eNorm_sub_ge_prod (h : TendstoUcp P Y Z) (T : ι) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤ ⨆ t ≤ T, ‖Y p.1 t ω - Y p.2 t ω‖ₑ}) atTop (𝓝 0) := by
  simpa only [edist_ofFun_Iic, prod_atTop_atTop_eq] using
    (tendstoUcp_iff_tendstoInMeasure_uniformFun.1 h T).tendsto_measure_edist_ge_prod hε

/-- If a sequence of processes is Cauchy uniformly on compacts in probability, and one of its
subsequences converges to `Z` pointwise on every interval `Iic T`, almost surely for each `T`, then
the whole sequence converges to `Z` uniformly on compacts in probability. The time index is any
preorder. -/
theorem tendstoUcp_of_cauchy_of_ae_tendsto
    (h : ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε →
      Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤ ⨆ t ≤ T, ‖Y p.1 t ω - Y p.2 t ω‖ₑ}) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hZ : ∀ T, ∀ᵐ ω ∂P, ∀ t ≤ T, Tendsto (fun k ↦ Y (φ k) t ω) atTop (𝓝 (Z t ω))) :
    TendstoUcp P Y Z := by
  refine tendstoUcp_iff_tendstoInMeasure_uniformFun.2 fun T ↦
    TauCeti.MeasureTheory.tendstoInMeasure_uniformFun_of_cauchy_of_ae_tendsto (fun ε hε ↦ ?_) hφ
      ((hZ T).mono fun ω hω t ↦ hω t t.property)
  simpa only [edist_ofFun_Iic, prod_atTop_atTop_eq] using h T ε hε

variable [IsDirectedOrder ι] [(atTop : Filter ι).IsCountablyGenerated]

/-- If the time index is directed and its `atTop` filter is countably generated, a sequence of
processes which is Cauchy uniformly on compacts in probability has a subsequence which is almost
surely uniformly Cauchy on every interval `Iic T`. The almost sure event does not depend on `T`. -/
theorem exists_subseq_ae_uniformCauchySeqOn
    (h : ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε →
      Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤ ⨆ t ≤ T, ‖Y p.1 t ω - Y p.2 t ω‖ₑ}) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, ∀ T, UniformCauchySeqOn (fun k t ↦ Y (φ k) t ω) atTop (Iic T) := by
  obtain ⟨φ, hφ, hφ_lt⟩ := exists_subseq_ae_eventually_iSup_lt (P := P)
    (d := fun n m t ω ↦ ‖Y n t ω - Y m t ω‖ₑ) h
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hφ_lt] with ω hω T
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω T)
  -- the paths on `Iic T` form a Cauchy sequence for the uniform distance
  have h_cauchy : CauchySeq fun k ↦ UniformFun.ofFun fun t : Iic T ↦ Y (φ k) t ω := by
    refine (cauchySeq_shift N).1 (cauchySeq_of_edist_le_geometric_two 1 ENNReal.one_ne_top
      fun k ↦ ?_)
    rw [edist_ofFun_Iic, add_right_comm, one_div, ENNReal.inv_pow]
    exact (hN (k + N) (Nat.le_add_left N k)).le.trans
      (pow_le_pow_right_of_le_one (by norm_num) (Nat.le_add_right k N))
  intro s hs
  rw [prod_atTop_atTop_eq]
  filter_upwards [(cauchySeq_iff_tendsto.1 h_cauchy).eventually
    ((UniformFun.hasBasis_uniformity (Iic T) G).mem_of_mem hs)] with p hp t ht
  exact UniformFun.mem_gen.1 hp ⟨t, ht⟩

/-- **Completeness for the convergence uniformly on compacts in probability**: if the time index is
directed and its `atTop` filter is countably generated, a sequence of processes with values in a
complete space converges uniformly on compacts in probability if and only if it is Cauchy uniformly
on compacts in probability. No measurability is assumed. -/
theorem exists_tendstoUcp_iff [CompleteSpace G] :
    (∃ Z, TendstoUcp P Y Z) ↔ ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε →
      Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤ ⨆ t ≤ T, ‖Y p.1 t ω - Y p.2 t ω‖ₑ}) atTop (𝓝 0) := by
  refine ⟨fun ⟨Z, hZ⟩ T ε hε ↦ hZ.tendsto_measure_iSup_eNorm_sub_ge_prod T hε, fun h ↦ ?_⟩
  obtain ⟨φ, hφ, hφ_cauchy⟩ := exists_subseq_ae_uniformCauchySeqOn h
  refine ⟨fun t ω ↦ limUnder atTop fun k ↦ Y (φ k) t ω,
    tendstoUcp_of_cauchy_of_ae_tendsto h hφ.tendsto_atTop fun T ↦ ?_⟩
  filter_upwards [hφ_cauchy] with ω hω t ht
  exact ((hω T).cauchySeq ht).tendsto_limUnder

end Cauchy

/-! ### Limits of processes with càdlàg paths -/

section Cadlag

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] [ClosedIciTopology ι]
  [(atTop : Filter ι).IsCountablyGenerated] [SeminormedAddCommGroup G] [CompleteSpace G]
  {Y : ℕ → ι → Ω → G} {Z : ι → Ω → G}

/-- For values in a complete space and a linearly ordered time index with closed intervals `Ici T`
and countably generated `atTop`, a limit uniformly on compacts in probability of processes with
almost surely càdlàg paths has almost surely càdlàg paths. -/
theorem TendstoUcp.ae_isCadlag (h : TendstoUcp P Y Z) (hY : ∀ n, ∀ᵐ ω ∂P, IsCadlag (Y n · ω)) :
    ∀ᵐ ω ∂P, IsCadlag (Z · ω) := by
  obtain ⟨φ, -, hφ⟩ := h.exists_subseq_ae_tendstoUniformlyOn
  filter_upwards [hφ, ae_all_iff.2 hY] with ω hω hYω
  exact (tendstoLocallyUniformly_of_forall_tendstoUniformlyOn_Iic hω).isCadlag
    (Frequently.of_forall fun k ↦ hYω (φ k))

/-- **Completeness for the convergence uniformly on compacts in probability, for adapted càdlàg
processes**: for a linearly ordered time index with closed intervals `Ici T` and countably generated
`atTop`, such as `ℕ` or `ℝ≥0`, a complete filtration and values in a separable complete space, a
sequence of strongly adapted processes with almost surely càdlàg paths which is Cauchy uniformly on
compacts in probability converges uniformly on compacts in probability to a strongly adapted
process, all of whose paths are càdlàg. -/
theorem exists_tendstoUcp_of_cauchy [SecondCountableTopology G] {𝓕 : Filtration ι mΩ}
    [𝓕.IsComplete P] (hY_cadlag : ∀ n, ∀ᵐ ω ∂P, IsCadlag (Y n · ω))
    (hY_adapted : ∀ n, StronglyAdapted 𝓕 (Y n))
    (h : ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε →
      Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤ ⨆ t ≤ T, ‖Y p.1 t ω - Y p.2 t ω‖ₑ}) atTop (𝓝 0)) :
    ∃ Z : ι → Ω → G, StronglyAdapted 𝓕 Z ∧ (∀ ω, IsCadlag (Z · ω)) ∧ TendstoUcp P Y Z := by
  obtain ⟨Z₀, hZ₀⟩ := exists_tendstoUcp_iff.2 h
  obtain ⟨Z, hZ_eq, hZ_cadlag⟩ :=
    exists_indist_forall_of_ae ⟨_, IsCadlag.const (c := 0)⟩ (hZ₀.ae_isCadlag hY_cadlag)
  have hZ : TendstoUcp P Y Z := hZ₀.congr_right hZ_eq
  exact ⟨Z, hZ.stronglyAdapted hY_adapted, hZ_cadlag, hZ⟩

end Cadlag

end TauCeti
