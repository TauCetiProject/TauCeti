/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Tight
public import TauCeti.Probability.Process.SkorokhodSpace.Topology

import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Probability.Process.SkorokhodSpace.FixedJumps
import TauCeti.Probability.Process.SkorokhodSpace.Map.Basic
import TauCeti.Probability.Process.SkorokhodSpace.Measurable
import TauCeti.Probability.Process.SkorokhodSpace.Separable
import TauCeti.Topology.Separation.Regular

/-!
# Convergence in law of càdlàg paths and finite-dimensional laws

Convergence in law of random càdlàg paths on the half-line, for the J1 topology, is compared with
convergence of the finite-dimensional laws, the joint laws of the values at finitely many times.

If `X i → Z` in law, then the finite-dimensional laws converge at all times at which `Z` is almost
surely continuous (`MeasureTheory.TendstoInDistribution.cadlag_eval`, and
`MeasureTheory.TendstoInDistribution.cadlag_eval_apply` for the value at one time); by
`TauCeti.Cadlag.countable_setOf_not_ae_continuousAt` these are all but countably many times. At a
fixed jump time of `Z` they need not converge.

Conversely, if the laws of the `X i` are tight and the finite-dimensional laws converge to those of
`Z` at the times of some dense set, then `X i → Z` in law
(`TauCeti.Cadlag.tendstoInDistribution_of_isTight`). Tightness cannot be dropped: the point masses
at the spikes `1_{[1, 1 + 1/n)}` have finite-dimensional laws converging to those of the zero path
at every time other than `1`, and do not converge.

The converse rests on `TauCeti.Cadlag.eq_of_tendsto_of_tendsto_map_eval`: a weak limit is determined
by the limits of the finite-dimensional laws at a dense set of times, even though the times of that
set may all be fixed jump times of the limit. Its proof evaluates paths at times that move with the
index (`TauCeti.Cadlag.tendsto_map_eval`).

## Main declarations

* `TauCeti.Cadlag.tendsto_map_eval`: if laws of paths converge weakly and times `s i j` converge to
  times `t j` at which the limit is almost surely continuous, then the joint laws of the values at
  the times `s i` converge.
* `TauCeti.Cadlag.eq_of_tendsto_of_tendsto_map_eval`: identification of a weak limit from
  finite-dimensional laws.
* `TauCeti.Cadlag.tendsto_of_isTightMeasureSet`: weak convergence from tightness and convergence of
  the finite-dimensional laws, for probability measures on path space.
* `MeasureTheory.TendstoInDistribution.cadlag_eval` and
  `TauCeti.Cadlag.tendstoInDistribution_of_isTight`: the two directions for random paths.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, Theorem 7.8, p. 131.
* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999,
  Theorem 13.1, p. 139, for paths on `[0, 1]`.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

namespace TauCeti.Cadlag

variable {E ι : Type*} [MeasurableSpace E] {L : Filter ι}

section Pseudo

variable [PseudoEMetricSpace E] [SecondCountableTopology E] [BorelSpace E]
  {P : ι → ProbabilityMeasure (Cadlag E)} {Q R : ProbabilityMeasure (Cadlag E)}

/-- **Convergence of finite-dimensional laws, with moving times.** Let the laws `P i` of càdlàg
paths converge weakly to `Q`, and let the times `s i j` converge to `t j` for every `j`. If
`Q`-almost every path is continuous at each `t j`, then the joint laws under `P i` of the values at
the times `s i j` converge to the joint law under `Q` of the values at the times `t j`. -/
theorem tendsto_map_eval {J : Type*} [Countable J] (h : Tendsto P L (𝓝 Q)) {t : J → ℝ≥0}
    {s : ι → J → ℝ≥0} (hs : Tendsto s L (𝓝 t))
    (ht : ∀ j, ∀ᵐ x : Cadlag E ∂(Q : Measure (Cadlag E)), ContinuousAt x (t j)) :
    Tendsto (fun i ↦ (P i).map fun x j ↦ x (s i j)) L (𝓝 (Q.map fun x j ↦ x (t j))) := by
  -- Evaluate the pair of a random path and a deterministic vector of times.
  let ev : Cadlag E × (J → ℝ≥0) → J → E := fun p j ↦ p.1 (p.2 j)
  have hev : Measurable ev := Measurable.of_eval fun j ↦
    measurable_eval₂.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have hmap (μ : ProbabilityMeasure (Cadlag E)) (u : J → ℝ≥0) :
      (μ.prod (diracProba u)).map ev = μ.map fun x j ↦ x (u j) := by
    refine ProbabilityMeasure.toMeasure_injective ?_
    simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
      diracProba_toMeasure, Measure.prod_dirac]
    rw [Measure.map_map hev measurable_prodMk_right]
    rfl
  have hprod : Tendsto (fun i ↦ (P i).prod (diracProba (s i))) L (𝓝 (Q.prod (diracProba t))) :=
    (ProbabilityMeasure.continuous_prod.tendsto (Q, diracProba t)).comp
      (h.prodMk_nhds ((continuous_diracProba.tendsto t).comp hs))
  have hcont : ∀ᵐ p ∂(Q.prod (diracProba t) : Measure (Cadlag E × (J → ℝ≥0))),
      ContinuousAt ev p := by
    have hset : MeasurableSet {p | ContinuousAt ev p} := by
      simpa only [continuousAt_pi, ofPred_forall] using
        MeasurableSet.iInter fun j ↦ measurableSet_of_continuousAt fun p ↦ ev p j
    rw [ProbabilityMeasure.toMeasure_prod, diracProba_toMeasure, Measure.prod_dirac,
      ae_map_iff measurable_prodMk_right.aemeasurable hset]
    filter_upwards [ae_all_iff.2 ht] with x hx
    exact continuousAt_pi.2 fun j ↦ ContinuousAt.comp (x := (x, t))
      (g := fun p : Cadlag E × ℝ≥0 ↦ p.1 p.2) (f := fun p ↦ (p.1, p.2 j))
      (continuousAt_eval₂_iff.2 (hx j)) (by fun_prop)
  simpa only [hmap] using ProbabilityMeasure.tendsto_map_of_ae_continuousAt hprod
    (fun _ ↦ hev.aemeasurable) hcont

/-- Convergence of the finite-dimensional laws at finite sets of times in `S` gives convergence of
the joint laws of the values at a finite family of times in `S`, with possible repetitions. -/
private theorem tendsto_map_eval_of_forall_finset {S : Set ℝ≥0}
    (hfdd : ∀ J : Finset ℝ≥0, ↑J ⊆ S → Tendsto (fun i ↦ (P i).map fun x (t : J) ↦ x t) L
      (𝓝 (Q.map fun x (t : J) ↦ x t))) {J : Type*} [Finite J] {u : J → ℝ≥0} (hu : ∀ j, u j ∈ S) :
    Tendsto (fun i ↦ (P i).map fun x j ↦ x (u j)) L (𝓝 (Q.map fun x j ↦ x (u j))) := by
  have := Fintype.ofFinite J
  classical
  let K := Finset.univ.image u
  have hK (j : J) : u j ∈ K := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hmap (μ : ProbabilityMeasure (Cadlag E)) :
      (μ.map fun x (s : K) ↦ x s).map (fun y j ↦ y ⟨u j, hK j⟩) = μ.map fun x j ↦ x (u j) := by
    refine ProbabilityMeasure.toMeasure_injective ?_
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (by fun_prop) (measurable_finsetRestrict_eval K)]
    rfl
  have hcont : Continuous fun (y : K → E) j ↦ y ⟨u j, hK j⟩ := by fun_prop
  simpa only [hmap, comp_def] using ((ProbabilityMeasure.continuous_map hcont).tendsto _).comp
    (hfdd K (by simpa [K, Set.range_subset_iff] using hu))

/-- **Finite-dimensional laws identify a weak limit.** If the laws `P i` of càdlàg paths converge
weakly to `R`, and their finite-dimensional laws at the times of a dense set `S` converge to those
of `Q`, then `R = Q`. The times in `S` may be fixed jump times of `R`. -/
theorem eq_of_tendsto_of_tendsto_map_eval [L.NeBot] (h : Tendsto P L (𝓝 R)) {S : Set ℝ≥0}
    (hS : Dense S)
    (hfdd : ∀ J : Finset ℝ≥0, ↑J ⊆ S → Tendsto (fun i ↦ (P i).map fun x (t : J) ↦ x t) L
      (𝓝 (Q.map fun x (t : J) ↦ x t))) :
    R = Q := by
  refine ProbabilityMeasure.toMeasure_injective <|
    measure_ext_of_eval (dense_setOf_ae_continuousAt (R : Measure (Cadlag E))) fun J hJ ↦ ?_
  choose u _ huS hu using fun t : J ↦ hS.exists_seq_strictAnti_tendsto (t : ℝ≥0)
  -- Along times `u t k ∈ S` decreasing to `t`, the laws `P i` converge jointly in `i` and `k`.
  have hjoint : Tendsto (fun p : ι × ℕ ↦ (P p.1).map fun x (t : J) ↦ x (u t p.2)) (L ×ˢ atTop)
      (𝓝 (R.map fun x (t : J) ↦ x t)) :=
    tendsto_map_eval (h.comp tendsto_fst)
      (tendsto_pi_nhds.2 fun t ↦ (hu t).comp tendsto_snd) fun t ↦ hJ t.property
  have hfst (k : ℕ) : Tendsto (fun i ↦ (P i).map fun x (t : J) ↦ x (u t k)) L
      (𝓝 (Q.map fun x (t : J) ↦ x (u t k))) :=
    tendsto_map_eval_of_forall_finset hfdd fun t ↦ (huS t k).2
  have hsnd : Tendsto (fun k ↦ Q.map fun x (t : J) ↦ x (u t k)) atTop
      (𝓝 (Q.map fun x (t : J) ↦ x t)) :=
    (tendstoInDistribution_of_ae_tendsto (μ' := (Q : Measure (Cadlag E)))
      (fun k ↦ (Measurable.of_eval fun t ↦ measurable_eval (u t k)).aemeasurable)
      (measurable_finsetRestrict_eval J).aemeasurable (ae_of_all _ fun x ↦ tendsto_pi_nhds.2 fun t ↦
        (x.isCadlag.isRightContinuous t).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨hu t, .of_forall fun k ↦ (huS t k).1⟩))).tendsto
  have hlim : Tendsto (fun k ↦ Q.map fun x (t : J) ↦ x (u t k)) atTop
      (𝓝 (R.map fun x (t : J) ↦ x t)) :=
    hjoint.tendsto_of_forall_tendsto' hfst
  simpa using congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hlim hsnd)

/-- **Weak convergence from tightness and finite-dimensional laws**, for laws of càdlàg paths. If
the laws `P i` form a tight set and their finite-dimensional laws at the times of a dense set `S`
converge to those of `Q`, then `P i → Q` weakly. -/
theorem tendsto_of_isTightMeasureSet
    (htight : IsTightMeasureSet (range fun i ↦ (P i : Measure (Cadlag E))))
    {S : Set ℝ≥0} (hS : Dense S)
    (hfdd : ∀ J : Finset ℝ≥0, ↑J ⊆ S → Tendsto (fun i ↦ (P i).map fun x (t : J) ↦ x t) L
      (𝓝 (Q.map fun x (t : J) ↦ x t))) :
    Tendsto P L (𝓝 Q) := by
  -- Prokhorov's theorem needs a separated space: pass to paths in the separation quotient of `E`.
  borelize (SeparationQuotient E)
  have : SecondCountableTopology (SeparationQuotient E) :=
    Topology.IsOpenQuotientMap.secondCountableTopology SeparationQuotient.isOpenQuotientMap_mk
  have hmk : Continuous (SeparationQuotient.mk : E → SeparationQuotient E) :=
    SeparationQuotient.continuous_mk
  let p : Cadlag E → Cadlag (SeparationQuotient E) := map SeparationQuotient.mk
  have hp : Topology.IsInducing p := SeparationQuotient.isInducing_mk.cadlagMap
  refine hp.tendsto_probabilityMeasure_map_iff.1 ?_
  have hK : IsCompact (closure (range fun i ↦ (P i).map p)) := by
    refine isCompact_closure_of_isTightMeasureSet ((htight.map hp.continuous).subset ?_)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨_, mem_range_self i, (ProbabilityMeasure.toMeasure_map ..).symm⟩
  have hmap (J : Finset ℝ≥0) (μ : ProbabilityMeasure (Cadlag E)) :
      (μ.map p).map (fun x (t : J) ↦ x t) =
        (μ.map fun x (t : J) ↦ x t).map fun y t ↦ SeparationQuotient.mk (y t) := by
    refine ProbabilityMeasure.toMeasure_injective ?_
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (measurable_finsetRestrict_eval J) hp.continuous.measurable,
      Measure.map_map (Pi.continuous_postcomp' fun _ ↦ hmk).measurable
        (measurable_finsetRestrict_eval J)]
    simp only [comp_def, p, map_apply _ hmk]
  have hfdd' (J : Finset ℝ≥0) (hJ : ↑J ⊆ S) :
      Tendsto (fun i ↦ ((P i).map p).map fun x (t : J) ↦ x t) L
        (𝓝 ((Q.map p).map fun x (t : J) ↦ x t)) := by
    simpa only [hmap, comp_def] using ((ProbabilityMeasure.continuous_map
      (Pi.continuous_postcomp' fun _ ↦ hmk)).tendsto _).comp (hfdd J hJ)
  -- By compactness the image laws converge along every ultrafilter, and the limit is identified.
  refine (tendsto_iff_ultrafilter ..).2 fun U hU ↦ ?_
  obtain ⟨R, -, hR⟩ := hK.ultrafilter_le_nhds' (U.map fun i ↦ (P i).map p)
    (Ultrafilter.mem_map.2 (univ_mem' fun i ↦ subset_closure ⟨i, rfl⟩))
  rwa [← eq_of_tendsto_of_tendsto_map_eval hR hS fun J hJ ↦ (hfdd' J hJ).mono_left hU]

end Pseudo

section RandomPaths

variable {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {Ω' : Type*} {m' : MeasurableSpace Ω'} {μ' : Measure Ω'}
  [IsProbabilityMeasure μ']

/-- **Convergence in law gives convergence of finite-dimensional laws.** If random càdlàg paths
`X i` converge in distribution to `Z`, then so do their values at any finite set of times at which
`Z` is almost surely continuous. By `TauCeti.Cadlag.countable_setOf_not_ae_continuousAt`, all but
countably many times qualify. -/
theorem _root_.MeasureTheory.TendstoInDistribution.cadlag_eval [PseudoEMetricSpace E]
    [SecondCountableTopology E] [BorelSpace E] {X : ∀ i, Ω i → Cadlag E} {Z : Ω' → Cadlag E}
    (h : TendstoInDistribution X L Z μ μ') {J : Finset ℝ≥0}
    (hJ : ∀ t ∈ J, ∀ᵐ ω ∂μ', ContinuousAt (Z ω) t) :
    TendstoInDistribution (fun i ω (t : J) ↦ X i ω t) L (fun ω (t : J) ↦ Z ω t) μ μ' := by
  refine h.comp_of_ae_continuousAt (g := fun x (t : J) ↦ x t)
    (fun _ ↦ (measurable_finsetRestrict_eval J).aemeasurable) ?_
  simp only [continuousAt_pi, continuousAt_eval_iff]
  exact ae_all_iff.2 fun t ↦
    (ae_map_iff h.aemeasurable_limit (measurableSet_setOf_continuousAt _)).2 (hJ t t.property)

/-- If random càdlàg paths `X i` converge in distribution to `Z`, then so do their values at any
time at which `Z` is almost surely continuous. -/
theorem _root_.MeasureTheory.TendstoInDistribution.cadlag_eval_apply [PseudoEMetricSpace E]
    [BorelSpace E] {X : ∀ i, Ω i → Cadlag E} {Z : Ω' → Cadlag E}
    (h : TendstoInDistribution X L Z μ μ') {t : ℝ≥0} (ht : ∀ᵐ ω ∂μ', ContinuousAt (Z ω) t) :
    TendstoInDistribution (fun i ω ↦ X i ω t) L (fun ω ↦ Z ω t) μ μ' :=
  h.comp_of_ae_continuousAt (fun _ ↦ (measurable_eval t).aemeasurable) <| by
    simpa only [continuousAt_eval_iff] using
      (ae_map_iff h.aemeasurable_limit (measurableSet_setOf_continuousAt t)).2 ht

/-- **Convergence in law from tightness and finite-dimensional laws.** Random càdlàg paths `X i`
whose laws are tight, and whose finite-dimensional laws at the times of a dense set `S` converge to
those of `Z`, converge in distribution to `Z`. The convergence `hfdd` contains the almost
everywhere measurability of the finite-dimensional evaluations, hence that of the random paths. -/
theorem tendstoInDistribution_of_isTight [PseudoEMetricSpace E] [SecondCountableTopology E]
    [BorelSpace E] {X : ∀ i, Ω i → Cadlag E} {Z : Ω' → Cadlag E}
    (htight : IsTightMeasureSet (range fun i ↦ (μ i).map (X i))) {S : Set ℝ≥0} (hS : Dense S)
    (hfdd : ∀ J : Finset ℝ≥0, ↑J ⊆ S →
      TendstoInDistribution (fun i ω (t : J) ↦ X i ω t) L (fun ω (t : J) ↦ Z ω t) μ μ') :
    TendstoInDistribution X L Z μ μ' := by
  have hfdd₁ (t : ℝ≥0) (ht : t ∈ S) := hfdd {t} (by simpa using ht)
  have hX (i : ι) : AEMeasurable (X i) (μ i) := (aemeasurable_iff_eval_of_dense hS).2 fun t ht ↦
    aemeasurable_pi_iff.1 ((hfdd₁ t ht).forall_aemeasurable i) ⟨t, by simp⟩
  have hZ : AEMeasurable Z μ' := (aemeasurable_iff_eval_of_dense hS).2 fun t ht ↦
    aemeasurable_pi_iff.1 (hfdd₁ t ht).aemeasurable_limit ⟨t, by simp⟩
  refine ⟨hX, hZ, tendsto_of_isTightMeasureSet htight hS fun J hJ ↦ ?_⟩
  have hJm := measurable_finsetRestrict_eval (E := E) J
  simpa only [Measure.toProbabilityMeasure_map_map hJm.aemeasurable (hX _),
    Measure.toProbabilityMeasure_map_map hJm.aemeasurable hZ, comp_def] using
    (hfdd J hJ).tendsto

end RandomPaths

end TauCeti.Cadlag
