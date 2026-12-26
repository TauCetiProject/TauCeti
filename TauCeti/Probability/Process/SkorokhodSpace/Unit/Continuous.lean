/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.CompactConvergence
public import TauCeti.Probability.Process.SkorokhodSpace.Unit.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Continuous paths among the càdlàg paths of the unit interval

J1 convergence to a continuous path of the unit interval is uniform convergence, even when the
approximating paths jump (`TauCeti.CadlagUnit.tendsto_iff_tendstoUniformly`). In particular the
continuous paths, with the topology of uniform convergence, form a closed subspace of
`D([0,1]; E)` (`TauCeti.CadlagUnit.isClosedEmbedding_ofContinuous`), so convergence in law of
continuous random paths transfers to `D([0,1]; E)`.

The half-line analogues are in `TauCeti.Probability.Process.SkorokhodSpace.Continuous`.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §12, p. 124.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  commit `3fe0ebb65a83f140bcdc288df6a00d659476cba3`, `BGW/Skorokhod/ContinuousEmbedding.lean`:
  `BGW.Skorokhod.isClosedEmbedding_ofContinuous`, the closed embedding on `[0,T]` (statement
  reference only).
-/

public section

open Filter Set Topology
open scoped ENNReal unitInterval

namespace TauCeti.CadlagUnit

variable {E ι : Type*}

section
variable [TopologicalSpace E]

/-- Regard a continuous path as a càdlàg path. -/
def ofContinuous (f : C(I, E)) : CadlagUnit E := ⟨f, f.continuous.isCadlag⟩

/-- The inclusion preserves the underlying function. -/
@[simp] theorem coe_ofContinuous (f : C(I, E)) : ⇑(ofContinuous f) = ⇑f := (rfl)

/-- The image of the inclusion consists exactly of the continuous paths. -/
theorem mem_range_ofContinuous {x : CadlagUnit E} : x ∈ range ofContinuous ↔ Continuous x := by
  constructor
  · rintro ⟨f, rfl⟩
    rw [coe_ofContinuous]
    exact f.continuous
  · intro hx
    exact ⟨⟨x, hx⟩, ext fun t ↦ by rw [coe_ofContinuous, ContinuousMap.coe_mk]⟩

end

variable [PseudoEMetricSpace E] {l : Filter ι} {x : ι → CadlagUnit E} {y : CadlagUnit E}

/-- Uniform convergence implies J1 convergence, even at discontinuous limits. -/
theorem tendsto_of_tendstoUniformly (h : TendstoUniformly (fun i ↦ ⇑(x i)) y l) :
    Tendsto x l (𝓝 y) := by
  rw [EMetric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  filter_upwards [EMetric.tendstoUniformly_iff.1 h δ hδ] with i hi
  rw [edist_comm]
  exact (edist_le_of_forall_edist_le fun t ↦ (hi t).le).trans_lt hδε

/-- J1 convergence to a continuous path is uniform convergence. The approximating paths need only
be càdlàg. -/
theorem tendsto_iff_tendstoUniformly (hy : Continuous y) :
    Tendsto x l (𝓝 y) ↔ TendstoUniformly (fun i ↦ ⇑(x i)) y l := by
  refine ⟨fun h ↦ EMetric.tendstoUniformly_iff.2 fun ε hε ↦ ?_, tendsto_of_tendstoUniformly⟩
  have hε2 := ENNReal.half_pos hε.ne'
  obtain ⟨δ, hδ, hyδ⟩ := EMetric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hy) _ hε2
  filter_upwards [EMetric.tendsto_nhds.1 h _ (lt_min hε2 hδ)] with i hi t
  rw [edist_comm] at hi
  obtain ⟨r, hr, hxy⟩ := exists_orderIso_of_edist_lt hi
  -- Compare both paths with `y` at the time `s` which `r` sends to `t`.
  obtain ⟨s, rfl⟩ := r.surjective t
  calc edist (y (r s)) (x i (r s)) ≤ edist (y (r s)) (y s) + edist (y s) (x i (r s)) :=
        edist_triangle _ _ _
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add
        (hyδ ((hr s).trans_le (min_le_right _ _))) ((hxy s).trans_le (min_le_left _ _))
    _ = ε := ENNReal.add_halves ε

/-- The continuous paths, with the topology of uniform convergence, form a closed subspace of the
J1 space of càdlàg paths on the unit interval. -/
theorem isClosedEmbedding_ofContinuous : IsClosedEmbedding (ofContinuous (E := E)) := by
  have hlim {l : Filter C(I, E)} {g : C(I, E)} :
      Tendsto ofContinuous l (𝓝 (ofContinuous g)) ↔ l ≤ 𝓝 g := by
    rw [tendsto_iff_tendstoUniformly (by rw [coe_ofContinuous]; exact g.continuous),
      ← tendsto_id', ContinuousMap.tendsto_iff_tendstoUniformly]
    simp only [id_eq, coe_ofContinuous]
  refine ⟨⟨isInducing_iff_nhds.2 fun f ↦ ?_, fun f g h ↦ ?_⟩, ?_⟩
  · exact le_antisymm (hlim.2 le_rfl).le_comap (hlim.1 tendsto_comap)
  · exact DFunLike.coe_injective (by rw [← coe_ofContinuous, h, coe_ofContinuous])
  · refine isClosed_iff_frequently.2 fun y hy ↦ mem_range_ofContinuous.2 ?_
    refine continuous_of_uniform_approx_of_continuous fun u hu ↦ ?_
    obtain ⟨ε, hε, hεu⟩ := mem_uniformity_edist.1 hu
    obtain ⟨z, hz, hzy⟩ := (hy.and_eventually (Metric.eball_mem_nhds y hε)).exists
    rw [edist_comm] at hzy
    obtain ⟨r, -, hr⟩ := exists_orderIso_of_edist_lt hzy
    exact ⟨z ∘ r, (mem_range_ofContinuous.1 hz).comp r.continuous, fun t ↦ hεu (hr t)⟩

end TauCeti.CadlagUnit
