/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Parameter integrals of locally integrable functions

Let `f` be a function on `X × Y` that is integrable on `K × Y` for every compact `K ⊆ s`. This holds
for instance if `f` is integrable on `s × Y`, but `f` need not be integrable near the boundary of
`s`. If `X` is locally compact and `s` is locally closed, for instance open or closed, then the
parameter integral `x ↦ ∫ y, f (x, y)` is locally integrable on `s`. Fubini's theorem holds against
continuous weights with compact support in `s`, and needs neither of these two assumptions.

If `Y` is compact, a continuous function on `X × Y` is integrable on the cylinder over some
neighbourhood of each point of `X`, for any measure on `X × Y` with locally finite first marginal.

## Main results

* `TauCeti.locallyIntegrableOn_integral_prod_left`: local integrability of the parameter integral.
* `TauCeti.integral_smul_integral_prod_left`: Fubini's theorem against a continuous weight with
  compact support.
* `Continuous.integrableAtFilter_comap_fst`: integrability of a continuous function on cylinders
  over small neighbourhoods, for a compact second factor.
-/

public section

open MeasureTheory Set Filter Topology

namespace TauCeti

variable {X Y F : Type*} [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} {ν : Measure Y} [SFinite ν]
  {s : Set X} {f : X × Y → F}

/-- Let `s` be a locally closed subset, for instance an open or a closed one, of a locally compact
space. If `f` is integrable on `K × Y` for every compact `K ⊆ s`, its integral over the second
variable is locally integrable on `s`. -/
theorem locallyIntegrableOn_integral_prod_left [LocallyCompactSpace X] (hs : IsLocallyClosed s)
    (hf : ∀ K ⊆ s, IsCompact K → Integrable f ((μ.restrict K).prod ν)) :
    LocallyIntegrableOn (fun x => ∫ y, f (x, y) ∂ν) s μ :=
  (locallyIntegrableOn_iff hs).2 fun K hK hKc => (hf K hK hKc).integral_prod_left

/-- **Fubini's theorem against a continuous weight with compact support.** It suffices that `f` is
integrable on `K × Y` for every compact `K ⊆ s`, where `s` contains the support of the weight. -/
theorem integral_smul_integral_prod_left [OpensMeasurableSpace X] [SFinite μ]
    (hf : ∀ K ⊆ s, IsCompact K → Integrable f ((μ.restrict K).prod ν)) {φ : X → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ s) :
    ∫ x, φ x • ∫ y, f (x, y) ∂ν ∂μ = ∫ y, ∫ x, φ x • f (x, y) ∂μ ∂ν := by
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  have hint : Integrable (fun z : X × Y => φ z.1 • f z) ((μ.restrict (tsupport φ)).prod ν) :=
    (hf _ hφs hφc).bdd_smul C (hφ.measurable.comp measurable_fst).aestronglyMeasurable
      (.of_forall fun z => hC z.1)
  have hset (g : X → F) : ∫ x in tsupport φ, φ x • g x ∂μ = ∫ x, φ x • g x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  calc ∫ x, φ x • ∫ y, f (x, y) ∂ν ∂μ
      = ∫ x in tsupport φ, ∫ y, φ x • f (x, y) ∂ν ∂μ := by
        rw [← hset]
        simp only [integral_smul]
    _ = ∫ y, ∫ x in tsupport φ, φ x • f (x, y) ∂μ ∂ν := integral_integral_swap hint
    _ = ∫ y, ∫ x, φ x • f (x, y) ∂μ ∂ν := by simp only [hset]

end TauCeti

/-- Let `Y` be compact and let `ρ` be a measure on `X × Y` with locally finite first marginal. A
continuous function on `X × Y` is integrable on the cylinder over some neighbourhood of each point
of `X`. -/
theorem Continuous.integrableAtFilter_comap_fst {X Y F : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopologyEither X Y]
    [NormedAddCommGroup F] [SecondCountableTopologyEither (X × Y) F] {f : X × Y → F}
    (hf : Continuous f) (ρ : Measure (X × Y)) [IsLocallyFiniteMeasure ρ.fst] (x : X) :
    IntegrableAtFilter f ((𝓝 x).comap Prod.fst) ρ := by
  let g : C(X, C(Y, F)) := ContinuousMap.curry ⟨f, hf⟩
  have hbdd : ∀ᶠ z in 𝓝 x, ‖g z‖ < ‖g x‖ + 1 :=
    g.continuous.norm.continuousAt.eventually_lt_const (lt_add_one _)
  obtain ⟨s, hs, hsfin⟩ := ρ.fst.finiteAt_nhds x
  obtain ⟨t, hts, ht, hxt⟩ := mem_nhds_iff.1 (inter_mem hs hbdd)
  have htfin : ρ (Prod.fst ⁻¹' t) ≠ ⊤ := by
    rw [← Measure.fst_apply ht.measurableSet]
    exact ((measure_mono (hts.trans inter_subset_left)).trans_lt hsfin).ne
  refine ⟨_, preimage_mem_comap (ht.mem_nhds hxt), Measure.integrableOn_of_bounded
    (M := ‖g x‖ + 1) htfin hf.aestronglyMeasurable
    ((ae_restrict_iff' (measurable_fst ht.measurableSet)).2 (Eventually.of_forall fun p hp ↦ ?_))⟩
  exact ((g p.1).norm_coe_le_norm p.2).trans (le_of_lt (hts hp).2)
