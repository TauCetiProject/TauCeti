/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Geometry.Manifold.SMulGroupoid.Measure
public import TauCeti.Geometry.Manifold.Translation.Groupoid
public import TauCeti.MeasureTheory.Group.TypeTags
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The volume of a flat torus

The quotient `E / L` of a real vector space by a lattice has a translation atlas, so an additive
Haar measure of `E` defines a measure on it. The total mass is the covolume of `L`.

## Main results

* `TauCeti.localInverseAt_mem_maximalAtlas_translationGroupoid`: every local inverse of the
  projection `E → E / L` is a chart of the maximal translation atlas.
* `TauCeti.smulGroupoidMeasure_quotient_univ`: the torus `E / L` has volume `covolume L`.
-/

public section

open MeasureTheory Set Topology

namespace TauCeti

section Atlas

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E]
  [ContinuousAdd E] (L : Submodule ℤ E) [ProperlyDiscontinuousVAdd L E]

/-- Every local inverse of the projection `E → E / L` is a chart of the maximal translation atlas
of `E / L`. -/
theorem localInverseAt_mem_maximalAtlas_translationGroupoid
    (hf : IsLocalHomeomorph (Quotient.mk (AddAction.orbitRel L E))) (z : E) :
    hf.localInverseAt z ∈
      (translationGroupoid E).maximalAtlas (AddAction.orbitRel.Quotient L E) := by
  refine hf.localInverseAt_mem_maximalAtlas_smulGroupoid Quotient.out_eq (fun z w hzw ↦ ?_) z
  obtain ⟨l, hl⟩ := AddAction.mem_orbit_iff.1 (AddAction.orbitRel_apply.1 (Quotient.exact hzw.symm))
  refine ⟨.ofAdd (l : E), hl, .of_forall fun y ↦ Quotient.sound ?_⟩
  exact AddAction.orbitRel_apply.2 (AddAction.mem_orbit y l)

end Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
  [MeasurableSpace (AddAction.orbitRel.Quotient L E)] [BorelSpace (AddAction.orbitRel.Quotient L E)]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **The volume of a flat torus** `E / L` is the covolume of the lattice `L`. -/
theorem smulGroupoidMeasure_quotient_univ :
    smulGroupoidMeasure (Multiplicative E) μ (AddAction.orbitRel.Quotient L E) univ =
      ENNReal.ofReal (ZLattice.covolume L μ) := by
  have hloc : IsLocalHomeomorph (Quotient.mk (AddAction.orbitRel L E)) :=
    isLocalHomeomorph_quotientMk_of_properlyDiscontinuousVAdd
  let b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  have hb : Submodule.span ℤ (range b) = L := Module.Basis.ofZLatticeBasis_span ..
  have hF := ZSpan.fundamentalDomain_measurableSet b
  -- The projection maps the fundamental domain of `b` bijectively onto the quotient.
  have hinj : InjOn (Quotient.mk (AddAction.orbitRel L E)) (ZSpan.fundamentalDomain b) := by
    intro x hx y hy hxy
    obtain ⟨l, hl⟩ := AddAction.mem_orbit_iff.1 (AddAction.orbitRel_apply.1 (Quotient.exact hxy))
    rw [← ZSpan.fract_eq_self.2 hx, ← ZSpan.fract_eq_self.2 hy, ZSpan.fract_eq_fract, hb,
      ← hl, Submodule.vadd_def, vadd_eq_add]
    simp
  have himage : Quotient.mk (AddAction.orbitRel L E) '' ZSpan.fundamentalDomain b = univ := by
    refine eq_univ_of_forall fun q ↦ ?_
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    refine ⟨ZSpan.fract b x, ZSpan.fract_mem_fundamentalDomain b x, Quotient.sound ?_⟩
    refine AddAction.orbitRel_apply.2 (AddAction.mem_orbit_iff.2
      ⟨-⟨ZSpan.floor b x, hb.le (ZSpan.floor b x).property⟩, ?_⟩)
    rw [ZSpan.fract_apply, Submodule.vadd_def, vadd_eq_add, sub_eq_neg_add]
    rfl
  rw [← himage, smulGroupoidMeasure_image_eq _ hF
    (hloc.continuous.continuousOn.measurableEmbedding hF hinj) fun x _ ↦
      ⟨_, localInverseAt_mem_maximalAtlas_translationGroupoid L hloc x,
        hloc.self_mem_localInverseAt_target, by rw [hloc.localInverseAt_symm]⟩,
    ZLattice.covolume_eq_measure_fundamentalDomain L μ
      (ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L) μ),
    ofReal_measureReal (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne]

end TauCeti
