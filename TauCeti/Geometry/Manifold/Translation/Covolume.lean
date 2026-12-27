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

* `TauCeti.smulGroupoidMeasure_quotient_univ`: the torus `E / L` has volume `covolume L`.
-/

public section

open MeasureTheory Set Topology

namespace TauCeti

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
  let b := Module.Free.chooseBasis ℤ L
  have hF := ZSpan.fundamentalDomain_measurableSet (b.ofZLatticeBasis ℝ)
  have hb := L.bijOn_orbitRelQuotient_mk_fundamentalDomain b
  rw [← hb.image_eq, smulGroupoidMeasure_image_eq _ hF
    (hloc.continuous.continuousOn.measurableEmbedding hF hb.injOn) fun x _ ↦
      ⟨_, localInverseAt_mem_maximalAtlas_translationGroupoid (Γ := L) (E := E)
          (fun l ↦ ⟨l, fun x ↦ by rw [Submodule.vadd_def, vadd_eq_add]⟩) hloc x,
        hloc.self_mem_localInverseAt_target, by rw [hloc.localInverseAt_symm]⟩,
    ZLattice.covolume_eq_measure_fundamentalDomain L μ
      (ZLattice.isAddFundamentalDomain b μ),
    ofReal_measureReal (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne]

end TauCeti
