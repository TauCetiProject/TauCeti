/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Lattice
public import TauCeti.Algebra.Module.ZLattice.Quotient.Haar

/-!
# Haar measure of the flat lattice quotient

The homeomorphism from the flat Riemannian quotient to the topological additive quotient sends
its volume to the covolume-normalized quotient Haar measure. On an injective measurable part of
the Euclidean projection this measure agrees with Euclidean volume.
-/

public noncomputable section

open Bundle MeasureTheory Module Set TauCeti
open scoped ContDiff InnerProductSpace Manifold

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

/-- The Riemannian and additive quotients have the same topology. -/
def flatQuotientHomeomorph :
    L.FlatQuotient ≃ₜ (E ⧸ L.toAddSubgroup) :=
  (TauCeti.WithMetric.homeomorph (L.orbitRelQuotientMetric)).trans
    L.orbitRelQuotientContinuousAddEquiv.toHomeomorph

/-- The flat projection corresponds to the additive quotient projection. -/
theorem flatQuotientHomeomorph_comp_mk :
    (flatQuotientHomeomorph L : L.FlatQuotient → E ⧸ L.toAddSubgroup) ∘ L.flatQuotientMk =
      QuotientAddGroup.mk' L.toAddSubgroup := by
  funext x
  rw [Function.comp_apply, flatQuotientHomeomorph]
  refine (Homeomorph.trans_apply (WithMetric.homeomorph (L.orbitRelQuotientMetric))
    L.orbitRelQuotientContinuousAddEquiv.toHomeomorph (L.flatQuotientMk x)).trans ?_
  rw [WithMetric.coe_homeomorph, L.ofWithMetric_flatQuotientMk]
  exact L.orbitRelQuotientContinuousAddEquiv_mk x

variable [IsZLattice ℝ L] [MeasurableSpace E] [BorelSpace E]

/-- Riemannian volume transports to the Haar measure normalized by the lattice covolume. -/
theorem map_riemannianVolume_flatQuotient :
    (TauCeti.riemannianVolume 𝓘(ℝ, E) L.FlatQuotient).map (flatQuotientHomeomorph L) =
      ZLattice.quotientHaar L volume := by
  let b := Free.chooseBasis ℤ L
  have hm := L.measurePreserving_flatQuotientMk b
  rw [← hm.map_eq, Measure.map_map (flatQuotientHomeomorph L).continuous.measurable hm.measurable,
    flatQuotientHomeomorph_comp_mk]
  exact ((ZLattice.isAddFundamentalDomain_op b volume).addProjection_respects_measure
    (μ := ZLattice.quotientHaar L volume)).symm

/-- Injective measurable parts of the Euclidean cover retain their volume on the torus. -/
theorem quotientHaar_image_mk {A : Set E} (hA : MeasurableSet A)
    (h : InjOn (QuotientAddGroup.mk' L.toAddSubgroup) A) :
    ZLattice.quotientHaar L volume ((QuotientAddGroup.mk' L.toAddSubgroup) '' A) = volume A := by
  have hi := L.isLocalRiemannianIsometry_flatQuotientMk
  have hp : InjOn (L.flatQuotientMk) A := by
    intro x hx y hy heq
    apply h hx hy
    rw [← flatQuotientHomeomorph_comp_mk L, Function.comp_apply, Function.comp_apply, heq]
  have : IsContinuousRiemannianBundle E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  have hv := TauCeti.riemannianVolume_image_of_inner_mfderiv hA hp
    (fun x _ ↦ hi.inner_mfderiv x) rfl
  rw [TauCeti.riemannianVolume_eq_volume] at hv
  have he : flatQuotientHomeomorph L '' (L.flatQuotientMk '' A) =
      (QuotientAddGroup.mk' L.toAddSubgroup) '' A := by
    rw [← Set.image_comp, flatQuotientHomeomorph_comp_mk]
  rw [← he, ← map_riemannianVolume_flatQuotient L,
    (flatQuotientHomeomorph L).measurableEmbedding.map_apply,
    preimage_image_eq _ (flatQuotientHomeomorph L).injective, hv]

end Submodule
