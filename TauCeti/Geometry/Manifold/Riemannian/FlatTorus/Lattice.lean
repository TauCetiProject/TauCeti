/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.Riemannian.EuclideanOrbitSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
public import TauCeti.Topology.MetricSpace.IsometricSMul

/-!
# Flat quotients by Euclidean lattices

The translations of a Euclidean space `E` by the vectors of a discrete subgroup `L` form a free,
properly discontinuous action by isometries, so the Euclidean metric descends to the quotient
(`TauCeti.EuclideanAddOrbitSpace.metric`), and the projection is a local Riemannian isometry. For a
full lattice the Riemannian volume of the quotient is its covolume.
-/

public section

noncomputable section

open Bundle Function MeasureTheory Module Set TauCeti ZLattice
open scoped ContDiff InnerProductSpace Manifold

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

local notation "𝓘E" => 𝓘(ℝ, E)
local notation "Q" => AddAction.orbitRel.Quotient L E
local notation "q" => _root_.Quotient.mk (AddAction.orbitRel L E)

/-- The tangent bundle of the orbit space equipped with the descended Euclidean metric. -/
abbrev orbitRelQuotientRiemannianBundle : RiemannianBundle (fun x : Q ↦ TangentSpace 𝓘E x) :=
  ⟨(EuclideanAddOrbitSpace.metric L E).toRiemannianMetric⟩

/-- In the quotient charts the descended metric is the Euclidean inner product. -/
@[simp]
theorem orbitRelQuotient_metric_inner_mk (x v w : E) :
    (EuclideanAddOrbitSpace.metric L E).inner (q x) v w = ⟪v, w⟫_ℝ :=
  EuclideanAddOrbitSpace.metric_inner_addQuotientMk L x v w

/-- The quotient by a discrete subgroup equipped with its descended Euclidean metric. The projection
from `E` is `TauCeti.EuclideanAddOrbitSpace.mk L E`. -/
abbrev FlatQuotient := EuclideanAddOrbitSpace L E

/-- The differential of the flat quotient projection is the identity in quotient charts. -/
theorem hasMFDerivAt_flatQuotient_mk (x : E) :
    HasMFDerivAt 𝓘E 𝓘E (EuclideanAddOrbitSpace.mk L E) x (ContinuousLinearMap.id ℝ E) := by
  rw [EuclideanAddOrbitSpace.mk_eq_comp]
  -- Both tangent spaces are the model space; composing their identity maps computes to `id`.
  convert (WithMetric.hasMFDerivAt_toWithMetric (g := EuclideanAddOrbitSpace.metric L E)
    (q x)).comp x (L.hasMFDerivAt_orbitRelQuotient_mk x) using 1
  rfl

/-- In quotient charts the tangent map of the projection is the identity. -/
@[simp]
theorem mfderiv_flatQuotient_mk (x : E) :
    mfderiv 𝓘E 𝓘E (EuclideanAddOrbitSpace.mk L E) x = ContinuousLinearMap.id ℝ E :=
  (hasMFDerivAt_flatQuotient_mk L x).mfderiv

/-- Two points have the same image exactly when their difference belongs to the lattice. This is not
a `simp` lemma, since `simp` proves it from `TauCeti.EuclideanAddOrbitSpace.mk_eq_mk_iff` and
`Submodule.mem_orbit_iff_sub_mem`. -/
theorem flatQuotient_mk_eq_mk_iff {x y : E} :
    EuclideanAddOrbitSpace.mk L E x = EuclideanAddOrbitSpace.mk L E y ↔ x - y ∈ L := by
  simp

/-- Translation by a lattice vector leaves the flat quotient projection unchanged. -/
@[simp]
theorem flatQuotient_mk_add_of_mem (x : E) {l : E} (hl : l ∈ L) :
    EuclideanAddOrbitSpace.mk L E (x + l) = EuclideanAddOrbitSpace.mk L E x := by
  rw [flatQuotient_mk_eq_mk_iff, add_sub_cancel_left]
  exact hl

/-- A half-open fundamental parallelepiped parametrizes the entire flat torus bijectively. -/
theorem bijOn_flatQuotient_mk_fundamentalDomain [IsZLattice ℝ L] {ι : Type*}
    (b : Basis ι ℤ L) :
    BijOn (EuclideanAddOrbitSpace.mk L E) (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) univ := by
  rw [EuclideanAddOrbitSpace.mk_eq_comp, ← WithMetric.coe_homeomorph_symm]
  exact (WithMetric.homeomorph (EuclideanAddOrbitSpace.metric L E)).symm.bijective.bijOn_univ.comp
    (L.bijOn_orbitRelQuotient_mk_fundamentalDomain b)

variable [IsZLattice ℝ L] [MeasurableSpace E] [BorelSpace E]

/-- Euclidean volume restricted to a fundamental parallelepiped pushes forward to the
Riemannian volume of the flat torus. -/
theorem measurePreserving_flatQuotient_mk {ι : Type*} (b : Basis ι ℤ L) :
    MeasurePreserving (EuclideanAddOrbitSpace.mk L E)
      (volume.restrict (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)))
      (riemannianVolume 𝓘E (FlatQuotient L)) := by
  have : Finite ι := Module.Finite.finite_basis b
  let := Fintype.ofFinite ι
  let D := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hD : MeasurableSet D := ZSpan.fundamentalDomain_measurableSet _
  have hb := bijOn_flatQuotient_mk_fundamentalDomain L b
  have hq := EuclideanAddOrbitSpace.isLocalRiemannianIsometry_mk L (E := E)
  have hm := hq.contMDiff.continuous.measurable
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs)]
  have hi : EuclideanAddOrbitSpace.mk L E '' ((EuclideanAddOrbitSpace.mk L E ⁻¹' s) ∩ D) = s := by
    rw [image_preimage_inter, hb.image_eq, inter_univ]
  have hv := riemannianVolume_image_of_inner_mfderiv ((hm hs).inter hD)
    (hb.injOn.mono inter_subset_right) (fun x _ ↦ hq.inner_mfderiv x) rfl
  rw [hi, riemannianVolume_eq_volume] at hv
  exact hv.symm

/-- The Riemannian volume of a flat torus is the Euclidean covolume of its lattice. -/
theorem riemannianVolume_univ_flatQuotient_eq_covolume :
    riemannianVolume 𝓘E (FlatQuotient L) univ = ENNReal.ofReal (covolume L volume) := by
  let b := Free.chooseBasis ℤ L
  have h := (measurePreserving_flatQuotient_mk L b).measure_preimage
    (s := univ) MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ, Measure.restrict_apply_univ] at h
  rw [← h,
    covolume_eq_measure_fundamentalDomain _ _ (isAddFundamentalDomain b volume), measureReal_def,
    ENNReal.ofReal_toReal (ne_of_lt (ZSpan.fundamentalDomain_isBounded _).measure_lt_top)]

/-- The real-valued Riemannian volume of a flat torus is its lattice covolume. -/
theorem riemannianVolume_real_univ_flatQuotient_eq_covolume :
    (riemannianVolume 𝓘E (FlatQuotient L)).real univ = covolume L volume := by
  rw [measureReal_def, riemannianVolume_univ_flatQuotient_eq_covolume,
    ENNReal.toReal_ofReal (covolume_pos L volume).le]

end Submodule
