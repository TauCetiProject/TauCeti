/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Tactic.TypeStar

/-!
# Agreement of isometric actions outside null sets

Suppose a group acts faithfully by isometries on a pseudo-metric space, and a measure gives
zero mass to the perpendicular bisector of any two distinct points. Distinct group elements
then agree only on a null set. Consequently, if an element agrees with a countable family of
elements on a set of positive measure, it belongs to that family.

The countable-family argument adapts the idea of `countable_pgl_agreement_with_family` in
`LowDimensionalTopology/Geometry/GeodesicRigidity/Chapter03/ProjectiveLineAgreement.lean` from
[shuxuezhuyi/lean-low-dimensional-topology](https://github.com/shuxuezhuyi/lean-low-dimensional-topology)
(Apache 2.0). Here null agreement sets replace finite agreement sets on the projective line.
-/

public section

open Filter MeasureTheory Set

namespace MeasureTheory.Measure

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MeasurableSpace X]
  [MulAction G X] [IsIsometricSMul G X] [FaithfulSMul G X] (μ : Measure X)

/-- Distinct elements of a faithful isometric action agree only on a null set, provided all
perpendicular bisectors of distinct points are null. -/
theorem measure_setOf_smul_eq_smul_eq_zero_of_ne
    (hμ : ∀ ⦃p q : X⦄, p ≠ q → μ {x | dist x p = dist x q} = 0)
    {a b : G} (hab : a ≠ b) :
    μ {x : X | a • x = b • x} = 0 := by
  obtain ⟨p, hp⟩ : ∃ p : X, a • p ≠ b • p :=
    not_forall.mp fun h ↦ hab (eq_of_smul_eq_smul h)
  have hp' : p ≠ b⁻¹ • a • p := fun h ↦ hp (inv_smul_eq_iff.mp h.symm)
  refine measure_mono_null (fun x hx ↦ ?_) (hμ hp')
  calc
    dist x p = dist (a • x) (a • p) := (dist_smul a x p).symm
    _ = dist (b • x) (a • p) := by rw [hx]
    _ = dist x (b⁻¹ • a • p) := by
      simpa only [smul_inv_smul] using dist_smul b x (b⁻¹ • a • p)

/-- If an element of a faithful isometric action agrees with some member of a countable family
on a set of positive measure, it equals one member of that family. The measure need not be
invariant, and the agreeing member may initially depend on the point. -/
theorem exists_eq_of_frequently_smul_eq
    (hμ : ∀ ⦃p q : X⦄, p ≠ q → μ {x | dist x p = dist x q} = 0)
    {ι : Type*} [Countable ι] {a : G} (b : ι → G)
    (hcover : ∃ᶠ x in ae μ, ∃ i, a • x = b i • x) : ∃ i, a = b i := by
  by_contra h
  have hne (i : ι) : a ≠ b i := fun hi ↦ h ⟨i, hi⟩
  have hae : ∀ᵐ x ∂μ, ∀ i, a • x ≠ b i • x :=
    ae_all_iff.2 fun i ↦
      measure_eq_zero_iff_ae_notMem.1 (μ.measure_setOf_smul_eq_smul_eq_zero_of_ne hμ (hne i))
  obtain ⟨x, hx, i, hi⟩ := (hae.and_frequently hcover).exists
  exact hx i hi

end MeasureTheory.Measure
