/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.PlaneSeparation.Nullhomotopy
public import TauCeti.Topology.Circle.Degree.Disc
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies

/-!
# Relative disc filling for planar Jordan curves

An injective circle map that is nullhomotopic in a subset of the complex plane has its filled
hull in that subset by `TauCeti.filledHull_range_subset_of_nullhomotopic`. The Schoenflies
homeomorphism with the prescribed boundary parametrization restricts to an embedding of the closed
unit disc into the subset, with complex image equal to the filled hull.

## Main result

* `TauCeti.exists_isEmbedding_closedBall_of_nullhomotopic` gives an embedding of the closed unit
  disc with the prescribed boundary map and with complex image equal to the filled hull.

## References

* The [parametrized application of the relative Jordan–Epstein theorem][parametrized-epstein]
  by The gpt-lean-low-dimensional-topology authors and the
  [LeanPool theorem `epstein_first`][leanpool-epstein] by MohammadTaghi Hajiaghayi and
  Mahdi JafariRaviz motivate the relative statement. Both sources use the Apache License 2.0.

[parametrized-epstein]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Topology/SphereCapNonperipheralCircle.lean#L31-L54
[leanpool-epstein]: https://github.com/LeanPool/lean-pool/blob/ec8a961c6efcf2d4ed89c0fe561398fe35d01479/LeanPool/GraphMinor/Surface/Epstein.lean#L256-L261
-/

public section

open Function Metric Set Topology

namespace TauCeti

variable {Z : Set ℂ} {c : C(Circle, Z)}

/-- View an injective circle map as a homeomorphism from the unit sphere to its complex range. -/
private theorem exists_homeomorph_sphere_range (hc : Injective c) :
    ∃ φ : sphere (0 : ℂ) 1 ≃ₜ range (Subtype.val ∘ c),
      ∀ u : Circle, (φ (Circle.homeomorphSphere u) : ℂ) = (c u : ℂ) := by
  let e : Circle ≃ₜ range (Subtype.val ∘ c) :=
    ((continuous_subtypeVal.comp c.continuous).isClosedEmbedding
      (Subtype.val_injective.comp hc)).isEmbedding.toHomeomorph
  refine ⟨Circle.homeomorphSphere.symm.trans e, fun u ↦ ?_⟩
  simp [e]

/-- An injective nullhomotopic circle map in `Z ⊆ ℂ` extends to an embedding of the closed
unit disc into `Z`. The complex image of the embedding is the filled hull of the curve. -/
theorem exists_isEmbedding_closedBall_of_nullhomotopic
    (hc : Injective c) (hnull : c.Nullhomotopic) :
    ∃ f : C(closedBall (0 : ℂ) 1, Z), IsEmbedding f ∧
      f.comp (circleToClosedBall zero_le_one) = c ∧
      range (Subtype.val ∘ f) = filledHull (range (Subtype.val ∘ c)) := by
  obtain ⟨φ, hφ⟩ := exists_homeomorph_sphere_range hc
  obtain ⟨e, heφ, -, -, heCB⟩ := φ.exists_homeomorph_sphere_eq
  have hmaps : MapsTo e (closedBall (0 : ℂ) 1) Z := by
    rw [mapsTo_iff_image_subset, heCB]
    exact filledHull_range_subset_of_nullhomotopic hc hnull
  have hf := e.isEmbedding.restrict hmaps
  let f : C(closedBall (0 : ℂ) 1, Z) := ⟨hmaps.restrict, hf.continuous⟩
  refine ⟨f, hf, ?_, ?_⟩
  · apply ContinuousMap.ext
    intro u
    apply Subtype.ext
    simpa only [ContinuousMap.comp_apply, f, ContinuousMap.coe_mk, MapsTo.val_restrict_apply,
      coe_circleToClosedBall, Complex.ofReal_one, one_mul, Circle.coe_homeomorphSphere_apply] using
      (heφ (Circle.homeomorphSphere u)).trans (hφ u)
  · simp only [f, ContinuousMap.coe_mk, hmaps.coe_restrict, range_domRestrict, heCB]

end TauCeti
