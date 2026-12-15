/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder

/-!
# Fibre inclusions of a mapping torus and concatenation of maps of the plane

Let `φ : M ≃ₘ^n⟮I, I⟯ M` be a diffeomorphism with smooth mapping torus
`Y_φ = (ℝ × M) / ((t + 1, x) ∼ (t, φ x))` (`TauCeti.SmoothMappingTorus`). A map `a : ℝ × ℝ → M`
of the plane, read as a family of curves in the fibres, gives the map `(s, t) ↦ [t, a (s, t)]` into
the mapping torus. This passage commutes with the concatenation `TauCeti.rectangleTrans` of maps of
the plane along the first coordinate, since the concatenation does not change the second coordinate.

## Main results

* `TauCeti.SmoothMappingTorus.mk_rectangleTrans`:
  `[t, rectangleTrans a b (s, t)] = rectangleTrans [·, a] [·, b] (s, t)`.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  (φ : M ≃ₘ^n⟮I, I⟯ M)

/-- The fibre inclusions `x ↦ [t, x]` of the mapping torus commute with the concatenation of maps
of the plane: `[t, rectangleTrans a b (s, t)] = rectangleTrans [·, a] [·, b] (s, t)`. -/
theorem mk_rectangleTrans (a b : ℝ × ℝ → M) (z : ℝ × ℝ) :
    mk φ z.2 (rectangleTrans a b z) =
      rectangleTrans (fun z ↦ mk φ z.2 (a z)) (fun z ↦ mk φ z.2 (b z)) z := by
  have hpair : rectangleTrans (fun z ↦ (z.2, a z)) (fun z ↦ (z.2, b z)) z =
      (z.2, rectangleTrans a b z) :=
    Prod.ext ((apply_rectangleTrans Prod.fst _ _ z).trans (rectangleTrans_comp_snd id z))
      (apply_rectangleTrans Prod.snd _ _ z)
  have h := apply_rectangleTrans (Function.uncurry (mk φ)) (fun z ↦ (z.2, a z))
    (fun z ↦ (z.2, b z)) z
  rw [hpair] at h
  exact h

end SmoothMappingTorus

end TauCeti
