/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.MapEnergy.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Volume.Basic

/-!
# The energy of the identity of the round sphere

The identity of the unit round sphere `Sⁿ` has energy density `n / 2`, so its energy is
`(n / 2) |Sⁿ|`, where `|Sⁿ|` is the area `TauCeti.roundSphereVolume n` of the sphere. For the
two-dimensional sphere the energy is `4π`, the area of `S²`; this value fixes the normalisation
`e(u) = ½ |du|²` of the energy density.

## Main results

* `TauCeti.energyOn_id_sphere`: the energy of the identity of `Sⁿ` is `(n / 2) |Sⁿ|`.
* `TauCeti.energyOn_id_sphere_two`: the energy of the identity of `S²` is `4π`.
-/

public section

open MeasureTheory Metric Set TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The energy of the identity of the unit round sphere `Sⁿ` is `(n / 2) |Sⁿ|`. -/
theorem energyOn_id_sphere {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] :
    energyOn (𝓡 n) (𝓡 n) (id : sphere (0 : E) 1 → sphere (0 : E) 1) univ =
      ENNReal.ofReal (n / 2 * roundSphereVolume n) := by
  rw [energyOn_id, ← ofReal_riemannianTotalVolume, riemannianTotalVolume_sphere,
    finrank_euclideanSpace_fin, ENNReal.ofReal_mul (by positivity)]

/-- The energy of the identity of the unit round sphere `S²` is `4π`. -/
theorem energyOn_id_sphere_two [Fact (Module.finrank ℝ E = 2 + 1)] :
    energyOn (𝓡 2) (𝓡 2) (id : sphere (0 : E) 1 → sphere (0 : E) 1) univ =
      ENNReal.ofReal (4 * Real.pi) := by
  rw [energyOn_id_sphere, roundSphereVolume_two]
  norm_num

end TauCeti
