/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Branch.EulerCharacteristic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
import TauCeti.Analysis.Complex.RiemannSurface.PowerMap

/-!
# The branched-cover Euler formula over the Riemann sphere

Applying the topological Riemann--Hurwitz formula
(`FiniteHolomorphicMap.eulerChar_eq_degree_mul_eulerChar_sub_ramificationDegree`) with `χ(ℙ¹) = 2`
gives `χ(X) = 2 deg f - deg R_f` for every finite holomorphic map `f : X → ℙ¹` from a compact
Riemann surface (`FiniteHolomorphicMap.eulerChar_eq_two_mul_degree_sub_ramificationDegree`, in the
namespace `TauCeti.RiemannSurface`). Its negated form `-2 deg f + deg R_f = -χ(X)`
(`FiniteHolomorphicMap.neg_two_mul_degree_add_ramificationDegree_eq_neg_eulerChar`) is the shape
of the canonical-divisor degree formula. For a degree-one map `f : X → ℙ¹`, `X` is biholomorphic
to `ℙ¹`, so `χ(X) = 2` (`FiniteHolomorphicMap.eulerChar_eq_two_of_degree_eq_one`) and
`genus X = 0` (`FiniteHolomorphicMap.genus_eq_zero_of_degree_eq_one`).

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §17 (punctured surfaces in the topological proof of Riemann--Hurwitz).
-/

public section

open OnePoint
open scoped Manifold

namespace TauCeti.RiemannSurface.FiniteHolomorphicMap

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X]

/-- **Riemann--Hurwitz over the sphere, topological form.** A finite holomorphic map `f : X → ℙ¹`
from a compact Riemann surface satisfies `χ(X) = 2 deg f - deg R_f`. -/
theorem eulerChar_eq_two_mul_degree_sub_ramificationDegree
    (f : FiniteHolomorphicMap X (OnePoint ℂ)) :
    eulerChar X = 2 * (degree f : ℤ) - ramificationDegree f := by
  rw [f.eulerChar_eq_degree_mul_eulerChar_sub_ramificationDegree, eulerChar_onePoint,
    Complex.finrank_real_complex]
  ring

/-- **Riemann--Hurwitz over the sphere, negated form.** A finite holomorphic map `f : X → ℙ¹`
from a compact Riemann surface satisfies `-2 deg f + deg R_f = -χ(X)`, the shape of the
canonical-divisor degree formula. -/
theorem neg_two_mul_degree_add_ramificationDegree_eq_neg_eulerChar
    (f : FiniteHolomorphicMap X (OnePoint ℂ)) :
    -2 * (degree f : ℤ) + ramificationDegree f = -eulerChar X := by
  rw [f.eulerChar_eq_two_mul_degree_sub_ramificationDegree]
  ring

/-- For the power map `z ↦ z²` of the sphere both sides are `-2`: the analytic count is
`-2 · 2 + 2` and the topological side is `-χ(ℙ¹)`. -/
example : -2 * (degree (spherePow two_ne_zero) : ℤ) + ramificationDegree (spherePow two_ne_zero) =
      -2 ∧ -eulerChar (OnePoint ℂ) = -2 := by
  refine ⟨?_, by rw [eulerChar_onePoint, Complex.finrank_real_complex]; norm_num⟩
  rw [coe_spherePow, ramificationDegree_onePointMap_pow two_ne_zero,
    degree_onePointMap_pow]
  norm_num

section DegreeOne

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X]

/-- **A Riemann surface with a degree-one map to the sphere has Euler characteristic `2`.** -/
theorem eulerChar_eq_two_of_degree_eq_one (f : FiniteHolomorphicMap X (OnePoint ℂ))
    (hf : degree f = 1) : eulerChar X = 2 := by
  rw [((biholomorphOfDegreeEqOne f hf).toHomeomorph.trans
      Homeomorph.ulift.symm).eulerChar_eq,
    eulerChar_ulift, eulerChar_onePoint, Complex.finrank_real_complex]
  norm_num

/-- **A Riemann surface with a degree-one map to the sphere has topological genus `0`.** -/
theorem genus_eq_zero_of_degree_eq_one (f : FiniteHolomorphicMap X (OnePoint ℂ))
    (hf : degree f = 1) : genus X = 0 :=
  genus_eq_of_eulerChar_eq (by rw [f.eulerChar_eq_two_of_degree_eq_one hf]; norm_num)

end DegreeOne

end TauCeti.RiemannSurface.FiniteHolomorphicMap
