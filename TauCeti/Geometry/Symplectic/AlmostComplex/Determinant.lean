/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import Mathlib.Topology.Algebra.Field
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# The determinant of an almost complex structure

An almost complex structure `J` of a real vector space `V` squares to `-1`, so
`(det J)² = det (-1) = (-1) ^ dim V = 1`, the dimension of `V` being even
(`TauCeti.AlmostComplexStructure.det_toLinearMap_sq`). Hence `|det J| = 1`
(`TauCeti.AlmostComplexStructure.abs_det_toLinearMap`), and along a continuous family of almost
complex structures of a finite-dimensional normed space, parametrized by a preconnected space, the
determinant is constant (`TauCeti.AlmostComplexStructure.det_toLinearMap_eq_of_continuous`).

Integrating by parts against a varying almost complex structure moves `J` from one factor of a
wedge product to the other at the cost of its determinant, which this constancy lets one take out
of the integral.

## Main results

* `TauCeti.AlmostComplexStructure.det_toLinearMap_sq`: `(det J)² = 1`.
* `TauCeti.AlmostComplexStructure.abs_det_toLinearMap`: `|det J| = 1`.
* `TauCeti.AlmostComplexStructure.det_toLinearMap_eq_of_continuous`: the determinant is constant
  along a continuous family over a preconnected space.
-/

public section

namespace TauCeti.AlmostComplexStructure

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The determinant of an almost complex structure has square one**:
`(det J)² = det (J ∘ J) = det (-1) = (-1) ^ dim V`, and the dimension of `V` is even. -/
theorem det_toLinearMap_sq (J : AlmostComplexStructure V) :
    LinearMap.det J.toLinearMap ^ 2 = 1 := by
  have hev : Even (Module.finrank ℝ V) :=
    Module.End.even_finrank_of_mul_self_eq_neg_one
      (fun ⟨r, hr⟩ ↦ by nlinarith [mul_self_nonneg r]) J.toLinearMap_mul_self
  have hdet : LinearMap.det (-1 : Module.End ℝ V) = (-1) ^ Module.finrank ℝ V := by
    simpa using LinearMap.det_smul (-1 : ℝ) (1 : Module.End ℝ V)
  rw [sq, ← map_mul, J.toLinearMap_mul_self, hdet, hev.neg_one_pow]

/-- The determinant of an almost complex structure has absolute value one. -/
theorem abs_det_toLinearMap (J : AlmostComplexStructure V) : |LinearMap.det J.toLinearMap| = 1 :=
  (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs, J.det_toLinearMap_sq])

end Algebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The determinant of a continuous family of almost complex structures is constant** over a
preconnected space. It is a continuous function with values in `{1, -1}`
(`TauCeti.AlmostComplexStructure.det_toLinearMap_sq`). -/
theorem det_toLinearMap_eq_of_continuous {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {J : X → AlmostComplexStructure V} (hJ : Continuous J) (x y : X) :
    LinearMap.det (J x).toLinearMap = LinearMap.det (J y).toLinearMap := by
  have hc : Continuous fun x ↦ LinearMap.det (J x).toLinearMap := by
    simpa [Function.comp_def, ContinuousLinearMap.det] using
      ContinuousLinearMap.continuous_det.comp (continuous_iff.1 hJ)
  rcases isPreconnected_univ.eq_one_or_eq_neg_one_of_sq_eq hc.continuousOn
    (fun z _ ↦ by simpa using (J z).det_toLinearMap_sq) with h | h
  · exact (h (Set.mem_univ x)).trans (h (Set.mem_univ y)).symm
  · exact (h (Set.mem_univ x)).trans (h (Set.mem_univ y)).symm

end TauCeti.AlmostComplexStructure
