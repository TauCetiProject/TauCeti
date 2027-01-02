/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.ContinuousMap.CocompactMap
public import TauCeti.Analysis.Complex.LinearIsometryGroup
import TauCeti.Topology.Maps.Proper.Basic

/-!
# A proper homotopy between two reflections of the plane

The exchange `x + iy ↦ y + ix` of the two coordinates of the complex plane and the reversal
`x + iy ↦ -x + iy` of the first one are both reflections `TauCeti.Complex.conjReflection b`, with
`b = i` and `b = -1`. Moving `b` along the circle joins them through reflections. Reflections
preserve the norm, so this homotopy is proper, and it induces a homotopy between the two
reparametrizations of functions vanishing at infinity on the plane.

## Main declarations

* `TauCeti.Complex.reflectionHomotopy`: the homotopy, as a cocompact map `[0, 1] × ℂ → ℂ`.
* `TauCeti.Complex.reflectionHomotopy_zero`, `TauCeti.Complex.reflectionHomotopy_one`: its ends.
-/

public section

noncomputable section

open Filter unitInterval

namespace TauCeti.Complex

/-- The reflections `z ↦ exp(iπ(1 + r)/2) conj(z)` of the plane, for `r ∈ [0, 1]`. They join the
exchange `x + iy ↦ y + ix` of the two coordinates to the reversal `x + iy ↦ -x + iy` of the first
one. -/
def reflectionHomotopy : CocompactMap (I × ℂ) ℂ where
  toFun p := conjReflection (Circle.exp (Real.pi * (1 + p.1) / 2)) p.2
  continuous_toFun := by
    simp only [conjReflection_apply, Circle.coe_exp]
    fun_prop
  cocompact_tendsto' := by
    rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded]
    simp_rw [LinearIsometryEquiv.norm_map]
    exact tendsto_norm_cocompact_atTop.comp isProperMap_snd_of_compactSpace.tendsto_cocompact

/-- At time `r`, the homotopy is the reflection `conjReflection (exp(iπ(1 + r)/2))`. -/
theorem reflectionHomotopy_apply (p : I × ℂ) :
    reflectionHomotopy p = conjReflection (Circle.exp (Real.pi * (1 + p.1) / 2)) p.2 :=
  (rfl)

/-- The homotopy starts at the exchange of the two coordinates. -/
@[simp]
theorem reflectionHomotopy_zero (z : ℂ) : reflectionHomotopy (0, z) = ⟨z.im, z.re⟩ := by
  apply Complex.ext <;> simp [reflectionHomotopy_apply]

/-- The homotopy ends at the reversal of the first coordinate. -/
@[simp]
theorem reflectionHomotopy_one (z : ℂ) : reflectionHomotopy (1, z) = ⟨-z.re, z.im⟩ := by
  apply Complex.ext <;> simp [reflectionHomotopy_apply, one_add_one_eq_two]

end TauCeti.Complex
