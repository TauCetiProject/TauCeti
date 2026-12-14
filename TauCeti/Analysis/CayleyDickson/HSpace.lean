/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CayleyDickson.Quaternion
public import Mathlib.Topology.Homotopy.HSpaces

/-!
# The unit octonions are an H-space

The unit sphere `{x : 𝕆 | ‖x‖ = 1}` in the real octonions
`𝕆 = CayleyDickson ℍ[ℝ]` carries an `HSpace` structure via octonion multiplication.

The multiplication is **strictly unital** (`1 * x = x` and `x * 1 = x`), so the
homotopies in the `HSpace` class are both reflexivity. The key fact that makes
multiplication well-defined on the unit sphere is the composition law
`‖x * y‖ = ‖x‖ * ‖y‖` (`NormMulClass`).

Mathlib provides `Submonoid.unitSphere` for a `SeminormedRing` with multiplicative norm, but
that requires associativity (`Ring`). The construction here works for the nonassociative
real octonions using only `MulOneClass` and `NormMulClass`.

This is one half of the Adams theorem: S⁰, S¹, S³, S⁷ are the only spheres
that are H-spaces. This file provides the **reverse direction** at n = 7.

## Main results

* `TauCeti.DivisionOctonionReal.unitSphere.instMulOneClass` : the unit octonions have a
  `MulOneClass` structure.
* `TauCeti.DivisionOctonionReal.unitSphere.instContinuousMul` : the multiplication is
  continuous.
* `TauCeti.DivisionOctonionReal.unitSphere.instHSpace` : the unit octonions are an H-space.

## References

* J. F. Adams, *On the non-existence of elements of Hopf invariant one*,
  Ann. of Math. 72 (1960), 20–104.
* J. C. Baez, *The octonions*, Bull. Amer. Math. Soc. **39** (2002), 145–205, §2.
-/

open scoped Quaternion

public section

namespace TauCeti

namespace DivisionOctonionReal

/-- The unit sphere in the real octonions, as a subtype. -/
abbrev unitSphere : Type := Metric.sphere (0 : DivisionOctonionReal) 1

namespace unitSphere

/-- The unit `1` of the real octonions lies on the unit sphere. -/
theorem one_mem :
    (1 : DivisionOctonionReal) ∈ Metric.sphere (0 : DivisionOctonionReal) 1 := by
  simp

/-- The product of two elements of the unit sphere lies on the unit sphere. -/
theorem mul_mem {x y : DivisionOctonionReal}
    (hx : x ∈ Metric.sphere (0 : DivisionOctonionReal) 1)
    (hy : y ∈ Metric.sphere (0 : DivisionOctonionReal) 1) :
    x * y ∈ Metric.sphere (0 : DivisionOctonionReal) 1 := by
  simp only [Metric.mem_sphere, dist_zero_right] at *
  rw [norm_mul, hx, hy, mul_one]

instance : One unitSphere := ⟨⟨1, one_mem⟩⟩

@[simp, norm_cast]
theorem val_one : (1 : unitSphere).val = 1 := rfl

instance : Mul unitSphere where
  mul x y := ⟨x.val * y.val, mul_mem x.property y.property⟩

@[simp, norm_cast]
theorem val_mul (x y : unitSphere) : (x * y).val = x.val * y.val := rfl

instance instMulOneClass : MulOneClass unitSphere where
  one_mul x := Subtype.ext (one_mul x.val)
  mul_one x := Subtype.ext (mul_one x.val)

instance instContinuousMul : ContinuousMul unitSphere := by
  constructor
  apply Continuous.subtype_mk
  exact continuous_subtypeVal.fst'.mul continuous_subtypeVal.snd'

/-- **The unit octonions are an H-space.** The multiplication is the octonion product,
the unit is `1`, and both left and right unit laws hold strictly (not just up to homotopy).

Uses `IsTopologicalGroup.toHSpace`, which only requires `MulOneClass` and `ContinuousMul`,
not associativity or inversions. -/
noncomputable instance instHSpace : HSpace unitSphere :=
  IsTopologicalGroup.toHSpace unitSphere

@[simp]
theorem hspace_e : (HSpace.e : unitSphere) = 1 := by
  simp [HSpace.e]

@[simp]
theorem hspace_hmul (p : unitSphere × unitSphere) :
    HSpace.hmul p = p.1 * p.2 := by
  change (⟨Function.uncurry (· * ·), _⟩ : C(_, _)) p = _
  rfl

end unitSphere

end DivisionOctonionReal

end TauCeti
