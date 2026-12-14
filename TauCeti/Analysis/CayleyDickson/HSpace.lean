/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CayleyDickson.Quaternion

/-!
# The unit octonions form a topological monoid

The unit sphere `{x : 𝕆 | ‖x‖ = 1}` in the real octonions
`𝕆 = CayleyDickson ℍ[ℝ]` is closed under multiplication (the
composition law `‖x * y‖ = ‖x‖ * ‖y‖` from `NormMulClass`)
and contains `1`, so it carries a `Submonoid` structure.

The induced `MulOneClass` and `ContinuousMul` make the unit
sphere a **topological monoid** (without associativity — the
octonions are not associative). This is a Layer 8 supplier:
the normed unit sphere with continuous multiplication for the
compact real algebra.

Mathlib's `Submonoid.unitSphere` requires `SeminormedRing`,
which extends `Ring` and hence requires associativity. The
`Submonoid` here uses only `MulOneClass` and `NormMulClass`.

## Main results

* `TauCeti.DivisionOctonionReal.unitSphereSubmonoid` :
  the unit sphere as a `Submonoid`.
* `TauCeti.DivisionOctonionReal.unitSphere.instContinuousMul` :
  multiplication on the unit sphere is continuous.

## References

* J. C. Baez, *The octonions*, Bull. Amer. Math. Soc. **39**
  (2002), 145–205, §2.
-/

open scoped Quaternion

public section

namespace TauCeti

namespace DivisionOctonionReal

/-- The unit sphere in the real octonions, as a subtype. -/
abbrev unitSphere : Type :=
  Metric.sphere (0 : DivisionOctonionReal) 1

namespace unitSphere

/-- The unit `1` lies on the unit sphere. -/
theorem one_mem :
    (1 : DivisionOctonionReal) ∈
      Metric.sphere (0 : DivisionOctonionReal) 1 := by
  simp

/-- The product of two unit-sphere elements lies on the
unit sphere. -/
theorem mul_mem {x y : DivisionOctonionReal}
    (hx : x ∈ Metric.sphere (0 : DivisionOctonionReal) 1)
    (hy : y ∈ Metric.sphere (0 : DivisionOctonionReal) 1) :
    x * y ∈
      Metric.sphere (0 : DivisionOctonionReal) 1 := by
  simp only [Metric.mem_sphere, dist_zero_right] at *
  rw [norm_mul, hx, hy, mul_one]

instance : One unitSphere := ⟨⟨1, one_mem⟩⟩

@[simp, norm_cast]
theorem val_one : (1 : unitSphere).val = 1 := rfl

instance : Mul unitSphere where
  mul x y :=
    ⟨x.val * y.val, mul_mem x.property y.property⟩

@[simp, norm_cast]
theorem val_mul (x y : unitSphere) :
    (x * y).val = x.val * y.val := rfl

instance instMulOneClass : MulOneClass unitSphere where
  one_mul x := Subtype.ext (one_mul x.val)
  mul_one x := Subtype.ext (mul_one x.val)

/-- The unit sphere forms a `Submonoid` of the real octonions.
This `Submonoid` requires only `MulOneClass` (not `Ring`), so
it applies to the nonassociative octonions. -/
noncomputable def
    _root_.TauCeti.DivisionOctonionReal.unitSphereSubmonoid :
    Submonoid DivisionOctonionReal where
  carrier := Metric.sphere 0 1
  one_mem' := one_mem
  mul_mem' := mul_mem

instance instContinuousMul :
    ContinuousMul unitSphere := by
  constructor
  apply Continuous.subtype_mk
  exact continuous_subtypeVal.fst'.mul
    continuous_subtypeVal.snd'

end unitSphere

end DivisionOctonionReal

end TauCeti
