/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.QuadraticForm.Representation

/-!
# The image of the reduced norm of a quaternion algebra over a local field

Let `K` be a nonarchimedean local field in which `2` is invertible, and let `a, b ∈ Kˣ`. The norm
form of `ℍ[K,a,b]` is a nondegenerate quadratic form in four variables, so it represents every
nonzero element of `K`. Hence every nonzero element is the reduced norm of a unit, also when
`ℍ[K,a,b]` is a division algebra. This is the local input at the finite places for the image of the
reduced norm over a number field.

## Main results

* `range_units_map_normFormMonoidHom_eq_top_of_isNonarchimedeanLocalField`, in the namespace
  `TauCeti.QuaternionAlgebra`: every nonzero element of `K` is the norm of a unit of `ℍ[K,a,b]`.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, Springer (1963), 63:18.
-/

public section

namespace TauCeti.QuaternionAlgebra

/-- Over a nonarchimedean local field in which `2` is invertible, every nonzero element is the norm
of a unit of `ℍ[K,a,b]`, whether the algebra is split or not. -/
@[simp]
theorem range_units_map_normFormMonoidHom_eq_top_of_isNonarchimedeanLocalField {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Invertible (2 : K)]
    (a b : Kˣ) :
    (Units.map (_root_.QuaternionAlgebra.normFormMonoidHom (a : K) 0 (b : K))).range = ⊤ := by
  refine eq_top_iff.mpr fun u _ ↦ ?_
  rw [_root_.TauCeti.QuaternionAlgebra.mem_range_units_map_normFormMonoidHom_iff,
    ← QuadraticMap.represents_iff, ← QuadraticMap.mem_unitValueSet]
  exact _root_.QuadraticForm.mem_unitValueSet_of_four_le_finrank _
    ((_root_.QuaternionAlgebra.nondegenerate_normForm_iff _ _).mpr
      ⟨a.isUnit.isRegular, b.isUnit.isRegular⟩)
    (_root_.QuaternionAlgebra.finrank_eq_four _ _ _).ge u

end TauCeti.QuaternionAlgebra
