/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.StdBasis

/-!
# The integer span of the standard basis

For a ring `R` and a finite index type `ι`, the `ℤ`-span of the standard basis
`Pi.basisFun R ι` of `ι → R` is the set of vectors with integer coordinates: the range of the
coordinatewise cast `(Int.castAddHom R).compLeft ι : (ι → ℤ) →+ (ι → R)`. For `R = ℝ` this is
the standard lattice `ℤ^ι` in `ℝ^ι`.

## Main statements

* `Pi.coe_span_int_basisFun`: the `ℤ`-span of `Pi.basisFun R ι` is the range of the
  coordinatewise cast from `ι → ℤ`.
-/

public section

namespace Pi

variable (R ι : Type*) [Ring R] [Finite ι]

/-- The `ℤ`-span of the standard basis of `ι → R` consists of the vectors with integer
coordinates: it is the range of the coordinatewise cast `ι → ℤ` to `ι → R`. -/
theorem coe_span_int_basisFun :
    (Submodule.span ℤ (Set.range (Pi.basisFun R ι)) : Set (ι → R)) =
      Set.range ((Int.castAddHom R).compLeft ι) := by
  classical
  have := Fintype.ofFinite ι
  refine Set.Subset.antisymm ?_ ?_
  · -- The range of the cast is a `ℤ`-submodule that contains each standard basis vector.
    have hle : Submodule.span ℤ (Set.range (Pi.basisFun R ι)) ≤
        ((Int.castAddHom R).compLeft ι).range.toIntSubmodule := by
      rw [Submodule.span_le, AddSubgroup.coe_toIntSubmodule, AddMonoidHom.coe_range]
      rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, by ext j; simp [Pi.single_apply]⟩
    simpa only [AddSubgroup.coe_toIntSubmodule, AddMonoidHom.coe_range] using
      SetLike.coe_subset_coe.2 hle
  · rintro _ ⟨z, rfl⟩
    rw [SetLike.mem_coe, ← (Pi.basisFun R ι).sum_repr ((Int.castAddHom R).compLeft ι z)]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Pi.basisFun_repr, AddMonoidHom.compLeft_apply, Function.comp_apply, Int.coe_castAddHom,
      Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

end Pi
