/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.EulerCharacteristic.Semicharacteristic
public import Mathlib.Data.Rat.Init
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import TauCeti.Algebra.Category.ModuleCat.Finrank

/-!
# Values of the truncated homology Euler characteristic

Three computations of `CochainComplex.homologyEulerCharLE` over `ℚ`:

* the zero complex has `χ≤m = 0` at every cutoff;
* `ℚ` placed in degree `1` has `χ≤1 = -1`, so the alternating sign cannot be omitted;
* the cohomology of the three-sphere with constant rank-two coefficients, `ℚ²` in degrees `0` and
  `3` with zero differential, has semicharacteristic `χ≤1 = 2`.
-/

open CategoryTheory CategoryTheory.Limits CochainComplex ZeroObject

/-- The zero complex has truncated homology Euler characteristic zero at every cutoff. -/
example (m : ℤ) : (0 : CochainComplex (ModuleCat.{0} ℚ) ℤ).homologyEulerCharLE m = 0 :=
  homologyEulerCharLE_eq_zero_of_isGE _ (m + 1) m (by lia)

/-- A line in degree `1` contributes with sign `-1`. -/
example :
    ((singleFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).homologyEulerCharLE 1 = -1 := by
  simp [homologyEulerCharLE_single]

/-- The rank-two cohomology of `S³`, in degrees `0` and `3`, has semicharacteristic `2`. -/
example : ((singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ (Fin 2 → ℚ)) ⊞
    (singleFunctor (ModuleCat.{0} ℚ) 3).obj (ModuleCat.of ℚ (Fin 2 → ℚ))).homologyEulerCharLE 1 =
      2 := by
  -- A finite-dimensional module in a single degree has finite-dimensional cohomology.
  have hfin (n q : ℤ) : Module.Finite ℚ
      (((singleFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ (Fin 2 → ℚ))).homology q) := by
    obtain rfl | hq := eq_or_ne q n
    · exact .equiv (HomologicalComplex.singleObjHomologySelfIso _ q _).toLinearEquiv.symm
    · exact ModuleCat.finite_of_isZero (HomologicalComplex.isZero_single_obj_homology _ n _ q hq)
  rw [homologyEulerCharLE_biprod _ _ 0 3 1 (fun q _ ↦ hfin 0 q) (fun q _ ↦ hfin 3 q)]
  simp [homologyEulerCharLE_single]
