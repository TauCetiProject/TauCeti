/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.Algebra.CubicAlgebra.Etale
import Mathlib.FieldTheory.RatFunc.Degree
import TauCeti.Algebra.CubicAlgebra.Domain
import TauCeti.Algebra.Polynomial.Cubic.BinaryForm

/-!
# Checks for the étale criterion for cubic algebras

* For `f = x³` over a field, `disc(f) = 0`, and the cubic algebra, which is `K[t]/(t³)`, is not
  étale: `ω` satisfies `ω³ = 0`, so it is nilpotent.
* For the split form `x² y - x y²` over any commutative ring, `disc(f) = 1`, so the cubic algebra,
  which is `R × R × R`, is étale.
* Over `K = 𝔽₃(t)`, the form `x³ - t y³` has discriminant `-27 t² = 0`, so its cubic algebra
  `K[u]/(u³ - t)` is not étale, although it is a field: `t` is not a cube in `𝔽₃(t)`.
-/

public section

namespace TauCeti.CubicAlgebraEtaleChecks

open Cubic Cubic.CubicAlgebra

/-- The form `x³`. -/
abbrev cubeForm (R : Type*) [CommRing R] : Cubic R := ⟨1, 0, 0, 0⟩

/-- For `f = x³`, the element `ω` satisfies `ω³ = 0`, so it is nilpotent. -/
theorem omega_pow_three_cubeForm (R : Type*) [CommRing R] : ω (cubeForm R) ^ 3 = 0 := by
  simp [omega_pow_three]

/-- For `f = x³` over a field, the cubic algebra is not étale. -/
theorem not_etale_cubeForm (K : Type*) [Field K] : ¬ Algebra.Etale K (cubeForm K).CubicAlgebra := by
  simp [etale_iff_discr_ne_zero, Cubic.discr]

/-- The split form `x² y - x y²` has discriminant `1`, so its cubic algebra `R × R × R` is étale
over every commutative ring, `ℤ` included. -/
theorem etale_splitForm (R : Type*) [CommRing R] : Algebra.Etale R (splitForm R).CubicAlgebra := by
  rw [etale_iff_isUnit_discr]
  simp [Cubic.discr]

/-- The form `x³ - t y³` over `𝔽₃(t)`. -/
noncomputable abbrev cubeRootForm : Cubic (RatFunc (ZMod 3)) := ⟨1, 0, 0, -RatFunc.X⟩

/-- The rational function `t` is not a cube in `𝔽₃(t)`: its degree `1` is not divisible by `3`. -/
theorem pow_three_ne_X (r : RatFunc (ZMod 3)) : r ^ 3 ≠ RatFunc.X := by
  intro h
  have hr : r ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by simpa using h.symm)
  have hdeg := congr_arg RatFunc.intDegree h
  rw [pow_three, RatFunc.intDegree_mul hr (mul_ne_zero hr hr), RatFunc.intDegree_mul hr hr,
    RatFunc.intDegree_X] at hdeg
  omega

/-- The cubic algebra of `x³ - t y³` over `𝔽₃(t)` is a field. -/
theorem isField_cubeRootForm : IsField cubeRootForm.CubicAlgebra := by
  refine isField_iff_projectiveZeros_eq_empty.mpr (Set.eq_empty_of_forall_notMem fun z hz ↦ ?_)
  rw [mem_projectiveZeros_iff_eval_rep, eval_homogenize_toPoly] at hz
  have hz' : z.rep 0 ^ 3 = RatFunc.X * z.rep 1 ^ 3 := by
    linear_combination (by simpa using hz : z.rep 0 ^ 3 + -RatFunc.X * z.rep 1 ^ 3 = 0)
  by_cases hy : z.rep 1 = 0
  · have hx : z.rep 0 = 0 := by simpa [hy] using hz'
    exact z.rep_ne_zero (by ext i; fin_cases i <;> simp [hx, hy])
  · refine pow_three_ne_X (z.rep 0 / z.rep 1) ?_
    rw [div_pow, hz', mul_div_assoc, div_self (pow_ne_zero 3 hy), mul_one]

/-- The cubic algebra of `x³ - t y³` over `𝔽₃(t)` is not étale: its discriminant `-27 t²`
vanishes in characteristic `3`. -/
theorem not_etale_cubeRootForm : ¬ Algebra.Etale (RatFunc (ZMod 3)) cubeRootForm.CubicAlgebra := by
  refine fun h ↦ etale_iff_discr_ne_zero.mp h ?_
  have h27 : (27 : RatFunc (ZMod 3)) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 3) (RatFunc (ZMod 3))) 27]
    simp [show (27 : ZMod 3) = 0 by decide]
  simp [Cubic.discr, h27]

end TauCeti.CubicAlgebraEtaleChecks
