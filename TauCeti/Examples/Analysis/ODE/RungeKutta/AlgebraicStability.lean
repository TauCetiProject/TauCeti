/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Euler
public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Midpoint
public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Trapezoid
public import TauCeti.Analysis.ODE.RungeKutta.NonlinearStability

/-!
# Checks for algebraic stability of Runge–Kutta methods

These examples test `TauCeti.ButcherTableau.algStabMatrix`,
`TauCeti.ButcherTableau.IsAlgebraicallyStable` and the contractivity theorem
`TauCeti.ButcherTableau.norm_sub_le_of_isAlgebraicallyStable` on standard tableaux.

* The implicit Euler tableau `TauCeti.implicitEuler`, `A = (1)`, `b = (1)`, has `M = (1)`; the
  implicit midpoint tableau `TauCeti.implicitMidpoint`, `A = (1/2)`, `b = (1)`, has `M = 0`. Both
  are algebraically stable.
* The two-stage Radau IIA tableau `A = (5/12, -1/12; 3/4, 1/4)`, `b = (3/4, 1/4)` has
  `M = (1/16) (1, -1; -1, 1)` and is algebraically stable.
* The two-stage Gauss tableau `TauCeti.Examples.ButcherTableau.gaussLegendre`,
  `A = (1/4, 1/4 - √3/6; 1/4 + √3/6, 1/4)`, `b = (1/2, 1/2)`, `c = (1/2 - √3/6, 1/2 + √3/6)`,
  has `M = 0` and is algebraically stable. Its absolute row sums are at most
  `1/2 + √3/6`. Its inverse and the uniqueness of its stage vectors are in
  `TauCeti.Examples.Analysis.ODE.RungeKutta.StageUniqueness`.
* The two-stage Lobatto IIIC tableau `A = (1/2, -1/2; 1/2, 1/2)`, `b = (1/2, 1/2)`, `c = (0, 1)`
  has `M = (1/4) (1, -1; -1, 1)` and is algebraically stable.
* The trapezoidal tableau `TauCeti.trapezoid`, `A = (0, 0; 1/2, 1/2)`, `b = (1/2, 1/2)`, has
  `M = diag (-1/4, 1/4)` and is not algebraically stable. On the dissipative field
  `f r u = λ(r) u` over `ℝ` with `λ(t) = -6` and `λ(r) = 0` for `r ≠ t`, its step of size `1`
  from `y` is `-2 y`, so two steps from `1` and `0` end `2` apart: the method is not
  contractive.
* An explicit tableau is algebraically stable only when all its weights vanish.
* The hypothesis `0 ≤ h` is needed: for the implicit Euler tableau, `f r u = -u` and
  `h = -1/2`, the step from `y` is `2 y`.
-/

public section

namespace TauCeti.Examples.ButcherTableau

open TauCeti TauCeti.ButcherTableau
open scoped InnerProductSpace Matrix

/-! ### The implicit Euler and implicit midpoint tableaux -/

/-- The algebraic stability matrix of the implicit Euler tableau is `(1)`. -/
theorem implicitEuler_algStabMatrix : implicitEuler.algStabMatrix = !![1] := by
  ext i j
  fin_cases i; fin_cases j
  norm_num

/-- The implicit Euler tableau is algebraically stable. -/
theorem implicitEuler_isAlgebraicallyStable : implicitEuler.IsAlgebraicallyStable := by
  refine isAlgebraicallyStable_iff_dotProduct_mulVec_nonneg.mpr ⟨fun i ↦ ?_, fun ξ ↦ ?_⟩
  · fin_cases i
    norm_num
  · rw [implicitEuler_algStabMatrix]
    simpa [Matrix.mulVec, dotProduct] using mul_self_nonneg (ξ 0)

/-- The algebraic stability matrix of the implicit midpoint tableau vanishes. -/
theorem implicitMidpoint_algStabMatrix : implicitMidpoint.algStabMatrix = 0 := by
  ext i j
  fin_cases i; fin_cases j
  norm_num

/-- The implicit midpoint tableau is algebraically stable. -/
theorem implicitMidpoint_isAlgebraicallyStable : implicitMidpoint.IsAlgebraicallyStable := by
  refine isAlgebraicallyStable_iff.mpr
    ⟨fun i ↦ ?_, implicitMidpoint_algStabMatrix ▸ Matrix.PosSemidef.zero⟩
  fin_cases i
  norm_num

/-! ### The two-stage Radau IIA tableau -/

/-- The two-stage Radau IIA tableau `A = (5/12, -1/12; 3/4, 1/4)`, `b = (3/4, 1/4)`,
`c = (1/3, 1)`. -/
noncomputable def radauIIA : ButcherTableau 2 :=
  ⟨!![5 / 12, -1 / 12; 3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![1 / 3, 1]⟩

/-- The stage matrix of the two-stage Radau IIA tableau. -/
@[simp]
theorem radauIIA_A : radauIIA.A = !![5 / 12, -1 / 12; 3 / 4, 1 / 4] := (rfl)

/-- The weights of the two-stage Radau IIA tableau. -/
@[simp]
theorem radauIIA_b : radauIIA.b = ![3 / 4, 1 / 4] := (rfl)

/-- The nodes of the two-stage Radau IIA tableau. -/
@[simp]
theorem radauIIA_c : radauIIA.c = ![1 / 3, 1] := (rfl)

/-- The algebraic stability matrix of the two-stage Radau IIA tableau is
`(1/16) (1, -1; -1, 1)`. -/
theorem radauIIA_algStabMatrix :
    radauIIA.algStabMatrix = !![1 / 16, -1 / 16; -1 / 16, 1 / 16] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [radauIIA]

/-- The two-stage Radau IIA tableau is algebraically stable: its algebraic stability matrix is
`v vᵀ` with `v = (1/4, -1/4)`. -/
theorem radauIIA_isAlgebraicallyStable : radauIIA.IsAlgebraicallyStable := by
  refine isAlgebraicallyStable_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [radauIIA]
  · have hM : radauIIA.algStabMatrix =
        Matrix.vecMulVec ![1 / 4, -1 / 4] (star ![1 / 4, -1 / 4]) := by
      rw [radauIIA_algStabMatrix]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.vecMulVec_apply]
    exact hM ▸ Matrix.posSemidef_vecMulVec_self_star _

/-! ### The two-stage Gauss tableau -/

/-- The two-stage Gauss tableau `A = (1/4, 1/4 - √3/6; 1/4 + √3/6, 1/4)`, `b = (1/2, 1/2)`,
`c = (1/2 - √3/6, 1/2 + √3/6)`. -/
noncomputable def gaussLegendre : ButcherTableau 2 :=
  ⟨!![1 / 4, 1 / 4 - √3 / 6; 1 / 4 + √3 / 6, 1 / 4], ![1 / 2, 1 / 2],
    ![1 / 2 - √3 / 6, 1 / 2 + √3 / 6]⟩

/-- The stage matrix of the two-stage Gauss tableau. -/
@[simp]
theorem gaussLegendre_A : gaussLegendre.A = !![1 / 4, 1 / 4 - √3 / 6; 1 / 4 + √3 / 6, 1 / 4] :=
  (rfl)

/-- The weights of the two-stage Gauss tableau. -/
@[simp]
theorem gaussLegendre_b : gaussLegendre.b = ![1 / 2, 1 / 2] := (rfl)

/-- The nodes of the two-stage Gauss tableau. -/
@[simp]
theorem gaussLegendre_c : gaussLegendre.c = ![1 / 2 - √3 / 6, 1 / 2 + √3 / 6] := (rfl)

/-- The absolute row sums of the two-stage Gauss matrix are at most `1/2 + √3/6`. -/
theorem gaussLegendre_sum_abs_A_le (i : Fin 2) : ∑ j, |gaussLegendre.A i j| ≤ 1 / 2 + √3 / 6 := by
  have h32 : 3 / 2 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h1 : |1 / 4 - √3 / 6| = √3 / 6 - 1 / 4 := by
    rw [abs_of_nonpos (by linarith), neg_sub]
  have h2 : |1 / 4 + √3 / 6| = 1 / 4 + √3 / 6 := abs_of_nonneg (by positivity)
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · norm_num [Fin.sum_univ_two, h1]
  · norm_num [Fin.sum_univ_two, h2]
    linarith

/-- The algebraic stability matrix of the two-stage Gauss tableau vanishes: the entries of
`A + Aᵀ` are all `1/2`. -/
theorem gaussLegendre_algStabMatrix : gaussLegendre.algStabMatrix = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num <;> ring

/-- The two-stage Gauss tableau is algebraically stable. -/
theorem gaussLegendre_isAlgebraicallyStable : gaussLegendre.IsAlgebraicallyStable := by
  refine isAlgebraicallyStable_iff.mpr
    ⟨fun i ↦ ?_, gaussLegendre_algStabMatrix ▸ Matrix.PosSemidef.zero⟩
  fin_cases i <;> norm_num

/-! ### The two-stage Lobatto IIIC tableau -/

/-- The two-stage Lobatto IIIC tableau `A = (1/2, -1/2; 1/2, 1/2)`, `b = (1/2, 1/2)`,
`c = (0, 1)`. -/
noncomputable def lobattoIIIC : ButcherTableau 2 :=
  ⟨!![1 / 2, -1 / 2; 1 / 2, 1 / 2], ![1 / 2, 1 / 2], ![0, 1]⟩

/-- The stage matrix of the two-stage Lobatto IIIC tableau. -/
@[simp]
theorem lobattoIIIC_A : lobattoIIIC.A = !![1 / 2, -1 / 2; 1 / 2, 1 / 2] := (rfl)

/-- The weights of the two-stage Lobatto IIIC tableau. -/
@[simp]
theorem lobattoIIIC_b : lobattoIIIC.b = ![1 / 2, 1 / 2] := (rfl)

/-- The nodes of the two-stage Lobatto IIIC tableau. -/
@[simp]
theorem lobattoIIIC_c : lobattoIIIC.c = ![0, 1] := (rfl)

/-- The algebraic stability matrix of the two-stage Lobatto IIIC tableau is
`(1/4) (1, -1; -1, 1)`. -/
theorem lobattoIIIC_algStabMatrix :
    lobattoIIIC.algStabMatrix = !![1 / 4, -1 / 4; -1 / 4, 1 / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- The two-stage Lobatto IIIC tableau is algebraically stable: its algebraic stability matrix is
`v vᵀ` with `v = (1/2, -1/2)`. -/
theorem lobattoIIIC_isAlgebraicallyStable : lobattoIIIC.IsAlgebraicallyStable := by
  refine isAlgebraicallyStable_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num
  · have hM : lobattoIIIC.algStabMatrix =
        Matrix.vecMulVec ![1 / 2, -1 / 2] (star ![1 / 2, -1 / 2]) := by
      rw [lobattoIIIC_algStabMatrix]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.vecMulVec_apply]
    exact hM ▸ Matrix.posSemidef_vecMulVec_self_star _

/-! ### The trapezoidal rule -/

/-- The algebraic stability matrix of the trapezoidal tableau is `diag (-1/4, 1/4)`. -/
theorem trapezoid_algStabMatrix : trapezoid.algStabMatrix = !![-1 / 4, 0; 0, 1 / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- The trapezoidal tableau is not algebraically stable: its algebraic stability matrix has the
negative diagonal entry `-1/4`. -/
theorem trapezoid_not_isAlgebraicallyStable : ¬trapezoid.IsAlgebraicallyStable := fun hT ↦ by
  have h := hT.posSemidef.diag_nonneg (i := 0)
  rw [trapezoid_algStabMatrix] at h
  norm_num at h

/-- The dissipative field `f r u = λ(r) u` on `ℝ` with `λ(0) = -6` and `λ(r) = 0` for `r ≠ 0`. -/
noncomputable def kickField (r u : ℝ) : ℝ := if r = 0 then -6 * u else 0

/-- The field `kickField` is dissipative. -/
theorem kickField_dissipative (r u v : ℝ) : ⟪kickField r u - kickField r v, u - v⟫_ℝ ≤ 0 := by
  simp only [kickField, RCLike.inner_apply, conj_trivial]
  split_ifs
  · nlinarith [sq_nonneg (u - v)]
  · simp

/-- The stage vector `(-6, 0)` of the trapezoidal tableau on `kickField` from `y = 1` at `t = 0`
with step `1`. -/
theorem trapezoid_isStage_kickField : trapezoid.IsStage kickField 0 1 1 ![-6, 0] := by
  refine isStage_iff.mpr fun i ↦ ?_
  fin_cases i <;> norm_num [kickField, Fin.sum_univ_two]

/-- At step `1` from `y = 0` at `t = 0` the trapezoidal tableau on `kickField` has the stage
vector `0`. -/
theorem trapezoid_isStage_kickField_zero : trapezoid.IsStage kickField 0 0 1 0 := by
  refine isStage_iff.mpr fun i ↦ ?_
  fin_cases i <;> norm_num [kickField]

/-- **The trapezoidal rule is not contractive.** On the dissipative field `kickField` the
conclusion of `TauCeti.ButcherTableau.norm_sub_le_of_isAlgebraicallyStable` fails for the
trapezoidal tableau: two steps of size `1` from `1` and `0` end `2` apart. -/
theorem trapezoid_not_contractive :
    ¬∀ (y y' : ℝ) (k k' : Fin 2 → ℝ), trapezoid.IsStage kickField 0 y 1 k →
      trapezoid.IsStage kickField 0 y' 1 k' →
        ‖(y + (1 : ℝ) • ∑ i, trapezoid.b i • k i) - (y' + (1 : ℝ) • ∑ i, trapezoid.b i • k' i)‖ ≤
          ‖y - y'‖ := fun H ↦ by
  have h := H 1 0 _ _ trapezoid_isStage_kickField trapezoid_isStage_kickField_zero
  norm_num [Fin.sum_univ_two] at h

/-! ### Explicit tableaux -/

/-- An explicit tableau is algebraically stable only when all its weights vanish: the diagonal
entries of its algebraic stability matrix are `-(b i)²`. -/
theorem isAlgebraicallyStable_iff_of_isExplicit {s : ℕ} {T : TauCeti.ButcherTableau s}
    (hT : T.IsExplicit) : T.IsAlgebraicallyStable ↔ T.b = 0 := by
  refine ⟨fun hA ↦ funext fun i ↦ ?_, fun hb ↦ isAlgebraicallyStable_iff.mpr
    ⟨fun i ↦ by simp [hb], ?_⟩⟩
  · have h := hA.posSemidef.diag_nonneg (i := i)
    simp only [algStabMatrix_apply, isExplicit_iff.mp hT i i le_rfl] at h
    simpa using (pow_eq_zero_iff two_ne_zero).mp (le_antisymm (by nlinarith) (sq_nonneg (T.b i)))
  · have hM : T.algStabMatrix = 0 := by
      ext i j
      simp [hb]
    exact hM ▸ Matrix.PosSemidef.zero

/-! ### A negative step -/

/-- **The step must be nonnegative.** The field `f r u = -u` is dissipative and the implicit
Euler tableau is algebraically stable, but with step `h = -1/2` the stage from `1` is `-2`, the
stage from `0` is `0`, and the two steps lead to `2` and `0`, which are `2` apart. -/
theorem implicitEuler_not_contractive_of_neg_step :
    ¬∀ (y y' : ℝ) (k k' : Fin 1 → ℝ), implicitEuler.IsStage (fun _ u ↦ -u) 0 y (-1 / 2) k →
      implicitEuler.IsStage (fun _ u ↦ -u) 0 y' (-1 / 2) k' →
        ‖(y + (-1 / 2 : ℝ) • ∑ i, implicitEuler.b i • k i) -
          (y' + (-1 / 2 : ℝ) • ∑ i, implicitEuler.b i • k' i)‖ ≤ ‖y - y'‖ := fun H ↦ by
  have h := H 1 0 ![-2] 0 (isStage_iff.mpr fun i ↦ by norm_num)
    (isStage_iff.mpr fun i ↦ by norm_num)
  norm_num at h

end TauCeti.Examples.ButcherTableau
