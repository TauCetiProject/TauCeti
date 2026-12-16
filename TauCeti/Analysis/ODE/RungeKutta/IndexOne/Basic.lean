/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.ODE.RungeKutta.Basic

/-!
# Runge–Kutta methods for semi-explicit differential-algebraic equations of index one

For the differential-algebraic equation `y' = f (y, z)`, `0 = g (y, z)`, the direct approach applies
a Runge–Kutta method to the singularly perturbed equation `ε z' = g (y, z)` and puts `ε = 0` in the
resulting formulas. The stages `Y i`, `Z i` of a step of size `h` from `(y, z)` satisfy

  `Y i = y + h • ∑ j, A i j • f (Y j, Z j)` and `g (Y i, Z i) = 0`,

and the step moves to `y + h • ∑ i, b i • f (Y i, Z i)` and `R(∞) • z + ∑ i, (bᵀ A⁻¹) i • Z i`,
where `R(∞) = 1 - bᵀ A⁻¹ 𝟙`. For an invertible matrix `A` this number is the limit at infinity of
the stability function `R(z) = 1 + z bᵀ (1 - z A)⁻¹ 𝟙` of the method.

The matrix inverse is Mathlib's, which is `0` for a singular matrix. For a singular `A` the
definitions therefore give `R(∞) = 1`, and the `z`-component does not move. The direct approach
itself is meant for an invertible `A`.

## Main definitions

* `TauCeti.ButcherTableau.stabilityAtInfinity`: the number `R(∞) = 1 - bᵀ A⁻¹ 𝟙`.
* `TauCeti.ButcherTableau.IsDAEStage`: the stage equations of the direct approach.
* `TauCeti.ButcherTableau.daeStepY`, `TauCeti.ButcherTableau.daeStepZ`: the updated components.

## Main results

* `TauCeti.ButcherTableau.sum_vecMul_inv_add_stabilityAtInfinity`: the coefficients of the update
  of `z` add up to `1`, so that `TauCeti.ButcherTableau.daeStepZ_const` holds: a step with all `Z i`
  equal to `z` returns `z`.

## References

* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II. Stiff and
  Differential-Algebraic Problems*, 2nd ed., Springer, 1996, Section VI.1, (1.11), p. 375.
-/

public section

open Matrix

namespace TauCeti

namespace ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- The number `R(∞) = 1 - bᵀ A⁻¹ 𝟙` of a Runge–Kutta method, the limit at infinity of its
stability function if `A` is invertible. For a singular `A` it is `1`, by the convention for the
matrix inverse. -/
noncomputable def stabilityAtInfinity : ℝ := 1 - T.b ⬝ᵥ (T.A⁻¹ *ᵥ fun _ ↦ 1)

/-- The defining formula of `stabilityAtInfinity`. -/
theorem stabilityAtInfinity_def :
    T.stabilityAtInfinity = 1 - T.b ⬝ᵥ (T.A⁻¹ *ᵥ fun _ ↦ 1) := (rfl)

/-- For a singular matrix `A`, the number `stabilityAtInfinity` is `1`. -/
theorem stabilityAtInfinity_of_not_isUnit (hA : ¬ IsUnit T.A) : T.stabilityAtInfinity = 1 := by
  rw [isUnit_iff_isUnit_det] at hA
  simp [stabilityAtInfinity_def, nonsing_inv_apply_not_isUnit _ hA]

/-- The coefficients `bᵀ A⁻¹` of the stages and the coefficient `R(∞)` of the old value add up
to `1`. -/
theorem sum_vecMul_inv_add_stabilityAtInfinity :
    ∑ i, (T.b ᵥ* T.A⁻¹) i + T.stabilityAtInfinity = 1 := by
  have h : ∑ i, (T.b ᵥ* T.A⁻¹) i = T.b ⬝ᵥ (T.A⁻¹ *ᵥ fun _ ↦ 1) := by
    rw [dotProduct_mulVec]
    simp [dotProduct]
  rw [h, stabilityAtInfinity_def, add_sub_cancel]

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The stage equations of the direct approach for `y' = f (y, z)`, `0 = g (y, z)`:
`Y i = y + h • ∑ j, A i j • f (Y j, Z j)` and `g (Y i, Z i) = 0` for every stage `i`. -/
def IsDAEStage {G : Type*} [Zero G] (f : E × F → E) (g : E × F → G) (h : ℝ) (y : E)
    (Y : Fin s → E) (Z : Fin s → F) : Prop :=
  ∀ i, Y i = y + h • ∑ j, T.A i j • f (Y j, Z j) ∧ g (Y i, Z i) = 0

variable {T} in
/-- The characterization of `IsDAEStage` by the stage equations. -/
theorem isDAEStage_iff {G : Type*} [Zero G] {f : E × F → E} {g : E × F → G} {h : ℝ} {y : E}
    {Y : Fin s → E} {Z : Fin s → F} : T.IsDAEStage f g h y Y Z ↔
      ∀ i, Y i = y + h • ∑ j, T.A i j • f (Y j, Z j) ∧ g (Y i, Z i) = 0 := Iff.rfl

/-- The updated `y`-value `y + h • ∑ i, b i • f (Y i, Z i)` of the direct approach. -/
def daeStepY (f : E × F → E) (h : ℝ) (y : E) (Y : Fin s → E) (Z : Fin s → F) : E :=
  y + h • ∑ i, T.b i • f (Y i, Z i)

/-- The defining formula of `daeStepY`. -/
theorem daeStepY_def (f : E × F → E) (h : ℝ) (y : E) (Y : Fin s → E) (Z : Fin s → F) :
    T.daeStepY f h y Y Z = y + h • ∑ i, T.b i • f (Y i, Z i) := (rfl)

/-- The updated `z`-value `R(∞) • z + ∑ i, (bᵀ A⁻¹) i • Z i` of the direct approach. -/
noncomputable def daeStepZ [AddCommMonoid F] [Module ℝ F] (z : F) (Z : Fin s → F) : F :=
  T.stabilityAtInfinity • z + ∑ i, (T.b ᵥ* T.A⁻¹) i • Z i

/-- The defining formula of `daeStepZ`. -/
theorem daeStepZ_def [AddCommMonoid F] [Module ℝ F] (z : F) (Z : Fin s → F) :
    T.daeStepZ z Z = T.stabilityAtInfinity • z + ∑ i, (T.b ᵥ* T.A⁻¹) i • Z i := (rfl)

/-- If all stage values `Z i` are equal to the old value `z`, the new value is `z`. -/
@[simp]
theorem daeStepZ_const [AddCommMonoid F] [Module ℝ F] (z : F) :
    T.daeStepZ z (fun _ ↦ z) = z := by
  rw [daeStepZ_def, ← Finset.sum_smul, ← add_smul, add_comm,
    sum_vecMul_inv_add_stabilityAtInfinity, one_smul]

end ButcherTableau

end TauCeti
