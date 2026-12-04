/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Module

/-!
# Embedded Runge–Kutta pairs

An `EmbeddedPair` uses the stages of one explicit `ButcherTableau` for two outputs.
`EmbeddedPair.highOutput_sub_lowOutput` expresses their difference using only those stages
and the differences of the weights. `heunEulerPair` uses `ButcherTableau.heun` to specialize
this construction to Heun's method and explicit Euler.

See Süli, *Numerical Solution of Ordinary Differential Equations*, Definition 15 and
Example 7, for embedded pairs and the Heun–Euler coefficients.
-/

public section

namespace TauCeti

/-- An embedded Runge–Kutta pair with an explicit stage supplier and a second set of weights.
The higher output uses the supplier weights; the lower output uses `lowerWeights` on the same
stages. -/
structure EmbeddedPair (s : ℕ) where
  /-- The tableau supplying the shared stages and higher weights. -/
  supplier : ButcherTableau s
  /-- The shared stages can be determined explicitly. -/
  isExplicit : supplier.IsExplicit
  /-- The weights used for the lower output. -/
  lowerWeights : Fin s → ℝ

variable {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace EmbeddedPair

/-- The tableau for the lower output keeps the supplier's stages and replaces its weights. -/
def lower (P : EmbeddedPair s) : ButcherTableau s :=
  { P.supplier with b := P.lowerWeights }

/-- The stage matrix `A` of the reweighted tableau agrees with that of the supplier. -/
@[simp]
theorem lower_A (P : EmbeddedPair s) : P.lower.A = P.supplier.A := (rfl)

/-- The weights of the reweighted tableau are the pair's `lowerWeights`. -/
@[simp]
theorem lower_b (P : EmbeddedPair s) : P.lower.b = P.lowerWeights := (rfl)

/-- The stage nodes `c` of the reweighted tableau agree with those of the supplier. -/
@[simp]
theorem lower_c (P : EmbeddedPair s) : P.lower.c = P.supplier.c := (rfl)

/-- Reweighting the supplier of an embedded pair preserves explicitness. -/
theorem lower_isExplicit (P : EmbeddedPair s) : P.lower.IsExplicit := by
  rw [ButcherTableau.isExplicit_iff, lower_A]
  exact ButcherTableau.isExplicit_iff.mp P.isExplicit

/-- The two explicit tableaux share their stages because they have the same stage map. -/
@[simp]
theorem lower_stages (P : EmbeddedPair s) (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    P.lower.stages f t u h = P.supplier.stages f t u h := by
  have hmap : P.lower.stageMap f t u h = P.supplier.stageMap f t u h := by
    funext k i
    simp only [ButcherTableau.stageMap_apply, lower_A, lower_c]
  rw [P.lower_isExplicit.stages_eq_stageMap_iterate 0, P.isExplicit.stages_eq_stageMap_iterate 0,
    hmap]

/-- The higher output adds the step size times the supplier's increment to the initial state. -/
noncomputable def highOutput (P : EmbeddedPair s) (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) : E :=
  u + h • P.supplier.increment f t u h

/-- The lower output takes a step using the increment of the reweighted supplier `lower`. -/
noncomputable def lowOutput (P : EmbeddedPair s) (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) : E :=
  u + h • P.lower.increment f t u h

/-- The higher output is a step using the supplier's increment. -/
theorem highOutput_eq (P : EmbeddedPair s) (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    P.highOutput f t u h = u + h • P.supplier.increment f t u h := (rfl)

/-- The lower output is a step using the reweighted supplier's increment. -/
theorem lowOutput_eq (P : EmbeddedPair s) (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    P.lowOutput f t u h = u + h • P.lower.increment f t u h := (rfl)

/-- At a zero step size, the higher output is the initial state. -/
@[simp]
theorem highOutput_zero (P : EmbeddedPair s) (f : ℝ → E → E) (t : ℝ) (u : E) :
    P.highOutput f t u 0 = u := by simp [highOutput_eq]

/-- At a zero step size, the lower output is the initial state. -/
@[simp]
theorem lowOutput_zero (P : EmbeddedPair s) (f : ℝ → E → E) (t : ℝ) (u : E) :
    P.lowOutput f t u 0 = u := by simp [lowOutput_eq]

/-- The signed difference of the two outputs is the step size times the stage sum weighted by
the differences of the two weight vectors. -/
theorem highOutput_sub_lowOutput (P : EmbeddedPair s) (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    P.highOutput f t u h - P.lowOutput f t u h =
      h • ∑ i, (P.supplier.b i - P.lowerWeights i) • P.supplier.stages f t u h i := by
  simp only [highOutput_eq, lowOutput_eq, ButcherTableau.increment_def, lower_b, lower_stages,
    add_sub_add_left_eq_sub, sub_smul, Finset.sum_sub_distrib, smul_sub]

end EmbeddedPair

namespace ButcherTableau

/-- Heun's two-stage explicit Runge–Kutta tableau with weights `(1/2, 1/2)`. -/
noncomputable def heun : ButcherTableau 2 :=
  { A := !![0, 0; 1, 0], b := ![1 / 2, 1 / 2], c := ![0, 1] }

/-- The stage matrix of the `heun` tableau. -/
@[simp]
theorem heun_A : heun.A = !![0, 0; 1, 0] := (rfl)

/-- The weights of the `heun` tableau. -/
@[simp]
theorem heun_b : heun.b = ![1 / 2, 1 / 2] := (rfl)

/-- The stage nodes of the `heun` tableau. -/
@[simp]
theorem heun_c : heun.c = ![0, 1] := (rfl)

/-- The `heun` tableau is explicit. -/
theorem heun_isExplicit : heun.IsExplicit :=
  isExplicit_iff.mpr (by simp [Fin.forall_fin_two])

/-- The `heun` stages evaluate the field at the start and at the Euler endpoint. -/
@[simp]
theorem heun_stages (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    heun.stages f t u h = ![f t u, f (t + h) (u + h • f t u)] := by
  have hk : heun.IsStage f t u h ![f t u, f (t + h) (u + h • f t u)] := by
    rw [isStage_iff]
    intro i
    fin_cases i <;> simp [Fin.sum_univ_two]
  exact (existsUnique_isStage_of_isExplicit heun_isExplicit f t u h).unique
    heun_isExplicit.isStage_stages hk

/-- The `heun` increment averages the two field evaluations. -/
@[simp]
theorem heun_increment (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    heun.increment f t u h = (1 / 2 : ℝ) • (f t u + f (t + h) (u + h • f t u)) := by
  simp [increment_def, Fin.sum_univ_two, smul_add]

end ButcherTableau

/-- The Heun–Euler embedded pair: Heun's two stages with weights `(1/2, 1/2)` for the
higher output and Euler weights `(1, 0)` for the lower output. -/
noncomputable def heunEulerPair : EmbeddedPair 2 where
  supplier := ButcherTableau.heun
  isExplicit := ButcherTableau.heun_isExplicit
  lowerWeights := ![1, 0]

/-- The tableau supplying the higher weights and shared stages of `heunEulerPair` is `heun`. -/
@[simp]
theorem heunEulerPair_supplier : heunEulerPair.supplier = ButcherTableau.heun := (rfl)

/-- The lower weights of `heunEulerPair`. -/
@[simp]
theorem heunEulerPair_lowerWeights : heunEulerPair.lowerWeights = ![1, 0] := (rfl)

/-- The lower output of `heunEulerPair` is the explicit Euler step `u + h • f t u`. -/
@[simp]
theorem heunEulerPair_lowOutput (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    heunEulerPair.lowOutput f t u h = u + h • f t u := by
  simp [EmbeddedPair.lowOutput_eq, ButcherTableau.increment_def, Fin.sum_univ_two]

/-- For `heunEulerPair`, the higher output minus the lower output is half the step size times
the second stage minus the first stage. -/
theorem heunEulerPair_highOutput_sub_lowOutput (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    heunEulerPair.highOutput f t u h - heunEulerPair.lowOutput f t u h =
      (h / 2) • (heunEulerPair.supplier.stages f t u h 1 -
        heunEulerPair.supplier.stages f t u h 0) := by
  simp only [EmbeddedPair.highOutput_sub_lowOutput, Fin.sum_univ_two, heunEulerPair_supplier,
    ButcherTableau.heun_b, heunEulerPair_lowerWeights, Matrix.cons_val_zero, Matrix.cons_val_one]
  module

end TauCeti
