/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Embedded Runge–Kutta pairs

An `EmbeddedPair` uses the stages of one explicit `ButcherTableau` for two outputs.
`EmbeddedPair.highOutput_sub_lowOutput` expresses their difference using only those stages
and the differences of the weights. `ButcherTableau.heunEulerPair` specializes this
construction to Heun's method and explicit Euler.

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

/-- The higher output adds the step size times the supplier's increment to the initial state. -/
noncomputable def highOutput (P : EmbeddedPair s) (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) : E :=
  u + h • P.supplier.increment f t u h

/-- The lower output weights the same supplier stages by `lowerWeights`. -/
noncomputable def lowOutput (P : EmbeddedPair s) (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) : E :=
  u + h • ∑ i, P.lowerWeights i • P.supplier.stages f t u h i

/-- The defining equation of the higher output in terms of the supplier's increment. -/
@[simp]
theorem highOutput_apply (P : EmbeddedPair s) (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    P.highOutput f t u h = u + h • P.supplier.increment f t u h := (rfl)

/-- The defining equation of the lower output in terms of the supplier's stages. -/
@[simp]
theorem lowOutput_apply (P : EmbeddedPair s) (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    P.lowOutput f t u h = u + h • ∑ i, P.lowerWeights i • P.supplier.stages f t u h i := (rfl)

/-- The signed difference of the two outputs is the step size times the stage sum weighted by
the differences of the two weight vectors. -/
theorem highOutput_sub_lowOutput (P : EmbeddedPair s) (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    P.highOutput f t u h - P.lowOutput f t u h =
      h • ∑ i, (P.supplier.b i - P.lowerWeights i) • P.supplier.stages f t u h i := by
  simp only [highOutput_apply, lowOutput_apply, ButcherTableau.increment_def,
    add_sub_add_left_eq_sub, sub_smul, Finset.sum_sub_distrib, smul_sub]

end EmbeddedPair

namespace ButcherTableau

/-- The Heun–Euler embedded pair: Heun's two stages with weights `(1/2, 1/2)` for the
higher output and Euler weights `(1, 0)` for the lower output. -/
noncomputable def heunEulerPair : EmbeddedPair 2 where
  supplier := { A := !![0, 0; 1, 0], b := ![1 / 2, 1 / 2], c := ![0, 1] }
  isExplicit := isExplicit_iff.mpr (by simp [Fin.forall_fin_two])
  lowerWeights := ![1, 0]

/-- The stage matrix of the `heunEulerPair` supplier. -/
@[simp]
theorem heunEulerPair_supplier_A :
    heunEulerPair.supplier.A = !![0, 0; 1, 0] := (rfl)

/-- The higher weights of `heunEulerPair`. -/
@[simp]
theorem heunEulerPair_supplier_b :
    heunEulerPair.supplier.b = ![1 / 2, 1 / 2] := (rfl)

/-- The stage nodes of the `heunEulerPair` supplier. -/
@[simp]
theorem heunEulerPair_supplier_c :
    heunEulerPair.supplier.c = ![0, 1] := (rfl)

/-- The lower weights of `heunEulerPair`. -/
@[simp]
theorem heunEulerPair_lower_weights :
    heunEulerPair.lowerWeights = ![1, 0] := (rfl)

/-- The stages of `heunEulerPair` evaluate the field at the start and at the Euler endpoint. -/
@[simp]
theorem heunEulerPair_stages (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    heunEulerPair.supplier.stages f t u h = ![f t u, f (t + h) (u + h • f t u)] := by
  have h₀ : heunEulerPair.supplier.stages f t u h 0 = f t u := by
    have hI : Finset.Iio (0 : Fin 2) = ∅ := by decide
    rw [stages_apply_of_isExplicit heunEulerPair.isExplicit, hI]
    simp
  have h₁ : heunEulerPair.supplier.stages f t u h 1 = f (t + h) (u + h • f t u) := by
    have hI : Finset.Iio (1 : Fin 2) = {0} := by decide
    rw [stages_apply_of_isExplicit heunEulerPair.isExplicit, hI, Finset.sum_singleton, h₀]
    simp
  funext i
  fin_cases i
  · simpa using h₀
  · simpa using h₁

/-- The lower output of `heunEulerPair` is the explicit Euler step `u + h • f t u`. -/
@[simp high]
theorem heunEulerPair_lowOutput (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    heunEulerPair.lowOutput f t u h = u + h • f t u := by
  rw [EmbeddedPair.lowOutput_apply, heunEulerPair_stages]
  simp [Fin.sum_univ_two]

/-- For `heunEulerPair`, the higher output minus the lower output is half the step size times
the second stage minus the first stage. -/
theorem heunEulerPair_difference_eq (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    heunEulerPair.highOutput f t u h - heunEulerPair.lowOutput f t u h =
      (h / 2) • (heunEulerPair.supplier.stages f t u h 1 -
        heunEulerPair.supplier.stages f t u h 0) := by
  have hw₀ : heunEulerPair.supplier.b 0 - heunEulerPair.lowerWeights 0 = -(1 / 2) := by
    norm_num
  have hw₁ : heunEulerPair.supplier.b 1 - heunEulerPair.lowerWeights 1 = 1 / 2 := by
    simp
  simp only [EmbeddedPair.highOutput_sub_lowOutput, Fin.sum_univ_two, hw₀, hw₁,
    neg_smul, neg_add_eq_sub, ← smul_sub, smul_smul, div_eq_mul_inv, one_mul]

end ButcherTableau

end TauCeti
