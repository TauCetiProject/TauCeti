/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Analysis.ODE.RungeKutta.ANStability
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp

/-!
# Checks for AN- and BN-stability

* The implicit Euler tableau `A = (1)`, `b = (1)`, `c = (1)` has algebraic-stability matrix
  `(1)`, so it is algebraically stable, AN-stable and BN-stable.
* Distinct nodes are needed in `TauCeti.ButcherTableau.isAlgebraicallyStable_of_isANStable`: the
  tableau `A = 1`, `b = (2, -1)`, `c = (1, 1)` has `K(z, z) = 1 / (1 - z)`, so it is AN-stable,
  but it is not algebraically stable since `b 1 < 0`.
-/

public section

namespace TauCeti.Examples.ButcherTableau

open TauCeti TauCeti.ButcherTableau Matrix

/-! ### The implicit Euler method -/

/-- The algebraic-stability matrix of the implicit Euler tableau is `(1)`. -/
theorem implicitEuler_algStabMatrix :
    (⟨!![1], ![1], ![1]⟩ : ButcherTableau 1).algStabMatrix = 1 := by
  ext i j
  fin_cases i; fin_cases j
  norm_num

/-- The implicit Euler tableau is algebraically stable. -/
theorem implicitEuler_isAlgebraicallyStable :
    (⟨!![1], ![1], ![1]⟩ : ButcherTableau 1).IsAlgebraicallyStable :=
  ⟨fun i ↦ by fin_cases i; norm_num, implicitEuler_algStabMatrix ▸ PosSemidef.one⟩

/-- The implicit Euler tableau is AN-stable. -/
theorem implicitEuler_isANStable : (⟨!![1], ![1], ![1]⟩ : ButcherTableau 1).IsANStable :=
  isANStable_of_isAlgebraicallyStable implicitEuler_isAlgebraicallyStable

/-- The implicit Euler tableau is BN-stable. -/
theorem implicitEuler_isBNStable : (⟨!![1], ![1], ![1]⟩ : ButcherTableau 1).IsBNStable :=
  isBNStable_of_isAlgebraicallyStable implicitEuler_isAlgebraicallyStable

/-! ### Distinct nodes are needed -/

/-- The tableau `A = 1`, `b = (2, -1)`, `c = (1, 1)`: two copies of the implicit Euler stage
with weights `2` and `-1`. -/
noncomputable def repeatedNode : ButcherTableau 2 :=
  ⟨!![1, 0; 0, 1], ![2, -1], ![1, 1]⟩

/-- `repeatedNode` is not algebraically stable: its second weight is negative. -/
theorem not_isAlgebraicallyStable_repeatedNode : ¬repeatedNode.IsAlgebraicallyStable :=
  fun h ↦ by have := h.weights_nonneg 1; norm_num [repeatedNode] at this

/-- `repeatedNode` is AN-stable: at admissible `z = (w, w)`, `K = 1 / (1 - w)` and
`‖1 - w‖ ≥ Re (1 - w) ≥ 1`. -/
theorem isANStable_repeatedNode : repeatedNode.IsANStable := by
  refine isANStable_iff.mpr fun z hz hc hdet ↦ ?_
  have hzw : z 1 = z 0 := hc 1 0 (by simp [repeatedNode])
  have hw : 1 - z 0 ≠ 0 := fun h ↦ by
    have := hz 0
    rw [← sub_eq_zero.mp h, Complex.one_re] at this
    norm_num at this
  have hu : ∀ i, (fun _ ↦ (1 - z 0)⁻¹) i =
      1 + ∑ j, (repeatedNode.A i j : ℂ) * (z j * (fun _ ↦ (1 - z 0)⁻¹) j) := fun i ↦ by
    fin_cases i <;>
    · simp only [Fin.isValue, repeatedNode, Fin.zero_eta, Fin.mk_one, of_apply, cons_val',
        cons_val_fin_one, cons_val_zero, cons_val_one, Fin.sum_univ_two, Complex.ofReal_one,
        Complex.ofReal_zero, hzw, one_mul, zero_mul, add_zero, zero_add]
      field_simp
      ring
  rw [anStabilityFunction_eq_of_forall_eq hdet hu]
  have hK : 1 + ∑ i, (repeatedNode.b i : ℂ) * z i * (1 - z 0)⁻¹ = (1 - z 0)⁻¹ := by
    simp only [repeatedNode, Fin.sum_univ_two, hzw]
    field_simp
    push_cast
    ring
  rw [hK, norm_inv]
  refine inv_le_one_of_one_le₀ ?_
  calc (1 : ℝ) ≤ (1 - z 0).re := by simpa using hz 0
    _ ≤ ‖1 - z 0‖ := Complex.re_le_norm _

end TauCeti.Examples.ButcherTableau
