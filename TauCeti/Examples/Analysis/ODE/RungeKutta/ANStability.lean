/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Analysis.ODE.RungeKutta.ANStability.Equiv
public import TauCeti.Examples.Analysis.ODE.RungeKutta.AlgebraicStability
import Mathlib.Tactic.FieldSimp

/-!
# Checks for AN- and BN-stability

* The implicit Euler tableau `TauCeti.implicitEuler`, with `A = (1)`, `b = (1)`, `c = (1)`, is
  algebraically stable (`TauCeti.Examples.ButcherTableau.implicitEuler_isAlgebraicallyStable`), so
  it is AN-stable and BN-stable.
* Distinct nodes are needed in `TauCeti.ButcherTableau.isAlgebraicallyStable_of_isANStable`: the
  tableau `A = 1`, `b = (2, -1)`, `c = (1, 1)` has `K(z, z) = 1 / (1 - z)`, so it is AN-stable,
  but it is not algebraically stable since `b 1 < 0`. Both stages give the same implicit Euler
  update, so it is also B-stable (`isBStable_repeatedNode`).
* Further examples test nonsingularity on the left half-plane and the positive radius in
  the local algebraic stability criterion.
-/

public section

namespace TauCeti.Examples.ButcherTableau

open TauCeti TauCeti.ButcherTableau Matrix

/-! ### The implicit Euler method -/

/-- The implicit Euler tableau is AN-stable. -/
theorem implicitEuler_isANStable : implicitEuler.IsANStable :=
  isANStable_of_isAlgebraicallyStable implicitEuler_isAlgebraicallyStable

/-- The implicit Euler tableau is BN-stable. -/
theorem implicitEuler_isBNStable : implicitEuler.IsBNStable :=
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
  have hw' : (1 - z 0)⁻¹ = 1 + z 0 * (1 - z 0)⁻¹ := by
    field_simp
    ring
  have hu : ∀ i, (fun _ ↦ (1 - z 0)⁻¹) i =
      1 + ∑ j, (repeatedNode.A i j : ℂ) * (z j * (fun _ ↦ (1 - z 0)⁻¹) j) := fun i ↦ by
    fin_cases i <;> simpa [repeatedNode, Fin.sum_univ_two, hzw] using hw'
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

/-- The two stages of `repeatedNode` agree by dissipativity. The update therefore
coincides with the implicit Euler update and is contractive. -/
theorem isBStable_repeatedNode : repeatedNode.IsBStable := by
  rw [isBStable_iff]
  intro H _ _ f t h y y' k k' hf hh hk hk'
  have hstage : ∀ (u : H) (m : Fin 2 → H), repeatedNode.IsStage f t u h m →
      u + h • ∑ i, repeatedNode.b i • m i =
        u + h • f (t + h) (u + h • ∑ i, repeatedNode.b i • m i) := by
    intro u m hm
    have h0 : m 0 = f (t + h) (u + h • m 0) := by
      simpa [repeatedNode, Fin.sum_univ_two] using isStage_iff.mp hm 0
    have h1 : m 1 = f (t + h) (u + h • m 1) := by
      simpa [repeatedNode, Fin.sum_univ_two] using isStage_iff.mp hm 1
    have hu : u + h • m 0 = u + h • m 1 := by
      have hle := one_sub_mul_mul_norm_sub_le_of_eq_add_smul (μ := 0) hh
        (by simpa using hf (t + h) (u + h • m 0) (u + h • m 1))
        (congrArg (fun w ↦ u + h • w) h0) (congrArg (fun w ↦ u + h • w) h1)
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hle))
    have hm1 : m 1 = m 0 := h1.trans (hu ▸ h0.symm)
    have hsum : ∑ i, repeatedNode.b i • m i = m 0 := by
      simp only [Fin.sum_univ_two, repeatedNode, Matrix.cons_val_zero, Matrix.cons_val_one, hm1]
      module
    rw [hsum]
    exact congrArg (fun w ↦ u + h • w) h0
  simpa using one_sub_mul_mul_norm_sub_le_of_eq_add_smul (μ := 0) hh
    (by simpa using hf (t + h) _ _) (hstage y k hk) (hstage y' k' hk')

example : repeatedNode.IsBStable ∧ repeatedNode.IsANStable ∧ ¬repeatedNode.IsAlgebraicallyStable :=
  ⟨isBStable_repeatedNode, isANStable_repeatedNode, not_isAlgebraicallyStable_repeatedNode⟩

/-- Sharpness of the invertibility hypothesis in `ButcherTableau.isAStable_of_isANStable`: the
tableau `A = diag (1, -1)`, `b = (1, 0)`, `c = (0, 1)` is algebraically stable, B-stable, and
AN-stable, yet not A-stable because `det (1 - z A)` vanishes at `z = -1`. -/
example :
    let T : ButcherTableau 2 := ⟨!![1, 0; 0, -1], ![1, 0], ![0, 1]⟩
    T.IsAlgebraicallyStable ∧ T.IsBStable ∧ T.IsANStable ∧ ¬T.IsAStable := by
  intro T
  have hAlg : T.IsAlgebraicallyStable := by
    refine isAlgebraicallyStable_iff_dotProduct_mulVec_nonneg.mpr ⟨fun i ↦ ?_, fun ξ ↦ ?_⟩
    · fin_cases i <;> norm_num [T]
    · simp only [dotProduct, mulVec, Fin.sum_univ_two, algStabMatrix_apply, T,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val']
      nlinarith [sq_nonneg (ξ 0)]
  refine ⟨hAlg, isBStable_of_isAlgebraicallyStable hAlg, isANStable_of_isAlgebraicallyStable hAlg,
    fun hA ↦ ?_⟩
  have hdet := (mem_stabilityRegion_iff.mp (isAStable_iff.mp hA (-1) (by norm_num))).left
  have hzero : (1 - (-1 : ℂ) • T.A.map ((↑) : ℝ → ℂ)).det = 0 := by
    simp [T, det_fin_two]
  exact hdet hzero

/-- Sharpness of `0 < ε` in `ButcherTableau.isAlgebraicallyStable_of_anStabilityFunction_le`: at
`ε = 0`, the explicit Euler tableau satisfies `‖K(Z)‖ ≤ 1` for all `z` with `‖z j‖ ≤ 0` (namely
`z = 0`), yet is not algebraically stable. -/
example :
    (∀ z : Fin 1 → ℂ, (∀ j, (z j).re ≤ 0) → (∀ j, ‖z j‖ ≤ 0) →
      (1 - explicitEuler.A.map ((↑) : ℝ → ℂ) * diagonal z).det ≠ 0 →
      ‖explicitEuler.anStabilityFunction z‖ ≤ 1) ∧ ¬explicitEuler.IsAlgebraicallyStable := by
  refine ⟨fun z _ h0 _ ↦ ?_, fun hAlg ↦ ?_⟩
  · have hz : z = 0 := funext fun j ↦ norm_le_zero_iff.mp (h0 j)
    simp [hz]
  · have h := hAlg.posSemidef.diag_nonneg (i := 0)
    norm_num [algStabMatrix_apply] at h

end TauCeti.Examples.ButcherTableau
