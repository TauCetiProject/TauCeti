/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup

import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Axis

/-!
# Signed dilation periods of a subgroup of `PSL(2, ℝ)`

`Subgroup.dilationPeriods Γ p` is the additive subgroup of signed shifts whose dilations
in the frame `p` belong to `Γ`. The theorem `Subgroup.mem_dilationPeriods` characterizes
membership by the conjugated dilation. When `Γ` is discrete, its periods in every frame
are discrete (`Subgroup.discreteTopology_dilationPeriods`).
-/

public section

open Matrix.SpecialLinearGroup (coe_dilation dilation dilation_add dilation_inv)
open TauCeti.UpperHalfPlane
open scoped MatrixGroups

namespace Subgroup

variable {Γ : Subgroup PSL(2, ℝ)}

/-- The signed shifts whose dilations in the frame `p` belong to `Γ`. -/
def dilationPeriods (Γ : Subgroup PSL(2, ℝ)) (p : PSL(2, ℝ)) : AddSubgroup ℝ where
  carrier := {s | MulAut.conj p (↑(dilation s) : PSL(2, ℝ)) ∈ Γ}
  zero_mem' := by simp
  add_mem' hs ht := by
    simpa only [Set.mem_ofPred_eq, dilation_add, QuotientGroup.mk_mul, map_mul]
      using Γ.mul_mem hs ht
  neg_mem' hs := by
    simpa only [Set.mem_ofPred_eq, ← dilation_inv, QuotientGroup.mk_inv, map_inv]
      using Γ.inv_mem hs

/-- A shift is a period exactly when the corresponding conjugated dilation belongs to `Γ`. -/
theorem mem_dilationPeriods {p : PSL(2, ℝ)} {s : ℝ} :
    s ∈ dilationPeriods Γ p ↔ p * (↑(dilation s) : PSL(2, ℝ)) * p⁻¹ ∈ Γ := by
  rfl

/-- The dilation periods of a discrete subgroup are discrete in every frame. -/
theorem discreteTopology_dilationPeriods [DiscreteTopology Γ] (p : PSL(2, ℝ)) :
    DiscreteTopology (dilationPeriods Γ p) := by
  have hmatrix : Continuous fun s : ℝ ↦ (dilation s : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [coe_dilation] <;> fun_prop
  have hdilation : Continuous fun s : ℝ ↦ (↑(dilation s) : PSL(2, ℝ)) :=
    QuotientGroup.continuous_mk.comp (continuous_induced_rng.mpr hmatrix)
  refine DiscreteTopology.of_continuous_injective
    (f := fun s : dilationPeriods Γ p ↦
      (⟨p * (↑(dilation s) : PSL(2, ℝ)) * p⁻¹, mem_dilationPeriods.mp s.property⟩ : Γ))
    (continuous_induced_rng.mpr ((continuous_const.mul
      (hdilation.comp continuous_subtypeVal)).mul continuous_const)) ?_
  intro s t h
  apply Subtype.ext
  have hpoint := congrArg (fun a : Γ ↦ (a : PSL(2, ℝ)) • geodesicLine p 0) h
  exact geodesicLine_injective p (by simpa only [conj_dilation_smul_geodesicLine, add_zero]
    using hpoint)

end Subgroup
