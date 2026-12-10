/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Inversion
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# The span of the coset theta series under the modular group

For an even lattice of rank `2k`, the weight-`k` slash of a dual-coset theta series by any
matrix in `SL(2, ℤ)` is a finite linear combination of dual-coset theta series. The translation
law gives a scalar multiple of one coset series and the inversion law gives a finite Fourier
sum. The span formulation accommodates the relations among the coset series.

## References

* W. Ebeling, *Lattices and Codes*, 3rd ed., Chapter 2.
-/

public section

open Module
open scoped ModularForm MatrixGroups

namespace ZLattice.IsEven

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {k : ℕ}

/-- In weight `k`, the slash of any dual-coset theta series of an even full lattice of rank `2k`
lies in the complex span of the coset theta series. -/
theorem thetaCosetClass_slash_mem_span (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    (γ : DiscriminantGroup L) (A : SL(2, ℤ)) :
    thetaCosetClass L γ ∣[(k : ℤ)] A ∈ Submodule.span ℂ (Set.range (thetaCosetClass L)) := by
  classical
  borelize E
  let := hL.isIntegral.finite_discriminantGroup
  let := Fintype.ofFinite (DiscriminantGroup L)
  induction A using (FixedDetMatrices.induction_on one_ne_zero) generalizing γ with
  | h0 A ha hc _ hd =>
    rw [FixedDetMatrices.reps_one_id A ha hc hd, SlashAction.slash_one]
    exact Submodule.subset_span ⟨γ, rfl⟩
  | hS B ih =>
    -- Fixed-determinant induction uses a subtype and its scalar action. The slash lemmas
    -- are stated for the special linear group and its multiplication.
    change SL(2, ℤ) at B
    change thetaCosetClass L γ ∣[(k : ℤ)] (ModularGroup.S * B) ∈ _
    induction γ using Submodule.Quotient.induction_on with
    | H x =>
      rw [thetaCosetClass_mk, SlashAction.slash_mul, hL.isIntegral.thetaCoset_slash_S hk,
        ModularForm.SL_smul_slash, SlashAction.sum_slash]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun δ _ ↦ ?_)
      rw [ModularForm.SL_smul_slash]
      exact Submodule.smul_mem _ _ (ih δ)
  | hT B ih =>
    -- Rewrite the fixed-determinant action as special linear multiplication as above.
    change SL(2, ℤ) at B
    change thetaCosetClass L γ ∣[(k : ℤ)] (ModularGroup.T * B) ∈ _
    rw [SlashAction.slash_mul, hL.thetaCosetClass_slash_T, ModularForm.SL_smul_slash]
    exact Submodule.smul_mem _ _ (ih γ)

end ZLattice.IsEven
