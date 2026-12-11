/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BorelRegulator.RelativeCocycle
public import TauCeti.Algebra.Lie.Cohomology.Relative.Map
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block

/-!
# Block restriction of the relative Borel class

The inclusion of complex general linear groups by a trailing identity block acts on Lie
algebras by a trailing zero block. Pullback along this map on the unitary-equivariant relative
complex carries the trace cocycle of Burgos Gil (*The Regulators of Beilinson and Borel*,
§9.7, Proposition 9.25) to the trace cocycle in the smaller matrix algebra. Consequently the
relative classes are compatible with stabilization in every weight.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Matrix TauCeti.LieModule.Cohomology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.BorelRegulator

universe u

variable (ι κ : Type u) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Restriction on the Tate-valued equivariant relative complex along the block inclusion
of the pair of general linear and unitary groups. -/
def borelRelativeRestrict (k : ℕ) :
    borelRelativeComplex (ι ⊕ κ) k ⟶ borelRelativeComplex ι k := by
  let c := fromBlocks₁₁NonUnitalStarAlgHom ℝ ℂ ι κ
  let φ : Matrix ι ι ℂ →ₗ⁅ℝ⁆ Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
    { c.toNonUnitalAlgHom.toLinearMap with
      map_lie' := fun {_ _} ↦ by simp [Ring.lie_def] }
  have hφ (X) : φ X = fromBlocks X 0 0 0 := fromBlocks₁₁NonUnitalStarAlgHom_apply X
  let e := (TrivialLieModule.equiv ℝ (Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (Complex.realTateLine k)).trans
    (TrivialLieModule.equiv ℝ (Matrix ι ι ℂ) (Complex.realTateLine k)).symm
  refine equivariantRelativeCochainComplexMap e.toLinearMap φ
    (fun U ↦ UnitaryGroup.sum (U, 1)) (fun _ _ ↦ by simp [trivial_lie_zero]) ?_ ?_ (fun _ _ ↦ rfl)
  · intro X hX
    simp [hφ, mem_unitaryLieAlgebra_iff, fromBlocks_conjTranspose, fromBlocks_neg,
      mem_unitaryLieAlgebra_iff.mp hX]
  · intro U X
    simp [hφ, star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply]

/-- Restriction evaluates a cochain on the zero-extended arguments, keeping its Tate value. -/
@[simp]
theorem borelRelativeRestrict_f_apply (k n : ℕ) (ω : (borelRelativeComplex (ι ⊕ κ) k).X n)
    (v : Fin n → Matrix ι ι ℂ) :
    TrivialLieModule.equiv ℝ (Matrix ι ι ℂ) (Complex.realTateLine k)
        (((borelRelativeRestrict ι κ k).f n ω).val v) =
      TrivialLieModule.equiv ℝ (Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (Complex.realTateLine k)
        (ω.val fun i ↦ fromBlocks (v i) 0 0 0) := by
  unfold borelRelativeRestrict
  dsimp only
  conv_lhs =>
    arg 2
    erw [equivariantRelativeCochainComplexMap_f_apply]
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact congrArg (fun w ↦ TrivialLieModule.equiv ℝ _ _ (ω.val w))
    (funext fun i ↦ fromBlocks₁₁NonUnitalStarAlgHom_apply (v i))

/-- Block restriction sends the normalized relative Borel cocycle to the cocycle for the
smaller matrix algebra. -/
@[simp]
theorem cyclesMap_borelRelativeRestrict_borelRelativeCocycle (k : ℕ) :
    cyclesMap (borelRelativeRestrict ι κ k) (2 * k + 1) (borelRelativeCocycle (ι ⊕ κ) k) =
      borelRelativeCocycle ι k := by
  apply (borelRelativeComplex ι k).moduleCat_iCycles_injective
  rw [moduleCat_iCycles_cyclesMap_apply, iCycles_borelRelativeCocycle, iCycles_borelRelativeCocycle]
  apply Subtype.ext
  apply AlternatingMap.ext
  intro v
  apply (TrivialLieModule.equiv ℝ (Matrix ι ι ℂ) (Complex.realTateLine k)).injective
  refine (borelRelativeRestrict_f_apply ι κ k _ _ v).trans ?_
  exact borelRelativeCochain_fromBlocks_zero ι κ k v

/-- The cohomology map induced by a trailing-identity block inclusion preserves the
relative Borel class. -/
@[simp]
theorem homologyMap_borelRelativeRestrict_borelRelativeClass (k : ℕ) :
    homologyMap (borelRelativeRestrict ι κ k) (2 * k + 1) (borelRelativeClass (ι ⊕ κ) k) =
      borelRelativeClass ι k := by
  simp only [borelRelativeClass_def, moduleCat_homologyMap_homologyπ,
    cyclesMap_borelRelativeRestrict_borelRelativeCocycle]

end TauCeti.BorelRegulator
