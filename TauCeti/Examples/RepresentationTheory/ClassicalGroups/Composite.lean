/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Composite.Plethysm
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.SymmetricPower

/-!
# Characters of composites of representations of general linear groups

Checks of `TauCeti.RepresentationTheory.ClassicalGroups.Composite.Basic` and
`TauCeti.RepresentationTheory.ClassicalGroups.Composite.Plethysm`, for the composite of a
representation `ψ` of `GL N K` with the matrix form of a representation `ρ` of `GL n K` in a basis
of weight vectors of weights `a j`:

* for `ψ` standard, the character at `diag(t)` is the sum of the monomials `t ^ a j`;
* for `ψ` the determinant it is their product, which is also the character of the top exterior
  power of `ρ`;
* for `ψ` a symmetric square, `ρ` standard and `N = n = 2`, it is `h₂(t₁, t₂)`, which is `19` at
  `diag(2, 3)`, and for `ρ` trivial of dimension two it is `3`;
* for `ψ = Sym^d` and `ρ = Sym^m` it is the plethysm `h_d[h_m]`.
-/

public section

open Matrix Module MvPolynomial Representation TauCeti.SymmetricFunction
  TauCeti.PreLambdaStructure
open scoped TensorProduct

namespace TauCeti.Examples

variable {K : Type} [Field K] {n N : ℕ} {W : Type} [AddCommGroup W] [Module K W]
  {ρ : Representation K (GL (Fin n) K) W} {b : Basis (Fin N) K W} {a : Fin N → Fin n → ℤ}

/-- The composite of the standard representation has character `∑ j, t ^ a j`. -/
example (hb : ∀ j, b j ∈ weightSpace ρ (a j)) (t : Fin n → Kˣ) :
    character ((stdRep K N).comp (ρ.matrixHom b)) (GeneralLinearGroup.diagonal t) =
      ∑ j, ((∏ i, t i ^ a j i : Kˣ) : K) := by
  rw [character_comp_matrixHom_diagonal hb]
  simp [Matrix.trace]

/-- The composite of the determinant has character `∏ j, t ^ a j`. -/
example (hb : ∀ j, b j ∈ weightSpace ρ (a j)) (t : Fin n → Kˣ) :
    character ((detPowerRep K N 1).comp (ρ.matrixHom b)) (GeneralLinearGroup.diagonal t) =
      ∏ j, ((∏ i, t i ^ a j i : Kˣ) : K) := by
  rw [character_comp_matrixHom_diagonal hb, char_detPowerRep, zpow_one,
    GeneralLinearGroup.val_det_apply]
  simp

/-- The top exterior power has the same character, `∏ j, t ^ a j`. -/
example (hb : ∀ j, b j ∈ weightSpace ρ (a j)) (t : Fin n → Kˣ) :
    (ρ.exteriorPower N).character (GeneralLinearGroup.diagonal t) =
      ∏ j, ((∏ i, t i ^ a j i : Kˣ) : K) := by
  have := Module.Finite.of_basis b
  rw [char_iso (ρ.exteriorPowerEquivComp b N), character_comp_matrixHom_diagonal hb,
    char_extPowerRep_self]
  simp

/-- The symmetric square of the standard representation of `GL₂` has character `19` at
`diag(2, 3)`. -/
example : character ((symPowerRep ℚ 2 2).comp ((stdRep ℚ 2).matrixHom (Pi.basisFun ℚ (Fin 2))))
    (GeneralLinearGroup.diagonal ![Units.mk0 2 two_ne_zero, Units.mk0 3 three_ne_zero]) = 19 := by
  rw [character_comp_matrixHom_diagonal basisFun_mem_weightSpace_stdRep,
    char_symPowerRep_diagonal]
  simp [eval_hsymm_fin_two, Finset.sum_range_succ]
  norm_num

/-- The symmetric square of a trivial representation of dimension two has character `3`. -/
example (t : Fin n → ℚˣ) :
    character ((symPowerRep ℚ 2 2).comp
      ((trivial ℚ (GL (Fin n) ℚ) (Fin 2 → ℚ)).matrixHom (Pi.basisFun ℚ (Fin 2))))
      (GeneralLinearGroup.diagonal t) = 3 := by
  rw [character_comp_matrixHom_diagonal (a := fun _ _ ↦ 0) (fun j ↦ by
    simp [mem_weightSpace_iff, weightChar_apply, torusCharacter_def]), char_symPowerRep_diagonal]
  simp [eval_hsymm_fin_two]

/-- The character of `Sym^d (Sym^m Kⁿ)` is the plethysm `h_d[h_m]` in `n` variables. -/
example [CharZero K] (m d : ℕ) (b : Basis (Fin N) K (Sym[K]^m(Fin n → K))) (t : Fin n → Kˣ) :
    character ((symPowerRep K N d).comp ((symPowerRep K n m).matrixHom b))
      (GeneralLinearGroup.diagonal t) =
      aeval (fun i ↦ (t i : K)) (specialization ℤ n (plethysm ℤ (symmetricFunction (binomial ℤ))
        (DirectSum.of _ m (stableHsymm ℤ m)) (DirectSum.of _ d (stableHsymm ℤ d))) :
          MvPolynomial (Fin n) ℤ) := by
  refine character_comp_matrixHom_diagonal_eq_aeval_plethysm iSup_weightSpace_symPowerRep_eq_top b
    (fun t ↦ ?_) (fun t ↦ ?_) t
  all_goals
    rw [char_symPowerRep_diagonal, specialization_of, coe_stableSymmetricProj_stableHsymm,
      ← map_hsymm (Fin _) ℤ _ (Int.castRingHom K), eval_map, aeval_def, algebraMap_int_eq]

end TauCeti.Examples
