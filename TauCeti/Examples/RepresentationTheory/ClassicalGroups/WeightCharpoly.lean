/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Sym.Card
import TauCeti.LinearAlgebra.SymmetricPower.Basis
import TauCeti.RepresentationTheory.ClassicalGroups.ExteriorPower
import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Charpoly

/-!
# Eigenvalues of representations of `GL 2 ℂ` at two elements

Checks of `TauCeti.IsRationalRep.charpoly_eq_finprod` and
`TauCeti.IsRationalRep.character_eq_finsum` at the shear `!![1, 1; 0, 1]`, which is not
diagonalizable, and at the swap `!![0, 1; 1, 0]`, whose eigenvalues are `1` and `-1`.
-/

public section

open Matrix Polynomial

namespace TauCeti.Examples

/-- The shear `!![1, 1; 0, 1]`. -/
noncomputable def unipotentGL : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp)

/-- The swap `!![0, 1; 1, 0]`. -/
noncomputable def exchangeGL : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)

/-- Both eigenvalues of the shear are `1`. -/
theorem charpoly_unipotentGL : (unipotentGL : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
    ∏ i, (X - C (((1 : Fin 2 → ℂˣ) i : ℂˣ) : ℂ)) := by
  simp [unipotentGL, GeneralLinearGroup.mkOfDetNeZero, charpoly_fin_two]
  ring

/-- The eigenvalues of the swap are `1` and `-1`. -/
theorem charpoly_exchangeGL : (exchangeGL : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
    ∏ i, (X - C (((![1, -1] : Fin 2 → ℂˣ) i : ℂˣ) : ℂ)) := by
  simp [exchangeGL, GeneralLinearGroup.mkOfDetNeZero, charpoly_fin_two, Fin.prod_univ_two]
  ring

/-- The symmetric square of `ℂ²` has dimension `3`. -/
theorem finrank_symmetricPower_two :
    Module.finrank ℂ (SymmetricPower ℂ (Fin 2) (Fin 2 → ℂ)) = 3 := by
  rw [Module.finrank_eq_card_basis ((Pi.basisFun ℂ (Fin 2)).symmetricPower 2),
    Sym.card_sym_eq_choose, Fintype.card_fin]
  norm_num

/-- The shear acts on `Sym² ℂ²` with characteristic polynomial `(X - 1) ^ 3`: it has the same
eigenvalues as the identity. -/
example : (symPowerRep ℂ 2 2 unipotentGL).charpoly = (X - 1) ^ 3 := by
  have h := (isPolynomialRep_symPowerRep 2 2).isRationalRep
  rw [h.charpoly_eq_finprod unipotentGL 1 charpoly_unipotentGL,
    ← h.charpoly_eq_finprod 1 1 (by simp [charpoly_one]), map_one, LinearMap.charpoly_one,
    finrank_symmetricPower_two]

/-- The trace of the shear on `Sym² ℂ²` is `3 = h₂(1, 1)`. -/
example : (symPowerRep ℂ 2 2).character unipotentGL = 3 := by
  have h := (isPolynomialRep_symPowerRep 2 2).isRationalRep
  rw [h.character_eq_finsum unipotentGL 1 charpoly_unipotentGL,
    ← h.character_eq_finsum 1 1 (by simp [charpoly_one]), Representation.char_one,
    finrank_symmetricPower_two]
  norm_num

/-- On `ℂ² ⊗ ℂ²`, the weights evaluated at the eigenvalues `1, -1` of the swap sum to
`0 = (trace swap) ^ 2`. -/
example : ∑ᶠ l : Fin 2 → ℤ, (Module.finrank ℂ (weightSpace (tensorPowerRep ℂ 2 2) l) : ℂ) *
    ((∏ i, (![1, -1] : Fin 2 → ℂˣ) i ^ l i : ℂˣ) : ℂ) = 0 := by
  rw [← (isPolynomialRep_tensorPowerRep 2 2).isRationalRep.character_eq_finsum exchangeGL _
    charpoly_exchangeGL, char_tensorPowerRep]
  simp [exchangeGL, GeneralLinearGroup.mkOfDetNeZero, trace_fin_two]

/-- On `Λ² ℂ²`, the weights evaluated at the eigenvalues `1, -1` of the swap sum to
`-1 = det swap`. -/
example : ∑ᶠ l : Fin 2 → ℤ, (Module.finrank ℂ (weightSpace (extPowerRep ℂ 2 2) l) : ℂ) *
    ((∏ i, (![1, -1] : Fin 2 → ℂˣ) i ^ l i : ℂˣ) : ℂ) = -1 := by
  rw [← (isPolynomialRep_extPowerRep 2 2).isRationalRep.character_eq_finsum exchangeGL _
    charpoly_exchangeGL, char_extPowerRep_self]
  simp [exchangeGL, GeneralLinearGroup.mkOfDetNeZero]

end TauCeti.Examples
