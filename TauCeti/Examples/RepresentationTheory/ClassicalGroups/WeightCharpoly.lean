/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Charpoly

/-!
# Eigenvalues of representations of `GL 2 ℂ` at two elements

Checks of `TauCeti.IsRationalRep.charpoly_eq_finprod` and
`TauCeti.IsRationalRep.character_eq_finsum` at the shear `!![1, 1; 0, 1]`, which is not
diagonalizable, and at the swap `!![0, 1; 1, 0]`, whose eigenvalues are `1` and `-1`.
-/

open Matrix Polynomial

namespace TauCeti.Examples

/-- Both eigenvalues of the shear are `1`. It acts on `Sym² ℂ²` with characteristic polynomial
`(X - 1) ^ 3`, as the identity does, and its trace there is `3 = h₂(1, 1)`. -/
example :
    let g : GL (Fin 2) ℂ := GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp)
    (symPowerRep ℂ 2 2 g).charpoly = (X - 1) ^ 3 ∧ (symPowerRep ℂ 2 2).character g = 3 := by
  intro g
  have hg : (g : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
      ∏ i, (X - C (((1 : Fin 2 → ℂˣ) i : ℂˣ) : ℂ)) := by
    simp [g, GeneralLinearGroup.mkOfDetNeZero, charpoly_fin_two]
    ring
  have h := (isPolynomialRep_symPowerRep 2 2).isRationalRep
  have hdim : Module.finrank ℂ (SymmetricPower ℂ (Fin 2) (Fin 2 → ℂ)) = 3 := by
    rw [SymmetricPower.finrank_eq, Module.finrank_fin_fun, Nat.multichoose_two]
  constructor
  · rw [h.charpoly_eq_finprod g 1 hg, ← h.charpoly_eq_finprod 1 1 (by simp [charpoly_one]),
      map_one, LinearMap.charpoly_one, hdim]
  · rw [h.character_eq_finsum g 1 hg, ← h.character_eq_finsum 1 1 (by simp [charpoly_one]),
      Representation.char_one, hdim]
    norm_num

/-- The eigenvalues of the swap are `1` and `-1`. The weights evaluated at them sum to
`0 = (trace swap) ^ 2` on `ℂ² ⊗ ℂ²`, and to `-1 = det swap` on `Λ² ℂ²`. -/
example :
    ∑ᶠ l : Fin 2 → ℤ, (Module.finrank ℂ (weightSpace (tensorPowerRep ℂ 2 2) l) : ℂ) *
        ((∏ i, (![1, -1] : Fin 2 → ℂˣ) i ^ l i : ℂˣ) : ℂ) = 0 ∧
      ∑ᶠ l : Fin 2 → ℤ, (Module.finrank ℂ (weightSpace (extPowerRep ℂ 2 2) l) : ℂ) *
        ((∏ i, (![1, -1] : Fin 2 → ℂˣ) i ^ l i : ℂˣ) : ℂ) = -1 := by
  let g : GL (Fin 2) ℂ := GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)
  have hg : (g : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
      ∏ i, (X - C (((![1, -1] : Fin 2 → ℂˣ) i : ℂˣ) : ℂ)) := by
    simp [g, GeneralLinearGroup.mkOfDetNeZero, charpoly_fin_two, Fin.prod_univ_two]
    ring
  constructor
  · rw [← (isPolynomialRep_tensorPowerRep 2 2).isRationalRep.character_eq_finsum g _ hg,
      char_tensorPowerRep]
    simp [g, GeneralLinearGroup.mkOfDetNeZero, trace_fin_two]
  · rw [← (isPolynomialRep_extPowerRep 2 2).isRationalRep.character_eq_finsum g _ hg,
      char_extPowerRep_self]
    simp [g, GeneralLinearGroup.mkOfDetNeZero]

end TauCeti.Examples
