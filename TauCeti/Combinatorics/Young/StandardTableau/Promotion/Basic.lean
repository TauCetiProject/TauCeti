/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.LinearExtension.Promotion.Basic
public import TauCeti.Combinatorics.Young.CellPoset

/-!
# Promotion and evacuation of standard tableaux

A standard Young tableau of shape `μ` is a linear extension of the poset of cells of `μ`: it lists
the cells by increasing label (`TauCeti.StandardYoungTableau.linearExtensionEquiv`). This file
carries Schützenberger's promotion `∂`, evacuation `ε` and dual evacuation `ε*` of linear extensions
over to standard tableaux of shape `μ`, as permutations of the set of these tableaux.

Schützenberger's theorem holds for them: for a shape with `n` cells, `ε` and `ε*` are involutions,
`∂ⁿ = ε* ∘ ε` and `∂ ∘ ε ∘ ∂ = ε`.

The definition treats rows and columns alike: the three operators commute with the transposition of
tableaux, which exchanges the shapes `μ` and `μᵗ`.

## Main definitions

* `YoungDiagram.promotion μ`, `YoungDiagram.evacuation μ`, `YoungDiagram.dualEvacuation μ`: the
  operators `∂`, `ε` and `ε*` on the standard tableaux of shape `μ`.

## Main results

* `YoungDiagram.evacuation_mul_self`, `YoungDiagram.dualEvacuation_mul_self`,
  `YoungDiagram.promotion_pow_card_eq_dualEvacuation_mul_evacuation`,
  `YoungDiagram.promotion_mul_evacuation_mul_promotion`: Schützenberger's theorem.
* `TauCeti.StandardYoungTableau.transpose_promotion`,
  `TauCeti.StandardYoungTableau.transpose_evacuation`,
  `TauCeti.StandardYoungTableau.transpose_dualEvacuation`: the three operators commute with
  transposition.

## References

* M.-P. Schützenberger, *Promotion des morphismes d'ensembles ordonnés*, Discrete Math. 2 (1972),
  73–94.
* R. P. Stanley, *Promotion and evacuation*, Electron. J. Combin. 16(2) (2009), #R9, p. 3 (standard
  tableaux as linear extensions) and Theorem 2.1.
-/

public section

namespace YoungDiagram

open Equiv TauCeti TauCeti.StandardYoungTableau

variable (μ : YoungDiagram)

/-- Promotion `∂` of standard tableaux of shape `μ`: promotion of linear extensions of the poset of
cells of `μ`. -/
noncomputable def promotion : Perm (StandardYoungTableau μ) :=
  linearExtensionEquiv.symm.permCongrHom (LinExt.promotion ↥μ.cells μ.card)

/-- Evacuation `ε` of standard tableaux of shape `μ`: evacuation of linear extensions of the poset
of cells of `μ`. -/
noncomputable def evacuation : Perm (StandardYoungTableau μ) :=
  linearExtensionEquiv.symm.permCongrHom (LinExt.evacuation ↥μ.cells μ.card)

/-- Dual evacuation `ε*` of standard tableaux of shape `μ`: dual evacuation of linear extensions of
the poset of cells of `μ`. -/
noncomputable def dualEvacuation : Perm (StandardYoungTableau μ) :=
  linearExtensionEquiv.symm.permCongrHom (LinExt.dualEvacuation ↥μ.cells μ.card)

theorem promotion_def : promotion μ =
    linearExtensionEquiv.symm.permCongrHom (LinExt.promotion ↥μ.cells μ.card) := (rfl)

theorem evacuation_def : evacuation μ =
    linearExtensionEquiv.symm.permCongrHom (LinExt.evacuation ↥μ.cells μ.card) := (rfl)

theorem dualEvacuation_def : dualEvacuation μ =
    linearExtensionEquiv.symm.permCongrHom (LinExt.dualEvacuation ↥μ.cells μ.card) := (rfl)

/-- **Schützenberger's theorem** for tableaux: evacuation is an involution. -/
@[simp]
theorem evacuation_mul_self : evacuation μ * evacuation μ = 1 := by
  rw [evacuation, ← map_mul, LinExt.evacuation_mul_self, map_one]

/-- **Schützenberger's theorem** for tableaux: dual evacuation is an involution. -/
@[simp]
theorem dualEvacuation_mul_self : dualEvacuation μ * dualEvacuation μ = 1 := by
  rw [dualEvacuation, ← map_mul, LinExt.dualEvacuation_mul_self, map_one]

@[simp]
theorem evacuation_inv : (evacuation μ)⁻¹ = evacuation μ :=
  inv_eq_of_mul_eq_one_left (evacuation_mul_self μ)

@[simp]
theorem dualEvacuation_inv : (dualEvacuation μ)⁻¹ = dualEvacuation μ :=
  inv_eq_of_mul_eq_one_left (dualEvacuation_mul_self μ)

@[simp]
theorem evacuation_symm : (evacuation μ).symm = evacuation μ := by
  rw [← Perm.inv_def, evacuation_inv]

@[simp]
theorem dualEvacuation_symm : (dualEvacuation μ).symm = dualEvacuation μ := by
  rw [← Perm.inv_def, dualEvacuation_inv]

/-- **Schützenberger's theorem** for tableaux: if `μ` has `n` cells, then `∂ⁿ = ε* ∘ ε`, where
evacuation is applied first. -/
theorem promotion_pow_card_eq_dualEvacuation_mul_evacuation :
    promotion μ ^ μ.card = dualEvacuation μ * evacuation μ := by
  rw [promotion, dualEvacuation, evacuation, ← map_pow, ← map_mul,
    LinExt.promotion_pow_eq_dualEvacuation_mul_evacuation]

/-- **Schützenberger's theorem** for tableaux: `∂ ∘ ε ∘ ∂ = ε`. -/
theorem promotion_mul_evacuation_mul_promotion :
    promotion μ * evacuation μ * promotion μ = evacuation μ := by
  rw [promotion, evacuation, ← map_mul, ← map_mul, LinExt.promotion_mul_evacuation_mul_promotion]

/-- The dual form of `YoungDiagram.promotion_mul_evacuation_mul_promotion`:
`∂ ∘ ε* ∘ ∂ = ε*`. -/
theorem promotion_mul_dualEvacuation_mul_promotion :
    promotion μ * dualEvacuation μ * promotion μ = dualEvacuation μ := by
  rw [promotion, dualEvacuation, ← map_mul, ← map_mul,
    LinExt.promotion_mul_dualEvacuation_mul_promotion]

end YoungDiagram

namespace TauCeti.StandardYoungTableau

variable {μ : YoungDiagram} (T : StandardYoungTableau μ)

/-- The linear extension of the promotion of a tableau is the promotion of its linear extension. -/
@[simp]
theorem linearExtensionEquiv_promotion :
    linearExtensionEquiv (μ.promotion T) = LinExt.promotion _ _ (linearExtensionEquiv T) := by
  simp [YoungDiagram.promotion_def]

/-- The linear extension of the inverse promotion of a tableau is the inverse promotion of its
linear extension. -/
@[simp]
theorem linearExtensionEquiv_promotion_symm :
    linearExtensionEquiv (μ.promotion.symm T) =
      (LinExt.promotion _ _).symm (linearExtensionEquiv T) := by
  rw [Equiv.eq_symm_apply, ← linearExtensionEquiv_promotion, Equiv.apply_symm_apply]

/-- The linear extension of the evacuation of a tableau is the evacuation of its linear
extension. -/
@[simp]
theorem linearExtensionEquiv_evacuation :
    linearExtensionEquiv (μ.evacuation T) = LinExt.evacuation _ _ (linearExtensionEquiv T) := by
  simp [YoungDiagram.evacuation_def]

/-- The linear extension of the dual evacuation of a tableau is the dual evacuation of its linear
extension. -/
@[simp]
theorem linearExtensionEquiv_dualEvacuation :
    linearExtensionEquiv (μ.dualEvacuation T) =
      LinExt.dualEvacuation _ _ (linearExtensionEquiv T) := by
  simp [YoungDiagram.dualEvacuation_def]

@[simp]
theorem evacuation_evacuation : μ.evacuation (μ.evacuation T) = T :=
  congr($(μ.evacuation_mul_self) T)

@[simp]
theorem dualEvacuation_dualEvacuation : μ.dualEvacuation (μ.dualEvacuation T) = T :=
  congr($(μ.dualEvacuation_mul_self) T)

@[simp]
theorem promotion_evacuation_promotion :
    μ.promotion (μ.evacuation (μ.promotion T)) = μ.evacuation T :=
  congr($(μ.promotion_mul_evacuation_mul_promotion) T)

@[simp]
theorem promotion_dualEvacuation_promotion :
    μ.promotion (μ.dualEvacuation (μ.promotion T)) = μ.dualEvacuation T :=
  congr($(μ.promotion_mul_dualEvacuation_mul_promotion) T)

/-! ### Transposition -/

/-- Transposition of standard tableaux commutes with promotion. -/
@[simp]
theorem transpose_promotion :
    (μ.promotion T).transpose = μ.transpose.promotion T.transpose :=
  linearExtensionEquiv.injective <| by simp

/-- Transposition of standard tableaux commutes with the inverse of promotion. -/
@[simp]
theorem transpose_promotion_symm :
    (μ.promotion.symm T).transpose = μ.transpose.promotion.symm T.transpose :=
  linearExtensionEquiv.injective <| by simp

/-- Transposition of standard tableaux commutes with evacuation. -/
@[simp]
theorem transpose_evacuation :
    (μ.evacuation T).transpose = μ.transpose.evacuation T.transpose :=
  linearExtensionEquiv.injective <| by simp

/-- Transposition of standard tableaux commutes with dual evacuation. -/
@[simp]
theorem transpose_dualEvacuation :
    (μ.dualEvacuation T).transpose = μ.transpose.dualEvacuation T.transpose :=
  linearExtensionEquiv.injective <| by simp

end TauCeti.StandardYoungTableau
