/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.ConnectionEnergy.Laplacian
public import TauCeti.Combinatorics.SimpleGraph.ConnectionEnergy.Vanishing
public import Mathlib.Data.Fin.VecNotation

/-!
# Regression examples: connection energies

On a single edge with one-dimensional fibres, link `1` and vertex values `2` and `3`, the
connection matrix is `H = !![2, 1; -1, 3]`. The connection energy is `(2 - 3) ^ 2 = 1` and the
opposite energy is `(2 + 3) ^ 2 = 25`, so the squared Frobenius norms of `H * Hᴴ - Hᴴ * H` and
`H ^ 2 - Hᴴ ^ 2` are `8` and `200`. In particular `H` is not normal and `H ^ 2` is not Hermitian.

On a graph without edges, every Hermitian field is both parallel and anti-parallel.
-/

public section

open Matrix SimpleGraph TauCeti
open scoped Matrix Matrix.Norms.Frobenius

namespace TauCeti.Examples.ConnectionEnergy

/-- The links `1` along `0 → 1` and `-1` along `1 → 0` on the edge of `K₂`. -/
abbrev edgeLink : Matrix (Fin 2) (Fin 2) (Matrix (Fin 1) (Fin 1) ℂ) := !![0, 1; -1, 0]

/-- The field with values `2` and `3` at the two ends of the edge. -/
abbrev edgeField : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ :=
  fun i ↦ of fun _ _ ↦ ![2, 3] i

/-- `edgeLink` is a family of links on `K₂`. -/
theorem isLinkFamily_edgeLink : (⊤ : SimpleGraph (Fin 2)).IsLinkFamily edgeLink where
  conjTranspose_eq_neg := by
    ext i j a b
    obtain rfl := Subsingleton.elim a b
    fin_cases i <;> fin_cases j <;> simp [edgeLink, conjTranspose_apply]
  mem_unitary i j h := by
    fin_cases i <;> fin_cases j <;> simp_all [edgeLink, Unitary.mem_iff]
  apply_eq_zero i j h := by
    fin_cases i <;> fin_cases j <;> simp_all [edgeLink]

/-- `edgeField` is a Hermitian field. -/
theorem isHermitian_edgeField (i : Fin 2) : (edgeField i).IsHermitian := by
  ext a b
  fin_cases i <;> simp [edgeField]

/-- The connection energy on the edge is `(2 - 3) ^ 2 = 1`. -/
theorem connectionEnergy_edge :
    (⊤ : SimpleGraph (Fin 2)).connectionEnergy edgeLink edgeField = 1 := by
  rw [isLinkFamily_edgeLink.connectionEnergy_eq_dotProduct_mulVec_lapMatrix
    isHermitian_edgeField]
  simp [mulVec, dotProduct, Fin.sum_univ_two, Matrix.ofNat_apply]
  norm_num

/-- The opposite energy on the edge is `(2 + 3) ^ 2 = 25`. -/
theorem oppositeEnergy_edge :
    (⊤ : SimpleGraph (Fin 2)).oppositeEnergy edgeLink edgeField = 25 := by
  rw [isLinkFamily_edgeLink.oppositeEnergy_eq_dotProduct_mulVec_signlessLapMatrix
    isHermitian_edgeField]
  simp [signlessLapMatrix_mulVec_apply, dotProduct, Fin.sum_univ_two, neighborFinset_eq_filter,
    Finset.sum_filter]
  norm_num

-- The two squared defects are `8 * 1` and `8 * 25`.
example :
    ‖connectionMatrix edgeField edgeLink * (connectionMatrix edgeField edgeLink)ᴴ -
      (connectionMatrix edgeField edgeLink)ᴴ * connectionMatrix edgeField edgeLink‖ ^ 2 = 8 := by
  rw [isLinkFamily_edgeLink
    |>.frobenius_norm_sq_connectionMatrix_mul_conjTranspose_sub_conjTranspose_mul
      isHermitian_edgeField, connectionEnergy_edge, mul_one]

example :
    ‖connectionMatrix edgeField edgeLink ^ 2 -
      (connectionMatrix edgeField edgeLink)ᴴ ^ 2‖ ^ 2 = 200 := by
  rw [isLinkFamily_edgeLink.frobenius_norm_sq_connectionMatrix_sq_sub_conjTranspose_sq
    isHermitian_edgeField, oppositeEnergy_edge]
  norm_num

-- Neither criterion holds on the edge.
example : ¬IsStarNormal (connectionMatrix edgeField edgeLink) := by
  rw [isLinkFamily_edgeLink.isStarNormal_connectionMatrix_iff_connectionEnergy_eq_zero
    isHermitian_edgeField, connectionEnergy_edge]
  exact one_ne_zero

example : ¬(connectionMatrix edgeField edgeLink ^ 2).IsHermitian := by
  rw [isLinkFamily_edgeLink.isHermitian_connectionMatrix_sq_iff_oppositeEnergy_eq_zero
    isHermitian_edgeField, oppositeEnergy_edge]
  norm_num

-- On a graph without edges, every Hermitian field satisfies both criteria.
example {V n : Type*} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
    {A : Matrix V V (Matrix n n ℂ)} (hA : (⊥ : SimpleGraph V).IsLinkFamily A)
    {D : V → Matrix n n ℂ} (hD : ∀ i, (D i).IsHermitian) :
    IsStarNormal (connectionMatrix D A) ∧ (connectionMatrix D A ^ 2).IsHermitian := by
  simp [hA.isStarNormal_connectionMatrix_iff hD, hA.isHermitian_connectionMatrix_sq_iff hD]

end TauCeti.Examples.ConnectionEnergy
