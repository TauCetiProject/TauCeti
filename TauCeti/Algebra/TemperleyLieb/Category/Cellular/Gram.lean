/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Algebra.BaseChange
public import TauCeti.Algebra.TemperleyLieb.Category.Cellular.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Algebra.Cellular.Semilinear

/-!
# Specialization of the Temperley–Lieb cell matrices

The half-diagrams index the same bases at every loop value. Changing coefficients
acts entrywise on the matrices of the action and of the bilinear cell form.
Thus one integral polynomial `gramPoly n k` computes the Gram determinant at every
specialization, even when some quantum integers vanish.

See D. Ridout and Y. Saint-Aubin, *Standard modules, induction and the structure of the
Temperley–Lieb algebra*, §§3–4, for the cell form and its determinants.
-/

public section

namespace TauCeti.TLAlg

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] {δ : R} {δ' : S} {n : ℕ}

/-- Changing coefficients preserves the cellular basis indexed by pairs of half-diagrams. -/
@[simp]
theorem mapRingHom_cellularBasis_basis (φ : R →+* S) (h : φ δ = δ')
    (i : Σ k : Fin (n + 1), HalfDiagram n k × HalfDiagram n k) :
    mapRingHom φ h n ((cellularBasis R δ n).basis i) = (cellularBasis S δ' n).basis i := by
  obtain ⟨k, s, t⟩ := i
  rw [cellularBasis_basis, cellularBasis_basis, mapRingHom_of_diagBasis]

/-- Coefficient change on a diagram algebra acts entrywise on each cell representation. -/
@[simp]
theorem cellRep_mapRingHom (φ : R →+* S) (h : φ δ = δ') (k : Fin (n + 1)) (a : TLAlg R δ n) :
    (cellularBasis S δ' n).cellRep k (mapRingHom φ h n a) =
      ((cellularBasis R δ n).cellRep k a).map φ :=
  (cellularBasis R δ n).cellRep_eq_map (cellularBasis S δ' n) φ (mapRingHom φ h n)
    (mapRingHom_smul φ h) (mapRingHom_cellularBasis_basis φ h) k a

/-- Coefficient change acts entrywise on the Gram matrix of half-diagrams. -/
theorem map_gramMatrix_cellularBasis (φ : R →+* S) (h : φ δ = δ') (k : Fin (n + 1)) :
    ((cellularBasis R δ n).gramMatrix k).map φ = (cellularBasis S δ' n).gramMatrix k :=
  ((cellularBasis R δ n).gramMatrix_eq_map (cellularBasis S δ' n) φ (mapRingHom φ h n)
    (mapRingHom_smul φ h) (mapRingHom_cellularBasis_basis φ h) k).symm

/-- The integral Gram determinant polynomial of the cell with `k` through strands. -/
noncomputable def gramPoly (n : ℕ) (k : Fin (n + 1)) : ℤ[X] :=
  ((cellularBasis ℤ[X] X n).gramMatrix k).det

/-- The universal Gram polynomial is the determinant at the indeterminate loop value. -/
theorem gramPoly_def (n : ℕ) (k : Fin (n + 1)) :
    gramPoly n k = ((cellularBasis ℤ[X] X n).gramMatrix k).det :=
  (rfl)

/-- Evaluating the universal determinant gives the Gram determinant over any coefficient
ring, without division by quantum integers. -/
@[simp]
theorem eval₂_gramPoly (δ : R) (k : Fin (n + 1)) :
    (gramPoly n k).eval₂ (Int.castRingHom R) δ = ((cellularBasis R δ n).gramMatrix k).det := by
  let φ := eval₂RingHom (Int.castRingHom R) δ
  have h : φ X = δ := by simp [φ]
  rw [gramPoly_def, ← coe_eval₂RingHom, RingHom.map_det, RingHom.mapMatrix_apply,
    map_gramMatrix_cellularBasis _ h]

end TauCeti.TLAlg
