/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.RingTheory.Valuation.Pair
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.ValuationPair

/-!
# Symmetric coset representatives over a valuation pair

For a valuation pair `R ⊆ A`, each left coset of `GLₙ(R)` in `GLₙ(A)` has a symmetric
representative. Inverting these representatives gives another indexing of the same left
cosets. This lets a coset sum use the same representatives for a right-multiplication formula
and its inverse, as in the section of a function on rectangular frames.

This is the symmetric-representative argument in `New.exists_isCommonCosetRep` in
[grh-lean, `New/Determinant/Exchange/MatchingPartners.lean`][source].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Exchange/MatchingPartners.lean
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace Subring.IsValuationPair

variable {A n : Type*} [CommRing A] {R : Subring A} [Fintype n] [DecidableEq n]

/-- Right multiplication by an invertible matrix over the smaller ring makes any square
matrix over the larger ring symmetric. -/
theorem exists_isSymm_mul_map (hR : R.IsValuationPair) (g : Matrix n n A) :
    ∃ k : GL n R, (g * (GeneralLinearGroup.map R.subtype k).val).IsSymm := by
  obtain ⟨l, r, d, hg⟩ := hR.exists_eq_mul_diagonal_mul g
  let lT := (transposeMulEquiv n l).unop
  refine ⟨r⁻¹ * lT, ?_⟩
  have hlT : (GeneralLinearGroup.map R.subtype lT).val =
      (GeneralLinearGroup.map R.subtype l).valᵀ := by
    ext i j
    simp [lT, Matrix.transpose_apply]
  -- Replace the right factor in `l * diagonal d * r` by the transpose of the left factor.
  have h : g * (GeneralLinearGroup.map R.subtype (r⁻¹ * lT)).val =
      (GeneralLinearGroup.map R.subtype l).val * diagonal d *
        (GeneralLinearGroup.map R.subtype l).valᵀ := by
    simp only [Units.val_mul, hg, map_mul, map_inv, ← Matrix.mul_assoc, hlT]
    rw [Matrix.mul_assoc (_ * _) ((GeneralLinearGroup.map R.subtype r).val),
      ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  rw [h, Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    diagonal_transpose, Matrix.mul_assoc]

/-- Representatives of the left cosets of `GLₙ(R)` in `GLₙ(A)` can be chosen symmetric so that
inverting them also visits every left coset exactly once. -/
theorem exists_symmetric_coset_representatives (hR : R.IsValuationPair) :
    let H := (GeneralLinearGroup.map (n := n) R.subtype).range
    ∃ r : (GL n A ⧸ H) → GL n A,
      (∀ q, (r q : GL n A ⧸ H) = q) ∧ (∀ q, (r q).val.IsSymm) ∧
      Function.Bijective (fun q ↦ (↑((r q)⁻¹ : GL n A) : GL n A ⧸ H)) := by
  classical
  intro H
  have hex (q : GL n A ⧸ H) : ∃ g : GL n A, (g : GL n A ⧸ H) = q ∧ g.val.IsSymm := by
    obtain ⟨k, hk⟩ := hR.exists_isSymm_mul_map q.out.val
    refine ⟨q.out * GeneralLinearGroup.map R.subtype k, ?_, ?_⟩
    · refine (QuotientGroup.eq.mpr ?_).trans (Quotient.out_eq' q)
      simpa [_root_.mul_inv_rev, mul_assoc] using H.inv_mem (show _ ∈ H from ⟨k, rfl⟩)
    · simpa only [Units.val_mul] using hk
  choose r hr hs using hex
  have hstable {g : GL n A} (hg : g ∈ H) : inverseTranspose g ∈ H := by
    obtain ⟨k, rfl⟩ := hg
    exact ⟨inverseTranspose k, GeneralLinearGroup.map_inverseTranspose R.subtype k⟩
  have heq (g h : GL n A) :
      (↑(inverseTranspose g) : GL n A ⧸ H) = ↑(inverseTranspose h) ↔ (g : GL n A ⧸ H) = h := by
    simp only [QuotientGroup.eq, ← map_inv, ← map_mul]
    exact ⟨fun h ↦ by simpa using hstable h, hstable⟩
  have hinv (q : GL n A ⧸ H) : inverseTranspose (r q) = (r q)⁻¹ := by
    apply inv_injective
    apply Units.ext
    simpa only [← map_inv, coe_inverseTranspose, inv_inv, Matrix.IsSymm] using hs q
  refine ⟨r, hr, hs, ⟨fun p q hpq ↦ ?_, fun q ↦ ?_⟩⟩
  · have h := (heq (r p) (r q)).mp (by simpa only [hinv] using hpq)
    simpa only [hr] using h
  · let p : GL n A ⧸ H := ↑(inverseTranspose q.out)
    refine ⟨p, ?_⟩
    have h := (heq (r p) (inverseTranspose q.out)).mpr (hr p)
    simpa only [hinv, inverseTranspose_inverseTranspose, Quotient.out_eq'] using h

end Subring.IsValuationPair
