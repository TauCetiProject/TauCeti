/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.RingTheory.Valuation.Pair
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.ValuationPair

/-!
# Symmetric coset representatives over a valuation pair

For a valuation pair `R ⊆ A`, every square matrix over `A` becomes symmetric after right
multiplication by some `k ∈ GLₙ(R)`, so each left coset of `GLₙ(R)` in `GLₙ(A)` has a symmetric
representative. Inverse transpose permutes the left cosets and sends a symmetric matrix to its
inverse, so the inverses of symmetric representatives again visit each left coset exactly once.

## Main results

* `Subring.IsValuationPair.exists_isSymm_mul_map`: a symmetrizing right factor in `GLₙ(R)`.
* `Matrix.GeneralLinearGroup.bijective_coe_inv_of_isSymm`: the inverses of symmetric coset
  representatives biject onto the left cosets of `GLₙ(s)` for any subring `s`.
* `Subring.IsValuationPair.exists_isSymm_cosetRep_bijective_inv`: symmetric coset representatives
  exist, and their inverses biject onto the left cosets.

## Formalization source

The symmetric-representative argument follows `New.exists_isCommonCosetRep` in
[grh-lean, `New/Determinant/Exchange/MatchingPartners.lean`][source].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Exchange/MatchingPartners.lean
-/

public section

open Matrix

namespace Matrix.GeneralLinearGroup

variable {S n : Type*} [CommRing S] [Fintype n] [DecidableEq n]

/-- If every chosen representative of a left coset of `GLₙ(s)` in `GLₙ(S)` is symmetric, then the
inverses of the representatives visit each left coset exactly once. -/
theorem bijective_coe_inv_of_isSymm {s : Subring S}
    {r : GL n S ⧸ (map (n := n) s.subtype).range → GL n S} (hr : ∀ q, (r q : _ ⧸ _) = q)
    (hs : ∀ q, (r q : Matrix n n S).IsSymm) :
    Function.Bijective fun q ↦ (((r q)⁻¹ : GL n S) : GL n S ⧸ (map (n := n) s.subtype).range) := by
  -- inverse transpose permutes the left cosets of `GLₙ(s)`
  have heq (g h : GL n S) : (inverseTranspose g : GL n S ⧸ (map (n := n) s.subtype).range) =
      inverseTranspose h ↔ (g : GL n S ⧸ (map (n := n) s.subtype).range) = h := by
    simp only [QuotientGroup.eq, ← map_inv, ← map_mul, inverseTranspose_mem_range_map_subtype_iff]
  have hinv (q) : inverseTranspose (r q) = (r q)⁻¹ :=
    inv_eq_iff_eq_inv.mp (by rw [← map_inv, inverseTranspose_inv_eq_iff_isSymm.mpr (hs q)])
  refine ⟨fun p q hpq ↦ ?_, fun q ↦ ⟨inverseTranspose q.out, ?_⟩⟩
  · rw [← hr p, ← hr q, ← heq, hinv, hinv]
    exact hpq
  · have h := (heq (r _) (inverseTranspose q.out)).mpr (hr _)
    rwa [inverseTranspose_inverseTranspose, QuotientGroup.out_eq', hinv] at h

end Matrix.GeneralLinearGroup

namespace Subring.IsValuationPair

open Matrix.GeneralLinearGroup (transposeMulEquiv)

variable {A n : Type*} [CommRing A] {R : Subring A} [Fintype n] [DecidableEq n]

/-- Over a valuation pair `R ⊆ A`, right multiplication by some invertible matrix over `R` makes a
square matrix over `A` symmetric. -/
theorem exists_isSymm_mul_map (hR : R.IsValuationPair) (g : Matrix n n A) :
    ∃ k : GL n R, (g * (GeneralLinearGroup.map R.subtype k : Matrix n n A)).IsSymm := by
  obtain ⟨l, r, d, rfl⟩ := hR.exists_eq_mul_diagonal_mul g
  refine ⟨r⁻¹ * (transposeMulEquiv n l).unop, ?_⟩
  -- the product is `l * diagonal d * lᵀ`
  have h : (GeneralLinearGroup.map R.subtype (transposeMulEquiv n l).unop : Matrix n n A) =
      (GeneralLinearGroup.map R.subtype l : Matrix n n A)ᵀ := by
    ext i j
    simp
  simp only [map_mul, map_inv, Units.val_mul, h, Matrix.mul_assoc, Units.mul_inv_cancel_left]
  simp [Matrix.IsSymm, transpose_mul, Matrix.mul_assoc]

/-- Over a valuation pair `R ⊆ A`, the left cosets of `GLₙ(R)` in `GLₙ(A)` have symmetric
representatives, and the inverses of these representatives visit each left coset exactly once. -/
theorem exists_isSymm_cosetRep_bijective_inv (hR : R.IsValuationPair) :
    ∃ r : GL n A ⧸ (GeneralLinearGroup.map (n := n) R.subtype).range → GL n A,
      (∀ q, (r q : _ ⧸ _) = q) ∧ (∀ q, (r q : Matrix n n A).IsSymm) ∧
      Function.Bijective fun q ↦
        (((r q)⁻¹ : GL n A) : GL n A ⧸ (GeneralLinearGroup.map (n := n) R.subtype).range) := by
  have hex (q : GL n A ⧸ (GeneralLinearGroup.map (n := n) R.subtype).range) :
      ∃ g : GL n A, (g : _ ⧸ _) = q ∧ (g : Matrix n n A).IsSymm := by
    obtain ⟨k, hk⟩ := hR.exists_isSymm_mul_map (q.out : Matrix n n A)
    refine ⟨q.out * GeneralLinearGroup.map R.subtype k, ?_, by simpa using hk⟩
    rw [QuotientGroup.mk_mul_of_mem _ (MonoidHom.mem_range.mpr ⟨k, rfl⟩), QuotientGroup.out_eq']
  choose r hr hs using hex
  exact ⟨r, hr, hs, GeneralLinearGroup.bijective_coe_inv_of_isSymm hr hs⟩

end Subring.IsValuationPair
