/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.ContractingPair.Derivation
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.ContractingPair.Normalization

/-!
# Contracting pairs in the signed symmetric algebra

A contraction on generators extends to a contraction onto the coefficients.
Normalization divides a polynomial of pure word length by that length,
regardless of its degree in the original grading. The resulting operator is
linear over the coefficient ring and preserves the polynomial algebra.

## References

* G. Barnich, F. Brandt and M. Henneaux, *Local BRST cohomology in gauge
  theories*, appendix 2.B on contractible pairs and §5.2, arXiv:hep-th/0002245.
  We treat polynomial generators using the derivations and word-length grading
  of `TauCeti.SignedSym`.
-/

public section

noncomputable section

namespace TauCeti.SignedSym

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {G : InternalGrading R V ℤ} {k j : ℤ}
  (d : Module.End R V) (hd : LinearMap.IsHomogeneous d G.piece G.piece k)

local notation "D" => endDerivation d hd

/-- The augmentation vanishes on nonzero degrees, including sums of different lengths. -/
theorem augmentation_eq_zero_of_mem_signedSymPiece {p : ℤ} (hp : p ≠ 0)
    {a : SignedSym G} (ha : a ∈ signedSymPiece G p) : augmentation G a = 0 := by
  refine homogeneous_induction G (P := fun p a ↦ p ≠ 0 → augmentation G a = 0)
    (by simp) (by simp) ?_ (by simp) ?_ ?_ ha hp
  · intro p q a b ha hb h
    rw [map_mul]
    by_cases h' : p = 0
    · subst p
      rw [hb (by simpa using h), mul_zero]
    · rw [ha h', zero_mul]
  · intro p a b ha hb hp
    rw [map_add, ha hp, hb hp, zero_add]
  · intro p r a ha hp
    rw [map_smul, ha hp, smul_zero]

@[simp] theorem augmentation_endDerivation (a : SignedSym G) :
    augmentation G (D a) = 0 := by
  induction a using DirectSum.Decomposition.inductionOn (lengthPiece G) with
  | zero => simp
  | @homogeneous n a =>
    by_cases hn : n = 0
    · subst n
      rw [← algebraMap_augmentation_of_mem_lengthPiece_zero G a.property,
        endDerivation_algebraMap, map_zero]
    · exact augmentation_eq_zero_of_mem_lengthPiece G hn
        (endDerivation_mem_lengthPiece d hd a.property)
  | add x y hx hy => rw [map_add, map_add, hx, hy, zero_add]

variable [Algebra ℚ R]

theorem invLength_endDerivation (a : SignedSym G) :
    invLength G (D a) = D (invLength G a) :=
  invLength_apply G G D (fun _ _ ↦ endDerivation_mem_lengthPiece d hd) a

variable (s : Module.End R V) (hs : LinearMap.IsHomogeneous s G.piece G.piece j)

/-- Extend the operator on generators and divide by word length. -/
def radialHomotopy : Module.End R (SignedSym G) :=
  invLength G ∘ₗ endDerivation s hs

local notation "H" => radialHomotopy s hs

theorem radialHomotopy_apply (a : SignedSym G) :
    H a = invLength G (endDerivation s hs a) :=
  (rfl)

@[simp] theorem radialHomotopy_algebraMap (r : R) : H (algebraMap R _ r) = 0 := by
  simp [radialHomotopy_apply]

@[simp] theorem radialHomotopy_generator (x : V) : H (generator G x) = generator G (s x) := by
  simp [radialHomotopy_apply]

theorem radialHomotopy_of_mem {n : ℕ} {a : SignedSym G} (ha : a ∈ lengthPiece G n) :
    H a = algebraMap ℚ R (n : ℚ)⁻¹ • endDerivation s hs a :=
  invLength_of_mem G (endDerivation_mem_lengthPiece s hs ha)

theorem isHomogeneous_radialHomotopy :
    LinearMap.IsHomogeneous H (signedSymPiece G) (signedSymPiece G) j := by
  refine LinearMap.isHomogeneous_def.2 fun p a ha ↦ ?_
  rw [radialHomotopy_apply]
  simpa only [add_zero] using (isHomogeneous_invLength G).map_mem
    ((isHomogeneous_endDerivation s hs).map_mem ha)

theorem radialHomotopy_sq_eq_zero (hj : (-1 : ℤˣ) ^ j = -1)
    (hsq : ∀ x, s (s x) = 0) (a : SignedSym G) : H (H a) = 0 := by
  rw [radialHomotopy_apply, radialHomotopy_apply, ← invLength_endDerivation,
    endDerivation_sq_eq_zero _ _ hj hsq, map_zero, map_zero]

variable (hk : (-1 : ℤˣ) ^ k = -1) (hj : (-1 : ℤˣ) ^ j = -1)
  (h : ∀ x, d (s x) + s (d x) = x)

include hk hj h

/-- The normalized anticommutator is the identity minus the projection to constants. -/
theorem radialHomotopy_identity (a : SignedSym G) :
    D (H a) + H (D a) = a - algebraMap R _ (augmentation G a) := by
  induction a using DirectSum.Decomposition.inductionOn (lengthPiece G) with
  | zero => simp
  | @homogeneous n a =>
    by_cases hn : n = 0
    · subst n
      rw [← algebraMap_augmentation_of_mem_lengthPiece_zero G a.property]
      simp
    · rw [radialHomotopy_apply, radialHomotopy_apply, ← invLength_endDerivation, ← map_add,
        anticommutator_of_mem_lengthPiece d hd s hs hk hj h a.property, map_nsmul,
        nsmul_invLength_of_mem G hn a.property, augmentation_eq_zero_of_mem_lengthPiece G hn
          a.property, map_zero, sub_zero]
  | add x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm, hx, hy]
    abel

include hs in
/-- A cycle of arbitrary mixed degree is a boundary exactly when its constant term is zero. -/
theorem exists_preimage_iff_of_cycle {a : SignedSym G} (ha : D a = 0) :
    (∃ b, D b = a) ↔ augmentation G a = 0 := by
  constructor
  · rintro ⟨b, rfl⟩
    exact augmentation_endDerivation d hd b
  · intro h0
    exact ⟨H a, by simpa only [ha, map_zero, add_zero, h0, sub_zero] using
      radialHomotopy_identity d hd s hs hk hj h a⟩

/-- Every nonzero-degree cycle has an explicit homogeneous primitive. -/
theorem radialHomotopy_of_cycle {p : ℤ} (hp : p ≠ 0) {a : SignedSym G}
    (ha : a ∈ signedSymPiece G p) (hda : D a = 0) :
    H a ∈ signedSymPiece G (p + j) ∧ D (H a) = a := by
  refine ⟨(isHomogeneous_radialHomotopy s hs).map_mem ha, ?_⟩
  simpa only [hda, map_zero, add_zero, augmentation_eq_zero_of_mem_signedSymPiece hp ha,
    sub_zero] using radialHomotopy_identity d hd s hs hk hj h a

end TauCeti.SignedSym
