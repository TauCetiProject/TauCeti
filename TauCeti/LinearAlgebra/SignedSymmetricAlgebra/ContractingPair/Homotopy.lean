/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.Homology.Equiv
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.EndDerivation
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.InverseLength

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
  {ι : Type*} [DecidableEq ι] [CommSemiring ι] [Module ι (Additive ℤˣ)]
  {G : InternalGrading R V ι} {k j : ι}
  (d : Module.End R V) (hd : LinearMap.IsHomogeneous d G.piece G.piece k)

local notation "D" => endDerivation d hd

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
  invLength_comm_of_mem_lengthPiece G G D (fun _ _ ↦ endDerivation_mem_lengthPiece d hd) a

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

variable (hj : (-1 : ℤˣ) ^ j = -1)
  (h : ∀ x, d (s x) + s (d x) = x)

include hj h

/-- The normalized anticommutator is the identity minus the projection to constants. -/
theorem endDerivation_radialHomotopy_add_radialHomotopy_endDerivation (a : SignedSym G) :
    D (H a) + H (D a) = a - algebraMap R _ (augmentation G a) := by
  induction a using DirectSum.Decomposition.inductionOn (lengthPiece G) with
  | zero => simp
  | @homogeneous n a =>
    by_cases hn : n = 0
    · subst n
      rw [← algebraMap_augmentation_of_mem_lengthPiece_zero G a.property]
      simp
    · rw [radialHomotopy_apply, radialHomotopy_apply, ← invLength_endDerivation, ← map_add,
        endDerivation_endDerivation_add_of_mem_lengthPiece d hd s hs hj h a.property,
        map_nsmul, nsmul_invLength_of_mem G hn a.property,
        augmentation_eq_zero_of_mem_lengthPiece G hn a.property, map_zero, sub_zero]
  | add x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm, hx, hy]
    abel

/-- Contraction of the free algebra onto its coefficients. The homotopy on the
generators need not be square-zero. -/
def radialContraction : LinearContraction D (0 : Module.End R R) where
  incl := Algebra.linearMap R _
  proj := (augmentation G).toLinearMap
  homotopy := H
  dM_comp_incl := by
    apply LinearMap.ext
    intro r
    simp
  proj_comp_dM := by ext; simp
  proj_comp_incl := by ext; simp
  dM_comp_homotopy_add_homotopy_comp_dM := by
    apply LinearMap.ext
    exact endDerivation_radialHomotopy_add_radialHomotopy_endDerivation d hd s hs hj h

/-- If the reverse map squares to zero on generators, the normalized contraction is special. -/
def radialSpecialContraction (hsq : ∀ x, s (s x) = 0) :
    LinearSpecialContraction D (0 : Module.End R R) where
  toLinearContraction := radialContraction d hd s hs hj h
  homotopy_comp_incl := LinearMap.ext (radialHomotopy_algebraMap s hs)
  proj_comp_homotopy := by
    apply LinearMap.ext
    intro a
    exact show augmentation G (H a) = 0 by
      rw [radialHomotopy_apply, invLength_endDerivation, augmentation_endDerivation]
  homotopy_comp_homotopy := LinearMap.ext (radialHomotopy_sq_eq_zero s hs hj hsq)

@[simp] theorem radialContraction_incl :
    (radialContraction d hd s hs hj h).incl = Algebra.linearMap R (SignedSym G) := (rfl)

@[simp] theorem radialContraction_proj :
    (radialContraction d hd s hs hj h).proj = (augmentation G).toLinearMap := (rfl)

@[simp] theorem radialContraction_homotopy :
    (radialContraction d hd s hs hj h).homotopy = H := (rfl)

theorem radialSpecialContraction_toLinearContraction (hsq : ∀ x, s (s x) = 0) :
    (radialSpecialContraction d hd s hs hj h hsq).toLinearContraction =
      radialContraction d hd s hs hj h := (rfl)

@[simp] theorem radialSpecialContraction_incl (hsq : ∀ x, s (s x) = 0) :
    (radialSpecialContraction d hd s hs hj h hsq).incl = Algebra.linearMap R (SignedSym G) := (rfl)

@[simp] theorem radialSpecialContraction_proj (hsq : ∀ x, s (s x) = 0) :
    (radialSpecialContraction d hd s hs hj h hsq).proj = (augmentation G).toLinearMap := (rfl)

@[simp] theorem radialSpecialContraction_homotopy (hsq : ∀ x, s (s x) = 0) :
    (radialSpecialContraction d hd s hs hj h hsq).homotopy = H := (rfl)

include hs in
/-- A cycle of arbitrary mixed degree is a boundary exactly when its constant term is zero. -/
theorem exists_preimage_iff_of_cycle {a : SignedSym G} (ha : D a = 0) :
    (∃ b, D b = a) ↔ augmentation G a = 0 := by
  constructor
  · rintro ⟨b, rfl⟩
    exact augmentation_endDerivation d hd b
  · exact fun h₀ ↦ (radialContraction d hd s hs hj h).exists_dM_eq_of_proj_eq_dN ha
      (y := 0) h₀

/-- The radial homotopy gives an explicit primitive of every nonzero-degree cycle. -/
theorem endDerivation_radialHomotopy_of_cycle {p : ι} (hp : p ≠ 0) {a : SignedSym G}
    (ha : a ∈ signedSymPiece G p) (hda : D a = 0) : D (H a) = a := by
  simpa only [hda, map_zero, add_zero, augmentation_eq_zero_of_mem_signedSymPiece hp ha,
    sub_zero] using
    endDerivation_radialHomotopy_add_radialHomotopy_endDerivation d hd s hs hj h a

end TauCeti.SignedSym
