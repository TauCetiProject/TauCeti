/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.WordLength
import TauCeti.Algebra.DirectSum.HomogeneousExtend

/-!
# Inverting the word-length operator

On the signed symmetric algebra over a rational algebra, divide by word length
on each positive length piece and kill constants. The direct sum makes this
operator defined on all polynomials. It preserves the input grading, which may
assign quite different degrees to generators of length one.
-/

public section

noncomputable section

namespace TauCeti.SignedSym

variable {R V ι : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
  [DecidableEq ι] [CommSemiring ι] [Module ι (Additive ℤˣ)] (G : InternalGrading R V ι)

/-- Division by word length, with value zero on constants. -/
def invLength : Module.End R (SignedSym G) :=
  DirectSum.homogeneousExtend (lengthPiece G)
    (fun n ↦ algebraMap ℚ R (n : ℚ)⁻¹ • (lengthPiece G n).subtype)

theorem invLength_of_mem {n : ℕ} {a : SignedSym G} (ha : a ∈ lengthPiece G n) :
    invLength G a = algebraMap ℚ R (n : ℚ)⁻¹ • a := by
  rw [invLength, DirectSum.homogeneousExtend_of_mem _ _ ha]
  rfl

@[simp] theorem invLength_algebraMap (r : R) :
    invLength G (algebraMap R _ r) = 0 := by
  rw [invLength_of_mem G (n := 0) (SetLike.algebraMap_mem_graded _ _)]
  simp

@[simp] theorem invLength_generator (x : V) :
    invLength G (generator G x) = generator G x := by
  rw [invLength_of_mem G (generator_mem_lengthPiece G x)]
  simp

theorem nsmul_invLength_of_mem {n : ℕ} (hn : n ≠ 0) {a : SignedSym G}
    (ha : a ∈ lengthPiece G n) : n • invLength G a = a := by
  rw [invLength_of_mem G ha, ← Nat.cast_smul_eq_nsmul R, smul_smul,
    ← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn),
    map_one, one_smul]

/-- Division by word length preserves each homogeneous piece for the original grading. -/
theorem isHomogeneous_invLength :
    LinearMap.IsHomogeneous (invLength G) (signedSymPiece G) (signedSymPiece G) 0 := by
  refine LinearMap.isHomogeneous_def.2 fun p a ha ↦ ?_
  rw [add_zero]
  suffices signedSymPiece G p ≤ (signedSymPiece G p).comap (invLength G) from this ha
  conv_lhs => rw [signedSymPiece_eq_span]
  refine Submodule.span_le.2 fun a ha ↦ ?_
  have h : a ∈ signedSymPiece G p := by
    rw [signedSymPiece_eq_span]
    exact Submodule.subset_span ha
  obtain ⟨n, d, x, _, _, rfl⟩ := ha
  rw [SetLike.mem_coe, Submodule.mem_comap]
  rw [invLength_of_mem G (word_mem_lengthPiece G x)]
  exact Submodule.smul_mem _ _ h

variable {W : Type*} [AddCommGroup W] [Module R W]

section
variable {κ : Type*} [DecidableEq κ] [CommSemiring κ] [Module κ (Additive ℤˣ)]
  (H : InternalGrading R W κ)

/-- Word-length preserving linear maps intertwine division, regardless of their
degree for the original grading. -/
theorem invLength_comm_of_mem_lengthPiece (f : SignedSym G →ₗ[R] SignedSym H)
    (hf : ∀ ⦃n a⦄, a ∈ lengthPiece G n → f a ∈ lengthPiece H n) (a : SignedSym G) :
    invLength H (f a) = f (invLength G a) := by
  induction a using DirectSum.Decomposition.inductionOn (lengthPiece G) with
  | zero => simp
  | homogeneous a =>
    rw [invLength_of_mem G a.property, invLength_of_mem H (hf a.property), map_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end

variable (H : InternalGrading R W ι)

/-- Changing generators by a graded linear map commutes with division. -/
theorem invLength_map (f : V →ₗ[R] W) (hf : LinearMap.IsHomogeneous f G.piece H.piece 0)
    (a : SignedSym G) :
    invLength H (map G H f hf a) = map G H f hf (invLength G a) := by
  refine invLength_comm_of_mem_lengthPiece G H (map G H f hf).toLinearMap (fun n x hx ↦ ?_) _
  simpa only [add_zero] using (isHomogeneous_map_length G H f hf).map_mem hx

end TauCeti.SignedSym
