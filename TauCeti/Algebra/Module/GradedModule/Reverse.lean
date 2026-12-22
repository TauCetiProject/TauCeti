/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import TauCeti.Algebra.Module.GradedModule.Shift
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.Algebra.Module.GradedModule.BaseChange

/-!
# Reversing internal degrees

Degree reversal replaces the degree-`p` piece by the degree-`-p` piece, keeping the
underlying module and its maps. It reverses shifts and degrees of homogeneous maps,
commutes with the unsigned tensor product and scalar extension, and is involutive.
This allows comparison of opposite grading conventions for Frobenius algebras.

The construction uses `InternalGrading.coarsen` along negation, which is bijective:
no homogeneous summands are merged.
-/

public section

namespace TauCeti.InternalGrading

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Reverse the integer degrees of an internal grading. -/
noncomputable def reverse (G : InternalGrading R M ℤ) : InternalGrading R M ℤ :=
  G.coarsen (fun p ↦ -p)

/-- The degree-`p` piece after reversal is the original degree-`-p` piece. -/
@[simp] theorem reverse_piece (G : InternalGrading R M ℤ) (p : ℤ) :
    G.reverse.piece p = G.piece (-p) := by
  simpa only [reverse, coarsen_piece, neg_neg] using
    coarsenGrading_apply_of_injective G.piece neg_injective (-p)

/-- Degree reversal is involutive. -/
@[simp] theorem reverse_reverse (G : InternalGrading R M ℤ) : G.reverse.reverse = G := by
  ext p
  simp

/-- Reversal changes the sign of an internal shift. -/
@[simp] theorem reverse_shift (G : InternalGrading R M ℤ) (c : ℤ) :
    (G.shift c).reverse = G.reverse.shift (-c) := by
  ext p
  simp [add_comm]

/-- Reversal commutes with transport along a linear equivalence. -/
@[simp] theorem reverse_map {N : Type*} [AddCommMonoid N] [Module R N]
    (G : InternalGrading R M ℤ) (e : M ≃ₗ[R] N) :
    (G.map e).reverse = G.reverse.map e := by
  ext p
  simp

/-- Scalar extension commutes with degree reversal, without flatness assumptions. -/
@[simp] theorem reverse_baseChange {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M]
    (G : InternalGrading R M ℤ) (S : Type*) [CommSemiring S] [Algebra R S] :
    (G.baseChange S).reverse = G.reverse.baseChange S := by
  ext p
  simp

/-- Reversing both factors reverses their total tensor degree. The tensor symmetry is unsigned. -/
@[simp] theorem reverse_tensorProduct {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (G : InternalGrading R M ℤ) (H : InternalGrading R N ℤ) :
    (G.tensorProduct H).reverse = G.reverse.tensorProduct H.reverse := by
  apply InternalGrading.ext
  intro p
  apply le_antisymm
  · rw [reverse_piece]
    refine G.tensorProduct_piece_le_of_add_eq H (fun i j hij x hx y hy ↦ ?_)
    have hdeg : -i + -j = p := by omega
    rw [← hdeg]
    exact G.reverse.tmul_mem_tensorProduct H.reverse (by simpa using hx) (by simpa using hy)
  · refine G.reverse.tensorProduct_piece_le_of_add_eq H.reverse
      (fun i j hij x hx y hy ↦ ?_)
    rw [reverse_piece]
    have hdeg : -i + -j = -p := by omega
    rw [← hdeg]
    exact G.tmul_mem_tensorProduct H (by simpa using hx) (by simpa using hy)

/-- A module concentrated in degree zero is fixed by degree reversal. -/
@[simp] theorem reverse_ofDecomposition_trivialGrading :
    (ofDecomposition (trivialGrading R M)).reverse =
      ofDecomposition (trivialGrading R M) := by
  ext p x
  simp [mem_trivialGrading_iff]

end TauCeti.InternalGrading

namespace LinearMap

open TauCeti

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Reversing source and target degrees changes degree `d` to degree `-d`. -/
theorem isHomogeneous_reverse_iff (f : M →ₗ[R] N)
    (G : InternalGrading R M ℤ) (H : InternalGrading R N ℤ) (d : ℤ) :
    IsHomogeneous f G.reverse.piece H.reverse.piece (-d) ↔
      IsHomogeneous f G.piece H.piece d := by
  simp only [isHomogeneous_def, InternalGrading.reverse_piece]
  constructor
  · intro hf p x hx
    simpa [add_comm] using hf (-p) x (by simpa using hx)
  · intro hf p x hx
    simpa [add_comm] using hf (-p) x hx

end LinearMap
