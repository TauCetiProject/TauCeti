/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Unimodular frames under reduction

A surjective ring map that reflects units also detects whether a rectangular matrix has a left
inverse. This permits testing the support of a lifted matrix datum at the shallower level.
-/

public section

namespace RingHom

open TauCeti (unimodularFrames mem_unimodularFrames_iff)

/-- Applying a ring homomorphism entrywise to a unimodular frame leaves a unimodular frame. -/
theorem map_mem_unimodularFrames {R S n k : Type*} [Ring R] [Ring S]
    [Fintype n] [DecidableEq k] (f : R →+* S) {A : Matrix n k R}
    (hA : A ∈ unimodularFrames R n k) : A.map f ∈ unimodularFrames S n k := by
  obtain ⟨B, hB⟩ := mem_unimodularFrames_iff.mp hA
  refine mem_unimodularFrames_iff.mpr ⟨B.map f, ?_⟩
  rw [← Matrix.map_mul, hB]
  exact Matrix.map_one f (map_zero f) (map_one f)

/-- Over a surjective unit-reflecting ring map, a matrix has a left inverse if and only if its
reduction does. -/
@[simp]
theorem map_mem_unimodularFrames_iff {R S n k : Type*} [CommRing R] [CommRing S]
    [Fintype n] [DecidableEq k] (f : R →+* S) [IsLocalHom f]
    (hf : Function.Surjective f) {A : Matrix n k R} :
    A.map f ∈ unimodularFrames S n k ↔ A ∈ unimodularFrames R n k := by
  refine ⟨?_, map_mem_unimodularFrames f⟩
  intro hA
  rcases subsingleton_or_nontrivial S with hS | hS
  · have h0 : IsUnit (f (0 : R)) := Subsingleton.elim (1 : S) (f 0) ▸ isUnit_one
    have := subsingleton_of_zero_eq_one (isUnit_zero_iff.mp ((isUnit_map_iff f _).mp h0))
    exact mem_unimodularFrames_iff.mpr ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨B, hB⟩ := mem_unimodularFrames_iff.mp hA
  -- A left inverse sends the columns to distinct standard basis vectors.
  have hcols : B.mulVecLin ∘ (A.map f).col = fun j ↦ Pi.single j (1 : S) := by
    funext j i
    rw [Function.comp_apply, Matrix.mulVecLin_apply, ← Matrix.col_mul_eq_mulVec_col, hB]
    simp [Matrix.col_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
  have : _root_.Finite k := (LinearIndependent.of_comp B.mulVecLin
    (hcols ▸ Pi.linearIndependent_single_one k S)).finite
  let := Fintype.ofFinite k
  obtain ⟨B', rfl⟩ := Matrix.map_surjective hf B
  have hu : IsUnit (B' * A) := (Matrix.isUnit_map_iff f _).mp (by
    rw [Matrix.map_mul, hB]
    exact isUnit_one)
  obtain ⟨C, hC⟩ := hu.exists_left_inv
  exact mem_unimodularFrames_iff.mpr ⟨C * B', by simpa only [Matrix.mul_assoc] using hC⟩

end RingHom
