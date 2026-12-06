/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Defs

/-!
# Unimodular frames under reduction

A surjective ring map that reflects units also detects whether a rectangular matrix has a left
inverse. This permits testing the support of a lifted matrix datum at the shallower level.
-/

public section

namespace Matrix

open TauCeti

/-- Over a surjective unit-reflecting ring map, a matrix has a left inverse if and only if its
reduction does. -/
theorem map_mem_unimodularFrames_iff {R S n k : Type*} [CommRing R] [CommRing S]
    [Fintype n] [Finite k] [DecidableEq k] (A : Matrix n k R) (f : R →+* S)
    [IsLocalHom f] (hf : Function.Surjective f) :
    A.map f ∈ unimodularFrames S n k ↔ A ∈ unimodularFrames R n k := by
  simp only [mem_unimodularFrames_iff]
  constructor
  · rintro ⟨B, hB⟩
    let := Fintype.ofFinite k
    obtain ⟨B', rfl⟩ := Matrix.map_surjective hf B
    have hu : IsUnit (B' * A) := by
      rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff f, RingHom.map_det,
        RingHom.mapMatrix_apply, Matrix.map_mul, hB, Matrix.det_one]
      exact isUnit_one
    obtain ⟨C, hC⟩ := hu.exists_left_inv
    exact ⟨C * B', by simpa only [Matrix.mul_assoc] using hC⟩
  · rintro ⟨B, hB⟩
    refine ⟨B.map f, ?_⟩
    rw [← Matrix.map_mul, hB]
    exact Matrix.map_one f (map_zero f) (map_one f)

end Matrix
