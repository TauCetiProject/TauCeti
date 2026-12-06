/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular

/-!
# Finite index of parahoric subgroups

Reduction modulo an ideal with finite quotient makes the block parahoric subgroup finite index.
In particular, finiteness of the residue field, not of the local ring, suffices to sum over its
cosets.
-/

public section

namespace TauCeti

/-- The parahoric attached to a finite quotient ring has finite index. -/
instance {ι A α : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [LinearOrder α]
    (τ : ι → α) (I : Ideal A) [Finite (A ⧸ I)] : (parahoricSubgroup τ I).FiniteIndex := by
  have h : parahoricSubgroup τ I =
      (blockTriangularGroup (A ⧸ I) (OrderDual.toDual ∘ τ)).comap
        (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I)) := by
    ext g
    simp [Matrix.BlockTriangular, Ideal.Quotient.eq_zero_iff_mem]
  rw [h]
  infer_instance

end TauCeti
