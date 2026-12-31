/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.Relative.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# The first two degrees of a relative tensor algebra

The projection to the square-zero extension of the base by the generators retains
tensor lengths zero and one. It detects the base and generator inclusions even when
the base is noncommutative. Compare Mathlib’s `TensorAlgebra.toTrivSqZeroExt` for
central scalars and the truncation for quadratic quotients in
`TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Embedding`.
-/

public noncomputable section

namespace TauCeti.RelativeTensorAlgebra

open TrivSqZeroExt

variable (k S V : Type*) [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]

/-- Retain the constant and linear terms, killing all products of two generators. -/
def toTrivSqZeroExt : RelativeTensorAlgebra k S V →ₐ[k] TrivSqZeroExt S V := by
  refine lift (inlAlgHom k S V) ((inrHom S V).restrictScalars k) ?_ ?_
  · intro s x
    simp only [inlAlgHom_apply, LinearMap.restrictScalars_apply, inrHom_apply, inl_mul_inr]
  · intro s x
    simp only [inlAlgHom_apply, LinearMap.restrictScalars_apply, inrHom_apply, inr_mul_inl]

@[simp]
theorem toTrivSqZeroExt_base (s : S) : toTrivSqZeroExt k S V (base k S V s) = inl s := by
  rw [toTrivSqZeroExt, lift_base, inlAlgHom_apply]

@[simp]
theorem toTrivSqZeroExt_ι (x : V) : toTrivSqZeroExt k S V (ι k S V x) = inr x := by
  rw [toTrivSqZeroExt, lift_ι_apply, LinearMap.restrictScalars_apply, inrHom_apply]

/-- The base embeds in tensor length zero. -/
theorem base_injective : Function.Injective (base k S V) := by
  intro s t h
  simpa only [toTrivSqZeroExt_base, fst_inl] using
    congrArg (fun z ↦ (toTrivSqZeroExt k S V z).fst) h

/-- The generating bimodule embeds in tensor length one. -/
theorem ι_injective : Function.Injective (ι k S V) := by
  intro x y h
  simpa only [toTrivSqZeroExt_ι, snd_inr] using
    congrArg (fun z ↦ (toTrivSqZeroExt k S V z).snd) h

end TauCeti.RelativeTensorAlgebra
