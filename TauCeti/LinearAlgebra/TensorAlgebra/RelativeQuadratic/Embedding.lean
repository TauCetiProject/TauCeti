/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Embedding the base and generators in a relative quadratic algebra

Projection to the trivial square-zero extension of the base by the generators detects both
summands, since every quadratic relation vanishes in this extension.
-/

public section

namespace TauCeti.RelativeQuadraticAlgebra

open TrivSqZeroExt

variable {k S V : Type*} [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]
  (R : Relations k S V)

private noncomputable def truncation : RelativeQuadraticAlgebra R →ₐ[k] TrivSqZeroExt S V := by
  refine lift R (inlAlgHom k S V) ((inrHom S V).restrictScalars k) ?_ ?_ ?_
  · intro s x
    rw [inlAlgHom_apply]
    exact (inl_mul_inr s x).symm
  · intro s x
    rw [inlAlgHom_apply]
    exact (inr_mul_inl s x).symm
  intro z hz
  clear hz
  induction z using BalancedTensorProduct.induction_on with
  | ht x y =>
    rw [eval₂_tmul]
    exact inr_mul_inr S x y
  | ha x y hx hy => rw [map_add, hx, hy, zero_add]

private theorem truncation_base (s : S) : truncation R (base R s) = inl s := by
  rw [truncation, lift_base, inlAlgHom_apply]

private theorem truncation_ι (v : V) : truncation R (ι R v) = inr v := by
  rw [truncation, lift_ι, LinearMap.restrictScalars_apply, inrHom_apply]

/-- Passing to the quadratic quotient preserves the base algebra faithfully. -/
theorem base_injective : Function.Injective (base R) := by
  intro s t h
  simpa only [truncation_base, fst_inl] using congrArg (fun a ↦ (truncation R a).fst) h

/-- Quadratic relations impose no linear relations among the generators. -/
theorem ι_injective : Function.Injective (ι R) := by
  intro x y h
  simpa only [truncation_ι, snd_inr] using congrArg (fun a ↦ (truncation R a).snd) h

end TauCeti.RelativeQuadraticAlgebra
