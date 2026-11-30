/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.Countable.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Basic

/-!
# Countable atomic realizations of the Ocneanu trace

A `TauCeti.TypeAHeckeAlgebra.CountableAtomicRealization q z` packages a countable linearly ordered
alphabet `(ι, pos)` with strictly positive normalized weights `weight : ι → ℝ` whose
`countableAtomicTrace` agrees with `InfiniteTypeAHeckeAlgebra.ocneanuTrace ℂ q z` on every finite
stage. `TauCeti.TypeAHeckeAlgebra.CountableAtomicRealization.ofNonneg` constructs such a
realization from nonnegative weights by restricting to the support `{a : ι₀ // w a ≠ 0}`.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

/-- Bundled countable atomic realization of `ocneanuTrace ℂ q z` with strictly positive weights. -/
structure CountableAtomicRealization (q : ℂˣ) (z : ℂ) : Type 1 where
  /-- The countable linearly ordered alphabet. -/
  ι : Type
  [linearOrder : LinearOrder ι]
  [countable : Countable ι]
  /-- Sign predicate splitting `ι` into positive and negative letters. -/
  pos : ι → Prop
  [decidablePred : DecidablePred pos]
  /-- Normalized strictly positive real weights on `ι`. -/
  weight : ι → ℝ
  summable_norm_weight : Summable fun a ↦ ‖(weight a : ℂ)‖
  weight_pos : ∀ a, 0 < weight a
  tsum_weight : (∑' a, weight a) = 1
  /-- Agreement of the countable atomic trace with the Ocneanu trace on every finite stage. -/
  trace_eq : ∀ {n : ℕ} (x : TypeAHeckeAlgebra ℂ q n),
    countableAtomicTrace pos q (fun a ↦ (weight a : ℂ)) summable_norm_weight n x =
      InfiniteTypeAHeckeAlgebra.ocneanuTrace ℂ q z (toInfinite ℂ q n x)

attribute [instance] CountableAtomicRealization.linearOrder CountableAtomicRealization.countable
  CountableAtomicRealization.decidablePred

section

variable {q : ℂˣ} {z : ℂ} {ι₀ : Type} [LinearOrder ι₀] [Countable ι₀] (pos : ι₀ → Prop)
  [DecidablePred pos] (w : ι₀ → ℝ) (hw_sum : Summable fun a ↦ ‖w a‖)
  (hw_nonneg : ∀ a, 0 ≤ w a) (hw_tsum : (∑' a, w a) = 1)
  (hw_eq : ∀ {n : ℕ} (x : TypeAHeckeAlgebra ℂ q n), countableAtomicTrace pos q (fun a ↦ (w a : ℂ))
      (hw_sum.congr fun _ ↦ (Complex.norm_real _).symm) n x =
    InfiniteTypeAHeckeAlgebra.ocneanuTrace ℂ q z (toInfinite ℂ q n x))

/-- Construct a strictly-positive `CountableAtomicRealization` from nonnegative weights by
restricting the alphabet to the support `{a : ι₀ // w a ≠ 0}`. -/
@[expose] def CountableAtomicRealization.ofNonneg : CountableAtomicRealization q z where
  ι := {a : ι₀ // w a ≠ 0}
  pos a := pos a.val
  weight a := w a.val
  summable_norm_weight :=
    (hw_sum.congr fun _ ↦ (Complex.norm_real _).symm).comp_injective Subtype.val_injective
  weight_pos a := (hw_nonneg a.val).lt_of_ne' a.property
  tsum_weight := (Subtype.val_injective.tsum_eq fun a (ha : w a ≠ 0) ↦ ⟨⟨a, ha⟩, rfl⟩).trans hw_tsum
  trace_eq {n} x := (countableAtomicTrace_subtype_eq_of_eq_zero pos q (fun a ↦ w a ≠ 0) _
    (hw_sum.congr fun _ ↦ (Complex.norm_real _).symm) (fun a h ↦ by simp [not_not.mp h]) x).trans
    (hw_eq x)

/-- The sign predicate of `CountableAtomicRealization.ofNonneg` is inherited from the ambient
alphabet. -/
@[simp] theorem CountableAtomicRealization.ofNonneg_pos (a : {a : ι₀ // w a ≠ 0}) :
    (CountableAtomicRealization.ofNonneg pos w hw_sum hw_nonneg hw_tsum hw_eq).pos a ↔
      pos a.val := Iff.rfl

/-- The weight of `CountableAtomicRealization.ofNonneg` is inherited from the ambient alphabet. -/
@[simp] theorem CountableAtomicRealization.ofNonneg_weight (a : {a : ι₀ // w a ≠ 0}) :
    (CountableAtomicRealization.ofNonneg pos w hw_sum hw_nonneg hw_tsum hw_eq).weight a =
      w a.val := rfl

end

end TauCeti.TypeAHeckeAlgebra
