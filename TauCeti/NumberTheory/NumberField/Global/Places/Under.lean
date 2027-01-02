/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.Completion
public import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension

/-!
# The place below a place in an extension of number fields

Let `L/K` be an extension of number fields. A place `w` of `L`, finite or infinite, lies over
exactly one place `w.under K` of `K`, and `K → L` extends to a homomorphism of completions
`K_{w.under K} → L_w`. This file defines both for the type `TauCeti.GlobalNumberFields.Place` of
all places, as needed for local conditions that range over all places. The homomorphism of
completions is
`IsDedekindDomain.HeightOneSpectrum.adicCompletionExtension` at a finite place and Mathlib's
`AbsoluteValue.Completion.map` at an infinite one.

## Main definitions

* `TauCeti.GlobalNumberFields.Place.under`: the place of `K` below a place of `L`.
* `TauCeti.GlobalNumberFields.Place.completionMap`: the homomorphism of completions.

## Main results

* `TauCeti.GlobalNumberFields.Place.completionMap_inl` and
  `TauCeti.GlobalNumberFields.Place.completionMap_inr`: the homomorphism of completions at a finite
  and at an infinite place.
* `TauCeti.GlobalNumberFields.Place.continuous_completionMap` and
  `TauCeti.GlobalNumberFields.Place.eq_completionMap_of_continuous`: the homomorphism of completions
  is the only continuous one that extends `K → L`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, §8.
-/

public section

namespace TauCeti.GlobalNumberFields.Place

open IsDedekindDomain NumberField
open scoped NumberField

section Under

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

variable (K) in
/-- The place of the subfield below a given place. The body is exposed because the type of
`TauCeti.GlobalNumberFields.Place.completionMap` depends on its value. -/
@[expose] noncomputable def under : Place L → Place K :=
  Sum.map (fun p ↦ p.under (𝓞 K)) (fun w ↦ w.comap (algebraMap K L))

variable (K) in
/-- Restriction of a finite place is the prime below it. -/
@[simp] theorem under_inl (p : HeightOneSpectrum (𝓞 L)) :
    under K (.inl p) = .inl (p.under (𝓞 K)) := (rfl)

variable (K) in
/-- Restriction of an infinite place is composition with the field map. -/
@[simp] theorem under_inr (w : InfinitePlace L) :
    under K (.inr w) = .inr (w.comap (algebraMap K L)) := (rfl)

end Under

variable (K : Type*) {L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- For a place `w` of `L`, the homomorphism `K_v → L_w` from the completion of `K` at the place `v`
below `w` that extends `K → L` by continuity. -/
noncomputable def completionMap : (w : Place L) → (under K w).Completion →+* w.Completion
  | .inl w =>
    have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
    HeightOneSpectrum.adicCompletionExtension K L (w.under (𝓞 K)) w
  | .inr w =>
    have : w.LiesOver (w.comap (algebraMap K L)) := ⟨rfl⟩
    AbsoluteValue.Completion.map (w.comap (algebraMap K L)).val w.val

/-- At a finite place, the homomorphism of completions is the extension of adic completions. -/
theorem completionMap_inl (w : HeightOneSpectrum (𝓞 L)) :
    haveI : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
    completionMap K (.inl w) =
      HeightOneSpectrum.adicCompletionExtension K L (w.under (𝓞 K)) w := (rfl)

/-- At an infinite place, the homomorphism of completions is the map of completions with respect to
the absolute values. -/
theorem completionMap_inr (w : InfinitePlace L) :
    haveI : w.LiesOver (w.comap (algebraMap K L)) := ⟨rfl⟩
    completionMap K (.inr w) =
      AbsoluteValue.Completion.map (w.comap (algebraMap K L)).val w.val := (rfl)

/-- The homomorphism of completions extends `K → L`. -/
@[simp]
theorem completionMap_algebraMap (w : Place L) (x : K) :
    completionMap K w (algebraMap K (under K w).Completion x) =
      algebraMap L w.Completion (algebraMap K L x) := by
  match w with
  | .inl w =>
    have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
    exact HeightOneSpectrum.adicCompletionExtension_coe K L (w.under (𝓞 K)) w x
  | .inr w =>
    let v := w.comap (algebraMap K L)
    have : w.LiesOver v := ⟨rfl⟩
    exact (congrArg _ (AbsoluteValue.Completion.algebraMap_def v.val x)).trans <|
      (AbsoluteValue.Completion.map_coe v.val w.val (WithAbs.toAbs v.val x)).trans
        (AbsoluteValue.Completion.algebraMap_def w.val (algebraMap K L x)).symm

/-- The homomorphism of completions is continuous. -/
theorem continuous_completionMap (w : Place L) : Continuous (completionMap K w) := by
  match w with
  | .inl w =>
    have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
    exact HeightOneSpectrum.continuous_adicCompletionExtension K L (w.under (𝓞 K)) w
  | .inr w =>
    let v := w.comap (algebraMap K L)
    have : w.LiesOver v := ⟨rfl⟩
    exact AbsoluteValue.Completion.continuous_map v.val w.val

/-- **The universal property of the homomorphism of completions**: it is the only continuous ring
homomorphism `K_v → L_w` that extends `K → L`. -/
theorem eq_completionMap_of_continuous {w : Place L}
    {f : (under K w).Completion →+* w.Completion} (hf : Continuous f)
    (hfK : ∀ x : K, f (algebraMap K (under K w).Completion x) =
      algebraMap L w.Completion (algebraMap K L x)) :
    f = completionMap K w := by
  match w with
  | .inl w =>
    have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
    exact HeightOneSpectrum.eq_adicCompletionExtension_of_continuous K L (w.under (𝓞 K)) w hf hfK
  | .inr w =>
    refine DFunLike.ext' <| AbsoluteValue.Completion.ext hf (continuous_completionMap K (.inr w))
      fun x ↦ ?_
    have hx := AbsoluteValue.Completion.algebraMap_def (w.comap (algebraMap K L)).val x.ofAbs
    exact (congrArg f hx).symm.trans <| ((hfK x.ofAbs).trans
      (completionMap_algebraMap K (.inr w) x.ofAbs).symm).trans (congrArg _ hx)

end TauCeti.GlobalNumberFields.Place
