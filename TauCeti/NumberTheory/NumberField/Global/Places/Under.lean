/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.Completion
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Extension
import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension

/-!
# The place below a place in an extension of number fields

Let `L/K` be an extension of number fields. A place `w` of `L`, finite or infinite, lies over
exactly one place `w.under K` of `K`, and `K → L` extends to a homomorphism of completions
`K_{w.under K} → L_w`. This file puts Mathlib's constructions for finite and for infinite places
together for the type `TauCeti.GlobalNumberFields.Place` of all places, as needed for local
conditions that range over all places.

## Main definitions

* `TauCeti.GlobalNumberFields.Place.under`: the place of `K` below a place of `L`.
* `TauCeti.GlobalNumberFields.Place.completionMap`: the homomorphism of completions.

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
/-- The place of the subfield below a given place. -/
noncomputable def under : Place L → Place K :=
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
    let := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    exact (AbsoluteValue.Completion.algebraMap_apply_of_liesOver v.val w.val _).symm.trans <|
      (IsScalarTower.algebraMap_apply K v.Completion w.Completion x).symm.trans
        (IsScalarTower.algebraMap_apply K L w.Completion x)

end TauCeti.GlobalNumberFields.Place
