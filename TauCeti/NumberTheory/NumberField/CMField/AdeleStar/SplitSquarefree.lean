/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import Mathlib.Tactic.FieldSimp
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup

/-!
# Split squarefree witnesses over a CM field

Let `E` be a CM field and `P` a finite set of finite places of `E`. A finite idele `π` is a
*split squarefree witness along `P`* if `P` contains no place together with its conjugate place,
and `π` is a uniformiser at the places of `P` and a unit at the other finite places. Its norm
`π * star π` is then squarefree, divisible exactly by the places of `P` and their conjugates.

## Main definitions

* `TauCeti.IsSplitSquarefree P π`: `π` is a split squarefree witness along `P`.

## Main results

* `TauCeti.IsSplitSquarefree.mem_integralAdeles`, `TauCeti.IsSplitSquarefree.isCoprime`: the
  witness `π` is integral and coprime to `star π` in `Ô`.
* `TauCeti.IsSplitSquarefree.isUnit_integralProj_mul_star`: `π * star π` is a unit at every place
  `w` with `w, conj w ∉ P`.

## References

The predicate is the counterpart of `New.Seesaw.IsSplitSquarefree` in
`grh/src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- **`π` is a split squarefree witness along `P`**: the finite set `P` of finite places contains
no place together with its conjugate place, and `π` is a uniformiser at every place of `P` and a
unit at every other finite place. The norm `π * star π` is then split squarefree along `P`. -/
structure IsSplitSquarefree (P : Finset (HeightOneSpectrum (𝓞 E))) (π : 𝔸ᶠ[E]ˣ) : Prop where
  /-- No place of `P` has its conjugate place in `P`. -/
  conjPlace_notMem : ∀ w ∈ P, w.conjPlace ∉ P
  /-- The witness is a uniformiser at the places of `P`. -/
  valued_of_mem : ∀ w ∈ P, Valued.v ((π : 𝔸ᶠ[E]) w) = WithZero.exp (-1)
  /-- The witness is a unit at the finite places outside `P`. -/
  valued_of_notMem : ∀ w ∉ P, Valued.v ((π : 𝔸ᶠ[E]) w) = 1

namespace IsSplitSquarefree

variable {P : Finset (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E]ˣ} (hπ : IsSplitSquarefree P π)
include hπ

/-- A split squarefree witness is an integral finite adele. -/
theorem mem_integralAdeles : (π : 𝔸ᶠ[E]) ∈ integralAdeles (𝓞 E) E := by
  refine FiniteAdeleRing.mem_integralAdeles.2 fun w ↦ ?_
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  by_cases hw : w ∈ P
  · simp [hπ.valued_of_mem w hw]
  · rw [hπ.valued_of_notMem w hw]

/-- The witness, read in `Ô`, is a unit at every finite place outside `P`. -/
theorem isUnit_integralProj {p : integralAdeles (𝓞 E) E} (hp : (p : 𝔸ᶠ[E]) = π)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ P) : IsUnit (integralProj E w p) := by
  rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one, coe_integralProj_apply,
    hp, hπ.valued_of_notMem w hw]

/-- The conjugate of the witness, read in `Ô`, is a unit at every finite place `w` with
`conj w ∉ P`. -/
theorem isUnit_integralProj_star {p : integralAdeles (𝓞 E) E} (hp : (p : 𝔸ᶠ[E]) = π)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ∉ P) :
    IsUnit (integralProj E w (star p)) := by
  rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one, coe_integralProj_apply,
    coe_star_integralAdeles, valued_star_apply, hp, hπ.valued_of_notMem _ hw]

/-- The norm `p * star p` of the witness `p = π`, read in `Ô`, is a unit at every finite place
`w` with `w, conj w ∉ P`. -/
theorem isUnit_integralProj_mul_star {p : integralAdeles (𝓞 E) E} (hp : (p : 𝔸ᶠ[E]) = π)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ P) (hw' : w.conjPlace ∉ P) :
    IsUnit (integralProj E w (p * star p)) := by
  rw [map_mul]
  exact (hπ.isUnit_integralProj hp hw).mul (hπ.isUnit_integralProj_star hp hw')

/-- **The witness is coprime to its conjugate** in `Ô`: at a place of `P` the conjugate of the
witness is a unit, and at every other place the witness is. -/
theorem isCoprime {p : integralAdeles (𝓞 E) E} (hp : (p : 𝔸ᶠ[E]) = π) : IsCoprime p (star p) := by
  have h (w : HeightOneSpectrum (𝓞 E)) :
      IsCoprime (integralAdelesEquivPi E p w) (integralAdelesEquivPi E (star p) w) := by
    rw [integralAdelesEquivPi_apply, integralAdelesEquivPi_apply]
    by_cases hw : w ∈ P
    · exact isCoprime_one_right.of_isCoprime_of_dvd_right
        (hπ.isUnit_integralProj_star hp (hπ.conjPlace_notMem w hw)).dvd
    · exact isCoprime_one_left.of_isCoprime_of_dvd_left (hπ.isUnit_integralProj hp hw).dvd
  choose a b hab using h
  have hpi : IsCoprime (integralAdelesEquivPi E p) (integralAdelesEquivPi E (star p)) :=
    ⟨a, b, funext hab⟩
  simpa using hpi.map (integralAdelesEquivPi E).symm.toRingHom

end IsSplitSquarefree

/-- If `a = π * star π` in `𝔸ᶠ[E]` for a finite idele `π`, then at every finite place `v`,
`star (π⁻¹) v = π v / a v`. -/
theorem star_coe_inv_apply_eq_div {a : 𝔸ᶠ[E]} {π : 𝔸ᶠ[E]ˣ}
    (ha : a = (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E])) (v : HeightOneSpectrum (𝓞 E)) :
    star ((π⁻¹ : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E]) v = (π : 𝔸ᶠ[E]) v / a v := by
  have hav : a v = (π : 𝔸ᶠ[E]) v * star (π : 𝔸ᶠ[E]) v := by
    have h := congrArg (proj E v) ha
    simpa [proj_apply] using h
  have hinv : star ((π⁻¹ : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E]) v = (star (π : 𝔸ᶠ[E]) v)⁻¹ := by
    simpa [Units.coe_star_inv, Units.coe_star] using coe_units_inv_apply (star π) v
  have hπv_ne : (π : 𝔸ᶠ[E]) v ≠ 0 := coe_units_apply_ne_zero π v
  rw [hinv, hav]
  field_simp

/-- If a natural number `N` equals `π * star π` in `𝔸ᶠ[E]` for a finite idele `π`, then `N` is
nonzero in `v.adicCompletionIntegers E` at every finite place `v`. -/
theorem natCast_adicCompletionIntegers_ne_zero_of_eq_mul_star {N : ℕ} {π : 𝔸ᶠ[E]ˣ}
    (hN : (N : 𝔸ᶠ[E]) = (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E])) (v : HeightOneSpectrum (𝓞 E)) :
    (N : v.adicCompletionIntegers E) ≠ 0 := by
  intro h0
  have h0' : (N : v.adicCompletion E) = 0 := by
    have := congrArg (v.adicCompletionIntegers E).subtype h0
    simpa using this
  have hNv : (N : v.adicCompletion E) = ((π * star π : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E]) v := by
    have h := congrArg (proj E v) hN
    simpa [proj_apply, Units.coe_star] using h
  exact coe_units_apply_ne_zero (π * star π) v (hNv.symm.trans h0')

end TauCeti
