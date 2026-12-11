/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Conjugation-free moduli of a CM field

A conjugation-free modulus of a CM field `E` is a nonzero ideal `𝔪` of `𝓞 E` such that no finite
place divides both `𝔪` and its conjugate. It is unrelated to the ray-class modulus
`TauCeti.GlobalNumberFields.Modulus`. The places `A` dividing `𝔪` form a finite set disjoint from
its conjugate, the setting for lifting functions modulo `𝔪`.

## Main definitions

* `TauCeti.ConjFreeModulus`: a nonzero ideal of `𝓞 E`; no finite place divides both it and its
  conjugate.
* `TauCeti.ConjFreeModulus.places`: the finite set `A` of places dividing the modulus.

## Main results

* `TauCeti.ConjFreeModulus.indicatorOne_places_mul_star_eq_zero`: `e_A · conj e_A = 0`.
* `TauCeti.ConjFreeModulus.indicatorOne_places_union_preimage_conjPlace`: the indicator of
  `A ∪ conj A` is `e_A + conj e_A`.

## References

The modulus follows `New.Modulus` in
[Defs.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/Defs.lean)
of lsernau/grh-lean at `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField

namespace TauCeti

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

/-- A conjugation-free modulus of `E`: a nonzero ideal `𝔪` of `𝓞 E` such that no finite place
divides both `𝔪` and its conjugate. -/
structure ConjFreeModulus where
  /-- The ideal `𝔪` of the ring of integers of `E`. -/
  ideal : Ideal (𝓞 E)
  /-- The ideal is not zero. -/
  ne_bot : ideal ≠ ⊥
  /-- No finite place divides both the ideal and its conjugate. -/
  not_le_conjPlace (w : HeightOneSpectrum (𝓞 E)) : ideal ≤ w.asIdeal → ¬ideal ≤ w.conjPlace.asIdeal

namespace ConjFreeModulus

variable {E} (𝔪 : ConjFreeModulus E)

/-- The residue ring `𝓞 E ⧸ 𝔪` is finite; this is the finiteness used for sums over residues. -/
instance : Finite (𝓞 E ⧸ 𝔪.ideal) := Ideal.finiteQuotientOfFreeOfNeBot _ 𝔪.ne_bot

/-- The set of finite places of `E` dividing the modulus. -/
def places : Set (HeightOneSpectrum (𝓞 E)) := {w | 𝔪.ideal ≤ w.asIdeal}

/-- A finite place lies in `𝔪.places` exactly when it divides `𝔪`. -/
@[simp]
theorem mem_places {w : HeightOneSpectrum (𝓞 E)} : w ∈ 𝔪.places ↔ 𝔪.ideal ≤ w.asIdeal := Iff.rfl

/-- Only finitely many finite places divide a conjugation-free modulus. -/
instance : Finite 𝔪.places :=
  ((Ideal.finite_factors 𝔪.ne_bot).subset fun _ hw ↦ Ideal.dvd_iff_le.2 hw).to_subtype

/-- The places `A` dividing `𝔪` are disjoint from their conjugates: `e_A · conj e_A = 0`. -/
theorem indicatorOne_places_mul_star_eq_zero :
    indicatorOne (K := E) 𝔪.places * star (indicatorOne (K := E) 𝔪.places) = 0 :=
  indicatorOne_mul_star_eq_zero_iff.2 fun w hw hcw ↦
    𝔪.not_le_conjPlace w (𝔪.mem_places.1 hw) (𝔪.mem_places.1 hcw)

/-- The indicator of the places `A` dividing `𝔪` and their conjugates is `e_A + conj e_A`. -/
theorem indicatorOne_places_union_preimage_conjPlace :
    indicatorOne (K := E) (𝔪.places ∪ HeightOneSpectrum.conjPlace ⁻¹' 𝔪.places) =
      indicatorOne (K := E) 𝔪.places + star (indicatorOne (K := E) 𝔪.places) :=
  indicatorOne_union_preimage_conjPlace_of_mul_star_eq_zero 𝔪.indicatorOne_places_mul_star_eq_zero

end ConjFreeModulus

end TauCeti
