/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.Data.Set.Image
import TauCeti.NumberTheory.NumberField.CMField.Different
import TauCeti.RingTheory.DedekindDomain.Different.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# Norm-one integral finite ideles

Let `E` be a CM field, `𝔸_f` its finite adeles with conjugation `x ↦ conj x`, and `Ô` its integral
finite adeles. A norm-one integral finite idele lifts through the inclusion of the integral finite
adeles (`TauCeti.exists_unitary_integralAdeles_of_integralUnits`).

A finite adele `b` with `b conj b` a unit at every finite place is `u a` with `u conj u = 1` and
`a` a unit of `Ô`, which can be taken to be `1` on a given set `S` of finite places disjoint from
its conjugate (`TauCeti.exists_unitary_mul_unit`). Place by place: at a place `w` with
`conj w = w`, `|b_w|² = |(b conj b)_w| = 1`, so `b_w` is already a unit; the other places come in
pairs `{w, conj w}`, and on a set `T ⊇ S` holding one place of each pair, `a = 1` on `T`,
`a = b conj b` on `conj T` and `a = b` at the fixed places has `a conj a = b conj b`.

## Main results

* `TauCeti.exists_unitary_integralAdeles_of_integralUnits`: a norm-one integral finite idele is a
  unitary element of `Ô`.
* `TauCeti.exists_unitary_mul_unit`: `b = u a` with `u` unitary and `a` a unit of `Ô` that is `1`
  on `S`.
* `TauCeti.NumberField.IsCMField.exists_toFractionalIdeal_mul_star_eq`: by the same pairing of
  places, a conjugation-invariant invertible fractional ideal with even orders at the places fixed
  by conjugation is the fractional ideal of `β conj β` for a finite idele `β`.
* `TauCeti.NumberField.IsCMField.exists_toFractionalIdeal_mul_star_eq_dual_one`: for an extension
  `L / E` of CM fields whose relative different has even order at the places fixed by conjugation,
  `β conj β` generates the relative inverse different for some finite idele `β`.

## References

`TauCeti.exists_unitary_mul_unit` is the statement of `New.exists_unitary_mul_unit` in
`grh/src/Lib/Weil/DualPair/GaloisLaw.lean` of grh-lean (revision
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), without the
condition there that `E` contain a primitive fourth and a primitive seventh root of unity; the
place-by-place proof here is independent of that code.
`TauCeti.NumberField.IsCMField.exists_toFractionalIdeal_mul_star_eq` is adapted from the private
`exists_idele_val_mul_star_eq_inv` in `src/Lib/ClassField/Grunwald.lean` of the community Riemann
Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
`bc0e48a9c6`, Apache 2.0).
-/

public section

open IsDedekindDomain FiniteAdeleRing NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- A norm-one integral finite idele lifts to a unitary integral adele with the same
underlying finite adelic unit. -/
theorem exists_unitary_integralAdeles_of_integralUnits (x : integralUnits (𝓞 E) E)
    (hx : (x : (𝔸ᶠ[E])ˣ) ∈ unitary ((𝔸ᶠ[E])ˣ)) :
    ∃ z : unitary (integralAdeles (𝓞 E) E),
      Units.map (integralAdeles (𝓞 E) E).val.toRingHom (Unitary.toUnits z) = (x : (𝔸ᶠ[E])ˣ) := by
  obtain ⟨u, hu⟩ := (range_units_map_val_eq_integralUnits (𝓞 E) E).ge x.property
  have he : ((u : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) = (x : (𝔸ᶠ[E])ˣ) := by
    simpa [Units.coe_map] using congrArg Units.val hu
  have hunit : (u : integralAdeles (𝓞 E) E) ∈ unitary (integralAdeles (𝓞 E) E) := by
    have h := mem_unitary_units_iff.mp hx
    rw [Unitary.mem_iff] at h ⊢
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · simpa only [Subalgebra.coe_mul, coe_star_integralAdeles, Subalgebra.coe_one, he] using h.1
    · simpa only [Subalgebra.coe_mul, coe_star_integralAdeles, Subalgebra.coe_one, he] using h.2
  let z : unitary (integralAdeles (𝓞 E) E) := ⟨u, hunit⟩
  have hz : Unitary.toUnits z = u := Units.ext (Unitary.val_toUnits_apply z)
  exact ⟨z, hz ▸ hu⟩

/-- **A finite adele of integral unit norm is a unitary adele times an integral unit.** Let `S`
be a set of finite places disjoint from its conjugate and `b` a finite adele with `b conj b` a unit
at every finite place. Then `b = u a` with `u conj u = 1` and `a` a unit of the integral finite
adeles `Ô` that is `1` at the places of `S`. -/
theorem exists_unitary_mul_unit {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : Disjoint S (HeightOneSpectrum.conjPlace ⁻¹' S)) {b : 𝔸ᶠ[E]}
    (hb : ∀ w, Valued.v ((b * star b) w) = 1) :
    ∃ (u : unitary 𝔸ᶠ[E]) (a : (integralAdeles (𝓞 E) E)ˣ),
      b = u * (a : 𝔸ᶠ[E]) ∧ indicatorOne S * (a : 𝔸ᶠ[E]) = indicatorOne S := by
  obtain ⟨T, hST, hT, hfix⟩ :=
    Function.Involutive.exists_superset_disjoint_preimage HeightOneSpectrum.conjPlace_conjPlace hS
  -- `e`, `conj e` and `d = 1 - e - conj e` are the indicators of `T`, `conj T` and the rest.
  set e : 𝔸ᶠ[E] := indicatorOne T
  have he : e * e = e := (isIdempotentElem_indicatorOne T).eq
  have he' : star e * star e = star e := by rw [← star_mul', he]
  have hee' : e * star e = 0 := by
    rw [star_indicatorOne, indicatorOne_mul_indicatorOne_of_disjoint hT]
  have hd : 1 - e - star e = indicatorOne (T ∪ HeightOneSpectrum.conjPlace ⁻¹' T)ᶜ := by
    rw [star_indicatorOne, sub_sub, ← indicatorOne_union_of_disjoint hT, one_sub_indicatorOne]
  -- At a fixed place `|b_w|² = |(b conj b)_w| = 1`, so `b_w` is integral.
  have hb_fix : (1 - e - star e) * b ∈ integralAdeles (𝓞 E) E := by
    refine hd ▸ (indicatorOne_mul_mem_integralAdeles_iff _ b).mpr fun w hw ↦ ?_
    have h := hb w
    rw [FiniteAdeleRing.mul_apply, map_mul, valued_star_apply, hfix w hw] at h
    refine (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mpr (not_lt.mp fun hlt ↦ ?_)
    exact (hlt.trans_le (le_mul_of_one_le_right' hlt.le)).ne' h
  have hc : b * star b ∈ integralAdeles (𝓞 E) E := mem_integralAdeles.mpr fun w ↦
    (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mpr (hb w).le
  -- `a = e + conj e * (b conj b) + d * b` has `conj a * a = b conj b`.
  set a := e + star e * (b * star b) + (1 - e - star e) * b
  have ha_mem : a ∈ integralAdeles (𝓞 E) E := add_mem (add_mem (indicatorOne_mem_integralAdeles T)
    (mul_mem (star_mem_integralAdeles_iff.mpr (indicatorOne_mem_integralAdeles T)) hc)) hb_fix
  have ha_norm : star a * a = b * star b := by
    simp only [a, star_add, star_mul', star_sub, star_one, star_star]
    grind
  have hc_unit : IsUnit (⟨b * star b, hc⟩ : integralAdeles (𝓞 E) E) :=
    (isUnit_map_iff (integralAdelesEquivPi E) _).mp (Pi.isUnit_iff.mpr fun w ↦
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr (by simpa using hb w))
  have ha_unit : IsUnit (⟨a, ha_mem⟩ : integralAdeles (𝓞 E) E) := by
    refine isUnit_of_mul_isUnit_right (x := ⟨star a, star_mem_integralAdeles_iff.mpr ha_mem⟩) ?_
    convert hc_unit using 1
    exact Subtype.ext ha_norm
  -- `u = b / a` has `u conj u = (b conj b) / (a conj a) = 1`.
  set a' : 𝔸ᶠ[E] := (ha_unit.unit⁻¹ : (integralAdeles (𝓞 E) E)ˣ).val.val
  have haa' : a * a' = 1 := congrArg Subtype.val ha_unit.mul_val_inv
  have hs : star a * star a' = 1 := by rw [← star_mul', haa', star_one]
  have hu : b * a' * star (b * a') = 1 := by
    rw [star_mul']
    linear_combination (-(a' * star a')) * ha_norm + (star a * star a') * haa' + hs
  refine ⟨⟨b * a', Unitary.mem_iff.mpr ⟨(mul_comm _ _).trans hu, hu⟩⟩, ha_unit.unit, ?_, ?_⟩
  · simp only [IsUnit.unit_spec, mul_assoc, mul_comm a', haa', mul_one]
  · have h₁ : indicatorOne S * e = indicatorOne S := by
      rw [indicatorOne_mul_indicatorOne, Set.inter_eq_left.mpr hST]
    have h₂ : indicatorOne S * star e = 0 := by
      rw [star_indicatorOne, indicatorOne_mul_indicatorOne_of_disjoint (hT.mono_left hST)]
    simp only [IsUnit.unit_spec, a]
    linear_combination (1 - b) * h₁ + (b * star b - b) * h₂

end TauCeti

open scoped nonZeroDivisors

namespace TauCeti.NumberField.IsCMField

variable {L : Type*} [Field L] [NumberField L] [IsCMField L]

/-- **Fractional ideals of the form `J (conj J)`.** In a CM field, an invertible fractional ideal
`I` with `conj I = I` whose orders at the places fixed by conjugation are even is the fractional
ideal of `β (conj β)` for some finite idele `β`. -/
theorem exists_toFractionalIdeal_mul_star_eq {I : (FractionalIdeal (𝓞 L)⁰ L)ˣ}
    (hI : conjugateFractionalIdeal L (I : FractionalIdeal (𝓞 L)⁰ L) = I)
    (heven : ∀ w : HeightOneSpectrum (𝓞 L), w.conjPlace = w →
      Even (FractionalIdeal.count L w (I : FractionalIdeal (𝓞 L)⁰ L))) :
    ∃ β : 𝔸ᶠ[L]ˣ, toFractionalIdeal (β * star β) = I := by
  classical
  obtain ⟨a, rfl⟩ := toFractionalIdeal_surjective I
  -- the orders of `a` are invariant under conjugation of the place
  have hconj (w : HeightOneSpectrum (𝓞 L)) : adicOrd a w.conjPlace = adicOrd a w := by
    rw [← adicOrd_star, ← count_coe_toFractionalIdeal, toFractionalIdeal_star, hI,
      count_coe_toFractionalIdeal]
  -- the orders of `β`: half the order of `a` at a fixed place, the order of `a` at the first place
  -- of each pair `{w, conj w}` for a well-ordering, and `0` at the second
  let n (w : HeightOneSpectrum (𝓞 L)) : ℤ :=
    if w.conjPlace = w then adicOrd a w / 2
    else if WellOrderingRel w w.conjPlace then adicOrd a w else 0
  have hn : n.support.Finite := by
    refine (Filter.eventually_cofinite.mp (eventually_adicOrd_eq_zero a)).subset fun w hw h0 ↦ hw ?_
    simp only [n, h0, Int.zero_ediv, ite_self]
  obtain ⟨β, hβ⟩ := exists_forall_adicOrd_eq (K := L) hn
  refine ⟨β, FractionalIdeal.units_ext_count fun w ↦ ?_⟩
  rw [count_coe_toFractionalIdeal, count_coe_toFractionalIdeal, adicOrd_mul, adicOrd_star, hβ,
    hβ]
  by_cases hw : w.conjPlace = w
  · obtain ⟨k, hk⟩ := heven w hw
    rw [count_coe_toFractionalIdeal] at hk
    simp only [n, hw, ↓reduceIte]
    omega
  · simp only [n, hw, HeightOneSpectrum.conjPlace_conjPlace, hconj, Ne.symm hw, ↓reduceIte]
    rcases trichotomous_of WellOrderingRel w w.conjPlace with hr | heq | hr
    · simp only [hr, asymm hr, ↓reduceIte, add_zero]
    · exact absurd heq.symm hw
    · simp only [hr, asymm hr, ↓reduceIte, zero_add]


variable (E : Type*) [Field E] [NumberField E] [IsCMField E] [Algebra E L]

/-- If the relative different of an extension `L / E` of CM fields has even order at every place
of `L` fixed by conjugation, some finite idele `β` of `L` has `β (conj β)` generating the relative
inverse different `𝔇_{L/E}⁻¹`. -/
theorem exists_toFractionalIdeal_mul_star_eq_dual_one
    (h : ∀ u : HeightOneSpectrum (𝓞 L), u.conjPlace = u →
      Even (FractionalIdeal.count L u (differentIdeal (𝓞 E) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L))) :
    ∃ β : 𝔸ᶠ[L]ˣ, (toFractionalIdeal (β * star β) : FractionalIdeal (𝓞 L)⁰ L) =
      FractionalIdeal.dual (𝓞 E) E 1 := by
  have hne : FractionalIdeal.dual (𝓞 E) E (1 : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 :=
    FractionalIdeal.dual_ne_zero (𝓞 E) E one_ne_zero
  obtain ⟨β, hβ⟩ := exists_toFractionalIdeal_mul_star_eq (I := Units.mk0 _ hne)
    (conjugateFractionalIdeal_dual_one E) fun u hu ↦ by
      rw [Units.val_mk0, FractionalIdeal.count_dual_one_eq_neg_count_differentIdeal (𝓞 E) E]
      exact (h u hu).neg
  exact ⟨β, by rw [hβ, Units.val_mk0]⟩

end TauCeti.NumberField.IsCMField
