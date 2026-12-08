/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.CMField.Completion.Norm
import TauCeti.NumberTheory.NumberField.CMField.ResidueField
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Matrix

/-!
# Conjugation-fixed units of the integral finite adeles of a CM field are norms

Let `E` be a CM field with complex conjugation `x ↦ conj x`, and `Ô = ∏_w O_w` its integral
finite adeles, with conjugation `a ↦ conj a`, which carries the component at a finite place `w`
to the component at `conj w`. This file proves that every unit `u` of `Ô` with `conj u = u` is a
norm `conj y * y` of a unit `y` of `Ô`, provided every finite place `w` with `conj w = w` lies
over an odd prime and is unramified over the maximal real subfield `E⁺`, that is conjugation acts
nontrivially on its residue field. This holds when `E` contains a primitive fourth and a
primitive seventh root of unity, for instance a primitive `5040`-th root of unity
(`NumberField.IsCMField.two_notMem_and_exists_sub_notMem_of_isPrimitiveRoot`). In particular `Ô`
then contains a unit `ν` with `conj ν * ν = -1`: in contrast with `E`, where a nonzero norm
`conj y * y` is totally positive, `-1` is a norm in `Ô`.

The proof is place by place.

* At a place `w` with `conj w = w`, conjugation is an automorphism `t ↦ conj t` of `O_w` of order
  two acting nontrivially on the finite residue field, and `2` is a unit of `O_w`. The units of the
  Henselian local ring `O_w` fixed by it are norms
  (`TauCeti.HenselianLocalRing.exists_apply_mul_self_eq`).
* The places `w` with `conj w ≠ w` come in pairs `{w, conj w}`, and the components of `conj u` at
  `w` and `conj w` are the conjugates of those of `u` at `conj w` and `w`. Taking `y_w = u_w` and
  `y_{conj w} = 1` for one place of each pair (chosen by a well-ordering of the places) gives
  `conj y * y = u` at both.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.exists_adicCompletionCongr_mul_self_eq`: at a place `w`
  with `conj w = w`, odd and unramified over `E⁺`, every unit of `O_w` fixed by conjugation is
  `conj y * y` for some `y ∈ O_w`.
* `NumberField.IsCMField.exists_star_mul_self_eq_of_forall_conjPlace_eq`: every unit `u` of `Ô`
  with `conj u = u` is `conj y * y` for a unit `y` of `Ô`, when every place fixed by conjugation is
  odd and unramified over `E⁺`.
* `NumberField.IsCMField.exists_star_mul_self_eq_of_isPrimitiveRoot`: the same when `E` contains a
  primitive fourth and a primitive seventh root of unity, and
  `NumberField.IsCMField.exists_star_mul_self_eq_neg_one`: then `conj ν * ν = -1` for a unit `ν`
  of `Ô`.
* `NumberField.IsCMField.star_algebraMap_integralAdeles`: conjugation on `Ô` extends complex
  conjugation of the ring of integers `𝓞 E`.
* `NumberField.IsCMField.exists_isUnit_sub_star_integralAdeles`: when `E` contains a primitive
  fourth and a primitive seventh root of unity, some `c ∈ Ô` has `c - conj c` invertible, namely
  `c = i * α` for a fourth root of unity `i` and the Gauss period `α = -(η + η ^ 2 + η ^ 4)` of a
  seventh root of unity `η`, with `α + conj α = 1`.

## References

* J.-P. Serre, *Local Fields*, Chapter V, §2, Proposition 3 (the norm of an unramified extension
  maps the units onto the units).
* `grh-lean`, https://github.com/lsernau/grh-lean, file `src/Lib/Adelic/Witt/WittTheorem.lean`
  (declaration `New.exists_unit_star_mul_self_eq`); Apache 2.0, Copyright 2026 Anthropic, PBC. The
  statement, under the `5040` condition, follows that declaration; the proof here, place by place
  through Hensel's lemma and the norm of a finite field, is independent of that code.
* `exists_isUnit_sub_star_integralAdeles` is ported from `leanprover-community/riemann-hypothesis`
  at commit `bc0e48a9c6` (Apache 2.0; it descends from `lsernau/grh-lean`), file
  `src/Lib/GaloisRep/Hilbert90/UnitaryGroups.lean` (`New.exists_isUnit_sub_star_Ô`), recast on
  Tau Ceti's `integralAdeles` and the `ζ₄`, `ζ₇` hypotheses.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing



namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

open Classical in
/-- At a split place `w`, a finite adele `y` equal to `a` at the first place of each split pair
`{v, conj v}` (for a well-ordering of the places) and to `1` at the second has
`(conj y * y)_w = a_w`, when `conj a = a`. -/
private theorem star_mul_apply_of_conjPlace_ne {a y : 𝔸ᶠ[E]} (ha : star a = a)
    (hy : ∀ v : HeightOneSpectrum (𝓞 E), v.conjPlace ≠ v →
      y v = if WellOrderingRel v v.conjPlace then a v else 1)
    {w : HeightOneSpectrum (𝓞 E)} (h : w.conjPlace ≠ w) : (star y * y) w = a w := by
  have h' : w.conjPlace.conjPlace ≠ w.conjPlace := by
    rw [HeightOneSpectrum.conjPlace_conjPlace]
    exact Ne.symm h
  rw [FiniteAdeleRing.mul_apply, star_apply_eq_adicCompletionCongr
    (HeightOneSpectrum.valuation_complexConj w), hy w h, hy _ h',
    HeightOneSpectrum.conjPlace_conjPlace]
  rcases trichotomous_of WellOrderingRel w w.conjPlace with hr | heq | hr
  · rw [ite_eq_left hr, ite_eq_right (asymm hr), map_one, one_mul]
  · exact absurd heq.symm h
  · rw [ite_eq_right (asymm hr), ite_eq_left hr, mul_one, ← star_apply_eq_adicCompletionCongr, ha]

/-- **Conjugation-fixed units of the integral finite adeles are norms.** Let `E` be a CM field in
which every finite place `w` with `conj w = w` lies over an odd prime and is unramified over the
maximal real subfield, that is `conj x - x ∉ w` for some integer `x`. Then every unit `u` of the
integral finite adeles `Ô` with `conj u = u` is `conj y * y` for a unit `y` of `Ô`. -/
theorem exists_star_mul_self_eq_of_forall_conjPlace_eq
    (h2 : ∀ w : HeightOneSpectrum (𝓞 E), w.conjPlace = w → (2 : 𝓞 E) ∉ w.asIdeal)
    (hne : ∀ w : HeightOneSpectrum (𝓞 E), w.conjPlace = w →
      ∃ x, ringOfIntegersComplexConj E x - x ∉ w.asIdeal)
    (u : (integralAdeles (𝓞 E) E)ˣ) (hu : star u = u) :
    ∃ y : (integralAdeles (𝓞 E) E)ˣ, star y * y = u := by
  classical
  set a : 𝔸ᶠ[E] := ((u : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) with ha
  have ha_mem (w : HeightOneSpectrum (𝓞 E)) : a w ∈ w.adicCompletionIntegers E :=
    mem_integralAdeles.1 (u : integralAdeles (𝓞 E) E).property w
  have hstar : star a = a := by
    rw [ha, ← coe_star_integralAdeles, ← Units.coe_star, hu]
  -- the components of `a` are units of the `O_w`
  have ha_one (w : HeightOneSpectrum (𝓞 E)) : Valued.v (a w) = 1 := by
    simpa only [coe_integralProj_apply] using
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.1
        (u.isUnit.map (integralProj E w))
  -- at the places fixed by conjugation, the local norms
  have hloc (w : HeightOneSpectrum (𝓞 E)) (h : w.conjPlace = w) :=
    HeightOneSpectrum.exists_adicCompletionCongr_mul_self_eq h (h2 w h) (hne w h)
      (ha_one w) (by rw [← star_apply_eq_adicCompletionCongr, hstar])
  choose z hz_mem hz using hloc
  -- the components of `y`: a local norm at `w = conj w`, and `u_w`, `1` on a split pair
  let Y (w : HeightOneSpectrum (𝓞 E)) : w.adicCompletionIntegers E :=
    if h : w.conjPlace = w then ⟨z w h, hz_mem w h⟩
    else if WellOrderingRel w w.conjPlace then ⟨a w, ha_mem w⟩ else 1
  have hY_fix {w : HeightOneSpectrum (𝓞 E)} (h : w.conjPlace = w) :
      (Y w : w.adicCompletion E) = z w h := by
    simp only [Y, h, ↓reduceDIte]
  set y : 𝔸ᶠ[E] := integralEmbedding Y
  have hy_apply (w : HeightOneSpectrum (𝓞 E)) : y w = Y w := integralEmbedding_apply Y w
  have hy_mem : y ∈ integralAdeles (𝓞 E) E := by
    rw [← SetLike.mem_coe, ← range_integralEmbedding]
    exact ⟨Y, rfl⟩
  -- `conj y * y = a`, place by place
  have hya : star y * y = a := by
    ext w : 1
    by_cases h : w.conjPlace = w
    · rw [FiniteAdeleRing.mul_apply, star_apply_eq_adicCompletionCongr
        (HeightOneSpectrum.valuation_complexConj_of_conjPlace_eq h), hy_apply, hY_fix h, hz]
    refine star_mul_apply_of_conjPlace_ne hstar (fun v hv ↦ ?_) h
    simp only [hy_apply, Y, hv, ↓reduceDIte]
    split_ifs <;> rfl
  -- `y` is a unit of `Ô`, since `conj y * y = u` is
  set y' : integralAdeles (𝓞 E) E := ⟨y, hy_mem⟩
  have hy' : star y' * y' = u := Subtype.ext hya
  have hunit : IsUnit y' := isUnit_of_mul_isUnit_right (hy' ▸ u.isUnit)
  exact ⟨hunit.unit, Units.ext (by rw [Units.val_mul, Units.coe_star, IsUnit.unit_spec, hy'])⟩

/-- **Conjugation-fixed units of the integral finite adeles are norms, under the `5040`
condition.** If the CM field `E` contains a primitive fourth and a primitive seventh root of unity
(for instance a primitive `5040`-th root of unity), every unit `u` of the integral finite adeles
`Ô` with `conj u = u` is `conj y * y` for a unit `y` of `Ô`. -/
theorem exists_star_mul_self_eq_of_isPrimitiveRoot {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (u : (integralAdeles (𝓞 E) E)ˣ) (hu : star u = u) :
    ∃ y : (integralAdeles (𝓞 E) E)ˣ, star y * y = u :=
  exists_star_mul_self_eq_of_forall_conjPlace_eq
    (fun w h ↦ (two_notMem_and_exists_sub_notMem_of_isPrimitiveRoot h₄ h₇ w.asIdeal
      (HeightOneSpectrum.map_asIdeal_of_conjPlace_eq h)).1)
    (fun w h ↦ (two_notMem_and_exists_sub_notMem_of_isPrimitiveRoot h₄ h₇ w.asIdeal
      (HeightOneSpectrum.map_asIdeal_of_conjPlace_eq h)).2)
    u hu

/-- **`-1` is a norm from the units of the integral finite adeles** of a CM field `E` containing a
primitive fourth and a primitive seventh root of unity: `conj ν * ν = -1` for a unit `ν` of `Ô`.
In `E` itself a nonzero norm `conj y * y` is totally positive, so `-1` is not one. -/
theorem exists_star_mul_self_eq_neg_one {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) : ∃ ν : (integralAdeles (𝓞 E) E)ˣ, star ν * ν = -1 :=
  exists_star_mul_self_eq_of_isPrimitiveRoot h₄ h₇ (-1)
    (Units.ext (by rw [Units.coe_star, Units.val_neg, Units.val_one, star_neg, star_one]))

/-- An integral finite idele of conjugate norm `-1` has the same norm in the finite adeles. -/
theorem coe_star_mul_self_eq_neg_one {ν : (integralAdeles (𝓞 E) E)ˣ}
    (hν : star ν * ν = -1) : star ((ν : _) : 𝔸ᶠ[E]) * ((ν : _) : 𝔸ᶠ[E]) = -1 := by
  simpa [coe_star_integralAdeles] using
    congrArg (fun u : (integralAdeles (𝓞 E) E)ˣ ↦ ((u : _) : 𝔸ᶠ[E])) hν

/-- Conjugation on the integral finite adeles `Ô` extends complex conjugation of the ring of
integers `𝓞 E`. -/
@[simp]
theorem star_algebraMap_integralAdeles (y : 𝓞 E) :
    star (algebraMap (𝓞 E) (integralAdeles (𝓞 E) E) y) =
      algebraMap (𝓞 E) (integralAdeles (𝓞 E) E) (ringOfIntegersComplexConj E y) := by
  apply Subtype.ext
  rw [coe_star_integralAdeles, coe_algebraMap_integralAdeles, coe_algebraMap_integralAdeles,
    ← algebraMap_complexConj]
  exact congrArg _ (coe_ringOfIntegersComplexConj (K := E) y).symm

/-- If the CM field `E` contains a primitive fourth and a primitive seventh root of unity, some
integral finite adele `c` has `c - conj c` invertible in the integral finite adeles `Ô`. -/
theorem exists_isUnit_sub_star_integralAdeles {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) : ∃ c : integralAdeles (𝓞 E) E, IsUnit (c - star c) := by
  -- the roots of unity lie in `𝓞 E`
  obtain ⟨i, rfl⟩ : ∃ i : 𝓞 E, (i : E) = ζ₄ := ⟨⟨ζ₄, h₄.isIntegral (by norm_num)⟩, rfl⟩
  obtain ⟨η, rfl⟩ : ∃ η : 𝓞 E, (η : E) = ζ₇ := ⟨⟨ζ₇, h₇.isIntegral (by norm_num)⟩, rfl⟩
  replace h₄ := h₄.of_map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 E) E)
  replace h₇ := h₇.of_map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 E) E)
  have hi : i ^ 2 = -1 := (h₄.pow (by norm_num) (by norm_num : 4 = 2 * 2)).eq_neg_one_of_two_right
  -- `y = i * α` for the Gauss period `α`, with `α + conj α = 1`, has `y - conj y = i`
  set α := -(η + η ^ 2 + η ^ 4)
  have hadd := (add_eq_one_and_mul_eq_two_of_isPrimitiveRoot_seven h₇).1
  have hsub : i * α - ringOfIntegersComplexConj E (i * α) = i := by
    rw [map_mul, ringOfIntegersComplexConj_eq_neg_of_sq_eq_neg_one hi]
    linear_combination i * hadd
  have hunit : IsUnit (i * α - ringOfIntegersComplexConj E (i * α)) := by
    rw [hsub]
    exact .of_mul_eq_one (-i) (by linear_combination -hi)
  refine ⟨algebraMap (𝓞 E) (integralAdeles (𝓞 E) E) (i * α), ?_⟩
  simpa only [star_algebraMap_integralAdeles, map_sub] using
    hunit.map (algebraMap (𝓞 E) (integralAdeles (𝓞 E) E))

end NumberField.IsCMField
