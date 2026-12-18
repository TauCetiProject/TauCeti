/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteArtinMap
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic

/-!
# Galois characters that come from `U(1)`

Let `E` be a CM field, with complex conjugation `x ↦ star x` acting on the finite ideles
`𝔸_{E,f}^×`, write `conj S` for the image of a set `S` of finite places of `E` under complex
conjugation, and let `Art_E : 𝔸_{E,f}^× → G_E^ab` be the global Artin map on finite ideles
(`TauCeti.ClassFieldTheory.finiteIdeleArtinMap`). For sets `S`, `I` of finite places of `E`, a
homomorphism `χ : G_E → C` to a commutative monoid *comes from `U(1)`* if it is locally constant
and `χ(g) = η(x / star x)` whenever `g` represents `Art_E(x)`, for a character `η` of the finite
ideles that is trivial on the principal ideles `Eˣ` and on the finite ideles that are units off
`S ∪ conj S` and congruent to `1` at the places of `I` off `S ∪ conj S`. The map `x ↦ x / star x`
takes the finite ideles to the finite adelic points of the norm-one torus `U(1)` of `E/E⁺`, whence
the name.

The condition depends on `S` only through `T = S ∪ conj S`, and on `I` only through `I \ T`; it
gets weaker as `T` shrinks and as `I \ T` grows (`TauCeti.GaloisRep.IsFromU1.mono`). The characters
that come from `U(1)` for given `S`, `I` are closed under products
(`TauCeti.GaloisRep.IsFromU1.mul`).

## Main definitions

* `TauCeti.GaloisRep.IsFromU1 S I χ`: the Galois character `χ` comes from `U(1)` for `S`, `I`.

## Main results

* `TauCeti.GaloisRep.isFromU1_iff`: the defining conditions, as a rewrite rule.
* `TauCeti.GaloisRep.IsFromU1.one`, `TauCeti.GaloisRep.IsFromU1.mul`: the trivial character comes
  from `U(1)`, and so does a product of characters that come from `U(1)`;
  `TauCeti.GaloisRep.IsFromU1.pow`: so do their powers.
* `TauCeti.GaloisRep.IsFromU1.apply_mul_apply_eq_one_of_star`: `χ(g) χ(g') = 1` when `g`, `g'`
  represent `Art_E(x)` and `Art_E(star x)`.
* `TauCeti.GaloisRep.IsFromU1.apply_eq_one_of_div_star_eq_mul`: such a character is trivial on
  `Art_E(x)` when `x / star x` is a principal idele times a unit off `S ∪ conj S` that is `≡ 1` at
  the places of `I` outside `S ∪ conj S`; the two special cases are
  `TauCeti.GaloisRep.IsFromU1.apply_eq_one_of_div_star_mem_range`,
  `TauCeti.GaloisRep.IsFromU1.apply_eq_one_of_div_star_mem_of_congr_one` (`x / star x` principal,
  or a unit off `S ∪ conj S` that is `≡ 1` at the places of `I` outside `S ∪ conj S`).
* `TauCeti.GaloisRep.IsFromU1.apply_eq_one_of_star_eq`: a character that comes from `U(1)` is
  trivial on the Artin image of every finite idele fixed by complex conjugation.
* `TauCeti.GaloisRep.IsFromU1.mono`: monotonicity in `S ∪ conj S` and in `I \ (S ∪ conj S)`, with
  the special cases `TauCeti.GaloisRep.IsFromU1.anti_left` (in `S`) and
  `TauCeti.GaloisRep.IsFromU1.mono_right` (in `I`).

## Implementation notes

`G_E` is Mathlib's `Field.absoluteGaloisGroup E`, the automorphisms of `AlgebraicClosure E`, as
this is the group whose abelianization `finiteIdeleArtinMap` takes values in. Constructions stated
for a general algebraic closure `Ω` of `E`, such as `TauCeti.GaloisRep.inertiaAbove E Ω T` (the
union of the inertia groups at the places of `Ω` above a set `T` of finite places of `E`) and the
Selmer modules, specialize to `Ω = AlgebraicClosure E`, which puts them on the same Galois group
as these characters. The set `S ∪ conj S` is written `S ∪ conjPlace ⁻¹' S`, the finite ideles that
are units off it are `IsDedekindDomain.FiniteAdeleRing.sIntegralUnits`, and the congruence
`≡ 1` at a place `w` is membership of the `w`-coordinate in the principal unit group of the
valuation subring of `E_w`.

The predicate does not depend on the normalization of the Artin map, nor on writing `x / star x`
instead of `star x / x`: precomposing `η` with inversion, a homomorphism as `(𝔸ᶠ[E])ˣ` is
commutative, preserves both triviality conditions, and gives the witness after switching either
the normalization of the Artin map or the order of the quotient (`star x / x` for `x / star x`).
The map `x ↦ x / star x` lands in the norm-one ideles (compare
`TauCeti.GlobalNumberFields.ideleDivConj`).

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter V, §5.

## Provenance

The predicate, its name and the docstrings of its two fields follow `New.IsFromU1` in
`grh/src/Lib/GaloisRep/Main/SelmerModules.lean` of grh-lean (https://github.com/lsernau/grh-lean,
commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC):
The field docstrings are reused nearly verbatim. The statement is adapted to Tau Ceti's
`finiteIdeleArtinMap` on `Field.absoluteGaloisGroup E`, the star structure on the finite adeles of
a CM field, `sIntegralUnits` and principal unit groups; the API lemmas are new.
-/

public section

open IsDedekindDomain NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GaloisRep

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {C : Type*} [CommMonoid C]

/-- **Galois characters that come from `U(1)`.** For sets `S`, `I` of finite places of a CM
field `E`, the character `χ : G_E → C` comes from `U(1)` if it is locally constant and
`χ(g) = η(x / star x)` whenever `g` represents `Art_E(x)`, for a character `η` of the finite ideles
that is trivial on `Eˣ` and on the finite ideles that are units off `S ∪ conj S` and `≡ 1` at the
places of `I` off `S ∪ conj S`. -/
@[mk_iff]
structure IsFromU1 (S I : Set (HeightOneSpectrum (𝓞 E)))
    (χ : Field.absoluteGaloisGroup E →* C) : Prop where
  /-- `χ` is locally constant. -/
  isLocallyConstant : IsLocallyConstant χ
  /-- `χ(Art_E x) = η(x / star x)` for a character `η` of the finite ideles that is trivial on `Eˣ`
  and on the finite ideles that are units off `S ∪ conj S` and `≡ 1` at the places of `I` off
  `S ∪ conj S`. -/
  exists_ideleChar : ∃ η : (𝔸ᶠ[E])ˣ →* C,
    (∀ x : Eˣ, η (FiniteAdeleRing.unitEmbedding (𝓞 E) E x) = 1) ∧
    (∀ a ∈ FiniteAdeleRing.sIntegralUnits (𝓞 E) E (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S),
      (∀ w ∈ I \ (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S), FiniteAdeleRing.unitsProj E w a ∈
        (Valued.v (R := w.adicCompletion E)).valuationSubring.principalUnitGroup) → η a = 1) ∧
    ∀ (x : (𝔸ᶠ[E])ˣ) (g : Field.absoluteGaloisGroup E),
      (g : Field.absoluteGaloisGroupAbelianization E) =
        TauCeti.ClassFieldTheory.finiteIdeleArtinMap E x → χ g = η (x / star x)

/-- `IsFromU1 S I χ` holds iff `χ` is locally constant and there is a character `η` of the finite
ideles, trivial on `Eˣ` and on the finite ideles that are units off `S ∪ conj S` and `≡ 1` at the
places of `I` off `S ∪ conj S`, with `χ(g) = η(x / star x)` whenever `g` represents `Art_E(x)`. -/
add_decl_doc isFromU1_iff

namespace IsFromU1

variable {S S' I I' : Set (HeightOneSpectrum (𝓞 E))} {χ χ' : Field.absoluteGaloisGroup E →* C}

/-- **Monotonicity.** A character that comes from `U(1)` for `S'`, `I'` comes from `U(1)` for
`S`, `I` whenever `T = S ∪ conj S ⊆ T' = S' ∪ conj S'` and `I' \ T' ⊆ I \ T`: the idele character
for `S'`, `I'` is trivial on more ideles. -/
theorem mono
    (hS : S ∪ HeightOneSpectrum.conjPlace ⁻¹' S ⊆ S' ∪ HeightOneSpectrum.conjPlace ⁻¹' S')
    (hI : I' \ (S' ∪ HeightOneSpectrum.conjPlace ⁻¹' S') ⊆
      I \ (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S))
    (h : IsFromU1 S' I' χ) : IsFromU1 S I χ := by
  obtain ⟨η, h₁, h₂, h₃⟩ := h.exists_ideleChar
  exact ⟨h.isLocallyConstant, η, h₁, fun a ha hw ↦
    h₂ a (FiniteAdeleRing.sIntegralUnits_mono (𝓞 E) E hS ha) fun w hw' ↦ hw w (hI hw'), h₃⟩

/-- A character that comes from `U(1)` for a set `S'` comes from `U(1)` for every `S ⊆ S'`: the
idele character for `S'` is trivial on more ideles. -/
theorem anti_left (hS : S ⊆ S') (h : IsFromU1 S' I χ) : IsFromU1 S I χ := by
  have hT := Set.union_subset_union hS (Set.preimage_mono (f := HeightOneSpectrum.conjPlace) hS)
  exact h.mono hT (Set.sdiff_subset_sdiff_right hT)

/-- A character that comes from `U(1)` for a set `I` comes from `U(1)` for every `I' ⊇ I`: more
congruence conditions cut out fewer ideles. -/
theorem mono_right (hI : I ⊆ I') (h : IsFromU1 S I χ) : IsFromU1 S I' χ :=
  h.mono subset_rfl (Set.sdiff_subset_sdiff_left hI)

variable (S I) in
/-- The trivial character comes from `U(1)`, through the trivial idele character. -/
@[simp]
theorem one : IsFromU1 S I (1 : Field.absoluteGaloisGroup E →* C) :=
  ⟨(IsLocallyConstant.one : IsLocallyConstant (1 : Field.absoluteGaloisGroup E → C)), 1,
    fun _ ↦ MonoidHom.one_apply _, fun _ _ _ ↦ MonoidHom.one_apply _,
    fun _ _ _ ↦ by simp only [MonoidHom.one_apply]⟩

/-- A product of characters that come from `U(1)` comes from `U(1)`, through the product of the
idele characters. -/
theorem mul (h : IsFromU1 S I χ) (h' : IsFromU1 S I χ') : IsFromU1 S I (χ * χ') := by
  obtain ⟨η, h₁, h₂, h₃⟩ := h.exists_ideleChar
  obtain ⟨η', h₁', h₂', h₃'⟩ := h'.exists_ideleChar
  refine ⟨h.isLocallyConstant.mul h'.isLocallyConstant, η * η', fun x ↦ ?_,
    fun a ha hI ↦ ?_, fun x g hg ↦ ?_⟩
  · simp [h₁ x, h₁' x]
  · simp [h₂ a ha hI, h₂' a ha hI]
  · simp [h₃ x g hg, h₃' x g hg]

/-- A power of a character that comes from `U(1)` comes from `U(1)`. -/
theorem pow (h : IsFromU1 S I χ) (n : ℕ) : IsFromU1 S I (χ ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using one S I
  | succ n ih => simpa only [pow_succ] using ih.mul h

/-- The values of a character that comes from `U(1)` on representatives `g`, `g'` of `Art_E(x)`
and `Art_E(star x)` are inverse to each other: they are `η(x / star x)` and `η(star x / x)`. -/
theorem apply_mul_apply_eq_one_of_star (h : IsFromU1 S I χ) {x : (𝔸ᶠ[E])ˣ}
    {g g' : Field.absoluteGaloisGroup E}
    (hg : (g : Field.absoluteGaloisGroupAbelianization E) =
      TauCeti.ClassFieldTheory.finiteIdeleArtinMap E x)
    (hg' : (g' : Field.absoluteGaloisGroupAbelianization E) =
      TauCeti.ClassFieldTheory.finiteIdeleArtinMap E (star x)) :
    χ g * χ g' = 1 := by
  obtain ⟨η, -, -, h₃⟩ := h.exists_ideleChar
  rw [h₃ x g hg, h₃ _ g' hg', star_star]
  exact map_mul_eq_one η (by simp)

/-- If `x / star x` is a principal idele times a finite idele `a` that is a unit off `S ∪ conj S`
and `≡ 1` at the places of `I` off `S ∪ conj S`, a character that comes from `U(1)` is trivial on
`Art_E(x)`: the idele character is trivial on both factors. Such `a` form a subgroup and
`(𝔸ᶠ[E])ˣ` is commutative, so these products make up the subgroup generated by the principal
ideles and such `a`. -/
theorem apply_eq_one_of_div_star_eq_mul (h : IsFromU1 S I χ) {x a : (𝔸ᶠ[E])ˣ} {y : Eˣ}
    (ha : a ∈ FiniteAdeleRing.sIntegralUnits (𝓞 E) E (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S))
    (haI : ∀ w ∈ I \ (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S),
      FiniteAdeleRing.unitsProj E w a ∈
        (Valued.v (R := w.adicCompletion E)).valuationSubring.principalUnitGroup)
    (hx : x / star x = FiniteAdeleRing.unitEmbedding (𝓞 E) E y * a)
    {g : Field.absoluteGaloisGroup E}
    (hg : (g : Field.absoluteGaloisGroupAbelianization E) =
      TauCeti.ClassFieldTheory.finiteIdeleArtinMap E x) :
    χ g = 1 := by
  obtain ⟨η, h₁, h₂, h₃⟩ := h.exists_ideleChar
  rw [h₃ x g hg, hx, map_mul, h₁ y, h₂ a ha haI, one_mul]

/-- If `x / star x` is principal, a character that comes from `U(1)` is trivial on `Art_E(x)`: the
idele character is trivial on `Eˣ`. -/
theorem apply_eq_one_of_div_star_mem_range (h : IsFromU1 S I χ) {x : (𝔸ᶠ[E])ˣ}
    (hx : x / star x ∈ (FiniteAdeleRing.unitEmbedding (𝓞 E) E).range)
    {g : Field.absoluteGaloisGroup E}
    (hg : (g : Field.absoluteGaloisGroupAbelianization E) =
      TauCeti.ClassFieldTheory.finiteIdeleArtinMap E x) :
    χ g = 1 := by
  obtain ⟨y, hy⟩ := MonoidHom.mem_range.mp hx
  exact h.apply_eq_one_of_div_star_eq_mul (a := 1) (one_mem _)
    (fun w _ ↦ by rw [map_one]; exact one_mem _) (by rw [mul_one, hy]) hg

/-- A character that comes from `U(1)` is trivial on the Artin image of every finite idele fixed
by complex conjugation, since then `x / star x = 1` is principal. -/
theorem apply_eq_one_of_star_eq (h : IsFromU1 S I χ) {x : (𝔸ᶠ[E])ˣ} (hx : star x = x)
    {g : Field.absoluteGaloisGroup E}
    (hg : (g : Field.absoluteGaloisGroupAbelianization E) =
      TauCeti.ClassFieldTheory.finiteIdeleArtinMap E x) :
    χ g = 1 :=
  h.apply_eq_one_of_div_star_mem_range (by rw [hx, div_self']; exact one_mem _) hg

/-- If `x / star x` is a unit off `S ∪ conj S` and `≡ 1` at the places of `I` off `S ∪ conj S`, a
character that comes from `U(1)` is trivial on `Art_E(x)`: the idele character is trivial there. -/
theorem apply_eq_one_of_div_star_mem_of_congr_one (h : IsFromU1 S I χ) {x : (𝔸ᶠ[E])ˣ}
    (hx : x / star x ∈
      FiniteAdeleRing.sIntegralUnits (𝓞 E) E (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S))
    (hI : ∀ w ∈ I \ (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S),
      FiniteAdeleRing.unitsProj E w (x / star x) ∈
        (Valued.v (R := w.adicCompletion E)).valuationSubring.principalUnitGroup)
    {g : Field.absoluteGaloisGroup E}
    (hg : (g : Field.absoluteGaloisGroupAbelianization E) =
      TauCeti.ClassFieldTheory.finiteIdeleArtinMap E x) :
    χ g = 1 := by
  exact h.apply_eq_one_of_div_star_eq_mul (y := 1) hx hI (by rw [map_one, one_mul]) hg

end IsFromU1

end TauCeti.GaloisRep
