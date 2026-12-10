/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteArtinMap
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup

/-!
# Galois characters that come from `U(1)`

Let `E` be a CM field, with complex conjugation `x ↦ x̄` acting on the finite ideles `𝔸_{E,f}^×`
as `star`, and let `Art_E : 𝔸_{E,f}^× → G_E^ab` be the global Artin map on finite ideles
(`TauCeti.ClassFieldTheory.finiteIdeleArtinMap`). For sets `S`, `I` of finite places of `E`, a
homomorphism `χ : G_E → C` to a commutative monoid *comes from `U(1)`* if it is locally constant
and `χ(g) = η(x / x̄)` whenever `g` represents `Art_E(x)`, for a character `η` of the finite ideles
that is trivial on the principal ideles `Eˣ` and on the finite ideles that are units off `S ∪ S̄`
and congruent to `1` at the places of `I` off `S ∪ S̄`. The map `x ↦ x / x̄` takes the finite
ideles to the finite adelic points of the norm-one torus `U(1)` of `E/E⁺`, whence the name.

The condition gets stronger as `S` grows (`TauCeti.GaloisRep.IsFromU1.anti_left`) and weaker
as `I` grows (`TauCeti.GaloisRep.IsFromU1.mono_right`), and the characters that come from `U(1)`
for given `S`, `I` are closed under products (`TauCeti.GaloisRep.IsFromU1.mul`).

## Main definitions

* `TauCeti.GaloisRep.IsFromU1 S I χ`: the Galois character `χ` comes from `U(1)` for `S`, `I`.

## Main results

* `TauCeti.GaloisRep.IsFromU1.one`, `TauCeti.GaloisRep.IsFromU1.mul`: the trivial character comes
  from `U(1)`, and so does a product of characters that come from `U(1)`.
* `TauCeti.GaloisRep.IsFromU1.apply_eq_one_of_star_eq`: a character that comes from `U(1)` is
  trivial on the Artin image of every finite idele fixed by complex conjugation.
* `TauCeti.GaloisRep.IsFromU1.apply_eq_one_of_div_star_eq_unitEmbedding`,
  `TauCeti.GaloisRep.IsFromU1.apply_eq_one_of_div_star_mem`: such a character is trivial on
  `Art_E(x)` when `x / x̄` is principal, or is a unit off `S ∪ S̄` that is `≡ 1` at `I`.
* `TauCeti.GaloisRep.IsFromU1.anti_left`, `TauCeti.GaloisRep.IsFromU1.mono_right`:
  monotonicity in `S` and in `I`.

## Implementation notes

`G_E` is Mathlib's `Field.absoluteGaloisGroup E`, the automorphisms of `AlgebraicClosure E`, as
this is the group whose abelianization `finiteIdeleArtinMap` takes values in; the places of
`AlgebraicClosure E` above a finite place of `E` and their inertia groups are those of
`TauCeti.GaloisRep.inertiaAbove E (AlgebraicClosure E)`. The set `S ∪ S̄` is written
`S ∪ conjPlace ⁻¹' S`, and the finite ideles that are units off it are
`IsDedekindDomain.FiniteAdeleRing.sIntegralUnits`.

The predicate does not depend on the normalization of the Artin map, nor on writing `x / x̄`
instead of `x̄ / x`: `η` and `η ∘ (·)⁻¹` satisfy the same conditions, since `(𝔸ᶠ[E])ˣ` is
commutative. The map `x ↦ x / x̄` lands in the norm-one ideles (compare
`TauCeti.GlobalNumberFields.ideleDivConj`). Consumers stated for a general `Ω`, such as the
Selmer modules, take `Ω = AlgebraicClosure E`.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter V, §5.

## Provenance

The predicate and its name follow `New.IsFromU1` (`src/Lib/GaloisRep/Main/SelmerModules.lean`)
in grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
**Adapted, not copied**: it is stated here with Tau Ceti's `finiteIdeleArtinMap` on
`Field.absoluteGaloisGroup E`, the star structure on the finite adeles of a CM field, and
`sIntegralUnits`; the API lemmas are new.
-/

public section

open IsDedekindDomain NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GaloisRep

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {C : Type*} [CommMonoid C]

/-- **Galois characters that come from `U(1)`.** For sets `S`, `I` of finite places of a CM
field `E`, the character `χ : G_E → C` comes from `U(1)` if it is locally constant and
`χ(g) = η(x / x̄)` whenever `g` represents `Art_E(x)`, for a character `η` of the finite ideles
that is trivial on `Eˣ` and on the finite ideles that are units off `S ∪ S̄` and `≡ 1` at the
places of `I` off `S ∪ S̄`. -/
structure IsFromU1 (S I : Set (HeightOneSpectrum (𝓞 E)))
    (χ : Field.absoluteGaloisGroup E →* C) : Prop where
  /-- `χ` is locally constant. -/
  isLocallyConstant : IsLocallyConstant χ
  /-- `χ(Art_E x) = η(x / x̄)` for a character `η` of the finite ideles that is trivial on `Eˣ`
  and on the finite ideles that are units off `S ∪ S̄` and `≡ 1` at the places of `I` off
  `S ∪ S̄`. -/
  exists_ideleChar : ∃ η : (𝔸ᶠ[E])ˣ →* C,
    (∀ x : Eˣ, η (FiniteAdeleRing.unitEmbedding (𝓞 E) E x) = 1) ∧
    (∀ a ∈ FiniteAdeleRing.sIntegralUnits (𝓞 E) E (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S),
      (∀ w ∈ I \ (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S),
        Valued.v ((a : 𝔸ᶠ[E]) w - 1) < 1) → η a = 1) ∧
    ∀ (x : (𝔸ᶠ[E])ˣ) (g : Field.absoluteGaloisGroup E),
      (g : Field.absoluteGaloisGroupAbelianization E) =
        TauCeti.ClassFieldTheory.finiteIdeleArtinMap E x → χ g = η (x / star x)

namespace IsFromU1

variable {S S' I I' : Set (HeightOneSpectrum (𝓞 E))} {χ χ' : Field.absoluteGaloisGroup E →* C}

/-- A character that comes from `U(1)` for a set `S'` comes from `U(1)` for every `S ⊆ S'`: the
idele character for `S'` is trivial on more ideles. -/
theorem anti_left (hS : S ⊆ S') (h : IsFromU1 S' I χ) : IsFromU1 S I χ := by
  obtain ⟨η, h₁, h₂, h₃⟩ := h.exists_ideleChar
  have hSS : S ∪ HeightOneSpectrum.conjPlace ⁻¹' S ⊆
      S' ∪ HeightOneSpectrum.conjPlace ⁻¹' S' :=
    Set.union_subset_union hS (Set.preimage_mono hS)
  refine ⟨h.isLocallyConstant, η, h₁, fun a ha hI ↦ h₂ a ?_ ?_, h₃⟩
  · exact FiniteAdeleRing.sIntegralUnits_mono (𝓞 E) E hSS ha
  · exact fun w hw ↦ hI w ⟨hw.1, fun hw' ↦ hw.2 (hSS hw')⟩

/-- A character that comes from `U(1)` for a set `I` comes from `U(1)` for every `I' ⊇ I`: more
congruence conditions cut out fewer ideles. -/
theorem mono_right (hI : I ⊆ I') (h : IsFromU1 S I χ) : IsFromU1 S I' χ := by
  obtain ⟨η, h₁, h₂, h₃⟩ := h.exists_ideleChar
  exact ⟨h.isLocallyConstant, η, h₁,
    fun a ha hw ↦ h₂ a ha fun w hw' ↦ hw w ⟨hI hw'.1, hw'.2⟩, h₃⟩

variable (S I) in
/-- The trivial character comes from `U(1)`, through the trivial idele character. -/
theorem one : IsFromU1 S I (1 : Field.absoluteGaloisGroup E →* C) :=
  ⟨IsLocallyConstant.const 1, 1, fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- A product of characters that come from `U(1)` comes from `U(1)`, through the product of the
idele characters. -/
theorem mul (h : IsFromU1 S I χ) (h' : IsFromU1 S I χ') : IsFromU1 S I (χ * χ') := by
  obtain ⟨η, h₁, h₂, h₃⟩ := h.exists_ideleChar
  obtain ⟨η', h₁', h₂', h₃'⟩ := h'.exists_ideleChar
  refine ⟨h.isLocallyConstant.mul h'.isLocallyConstant, η * η', fun x ↦ ?_,
    fun a ha hI ↦ ?_, fun x g hg ↦ ?_⟩
  · rw [MonoidHom.mul_apply, h₁ x, h₁' x, mul_one]
  · rw [MonoidHom.mul_apply, h₂ a ha hI, h₂' a ha hI, mul_one]
  · rw [MonoidHom.mul_apply, MonoidHom.mul_apply, h₃ x g hg, h₃' x g hg]

/-- A character that comes from `U(1)` is *anticyclotomic*: it is trivial on the Artin image of
every finite idele fixed by complex conjugation, since then `x / x̄ = 1`. -/
theorem apply_eq_one_of_star_eq (h : IsFromU1 S I χ) {x : (𝔸ᶠ[E])ˣ} (hx : star x = x)
    {g : Field.absoluteGaloisGroup E}
    (hg : (g : Field.absoluteGaloisGroupAbelianization E) =
      TauCeti.ClassFieldTheory.finiteIdeleArtinMap E x) :
    χ g = 1 := by
  obtain ⟨η, -, -, h₃⟩ := h.exists_ideleChar
  rw [h₃ x g hg, hx, div_self', map_one]

/-- If `x / x̄` is principal, a character that comes from `U(1)` is trivial on `Art_E(x)`: the
idele character is trivial on `Eˣ`. -/
theorem apply_eq_one_of_div_star_eq_unitEmbedding (h : IsFromU1 S I χ) {x : (𝔸ᶠ[E])ˣ} {y : Eˣ}
    (hxy : x / star x = FiniteAdeleRing.unitEmbedding (𝓞 E) E y) {g : Field.absoluteGaloisGroup E}
    (hg : (g : Field.absoluteGaloisGroupAbelianization E) =
      TauCeti.ClassFieldTheory.finiteIdeleArtinMap E x) :
    χ g = 1 := by
  obtain ⟨η, h₁, -, h₃⟩ := h.exists_ideleChar
  rw [h₃ x g hg, hxy, h₁ y]

/-- If `x / x̄` is a unit off `S ∪ S̄` and `≡ 1` at the places of `I` off `S ∪ S̄`, a character
that comes from `U(1)` is trivial on `Art_E(x)`: the idele character is trivial there. -/
theorem apply_eq_one_of_div_star_mem (h : IsFromU1 S I χ) {x : (𝔸ᶠ[E])ˣ}
    (hx : x / star x ∈
      FiniteAdeleRing.sIntegralUnits (𝓞 E) E (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S))
    (hI : ∀ w ∈ I \ (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S),
      Valued.v (((x / star x : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) w - 1) < 1)
    {g : Field.absoluteGaloisGroup E}
    (hg : (g : Field.absoluteGaloisGroupAbelianization E) =
      TauCeti.ClassFieldTheory.finiteIdeleArtinMap E x) :
    χ g = 1 := by
  obtain ⟨η, -, h₂, h₃⟩ := h.exists_ideleChar
  rw [h₃ x g hg, h₂ _ hx hI]

end IsFromU1

end TauCeti.GaloisRep
