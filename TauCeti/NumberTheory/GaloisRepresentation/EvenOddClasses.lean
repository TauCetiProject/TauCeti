/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import TauCeti.FieldTheory.KrullTopology
public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.Module
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import TauCeti.Algebra.Module.ZMod.Dual
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.NumberTheory.Padics.Module
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Even and odd classes in the Tate twists of a CM field

Let `E` be a CM field inside a field `Ω`, `G_E = Gal(Ω/E)`, `ℓ` a prime and `cyc` the `ℓ`-adic
cyclotomic character of `G_E` (Mathlib's `cyclotomicCharacter Ω ℓ`). Mathlib defines `cyc` for
every field, as the trivial character when `Ω` lacks the roots of unity of some `ℓ`-power order, so
the Tate twists, the local set above `ℓ` and the classes below assume that `Ω` contains all of them
(`∀ i, HasEnoughRootsOfUnity Ω (ℓ ^ i)`), as an algebraically closed `Ω` does, its characteristic
being `0`. Let `c` be a ring automorphism of `Ω` restricting to the complex conjugation of `E`, for
instance a complex conjugation of `Ω`; then `g ↦ g^c = c g c⁻¹` is an automorphism of the
topological group `G_E` (`RingEquiv.algAutCongr` along `c` and the conjugation of `E`, continuous
by `RingEquiv.continuous_algAutCongr`), and `cyc(g^c) = cyc(g)`. For a `ℤ_ℓ`-algebra `O` and
`e ≥ 0`, `G_E` acts on the Tate twist `(O/ℓ^ν)(−e)` through the character `cyc^{−e}`
(`TauCeti.GaloisRep.tateTwistChar`). A place `v` of `E` *lies above* `ℓ` when `ℓ ∈ v`, and
`conj S` is the set of conjugates of a set `S` of finite places.

* The **even classes** `Ev_e(O, S, ν)` (`TauCeti.GaloisRep.evenClasses`) are the locally constant
  cocycles `z : G_E → (O/ℓ^ν)(−e)` unramified outside the places above `ℓ` and `S ∪ conj S`,
  vanishing on the elements of the decomposition groups above `ℓ` with `cyc = 1`
  (`TauCeti.GaloisRep.cyclotomicKerAbove`), with `z(g^c) = z(g)`.
* The **odd classes** `Sha_e(O, ν)` (`TauCeti.GaloisRep.shaOdd`) are the locally constant cocycles
  in `(O/ℓ^ν)(−e)` unramified outside `ℓ`, vanishing on the local set above `ℓ` (the inertia groups
  above `ℓ` if `e = 0`, the elements of the decomposition groups above `ℓ` with `cyc = 1`
  otherwise) and, if `e ≠ 0`, with `z(g^c) = −z(g)`. For `e = 0` they are the everywhere
  unramified homomorphisms `G_E → O/ℓ^ν`. This is the odd module of the Tate twists of the CM
  field `E`, for any `ℤ_ℓ`-algebra `O`.

Both are modules of cocycles, not of classes modulo coboundaries, and both are Selmer modules of
cocycles (`TauCeti.cocycleSelmerModule`): the parity conditions are the eigen-relations
(`TauCeti.cocycleEigenRelations`) of `g ↦ g^c` for `1` and `−1`. So the general theory of these
modules, such as functoriality in the coefficients and the comparison of the coefficients `O/a` and
`K/O`, applies to them.

Let `z` be a cocycle with the local conditions of the even classes and `c` an involution. Its even
part `z + z ∘ (g ↦ g^c)` is an even class, and its odd part `z − z ∘ (g ↦ g^c)` is an odd class
when `S = ∅` and `e ≠ 0`. The two parts add up to `2 • z`, not to `z`: only when `2` is invertible
on the coefficients, for instance when `ℓ` is odd, do their halves split `z` into an even and an odd
cocycle. Finally, the additive maps `u : O/ℓ^ν → ℤ/ℓ^ν` turn a cocycle for `cyc^{−e}` into
cocycles for `cyc^{−e} mod ℓ^ν`, and they detect the elements of `O/ℓ^ν`.

## Main definitions

* `TauCeti.GaloisRep.tateTwistChar ℓ E Ω Λ e`: the character `cyc^{−e}` of `G_E` with values in a
  `ℤ_ℓ`-algebra `Λ`, by which `G_E` acts on `Λ(−e)`, for `Ω` containing the roots of unity of
  `ℓ`-power order.
* `TauCeti.GaloisRep.cyclotomicKerAbove ℓ E Ω`: the elements of the decomposition groups at the
  places of `Ω` above `ℓ` with trivial cyclotomic character.
* `TauCeti.GaloisRep.evenClasses ℓ hc O e ν S`: the even classes `Ev_e(O, S, ν)`, where `hc`
  says that `c` restricts to the complex conjugation of `E`.
* `TauCeti.GaloisRep.shaOdd ℓ hc O e ν`: the odd classes `Sha_e(O, ν)`.

## Main results

* `TauCeti.GaloisRep.tateTwistChar_algAutCongr`: conjugation preserves the Tate twists.
* `TauCeti.GaloisRep.algAutCongr_mem_cyclotomicKerAbove`: conjugation preserves the local set
  above `ℓ`.
* `TauCeti.GaloisRep.mem_evenClasses_iff`, `TauCeti.GaloisRep.evenClasses_mono`: the defining
  conditions of the even classes, and monotonicity in `S`.
* `TauCeti.GaloisRep.mem_shaOdd_zero_iff`, `TauCeti.GaloisRep.mem_shaOdd_iff_of_ne_zero`: the
  defining conditions of the odd classes; for `e = 0` they are the everywhere unramified
  homomorphisms.
* `TauCeti.GaloisRep.add_comp_algAutCongr_mem_evenClasses`: the even part of a cocycle with the
  local conditions of `Ev_e(O, S, ν)` is an even class.
* `TauCeti.GaloisRep.sub_comp_algAutCongr_mem_shaOdd`: for `e ≠ 0`, the odd part of a cocycle
  unramified outside `ℓ` with the local condition above `ℓ` is an odd class.
* `TauCeti.GaloisRep.eq_zero_of_forall_cocycle_comp_apply_eq_zero`: for a cocycle `z` in
  `(O/ℓ^ν)(−e)`, an element of `O/ℓ^ν` killed by every additive `u : O/ℓ^ν → ℤ/ℓ^ν` for which
  `u ∘ z` is a cocycle for `cyc^{−e} mod ℓ^ν` is zero.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics 83,
  Springer, 1997: the decomposition of modules over CM fields into their plus and minus parts under
  complex conjugation.
* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Princeton University Press, 2000,
  Chapter 1: Selmer groups defined by local conditions.

## Provenance

The definitions and the even part follow the statements of `New.Selmer.evenClasses`,
`New.Selmer.shaOdd`, `New.Selmer.add_conjGal_mem_evenClasses` and
`New.Selmer.eq_zero_of_forall_mem_Z1_of_mem_evenClasses` (files
`src/New/Congruences/FirstOrder/EvenClasses.lean`,
`src/New/Congruences/FirstOrder/TateTwistCocycles.lean` and
`src/Lib/GaloisRep/Main/SelmerModules.lean`) in grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC). **Adapted, not copied**: here `Ω` is any field
containing `E` and the roots of unity of `ℓ`-power order, `c` any ring automorphism of `Ω`
restricting to the conjugation of `E`, `O` any `ℤ_ℓ`-algebra, the parity conditions are relations
of a Selmer module of cocycles, the even part needs no condition on `e`, and the detection
statement holds for any cocycle.
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField

namespace TauCeti.GaloisRep

section TateTwist

variable (ℓ : ℕ) [Fact ℓ.Prime] (E Ω : Type*) [Field E] [Field Ω] [Algebra E Ω]
  (Λ : Type*) [Semiring Λ] [Algebra ℤ_[ℓ] Λ]

/-- **The character of the Tate twist `Λ(−e)`**: `g ↦ cyc(g)^{−e}`, for the `ℓ`-adic cyclotomic
character `cyc` of `Gal(Ω/E)` and a `ℤ_ℓ`-algebra `Λ`. The group `Gal(Ω/E)` acts on `Λ(−e)`, and
on `(Λ/ℓ^ν)(−e)`, by multiplication by these scalars. The field `Ω` contains the roots of unity of
`ℓ`-power order, without which Mathlib's `cyc` is trivial and so is every twist. -/
noncomputable def tateTwistChar [_hΩ : ∀ i, HasEnoughRootsOfUnity Ω (ℓ ^ i)] (e : ℕ) :
    (Ω ≃ₐ[E] Ω) →* Λ :=
  (Units.coeHom Λ).comp ((Units.map (algebraMap ℤ_[ℓ] Λ : ℤ_[ℓ] →* Λ)).comp
    (((cyclotomicCharacter Ω ℓ).comp (MulSemiringAction.toRingAut (Ω ≃ₐ[E] Ω) Ω))⁻¹ ^ e))

variable {ℓ E Ω Λ} [∀ i, HasEnoughRootsOfUnity Ω (ℓ ^ i)]

/-- The Tate twist `Λ(−e)` multiplies by `cyc(g)^{−e}`. -/
@[simp]
theorem tateTwistChar_apply (e : ℕ) (g : Ω ≃ₐ[E] Ω) :
    tateTwistChar ℓ E Ω Λ e g =
      algebraMap ℤ_[ℓ] Λ ↑((cyclotomicCharacter Ω ℓ g.toRingEquiv)⁻¹ ^ e) :=
  (rfl)

/-- **The Tate twists are invariant under conjugation**: `cyc(c g c⁻¹)^{−e} = cyc(g)^{−e}` for a
ring automorphism `c` of `Ω` restricting to an automorphism `τ` of `E`. -/
theorem tateTwistChar_algAutCongr {c : Ω ≃+* Ω} {τ : E ≃+* E}
    (hc : ∀ x, c (algebraMap E Ω x) = algebraMap E Ω (τ x)) (e : ℕ) (g : Ω ≃ₐ[E] Ω) :
    tateTwistChar ℓ E Ω Λ e (τ.algAutCongr c hc g) = tateTwistChar ℓ E Ω Λ e g := by
  rw [tateTwistChar_apply, tateTwistChar_apply, cyclotomicCharacter_algAutCongr]

end TateTwist

section LocalSet

variable (ℓ : ℕ) [Fact ℓ.Prime] (E Ω : Type*) [Field E] [Field Ω] [Algebra E Ω]

/-- **The local set above `ℓ`**: the elements of the decomposition groups at the places of `Ω`
above `ℓ` with trivial `ℓ`-adic cyclotomic character. Vanishing on it is the local condition above
`ℓ` of the even classes, and of the odd classes of nonzero exponent. The field `Ω` contains the
roots of unity of `ℓ`-power order, without which Mathlib's cyclotomic character is trivial and the
set is the whole of the decomposition groups. -/
noncomputable def cyclotomicKerAbove [_hΩ : ∀ i, HasEnoughRootsOfUnity Ω (ℓ ^ i)] :
    Set (Ω ≃ₐ[E] Ω) :=
  decompositionAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∩
    {g | cyclotomicCharacter Ω ℓ g.toRingEquiv = 1}

variable {ℓ E Ω} [∀ i, HasEnoughRootsOfUnity Ω (ℓ ^ i)]

/-- `g` lies in the local set above `ℓ` exactly when it lies in a decomposition group above `ℓ`
and has trivial cyclotomic character. -/
@[simp]
theorem mem_cyclotomicKerAbove_iff {g : Ω ≃ₐ[E] Ω} :
    g ∈ cyclotomicKerAbove ℓ E Ω ↔ g ∈ decompositionAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∧
      cyclotomicCharacter Ω ℓ g.toRingEquiv = 1 :=
  Iff.rfl

/-- **Conjugation preserves the local set above `ℓ`**, for a ring automorphism `c` of `Ω`
restricting to an automorphism of `E`: it permutes the places above `ℓ` and preserves the
cyclotomic character. -/
theorem algAutCongr_mem_cyclotomicKerAbove {c : Ω ≃+* Ω} {τ : E ≃+* E}
    (hc : ∀ x, c (algebraMap E Ω x) = algebraMap E Ω (τ x)) {g : Ω ≃ₐ[E] Ω}
    (hg : g ∈ cyclotomicKerAbove ℓ E Ω) : τ.algAutCongr c hc g ∈ cyclotomicKerAbove ℓ E Ω := by
  refine ⟨mem_decompositionAbove_of_semiconj hc (fun v hv ↦ ?_) (τ.semiconj_algAutCongr c hc g)
    hg.1, (TauCeti.cyclotomicCharacter_algAutCongr ℓ τ c hc g).trans hg.2⟩
  rw [Set.mem_ofPred_eq, HeightOneSpectrum.asIdeal_equivOfRingEquiv]
  simpa using (Ideal.apply_mem_of_equiv_iff (f := RingOfIntegers.mapRingEquiv τ)).mpr hv

end LocalSet

section Classes

variable {ℓ : ℕ} [Fact ℓ.Prime] {E Ω : Type*} [Field E] [NumberField E] [IsCMField E] [Field Ω]
  [Algebra E Ω] [∀ i, HasEnoughRootsOfUnity Ω (ℓ ^ i)] {c : Ω ≃+* Ω}

omit [Fact ℓ.Prime] in
/-- Conjugation of finite places maps the places outside `ℓ`, `S` and `conj S` to themselves. -/
private theorem mapsTo_conjPlace_compl (S : Set (HeightOneSpectrum (𝓞 E))) :
    Set.MapsTo HeightOneSpectrum.conjPlace
      ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪ HeightOneSpectrum.conjPlace '' S)ᶜ
      ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪ HeightOneSpectrum.conjPlace '' S)ᶜ := by
  intro v hv
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, not_or,
    not_exists, not_and] at hv ⊢
  obtain ⟨⟨hℓ, hS⟩, hS'⟩ := hv
  refine ⟨⟨by rwa [HeightOneSpectrum.natCast_mem_asIdeal_conjPlace_iff],
    fun h ↦ hS' _ h (HeightOneSpectrum.conjPlace_conjPlace v)⟩, fun w hw hwv ↦ hS ?_⟩
  rwa [← HeightOneSpectrum.conjPlace_conjPlace v, ← hwv, HeightOneSpectrum.conjPlace_conjPlace]

variable (hc : ∀ x, c (algebraMap E Ω x) = algebraMap E Ω (complexConj E x))

/-- **Conjugation preserves the vanishing set of the even classes**: `g ↦ g^c` maps the inertia
outside `ℓ`, `S` and `conj S`, together with the local set above `ℓ`, into itself. -/
private theorem mapsTo_algAutCongr (S : Set (HeightOneSpectrum (𝓞 E))) :
    Set.MapsTo ((complexConj E).toRingEquiv.algAutCongr c hc)
      (inertiaAbove E Ω ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪ HeightOneSpectrum.conjPlace '' S)ᶜ ∪
        cyclotomicKerAbove ℓ E Ω)
      (inertiaAbove E Ω ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪ HeightOneSpectrum.conjPlace '' S)ᶜ ∪
        cyclotomicKerAbove ℓ E Ω) := by
  rintro g (hg | hg)
  · refine Or.inl (mem_inertiaAbove_of_semiconj (τ := (complexConj E).toRingEquiv) hc
      (fun v hv ↦ ?_) ((complexConj E).toRingEquiv.semiconj_algAutCongr c hc g) hg)
    rw [HeightOneSpectrum.coe_equivOfRingEquiv_complexConj]
    exact mapsTo_conjPlace_compl S hv
  · exact Or.inr (algAutCongr_mem_cyclotomicKerAbove (τ := (complexConj E).toRingEquiv) hc hg)

variable (ℓ) (O : Type*) [CommRing O] [Algebra ℤ_[ℓ] O]

/-- **The even classes** `Ev_e(O, S, ν)`, for a `ℤ_ℓ`-algebra `O`: the locally constant cocycles
`z : Gal(Ω/E) → (O/ℓ^ν)(−e)` that are unramified outside the places above `ℓ` and `S ∪ conj S`,
vanish on the elements of the decomposition groups above `ℓ` with trivial cyclotomic character, and
are even under conjugation by `c`: `z(g^c) = z(g)`. Here `c` is a ring automorphism of `Ω`
restricting to the complex conjugation of the CM field `E`. It is the Selmer module of cocycles for
these vanishing conditions and the eigen-relations of `g ↦ g^c` for `1`. -/
noncomputable def evenClasses (e ν : ℕ) (S : Set (HeightOneSpectrum (𝓞 E))) :
    Submodule O ((Ω ≃ₐ[E] Ω) → O ⧸ Ideal.span {(ℓ : O) ^ ν}) :=
  cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
    (inertiaAbove E Ω ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪ HeightOneSpectrum.conjPlace '' S)ᶜ ∪
      cyclotomicKerAbove ℓ E Ω)
    (cocycleEigenRelations ((complexConj E).toRingEquiv.algAutCongr c hc) 1)

/-- **The odd classes** `Sha_e(O, ν)`, for a `ℤ_ℓ`-algebra `O`: the locally constant cocycles
`z : Gal(Ω/E) → (O/ℓ^ν)(−e)` that are unramified outside the places above `ℓ` and vanish on the
local set above `ℓ`, which is the inertia groups above `ℓ` if `e = 0` and the elements of the
decomposition groups above `ℓ` with trivial cyclotomic character if `e ≠ 0`, and that, if `e ≠ 0`,
are odd under conjugation by `c`: `z(g^c) = −z(g)`. For `e = 0` these are the everywhere
unramified homomorphisms `Gal(Ω/E) → O/ℓ^ν` (`TauCeti.GaloisRep.mem_shaOdd_zero_iff`). -/
noncomputable def shaOdd (e ν : ℕ) : Submodule O ((Ω ≃ₐ[E] Ω) → O ⧸ Ideal.span {(ℓ : O) ^ ν}) :=
  cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
    (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ ∪
      if e = 0 then inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal} else cyclotomicKerAbove ℓ E Ω)
    (if e = 0 then ∅ else cocycleEigenRelations ((complexConj E).toRingEquiv.algAutCongr c hc) (-1))

variable {ℓ O} {e ν : ℕ} {S : Set (HeightOneSpectrum (𝓞 E))}
  {z : (Ω ≃ₐ[E] Ω) → O ⧸ Ideal.span {(ℓ : O) ^ ν}}

/-- The even classes are the Selmer module of cocycles for their vanishing conditions and the
eigen-relations of conjugation for `1`. -/
theorem evenClasses_def :
    evenClasses ℓ hc O e ν S =
      cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
        (inertiaAbove E Ω ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪ HeightOneSpectrum.conjPlace '' S)ᶜ ∪
          cyclotomicKerAbove ℓ E Ω)
        (cocycleEigenRelations ((complexConj E).toRingEquiv.algAutCongr c hc) 1) :=
  (rfl)

/-- The odd classes are the Selmer module of cocycles for their vanishing conditions and, if
`e ≠ 0`, the eigen-relations of conjugation for `-1`. -/
theorem shaOdd_def :
    shaOdd ℓ hc O e ν =
      cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
        (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ ∪
          if e = 0 then inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}
          else cyclotomicKerAbove ℓ E Ω)
        (if e = 0 then ∅
          else cocycleEigenRelations ((complexConj E).toRingEquiv.algAutCongr c hc) (-1)) :=
  (rfl)

/-- **The even classes, elementwise**: `z` is an even class exactly when it is a locally constant
cocycle for `cyc^{−e}`, unramified outside `ℓ`, `S` and `conj S`, vanishing on the local set above
`ℓ`, and invariant under conjugation by `c`. -/
theorem mem_evenClasses_iff :
    z ∈ evenClasses ℓ hc O e ν S ↔ IsLocallyConstant z ∧
      (∀ g h, z (g * h) = z g + tateTwistChar ℓ E Ω O e g • z h) ∧
      (∀ g ∈ inertiaAbove E Ω ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪
        HeightOneSpectrum.conjPlace '' S)ᶜ, z g = 0) ∧
      (∀ g ∈ cyclotomicKerAbove ℓ E Ω, z g = 0) ∧
      ∀ g, z ((complexConj E).toRingEquiv.algAutCongr c hc g) = z g := by
  rw [evenClasses_def, mem_cocycleSelmerModule_cocycleEigenRelations_iff]
  simp only [mem_cocycleSelmerModule_iff, Set.mem_union, or_imp, forall_and, one_smul,
    Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true, and_true, and_assoc]

/-- **Monotonicity in `S`**: allowing ramification at more places enlarges the even classes. -/
theorem evenClasses_mono {S' : Set (HeightOneSpectrum (𝓞 E))} (hS : S ⊆ S') :
    evenClasses ℓ hc O e ν S ≤ evenClasses ℓ hc O e ν S' :=
  cocycleSelmerModule_anti (Set.union_subset_union_left _ <| inertiaAbove_mono <|
    Set.compl_subset_compl.mpr <| Set.union_subset_union (Set.union_subset_union_right _ hS)
      (Set.image_mono hS)) le_rfl

/-- **The odd classes of exponent `0`** are the everywhere unramified homomorphisms: the locally
constant additive maps `z` with `z (g * h) = z g + z h` vanishing on the inertia groups at all the
finite places. -/
theorem mem_shaOdd_zero_iff :
    z ∈ shaOdd ℓ hc O 0 ν ↔ IsLocallyConstant z ∧ (∀ g h, z (g * h) = z g + z h) ∧
      ∀ g ∈ inertiaAbove E Ω Set.univ, z g = 0 := by
  simp only [shaOdd, mem_cocycleSelmerModule_iff, ↓reduceIte, ← inertiaAbove_union,
    Set.compl_union_self, tateTwistChar_apply, pow_zero, Units.val_one, map_one, one_smul,
    Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true, and_true]

/-- **The odd classes of nonzero exponent, elementwise**: for `e ≠ 0`, `z` is an odd class exactly
when it is a locally constant cocycle for `cyc^{−e}`, unramified outside `ℓ`, vanishing on the
local set above `ℓ`, and negated by conjugation by `c`. -/
theorem mem_shaOdd_iff_of_ne_zero (he : e ≠ 0) :
    z ∈ shaOdd ℓ hc O e ν ↔ IsLocallyConstant z ∧
      (∀ g h, z (g * h) = z g + tateTwistChar ℓ E Ω O e g • z h) ∧
      (∀ g ∈ inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ, z g = 0) ∧
      (∀ g ∈ cyclotomicKerAbove ℓ E Ω, z g = 0) ∧
      ∀ g, z ((complexConj E).toRingEquiv.algAutCongr c hc g) = -z g := by
  simp only [shaOdd, he, ↓reduceIte]
  rw [mem_cocycleSelmerModule_cocycleEigenRelations_iff]
  simp only [mem_cocycleSelmerModule_iff, Set.mem_union, or_imp, forall_and, neg_smul, one_smul,
    Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true, and_true, and_assoc]

variable (hcc : ∀ x, c (c x) = x)
include hcc

/-- **The even part of a cocycle is an even class.** Let `c` be an involution of `Ω` restricting to
the complex conjugation of `E`. If `z` is a locally constant cocycle in `(O/ℓ^ν)(−e)`, unramified
outside the places above `ℓ` and `S ∪ conj S` and vanishing on the elements of the decomposition
groups above `ℓ` with trivial cyclotomic character, then `z + z ∘ (g ↦ g^c)` lies in
`Ev_e(O, S, ν)`. -/
theorem add_comp_algAutCongr_mem_evenClasses
    (hz : z ∈ cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
      (inertiaAbove E Ω ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪ HeightOneSpectrum.conjPlace '' S)ᶜ ∪
        cyclotomicKerAbove ℓ E Ω) ∅) :
    z + z ∘ (complexConj E).toRingEquiv.algAutCongr c hc ∈ evenClasses ℓ hc O e ν S :=
  add_comp_mem_cocycleSelmerModule_cocycleEigenRelations_one (map_mul _)
    (RingEquiv.continuous_algAutCongr _ c hc) (RingEquiv.algAutCongr_algAutCongr _ c hc hcc)
    (tateTwistChar_algAutCongr hc e) (mapsTo_algAutCongr hc S) hz

/-- **The odd part of a cocycle is an odd class.** Let `c` be an involution of `Ω` restricting to
the complex conjugation of `E`, and `e ≠ 0`. If `z` is a locally constant cocycle in
`(O/ℓ^ν)(−e)`, unramified outside the places above `ℓ` and vanishing on the elements of the
decomposition groups above `ℓ` with trivial cyclotomic character, then `z − z ∘ (g ↦ g^c)` lies in
`Sha_e(O, ν)`. -/
theorem sub_comp_algAutCongr_mem_shaOdd (he : e ≠ 0)
    (hz : z ∈ cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
      (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ ∪ cyclotomicKerAbove ℓ E Ω) ∅) :
    z - z ∘ (complexConj E).toRingEquiv.algAutCongr c hc ∈ shaOdd ℓ hc O e ν := by
  have hX := mapsTo_algAutCongr (ℓ := ℓ) hc ∅
  simp only [Set.union_empty, Set.image_empty] at hX
  simp only [shaOdd, he, ↓reduceIte]
  exact sub_comp_mem_cocycleSelmerModule_cocycleEigenRelations_neg_one (map_mul _)
    (RingEquiv.continuous_algAutCongr _ c hc) (RingEquiv.algAutCongr_algAutCongr _ c hc hcc)
    (tateTwistChar_algAutCongr hc e) hX hz

end Classes

section Detection

variable {ℓ : ℕ} [Fact ℓ.Prime] {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω]
  [∀ i, HasEnoughRootsOfUnity Ω (ℓ ^ i)] {O : Type*} [CommRing O] [Algebra ℤ_[ℓ] O] {ν : ℕ}

/-- `ℓ ^ ν` kills `O/ℓ^ν`, for the action of `ℤ_ℓ`. -/
private theorem pow_smul_quotient_eq_zero (x : O ⧸ Ideal.span {(ℓ : O) ^ ν}) :
    (ℓ : ℤ_[ℓ]) ^ ν • x = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← algebraMap_smul O, map_pow, map_natCast, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
    ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- An additive map `u : O/ℓ^ν → ℤ/ℓ^ν` commutes with the action of `ℤ_ℓ` through `ℤ/ℓ^ν`. -/
private theorem map_smul_quotient (u : (O ⧸ Ideal.span {(ℓ : O) ^ ν}) →+ ZMod (ℓ ^ ν)) (a : ℤ_[ℓ])
    (x : O ⧸ Ideal.span {(ℓ : O) ^ ν}) :
    u (algebraMap ℤ_[ℓ] O a • x) = PadicInt.toZModPow ν a * u x := by
  rw [algebraMap_smul, a.smul_eq_appr_nsmul (pow_smul_quotient_eq_zero x), map_nsmul,
    nsmul_eq_mul, PadicInt.toZModPow_eq_natCast_appr]

/-- **Additive maps to `ℤ/ℓ^ν` detect the elements of `O/ℓ^ν`.** Let `z` be a cocycle
`Gal(Ω/E) → (O/ℓ^ν)(−e)`, for instance an even class. If `b ∈ O/ℓ^ν` is killed by every additive
`u : O/ℓ^ν → ℤ/ℓ^ν` for which `u ∘ z` is a cocycle for `cyc^{−e} mod ℓ^ν`, then `b = 0`. Every
additive `u` qualifies, since it commutes with the action of `ℤ_ℓ` through `ℤ/ℓ^ν`, and these maps
separate the points of `O/ℓ^ν`, which is killed by `ℓ^ν`. -/
theorem eq_zero_of_forall_cocycle_comp_apply_eq_zero {e : ℕ}
    {z : (Ω ≃ₐ[E] Ω) → O ⧸ Ideal.span {(ℓ : O) ^ ν}}
    (hz : ∀ g h, z (g * h) = z g + tateTwistChar ℓ E Ω O e g • z h)
    {b : O ⧸ Ideal.span {(ℓ : O) ^ ν}}
    (hb : ∀ u : (O ⧸ Ideal.span {(ℓ : O) ^ ν}) →+ ZMod (ℓ ^ ν),
      (∀ g h, u (z (g * h)) = u (z g) +
        PadicInt.toZModPow ν ↑((cyclotomicCharacter Ω ℓ g.toRingEquiv)⁻¹ ^ e) * u (z h)) →
      u b = 0) :
    b = 0 := by
  by_contra hb0
  have hkill (x : O ⧸ Ideal.span {(ℓ : O) ^ ν}) : (ℓ ^ ν) • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], Nat.cast_pow, pow_smul_quotient_eq_zero]
  obtain ⟨u, hu⟩ := TauCeti.exists_addMonoidHom_zmod_apply_ne_zero hkill hb0
  refine hu (hb u fun g h ↦ ?_)
  rw [hz, map_add, tateTwistChar_apply, map_smul_quotient]

end Detection

end TauCeti.GaloisRep
