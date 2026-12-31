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
import TauCeti.Algebra.Ring.Units
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Cyclotomic
import TauCeti.NumberTheory.Padics.Module
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Ideal.Quotient.Operations

/-!
# Even and odd cocycles in the Tate twists of a CM field

Let `E` be a CM field inside a field `Ω`, `G_E = Gal(Ω/E)`, `ℓ` a prime and `cyc` the `ℓ`-adic
cyclotomic character of `G_E` (Mathlib's `cyclotomicCharacter Ω ℓ`). Mathlib defines `cyc` for
every field, as the trivial character when `Ω` lacks the roots of unity of some `ℓ`-power order, so
the Tate twists, the local set above `ℓ` and the cocycles below assume that `Ω` contains all of them
(`∀ i, HasEnoughRootsOfUnity Ω (ℓ ^ i)`), as an algebraically closed `Ω` does, its characteristic
being `0`. Let `c` be a ring automorphism of `Ω` restricting to the complex conjugation of `E`, for
instance a complex conjugation of `Ω`; then `g ↦ g^c = c g c⁻¹` is an automorphism of the
topological group `G_E` (`RingEquiv.algAutCongr` along `c` and the conjugation of `E`, continuous
by `RingEquiv.continuous_algAutCongr`), and `cyc(g^c) = cyc(g)`. For a `ℤ_ℓ`-algebra `O` and
`e ≥ 0`, `G_E` acts on the Tate twist `(O/ℓ^ν)(−e)` through the character `cyc^{−e}`
(`TauCeti.GaloisRep.tateTwistChar`). A place `v` of `E` *lies above* `ℓ` when `ℓ ∈ v`, and
`conj S` is the set of conjugates of a set `S` of finite places.

* The **even cocycles** `Ev_e^{coc}(O, S, ν)` (`TauCeti.GaloisRep.evenCocycles`) are the locally
  constant cocycles `z : G_E → (O/ℓ^ν)(−e)` unramified outside the places above `ℓ` and
  `S ∪ conj S`, vanishing on the elements of the decomposition groups above `ℓ` with `cyc = 1`
  (`TauCeti.GaloisRep.cyclotomicKerAbove`), with `z(g^c) = z(g)`. Coboundaries included, they are
  the cocycle forms of the even classes `Ev_e(O, S, ν)`.
* The **odd cocycles** (`TauCeti.GaloisRep.oddCocycles`) are the locally constant cocycles in
  `(O/ℓ^ν)(−e)` unramified outside `ℓ`, vanishing on the local set above `ℓ` (the inertia groups
  above `ℓ` if `e = 0`, the elements of the decomposition groups above `ℓ` with `cyc = 1`
  otherwise) and, if `e ≠ 0`, with `z(g^c) = −z(g)`. For `e = 0` they are the everywhere
  unramified homomorphisms `G_E → O/ℓ^ν`. They stand for the odd classes `Sha_e(O, ν)`, the odd
  Selmer group of the Tate twists of the CM field `E`, for any `ℤ_ℓ`-algebra `O`.

Both are modules of cocycles, not of classes modulo coboundaries, and both are Selmer modules of
cocycles (`TauCeti.cocycleSelmerModule`): the parity conditions are the eigen-relations
(`TauCeti.cocycleEigenRelations`) of `g ↦ g^c` for `1` and `−1`. So the general theory of these
modules, such as functoriality in the coefficients and the comparison of the coefficients `O/a` and
`K/O`, applies to them.

Let `z` be a cocycle with the local conditions of the even cocycles and `c` an involution. Its even
part `z + z ∘ (g ↦ g^c)` is an even cocycle, and its odd part `z − z ∘ (g ↦ g^c)` is an odd cocycle
when `S = ∅` and `e ≠ 0`. The two parts add up to `2 • z`, not to `z`: only when `2` is invertible
on the coefficients, for instance when `ℓ` is odd, do their halves split `z` into an even and an odd
cocycle. The coboundaries `g ↦ cyc(g)^{−e} • y − y` are even cocycles, as `cyc` is trivial on the
inertia at the places not above `ℓ` and on the local set above `ℓ`. Finally, the additive maps
`u : O/ℓ^ν → ℤ_ℓ/ℓ^ν`, where `ℤ_ℓ/ℓ^ν` is `ℤ/ℓ^ν`, separate the points of `O/ℓ^ν`, and each of
them commutes with the action of `ℤ_ℓ`, so composition with it is a map
`u_* : Ev_e^{coc}(O, S, ν) → Ev_e^{coc}(ℤ_ℓ, S, ν)`, with `(u_* z)(g) = u(z(g))`. This reduces
statements about the values of even cocycles to the coefficients `ℤ_ℓ`.

## Main definitions

* `TauCeti.GaloisRep.tateTwistChar ℓ E Ω Λ e`: the character `cyc^{−e}` of `G_E` with values in a
  `ℤ_ℓ`-algebra `Λ`, by which `G_E` acts on `Λ(−e)`, for `Ω` containing the roots of unity of
  `ℓ`-power order.
* `TauCeti.GaloisRep.cyclotomicKerAbove ℓ E Ω`: the elements of the decomposition groups at the
  places of `Ω` above `ℓ` with trivial cyclotomic character.
* `TauCeti.GaloisRep.evenCocycles ℓ hc O e ν S`: the even cocycles `Ev_e^{coc}(O, S, ν)`, where
  `hc` says that `c` restricts to the complex conjugation of `E`.
* `TauCeti.GaloisRep.oddCocycles ℓ hc O e ν`: the odd cocycles.

## Main results

* `TauCeti.GaloisRep.tateTwistChar_algAutCongr`: conjugation preserves the Tate twists.
* `TauCeti.GaloisRep.algAutCongr_mem_cyclotomicKerAbove`: conjugation preserves the local set
  above `ℓ`.
* `TauCeti.GaloisRep.mem_evenCocycles_iff`, `TauCeti.GaloisRep.evenCocycles_mono`: the defining
  conditions of the even cocycles, and monotonicity in `S`.
* `TauCeti.GaloisRep.mem_oddCocycles_zero_iff`,
  `TauCeti.GaloisRep.mem_oddCocycles_iff_of_ne_zero`: the defining conditions of the odd cocycles;
  for `e = 0` they are the everywhere unramified homomorphisms.
* `TauCeti.GaloisRep.add_comp_algAutCongr_mem_evenCocycles`: the even part of a cocycle with the
  local conditions of `Ev_e^{coc}(O, S, ν)` is an even cocycle.
* `TauCeti.GaloisRep.sub_comp_algAutCongr_mem_oddCocycles`: for `e ≠ 0`, the odd part of a cocycle
  unramified outside `ℓ` with the local condition above `ℓ` is an odd cocycle.
* `TauCeti.GaloisRep.comp_mem_evenCocycles`: for `ℤ_ℓ`-algebras `O`, `O'`, composition with an
  additive map `u : O/ℓ^ν → O'/ℓ^ν` maps `Ev_e^{coc}(O, S, ν)` to `Ev_e^{coc}(O', S, ν)`; for
  `O' = ℤ_ℓ` this is the map `u_*`.
* `TauCeti.GaloisRep.isLocallyConstant_tateTwistChar_smul`: `G_E` acts locally constantly on
  `(O/ℓ^ν)(−e)`.
* `TauCeti.GaloisRep.tateTwistChar_smul_eq_self_of_pow_smul_eq_zero`,
  `TauCeti.GaloisRep.tateTwistChar_smul_eq_self`: an element whose cyclotomic character is `1`
  modulo `ℓ ^ ν` acts trivially on the elements killed by `ℓ ^ ν`, in particular on
  `(O/ℓ^ν)(−e)`.
* `TauCeti.GaloisRep.smul_sub_mem_cocycleSelmerModule_inertiaAbove`: the coboundaries
  `g ↦ cyc(g)^{−e} • y − y` vanish on the inertia above places not above `ℓ`.
* `TauCeti.GaloisRep.smul_sub_mem_evenCocycles`: the coboundaries `g ↦ cyc(g)^{−e} • y − y` are
  even cocycles.
* `TauCeti.GaloisRep.eq_zero_of_forall_addMonoidHom_apply_eq_zero`: the additive maps
  `u : O/ℓ^ν → ℤ_ℓ/ℓ^ν` separate the points of `O/ℓ^ν`.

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
of a Selmer module of cocycles, the modules are named for the cocycles they consist of
(grh-lean's `evenClasses` and `shaOdd` are `evenCocycles` and `oddCocycles` here), the even part
needs no condition on `e`, and the detection statement is split into the separation of points by
the additive maps `u` and the maps `u_*` they induce on the even cocycles.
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

/-- **The Tate twists act locally constantly**: for `y ∈ (O/ℓ^ν)(−e)`, the map
`g ↦ cyc(g)^{−e} • y` is locally constant on `Gal(Ω/E)`. As `ℓ^ν` kills `y`, `cyc(g)^{−e}` acts
as its approximation modulo `ℓ^ν` (`PadicInt.smul_eq_appr_nsmul`), which is locally constant in
`g` as `cyc` is continuous (`cyclotomicCharacter.continuous`). -/
theorem isLocallyConstant_tateTwistChar_smul {O : Type*} [CommRing O] [Algebra ℤ_[ℓ] O] {ν : ℕ}
    (e : ℕ) (y : O ⧸ Ideal.span {(ℓ : O) ^ ν}) :
    IsLocallyConstant fun g : Ω ≃ₐ[E] Ω ↦ tateTwistChar ℓ E Ω O e g • y := by
  have hkill : (ℓ : ℤ_[ℓ]) ^ ν • y = 0 :=
    Ideal.Quotient.smul_eq_zero_of_algebraMap_mem (by simp) y
  -- `a • y` is `a.appr ν • y`, and `appr ν` is locally constant on `ℤ_[ℓ]`
  have heq : (fun g : Ω ≃ₐ[E] Ω ↦ tateTwistChar ℓ E Ω O e g • y) =
      (fun n : ℕ ↦ n • y) ∘ fun g : Ω ≃ₐ[E] Ω ↦
        (↑((cyclotomicCharacter Ω ℓ g.toRingEquiv)⁻¹ ^ e) : ℤ_[ℓ]).appr ν := by
    funext g
    rw [Function.comp_apply, tateTwistChar_apply, algebraMap_smul,
      PadicInt.smul_eq_appr_nsmul _ hkill]
  rw [heq]
  exact ((IsLocallyConstant.iff_continuous _).mpr ((PadicInt.continuous_appr ν).comp
    (Units.continuous_val.comp ((cyclotomicCharacter.continuous ℓ E Ω).inv.pow e)))).comp _

/-- **Elements with cyclotomic character `1` modulo `ℓ ^ ν` act trivially on the elements killed
by `ℓ ^ ν`.** If `ℓ ^ ν` divides `cyc(u) − 1`, then `cyc(u)^{−e}` acts trivially on every element
`x` of an `O`-module with `ℓ ^ ν • x = 0`. -/
theorem tateTwistChar_smul_eq_self_of_pow_smul_eq_zero {O : Type*} [CommRing O] [Algebra ℤ_[ℓ] O]
    {V : Type*} [AddCommGroup V] [Module O V] {e ν : ℕ} {u : Ω ≃ₐ[E] Ω}
    (hu : (ℓ : ℤ_[ℓ]) ^ ν ∣ (cyclotomicCharacter Ω ℓ u.toRingEquiv : ℤ_[ℓ]) - 1) {x : V}
    (hx : (ℓ : O) ^ ν • x = 0) : tateTwistChar ℓ E Ω O e u • x = x := by
  have hpow :
      (ℓ : ℤ_[ℓ]) ^ ν ∣ ((cyclotomicCharacter Ω ℓ u.toRingEquiv ^ e : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1 := by
    simpa [Units.val_pow_eq_pow_val] using hu.trans (sub_dvd_pow_sub_pow _ 1 e)
  -- `cyc(u)^{−e}` is `1 + ℓ^ν d`, and `ℓ^ν` kills `x`
  obtain ⟨d, hd⟩ := Units.dvd_val_inv_sub_one_iff.mpr hpow
  have h := congrArg (algebraMap ℤ_[ℓ] O) (eq_add_of_sub_eq' hd)
  rw [map_add, map_one, map_mul, map_pow, map_natCast] at h
  rw [tateTwistChar_apply, inv_pow, h]
  simp [add_smul, mul_smul, smul_comm ((ℓ : O) ^ ν) (algebraMap ℤ_[ℓ] O d) x, hx]

/-- If the cyclotomic character of `u` is `1` modulo `ℓ ^ ν`, then `u` acts trivially on
`(O/ℓ^ν)(−e)`. -/
theorem tateTwistChar_smul_eq_self {O : Type*} [CommRing O] [Algebra ℤ_[ℓ] O] {e ν : ℕ}
    {u : Ω ≃ₐ[E] Ω} (hu : (ℓ : ℤ_[ℓ]) ^ ν ∣ (cyclotomicCharacter Ω ℓ u.toRingEquiv : ℤ_[ℓ]) - 1)
    (x : O ⧸ Ideal.span {(ℓ : O) ^ ν}) : tateTwistChar ℓ E Ω O e u • x = x :=
  tateTwistChar_smul_eq_self_of_pow_smul_eq_zero hu
    (Ideal.Quotient.smul_eq_zero_of_algebraMap_mem (R := O) (Ideal.mem_span_singleton_self _) x)

/-- **The coboundaries are unramified away from `ℓ`.** For `y ∈ (O/ℓ^ν)(−e)` and a set `T` of
finite places of `E` none of which lies above `ℓ`, the coboundary `g ↦ cyc(g)^{−e} • y − y` is a
locally constant cocycle vanishing on the inertia above `T`, as `cyc` is trivial there
(`TauCeti.GaloisRep.cyclotomicCharacter_eq_one_of_mem_inertiaAbove`). -/
theorem smul_sub_mem_cocycleSelmerModule_inertiaAbove {O : Type*} [CommRing O] [Algebra ℤ_[ℓ] O]
    {e ν : ℕ} {T : Set (HeightOneSpectrum (𝓞 E))} (hT : ∀ v ∈ T, (ℓ : 𝓞 E) ∉ v.asIdeal)
    (y : O ⧸ Ideal.span {(ℓ : O) ^ ν}) :
    (fun g ↦ tateTwistChar ℓ E Ω O e g • y - y) ∈
      cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
        (inertiaAbove E Ω T) ∅ := by
  obtain ⟨hlc, hcoc, -, -⟩ := mem_cocycleSelmerModule_iff.mp
    (smul_sub_mem_cocycleSelmerModule (O := O) (map_mul (tateTwistChar ℓ E Ω O e))
      (isLocallyConstant_tateTwistChar_smul e y))
  refine mem_cocycleSelmerModule_iff.mpr ⟨hlc, hcoc, fun g hg ↦ ?_, by simp⟩
  simp [tateTwistChar_apply, cyclotomicCharacter_eq_one_of_mem_inertiaAbove hT hg]

end TateTwist

section LocalSet

variable (ℓ : ℕ) [Fact ℓ.Prime] (E Ω : Type*) [Field E] [Field Ω] [Algebra E Ω]

/-- **The local set above `ℓ`**: the elements of the decomposition groups at the places of `Ω`
above `ℓ` with trivial `ℓ`-adic cyclotomic character. Vanishing on it is the local condition above
`ℓ` of the even cocycles, and of the odd cocycles of nonzero exponent. The field `Ω` contains the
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
  exact (HeightOneSpectrum.natCast_mem_asIdeal_equivOfRingEquiv_iff _ v ℓ).mpr hv

end LocalSet

section Cocycles

variable {ℓ : ℕ} [Fact ℓ.Prime] {E Ω : Type*} [Field E] [NumberField E] [IsCMField E] [Field Ω]
  [Algebra E Ω] [∀ i, HasEnoughRootsOfUnity Ω (ℓ ^ i)] {c : Ω ≃+* Ω}

variable (hc : ∀ x, c (algebraMap E Ω x) = algebraMap E Ω (complexConj E x))

/-- **Conjugation preserves the vanishing set of the even cocycles**: `g ↦ g^c` maps the inertia
outside `ℓ`, `S` and `conj S`, together with the local set above `ℓ`, into itself. -/
private theorem mapsTo_algAutCongr (S : Set (HeightOneSpectrum (𝓞 E))) :
    Set.MapsTo ((complexConj E).toRingEquiv.algAutCongr c hc)
      (inertiaAbove E Ω ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪ HeightOneSpectrum.conjPlace '' S)ᶜ ∪
        cyclotomicKerAbove ℓ E Ω)
      (inertiaAbove E Ω ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪ HeightOneSpectrum.conjPlace '' S)ᶜ ∪
        cyclotomicKerAbove ℓ E Ω) := by
  -- conjugation of places preserves the places above `ℓ` and `S ∪ conj S`, hence the complement
  have hT : HeightOneSpectrum.conjPlace ⁻¹'
      ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪ HeightOneSpectrum.conjPlace '' S)ᶜ =
      ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪ HeightOneSpectrum.conjPlace '' S)ᶜ := by
    rw [Set.preimage_compl, Set.union_assoc, Set.preimage_union,
      HeightOneSpectrum.preimage_conjPlace_setOf_natCast_mem,
      HeightOneSpectrum.preimage_conjPlace_union_image]
  rintro g (hg | hg)
  · refine Or.inl (mem_inertiaAbove_of_semiconj (τ := (complexConj E).toRingEquiv) hc ?_
      ((complexConj E).toRingEquiv.semiconj_algAutCongr c hc g) hg)
    rw [HeightOneSpectrum.coe_equivOfRingEquiv_complexConj]
    exact Set.mapsTo_iff_subset_preimage.2 hT.ge
  · exact Or.inr (algAutCongr_mem_cyclotomicKerAbove (τ := (complexConj E).toRingEquiv) hc hg)

variable (ℓ) (O : Type*) [CommRing O] [Algebra ℤ_[ℓ] O]

/-- **The even cocycles** `Ev_e^{coc}(O, S, ν)`, for a `ℤ_ℓ`-algebra `O`: the locally constant
cocycles `z : Gal(Ω/E) → (O/ℓ^ν)(−e)` that are unramified outside the places above `ℓ` and
`S ∪ conj S`, vanish on the elements of the decomposition groups above `ℓ` with trivial cyclotomic
character, and are even under conjugation by `c`: `z(g^c) = z(g)`. Here `c` is a ring automorphism
of `Ω` restricting to the complex conjugation of the CM field `E`. It is the Selmer module of
cocycles for these vanishing conditions and the eigen-relations of `g ↦ g^c` for `1`. These are
cocycles, coboundaries included, not the even classes `Ev_e(O, S, ν)` they represent. -/
noncomputable def evenCocycles (e ν : ℕ) (S : Set (HeightOneSpectrum (𝓞 E))) :
    Submodule O ((Ω ≃ₐ[E] Ω) → O ⧸ Ideal.span {(ℓ : O) ^ ν}) :=
  cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
    (inertiaAbove E Ω ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪ HeightOneSpectrum.conjPlace '' S)ᶜ ∪
      cyclotomicKerAbove ℓ E Ω)
    (cocycleEigenRelations ((complexConj E).toRingEquiv.algAutCongr c hc) 1)

/-- **The odd cocycles**, for a `ℤ_ℓ`-algebra `O`: the locally constant cocycles
`z : Gal(Ω/E) → (O/ℓ^ν)(−e)` that are unramified outside the places above `ℓ` and vanish on the
local set above `ℓ`, which is the inertia groups above `ℓ` if `e = 0` and the elements of the
decomposition groups above `ℓ` with trivial cyclotomic character if `e ≠ 0`, and that, if `e ≠ 0`,
are odd under conjugation by `c`: `z(g^c) = −z(g)`. For `e = 0` these are the everywhere
unramified homomorphisms `Gal(Ω/E) → O/ℓ^ν` (`TauCeti.GaloisRep.mem_oddCocycles_zero_iff`). They
are cocycles, not the odd classes `Sha_e(O, ν)` for which they stand. -/
noncomputable def oddCocycles (e ν : ℕ) :
    Submodule O ((Ω ≃ₐ[E] Ω) → O ⧸ Ideal.span {(ℓ : O) ^ ν}) :=
  cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
    (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ ∪
      if e = 0 then inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal} else cyclotomicKerAbove ℓ E Ω)
    (if e = 0 then ∅ else cocycleEigenRelations ((complexConj E).toRingEquiv.algAutCongr c hc) (-1))

variable {ℓ O} {e ν : ℕ} {S : Set (HeightOneSpectrum (𝓞 E))}
  {z : (Ω ≃ₐ[E] Ω) → O ⧸ Ideal.span {(ℓ : O) ^ ν}}

/-- The even cocycles are the Selmer module of cocycles for their vanishing conditions and the
eigen-relations of conjugation for `1`. -/
theorem evenCocycles_def :
    evenCocycles ℓ hc O e ν S =
      cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
        (inertiaAbove E Ω ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪ HeightOneSpectrum.conjPlace '' S)ᶜ ∪
          cyclotomicKerAbove ℓ E Ω)
        (cocycleEigenRelations ((complexConj E).toRingEquiv.algAutCongr c hc) 1) :=
  (rfl)

/-- The odd cocycles are the Selmer module of cocycles for their vanishing conditions and, if
`e ≠ 0`, the eigen-relations of conjugation for `-1`. -/
theorem oddCocycles_def :
    oddCocycles ℓ hc O e ν =
      cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
        (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ ∪
          if e = 0 then inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}
          else cyclotomicKerAbove ℓ E Ω)
        (if e = 0 then ∅
          else cocycleEigenRelations ((complexConj E).toRingEquiv.algAutCongr c hc) (-1)) :=
  (rfl)

/-- **The even cocycles, elementwise**: `z` is an even cocycle exactly when it is a locally
constant cocycle for `cyc^{−e}`, unramified outside `ℓ`, `S` and `conj S`, vanishing on the local
set above `ℓ`, and invariant under conjugation by `c`. -/
theorem mem_evenCocycles_iff :
    z ∈ evenCocycles ℓ hc O e ν S ↔ IsLocallyConstant z ∧
      (∀ g h, z (g * h) = z g + tateTwistChar ℓ E Ω O e g • z h) ∧
      (∀ g ∈ inertiaAbove E Ω ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪
        HeightOneSpectrum.conjPlace '' S)ᶜ, z g = 0) ∧
      (∀ g ∈ cyclotomicKerAbove ℓ E Ω, z g = 0) ∧
      ∀ g, z ((complexConj E).toRingEquiv.algAutCongr c hc g) = z g := by
  rw [evenCocycles_def, mem_cocycleSelmerModule_cocycleEigenRelations_iff]
  simp only [mem_cocycleSelmerModule_iff, Set.mem_union, or_imp, forall_and, one_smul,
    Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true, and_true, and_assoc]

/-- **Monotonicity in `S`**: allowing ramification at more places enlarges the even cocycles. -/
theorem evenCocycles_mono {S' : Set (HeightOneSpectrum (𝓞 E))} (hS : S ⊆ S') :
    evenCocycles ℓ hc O e ν S ≤ evenCocycles ℓ hc O e ν S' :=
  cocycleSelmerModule_anti (Set.union_subset_union_left _ <| inertiaAbove_mono <|
    Set.compl_subset_compl.mpr <| Set.union_subset_union (Set.union_subset_union_right _ hS)
      (Set.image_mono hS)) le_rfl

/-- **Change of coefficients of the even cocycles.** For `ℤ_ℓ`-algebras `O` and `O'`, an additive
map `u : O/ℓ^ν → O'/ℓ^ν` commutes with the action of `ℤ_ℓ`, both sides being killed by `ℓ^ν`
(`PadicInt.map_smul_of_pow_smul_eq_zero`), so composition with `u` maps `Ev_e^{coc}(O, S, ν)` to
`Ev_e^{coc}(O', S, ν)`. For `O' = ℤ_ℓ`, whose `ℤ_ℓ/ℓ^ν` is `ℤ/ℓ^ν`
(`PadicInt.quotientSpanPowEquivZMod`), this is the map
`u_* : Ev_e^{coc}(O, S, ν) → Ev_e^{coc}(ℤ_ℓ, S, ν)` with `(u_* z)(g) = u(z(g))`. -/
theorem comp_mem_evenCocycles {O' : Type*} [CommRing O'] [Algebra ℤ_[ℓ] O']
    (u : (O ⧸ Ideal.span {(ℓ : O) ^ ν}) →+ O' ⧸ Ideal.span {(ℓ : O') ^ ν})
    (hz : z ∈ evenCocycles ℓ hc O e ν S) : u ∘ z ∈ evenCocycles ℓ hc O' e ν S := by
  obtain ⟨hlc, hcoc, hI, hK, hconj⟩ := (mem_evenCocycles_iff hc).mp hz
  refine (mem_evenCocycles_iff hc).mpr ⟨hlc.comp u, fun g h ↦ ?_, fun g hg ↦ by simp [hI g hg],
    fun g hg ↦ by simp [hK g hg], fun g ↦ by simp [hconj g]⟩
  have hkill (x : O ⧸ Ideal.span {(ℓ : O) ^ ν}) : (ℓ : ℤ_[ℓ]) ^ ν • x = 0 :=
    Ideal.Quotient.smul_eq_zero_of_algebraMap_mem (by simp) x
  simp only [Function.comp_apply, hcoc, map_add, tateTwistChar_apply, algebraMap_smul]
  rw [PadicInt.map_smul_of_pow_smul_eq_zero u _ (hkill _)]

/-- **The coboundaries are even cocycles.** For `y ∈ (O/ℓ^ν)(−e)`, the coboundary
`g ↦ cyc(g)^{−e} • y − y` lies in `Ev_e^{coc}(O, S, ν)`: the cyclotomic character is trivial on
the inertia at the places not above `ℓ`
(`TauCeti.GaloisRep.cyclotomicCharacter_eq_one_of_mem_inertiaAbove`) and on the local set above
`ℓ`, and `cyc(g^c) = cyc(g)`. -/
theorem smul_sub_mem_evenCocycles (y : O ⧸ Ideal.span {(ℓ : O) ^ ν}) :
    (fun g ↦ tateTwistChar ℓ E Ω O e g • y - y) ∈ evenCocycles ℓ hc O e ν S := by
  obtain ⟨hlc, hcoc, hI, -⟩ := mem_cocycleSelmerModule_iff.mp
    (smul_sub_mem_cocycleSelmerModule_inertiaAbove (E := E) (Ω := Ω) (O := O) (e := e)
      (T := ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪ HeightOneSpectrum.conjPlace '' S)ᶜ)
      (fun v hv ↦ by simpa using (not_or.mp (not_or.mp hv).1).1) y)
  refine (mem_evenCocycles_iff hc).mpr ⟨hlc, hcoc, hI, fun g hg ↦ ?_,
    fun g ↦ by rw [tateTwistChar_algAutCongr]⟩
  simp [tateTwistChar_apply, (mem_cyclotomicKerAbove_iff.mp hg).2]

/-- **The odd cocycles of exponent `0`** are the everywhere unramified homomorphisms: the locally
constant additive maps `z` with `z (g * h) = z g + z h` vanishing on the inertia groups at all the
finite places. -/
theorem mem_oddCocycles_zero_iff :
    z ∈ oddCocycles ℓ hc O 0 ν ↔ IsLocallyConstant z ∧ (∀ g h, z (g * h) = z g + z h) ∧
      ∀ g ∈ inertiaAbove E Ω Set.univ, z g = 0 := by
  simp only [oddCocycles, mem_cocycleSelmerModule_iff, ↓reduceIte, ← inertiaAbove_union,
    Set.compl_union_self, tateTwistChar_apply, pow_zero, Units.val_one, map_one, one_smul,
    Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true, and_true]

/-- **The odd cocycles of nonzero exponent, elementwise**: for `e ≠ 0`, `z` is an odd cocycle
exactly when it is a locally constant cocycle for `cyc^{−e}`, unramified outside `ℓ`, vanishing on
the local set above `ℓ`, and negated by conjugation by `c`. -/
theorem mem_oddCocycles_iff_of_ne_zero (he : e ≠ 0) :
    z ∈ oddCocycles ℓ hc O e ν ↔ IsLocallyConstant z ∧
      (∀ g h, z (g * h) = z g + tateTwistChar ℓ E Ω O e g • z h) ∧
      (∀ g ∈ inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ, z g = 0) ∧
      (∀ g ∈ cyclotomicKerAbove ℓ E Ω, z g = 0) ∧
      ∀ g, z ((complexConj E).toRingEquiv.algAutCongr c hc g) = -z g := by
  simp only [oddCocycles, he, ↓reduceIte]
  rw [mem_cocycleSelmerModule_cocycleEigenRelations_iff]
  simp only [mem_cocycleSelmerModule_iff, Set.mem_union, or_imp, forall_and, neg_smul, one_smul,
    Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true, and_true, and_assoc]

variable (hcc : ∀ x, c (c x) = x)
include hcc

/-- **The even part of a cocycle is an even cocycle.** Let `c` be an involution of `Ω` restricting
to the complex conjugation of `E`. If `z` is a locally constant cocycle in `(O/ℓ^ν)(−e)`,
unramified outside the places above `ℓ` and `S ∪ conj S` and vanishing on the elements of the
decomposition groups above `ℓ` with trivial cyclotomic character, then `z + z ∘ (g ↦ g^c)` lies in
`Ev_e^{coc}(O, S, ν)`. -/
theorem add_comp_algAutCongr_mem_evenCocycles
    (hz : z ∈ cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
      (inertiaAbove E Ω ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪ HeightOneSpectrum.conjPlace '' S)ᶜ ∪
        cyclotomicKerAbove ℓ E Ω) ∅) :
    z + z ∘ (complexConj E).toRingEquiv.algAutCongr c hc ∈ evenCocycles ℓ hc O e ν S :=
  add_comp_mem_cocycleSelmerModule_cocycleEigenRelations_one (map_mul _)
    (RingEquiv.continuous_algAutCongr _ c hc) (RingEquiv.algAutCongr_algAutCongr _ c hc hcc)
    (tateTwistChar_algAutCongr hc e) (mapsTo_algAutCongr hc S) hz

/-- **The odd part of a cocycle is an odd cocycle.** Let `c` be an involution of `Ω` restricting to
the complex conjugation of `E`, and `e ≠ 0`. If `z` is a locally constant cocycle in
`(O/ℓ^ν)(−e)`, unramified outside the places above `ℓ` and vanishing on the elements of the
decomposition groups above `ℓ` with trivial cyclotomic character, then `z − z ∘ (g ↦ g^c)` is an
odd cocycle. -/
theorem sub_comp_algAutCongr_mem_oddCocycles (he : e ≠ 0)
    (hz : z ∈ cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
      (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ ∪ cyclotomicKerAbove ℓ E Ω) ∅) :
    z - z ∘ (complexConj E).toRingEquiv.algAutCongr c hc ∈ oddCocycles ℓ hc O e ν := by
  have hX := mapsTo_algAutCongr (ℓ := ℓ) hc ∅
  simp only [Set.union_empty, Set.image_empty] at hX
  simp only [oddCocycles, he, ↓reduceIte]
  exact sub_comp_mem_cocycleSelmerModule_cocycleEigenRelations_neg_one (map_mul _)
    (RingEquiv.continuous_algAutCongr _ c hc) (RingEquiv.algAutCongr_algAutCongr _ c hc hcc)
    (tateTwistChar_algAutCongr hc e) hX hz

end Cocycles

section Detection

variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Type*} [CommRing O] [Algebra ℤ_[ℓ] O] {ν : ℕ}

/-- **Additive maps to `ℤ_ℓ/ℓ^ν` separate the points of `O/ℓ^ν`**, for a `ℤ_ℓ`-algebra `O`: an
element of `O/ℓ^ν` killed by every additive `u : O/ℓ^ν → ℤ_ℓ/ℓ^ν` is `0`. Here `ℤ_ℓ/ℓ^ν` is
`ℤ/ℓ^ν` (`PadicInt.quotientSpanPowEquivZMod`), and the additive maps to `ℤ/ℓ^ν` separate the points
of a group killed by `ℓ^ν` (`TauCeti.exists_addMonoidHom_zmod_apply_ne_zero`). These `u` induce
the maps `u_*` of even cocycles (`TauCeti.GaloisRep.comp_mem_evenCocycles`). -/
theorem eq_zero_of_forall_addMonoidHom_apply_eq_zero {b : O ⧸ Ideal.span {(ℓ : O) ^ ν}}
    (hb : ∀ u : (O ⧸ Ideal.span {(ℓ : O) ^ ν}) →+ ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ ν},
      u b = 0) :
    b = 0 := by
  by_contra hb0
  have hkill (x : O ⧸ Ideal.span {(ℓ : O) ^ ν}) : (ℓ ^ ν) • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], Nat.cast_pow]
    exact Ideal.Quotient.smul_eq_zero_of_algebraMap_mem (by simp) x
  obtain ⟨u, hu⟩ := TauCeti.exists_addMonoidHom_zmod_apply_ne_zero hkill hb0
  have := hb ((PadicInt.quotientSpanPowEquivZMod (p := ℓ) ν).symm.toAddMonoidHom.comp u)
  exact hu (by simpa using this)

end Detection

end TauCeti.GaloisRep
