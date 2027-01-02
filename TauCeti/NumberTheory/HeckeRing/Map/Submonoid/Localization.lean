/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import TauCeti.Algebra.Group.Units.Hom
public import TauCeti.NumberTheory.HeckeRing.Algebra
public import TauCeti.NumberTheory.HeckeRing.Map.Submonoid.Basic
public import TauCeti.NumberTheory.HeckeRing.Map.Submonoid.Congr
public import TauCeti.NumberTheory.HeckeRing.Normalizer
public import TauCeti.RingTheory.OreLocalization.Ring

import TauCeti.RingTheory.OreLocalization.OreSet

/-!
# Enlarging the submonoid of a Hecke ring by inverting a double coset

Let `H` be a subgroup of a group `G`, and let `Δ₁ ≤ Δ₂` be submonoids of `G` that form Hecke pairs
with `H`. Let `z ∈ Δ₁` normalize `H`, for instance a central element of `Δ₁`, with `z⁻¹ ∈ Δ₂` and
such that for every `g ∈ Δ₂` some `zⁿ g` with `n ≥ 0` lies in `Δ₁`. Then the double coset `[H z H]`
is invertible in the Hecke ring of `(Δ₂, H)`, and this file proves that this ring is the
localization of the Hecke ring of `(Δ₁, H)` at the powers of `[H z H]`. Hence a ring homomorphism
from the Hecke ring of `(Δ₁, H)` that sends `[H z H]` to a unit extends uniquely to the Hecke ring
of `(Δ₂, H)`. If `z` is central in `Δ₁`, then it normalizes `H`, and `[H z H]` is central in the
Hecke ring of `(Δ₁, H)` (`HeckeCosetModule.single_mem_center`).

The Hecke rings need not be commutative, so the localization is `OreLocalization`.

Examples are the matrices over `ℤ_p` with nonzero determinant in `GL_n(ℚ_p)`, with `z = p`, and the
positive elements of a Levi subgroup of a reductive group over a nonarchimedean local field, with
`z` strictly positive and central in the Levi subgroup.

## Main definitions

* `HeckeCosetModule.oreLocalizationRingEquiv`, `HeckeCosetModule.oreLocalizationAlgEquiv`: the
  isomorphism from the localization of the Hecke ring of `(Δ₁, H)` to the Hecke ring of `(Δ₂, H)`.
* `HeckeCosetModule.mapSubmonoidLift`, `HeckeCosetModule.mapSubmonoidLiftAlgHom`: the extension to
  the Hecke ring of `(Δ₂, H)` of a homomorphism that sends `[H z H]` to a unit.

## Main results

* `HeckeCosetModule.nonempty_oreSet_powers_single`: the powers of `[H z H]` form an Ore set in the
  Hecke ring of `(Δ₁, H)`.
* `HeckeCosetModule.exists_single_pow_mul_mem_range_mapSubmonoidRingHom`: left multiplication by a
  suitable power of `[H z H]` brings an element of the Hecke ring of `(Δ₂, H)` into the image of the
  Hecke ring of `(Δ₁, H)`.
* `HeckeCosetModule.mapSubmonoid_ringHom_ext`, `HeckeCosetModule.eq_mapSubmonoidLift_iff`:
  uniqueness of the extension, with `HeckeCosetModule.eq_mapSubmonoidLiftAlgHom_iff` for algebra
  homomorphisms.
* `HeckeCosetModule.mapSubmonoidLift_single`, `HeckeCosetModule.pow_mul_mapSubmonoidLift_single`:
  the extension on double cosets.
* `HeckeCosetModule.oreLocalizationRingEquiv_symm_single_eq_oreDiv`: the inverse of the isomorphism
  on double cosets.

## References

* P. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. Le Hung, J. Newton, P. Scholze, R. Taylor
  and J. Thorne, *Potential automorphy over CM fields*, Ann. of Math. 197 (2023), §2.1.9.

`TauCeti.NumberTheory.HeckeRing.GLn.Padic.Localization` applies
`HeckeCosetModule.exists_single_pow_mul_mem_range_mapSubmonoidRingHom` to the matrices over `ℤ_p` in
`GL_n(ℚ_p)` with `z = p`, and states the localization with `IsLocalization`, for commutative Hecke
rings.
-/

public section

open OreLocalization
open scoped HeckeCosetModule

namespace HeckeCosetModule

variable {G : Type*} [Group G] {Δ₁ Δ₂ : Submonoid G} {H : Subgroup G} (R : Type*)
  [IsHeckeTriple Δ₁ H H] [IsHeckeTriple Δ₂ H H] (hΔ : Δ₁ ≤ Δ₂) {z : Δ₁}
  (hz : (z : G) ∈ Subgroup.normalizer (H : Set G)) (hzi : (z : G)⁻¹ ∈ Δ₂)
  (hpow : ∀ g ∈ Δ₂, ∃ n : ℕ, (z : G) ^ n * g ∈ Δ₁)

section Semiring

variable [Semiring R]

include hz hzi in
/-- The double coset of an element `z` of `Δ₁` that normalizes `H`, with `z⁻¹ ∈ Δ₂`, is a unit in
the Hecke ring of `(Δ₂, H)`. -/
theorem isUnit_mapSubmonoidRingHom_single :
    IsUnit (mapSubmonoidRingHom R hΔ (single R (HeckeCoset.mk H H z) 1)) := by
  rw [mapSubmonoidRingHom_single_mk]
  have h := (unitOfMemNormalizer R (hΔ z.property) hzi hz).isUnit
  rwa [val_unitOfMemNormalizer] at h

include hz in
/-- In the Hecke ring of `(Δ₂, H)`, the product of `[H z H]ⁿ` and `[H g H]` is `[H zⁿ g H]`, which
comes from the Hecke ring of `(Δ₁, H)` if `zⁿ g ∈ Δ₁`. -/
theorem mapSubmonoidRingHom_single_pow_mul_single {g : Δ₂} {n : ℕ} (hg : (z : G) ^ n * g ∈ Δ₁)
    (r : R) :
    mapSubmonoidRingHom R hΔ (single R (HeckeCoset.mk H H z) 1) ^ n *
        single R (HeckeCoset.mk H H g) r =
      mapSubmonoidRingHom R hΔ (single R (HeckeCoset.mk H H ⟨(z : G) ^ n * g, hg⟩) r) := by
  rw [← map_pow, single_pow_of_mem_normalizer R hz, mapSubmonoidRingHom_single_mk,
    mapSubmonoidRingHom_single_mk,
    single_mul_single_eq_single_mul_of_mem_normalizer R (by simpa using pow_mem hz n),
    _root_.one_mul]
  exact congrArg (single R · r) (HeckeCoset.mk_congr_val (by simp))

include hz hpow in
/-- **Denominators**: for every element `x` of the Hecke ring of `(Δ₂, H)` there is a power of
`[H z H]` whose product with `x`, with the power on the left, comes from the Hecke ring of
`(Δ₁, H)`. -/
theorem exists_single_pow_mul_mem_range_mapSubmonoidRingHom (x : 𝕋 Δ₂ H R) :
    ∃ n : ℕ, mapSubmonoidRingHom R hΔ (single R (HeckeCoset.mk H H z) 1) ^ n * x ∈
      Set.range (mapSubmonoidRingHom R hΔ) := by
  have hmono {n : ℕ} {x : 𝕋 Δ₂ H R} (k : ℕ)
      (hx : mapSubmonoidRingHom R hΔ (single R (HeckeCoset.mk H H z) 1) ^ n * x ∈
        (mapSubmonoidRingHom R hΔ).rangeS) :
      mapSubmonoidRingHom R hΔ (single R (HeckeCoset.mk H H z) 1) ^ (k + n) * x ∈
        (mapSubmonoidRingHom R hΔ).rangeS := by
    rw [pow_add, _root_.mul_assoc]
    exact mul_mem (pow_mem (RingHom.mem_rangeS.2 ⟨_, rfl⟩) k) hx
  simp only [← RingHom.coe_rangeS, SetLike.mem_coe]
  induction x using induction_linear with
  | h0 => exact ⟨0, by simp⟩
  | hadd x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨n + m, ?_⟩
    rw [_root_.mul_add]
    exact add_mem (hmono n hm) (add_comm m n ▸ hmono m hn)
  | hsingle D r =>
    induction D using HeckeCoset.induction with | h g =>
    obtain ⟨n, hn⟩ := hpow g g.property
    exact ⟨n, _, (mapSubmonoidRingHom_single_pow_mul_single R hΔ hz hn r).symm⟩

include hz hpow in
private theorem exists_mem_powers_mul_mem_range (x : 𝕋 Δ₂ H R) :
    ∃ s : Submonoid.powers (single R (HeckeCoset.mk H H z) 1 : 𝕋 Δ₁ H R),
      mapSubmonoidRingHom R hΔ s * x ∈ Set.range (mapSubmonoidRingHom R hΔ) := by
  obtain ⟨n, hn⟩ := exists_single_pow_mul_mem_range_mapSubmonoidRingHom R hΔ hz hpow x
  exact ⟨⟨_, n, rfl⟩, by simpa only [map_pow] using hn⟩

omit [IsHeckeTriple Δ₂ H H] in
include hΔ hz hzi hpow in
/-- The powers of `[H z H]` form a left Ore set in the Hecke ring of `(Δ₁, H)`, if `z` normalizes
`H`, `z⁻¹ ∈ Δ₂` and every element of `Δ₂` is brought into `Δ₁` by a power of `z`. -/
theorem nonempty_oreSet_powers_single :
    Nonempty (OreSet (Submonoid.powers (single R (HeckeCoset.mk H H z) 1 : 𝕋 Δ₁ H R))) :=
  have : IsHeckeTriple Δ₂ H H := .of_forall_exists_mul_mem hΔ fun g hg ↦
    (hpow g hg).elim fun n hn ↦ ⟨_, pow_mem z.property n, hn⟩
  have hu := isUnit_mapSubmonoidRingHom_single R hΔ hz hzi
  nonempty_oreSet_of_injective (mapSubmonoidRingHom R hΔ) (mapSubmonoidRingHom_injective R hΔ)
    (fun s ↦ ⟨hu.liftRightPowers s, hu.coe_liftRightPowers s⟩)
    (exists_mem_powers_mul_mem_range R hΔ hz hpow)

section Localization

variable [OreSet (Submonoid.powers (single R (HeckeCoset.mk H H z) 1 : 𝕋 Δ₁ H R))]

/-- **The Hecke ring of `(Δ₂, H)` is the localization of the Hecke ring of `(Δ₁, H)` at the powers
of `[H z H]`**, for an element `z` of `Δ₁` that normalizes `H`, with `z⁻¹ ∈ Δ₂`, such that every
element of `Δ₂` is brought into `Δ₁` by a power of `z`. These powers form an Ore set by
`HeckeCosetModule.nonempty_oreSet_powers_single`. -/
noncomputable def oreLocalizationRingEquiv :
    OreLocalization (Submonoid.powers (single R (HeckeCoset.mk H H z) 1)) (𝕋 Δ₁ H R) ≃+*
      𝕋 Δ₂ H R :=
  universalHomRingEquiv (mapSubmonoidRingHom R hΔ)
    (isUnit_mapSubmonoidRingHom_single R hΔ hz hzi).liftRightPowers
    (fun s ↦ ((isUnit_mapSubmonoidRingHom_single R hΔ hz hzi).coe_liftRightPowers s).symm)
    (mapSubmonoidRingHom_injective R hΔ) (exists_mem_powers_mul_mem_range R hΔ hz hpow)

/-- `oreLocalizationRingEquiv` extends the inclusion of Hecke rings. -/
@[simp]
theorem oreLocalizationRingEquiv_oreDiv_one (x : 𝕋 Δ₁ H R) :
    oreLocalizationRingEquiv R hΔ hz hzi hpow (x /ₒ 1) = mapSubmonoidRingHom R hΔ x := by
  rw [oreLocalizationRingEquiv, universalHomRingEquiv_oreDiv_one]

/-- The value of `oreLocalizationRingEquiv` at a fraction, with the denominator cleared. -/
-- `simp↓`, here and below: the rules must fire before `simp` evaluates the inner
-- `mapSubmonoidRingHom` on basis elements.
@[simp↓]
theorem mul_oreLocalizationRingEquiv_oreDiv (x : 𝕋 Δ₁ H R)
    (s : Submonoid.powers (single R (HeckeCoset.mk H H z) 1 : 𝕋 Δ₁ H R)) :
    mapSubmonoidRingHom R hΔ s * oreLocalizationRingEquiv R hΔ hz hzi hpow (x /ₒ s) =
      mapSubmonoidRingHom R hΔ x := by
  rw [oreLocalizationRingEquiv, mul_universalHomRingEquiv_oreDiv]

/-- The inverse of `oreLocalizationRingEquiv` sends the elements of the Hecke ring of `(Δ₁, H)` to
the corresponding fractions with denominator one. -/
@[simp↓]
theorem oreLocalizationRingEquiv_symm_mapSubmonoidRingHom (x : 𝕋 Δ₁ H R) :
    (oreLocalizationRingEquiv R hΔ hz hzi hpow).symm (mapSubmonoidRingHom R hΔ x) =
      x /ₒ 1 := by
  rw [oreLocalizationRingEquiv, universalHomRingEquiv_symm_apply_apply]

/-- The inverse of `oreLocalizationRingEquiv` sends the double coset of an element `g` of `Δ₁` to
the fraction `[H g H] /ₒ 1`. -/
@[simp]
theorem oreLocalizationRingEquiv_symm_single (g : Δ₁) (r : R) :
    (oreLocalizationRingEquiv R hΔ hz hzi hpow).symm
        (single R (HeckeCoset.mk H H ⟨(g : G), hΔ g.property⟩) r) =
      single R (HeckeCoset.mk H H g) r /ₒ 1 := by
  rw [← mapSubmonoidRingHom_single_mk, oreLocalizationRingEquiv_symm_mapSubmonoidRingHom]

/-- If `zⁿ g ∈ Δ₁`, the inverse of `oreLocalizationRingEquiv` sends `[H g H]` to the fraction
`[H zⁿ g H] /ₒ [H z H]ⁿ`. -/
theorem oreLocalizationRingEquiv_symm_single_eq_oreDiv {g : Δ₂} {n : ℕ}
    (hg : (z : G) ^ n * g ∈ Δ₁) (r : R) :
    (oreLocalizationRingEquiv R hΔ hz hzi hpow).symm (single R (HeckeCoset.mk H H g) r) =
      single R (HeckeCoset.mk H H ⟨(z : G) ^ n * g, hg⟩) r /ₒ Submonoid.pow _ n := by
  rw [oreLocalizationRingEquiv]
  refine universalHomRingEquiv_symm_eq_oreDiv _ _ _ _ ?_
  rw [Submonoid.pow_coe, map_pow, mapSubmonoidRingHom_single_pow_mul_single R hΔ hz hg r]

end Localization

section Lift

variable {S : Type*} [Semiring S]

include hz hzi hpow in
/-- **Uniqueness of extensions**: two ring homomorphisms from the Hecke ring of `(Δ₂, H)` that agree
on the Hecke ring of `(Δ₁, H)` are equal. -/
theorem mapSubmonoid_ringHom_ext {φ ψ : 𝕋 Δ₂ H R →+* S}
    (h : φ.comp (mapSubmonoidRingHom R hΔ) = ψ.comp (mapSubmonoidRingHom R hΔ)) : φ = ψ := by
  let := (nonempty_oreSet_powers_single (H := H) R hΔ hz hzi hpow).some
  let e := oreLocalizationRingEquiv R hΔ hz hzi hpow
  refine (RingHom.cancel_right (f := e.toRingHom) e.surjective).1
    (OreLocalization.ringHom_ext (RingHom.ext fun x ↦ ?_))
  simpa only [e, RingHom.comp_apply, numeratorRingHom_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, oreLocalizationRingEquiv_oreDiv_one] using RingHom.congr_fun h x

variable (f : 𝕋 Δ₁ H R →+* S) (hf : IsUnit (f (single R (HeckeCoset.mk H H z) 1)))

/-- **The universal property of the enlarged Hecke ring**: a ring homomorphism from the Hecke ring
of `(Δ₁, H)` that sends `[H z H]` to a unit extends to the Hecke ring of `(Δ₂, H)`. -/
noncomputable def mapSubmonoidLift : 𝕋 Δ₂ H R →+* S :=
  letI := (nonempty_oreSet_powers_single (H := H) R hΔ hz hzi hpow).some
  (universalHom f hf.liftRightPowers fun s ↦ (hf.coe_liftRightPowers s).symm).comp
    (oreLocalizationRingEquiv R hΔ hz hzi hpow).symm.toRingHom

/-- `mapSubmonoidLift` extends the given homomorphism. -/
@[simp↓]
theorem mapSubmonoidLift_mapSubmonoidRingHom (x : 𝕋 Δ₁ H R) :
    mapSubmonoidLift R hΔ hz hzi hpow f hf (mapSubmonoidRingHom R hΔ x) = f x := by
  let := (nonempty_oreSet_powers_single (H := H) R hΔ hz hzi hpow).some
  rw [mapSubmonoidLift, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    oreLocalizationRingEquiv_symm_mapSubmonoidRingHom, ← numeratorHom_apply,
    universalHom_commutes]

/-- `mapSubmonoidLift` restricts to the given homomorphism. -/
@[simp]
theorem mapSubmonoidLift_comp_mapSubmonoidRingHom :
    (mapSubmonoidLift R hΔ hz hzi hpow f hf).comp (mapSubmonoidRingHom R hΔ) = f :=
  RingHom.ext (mapSubmonoidLift_mapSubmonoidRingHom R hΔ hz hzi hpow f hf)

/-- `mapSubmonoidLift` is the only extension of the given homomorphism. -/
theorem eq_mapSubmonoidLift_iff {φ : 𝕋 Δ₂ H R →+* S} :
    φ = mapSubmonoidLift R hΔ hz hzi hpow f hf ↔ φ.comp (mapSubmonoidRingHom R hΔ) = f := by
  refine ⟨?_, fun h ↦ mapSubmonoid_ringHom_ext R hΔ hz hzi hpow ?_⟩
  · rintro rfl
    exact mapSubmonoidLift_comp_mapSubmonoidRingHom R hΔ hz hzi hpow f hf
  · rw [h, mapSubmonoidLift_comp_mapSubmonoidRingHom]

/-- On the double coset of an element `g` of `Δ₁`, `mapSubmonoidLift` has the value
`f([H g H])`. -/
@[simp]
theorem mapSubmonoidLift_single (g : Δ₁) (r : R) :
    mapSubmonoidLift R hΔ hz hzi hpow f hf
        (single R (HeckeCoset.mk H H ⟨(g : G), hΔ g.property⟩) r) =
      f (single R (HeckeCoset.mk H H g) r) := by
  rw [← mapSubmonoidRingHom_single_mk, mapSubmonoidLift_mapSubmonoidRingHom]

/-- **The extension on double cosets**: if `zⁿ g ∈ Δ₁`, the value at `[H g H]` is
`f([H z H])⁻ⁿ f([H zⁿ g H])`. -/
theorem pow_mul_mapSubmonoidLift_single {g : Δ₂} {n : ℕ} (hg : (z : G) ^ n * g ∈ Δ₁) (r : R) :
    f (single R (HeckeCoset.mk H H z) 1) ^ n *
        mapSubmonoidLift R hΔ hz hzi hpow f hf (single R (HeckeCoset.mk H H g) r) =
      f (single R (HeckeCoset.mk H H ⟨(z : G) ^ n * g, hg⟩) r) := by
  have h := mapSubmonoidLift_mapSubmonoidRingHom R hΔ hz hzi hpow f hf
  have h' := congrArg (mapSubmonoidLift R hΔ hz hzi hpow f hf)
    (mapSubmonoidRingHom_single_pow_mul_single R hΔ hz hg r)
  simpa only [map_mul, map_pow, h] using h'

/-- `mapSubmonoidLift` sends `[H z⁻¹ H]` to the inverse of `f([H z H])`. -/
@[simp]
theorem mapSubmonoidLift_single_inv :
    mapSubmonoidLift R hΔ hz hzi hpow f hf (single R (HeckeCoset.mk H H ⟨(z : G)⁻¹, hzi⟩) 1) =
      ↑hf.unit⁻¹ := by
  refine Units.eq_inv_of_mul_eq_one_left ?_
  have h := pow_mul_mapSubmonoidLift_single R hΔ hz hzi hpow f hf (g := ⟨(z : G)⁻¹, hzi⟩) (n := 1)
    (by simp [one_mem]) 1
  rw [pow_one] at h
  rw [IsUnit.unit_spec, h, ← map_one f, one_def, HeckeCoset.one_def]
  exact congrArg (fun D ↦ f (single R D 1)) (HeckeCoset.mk_congr_val (by simp))

/-- The extension of an injective homomorphism is injective. -/
theorem mapSubmonoidLift_injective (hinj : Function.Injective f) :
    Function.Injective (mapSubmonoidLift R hΔ hz hzi hpow f hf) := by
  let := (nonempty_oreSet_powers_single (H := H) R hΔ hz hzi hpow).some
  rw [mapSubmonoidLift, RingHom.coe_comp, RingEquiv.coe_toRingHom]
  exact (universalHom_injective f _ (fun s ↦ (hf.coe_liftRightPowers s).symm) hinj).comp
    (RingEquiv.injective _)

end Lift

end Semiring

section CommSemiring

variable [CommSemiring R]

/-- `HeckeCosetModule.oreLocalizationRingEquiv` as an isomorphism of algebras, for commutative
coefficients. -/
noncomputable def oreLocalizationAlgEquiv
    [OreSet (Submonoid.powers (single R (HeckeCoset.mk H H z) 1 : 𝕋 Δ₁ H R))] :
    OreLocalization (Submonoid.powers (single R (HeckeCoset.mk H H z) 1)) (𝕋 Δ₁ H R) ≃ₐ[R]
      𝕋 Δ₂ H R :=
  AlgEquiv.ofCommutes (oreLocalizationRingEquiv R hΔ hz hzi hpow) fun r ↦ by
    rw [← (numeratorAlgHom R).commutes r, numeratorAlgHom_apply, numeratorHom_apply,
      oreLocalizationRingEquiv_oreDiv_one, mapSubmonoidRingHom_algebraMap]

/-- `oreLocalizationAlgEquiv` and `oreLocalizationRingEquiv` are the same map. -/
-- Not a `simp` lemma, here and below: `simp` would forget the algebra structure, and then could not
-- use `AlgEquiv.commutes` or `AlgHom.commutes`. The values on fractions, inclusions and basis
-- elements have their own `simp` lemmas.
theorem coe_oreLocalizationAlgEquiv
    [OreSet (Submonoid.powers (single R (HeckeCoset.mk H H z) 1 : 𝕋 Δ₁ H R))] :
    ⇑(oreLocalizationAlgEquiv (H := H) R hΔ hz hzi hpow) =
      oreLocalizationRingEquiv R hΔ hz hzi hpow :=
  funext fun x ↦ by rw [oreLocalizationAlgEquiv, AlgEquiv.ofCommutes_apply]

/-- The inverses of `oreLocalizationAlgEquiv` and `oreLocalizationRingEquiv` are the same map. -/
theorem coe_oreLocalizationAlgEquiv_symm
    [OreSet (Submonoid.powers (single R (HeckeCoset.mk H H z) 1 : 𝕋 Δ₁ H R))] :
    ⇑(oreLocalizationAlgEquiv (H := H) R hΔ hz hzi hpow).symm =
      (oreLocalizationRingEquiv R hΔ hz hzi hpow).symm :=
  funext fun x ↦ (AlgEquiv.symm_apply_eq _).2 <| by
    rw [coe_oreLocalizationAlgEquiv, RingEquiv.apply_symm_apply]

/-- `oreLocalizationAlgEquiv` extends the inclusion of Hecke rings. -/
@[simp]
theorem oreLocalizationAlgEquiv_oreDiv_one
    [OreSet (Submonoid.powers (single R (HeckeCoset.mk H H z) 1 : 𝕋 Δ₁ H R))] (x : 𝕋 Δ₁ H R) :
    oreLocalizationAlgEquiv R hΔ hz hzi hpow (x /ₒ 1) = mapSubmonoidRingHom R hΔ x := by
  rw [coe_oreLocalizationAlgEquiv, oreLocalizationRingEquiv_oreDiv_one]

/-- The value of `oreLocalizationAlgEquiv` at a fraction, with the denominator cleared. -/
@[simp↓]
theorem mul_oreLocalizationAlgEquiv_oreDiv
    [OreSet (Submonoid.powers (single R (HeckeCoset.mk H H z) 1 : 𝕋 Δ₁ H R))] (x : 𝕋 Δ₁ H R)
    (s : Submonoid.powers (single R (HeckeCoset.mk H H z) 1 : 𝕋 Δ₁ H R)) :
    mapSubmonoidRingHom R hΔ s * oreLocalizationAlgEquiv R hΔ hz hzi hpow (x /ₒ s) =
      mapSubmonoidRingHom R hΔ x := by
  rw [coe_oreLocalizationAlgEquiv, mul_oreLocalizationRingEquiv_oreDiv]

/-- The inverse of `oreLocalizationAlgEquiv` sends the elements of the Hecke ring of `(Δ₁, H)` to
the corresponding fractions with denominator one. -/
@[simp↓]
theorem oreLocalizationAlgEquiv_symm_mapSubmonoidRingHom
    [OreSet (Submonoid.powers (single R (HeckeCoset.mk H H z) 1 : 𝕋 Δ₁ H R))] (x : 𝕋 Δ₁ H R) :
    (oreLocalizationAlgEquiv R hΔ hz hzi hpow).symm (mapSubmonoidRingHom R hΔ x) = x /ₒ 1 := by
  rw [coe_oreLocalizationAlgEquiv_symm, oreLocalizationRingEquiv_symm_mapSubmonoidRingHom]

/-- The inverse of `oreLocalizationAlgEquiv` sends the double coset of an element `g` of `Δ₁` to
the fraction `[H g H] /ₒ 1`. -/
@[simp]
theorem oreLocalizationAlgEquiv_symm_single
    [OreSet (Submonoid.powers (single R (HeckeCoset.mk H H z) 1 : 𝕋 Δ₁ H R))] (g : Δ₁) (r : R) :
    (oreLocalizationAlgEquiv R hΔ hz hzi hpow).symm
        (single R (HeckeCoset.mk H H ⟨(g : G), hΔ g.property⟩) r) =
      single R (HeckeCoset.mk H H g) r /ₒ 1 := by
  rw [coe_oreLocalizationAlgEquiv_symm, oreLocalizationRingEquiv_symm_single]

/-- If `zⁿ g ∈ Δ₁`, the inverse of `oreLocalizationAlgEquiv` sends `[H g H]` to the fraction
`[H zⁿ g H] /ₒ [H z H]ⁿ`. -/
theorem oreLocalizationAlgEquiv_symm_single_eq_oreDiv
    [OreSet (Submonoid.powers (single R (HeckeCoset.mk H H z) 1 : 𝕋 Δ₁ H R))] {g : Δ₂} {n : ℕ}
    (hg : (z : G) ^ n * g ∈ Δ₁) (r : R) :
    (oreLocalizationAlgEquiv R hΔ hz hzi hpow).symm (single R (HeckeCoset.mk H H g) r) =
      single R (HeckeCoset.mk H H ⟨(z : G) ^ n * g, hg⟩) r /ₒ Submonoid.pow _ n := by
  rw [coe_oreLocalizationAlgEquiv_symm, oreLocalizationRingEquiv_symm_single_eq_oreDiv]

variable {A : Type*} [Semiring A] [Algebra R A] (f : 𝕋 Δ₁ H R →ₐ[R] A)
  (hf : IsUnit (f (single R (HeckeCoset.mk H H z) 1)))

/-- `HeckeCosetModule.mapSubmonoidLift` as an algebra homomorphism, for commutative coefficients. -/
noncomputable def mapSubmonoidLiftAlgHom : 𝕋 Δ₂ H R →ₐ[R] A where
  __ := mapSubmonoidLift R hΔ hz hzi hpow (f : 𝕋 Δ₁ H R →+* A) hf
  commutes' r := by
    rw [← mapSubmonoidRingHom_algebraMap R hΔ]
    exact (mapSubmonoidLift_mapSubmonoidRingHom R hΔ hz hzi hpow _ hf _).trans (f.commutes r)

/-- `mapSubmonoidLiftAlgHom` and `mapSubmonoidLift` are the same map. -/
@[simp]
theorem toRingHom_mapSubmonoidLiftAlgHom :
    (mapSubmonoidLiftAlgHom R hΔ hz hzi hpow f hf : 𝕋 Δ₂ H R →+* A) =
      mapSubmonoidLift R hΔ hz hzi hpow (f : 𝕋 Δ₁ H R →+* A)
        (by rwa [AlgHom.coe_toRingHom]) :=
  AlgHom.toRingHom_mk _ _

/-- `mapSubmonoidLiftAlgHom` coerces to the same function as `mapSubmonoidLift`. -/
theorem coe_mapSubmonoidLiftAlgHom :
    ⇑(mapSubmonoidLiftAlgHom R hΔ hz hzi hpow f hf) =
      mapSubmonoidLift R hΔ hz hzi hpow (f : 𝕋 Δ₁ H R →+* A)
        (by rwa [AlgHom.coe_toRingHom]) := by
  rw [← toRingHom_mapSubmonoidLiftAlgHom, AlgHom.coe_toRingHom]

/-- `mapSubmonoidLiftAlgHom` extends the given homomorphism. -/
@[simp↓]
theorem mapSubmonoidLiftAlgHom_mapSubmonoidRingHom (x : 𝕋 Δ₁ H R) :
    mapSubmonoidLiftAlgHom R hΔ hz hzi hpow f hf (mapSubmonoidRingHom R hΔ x) = f x := by
  rw [coe_mapSubmonoidLiftAlgHom, mapSubmonoidLift_mapSubmonoidRingHom, AlgHom.coe_toRingHom]

/-- `mapSubmonoidLiftAlgHom` restricts to the given homomorphism. -/
-- Not tagged `simp`: `toRingHom_mapSubmonoidLiftAlgHom` and the ring version already prove it.
theorem mapSubmonoidLiftAlgHom_comp_mapSubmonoidRingHom :
    (mapSubmonoidLiftAlgHom R hΔ hz hzi hpow f hf : 𝕋 Δ₂ H R →+* A).comp
      (mapSubmonoidRingHom R hΔ) = f := by
  rw [toRingHom_mapSubmonoidLiftAlgHom, mapSubmonoidLift_comp_mapSubmonoidRingHom]

/-- On the double coset of an element `g` of `Δ₁`, `mapSubmonoidLiftAlgHom` has the value
`f([H g H])`. -/
@[simp]
theorem mapSubmonoidLiftAlgHom_single (g : Δ₁) (r : R) :
    mapSubmonoidLiftAlgHom R hΔ hz hzi hpow f hf
        (single R (HeckeCoset.mk H H ⟨(g : G), hΔ g.property⟩) r) =
      f (single R (HeckeCoset.mk H H g) r) := by
  rw [coe_mapSubmonoidLiftAlgHom, mapSubmonoidLift_single, AlgHom.coe_toRingHom]

/-- If `zⁿ g ∈ Δ₁`, the value of `mapSubmonoidLiftAlgHom` at `[H g H]` is
`f([H z H])⁻ⁿ f([H zⁿ g H])`. -/
theorem pow_mul_mapSubmonoidLiftAlgHom_single {g : Δ₂} {n : ℕ} (hg : (z : G) ^ n * g ∈ Δ₁)
    (r : R) :
    f (single R (HeckeCoset.mk H H z) 1) ^ n *
        mapSubmonoidLiftAlgHom R hΔ hz hzi hpow f hf (single R (HeckeCoset.mk H H g) r) =
      f (single R (HeckeCoset.mk H H ⟨(z : G) ^ n * g, hg⟩) r) := by
  rw [coe_mapSubmonoidLiftAlgHom]
  exact pow_mul_mapSubmonoidLift_single R hΔ hz hzi hpow (f : 𝕋 Δ₁ H R →+* A) hf hg r

/-- `mapSubmonoidLiftAlgHom` sends `[H z⁻¹ H]` to the inverse of `f([H z H])`. -/
@[simp]
theorem mapSubmonoidLiftAlgHom_single_inv :
    mapSubmonoidLiftAlgHom R hΔ hz hzi hpow f hf
        (single R (HeckeCoset.mk H H ⟨(z : G)⁻¹, hzi⟩) 1) = ↑hf.unit⁻¹ := by
  rw [coe_mapSubmonoidLiftAlgHom, mapSubmonoidLift_single_inv]
  exact Units.inv_unique (by simp only [IsUnit.unit_spec, AlgHom.coe_toRingHom])

/-- The extension of an injective algebra homomorphism is injective. -/
theorem mapSubmonoidLiftAlgHom_injective (hinj : Function.Injective f) :
    Function.Injective (mapSubmonoidLiftAlgHom R hΔ hz hzi hpow f hf) := by
  rw [coe_mapSubmonoidLiftAlgHom]
  exact mapSubmonoidLift_injective R hΔ hz hzi hpow (f : 𝕋 Δ₁ H R →+* A) hf hinj

/-- `mapSubmonoidLiftAlgHom` is the only algebra homomorphism that extends the given one. -/
theorem eq_mapSubmonoidLiftAlgHom_iff {φ : 𝕋 Δ₂ H R →ₐ[R] A} :
    φ = mapSubmonoidLiftAlgHom R hΔ hz hzi hpow f hf ↔
      (φ : 𝕋 Δ₂ H R →+* A).comp (mapSubmonoidRingHom R hΔ) = f := by
  rw [← (AlgHom.toRingHom_injective (R := R)).eq_iff, toRingHom_mapSubmonoidLiftAlgHom]
  exact eq_mapSubmonoidLift_iff R hΔ hz hzi hpow _ hf

end CommSemiring

end HeckeCosetModule
