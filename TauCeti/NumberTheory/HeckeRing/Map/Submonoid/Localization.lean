/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import TauCeti.GroupTheory.OreLocalization.OreSet
public import TauCeti.NumberTheory.HeckeRing.Algebra
public import TauCeti.NumberTheory.HeckeRing.Map.Submonoid.Basic
public import TauCeti.NumberTheory.HeckeRing.Normalizer
public import TauCeti.RingTheory.OreLocalization.Ring

/-!
# Enlarging the submonoid of a Hecke ring by inverting a double coset

Let `H` be a subgroup of a group `G`, and let `Δ₁ ≤ Δ₂` be submonoids of `G` that form Hecke pairs
with `H`. Let `z ∈ Δ₁` normalize `H`, for instance a central element of `Δ₁`, with `z⁻¹ ∈ Δ₂` and
such that for every `g ∈ Δ₂` some `zⁿ g` with `n ≥ 0` lies in `Δ₁`. Then the double coset `[H z H]`
is invertible in the Hecke ring of `(Δ₂, H)`, and this file proves that this ring is the
localization of the Hecke ring of `(Δ₁, H)` at the powers of `[H z H]`. Hence a ring homomorphism
from the Hecke ring of `(Δ₁, H)` that sends `[H z H]` to a unit extends uniquely to the Hecke ring
of `(Δ₂, H)`. If `z` is central in `Δ₁`, then `[H z H]` is central in the Hecke ring of `(Δ₁, H)`.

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

* `IsHeckeTriple.of_forall_exists_pow_mul_mem`: if `(Δ₁, H)` is a Hecke pair, so is `(Δ₂, H)`.
* `HeckeCosetModule.single_mem_center`: the double coset of a central element of `Δ` is central.
* `HeckeCosetModule.nonempty_oreSet_powers_single`: the powers of `[H z H]` form an Ore set in the
  Hecke ring of `(Δ₁, H)`.
* `HeckeCosetModule.exists_single_pow_mul_mem_range_mapSubmonoidRingHom`: every element of the Hecke
  ring of `(Δ₂, H)` times a power of `[H z H]` comes from the Hecke ring of `(Δ₁, H)`.
* `HeckeCosetModule.mapSubmonoid_ringHom_ext`, `HeckeCosetModule.eq_mapSubmonoidLift_iff`:
  uniqueness of the extension.
* `HeckeCosetModule.pow_mul_mapSubmonoidLift_single`: the extension on double cosets.

## References

* P. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. Le Hung, J. Newton, P. Scholze, R. Taylor
  and J. Thorne, *Potential automorphy over CM fields*, Ann. of Math. 197 (2023), §2.1.9.
-/

public section

open OreLocalization
open scoped HeckeCosetModule

/-- **Enlarging the submonoid of a Hecke pair by inverting an element**: let `(Δ₁, H)` be a Hecke
pair and `z ∈ Δ₁`. If `Δ₁ ≤ Δ₂` and every `g ∈ Δ₂` has some `zⁿ g` in `Δ₁`, then `(Δ₂, H)` is a
Hecke pair. -/
theorem IsHeckeTriple.of_forall_exists_pow_mul_mem {G : Type*} [Group G] {Δ₁ Δ₂ : Submonoid G}
    {H : Subgroup G} [IsHeckeTriple Δ₁ H H] (hΔ : Δ₁ ≤ Δ₂) {z : G} (hz : z ∈ Δ₁)
    (hpow : ∀ g ∈ Δ₂, ∃ n : ℕ, z ^ n * g ∈ Δ₁) : IsHeckeTriple Δ₂ H H := by
  have hc := IsHeckeTriple.le_commensurator_left (Δ := Δ₁) (H₁ := H) H
  refine .of_diagonal ((IsHeckeTriple.left_le (Δ := Δ₁) H).trans hΔ) fun g hg ↦ ?_
  obtain ⟨n, hn⟩ := hpow g hg
  exact (Subgroup.mul_mem_cancel_left _ (pow_mem (hc hz) n)).1 (hc hn)

/-- A central element of `Δ` normalizes every subgroup `H` that forms a Hecke pair with `Δ`. -/
theorem IsHeckeTriple.mem_normalizer_of_mem_center {G : Type*} [Group G] {Δ : Submonoid G}
    {H : Subgroup G} [IsHeckeTriple Δ H H] {z : Δ} (hz : z ∈ Submonoid.center Δ) :
    (z : G) ∈ Subgroup.normalizer (H : Set G) :=
  Subgroup.centralizer_le_normalizer _ <| Subgroup.mem_centralizer_iff.2 fun h hh ↦
    congrArg Subtype.val
      (Submonoid.mem_center_iff.1 hz ⟨h, IsHeckeTriple.mem_of_mem_left (Δ := Δ) H hh⟩)

namespace HeckeCosetModule

variable {G : Type*} [Group G] {Δ Δ₁ Δ₂ : Submonoid G} {H : Subgroup G} (R : Type*)

section Center

variable [Semiring R]

/-- The double coset of an element `x` that normalizes `H`, times a basis element with arbitrary
coefficient. -/
private theorem single_mul_single_apply [IsHeckeTriple Δ H H] {x : Δ}
    (hx : (x : G) ∈ Subgroup.normalizer (H : Set G)) (g : Δ) (r : R) :
    single R (HeckeCoset.mk H H x) 1 * single R (HeckeCoset.mk H H g) r =
      single R (HeckeCoset.mk H H (x * g)) r := by
  rw [← smul_single_one R (HeckeCoset.mk H H (x * g)) r,
    ← single_mul_single_of_mem_normalizer R hx, single_mul_single, single_mul_single, one_smul,
    one_smul, one_smul]

/-- **The double coset of a central element is central**: if `z` is central in `Δ`, then `[H z H]`
is central in the Hecke ring of `(Δ, H)`. -/
theorem single_mem_center [IsHeckeTriple Δ H H] {z : Δ} (hz : z ∈ Submonoid.center Δ) :
    single R (HeckeCoset.mk H H z) 1 ∈ Submonoid.center (𝕋 Δ H R) := by
  have hzH := IsHeckeTriple.mem_normalizer_of_mem_center (H := H) hz
  refine Submonoid.mem_center_iff.2 fun f ↦ ?_
  induction f using induction_linear with
  | h0 => exact (Commute.zero_left _).eq
  | hadd f g hf hg => exact (Commute.add_left hf hg).eq
  | hsingle D r =>
    induction D using HeckeCoset.induction with | h g =>
    rw [single_mul_single_apply R hzH, ← Submonoid.mem_center_iff.1 hz g,
      ← smul_single_one R (HeckeCoset.mk H H (g * z)) r,
      ← single_mul_single_of_mem_normalizer_right R hzH, single_mul_single, single_mul_single,
      one_smul, one_smul]

end Center

variable [IsHeckeTriple Δ₁ H H] [IsHeckeTriple Δ₂ H H] (hΔ : Δ₁ ≤ Δ₂) {z : Δ₁}
  (hz : (z : G) ∈ Subgroup.normalizer (H : Set G)) (hzi : (z : G)⁻¹ ∈ Δ₂)
  (hpow : ∀ g ∈ Δ₂, ∃ n : ℕ, (z : G) ^ n * g ∈ Δ₁)

section Semiring

variable [Semiring R]

/-- A ring homomorphism that sends `a` to a unit sends the powers of `a` to units. -/
private theorem isUnit_of_mem_powers {A S : Type*} [Semiring A] [Semiring S] {f : A →+* S} {a : A}
    (ha : IsUnit (f a)) (s : Submonoid.powers a) : IsUnit (f s) :=
  Submonoid.powers_le (P := (IsUnit.submonoid S).comap f).2 ha s.property

include hz hzi in
/-- The double coset of an element `z` of `Δ₁` that normalizes `H`, with `z⁻¹ ∈ Δ₂`, is a unit in
the Hecke ring of `(Δ₂, H)`. -/
theorem isUnit_mapSubmonoidRingHom_single :
    IsUnit (mapSubmonoidRingHom R hΔ (single R (HeckeCoset.mk H H z) 1)) := by
  rw [mapSubmonoidRingHom_single, HeckeCoset.map_mk]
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
  rw [← map_pow, single_pow_of_mem_normalizer R hz, mapSubmonoidRingHom_single,
    mapSubmonoidRingHom_single, HeckeCoset.map_mk, HeckeCoset.map_mk,
    single_mul_single_apply R (by simpa using pow_mem hz n)]
  exact congrArg (single R · r) (HeckeCoset.mk_congr_val (by simp))

include hz hpow in
/-- **Denominators**: every element of the Hecke ring of `(Δ₂, H)`, multiplied by a power of
`[H z H]`, comes from the Hecke ring of `(Δ₁, H)`. -/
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

variable {S : Type*} [Semiring S]

include hz hzi hpow in
/-- **Uniqueness of extensions**: two ring homomorphisms from the Hecke ring of `(Δ₂, H)` that agree
on the Hecke ring of `(Δ₁, H)` are equal. -/
theorem mapSubmonoid_ringHom_ext {φ ψ : 𝕋 Δ₂ H R →+* S}
    (h : φ.comp (mapSubmonoidRingHom R hΔ) = ψ.comp (mapSubmonoidRingHom R hΔ)) : φ = ψ := by
  ext x
  obtain ⟨n, y, hy⟩ := exists_single_pow_mul_mem_range_mapSubmonoidRingHom R hΔ hz hpow x
  have h' (y : 𝕋 Δ₁ H R) : φ (mapSubmonoidRingHom R hΔ y) = ψ (mapSubmonoidRingHom R hΔ y) :=
    RingHom.congr_fun h y
  refine (((isUnit_mapSubmonoidRingHom_single R hΔ hz hzi).map φ).pow n).mul_left_cancel ?_
  rw [← map_pow, ← map_mul, ← hy, h', hy, map_mul, map_pow, map_pow, h']

include hz hpow in
private theorem exists_mem_powers_mul_mem_range (x : 𝕋 Δ₂ H R) :
    ∃ s : Submonoid.powers (single R (HeckeCoset.mk H H z) 1 : 𝕋 Δ₁ H R),
      mapSubmonoidRingHom R hΔ s * x ∈ Set.range (mapSubmonoidRingHom R hΔ) := by
  obtain ⟨n, hn⟩ := exists_single_pow_mul_mem_range_mapSubmonoidRingHom R hΔ hz hpow x
  exact ⟨⟨_, n, rfl⟩, by simpa only [map_pow] using hn⟩

include hΔ hz hzi hpow in
/-- The powers of `[H z H]` form a left Ore set in the Hecke ring of `(Δ₁, H)`, if `z` normalizes
`H`, `z⁻¹ ∈ Δ₂` and every element of `Δ₂` is brought into `Δ₁` by a power of `z`. -/
theorem nonempty_oreSet_powers_single :
    Nonempty (OreSet (Submonoid.powers (single R (HeckeCoset.mk H H z) 1 : 𝕋 Δ₁ H R))) :=
  nonempty_oreSet_of_injective (mapSubmonoidRingHom R hΔ) (mapSubmonoidRingHom_injective R hΔ)
    (isUnit_of_mem_powers (isUnit_mapSubmonoidRingHom_single R hΔ hz hzi))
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
  ringEquivOfInjective (mapSubmonoidRingHom R hΔ)
    (isUnit_of_mem_powers (isUnit_mapSubmonoidRingHom_single R hΔ hz hzi))
    (mapSubmonoidRingHom_injective R hΔ) (exists_mem_powers_mul_mem_range R hΔ hz hpow)

/-- `oreLocalizationRingEquiv` extends the inclusion of Hecke rings. -/
@[simp]
theorem oreLocalizationRingEquiv_oreDiv_one (x : 𝕋 Δ₁ H R) :
    oreLocalizationRingEquiv R hΔ hz hzi hpow (x /ₒ 1) = mapSubmonoidRingHom R hΔ x :=
  ringEquivOfInjective_oreDiv_one _ _ _ _ x

/-- The inverse of `oreLocalizationRingEquiv` sends the elements of the Hecke ring of `(Δ₁, H)` to
the corresponding fractions with denominator one. -/
@[simp]
theorem oreLocalizationRingEquiv_symm_mapSubmonoidRingHom (x : 𝕋 Δ₁ H R) :
    (oreLocalizationRingEquiv R hΔ hz hzi hpow).symm (mapSubmonoidRingHom R hΔ x) =
      x /ₒ 1 :=
  ringEquivOfInjective_symm_apply _ _ _ _ x

end Localization

section Lift

/-- The homomorphism to the units of `S` on the powers of an element `a` with `f a` a unit. -/
private noncomputable def powersUnitHom {A : Type*} [Semiring A] {f : A →+* S} {a : A}
    (ha : IsUnit (f a)) : Submonoid.powers a →* Sˣ :=
  IsUnit.liftRight ((f : A →* S).comp (Submonoid.powers a).subtype) (isUnit_of_mem_powers ha)

private theorem coe_powersUnitHom {A : Type*} [Semiring A] {f : A →+* S} {a : A} (ha : IsUnit (f a))
    (s : Submonoid.powers a) : f s = powersUnitHom ha s :=
  (IsUnit.coe_liftRight ((f : A →* S).comp (Submonoid.powers a).subtype) _ s).symm

variable (f : 𝕋 Δ₁ H R →+* S) (hf : IsUnit (f (single R (HeckeCoset.mk H H z) 1)))

/-- **The universal property of the enlarged Hecke ring**: a ring homomorphism from the Hecke ring
of `(Δ₁, H)` that sends `[H z H]` to a unit extends to the Hecke ring of `(Δ₂, H)`. -/
noncomputable def mapSubmonoidLift : 𝕋 Δ₂ H R →+* S :=
  letI := (nonempty_oreSet_powers_single (H := H) R hΔ hz hzi hpow).some
  (universalHom f (powersUnitHom hf) (coe_powersUnitHom hf)).comp
    (oreLocalizationRingEquiv R hΔ hz hzi hpow).symm.toRingHom

/-- `mapSubmonoidLift` extends the given homomorphism. -/
@[simp]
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

/-- **The extension on double cosets**: if `zⁿ g ∈ Δ₁`, the value at `[H g H]` is
`f([H z H])⁻ⁿ f([H zⁿ g H])`. -/
theorem pow_mul_mapSubmonoidLift_single {g : Δ₂} {n : ℕ} (hg : (z : G) ^ n * g ∈ Δ₁) (r : R) :
    f (single R (HeckeCoset.mk H H z) 1) ^ n *
        mapSubmonoidLift R hΔ hz hzi hpow f hf (single R (HeckeCoset.mk H H g) r) =
      f (single R (HeckeCoset.mk H H ⟨(z : G) ^ n * g, hg⟩) r) := by
  have h := mapSubmonoidLift_mapSubmonoidRingHom R hΔ hz hzi hpow f hf
  rw [← h (single R (HeckeCoset.mk H H z) 1), ← map_pow, ← map_mul,
    mapSubmonoidRingHom_single_pow_mul_single R hΔ hz hg, h]

/-- The extension of an injective homomorphism is injective. -/
theorem mapSubmonoidLift_injective (hinj : Function.Injective f) :
    Function.Injective (mapSubmonoidLift R hΔ hz hzi hpow f hf) := by
  let := (nonempty_oreSet_powers_single (H := H) R hΔ hz hzi hpow).some
  exact (universalHom_injective f _ (coe_powersUnitHom hf) hinj).comp (RingEquiv.injective _)

end Lift

end Semiring

section CommSemiring

variable [CommSemiring R]

/-- The inclusion of Hecke rings respects the algebra structures. -/
@[simp]
theorem mapSubmonoidRingHom_algebraMap (r : R) :
    mapSubmonoidRingHom R hΔ (algebraMap R (𝕋 Δ₁ H R) r) = algebraMap R (𝕋 Δ₂ H R) r := by
  rw [algebraMap_eq_single, algebraMap_eq_single, mapSubmonoidRingHom_single, HeckeCoset.map_one]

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
@[simp]
theorem coe_oreLocalizationAlgEquiv
    [OreSet (Submonoid.powers (single R (HeckeCoset.mk H H z) 1 : 𝕋 Δ₁ H R))] :
    ⇑(oreLocalizationAlgEquiv (H := H) R hΔ hz hzi hpow) =
      oreLocalizationRingEquiv R hΔ hz hzi hpow :=
  (rfl)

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
      mapSubmonoidLift R hΔ hz hzi hpow (f : 𝕋 Δ₁ H R →+* A) hf :=
  (rfl)

end CommSemiring

end HeckeCosetModule
