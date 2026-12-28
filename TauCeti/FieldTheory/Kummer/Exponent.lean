/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.FieldTheory.Kummer.PowerClassDescent
public import TauCeti.RingTheory.RootsOfUnity.ZMod
import TauCeti.Data.ZMod.Two
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.FieldTheory.KrullTopology
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# Exponents of the Kummer pairing

Let `E/L` be an extension of fields, `ζ ∈ Lˣ` a primitive `n`-th root of unity and `F → L` a
homomorphism from a commutative ring `F` such that every unit `a` of `F` has an `n`-th root `x` in
`E`. For `σ ∈ Gal(E/L)` the ratio `σ x / x` is an `n`-th root of unity which depends only on `σ`
and `a`. The *Kummer exponent* `κ σ a ∈ ℤ/n` is defined by `σ x = ζ ^ κ σ a * x`. It is additive in
`σ` and in `a`.

Two automorphisms `σ` and `τ` then give the alternating form
`(a, b) ↦ κ σ a * κ τ b - κ τ a * κ σ b` on `Fˣ`, or equivalently a homomorphism `⋀² Fˣ → ℤ/n`. As a
function of `σ` and `τ` its value on `a ∧ b` is the antisymmetrized cup product of the Kummer
characters of `a` and `b`. We write `⟨σ, τ⟩` for this homomorphism.

If a power class `x` gives the cocycle `(σ, τ) ↦ ζ ^ (⟨σ, τ⟩(ω) / 2)` for some `ω ∈ ⋀² Fˣ`, in the
sense of `TauCeti.IsConnectingCocycle`, then for Galois `E/L` the vanishing of all the pairings
`⟨σ, τ⟩(ω)` lets `x` descend to a class of an element of `Lˣ`; if `Gal(E/L)` is commutative and `n`
is odd, this vanishing is also necessary, since a cocycle arising from a descended class is
symmetric while the pairing is alternating. Here `/ 2` is multiplication by `2⁻¹` in `ℤ/n`, which is
the inverse of `2` for odd `n`.

The multiplicative counterpart of `κ σ a` for a fixed root, with values in the top field, is
`TauCeti.kummerCharacterOfPowEq`.

## Main definitions

* `IsPrimitiveRoot.kummerExponent hζ hE`: the biadditive map `(σ, a) ↦ κ σ a`.
* `IsPrimitiveRoot.kummerExteriorPairing hζ hE σ τ`: the homomorphism `⋀² Fˣ → ℤ/n` sending
  `a ∧ b` to `κ σ a * κ τ b - κ τ a * κ σ b`.

## Main results

* `IsPrimitiveRoot.apply_mul_eq_add_of_forall_apply_eq`: exponents `u σ` with
  `σ y = ζ ^ u σ * y` for some `y ≠ 0` are additive in `σ`.
* `IsPrimitiveRoot.apply_eq_rootHom_kummerExponent_mul`: the defining property
  `σ x = ζ ^ κ σ a * x`, and `IsPrimitiveRoot.kummerExponent_eq_iff`: its uniqueness.
* `IsPrimitiveRoot.kummerExponent_eq_iff_restrictNormalHom`,
  `IsPrimitiveRoot.kummerExponent_restrictNormalHom`,
  `IsPrimitiveRoot.kummerExteriorPairing_restrictNormalHom`: the exponents and the pairing can be
  computed in a normal subextension containing the roots involved.
* `IsPrimitiveRoot.isLocallyConstant_kummerExponent`: `κ σ a` is locally constant in `σ`.
* `IsPrimitiveRoot.kummerExteriorPairing_swap`: exchanging `σ` and `τ` changes the sign.
* `IsPrimitiveRoot.kummerExteriorPairing_self`, `IsPrimitiveRoot.kummerExteriorPairing_mul_left`,
  `IsPrimitiveRoot.kummerExteriorPairing_mul_right`: the pairing vanishes for `σ = τ` and is
  additive in `σ` and in `τ`.
* `IsPrimitiveRoot.isConnectingCocycle_mul_kummerExteriorPairing_add`,
  `IsPrimitiveRoot.isConnectingCocycle_inv_kummerExteriorPairing_neg`: the cocycles
  `ζ ^ (⟨σ, τ⟩(ω) / 2)` arising from power classes are additive in `ω`.
* `IsPrimitiveRoot.mem_range_of_isConnectingCocycle_kummerExteriorPairing`,
  `IsPrimitiveRoot.kummerExteriorPairing_eq_zero_of_mem_range`,
  `IsPrimitiveRoot.mem_range_iff_of_isConnectingCocycle_kummerExteriorPairing`: descent when the
  pairings vanish, the converse for commuting automorphisms, and the equivalence for commutative
  `Gal(E/L)`.

## References

* S. Lang, *Algebra*, Graduate Texts in Mathematics 211, Springer (2002), Chapter VI, §8.
-/

public section

open Additive TauCeti

namespace IsPrimitiveRoot

variable {F L E : Type*} [CommRing F] [Field L] [Field E] [Algebra F L] [Algebra F E] [Algebra L E]
  [IsScalarTower F L E] {n : ℕ} [NeZero n] {ζ : Lˣ}

/-- For an `n`-th root `x` of `a`, the ratio `σ x / x` is `ζ ^ k` for a unique `k ∈ ℤ/n`, which does
not depend on the choice of `x`. -/
private theorem existsUnique_kummerExponent (hζ : IsPrimitiveRoot ζ n)
    (hE : ∀ a : F, IsUnit a → ∃ x : E, x ^ n = algebraMap F E a) (σ : Gal(E/L)) (a : Fˣ) :
    ∃! k : ZMod n, ∀ x : E, x ^ n = algebraMap F E a →
      σ x = algebraMap L E ((hζ.rootHom k).toMul : Lˣ) * x := by
  have : HasEnoughRootsOfUnity L n := ⟨⟨ζ, coe_units_iff.2 hζ⟩, inferInstance⟩
  obtain ⟨y, hy⟩ := hE a a.isUnit
  have hy' : y ^ n = algebraMap L E (algebraMap F L a) :=
    hy.trans (IsScalarTower.algebraMap_apply F L E _)
  obtain ⟨z, hz⟩ := σ.exists_apply_eq_algebraMap_mul_of_pow_eq hy'
  have hσ : σ y ^ n = y ^ n := by rw [← map_pow, hy', σ.commutes]
  rw [hz, mul_pow, mul_eq_right₀ (pow_ne_zero _ (ne_zero_of_pow_eq_algebraMap hy))] at hσ
  have hzn : z ^ n = 1 := Units.ext <| (algebraMap L E).injective <| by
    rw [Units.val_pow_eq_pow_val, map_pow, hσ, Units.val_one, map_one]
  obtain ⟨k, hk⟩ := hζ.exists_rootHom_eq (u := ofMul z) (by rw [← ofMul_pow, hzn, ofMul_one])
  refine existsUnique_of_exists_of_unique ⟨k, fun x hx ↦ ?_⟩ fun k₁ k₂ h₁ h₂ ↦
    hζ.injective_map_rootHom_mul (algebraMap L E).injective
      (IsRegular.of_ne_zero (ne_zero_of_pow_eq_algebraMap hy)).right
      ((h₁ y hy).symm.trans (h₂ y hy))
  obtain ⟨c, rfl⟩ := exists_eq_algebraMap_mul_of_pow_eq (K := L) (hx.trans hy.symm)
  rw [map_mul, σ.commutes, hz, hk, toMul_ofMul, mul_left_comm]

/-- If every `σ ∈ Gal(E/L)` multiplies some `y ≠ 0` by `ζ ^ u σ`, the exponents `u σ` are additive
in `σ`. -/
theorem apply_mul_eq_add_of_forall_apply_eq (hζ : IsPrimitiveRoot ζ n) {y : E} (hy : y ≠ 0)
    {u : Gal(E/L) → ZMod n} (hu : ∀ σ, σ y = algebraMap L E ((hζ.rootHom (u σ)).toMul : Lˣ) * y)
    (σ τ : Gal(E/L)) : u (σ * τ) = u σ + u τ := by
  refine hζ.injective_map_rootHom_mul (algebraMap L E).injective (IsRegular.of_ne_zero hy).right ?_
  dsimp only
  rw [← hu, AlgEquiv.mul_apply, hu τ, map_mul, AlgEquiv.commutes, hu σ, map_add, toMul_add,
    Units.val_mul, map_mul]
  ring

/-- The exponent chosen from `existsUnique_kummerExponent` is additive in the unit `a`. -/
private theorem choose_kummerExponent_mul (hζ : IsPrimitiveRoot ζ n)
    (hE : ∀ a : F, IsUnit a → ∃ x : E, x ^ n = algebraMap F E a) (σ : Gal(E/L)) (a b : Fˣ) :
    (existsUnique_kummerExponent hζ hE σ (a * b)).exists.choose =
      (existsUnique_kummerExponent hζ hE σ a).exists.choose +
        (existsUnique_kummerExponent hζ hE σ b).exists.choose := by
  obtain ⟨x, hx⟩ := hE a a.isUnit
  obtain ⟨y, hy⟩ := hE b b.isUnit
  have hxy : (x * y) ^ n = algebraMap F E (a * b : Fˣ) := by
    rw [mul_pow, hx, hy, Units.val_mul, map_mul]
  refine hζ.injective_map_rootHom_mul (algebraMap L E).injective
    (IsRegular.of_ne_zero (ne_zero_of_pow_eq_algebraMap hxy)).right ?_
  dsimp only
  rw [← (existsUnique_kummerExponent hζ hE σ (a * b)).exists.choose_spec _ hxy, map_mul,
    (existsUnique_kummerExponent hζ hE σ a).exists.choose_spec _ hx,
    (existsUnique_kummerExponent hζ hE σ b).exists.choose_spec _ hy, map_add, toMul_add,
    Units.val_mul, map_mul]
  ring

/-- The **Kummer exponent**: for a primitive `n`-th root of unity `ζ ∈ Lˣ` and an extension `E/L`
in which every unit of `F` has an `n`-th root, the biadditive map `(σ, a) ↦ κ σ a ∈ ℤ/n` with
`σ x = ζ ^ κ σ a * x` for every `n`-th root `x ∈ E` of `a`
(`IsPrimitiveRoot.apply_eq_rootHom_kummerExponent_mul`). -/
noncomputable def kummerExponent (hζ : IsPrimitiveRoot ζ n)
    (hE : ∀ a : F, IsUnit a → ∃ x : E, x ^ n = algebraMap F E a) :
    Additive Gal(E/L) →+ Additive Fˣ →+ ZMod n :=
  .mk' (fun σ ↦ .mk' (fun a ↦ (existsUnique_kummerExponent hζ hE σ.toMul a.toMul).exists.choose)
      fun a b ↦ choose_kummerExponent_mul hζ hE σ.toMul a.toMul b.toMul) fun σ τ ↦
    AddMonoidHom.ext fun a ↦ by
      obtain ⟨x, hx⟩ := hE a.toMul a.toMul.isUnit
      simp only [add_apply, AddMonoidHom.mk'_apply, toMul_add]
      exact hζ.apply_mul_eq_add_of_forall_apply_eq (ne_zero_of_pow_eq_algebraMap hx)
        (fun σ ↦ (existsUnique_kummerExponent hζ hE σ a.toMul).exists.choose_spec x hx)
        σ.toMul τ.toMul

section kummerExponent

variable (hζ : IsPrimitiveRoot ζ n) (hE : ∀ a : F, IsUnit a → ∃ x : E, x ^ n = algebraMap F E a)

/-- **The defining property of the Kummer exponent**: `σ x = ζ ^ κ σ a * x` if `x ^ n = a`. -/
theorem apply_eq_rootHom_kummerExponent_mul (σ : Gal(E/L)) {a : Fˣ} {x : E}
    (hx : x ^ n = algebraMap F E a) :
    σ x =
      algebraMap L E ((hζ.rootHom (hζ.kummerExponent hE (ofMul σ) (ofMul a))).toMul : Lˣ) * x := by
  simpa only [kummerExponent, AddMonoidHom.mk'_apply, toMul_ofMul] using
    (existsUnique_kummerExponent hζ hE σ a).exists.choose_spec x hx

/-- The Kummer exponent `κ σ a` is the unique `k` with `σ x = ζ ^ k * x`, for any one `n`-th root
`x` of `a`. -/
theorem kummerExponent_eq_iff {σ : Gal(E/L)} {a : Fˣ} {x : E} (hx : x ^ n = algebraMap F E a)
    {k : ZMod n} :
    hζ.kummerExponent hE (ofMul σ) (ofMul a) = k ↔
      σ x = algebraMap L E ((hζ.rootHom k).toMul : Lˣ) * x := by
  rw [apply_eq_rootHom_kummerExponent_mul hζ hE σ hx]
  exact (hζ.injective_map_rootHom_mul (algebraMap L E).injective
    (IsRegular.of_ne_zero (ne_zero_of_pow_eq_algebraMap hx)).right).eq_iff.symm

/-- The Kummer exponent `κ σ a` vanishes exactly when `σ` fixes any one `n`-th root of `a`. -/
theorem kummerExponent_eq_zero_iff {σ : Gal(E/L)} {a : Fˣ} {x : E}
    (hx : x ^ n = algebraMap F E a) :
    hζ.kummerExponent hE (ofMul σ) (ofMul a) = 0 ↔ σ x = x := by
  rw [kummerExponent_eq_iff hζ hE hx, map_zero, toMul_zero, Units.val_one, map_one, one_mul]

/-- **The Kummer exponent in a subextension.** Let `K` be an intermediate field of `E/L`, normal
over `L`, that contains an `n`-th root `x` of `a`. The Kummer exponent `κ σ a` is the unique `k`
such that the restriction of `σ` to `K` multiplies `x` by `ζ ^ k`. -/
theorem kummerExponent_eq_iff_restrictNormalHom {K : IntermediateField L E} [Normal L K]
    {σ : Gal(E/L)} {a : Fˣ} {x : K} (hx : (x : E) ^ n = algebraMap F E a) {k : ZMod n} :
    hζ.kummerExponent hE (ofMul σ) (ofMul a) = k ↔
      AlgEquiv.restrictNormalHom K σ x = algebraMap L K ((hζ.rootHom k).toMul : Lˣ) * x := by
  rw [kummerExponent_eq_iff hζ hE hx, ← (algebraMap K E).injective.eq_iff, map_mul,
    ← IsScalarTower.algebraMap_apply, IntermediateField.algebraMap_apply,
    IntermediateField.algebraMap_apply, AlgEquiv.restrictNormalHom_apply]

/-- **Restriction of the Kummer exponent.** Let `K` be an intermediate field of `E/L`, normal over
`L`, and let `F' → F` be a homomorphism of rings over `L` such that every unit of `F'` has an
`n`-th root in `K`. On units of `F'`, the Kummer exponents of `σ ∈ Gal(E/L)` and of its restriction
to `K` agree. -/
theorem kummerExponent_restrictNormalHom {F' : Type*} [CommRing F'] [Algebra F' L]
    {K : IntermediateField L E} [Normal L K] [Algebra F' K] [IsScalarTower F' L K]
    (hK : ∀ a : F', IsUnit a → ∃ x : K, x ^ n = algebraMap F' K a) {f : F' →+* F}
    (hf : (algebraMap F L).comp f = algebraMap F' L) (σ : Gal(E/L)) (a : Additive F'ˣ) :
    hζ.kummerExponent hK (ofMul (AlgEquiv.restrictNormalHom K σ)) a =
      hζ.kummerExponent hE (ofMul σ) ((Units.map (f : F' →* F)).toAdditive a) := by
  obtain ⟨x, hx⟩ := hK a.toMul a.toMul.isUnit
  have hx' : (x : E) ^ n = algebraMap F E (Units.map (f : F' →* F) a.toMul) := by
    have h := congrArg (algebraMap K E) hx
    rw [IsScalarTower.algebraMap_apply F' L K, ← hf, ← IsScalarTower.algebraMap_apply L K E] at h
    simpa [← IsScalarTower.algebraMap_apply F L E] using h
  exact ((kummerExponent_eq_iff_restrictNormalHom hζ hE hx').2
    (apply_eq_rootHom_kummerExponent_mul hζ hK _ hx)).symm

/-- The Kummer exponent `κ σ a` is locally constant in `σ`. -/
theorem isLocallyConstant_kummerExponent (a : Additive Fˣ) :
    IsLocallyConstant fun σ : Gal(E/L) ↦ hζ.kummerExponent hE (ofMul σ) a := by
  obtain ⟨x, hx⟩ := hE a.toMul a.toMul.isUnit
  have hx0 : x ≠ 0 := ne_zero_of_pow_eq_algebraMap hx
  have hint : IsIntegral L x := .of_pow (NeZero.pos n) <| by
    rw [hx, IsScalarTower.algebraMap_apply F L E]
    exact isIntegral_algebraMap
  refine .desc _ (fun k ↦ algebraMap L E ((hζ.rootHom k).toMul : Lˣ) * x) ?_
    (hζ.injective_map_rootHom_mul (algebraMap L E).injective (IsRegular.of_ne_zero hx0).right)
  convert hint.isLocallyConstant_apply using 2 with σ
  exact (apply_eq_rootHom_kummerExponent_mul hζ hE σ hx).symm

/-- The homomorphism `⋀² Fˣ → ℤ/n` attached to two automorphisms `σ` and `τ`, sending `a ∧ b` to
`κ σ a * κ τ b - κ τ a * κ σ b` for the Kummer exponents `κ`. -/
noncomputable def kummerExteriorPairing (σ τ : Gal(E/L)) :
    ⋀[ℤ]^2 (Additive Fˣ) →ₗ[ℤ] ZMod n :=
  LinearMap.mul' ℤ (ZMod n) ∘ₗ TensorProduct.map
    (hζ.kummerExponent hE (ofMul σ)).toIntLinearMap
    (hζ.kummerExponent hE (ofMul τ)).toIntLinearMap ∘ₗ exteriorPower.antisymmetrizeTwo

@[simp]
theorem kummerExteriorPairing_ιMulti (σ τ : Gal(E/L)) (a b : Additive Fˣ) :
    hζ.kummerExteriorPairing hE σ τ (exteriorPower.ιMulti ℤ 2 ![a, b]) =
      hζ.kummerExponent hE (ofMul σ) a * hζ.kummerExponent hE (ofMul τ) b -
        hζ.kummerExponent hE (ofMul τ) a * hζ.kummerExponent hE (ofMul σ) b := by
  simp only [kummerExteriorPairing, LinearMap.comp_apply, exteriorPower.antisymmetrizeTwo_ιMulti,
    map_sub, TensorProduct.map_tmul, LinearMap.mul'_apply, AddMonoidHom.coe_toIntLinearMap]
  rw [mul_comm (hζ.kummerExponent hE (ofMul σ) b)]

/-- Exchanging the two automorphisms changes the sign of the pairing. -/
theorem kummerExteriorPairing_swap (σ τ : Gal(E/L)) (z : ⋀[ℤ]^2 (Additive Fˣ)) :
    hζ.kummerExteriorPairing hE τ σ z = -hζ.kummerExteriorPairing hE σ τ z := by
  have : hζ.kummerExteriorPairing hE τ σ = -hζ.kummerExteriorPairing hE σ τ :=
    exteriorPower.linearMap_ext_ιMulti_two fun a b ↦ by simp
  rw [this, LinearMap.neg_apply]

/-- The pairing is alternating in the two automorphisms. -/
@[simp]
theorem kummerExteriorPairing_self (σ : Gal(E/L)) : hζ.kummerExteriorPairing hE σ σ = 0 :=
  exteriorPower.linearMap_ext_ιMulti_two fun a b ↦ by simp

@[simp]
theorem kummerExteriorPairing_one_left (τ : Gal(E/L)) : hζ.kummerExteriorPairing hE 1 τ = 0 :=
  exteriorPower.linearMap_ext_ιMulti_two fun a b ↦ by simp

@[simp]
theorem kummerExteriorPairing_one_right (σ : Gal(E/L)) : hζ.kummerExteriorPairing hE σ 1 = 0 :=
  exteriorPower.linearMap_ext_ιMulti_two fun a b ↦ by simp

/-- The pairing is additive in the first automorphism. -/
theorem kummerExteriorPairing_mul_left (σ σ' τ : Gal(E/L)) :
    hζ.kummerExteriorPairing hE (σ * σ') τ =
      hζ.kummerExteriorPairing hE σ τ + hζ.kummerExteriorPairing hE σ' τ :=
  exteriorPower.linearMap_ext_ιMulti_two fun a b ↦ by
    simp only [LinearMap.add_apply, kummerExteriorPairing_ιMulti, ofMul_mul, map_add, add_apply]
    ring

/-- The pairing is additive in the second automorphism. -/
theorem kummerExteriorPairing_mul_right (σ τ τ' : Gal(E/L)) :
    hζ.kummerExteriorPairing hE σ (τ * τ') =
      hζ.kummerExteriorPairing hE σ τ + hζ.kummerExteriorPairing hE σ τ' :=
  exteriorPower.linearMap_ext_ιMulti_two fun a b ↦ by
    simp only [LinearMap.add_apply, kummerExteriorPairing_ιMulti, ofMul_mul, map_add, add_apply]
    ring

/-- **Restriction of the Kummer pairing.** In the situation of
`IsPrimitiveRoot.kummerExponent_restrictNormalHom`, the pairing of the restrictions of `σ` and `τ`
to `K` on `⋀² F'ˣ` is the pairing of `σ` and `τ` on the image in `⋀² Fˣ`. -/
theorem kummerExteriorPairing_restrictNormalHom {F' : Type*} [CommRing F'] [Algebra F' L]
    {K : IntermediateField L E} [Normal L K] [Algebra F' K] [IsScalarTower F' L K]
    (hK : ∀ a : F', IsUnit a → ∃ x : K, x ^ n = algebraMap F' K a) {f : F' →+* F}
    (hf : (algebraMap F L).comp f = algebraMap F' L) (σ τ : Gal(E/L))
    (ω : ⋀[ℤ]^2 (Additive F'ˣ)) :
    hζ.kummerExteriorPairing hK (AlgEquiv.restrictNormalHom K σ) (AlgEquiv.restrictNormalHom K τ)
        ω =
      hζ.kummerExteriorPairing hE σ τ
        (exteriorPower.map 2 (Units.map (f : F' →* F)).toAdditive.toIntLinearMap ω) := by
  rw [← LinearMap.comp_apply]
  refine DFunLike.congr_fun (exteriorPower.linearMap_ext_ιMulti_two fun a b ↦ ?_) ω
  rw [LinearMap.comp_apply, exteriorPower.map_apply_ιMulti_two]
  simp only [kummerExteriorPairing_ιMulti, kummerExponent_restrictNormalHom hζ hE hK hf,
    AddMonoidHom.coe_toIntLinearMap]

/-- The cocycle `(σ, τ) ↦ ζ ^ (⟨σ, τ⟩(0) / 2)` arises from the trivial power class. -/
theorem isConnectingCocycle_one_kummerExteriorPairing_zero :
    IsConnectingCocycle n (1 : powerClassQuotient Eˣ n)
      fun σ τ ↦ (hζ.rootHom (2⁻¹ * hζ.kummerExteriorPairing hE σ τ 0)).toMul := by
  simpa only [map_zero, mul_zero, toMul_zero, Pi.one_def] using
    IsConnectingCocycle.one_of_mem_range (L := L) (one_mem _)

/-- The cocycles `(σ, τ) ↦ ζ ^ (⟨σ, τ⟩(ω) / 2)` arising from power classes multiply as `ω` adds. -/
theorem isConnectingCocycle_mul_kummerExteriorPairing_add {x y : powerClassQuotient Eˣ n}
    {ω ω' : ⋀[ℤ]^2 (Additive Fˣ)}
    (hx : IsConnectingCocycle n x
      fun σ τ ↦ (hζ.rootHom (2⁻¹ * hζ.kummerExteriorPairing hE σ τ ω)).toMul)
    (hy : IsConnectingCocycle n y
      fun σ τ ↦ (hζ.rootHom (2⁻¹ * hζ.kummerExteriorPairing hE σ τ ω')).toMul) :
    IsConnectingCocycle n (x * y)
      fun σ τ ↦ (hζ.rootHom (2⁻¹ * hζ.kummerExteriorPairing hE σ τ (ω + ω'))).toMul := by
  convert hx.mul hy using 1
  funext σ τ
  rw [Pi.mul_apply, Pi.mul_apply, map_add, mul_add, map_add, toMul_add]

/-- The cocycle `(σ, τ) ↦ ζ ^ (⟨σ, τ⟩(-ω) / 2)` arises from the inverse power class. -/
theorem isConnectingCocycle_inv_kummerExteriorPairing_neg {x : powerClassQuotient Eˣ n}
    {ω : ⋀[ℤ]^2 (Additive Fˣ)}
    (hx : IsConnectingCocycle n x
      fun σ τ ↦ (hζ.rootHom (2⁻¹ * hζ.kummerExteriorPairing hE σ τ ω)).toMul) :
    IsConnectingCocycle n x⁻¹
      fun σ τ ↦ (hζ.rootHom (2⁻¹ * hζ.kummerExteriorPairing hE σ τ (-ω))).toMul := by
  convert hx.inv using 1
  funext σ τ
  rw [Pi.inv_apply, Pi.inv_apply, map_neg, mul_neg, map_neg, toMul_neg]

/-- If the cocycle `(σ, τ) ↦ ζ ^ (⟨σ, τ⟩(ω) / 2)` of the pairing arises from a power class `x` of
a Galois extension `E/L`, and `ω` pairs to zero with all `σ, τ`, then `x` is the class of an
element of `Lˣ`. -/
theorem mem_range_of_isConnectingCocycle_kummerExteriorPairing [IsGalois L E]
    {x : powerClassQuotient Eˣ n} {ω : ⋀[ℤ]^2 (Additive Fˣ)}
    (h : IsConnectingCocycle n x
      fun σ τ ↦ (hζ.rootHom (2⁻¹ * hζ.kummerExteriorPairing hE σ τ ω)).toMul)
    (hω : ∀ σ τ, hζ.kummerExteriorPairing hE σ τ ω = 0) :
    x ∈ (powerClassMap n (Units.map (algebraMap L E : L →* E))).range := by
  simp only [hω, mul_zero, map_zero, toMul_zero] at h
  exact isConnectingCocycle_one_iff.1 h

/-- **Descent forces the pairing to vanish.** Let `n` be odd and suppose that the cocycle
`(σ, τ) ↦ ζ ^ (⟨σ, τ⟩(ω) / 2)` arises from a power class `x`. If `x` is the class of an element of
`Lˣ`, then `ω` pairs to zero with all commuting automorphisms `σ` and `τ`. -/
theorem kummerExteriorPairing_eq_zero_of_mem_range (hn : Odd n) {x : powerClassQuotient Eˣ n}
    {ω : ⋀[ℤ]^2 (Additive Fˣ)}
    (h : IsConnectingCocycle n x
      fun σ τ ↦ (hζ.rootHom (2⁻¹ * hζ.kummerExteriorPairing hE σ τ ω)).toMul)
    (hx : x ∈ (powerClassMap n (Units.map (algebraMap L E : L →* E))).range) {σ τ : Gal(E/L)}
    (hστ : Commute σ τ) : hζ.kummerExteriorPairing hE σ τ ω = 0 := by
  have : HasEnoughRootsOfUnity L n := ⟨⟨ζ, coe_units_iff.2 hζ⟩, inferInstance⟩
  have hc := hζ.rootHom_injective (toMul.injective (h.apply_comm hx hστ))
  rw [kummerExteriorPairing_swap hζ hE σ τ] at hc
  have h2 : (2 : ZMod n) * 2⁻¹ = 1 := ZMod.mul_inv_of_unit _ (ZMod.isUnit_two_iff.2 hn)
  linear_combination hc - hζ.kummerExteriorPairing hE σ τ ω * h2

/-- **Descent criterion for the cup-product cocycle.** Let `n` be odd, `E/L` Galois with
commutative group, and suppose that the cocycle `(σ, τ) ↦ ζ ^ (⟨σ, τ⟩(ω) / 2)` arises from a power
class `x`. Then `x` is the class of an element of `Lˣ` exactly when `ω` pairs to zero with all
`σ, τ`. -/
theorem mem_range_iff_of_isConnectingCocycle_kummerExteriorPairing [IsGalois L E]
    [IsMulCommutative Gal(E/L)] (hn : Odd n) {x : powerClassQuotient Eˣ n}
    {ω : ⋀[ℤ]^2 (Additive Fˣ)}
    (h : IsConnectingCocycle n x
      fun σ τ ↦ (hζ.rootHom (2⁻¹ * hζ.kummerExteriorPairing hE σ τ ω)).toMul) :
    x ∈ (powerClassMap n (Units.map (algebraMap L E : L →* E))).range ↔
      ∀ σ τ, hζ.kummerExteriorPairing hE σ τ ω = 0 :=
  ⟨fun hx σ τ ↦ kummerExteriorPairing_eq_zero_of_mem_range hζ hE hn h hx (mul_comm' σ τ),
    mem_range_of_isConnectingCocycle_kummerExteriorPairing hζ hE h⟩

end kummerExponent

end IsPrimitiveRoot
