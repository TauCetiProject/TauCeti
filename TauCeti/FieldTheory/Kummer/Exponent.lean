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
import TauCeti.LinearAlgebra.BilinearMap.Multilinear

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
* `IsPrimitiveRoot.kummerAltForm hζ hE σ τ`: the alternating bilinear form
  `(a, b) ↦ κ σ a * κ τ b - κ τ a * κ σ b` on `Fˣ`.
* `IsPrimitiveRoot.kummerExteriorPairing hζ hE σ τ`: the homomorphism `⋀² Fˣ → ℤ/n` sending
  `a ∧ b` to `κ σ a * κ τ b - κ τ a * κ σ b`.

## Main results

* `IsPrimitiveRoot.algebraMap_units`: a primitive root of unity among the units of `L` stays
  primitive in `E`.
* `IsPrimitiveRoot.apply_eq_rootHom_kummerExponent_mul`: the defining property
  `σ x = ζ ^ κ σ a * x`, and `IsPrimitiveRoot.kummerExponent_eq_iff`: its uniqueness.
* `IsPrimitiveRoot.isLocallyConstant_kummerExponent`: `κ σ a` is locally constant in `σ`.
* `IsPrimitiveRoot.kummerExteriorPairing_swap`: exchanging `σ` and `τ` changes the sign.
* `IsPrimitiveRoot.isConnectingCocycle_mul_kummerExteriorPairing_add`,
  `IsPrimitiveRoot.isConnectingCocycle_inv_kummerExteriorPairing_neg`: the cocycles
  `ζ ^ (⟨σ, τ⟩(ω) / 2)` arising from power classes are additive in `ω`.
* `IsPrimitiveRoot.mem_range_of_isConnectingCocycle_kummerExteriorPairing`,
  `IsPrimitiveRoot.mem_range_iff_of_isConnectingCocycle_kummerExteriorPairing`: descent when the
  pairings vanish, and the converse for commutative `Gal(E/L)`.

## References

* S. Lang, *Algebra*, Graduate Texts in Mathematics 211, Springer (2002), Chapter VI, §8.
-/

public section

open Additive TauCeti

namespace IsPrimitiveRoot

/-- A primitive `n`-th root of unity among the units of a field remains primitive in every
extension. -/
theorem algebraMap_units {L E : Type*} [Field L] [CommRing E] [Nontrivial E] [Algebra L E] {n : ℕ}
    {ζ : Lˣ} (hζ : IsPrimitiveRoot ζ n) : IsPrimitiveRoot (algebraMap L E ζ) n :=
  (coe_units_iff.2 hζ).map_of_injective (algebraMap L E).injective

variable {F L E : Type*} [CommRing F] [Field L] [Field E] [Algebra F L] [Algebra F E] [Algebra L E]
  [IsScalarTower F L E] {n : ℕ} [NeZero n] {ζ : Lˣ}

private theorem exists_kummerExponent (hζ : IsPrimitiveRoot ζ n)
    (hE : ∀ a : F, IsUnit a → ∃ x : E, x ^ n = algebraMap F E a) (σ : Gal(E/L)) (a : Fˣ) :
    ∃ k : ZMod n, ∀ x : E, x ^ n = algebraMap F E a →
      σ x = algebraMap L E ((hζ.rootHom k).toMul : Lˣ) * x := by
  have : HasEnoughRootsOfUnity L n := ⟨⟨ζ, coe_units_iff.2 hζ⟩, inferInstance⟩
  obtain ⟨y, hy⟩ := hE a a.isUnit
  have hσ : σ y ^ n = y ^ n := by
    rw [← map_pow, hy, IsScalarTower.algebraMap_apply F L E, σ.commutes]
  obtain ⟨z, hz⟩ := exists_eq_algebraMap_mul_of_pow_eq (K := L) hσ
  have hzn : z ^ n = 1 := Units.ext <| (algebraMap L E).injective <| by
    rwa [hz, mul_pow, mul_eq_right₀ (pow_ne_zero _ (ne_zero_of_pow_eq_algebraMap hy)), ← map_pow,
      ← map_one (algebraMap L E)] at hσ
  obtain ⟨k, hk⟩ := hζ.exists_rootHom_eq (u := ofMul z) (by rw [← ofMul_pow, hzn, ofMul_one])
  refine ⟨k, fun x hx ↦ ?_⟩
  obtain ⟨c, rfl⟩ := exists_eq_algebraMap_mul_of_pow_eq (K := L) (hx.trans hy.symm)
  rw [map_mul, σ.commutes, hz, hk, toMul_ofMul, mul_left_comm]

/-- The exponent `k` with `σ x = ζ ^ k * x` is determined by a single nonzero `x`. -/
private theorem eq_of_rootHom_mul_eq (hζ : IsPrimitiveRoot ζ n) {k l : ZMod n} {x : E}
    (hx : x ≠ 0) (h : algebraMap L E ((hζ.rootHom k).toMul : Lˣ) * x =
      algebraMap L E ((hζ.rootHom l).toMul : Lˣ) * x) : k = l :=
  hζ.rootHom_injective <| toMul.injective <| Units.ext <| (algebraMap L E).injective <|
    mul_right_cancel₀ hx h

/-- The **Kummer exponent**: for a primitive `n`-th root of unity `ζ ∈ Lˣ` and an extension `E/L`
in which every unit of `F` has an `n`-th root, the biadditive map `(σ, a) ↦ κ σ a ∈ ℤ/n` with
`σ x = ζ ^ κ σ a * x` for every `n`-th root `x ∈ E` of `a`
(`IsPrimitiveRoot.apply_eq_rootHom_kummerExponent_mul`). -/
noncomputable def kummerExponent (hζ : IsPrimitiveRoot ζ n)
    (hE : ∀ a : F, IsUnit a → ∃ x : E, x ^ n = algebraMap F E a) :
    Additive Gal(E/L) →+ Additive Fˣ →+ ZMod n :=
  have spec (σ : Gal(E/L)) (a : Fˣ) := (exists_kummerExponent hζ hE σ a).choose_spec
  .mk' (fun σ ↦ .mk' (fun a ↦ (exists_kummerExponent hζ hE σ.toMul a.toMul).choose) fun a b ↦ by
    obtain ⟨x, hx⟩ := hE a.toMul a.toMul.isUnit
    obtain ⟨y, hy⟩ := hE b.toMul b.toMul.isUnit
    have hxy : (x * y) ^ n = algebraMap F E (a + b).toMul := by
      rw [mul_pow, hx, hy, toMul_add, Units.val_mul, map_mul]
    refine eq_of_rootHom_mul_eq hζ (ne_zero_of_pow_eq_algebraMap hxy) ?_
    rw [← spec _ _ _ hxy, map_mul, spec _ _ _ hx, spec _ _ _ hy, map_add, toMul_add,
      Units.val_mul, map_mul, mul_mul_mul_comm]) fun σ τ ↦ by
    refine AddMonoidHom.ext fun a ↦ ?_
    obtain ⟨x, hx⟩ := hE a.toMul a.toMul.isUnit
    refine eq_of_rootHom_mul_eq hζ (ne_zero_of_pow_eq_algebraMap hx) ?_
    rw [add_apply, AddMonoidHom.mk'_apply, AddMonoidHom.mk'_apply,
      AddMonoidHom.mk'_apply, ← spec _ _ _ hx, toMul_add, AlgEquiv.mul_apply, spec τ.toMul _ _ hx,
      map_mul, AlgEquiv.commutes, spec σ.toMul _ _ hx, map_add, toMul_add, Units.val_mul, map_mul,
      mul_left_comm, mul_assoc]

section kummerExponent

variable (hζ : IsPrimitiveRoot ζ n) (hE : ∀ a : F, IsUnit a → ∃ x : E, x ^ n = algebraMap F E a)

/-- **The defining property of the Kummer exponent**: `σ x = ζ ^ κ σ a * x` if `x ^ n = a`. -/
theorem apply_eq_rootHom_kummerExponent_mul (σ : Gal(E/L)) {a : Fˣ} {x : E}
    (hx : x ^ n = algebraMap F E a) :
    σ x = algebraMap L E ((hζ.rootHom (hζ.kummerExponent hE (ofMul σ) (ofMul a))).toMul : Lˣ) * x :=
  (exists_kummerExponent hζ hE σ a).choose_spec x hx

/-- The Kummer exponent `κ σ a` is the unique `k` with `σ x = ζ ^ k * x`, for any one `n`-th root
`x` of `a`. -/
theorem kummerExponent_eq_iff {σ : Gal(E/L)} {a : Fˣ} {x : E} (hx : x ^ n = algebraMap F E a)
    {k : ZMod n} :
    hζ.kummerExponent hE (ofMul σ) (ofMul a) = k ↔
      σ x = algebraMap L E ((hζ.rootHom k).toMul : Lˣ) * x := by
  rw [apply_eq_rootHom_kummerExponent_mul hζ hE σ hx]
  exact ⟨fun h ↦ by rw [h], eq_of_rootHom_mul_eq hζ (ne_zero_of_pow_eq_algebraMap hx)⟩

/-- The Kummer exponent `κ σ a` vanishes exactly when `σ` fixes any one `n`-th root of `a`. -/
theorem kummerExponent_eq_zero_iff {σ : Gal(E/L)} {a : Fˣ} {x : E}
    (hx : x ^ n = algebraMap F E a) :
    hζ.kummerExponent hE (ofMul σ) (ofMul a) = 0 ↔ σ x = x := by
  rw [kummerExponent_eq_iff hζ hE hx, map_zero, toMul_zero, Units.val_one, map_one, one_mul]

/-- The Kummer exponent `κ σ a` is locally constant in `σ`. -/
theorem isLocallyConstant_kummerExponent (a : Additive Fˣ) :
    IsLocallyConstant fun σ : Gal(E/L) ↦ hζ.kummerExponent hE (ofMul σ) a := by
  obtain ⟨x, hx⟩ := hE a.toMul a.toMul.isUnit
  have hx0 : x ≠ 0 := ne_zero_of_pow_eq_algebraMap hx
  have hint : IsIntegral L x := .of_pow (NeZero.pos n) <| by
    rw [hx, IsScalarTower.algebraMap_apply F L E]
    exact isIntegral_algebraMap
  refine .desc _ (fun k ↦ algebraMap L E ((hζ.rootHom k).toMul : Lˣ) * x) ?_
    fun _ _ ↦ eq_of_rootHom_mul_eq hζ hx0
  convert hint.isLocallyConstant_apply using 2 with σ
  exact (apply_eq_rootHom_kummerExponent_mul hζ hE σ hx).symm

/-- The alternating bilinear form `(a, b) ↦ κ σ a * κ τ b - κ τ a * κ σ b` on `Fˣ` attached to two
automorphisms `σ` and `τ`, for the Kummer exponents `κ`. -/
noncomputable def kummerAltForm (σ τ : Gal(E/L)) :
    Additive Fˣ →ₗ[ℤ] Additive Fˣ →ₗ[ℤ] ZMod n :=
  let κ := hζ.kummerExponent hE
  .mk₂ ℤ (fun a b ↦ κ (ofMul σ) a * κ (ofMul τ) b - κ (ofMul τ) a * κ (ofMul σ) b)
    (fun _ _ _ ↦ by rw [map_add, map_add]; ring)
    (fun _ _ _ ↦ by simp only [map_zsmul, smul_mul_assoc, smul_sub])
    (fun _ _ _ ↦ by rw [map_add, map_add]; ring)
    (fun _ _ _ ↦ by simp only [map_zsmul, mul_smul_comm, smul_sub])

@[simp]
theorem kummerAltForm_apply (σ τ : Gal(E/L)) (a b : Additive Fˣ) :
    hζ.kummerAltForm hE σ τ a b =
      hζ.kummerExponent hE (ofMul σ) a * hζ.kummerExponent hE (ofMul τ) b -
        hζ.kummerExponent hE (ofMul τ) a * hζ.kummerExponent hE (ofMul σ) b :=
  (rfl)

theorem isAlt_kummerAltForm (σ τ : Gal(E/L)) : (hζ.kummerAltForm hE σ τ).IsAlt := fun a ↦ by
  rw [kummerAltForm_apply, mul_comm, sub_self]

/-- The homomorphism `⋀² Fˣ → ℤ/n` attached to two automorphisms `σ` and `τ`, sending `a ∧ b` to
`κ σ a * κ τ b - κ τ a * κ σ b` for the Kummer exponents `κ`. -/
noncomputable def kummerExteriorPairing (σ τ : Gal(E/L)) :
    ⋀[ℤ]^2 (Additive Fˣ) →ₗ[ℤ] ZMod n :=
  exteriorPower.alternatingMapLinearEquiv (isAlt_kummerAltForm hζ hE σ τ).toAlternatingMap

@[simp]
theorem kummerExteriorPairing_ιMulti (σ τ : Gal(E/L)) (a b : Additive Fˣ) :
    hζ.kummerExteriorPairing hE σ τ (exteriorPower.ιMulti ℤ 2 ![a, b]) =
      hζ.kummerExponent hE (ofMul σ) a * hζ.kummerExponent hE (ofMul τ) b -
        hζ.kummerExponent hE (ofMul τ) a * hζ.kummerExponent hE (ofMul σ) b := by
  rw [kummerExteriorPairing, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    LinearMap.IsAlt.toAlternatingMap_apply]
  simp

/-- Exchanging the two automorphisms changes the sign of the pairing. -/
theorem kummerExteriorPairing_swap (σ τ : Gal(E/L)) (z : ⋀[ℤ]^2 (Additive Fˣ)) :
    hζ.kummerExteriorPairing hE τ σ z = -hζ.kummerExteriorPairing hE σ τ z := by
  have : hζ.kummerExteriorPairing hE τ σ = -hζ.kummerExteriorPairing hE σ τ := by
    ext v
    rw [← FinVec.etaExpand_eq v]
    simp [FinVec.etaExpand, FinVec.map, FinVec.seq]
  rw [this, LinearMap.neg_apply]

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
      ∀ σ τ, hζ.kummerExteriorPairing hE σ τ ω = 0 := by
  have : HasEnoughRootsOfUnity L n := ⟨⟨ζ, coe_units_iff.2 hζ⟩, inferInstance⟩
  refine ⟨fun hx σ τ ↦ ?_, mem_range_of_isConnectingCocycle_kummerExteriorPairing hζ hE h⟩
  have hc := hζ.rootHom_injective (toMul.injective (h.apply_comm hx σ τ))
  rw [kummerExteriorPairing_swap hζ hE σ τ] at hc
  have h2 : (2 : ZMod n) * 2⁻¹ = 1 := ZMod.mul_inv_of_unit _ (ZMod.isUnit_two_iff.2 hn)
  linear_combination hc - hζ.kummerExteriorPairing hE σ τ ω * h2

end kummerExponent

end IsPrimitiveRoot
