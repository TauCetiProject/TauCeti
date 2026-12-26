/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Basic

/-!
# Base change of the Tate module of an elliptic curve

Let `W` be a Weierstrass curve over a field `F`, let `L` be an extension of `F`, and let
`f : K → Ω` be an `F`-embedding of an extension `K` of `F` into an extension `Ω` of `L`; for
instance `L` is a completion of a number field `F` and `f` is an embedding of algebraic closures.
Applying `f` to coordinates maps the points of `W` over `K` to the points of `W⁄L` over `Ω`
(`WeierstrassCurve.pointBaseChange`), and hence `T_ℓ W` to `T_ℓ (W⁄L)`.

If `K` and `Ω` are separably closed, `ℓ` is invertible in `F` and `W` is an elliptic curve, this
is an isomorphism: it is injective, and the groups of `ℓ ^ n`-torsion points over `K` and over `Ω`
both have `(ℓ ^ n) ^ 2` elements. It intertwines `g ∈ Gal(K/F)` with `σ ∈ Gal(Ω/L)` as soon as
`f ∘ g = σ ∘ f`, so the restriction of the `ℓ`-adic representation of `W` to a decomposition group
is the `ℓ`-adic representation of `W⁄L`.

## Main definitions

* `WeierstrassCurve.tateModuleBaseChange`: the map `T_ℓ W → T_ℓ (W⁄L)` given by `f`.
* `WeierstrassCurve.tateModuleBaseChangeEquiv`: this map as an isomorphism, for an elliptic curve
  over separably closed `K` and `Ω` with `ℓ` invertible.

## Main results

* `WeierstrassCurve.tateModuleBaseChange_bijective`: the Tate module does not change under
  extension of the separably closed field.
* `WeierstrassCurve.tateModuleBaseChange_tateModuleGaloisRepresentation`: the base-change map is
  Galois-equivariant.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.7.
-/

public section

noncomputable section

open TauCeti
open scoped WeierstrassCurve

namespace WeierstrassCurve

variable {F K : Type*} (L : Type*) {Ω : Type*} [Field F] [Field K] [Field L] [Field Ω]
  [DecidableEq K] [DecidableEq Ω] [Algebra F K] [Algebra F L] [Algebra F Ω] [Algebra L Ω]
  [IsScalarTower F L Ω] (W : WeierstrassCurve F) (f : K →ₐ[F] Ω)

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The `ℤ_ℓ`-linear map `T_ℓ W → T_ℓ (W⁄L)` induced on Tate modules by an `F`-embedding
`f : K → Ω`. -/
def tateModuleBaseChange :
    TateModule ℓ (W⁄K).toAffine.Point →ₗ[ℤ_[ℓ]] TateModule ℓ ((W⁄L)⁄Ω).toAffine.Point :=
  TateModule.mapLinearMap (W.pointBaseChange L f)

/-- On each torsion level, the base-change map of Tate modules is the map on points. -/
@[simp]
theorem coe_proj_tateModuleBaseChange (x : TateModule ℓ (W⁄K).toAffine.Point) (n : ℕ) :
    (TateModule.proj n (W.tateModuleBaseChange L f ℓ x) : ((W⁄L)⁄Ω).toAffine.Point) =
      W.pointBaseChange L f (TateModule.proj n x) := by
  rw [tateModuleBaseChange, TateModule.mapLinearMap_apply, TateModule.proj_map,
    TateModule.levelMap_apply]

/-- The base-change map of Tate modules is injective. -/
theorem tateModuleBaseChange_injective : Function.Injective (W.tateModuleBaseChange L f ℓ) :=
  TateModule.mapLinearMap_injective (W.pointBaseChange_injective L f)

variable {f} in
/-- **The base-change map of Tate modules is Galois-equivariant**: it intertwines the action of
`g ∈ Gal(K/F)` on `T_ℓ W` with that of `σ ∈ Gal(Ω/L)` on `T_ℓ (W⁄L)` whenever `f` intertwines `g`
with `σ`. -/
theorem tateModuleBaseChange_tateModuleGaloisRepresentation {g : K ≃ₐ[F] K} {σ : Ω ≃ₐ[L] Ω}
    (h : ∀ x, f (g x) = σ (f x)) (x : TateModule ℓ (W⁄K).toAffine.Point) :
    W.tateModuleBaseChange L f ℓ (W.tateModuleGaloisRepresentation ℓ g x) =
      (W⁄L).tateModuleGaloisRepresentation ℓ σ (W.tateModuleBaseChange L f ℓ x) :=
  TateModule.ext fun n ↦ Subtype.ext <| by
    rw [coe_proj_tateModuleBaseChange, coe_proj_tateModuleGaloisRepresentation,
      coe_proj_tateModuleGaloisRepresentation, coe_proj_tateModuleBaseChange,
      W.pointBaseChange_map L h]

variable [W.IsElliptic] [IsSepClosed K] [IsSepClosed Ω] {ℓ}

/-- **Torsion points do not change under extension of the separably closed field**: for `ℓ`
invertible in `F`, an embedding `f : K → Ω` of separably closed fields is a bijection on the
`ℓ ^ n`-torsion points of an elliptic curve. -/
theorem levelMap_pointBaseChange_bijective (hℓ : (ℓ : F) ≠ 0) (n : ℕ) :
    Function.Bijective (TateModule.levelMap (p := ℓ) (W.pointBaseChange L f) n) := by
  have hinj : Function.Injective (TateModule.levelMap (p := ℓ) (W.pointBaseChange L f) n) :=
    fun x y hxy ↦ Subtype.ext <| W.pointBaseChange_injective L f <| by
      simpa only [TateModule.levelMap_apply] using congrArg Subtype.val hxy
  have hK : (ℓ : K) ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero (algebraMap F K)).mpr hℓ
  have hΩ : (ℓ : Ω) ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero (algebraMap F Ω)).mpr hℓ
  -- The count of `E[ℓ ^ n]` is stated with the classical decidable equality.
  have hcardK : Nat.card (TateModuleLevel ℓ (W⁄K).toAffine.Point n) = (ℓ ^ n) ^ 2 := by
    convert (W⁄K).natCard_tateModuleLevel hK n
  have hcardΩ : Nat.card (TateModuleLevel ℓ ((W⁄L)⁄Ω).toAffine.Point n) = (ℓ ^ n) ^ 2 := by
    convert ((W⁄L)⁄Ω).natCard_tateModuleLevel hΩ n
  have : Finite (TateModuleLevel ℓ ((W⁄L)⁄Ω).toAffine.Point n) :=
    Nat.finite_of_card_ne_zero <| hcardΩ ▸
      pow_ne_zero 2 (pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero)
  exact hinj.bijective_of_nat_card_le (hcardΩ.trans hcardK.symm).le

/-- **The Tate module does not change under extension of the separably closed field**: for `ℓ`
invertible in `F` and `K`, `Ω` separably closed, the base-change map `T_ℓ W → T_ℓ (W⁄L)` of an
elliptic curve is bijective. -/
theorem tateModuleBaseChange_bijective (hℓ : (ℓ : F) ≠ 0) :
    Function.Bijective (W.tateModuleBaseChange L f ℓ) := by
  refine ⟨W.tateModuleBaseChange_injective L f ℓ, fun y ↦ ?_⟩
  have hlevel n := W.levelMap_pointBaseChange_bijective L f hℓ n
  obtain ⟨x, hx⟩ := (TateModule.mem_range_map_iff _ (fun n ↦ (hlevel n).1) y).2
    fun n ↦ (hlevel n).2 (TateModule.proj n y)
  exact ⟨x, by rw [tateModuleBaseChange, TateModule.mapLinearMap_apply, hx]⟩

/-- For `ℓ` invertible in `F`, an `F`-embedding `f : K → Ω` of separably closed fields identifies
the Tate module of an elliptic curve `W` over `K` with that of `W⁄L` over `Ω`. -/
def tateModuleBaseChangeEquiv (hℓ : (ℓ : F) ≠ 0) :
    TateModule ℓ (W⁄K).toAffine.Point ≃ₗ[ℤ_[ℓ]] TateModule ℓ ((W⁄L)⁄Ω).toAffine.Point :=
  .ofBijective (W.tateModuleBaseChange L f ℓ) (W.tateModuleBaseChange_bijective L f hℓ)

/-- The equivalence `tateModuleBaseChangeEquiv` is the base-change map of Tate modules. -/
@[simp]
theorem tateModuleBaseChangeEquiv_apply (hℓ : (ℓ : F) ≠ 0)
    (x : TateModule ℓ (W⁄K).toAffine.Point) :
    W.tateModuleBaseChangeEquiv L f hℓ x = W.tateModuleBaseChange L f ℓ x := by
  rw [tateModuleBaseChangeEquiv, LinearEquiv.ofBijective_apply]

end WeierstrassCurve
