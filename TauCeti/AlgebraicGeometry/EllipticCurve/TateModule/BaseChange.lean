/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Galois
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed

/-!
# Base change of the Tate module of an elliptic curve

Let `W` be a Weierstrass curve over a commutative ring `F`, let `L` be a commutative `F`-algebra,
and let `f : K → Ω` be an `F`-algebra homomorphism from a field `K` over `F` to a field `Ω` over
`L`; for instance `L` is a completion of a number field `F` and `f` is an embedding of algebraic
closures. Applying `f` to coordinates maps the points of `W` over `K` to the points of `W⁄L` over
`Ω` (`WeierstrassCurve.pointBaseChange`), and hence `T_ℓ W` to `T_ℓ (W⁄L)`.

If `K` is separably closed, `ℓ` is invertible in `K` and `W⁄K` is an elliptic curve, this is an
isomorphism, for every field `Ω`: the `ℓ ^ n`-torsion points of `W` over `Ω` all come from `K`
(`WeierstrassCurve.torsionBaseChange_bijective`). Base change also intertwines
`g ∈ Gal(K/F)` with `σ ∈ Gal(Ω/L)` as soon as `f ∘ g = σ ∘ f`. So if `W` is an elliptic curve over a
number field `F`, `L` is the completion of `F` at a place and `f` is an embedding of algebraic
closures, then the restriction of the `ℓ`-adic representation of `W` to the corresponding
decomposition group is the `ℓ`-adic representation of `W⁄L`.

The formal model for this file is `TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.BaseChange`,
which gives the same construction for abelian varieties and embeddings of separable closures.

## Main definitions

* `WeierstrassCurve.tateModuleBaseChange`: the map `T_ℓ W → T_ℓ (W⁄L)` given by `f`.
* `WeierstrassCurve.tateModuleBaseChangeEquiv`: this map as an isomorphism, for `K` separably
  closed, `ℓ` invertible in `K` and `W⁄K` an elliptic curve.

## Main results

* `WeierstrassCurve.tateModuleBaseChange_bijective`: for `W⁄K` an elliptic curve and `ℓ` invertible
  in `K`, the Tate module does not change under extension of the separably closed field `K`.
* `WeierstrassCurve.tateModuleBaseChange_tateModuleGaloisRepresentation`,
  `WeierstrassCurve.tateModuleBaseChangeEquiv_comp_tateModuleGaloisRepresentation`: the base-change
  map and isomorphism are Galois-equivariant.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.7.
-/

public section

noncomputable section

open TauCeti
open scoped WeierstrassCurve

namespace WeierstrassCurve

variable {F K : Type*} (L : Type*) {Ω : Type*} [CommRing F] [Field K] [CommRing L] [Field Ω]
  [DecidableEq K] [DecidableEq Ω] [Algebra F K] [Algebra F L] [Algebra F Ω] [Algebra L Ω]
  [IsScalarTower F L Ω] (W : WeierstrassCurve F) (f : K →ₐ[F] Ω)

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The `ℤ_ℓ`-linear map `T_ℓ W → T_ℓ (W⁄L)` induced on Tate modules by an `F`-algebra
homomorphism `f : K → Ω`. -/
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
      (W⁄L).tateModuleGaloisRepresentation ℓ σ (W.tateModuleBaseChange L f ℓ x) := by
  rw [tateModuleBaseChange, TateModule.mapLinearMap_apply, TateModule.mapLinearMap_apply,
    tateModuleGaloisRepresentation_apply, tateModuleGaloisRepresentation_apply]
  exact TateModule.map_commSq (W.pointBaseChange_map L (σ := σ.toAlgHom) fun x ↦ by
    simpa only [AlgEquiv.coe_toAlgHom] using h x) x

variable [(W⁄K).IsElliptic] [IsSepClosed K] {ℓ}

omit [Fact ℓ.Prime] in
/-- **Torsion points do not change under extension of a separably closed field**: for `K`
separably closed and `ℓ` invertible in `K`, an embedding `f : K → Ω` into any field is a bijection
on the `ℓ ^ n`-torsion points of `W` when `W⁄K` is an elliptic curve. -/
theorem levelMap_pointBaseChange_bijective (hℓ : (ℓ : K) ≠ 0) (n : ℕ) :
    Function.Bijective (TateModule.levelMap (p := ℓ) (W.pointBaseChange L f) n) := by
  -- The level map is `torsionBaseChange`, followed by the identification of `W⁄Ω` with `(W⁄L)⁄Ω`.
  let c := AddEquiv.cast (M := fun V : WeierstrassCurve Ω ↦ V.toAffine.Point)
    (W.baseChange_baseChange (A := L) Ω).symm
  have h : ⇑(TateModule.levelMap (p := ℓ) (W.pointBaseChange L f) n) =
      AddEquiv.torsionByCongr c ((ℓ ^ n : ℕ) : ℤ) ∘ W.torsionBaseChange f ((ℓ ^ n : ℕ) : ℤ) := by
    refine funext fun x ↦ Subtype.ext ?_
    rw [TateModule.levelMap_apply, pointBaseChange_apply, Function.comp_apply,
      AddEquiv.torsionByCongr_apply_coe, coe_torsionBaseChange_apply]
  rw [h]
  exact (AddEquiv.bijective _).comp
    (W.torsionBaseChange_bijective f (by simpa using pow_ne_zero n hℓ))

/-- **The Tate module does not change under extension of a separably closed field**: for `K`
separably closed and `ℓ` invertible in `K`, the base-change map `T_ℓ W → T_ℓ (W⁄L)` is
bijective when `W⁄K` is an elliptic curve. -/
theorem tateModuleBaseChange_bijective (hℓ : (ℓ : K) ≠ 0) :
    Function.Bijective (W.tateModuleBaseChange L f ℓ) :=
  TateModule.mapLinearMap_bijective_of_levelMap_bijective
    (W.levelMap_pointBaseChange_bijective L f hℓ)

/-- An `F`-algebra homomorphism `f : K → Ω` from a separably closed field `K` in which `ℓ` is
invertible identifies `T_ℓ W`, formed over `K`, with `T_ℓ (W⁄L)`, formed over `Ω`, when `W⁄K` is an
elliptic curve. -/
def tateModuleBaseChangeEquiv (hℓ : (ℓ : K) ≠ 0) :
    TateModule ℓ (W⁄K).toAffine.Point ≃ₗ[ℤ_[ℓ]] TateModule ℓ ((W⁄L)⁄Ω).toAffine.Point :=
  .ofBijective (W.tateModuleBaseChange L f ℓ) (W.tateModuleBaseChange_bijective L f hℓ)

/-- The equivalence `tateModuleBaseChangeEquiv` is the base-change map of Tate modules. -/
@[simp]
theorem tateModuleBaseChangeEquiv_apply (hℓ : (ℓ : K) ≠ 0)
    (x : TateModule ℓ (W⁄K).toAffine.Point) :
    W.tateModuleBaseChangeEquiv L f hℓ x = W.tateModuleBaseChange L f ℓ x := by
  rw [tateModuleBaseChangeEquiv, LinearEquiv.ofBijective_apply]

variable {f} in
/-- **The base-change isomorphism of Tate modules intertwines the Galois actions**: it carries the
action of `g ∈ Gal(K/F)` to that of `σ ∈ Gal(Ω/L)` whenever `f` intertwines `g` with `σ`. This is
`tateModuleBaseChange_tateModuleGaloisRepresentation` as an equality of linear maps. -/
theorem tateModuleBaseChangeEquiv_comp_tateModuleGaloisRepresentation (hℓ : (ℓ : K) ≠ 0)
    {g : K ≃ₐ[F] K} {σ : Ω ≃ₐ[L] Ω} (h : ∀ x, f (g x) = σ (f x)) :
    (W.tateModuleBaseChangeEquiv L f hℓ).toLinearMap ∘ₗ W.tateModuleGaloisRepresentation ℓ g =
      (W⁄L).tateModuleGaloisRepresentation ℓ σ ∘ₗ
        (W.tateModuleBaseChangeEquiv L f hℓ).toLinearMap := by
  refine LinearMap.ext fun x ↦ ?_
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tateModuleBaseChangeEquiv_apply]
    using W.tateModuleBaseChange_tateModuleGaloisRepresentation L ℓ h x

end WeierstrassCurve
