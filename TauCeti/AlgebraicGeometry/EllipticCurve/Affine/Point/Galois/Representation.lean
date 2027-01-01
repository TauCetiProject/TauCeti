/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.Module.Torsion.Map
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
-- Proof-only: the `n`-torsion does not grow beyond a field with all its `n ^ 2` points.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed

/-!
# The mod `n` Galois representation of a Weierstrass curve

Let `W` be a Weierstrass curve over a field `F`, let `K` be an extension of `F` and let `n` be a
natural number. An `F`-automorphism `σ` of `K` acts on the points of `W` over `K` by applying `σ`
to their coordinates (`WeierstrassCurve.torsionGaloisAction`), by group automorphisms, so it
preserves the subgroup `E[n] = E(K)[n]` of points killed by `n`. That subgroup is a `ZMod n`-module
(`TauCeti.Isogeny.pointTorsionModule`), and an additive map between `ZMod n`-modules is
automatically `ZMod n`-linear. This file packages the action as a linear representation

`ρ_{E,n} : (K ≃ₐ[F] K) → End_{ZMod n}(E[n])`,

basis-free, on `E[n]` itself. For `K` an algebraic closure of `ℚ` and `n = ℓ` prime it is the
residual representation `E[ℓ]` whose irreducibility is the hypothesis of level lowering and of the
comparison theorems of Kraus and Bennett–Siksek. When `W` is elliptic, over a separably closed `K`
in which `n` is invertible, `E[n]` is free of rank two over `ZMod n`
(`WeierstrassCurve.finrank_torsionBy`), so for `n > 1` this is a two-dimensional representation.

The representation is the mod `n` counterpart of the `ℓ`-adic representation
`WeierstrassCurve.tateModuleGaloisRepresentation` on the Tate module. The coefficient module
`WeierstrassCurve.TorsionCoeff` of Galois cohomology carries the same action of the absolute Galois
group on the points over a separable closure, as a discrete module; here `K` is any extension of
`F`, such as an algebraic closure, and the action is read as a linear representation.

## Main definitions

* `WeierstrassCurve.torsionGaloisRepresentation`: the representation of `K ≃ₐ[F] K` on `E(K)[n]`.

## Main results

* `WeierstrassCurve.coe_torsionGaloisRepresentation_apply`: the representation applies the
  automorphism to the coordinates of a torsion point.
* `WeierstrassCurve.torsionGaloisRepresentation_eq_one_iff`: an automorphism acts trivially on
  `E[n]` exactly when it fixes every point killed by `n`.
* `WeierstrassCurve.torsionGaloisRepresentation_eq_one_of_apply_algebraMap`: an automorphism acts
  trivially on `E(K)[n]` if some extension of it to a larger field `L` acts trivially on `E(L)[n]`.
* `WeierstrassCurve.torsionBaseChange_torsionGaloisAction`: the map `E(K)[N] → E(L)[N]` induced by
  an embedding `K → L` is equivariant along automorphisms of `L` extending those of `K`.
* `WeierstrassCurve.exists_linearEquiv_conj_torsionGaloisRepresentation_eq_of_bijective`: a
  bijective homomorphism between the `n`-torsion of two curves, possibly over different fields, is a
  `ZMod n`-linear isomorphism that conjugates the actions of the automorphisms it intertwines.
* `WeierstrassCurve.exists_linearEquiv_conj_torsionGaloisRepresentation_eq_of_algHom`: once `E(K)`
  has all `n ^ 2` points of order dividing `n`, the representations on `E(K)[n]` and `E(L)[n]` are
  conjugate along such automorphisms.
* `WeierstrassCurve.exists_equivFun_torsionGaloisRepresentation_eq_mulVec_of_algHom`: a matrix that
  comes from an automorphism in every basis of `E(L)[n]` does so in every basis of `E(K)[n]`, for
  `K` normal over `F`.
* `WeierstrassCurve.torsionGaloisRepresentation_sub_one_sq_eq_zero_iff`: `(σ - 1) ^ 2 = 0` on
  `E[n]` can be checked on the `ℤ`-linear map that `σ` induces on the `n`-torsion submodule.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.7.
* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*, Invent.
  Math. 15 (1972), 259–331, §1.
-/

public section

open TauCeti
open scoped WeierstrassCurve

namespace WeierstrassCurve

variable {F : Type*} (K : Type*) [Field F] [Field K] [DecidableEq K] [Algebra F K]
  (W : WeierstrassCurve F) (n : ℕ)

/-- **The mod `n` Galois representation** of `W` over `K`: an `F`-automorphism `σ` of `K` acts on
the `ZMod n`-module `E(K)[n]` of points of `W` over `K` killed by `n`, by applying `σ` to their
coordinates. -/
noncomputable def torsionGaloisRepresentation :
    Representation (ZMod n) (K ≃ₐ[F] K) (AddSubgroup.torsionBy (W⁄K).toAffine.Point (n : ℤ)) where
  toFun σ := (Multiplicative.toAdd (W.torsionGaloisAction n σ)).toAddMonoidHom.toZModLinearMap n
  map_one' := LinearMap.ext fun P ↦ Subtype.ext <| by simp
  map_mul' σ τ := LinearMap.ext fun P ↦ Subtype.ext <| by simp

variable {K W n}

/-- The representation is the torsion Galois action `WeierstrassCurve.torsionGaloisAction`, read
as a `ZMod n`-linear map. -/
theorem torsionGaloisRepresentation_apply (σ : K ≃ₐ[F] K)
    (P : AddSubgroup.torsionBy (W⁄K).toAffine.Point (n : ℤ)) :
    W.torsionGaloisRepresentation K n σ P = Multiplicative.toAdd (W.torsionGaloisAction n σ) P :=
  (rfl)

/-- **The representation acts on coordinates**: `σ` sends a torsion point `P` to the point
obtained by applying `σ` to the coordinates of `P`. -/
@[simp]
theorem coe_torsionGaloisRepresentation_apply (σ : K ≃ₐ[F] K)
    (P : AddSubgroup.torsionBy (W⁄K).toAffine.Point (n : ℤ)) :
    (W.torsionGaloisRepresentation K n σ P : (W⁄K).toAffine.Point) =
      Affine.Point.map σ.toAlgHom (P : (W⁄K).toAffine.Point) := by
  rw [torsionGaloisRepresentation_apply, torsionGaloisAction_apply_coe, pointGaloisAction_apply]

/-- **The kernel of the representation**: an automorphism `σ` acts trivially on `E(K)[n]` exactly
when it fixes every point of `W` over `K` killed by `n`. -/
theorem torsionGaloisRepresentation_eq_one_iff {σ : K ≃ₐ[F] K} :
    W.torsionGaloisRepresentation K n σ = 1 ↔
      ∀ P : (W⁄K).toAffine.Point, n • P = 0 → Affine.Point.map σ.toAlgHom P = P := by
  refine ⟨fun h P hP ↦ ?_, fun h ↦ LinearMap.ext fun P ↦ Subtype.ext ?_⟩
  · have := congrArg Subtype.val
      (LinearMap.congr_fun h ⟨P, AddSubgroup.torsionBy.nsmul_iff.mpr hP⟩)
    rwa [coe_torsionGaloisRepresentation_apply] at this
  · rw [coe_torsionGaloisRepresentation_apply, one_apply_eq_self]
    exact h P (AddSubgroup.torsionBy.nsmul_iff.mp P.property)

/-- The operator `σ - 1` squares to zero on `E(K)[n]` for the mod `n` representation exactly when it
does for the `ℤ`-linear map induced by `σ` on the `n`-torsion submodule. -/
theorem torsionGaloisRepresentation_sub_one_sq_eq_zero_iff {σ : K ≃ₐ[F] K} :
    (W.torsionGaloisRepresentation K n σ - 1) ^ 2 = 0 ↔
      (torsionByMap (n : ℤ) (Affine.Point.map (W' := W) σ.toAlgHom).toIntLinearMap -
        LinearMap.id) ^ 2 = 0 := by
  simp only [LinearMap.ext_iff, Subtype.ext_iff, pow_two, mul_apply_eq_comp, LinearMap.sub_apply,
    one_apply_eq_self, LinearMap.id_apply, AddSubgroupClass.coe_sub, LinearMap.zero_apply,
    coe_torsionGaloisRepresentation_apply, coe_torsionByMap_apply, AddMonoidHom.coe_toIntLinearMap,
    ZeroMemClass.coe_zero]
  -- The points range over an `AddSubgroup.torsionBy` on the left and over a `Submodule.torsionBy`
  -- over `ℤ` on the right; these agree by definition.
  rfl

/-- **Triviality on torsion descends to a smaller field**: if an automorphism `τ` of an extension
`L` of `K` restricts to `σ` on `K` and acts trivially on `E(L)[n]`, then `σ` acts trivially on
`E(K)[n]`. -/
theorem torsionGaloisRepresentation_eq_one_of_apply_algebraMap {L : Type*} [Field L]
    [DecidableEq L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] {σ : K ≃ₐ[F] K}
    {τ : L ≃ₐ[F] L} (h : ∀ x, τ (algebraMap K L x) = algebraMap K L (σ x))
    (hτ : W.torsionGaloisRepresentation L n τ = 1) : W.torsionGaloisRepresentation K n σ = 1 := by
  rw [torsionGaloisRepresentation_eq_one_iff] at hτ ⊢
  intro P hP
  let i : K →ₐ[F] L := IsScalarTower.toAlgHom F K L
  have hi : i.comp σ.toAlgHom = τ.toAlgHom.comp i := AlgHom.ext fun x ↦ (h x).symm
  refine Affine.Point.map_injective (W' := W) i ?_
  rw [Affine.Point.map_map, hi, ← Affine.Point.map_map]
  exact hτ _ (by rw [← map_nsmul, hP, map_zero])

section BaseChange

variable (W : WeierstrassCurve F) {L : Type*} [Field L] [DecidableEq L] [Algebra F L]

/-- **The torsion of the base changes of a curve is mapped equivariantly**: if `τ ∈ Gal(L/F)`
extends `σ ∈ Gal(K/F)` along an embedding `φ : K → L`, the map `E[N](K) → E[N](L)` induced by `φ`
carries the action of `σ` to that of `τ`. -/
theorem torsionBaseChange_torsionGaloisAction (φ : K →ₐ[F] L) {σ : K ≃ₐ[F] K}
    {τ : L ≃ₐ[F] L} (h : ∀ x, τ (φ x) = φ (σ x)) (N : ℤ)
    (P : AddSubgroup.torsionBy (W⁄K).toAffine.Point N) :
    W.torsionBaseChange φ N (Multiplicative.toAdd (W.torsionGaloisAction N σ) P) =
      Multiplicative.toAdd (W.torsionGaloisAction N τ) (W.torsionBaseChange φ N P) := by
  have hφ : φ.comp σ.toAlgHom = τ.toAlgHom.comp φ := AlgHom.ext fun x ↦ (h x).symm
  refine Subtype.ext ?_
  rw [coe_torsionBaseChange_apply, torsionGaloisAction_apply_coe, torsionGaloisAction_apply_coe,
    pointGaloisAction_apply, pointGaloisAction_apply, coe_torsionBaseChange_apply,
    Affine.Point.map_map, Affine.Point.map_map, hφ]

/-- **An equivariant bijection on `n`-torsion conjugates the mod `n` representations.** Let `W` over
`F` and `C` over `k` be curves, and `s : W(K)[n] → C(Ω)[n]` a bijective group homomorphism. Then `s`
is a `ZMod n`-linear isomorphism `e`, and `e` conjugates the action of `g ∈ Gal(K/F)` to that of
`σ ∈ Gal(Ω/k)` whenever `s` carries the action of `g` to that of `σ`. -/
theorem exists_linearEquiv_conj_torsionGaloisRepresentation_eq_of_bijective {k Ω : Type*} [Field k]
    [Field Ω] [DecidableEq Ω] [Algebra k Ω] {C : WeierstrassCurve k}
    (s : AddSubgroup.torsionBy (W⁄K).toAffine.Point (n : ℤ) →+
      AddSubgroup.torsionBy (C⁄Ω).toAffine.Point (n : ℤ)) (hs : Function.Bijective s) :
    ∃ e : AddSubgroup.torsionBy (W⁄K).toAffine.Point (n : ℤ) ≃ₗ[ZMod n]
      AddSubgroup.torsionBy (C⁄Ω).toAffine.Point (n : ℤ),
      (∀ P, e P = s P) ∧ ∀ (g : K ≃ₐ[F] K) (σ : Ω ≃ₐ[k] Ω),
        (∀ P, s (Multiplicative.toAdd (W.torsionGaloisAction n g) P) =
          Multiplicative.toAdd (C.torsionGaloisAction n σ) (s P)) →
        e.conj (W.torsionGaloisRepresentation K n g) = C.torsionGaloisRepresentation Ω n σ := by
  let e := LinearEquiv.ofBijective (s.toZModLinearMap n)
    (by rwa [AddMonoidHom.coe_toZModLinearMap])
  have he (P) : e P = s P :=
    (LinearEquiv.ofBijective_apply _ P).trans <| by rw [AddMonoidHom.coe_toZModLinearMap]
  refine ⟨e, he, fun g σ h ↦ LinearMap.ext fun P' ↦ ?_⟩
  obtain ⟨P, rfl⟩ := e.surjective P'
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, he, he, torsionGaloisRepresentation_apply,
    torsionGaloisRepresentation_apply, h]

/-- **The mod `n` representation does not change under a field embedding.** Let `φ : K → L` be an
embedding of extensions of `F`, let `n` be invertible in `F` and suppose that `W` has all its
`n ^ 2` points of order dividing `n` over `K`. Then there is a `ZMod n`-linear isomorphism
`E(K)[n] ≃ E(L)[n]` that conjugates the action of `σ ∈ Gal(K/F)` to that of every `τ ∈ Gal(L/F)`
extending it along `φ`. -/
theorem exists_linearEquiv_conj_torsionGaloisRepresentation_eq_of_algHom [W.IsElliptic]
    (φ : K →ₐ[F] L) (hn : (n : F) ≠ 0)
    (hK : Nat.card (AddSubgroup.torsionBy (W⁄K).toAffine.Point (n : ℤ)) = n ^ 2) :
    ∃ e : AddSubgroup.torsionBy (W⁄K).toAffine.Point (n : ℤ) ≃ₗ[ZMod n]
      AddSubgroup.torsionBy (W⁄L).toAffine.Point (n : ℤ),
      ∀ (σ : K ≃ₐ[F] K) (τ : L ≃ₐ[F] L), (∀ x, τ (φ x) = φ (σ x)) →
        e.conj (W.torsionGaloisRepresentation K n σ) = W.torsionGaloisRepresentation L n τ := by
  have hnK : ((n : ℤ) : K) ≠ 0 := by
    rwa [Int.cast_natCast, ← map_natCast (algebraMap F K), _root_.map_ne_zero]
  obtain ⟨e, -, he⟩ := W.exists_linearEquiv_conj_torsionGaloisRepresentation_eq_of_bijective
    (W.torsionBaseChange φ n)
    (W.torsionBaseChange_bijective_of_natCard φ hnK (by rw [hK, Int.natAbs_natCast]))
  exact ⟨e, fun σ τ h ↦ he σ τ (W.torsionBaseChange_torsionGaloisAction φ h n)⟩

/-- **Matrices of the mod `n` image over a normal subextension.** Let `φ : K → L` be an embedding of
extensions of `F` with `K` normal over `F`, let `n` be invertible in `F` and let `M` be a matrix
over `ZMod n`. If in every basis of `E(L)[n]` over `ZMod n` the matrix of some `τ ∈ Gal(L/F)` is
`M`, then in every basis of `E(K)[n]` the matrix of some `σ ∈ Gal(K/F)` is `M`. -/
theorem exists_equivFun_torsionGaloisRepresentation_eq_mulVec_of_algHom [W.IsElliptic] [Normal F K]
    (φ : K →ₐ[F] L) (hn : (n : F) ≠ 0) (M : Matrix (Fin 2) (Fin 2) (ZMod n))
    (H : ∀ b : Module.Basis (Fin 2) (ZMod n) (AddSubgroup.torsionBy (W⁄L).toAffine.Point (n : ℤ)),
      ∃ τ : L ≃ₐ[F] L, ∀ P,
        b.equivFun (W.torsionGaloisRepresentation L n τ P) = M.mulVec (b.equivFun P))
    (b : Module.Basis (Fin 2) (ZMod n) (AddSubgroup.torsionBy (W⁄K).toAffine.Point (n : ℤ))) :
    ∃ σ : K ≃ₐ[F] K, ∀ P,
      b.equivFun (W.torsionGaloisRepresentation K n σ P) = M.mulVec (b.equivFun P) := by
  -- as `E(K)[n]` has a basis of two elements the `n`-torsion is the same over the two fields, and
  -- `τ` restricts to `K`
  let : Algebra K L := φ.toRingHom.toAlgebra
  have : IsScalarTower F K L := .of_algebraMap_eq' φ.comp_algebraMap.symm
  obtain ⟨e, he⟩ := W.exists_linearEquiv_conj_torsionGaloisRepresentation_eq_of_algHom φ hn <| by
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  obtain ⟨τ, hτ⟩ := H (b.map e)
  refine ⟨τ.restrictNormal K, fun P ↦ ?_⟩
  have heP : W.torsionGaloisRepresentation L n τ (e P) =
      e (W.torsionGaloisRepresentation K n (τ.restrictNormal K) P) := by
    rw [← he _ τ fun x ↦ (τ.restrictNormal_commutes K x).symm, LinearEquiv.conj_apply_apply,
      e.symm_apply_apply]
  simpa [heP] using hτ (e P)

end BaseChange

end WeierstrassCurve
