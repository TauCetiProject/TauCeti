/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.Module.Torsion.Map
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure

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

end WeierstrassCurve
