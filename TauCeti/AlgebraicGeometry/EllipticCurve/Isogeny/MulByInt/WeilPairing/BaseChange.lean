/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic
-- Proof-only: a principal divisor supported on rational points is carried along `f`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Place
-- Proof-only: `f` intertwines translation by `P` with translation by `f P`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Map
-- Proof-only: `E[N](F) → E[N](K)` is bijective over separably closed fields.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed

/-!
# The Weil pairing under change of field

Let `W` be an elliptic curve over a field `F`, let `f : F →+* K` be a homomorphism of fields, and
let `N` be invertible in `F`. A point `P` of `W` is carried to the point `f P` of `W.map f`, and
this restricts to a homomorphism `E[N](F) → E[N](K)` (`WeierstrassCurve.torsionMapAlong`). When
`F` and `K` are separably closed both groups have `N²` elements, so it is an isomorphism
(`WeierstrassCurve.torsionMapAlong_bijective`). This file proves that the Weil pairing is
functorial under change of field (Silverman III.8.1):

    e_N(f S, f T) = f (e_N(S, T)).

The proof follows the definition of the pairing. Let `g` be a function on `W` with divisor
`[N]^* (T) - [N]^* (O)`. This divisor is supported on the `F`-rational points of `[N]`-preimages
of `T` and of `O`, and the divisor of a function supported on rational points is carried along
`f` point by point (`WeierstrassCurve.Affine.FunctionField.principal_map_eq_pushforward`). Since
`f` maps the `[N]`-preimages of `T` and of `O` over `F` bijectively onto those over `K`, the image
`f^* g` has divisor `[N]^* (f T) - [N]^* (O)`. As `f^*` intertwines translation by `S` with
translation by `f S`,

    e_N(f S, f T) = τ_{f S} (f^* g) / f^* g = f^* (τ_S g / g) = f (e_N(S, T)).

## Main results

* `WeierstrassCurve.principal_map_eq_weilPairingDivisor`: the image along `f` of a function with
  divisor `[N]^* (T) - [N]^* (O)` has divisor `[N]^* (f T) - [N]^* (O)`.
* `WeierstrassCurve.weilPairing_torsionMapAlong`: the Weil pairing is functorial under change of
  field.
* `WeierstrassCurve.weilPairing_torsionByCongr_cast`: the Weil pairing is unchanged when the curve
  is transported along an equality.
* `WeierstrassCurve.torsionBaseChange`: for a curve over a base field `k` and a `k`-embedding
  `ψ : F → K`, the map `E[N](F) → E[N](K)` between the torsion of its base changes, with
  `WeierstrassCurve.torsionBaseChange_bijective` and
  `WeierstrassCurve.coe_weilPairing_torsionBaseChange`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.8.1.
-/

public section

open TauCeti TauCeti.Isogeny AlgebraicGeometry
open scoped WeierstrassCurve

namespace WeierstrassCurve

open WeierstrassCurve.Affine

variable {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K] (W : WeierstrassCurve F)
  (f : F →+* K)

variable [W.IsElliptic] [IsSepClosed F] [IsSepClosed K]

omit [DecidableEq K] in
/-- **The divisor `[n]^* (T) - [n]^* (O)` is carried along `f`**: if `g` is a function on `W` with
that divisor, then its image on `W.map f` has divisor `[n]^* (f T) - [n]^* (O)`, for an
`n`-torsion point `T` and `n` invertible. -/
theorem principal_map_eq_weilPairingDivisor {n : ℤ} (hchar : (n : F) ≠ 0)
    {T : W.toAffine.Point} (hT : n • T = 0) {hψ : psiFunctionField W n ≠ 0}
    {hψ' : psiFunctionField (W.map f) n ≠ 0} {g : W.toAffine.FunctionFieldˣ}
    (hg : Divisor.principal W.toAffine.isFunctionField g = weilPairingDivisor W hψ T) :
    Divisor.principal (W.map f).toAffine.isFunctionField
        (Units.map (FunctionField.map W.toAffine f).toMonoidHom g) =
      weilPairingDivisor (W.map f) hψ' (T.mapAlong f f.injective) := by
  classical
  have hcharK : (n : K) ≠ 0 := by rwa [← map_intCast f, map_ne_zero]
  obtain ⟨R₀, hR₀⟩ := W.toAffine.exists_point_zsmul_eq_of_zsmul_eq_zero hchar hT
  -- write both divisors as sums over the `n`-torsion, `∑_{n • S = O} ((R₀ + S) - (S))`
  rw [weilPairingDivisor_eq_sum W hchar hR₀] at hg
  rw [← Point.mapAlongHom_apply, weilPairingDivisor_map_eq_sum W (W.map f) hchar hcharK
    (Point.mapAlongHom f f.injective) (W.torsionMapAlong_bijective f hchar)
    (fun S ↦ by simp) hR₀]
  set s₀ := (finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W hchar) 0).toFinset
  -- present the divisor of `g` as the pushforward of a divisor on points, the form taken by
  -- `principal_map_eq_pushforward`
  have hpush : ∑ S ∈ s₀, (WeilDivisor.ofPoint (pointEquivDegreeOnePlace W.toAffine (R₀ + S)).val -
      WeilDivisor.ofPoint (pointEquivDegreeOnePlace W.toAffine S).val) =
      WeilDivisor.pushforward (fun P ↦ (pointEquivDegreeOnePlace W.toAffine P).val)
        (∑ S ∈ s₀, (WeilDivisor.ofPoint (R₀ + S) - WeilDivisor.ofPoint S)) := by
    simp [map_sum]
  rw [hpush] at hg
  rw [FunctionField.principal_map_eq_pushforward W.toAffine f hg]
  simp only [map_sum, map_sub, WeilDivisor.pushforward_ofPoint, Point.mapAlongHom_apply]

/-- **The Weil pairing is functorial under change of field** (Silverman III.8.1): for a
homomorphism `f` of separably closed fields and `N` invertible,
`e_N(f S, f T) = f (e_N(S, T))`. -/
@[simp]
theorem weilPairing_torsionMapAlong (N : ℕ) [NeZero N] (hN : (N : F) ≠ 0)
    (S T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) :
    weilPairing (W.map f) N (by rwa [← map_natCast f, map_ne_zero])
        (W.torsionMapAlong f N S) (W.torsionMapAlong f N T) =
      Additive.ofMul (restrictRootsOfUnity f N (weilPairing W N hN S T).toMul) := by
  have hchar : ((N : ℤ) : F) ≠ 0 := by rwa [Int.cast_natCast]
  have hT := (Submodule.mem_torsionBy_iff _ _).mp T.property
  obtain ⟨g, hg⟩ := exists_principal_eq_weilPairingDivisor W hchar hT
  have hg' : Divisor.principal (W.map f).toAffine.isFunctionField
      (Units.map (FunctionField.map W.toAffine f).toMonoidHom g) =
      weilPairingDivisor (W.map f) (psiFunctionField_ne_zero (W.map f)
        (by rwa [← map_intCast f, map_ne_zero])) (W.torsionMapAlong f N T) := by
    rw [coe_torsionMapAlong_apply]
    exact principal_map_eq_weilPairingDivisor W f hchar hT hg
  refine Additive.toMul.injective <| Subtype.val_injective <| Units.val_injective <|
    (algebraMap K (W.map f).toAffine.FunctionField).injective ?_
  rw [algebraMap_weilPairing (W.map f) N _ hg', toMul_ofMul, restrictRootsOfUnity_coe_apply,
    ← FunctionField.map_algebraMap, algebraMap_weilPairing W N hN hg, map_div₀,
    FunctionField.map_translation]
  simp

/-- The Weil pairing of a Weierstrass curve is unchanged when the curve is transported along an
equality, the torsion points being transported with it. -/
theorem weilPairing_torsionByCongr_cast {V₁ V₂ : WeierstrassCurve F} [V₁.IsElliptic]
    [V₂.IsElliptic] (h : V₁ = V₂) (N : ℕ) [NeZero N] (hN : (N : F) ≠ 0)
    (P Q : Submodule.torsionBy ℤ V₁.toAffine.Point (N : ℤ)) :
    weilPairing V₂ N hN
        (AddEquiv.torsionByCongr
          (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) h) N P)
        (AddEquiv.torsionByCongr
          (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) h) N Q) =
      weilPairing V₁ N hN P Q := by
  subst h
  -- after `subst`, both transports are the identity on points
  have hc (R : Submodule.torsionBy ℤ V₁.toAffine.Point (N : ℤ)) :
      AddEquiv.torsionByCongr
        (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) rfl) N R = R :=
    Subtype.ext (by simp)
  rw [hc, hc]

section AlgHom

/-! ### Base changes of a curve over a smaller field -/

omit f [IsSepClosed F] [IsSepClosed K]

variable {k : Type*} [Field k] [Algebra k F] [Algebra k K] (C : WeierstrassCurve k)
  (ψ : F →ₐ[k] K)

/-- **The map on `N`-torsion induced by a field embedding.** For a curve `C` over `k` and a
`k`-embedding `ψ : F → K`, this is the map `C[N](F) → C[N](K)` obtained by restricting
`WeierstrassCurve.Affine.Point.map`. It is `WeierstrassCurve.torsionMapAlong` up to the
identification of the base change of `C⁄F` along `ψ` with `C⁄K`. -/
noncomputable def torsionBaseChange (N : ℤ) :
    AddSubgroup.torsionBy (C⁄F).toAffine.Point N →+
      AddSubgroup.torsionBy (C⁄K).toAffine.Point N :=
  -- `torsionMapAlong` is a map of `Submodule.torsionBy ℤ`, of which `AddSubgroup.torsionBy` is by
  -- definition the underlying additive subgroup
  ((AddEquiv.cast (M := fun V ↦ V.toAffine.Point) (C.map_baseChange ψ)).torsionByCongr N
    ).toAddMonoidHom.comp ((C⁄F).torsionMapAlong (ψ : F →+* K) N)

/-- The point underlying the image of a torsion point is its image under the point map. -/
@[simp]
theorem coe_torsionBaseChange_apply (N : ℤ) (P : AddSubgroup.torsionBy (C⁄F).toAffine.Point N) :
    (C.torsionBaseChange ψ N P : (C⁄K).toAffine.Point) = Point.map ψ P := by
  rw [Point.map_eq_cast_mapAlong]
  refine (AddEquiv.torsionByCongr_apply_coe _ N _).trans ?_
  rw [AddEquiv.cast_apply]
  exact congrArg _ (coe_torsionMapAlong_apply _ _ N _)

/-- **The `N`-torsion does not grow beyond a separably closed field**, for `N` invertible. -/
theorem torsionBaseChange_bijective [C.IsElliptic] [IsSepClosed F] {N : ℤ} (hN : (N : F) ≠ 0) :
    Function.Bijective (C.torsionBaseChange ψ N) :=
  (((AddEquiv.cast (M := fun V ↦ V.toAffine.Point) (C.map_baseChange ψ)).torsionByCongr
    N).bijective.comp <| torsionMapAlong_bijective (C⁄F) (ψ : F →+* K) hN :)

/-- **The Weil pairing of a curve over `k` is compatible with `k`-embeddings** (Silverman
III.8.1): `e_N(ψ P, ψ Q) = ψ (e_N(P, Q))`. -/
theorem coe_weilPairing_torsionBaseChange [C.IsElliptic] [IsSepClosed F] [IsSepClosed K] (N : ℕ)
    [NeZero N] (hF : (N : F) ≠ 0) (hK : (N : K) ≠ 0)
    (P Q : AddSubgroup.torsionBy (C⁄F).toAffine.Point (N : ℤ)) :
    ((weilPairing (C⁄K) N hK (C.torsionBaseChange ψ N P) (C.torsionBaseChange ψ N Q)).toMul :
      Kˣ) = ψ ((weilPairing (C⁄F) N hF P Q).toMul : Fˣ) :=
  let m := (C⁄F).torsionMapAlong (ψ : F →+* K) N
  congr((($((weilPairing_torsionByCongr_cast (C.map_baseChange ψ) N hK (m P) (m Q)).trans
    (weilPairing_torsionMapAlong (C⁄F) (ψ : F →+* K) N hF P Q))).toMul : Kˣ))

end AlgHom

end WeierstrassCurve

end
