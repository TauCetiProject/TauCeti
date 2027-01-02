/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Pointed.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TrivialBaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.HeckeSum.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.BaseChange

/-!
# The Hecke sum under extension of the field

Let `φ : F → K` be a homomorphism of fields and `(E, P)` an elliptic curve over `F` with a point of
exact order `N`. Vélu's quotient of `E_K` by the image of a finite subgroup `Φ ⊆ E(F)` is the base
change of `E / Φ`, up to a change of variables with scaling factor `1`
(`TauCeti.PointedWeierstrassCurve.exists_smul_veluQuotient_eq_map`).

If the points of `E` of order dividing `n` are all defined over `F`, then the subgroups of order `n`
of `E(F)` and `E(K)` correspond to each other. So the Hecke sum over the quotients of `E` maps to
the Hecke sum over the quotients of `E_K`, for functions of weight `k` on curves over `F` and `K`
which correspond under `φ` (`TauCeti.PointedWeierstrassCurve.heckeSum_mapExactOrder`). Without
the condition on the points the statement can fail: `E(K)` may have subgroups of order `n` which do
not come from `F`, and then the Hecke sum over the quotients of `E_K` has more terms.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.11.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauCeti.PointedWeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K] (φ : F →+* K)
  (n : ℕ)

/-- The subgroups in the Hecke sum of `X` are those whose images occur in the Hecke sum of the base
change of `X`. -/
theorem map_mapAlongBaseChangeSelfHom_mem_heckeSubgroups_iff (X : PointedWeierstrassCurve F)
    (Φ : AddSubgroup (X.curve⁄F).toAffine.Point) :
    Φ.map (Point.mapAlongBaseChangeSelfHom φ X.curve) ∈
      (X.map φ φ.injective).heckeSubgroups n ↔ Φ ∈ X.heckeSubgroups n := by
  have hi := Point.mapAlongBaseChangeSelfHom_injective φ X.curve
  rw [mem_heckeSubgroups_iff, mem_heckeSubgroups_iff, AddSubgroup.card_map_of_injective hi,
    ← Point.mapAlongBaseChangeSelfHom_equivBaseChangeSelf, ← AddMonoidHom.map_zmultiples,
    disjoint_iff, ← AddSubgroup.map_inf _ _ _ hi,
    AddSubgroup.map_eq_bot_iff_of_injective _ hi, ← disjoint_iff]

variable {N : ℕ} [NeZero n]

/-- **The Hecke sum commutes with extension of the field.** Let `s` and `t` be functions on the
elliptic curves over `F` and `K` with a point of exact order `N`, where `t` has weight `k` and
extends `s` along `φ : F → K`. If `E` has `n²` points over `F` of order dividing `n`, then the Hecke
sum of `t` at `(E_K, φ(P))` is the image of the Hecke sum of `s` at `(E, P)`. Over a separably
closed field `WeierstrassCurve.natCard_torsionBy` gives the hypothesis for `n` invertible. -/
theorem heckeSum_mapExactOrder {k : ℤ} {s : exactOrder F N → F} {t : exactOrder K N → K}
    (ht : TauCeti.WeierstrassCurve.HasWeight k t) (h : ∀ Y, t (mapExactOrder φ Y) = φ (s Y))
    (X : exactOrder F N)
    (hX : Nat.card (AddSubgroup.torsionBy X.val.curve.toAffine.Point (n : ℤ)) = n ^ 2) :
    heckeSum n t (mapExactOrder φ X) = φ (heckeSum n s X) := by
  let e (Φ : X.val.heckeSubgroups n) : (mapExactOrder φ X).val.heckeSubgroups n :=
    ⟨Φ.val.map (Point.mapAlongBaseChangeSelfHom φ X.val.curve),
      (map_mapAlongBaseChangeSelfHom_mem_heckeSubgroups_iff φ n X.val Φ.val).mpr Φ.property⟩
  have he : Function.Bijective e := by
    refine ⟨fun Φ Φ' h ↦ Subtype.ext
      (AddSubgroup.map_injective (Point.mapAlongBaseChangeSelfHom_injective φ _)
        (congrArg Subtype.val h)), ?_⟩
    -- the curve of the base change is `X.val.curve.map φ` by definition
    rintro ⟨(Ψ : AddSubgroup ((X.val.curve.map φ)⁄K).toAffine.Point), hΨ⟩
    have hcard : Nat.card Ψ = n := (mem_heckeSubgroups_iff.mp hΨ).1
    have : Finite Ψ := Nat.finite_of_card_ne_zero (hcard.trans_ne (NeZero.ne n))
    obtain ⟨Φ, rfl⟩ : ∃ Φ, AddSubgroup.map (Point.mapAlongBaseChangeSelfHom φ X.val.curve) Φ = Ψ :=
      ⟨_, AddSubgroup.map_comap_eq_self <|
        Point.le_range_mapAlongBaseChangeSelfHom_of_natCard_torsionBy φ X.val.curve
          (by rw [hcard]; exact hX)⟩
    exact ⟨⟨Φ, (map_mapAlongBaseChangeSelfHom_mem_heckeSubgroups_iff φ n X.val Φ).mp hΨ⟩, rfl⟩
  rw [heckeSum_apply, heckeSum_apply, map_mul, map_inv₀, map_natCast]
  refine congrArg _ (Eq.trans ?_ (φ.toAddMonoidHom.map_finsum (Set.toFinite _)).symm)
  refine (finsum_eq_of_bijective e he fun Φ ↦ ?_).symm
  have : Finite (Φ.val.map (Point.mapAlongBaseChangeSelfHom φ X.val.curve)) :=
    finite_coe_heckeSubgroups n _ (e Φ)
  obtain ⟨D, hD, hD'⟩ := exists_smul_veluQuotient_eq_map φ X.val Φ.val rfl
  have h' : D • heckeQuotient n (mapExactOrder φ X) (e Φ) =
      mapExactOrder φ (heckeQuotient n X Φ) := Subtype.ext <| by
    rw [SubMulAction.val_smul, val_heckeQuotient]
    exact hD'.trans (by rw [val_mapExactOrder, val_heckeQuotient])
  have ht' := ht.apply_smul D (heckeQuotient n (mapExactOrder φ X) (e Φ))
  rw [h', h, hD, one_zpow, Units.val_one, one_mul] at ht'
  exact ht'

end TauCeti.PointedWeierstrassCurve

end
