/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Pointed.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.HeckeSum.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Differential

/-!
# The Hecke sum under extension of the field

Let `φ : F → K` be a homomorphism of fields and `(E, P)` an elliptic curve over `F` with a point of
exact order `N`. Vélu's quotient of `E_K` by the image of a finite subgroup `Φ ⊆ E(F)` is the base
change of `E / Φ`, up to a change of variables with scaling factor `1`: both are targets of
isogenies with the same kernel which preserve the invariant differentials.

If the points of `E` of order dividing `n` are all defined over `F`, then the subgroups of order `n`
of `E(F)` and `E(K)` correspond to each other. So the Hecke sum over the quotients of `E` maps to
the Hecke sum over the quotients of `E_K`, for functions of weight `k` on curves over `F` and `K`
which correspond under `φ` (`TauCeti.PointedWeierstrassCurve.heckeSum_mapExactOrder`). The condition
on the points is necessary: over a field with fewer of them, the Hecke sum has fewer terms.

## References

* J. Vélu, *Isogénies entre courbes elliptiques*, C. R. Acad. Sci. Paris Sér. A 273 (1971),
  238–241.
* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.11.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti.Isogeny

namespace TauCeti.PointedWeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K] (φ : F →+* K)

/-- The map on points `E(F) → E(K)`, for the trivial base changes of `E` and `E_K`. -/
private noncomputable def pointHom (W : WeierstrassCurve F) :
    (W⁄F).toAffine.Point →+ ((W.map φ)⁄K).toAffine.Point :=
  (Point.equivBaseChangeSelf (W.map φ).toAffine).toAddMonoidHom.comp <|
    (Point.mapAlongHom φ φ.injective).comp
      (Point.equivBaseChangeSelf W.toAffine).symm.toAddMonoidHom

private theorem pointHom_equivBaseChangeSelf (W : WeierstrassCurve F) (P : W.toAffine.Point) :
    pointHom φ W (Point.equivBaseChangeSelf W.toAffine P) =
      Point.equivBaseChangeSelf (W.map φ).toAffine (P.mapAlong φ φ.injective) := by
  simp [pointHom]

private theorem pointHom_injective (W : WeierstrassCurve F) :
    Function.Injective (pointHom φ W) := by
  simpa only [pointHom, AddMonoidHom.coe_comp, AddEquiv.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass] using
    (Point.equivBaseChangeSelf (W.map φ).toAffine).injective.comp
      ((Point.mapAlongHom_injective φ φ.injective).comp
        (Point.equivBaseChangeSelf W.toAffine).symm.injective)

/-- **Quotients by finite subgroups commute with extension of the field**, up to a change of
variables with scaling factor `1`. -/
private theorem exists_smul_veluQuotient_eq_map (X : PointedWeierstrassCurve F) [X.curve.IsElliptic]
    (Φ : AddSubgroup (X.curve⁄F).toAffine.Point) [Finite Φ]
    {Ψ : AddSubgroup ((X.curve.map φ)⁄K).toAffine.Point} [Finite Ψ]
    (hΨ : Φ.map (pointHom φ X.curve) = Ψ) :
    ∃ D : VariableChange K, D.u = 1 ∧
      D • veluQuotient ⟨X.curve.map φ, X.point.mapAlong φ φ.injective⟩ Ψ =
        ⟨(X.veluQuotient Φ).curve.map φ, (X.veluQuotient Φ).point.mapAlong φ φ.injective⟩ := by
  let ν := veluIsogeny X.curve.toAffine Φ
  have hν : Nat.card ν.ker = ν.degree := by rw [ker_veluIsogeny, degree_veluIsogeny]
  have hcard : Nat.card Ψ = Nat.card Φ := by
    rw [← hΨ, AddSubgroup.card_map_of_injective (pointHom_injective φ _)]
  have hker : (ν.map φ).ker = Ψ := by
    have h := ker_eq_map_ker_pointMapHom ν
    rw [ker_veluIsogeny] at h
    rw [ker_eq_map_ker_pointMapHom, ker_pointMapHom_map ν φ hν, ← hΨ,
      ← congrArg (AddSubgroup.map _) h.symm, AddSubgroup.map_map, AddSubgroup.map_map]
    congr 1
    ext P
    simpa using (pointHom_equivBaseChangeSelf φ X.curve P).symm
  obtain ⟨D, hD, h⟩ := exists_smul_veluQuotient_eq
    (X := ⟨X.curve.map φ, X.point.mapAlong φ φ.injective⟩) (Φ := Ψ) (φ := ν.map φ) (c := 1)
    hker
    (by rw [degree_map, hcard]; exact (degree_veluIsogeny _ Φ).symm)
    (by
      rw [Units.val_one, ← map_one φ]
      exact map_pullbackDifferential_invariantDifferential_eq_smul ν φ
        (by rw [one_smul]; exact pullbackDifferential_veluIsogeny_invariantDifferential _ Φ))
  refine ⟨D, hD, h.trans (mk_inj.mpr ?_)⟩
  rw [← Hom.ofIsogeny_map, Hom.pointMap_map]
  -- the marked point of `X / Φ` is the image of that of `X` under `ν`, by definition
  rfl

variable (n : ℕ)

/-- The subgroups in the Hecke sum of `X` are those whose images occur in the Hecke sum of the base
change of `X`. -/
private theorem map_pointHom_mem_heckeSubgroups_iff (X : PointedWeierstrassCurve F)
    (Φ : AddSubgroup (X.curve⁄F).toAffine.Point) :
    Φ.map (pointHom φ X.curve) ∈
      heckeSubgroups n ⟨X.curve.map φ, X.point.mapAlong φ φ.injective⟩ ↔
        Φ ∈ X.heckeSubgroups n := by
  have hi := pointHom_injective φ X.curve
  rw [mem_heckeSubgroups_iff, mem_heckeSubgroups_iff, AddSubgroup.card_map_of_injective hi,
    ← pointHom_equivBaseChangeSelf, ← AddMonoidHom.map_zmultiples, disjoint_iff,
    ← AddSubgroup.map_inf _ _ _ hi, AddSubgroup.map_eq_bot_iff_of_injective _ hi, ← disjoint_iff]

/-- If the points of `E` of order dividing `n` over `K` are defined over `F`, so are the subgroups
of order `n`. -/
private theorem exists_map_pointHom_eq [NeZero n] {W : WeierstrassCurve F} [W.IsElliptic]
    (hW : Nat.card (AddSubgroup.torsionBy W.toAffine.Point (n : ℤ)) = n ^ 2)
    {Ψ : AddSubgroup ((W.map φ)⁄K).toAffine.Point} (hΨ : Nat.card Ψ = n) :
    ∃ Φ : AddSubgroup (W⁄F).toAffine.Point, Φ.map (pointHom φ W) = Ψ := by
  refine ⟨Ψ.comap (pointHom φ W), AddSubgroup.map_comap_eq_self fun P hP ↦ ?_⟩
  have hn : ((n : ℤ) : F) ≠ 0 := WeierstrassCurve.intCast_ne_zero_of_natCard_torsionBy_eq W
    (Int.natCast_ne_zero.mpr (NeZero.ne n)) hW
  obtain ⟨P, rfl⟩ := (Point.equivBaseChangeSelf (W.map φ).toAffine).surjective P
  have hP' : (n : ℤ) • P = 0 := by
    rw [← (Point.equivBaseChangeSelf (W.map φ).toAffine).map_eq_zero_iff, map_zsmul,
      natCast_zsmul, ← hΨ]
    exact congrArg Subtype.val (card_nsmul_eq_zero' (G := Ψ) (x := ⟨_, hP⟩))
  obtain ⟨Q, hQ⟩ := (W.torsionMapAlong_bijective_of_natCard φ hn (by simpa using hW)).2
    ⟨P, (Submodule.mem_torsionBy_iff _ _).mpr hP'⟩
  refine ⟨Point.equivBaseChangeSelf W.toAffine Q, ?_⟩
  rw [pointHom_equivBaseChangeSelf, ← W.coe_torsionMapAlong_apply, hQ]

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
    ⟨Φ.val.map (pointHom φ X.val.curve),
      (map_pointHom_mem_heckeSubgroups_iff φ n X.val Φ.val).mpr Φ.property⟩
  have he : Function.Bijective e := by
    refine ⟨fun Φ Φ' h ↦ Subtype.ext
      (AddSubgroup.map_injective (pointHom_injective φ _) (congrArg Subtype.val h)), ?_⟩
    rintro ⟨Ψ, hΨ⟩
    obtain ⟨Φ, rfl⟩ := exists_map_pointHom_eq φ n hX (mem_heckeSubgroups_iff.mp hΨ).1
    exact ⟨⟨Φ, (map_pointHom_mem_heckeSubgroups_iff φ n X.val Φ).mp hΨ⟩, rfl⟩
  rw [heckeSum_apply, heckeSum_apply, map_mul, map_inv₀, map_natCast]
  refine congrArg _ (Eq.trans ?_ (φ.toAddMonoidHom.map_finsum (Set.toFinite _)).symm)
  refine (finsum_eq_of_bijective e he fun Φ ↦ ?_).symm
  have : Finite (Φ.val.map (pointHom φ X.val.curve)) := finite_coe_heckeSubgroups n _ (e Φ)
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
