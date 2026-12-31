/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Pointed.Units
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Pointed
public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Weight
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.KernelCard

/-!
# The Hecke sum over quotients of pointed elliptic curves

Let `F` be a field and let `s` be a function on the elliptic curves over `F` with a marked point of
exact order `N`. For `n ≥ 1`, the **Hecke sum** of `s` is

`(T_n s)(E, P) = n⁻¹ ∑ s(E / Φ, π(P))`,

where `Φ` runs over the subgroups of `E(F)` of order `n` which meet the multiples of `P` only in the
point at infinity, and `π : E → E / Φ` is the quotient map
(`TauCeti.PointedWeierstrassCurve.heckeSum`). The condition on `Φ` ensures that `π(P)` again has
order `N`, and it is automatic when `n` is prime to `N`
(`TauCeti.PointedWeierstrassCurve.mem_heckeSubgroups_iff_of_coprime`). Here `E` is a Weierstrass
equation and `E / Φ` is Vélu's equation, so that `π` pulls the invariant differential of `E / Φ`
back to that of `E`.

If `s` has weight `k` under changes of variables, then so does `T_n s`
(`TauCeti.WeierstrassCurve.HasWeight.heckeSum`), and `T_n` commutes with the diamond
operators, which multiply the marked point by the units modulo `N`
(`TauCeti.PointedWeierstrassCurve.heckeSum_units_smul`).

## Normalization

Katz writes the operator as `n^{k-1} ∑ s(E / Φ, δ^* ω, π(P))`, where `ω` is the differential of `E`
and `δ : E / Φ → E` is the dual isogeny of `π`. Since `π^* δ^* ω = n ω`, the differential `δ^* ω` is
`n ω'` for the differential `ω'` with `π^* ω' = ω`, which is the one of Vélu's equation. A function
of weight `k` takes `n^{-k}` times its value at `ω'` there, which leaves the factor `n⁻¹`. When
`n = 0` in `F` the sum takes the value `0`, by the convention `0⁻¹ = 0`.

Only subgroups consisting of points over `F` are considered. So the sum has its usual meaning when
the points of order `n` are defined over `F`, for example when `F` is separably closed and `n ≠ 0`
in `F`.

## Main definitions

* `TauCeti.PointedWeierstrassCurve.heckeSubgroups`: the subgroups `Φ` occurring in the sum.
* `TauCeti.PointedWeierstrassCurve.heckeQuotient`: the quotient `(E / Φ, π(P))`.
* `TauCeti.PointedWeierstrassCurve.heckeSum`: the Hecke sum, as a linear map.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.11.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, §2.
* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §5.2.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauCeti.PointedWeierstrassCurve

variable {F : Type*} [Field F] [DecidableEq F]

section Subgroups

variable (n : ℕ) (X : PointedWeierstrassCurve F)

/-- The subgroups of order `n` of a pointed curve `(W, P)` over `F` which meet the multiples of `P`
only in the point at infinity. -/
def heckeSubgroups : Set (AddSubgroup (X.curve⁄F).toAffine.Point) :=
  {Φ | Nat.card Φ = n ∧
    Disjoint Φ (AddSubgroup.zmultiples (Point.equivBaseChangeSelf X.curve.toAffine X.point))}

variable {n X} in
@[simp]
theorem mem_heckeSubgroups_iff {Φ : AddSubgroup (X.curve⁄F).toAffine.Point} :
    Φ ∈ X.heckeSubgroups n ↔ Nat.card Φ = n ∧
      Disjoint Φ
        (AddSubgroup.zmultiples (Point.equivBaseChangeSelf X.curve.toAffine X.point)) :=
  Iff.rfl

variable {n X} in
/-- When `n` is prime to the order of the marked point, `heckeSubgroups` consists of all subgroups
of order `n`. -/
theorem mem_heckeSubgroups_iff_of_coprime (h : n.Coprime (addOrderOf X.point))
    {Φ : AddSubgroup (X.curve⁄F).toAffine.Point} : Φ ∈ X.heckeSubgroups n ↔ Nat.card Φ = n := by
  refine mem_heckeSubgroups_iff.trans (and_iff_left_of_imp fun hΦ ↦ ?_)
  refine AddSubgroup.disjoint_of_coprime_natCard ?_
  rwa [hΦ, Nat.card_zmultiples, AddEquiv.addOrderOf_eq]

/-- The subgroups in `heckeSubgroups` are finite. -/
instance finite_coe_heckeSubgroups [NeZero n] (Φ : X.heckeSubgroups n) : Finite Φ.val :=
  Nat.finite_of_card_ne_zero (Φ.property.1.trans_ne (NeZero.ne n))

/-- An elliptic curve has finitely many subgroups of order `n`. -/
instance finite_heckeSubgroups [NeZero n] [X.curve.IsElliptic] : Finite (X.heckeSubgroups n) := by
  have := X.curve.toAffine.finite_torsionBy (Int.natCast_ne_zero.mpr (NeZero.ne n))
  refine Set.Finite.subset (Set.Finite.preimage SetLike.coe_injective.injOn
    (Set.toFinite (AddSubgroup.torsionBy (X.curve⁄F).toAffine.Point (n : ℤ) :
      Set (X.curve⁄F).toAffine.Point)).finite_subsets) fun Φ hΦ P hP ↦ ?_
  rw [SetLike.mem_coe, AddSubgroup.torsionBy.nsmul_iff, ← hΦ.1]
  exact congrArg Subtype.val (card_nsmul_eq_zero' (G := Φ) (x := ⟨P, hP⟩))

/-- Multiplying the marked point by an integer prime to its order does not change
`heckeSubgroups`. -/
theorem heckeSubgroups_mk_zsmul (W : WeierstrassCurve F) (P : W.toAffine.Point) {m : ℤ}
    (hm : IsUnit (m : ZMod (addOrderOf P))) :
    heckeSubgroups n (⟨W, m • P⟩ : PointedWeierstrassCurve F) = heckeSubgroups n ⟨W, P⟩ := by
  have h : AddSubgroup.zmultiples (Point.equivBaseChangeSelf W.toAffine (m • P)) =
      AddSubgroup.zmultiples (Point.equivBaseChangeSelf W.toAffine P) := by
    have h := AddSubgroup.zmultiples_eq_zmultiples_iff' (Point.equivBaseChangeSelf W.toAffine P) m 1
    rw [one_zsmul, Int.one_gcd, AddEquiv.addOrderOf_eq] at h
    rw [map_zsmul, h]
    exact Int.isCoprime_iff_gcd_eq_one.mp ((ZMod.isUnit_intCast_iff_isCoprime m _).mp hm).symm
  exact Set.ext fun Φ ↦ and_congr_right fun _ ↦ by rw [h]

/-- A change of variables carries the subgroups in `heckeSubgroups` for `C • X` to those for
`X`. -/
theorem map_pointEquivVariableChange_mem_heckeSubgroups_iff (C : VariableChange F)
    (Ψ : AddSubgroup ((C • X.curve)⁄F).toAffine.Point) :
    Ψ.map (X.curve.pointEquivVariableChange F C : _ →+ (X.curve⁄F).toAffine.Point) ∈
      X.heckeSubgroups n ↔ Ψ ∈ (C • X).heckeSubgroups n := by
  have hinj := (X.curve.pointEquivVariableChange F C).injective
  rw [mem_heckeSubgroups_iff, ← pointEquivVariableChange_equivBaseChangeSelf_smul_point C X,
    AddSubgroup.card_map_of_injective hinj]
  refine and_congr_right fun _ ↦ ?_
  have h := disjoint_map_orderIso_iff (X.curve.pointEquivVariableChange F C).mapAddSubgroup
    (a := Ψ) (b := AddSubgroup.zmultiples
      (Point.equivBaseChangeSelf (C • X.curve).toAffine (C • X).point))
  rwa [AddEquiv.coe_mapAddSubgroup, AddMonoidHom.map_zmultiples] at h

/-- The bijection between `heckeSubgroups` of `C • X` and of `X` induced by `C`. -/
def heckeSubgroupsEquiv (C : VariableChange F) :
    (C • X).heckeSubgroups n ≃ X.heckeSubgroups n :=
  (X.curve.pointEquivVariableChange F C).mapAddSubgroup.toEquiv.subtypeEquiv fun Ψ ↦
    (map_pointEquivVariableChange_mem_heckeSubgroups_iff n X C Ψ).symm

/-- The bijection `heckeSubgroupsEquiv` is the direct image of subgroups. -/
@[simp]
theorem coe_heckeSubgroupsEquiv (C : VariableChange F) (Ψ : (C • X).heckeSubgroups n) :
    (heckeSubgroupsEquiv n X C Ψ : AddSubgroup (X.curve⁄F).toAffine.Point) =
      Ψ.val.map (X.curve.pointEquivVariableChange F C : _ →+ (X.curve⁄F).toAffine.Point) := (rfl)

end Subgroups

variable {N : ℕ} (n : ℕ) [_hn : NeZero n]

/-- **The quotient of `X = (E, P)` by a subgroup `Φ` in the Hecke sum**, as an elliptic curve with a
point of exact order `N`. -/
noncomputable def heckeQuotient (X : exactOrder F N) (Φ : X.val.heckeSubgroups n) :
    exactOrder F N :=
  ⟨X.val.veluQuotient Φ.val, (mem_exactOrder_iff _).mpr ⟨inferInstance,
    (addOrderOf_veluQuotient_point Φ.property.2).trans ((mem_exactOrder_iff _).mp X.property).2⟩⟩

/-- The pointed curve underlying `heckeQuotient` is the quotient `(E / Φ, π(P))`. -/
@[simp]
theorem val_heckeQuotient (X : exactOrder F N) (Φ : X.val.heckeSubgroups n) :
    (heckeQuotient n X Φ : PointedWeierstrassCurve F) = X.val.veluQuotient Φ.val := (rfl)

/-- Corresponding quotients of `X` and `C • X` differ by a change of variables with the same scaling
factor as `C`. -/
theorem exists_smul_heckeQuotient_eq_heckeQuotient_smul (C : VariableChange F) (X : exactOrder F N)
    (Ψ : (C • X.val).heckeSubgroups n) :
    ∃ D : VariableChange F, D.u = C.u ∧
      D • heckeQuotient n X (heckeSubgroupsEquiv n X.val C Ψ) = heckeQuotient n (C • X) Ψ := by
  obtain ⟨D, hD, h⟩ := exists_smul_veluQuotient_eq_veluQuotient_smul (X := X.val) C
    (coe_heckeSubgroupsEquiv n X.val C Ψ).symm
  exact ⟨D, hD, Subtype.ext h⟩

/-- **The Hecke sum** `(T_n s)(E, P) = n⁻¹ ∑ s(E / Φ, π(P))`, over the subgroups `Φ` of `E(F)` of
order `n` which meet the multiples of `P` only in the point at infinity. -/
noncomputable def heckeSum : (exactOrder F N → F) →ₗ[F] exactOrder F N → F where
  toFun s X := (n : F)⁻¹ * ∑ᶠ Φ : X.val.heckeSubgroups n, s (heckeQuotient n X Φ)
  map_add' s t := funext fun X ↦ by
    rw [Pi.add_apply, ← mul_add]
    simp only [Pi.add_apply]
    rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  map_smul' c s := funext fun X ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← mul_finsum, mul_left_comm]

/-- The defining formula of the Hecke sum. -/
theorem heckeSum_apply (s : exactOrder F N → F) (X : exactOrder F N) :
    heckeSum n s X = (n : F)⁻¹ * ∑ᶠ Φ : X.val.heckeSubgroups n, s (heckeQuotient n X Φ) := (rfl)

/-- **The Hecke sum preserves the weight.** -/
theorem _root_.TauCeti.WeierstrassCurve.HasWeight.heckeSum {k : ℤ} {s : exactOrder F N → F}
    (hs : TauCeti.WeierstrassCurve.HasWeight k s) :
    TauCeti.WeierstrassCurve.HasWeight k (PointedWeierstrassCurve.heckeSum n s) := by
  refine TauCeti.WeierstrassCurve.hasWeight_iff.mpr fun C X ↦ ?_
  rw [heckeSum_apply, heckeSum_apply, mul_left_comm, mul_finsum _ ((C.u ^ (-k) : Fˣ) : F)]
  congr 1
  refine finsum_eq_of_bijective (heckeSubgroupsEquiv n X.val C) (Equiv.bijective _) fun Ψ ↦ ?_
  obtain ⟨D, hD, h⟩ := exists_smul_heckeQuotient_eq_heckeQuotient_smul n C X Ψ
  rw [← h, hs.apply_smul, hD]

/-- **The Hecke sum commutes with the diamond operators**, for every `n ≥ 1`. -/
theorem heckeSum_units_smul (s : exactOrder F N → F) (d : (ZMod N)ˣ) (X : exactOrder F N) :
    heckeSum n s (d • X) = heckeSum n (fun Y ↦ s (d • Y)) X := by
  obtain ⟨⟨W, P⟩, hX⟩ := X
  have : W.IsElliptic := ((mem_exactOrder_iff _).mp hX).1
  have hd : IsUnit (((d : ZMod N).valMinAbs : ℤ) : ZMod (addOrderOf P)) := by
    rw [((mem_exactOrder_iff _).mp hX).2, ZMod.coe_valMinAbs]
    exact d.isUnit
  -- Name `d • (W, P)`, so that it can be replaced by `(W, m • P)` with `m` representing `d`.
  have hY := val_units_smul d ⟨⟨W, P⟩, hX⟩
  generalize d • (⟨⟨W, P⟩, hX⟩ : exactOrder F N) = Y at hY ⊢
  obtain ⟨Y, hYmem⟩ := Y
  dsimp only at hY
  subst hY
  rw [heckeSum_apply, heckeSum_apply]
  refine congrArg _ (finsum_eq_of_bijective (Set.equivOfEq (heckeSubgroups_mk_zsmul n W P hd))
    (Equiv.bijective _) fun Φ ↦ congrArg s (Subtype.ext ?_))
  have : Finite Φ.val := finite_coe_heckeSubgroups n _ Φ
  rw [val_units_smul, val_heckeQuotient, val_heckeQuotient, Set.equivOfEq_apply]
  exact veluQuotient_mk_zsmul W P Φ.val _

end TauCeti.PointedWeierstrassCurve

end
