/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic

/-!
# `Y₁(N)` over a scheme `B` is the base change of `Y₁(N)` over `ℤ`

Let `T = Spec ℤ[A, B][Δ⁻¹]` be the base of the universal Tate normal form
`Y² + AXY + BY = X³ + BX²`, with its point `(0, 0)`. The scheme `Y₁(N)` is constructed twice in
`TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic`:

* over `ℤ`, as the subscheme `UniversalTate.yOne N` of `T` on which `N • (0, 0) = 0` and none of
  the multiples `k • (0, 0)`, `0 < k < N`, meets the zero section;
* over a scheme `B`, as the base of `EllObj.yOne B N`, the subscheme of `B × T` on which the point
  `(0, 0)` of the universal Tate normal form over `B` has naive exact order `N`. For `N ≥ 4`
  invertible on `B` it is smooth of relative dimension one over `B`
  (`EllObj.smoothOfRelativeDimension_one_yOne_structureMap`).

The two agree. A morphism `Z ⟶ B × T` factors through the second exactly when its component
`Z ⟶ T` factors through the first (`EllObj.exists_comp_yOneι_base_eq_iff`): both conditions say
that the pullback of `(0, 0)` to `Z` has naive exact order `N`. Hence the base of
`EllObj.yOne B N` is the product `B × Y₁(N)` (`EllObj.yOneBaseIso`), and `Y₁(N)` over `ℤ` becomes
smooth of relative dimension one over every base `B` on which `N` is invertible
(`UniversalTate.smoothOfRelativeDimension_one_prod_fst_yOne`), for example over `ℤ[1/N]`
(`UniversalTate.smoothOfRelativeDimension_one_prod_fst_yOne_away`) and over `ℂ`. No bound on `N`
is needed: for `0 < N < 4` the scheme `Y₁(N)` is empty (`UniversalTate.isEmpty_yOne`), since
`(0, 0)`, `2 • (0, 0)` and `3 • (0, 0)` miss the zero section everywhere.

## Main definitions

* `TauCeti.AlgebraicGeometry.EllObj.yOneBaseIso`: the isomorphism from the base of
  `EllObj.yOne B N` to `B × UniversalTate.yOne N`.

## Main results

* `TauCeti.AlgebraicGeometry.EllObj.exists_comp_yOneι_base_eq_iff`: the two constructions of
  `Y₁(N)` classify the same morphisms to `B × T`.
* `TauCeti.AlgebraicGeometry.EllObj.yOneBaseIso_hom_prodMap` and
  `TauCeti.AlgebraicGeometry.EllObj.yOneBaseIso_hom_fst`: `yOneBaseIso` is compatible with the
  inclusions into `B × T` and with the projections to `B`.
* `TauCeti.AlgebraicGeometry.UniversalTate.smoothOfRelativeDimension_one_prod_fst_yOne`: the base
  change of `Y₁(N)` to a scheme on which `N` is invertible is smooth of relative dimension one.
* `TauCeti.AlgebraicGeometry.UniversalTate.smoothOfRelativeDimension_one_prod_fst_yOne_away`:
  `Y₁(N)` is smooth of relative dimension one over `ℤ[1/N]`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 2.2.3 (Tate normal form) and Chapter 4.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry WeierstrassCurve

namespace TauCeti.AlgebraicGeometry

namespace EllObj

variable (B : Scheme.{u}) (N : ℕ) [NeZero N]

/-- **The two constructions of `Y₁(N)` agree.** A morphism `f : Z ⟶ B × Spec ℤ[A, B][Δ⁻¹]`
factors through the base of `EllObj.yOne B N` exactly when its second component factors through
`UniversalTate.yOne N`. Both say that the pullback of `(0, 0)` to `Z` has naive exact order
`N`. -/
theorem exists_comp_yOneι_base_eq_iff {Z : Scheme.{u}} (f : Z ⟶ (universalTate B).base) :
    (∃ l : Z ⟶ (yOne B N).base, l ≫ (yOneι B N).base = f) ↔
      ∃ h : Z ⟶ UniversalTate.yOne.{u} N, h ≫ UniversalTate.yOneι N = f ≫ prod.snd := by
  -- the pullback `P` of `(0, 0)` along `f`, on the base change of the universal Tate normal form
  let k := (universalTate B).baseChangeFunctorHom (Over.mk f)
  have hk : k.base = f := baseChangeFunctorHom_base _
  let P := EllipticCurveGeom.pointsPullback k.isPullback k.zero_total (universalTatePoint B)
  obtain ⟨hg, h₀⟩ := (homProdCurveEquiv _ k).property
  have hP := (pointsPullback_prodCurvePoint_eq_iff k UniversalTate.pointHom P).mp
    (by rw [← universalTatePoint_def])
  rw [homProdCurveEquiv_apply_fst, homProdCurveEquiv_apply_snd, hk] at hg h₀ hP
  -- `f` factors through the base of `yOne B N` exactly when `P` has naive exact order `N`
  have key := EllipticCurveGeom.exists_lift_naiveExactOrderPreimageι_iff N (universalTatePoint B)
    (Z := Over.mk k.base)
    (x := EllipticCurveGeom.pointsBaseChangeEquiv k.isPullback k.zero_total P) (by
      rw [EllipticCurveGeom.pointsBaseChangeEquiv_left, EllipticCurveGeom.pointsPullback_left_comp]
      simp only [Over.mk_hom])
  rw [EllipticCurveGeom.isOfNaiveExactOrder_pointsBaseChangeEquiv_iff,
    EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt] at key
  simp only [EllipticCurveGeom.isEmpty_equalizer_one_iff] at key
  rw [yOneι_base]
  refine Iff.trans ?_
    (key.trans (EllipticCurveGeom.exists_comp_yOneι_eq_iff_of_isPullback hg h₀ hP N).symm)
  exact exists_congr fun l ↦ by simp only [Over.mk_hom, hk]; rfl

private theorem subobject_mk_yOneι_base :
    Subobject.mk (yOneι B N).base = Subobject.mk (prod.map (𝟙 B) (UniversalTate.yOneι.{u} N)) := by
  obtain ⟨h, hh⟩ :=
    (exists_comp_yOneι_base_eq_iff B N (yOneι B N).base).mp ⟨𝟙 _, Category.id_comp _⟩
  obtain ⟨l, hl⟩ :=
    (exists_comp_yOneι_base_eq_iff B N (prod.map (𝟙 B) (UniversalTate.yOneι N))).mpr
      ⟨prod.snd, by simp⟩
  refine le_antisymm (Subobject.mk_le_mk_of_comm (prod.lift ((yOneι B N).base ≫ prod.fst) h) ?_)
    (Subobject.mk_le_mk_of_comm l hl)
  ext <;> simp [hh]

/-- **`Y₁(N)` over `B` is the base change of `Y₁(N)` over `ℤ`**: the base of `EllObj.yOne B N`,
the subscheme of `B × Spec ℤ[A, B][Δ⁻¹]` on which `(0, 0)` has naive exact order `N`, is the
product of `B` with `UniversalTate.yOne N`. -/
noncomputable def yOneBaseIso : (yOne B N).base ≅ B ⨯ UniversalTate.yOne.{u} N :=
  Subobject.isoOfMkEqMk _ _ (subobject_mk_yOneι_base B N)

/-- Under `yOneBaseIso`, the inclusion of `B × Y₁(N)` into `B × Spec ℤ[A, B][Δ⁻¹]` is the
inclusion of the base of `EllObj.yOne B N`. -/
@[reassoc (attr := simp)]
theorem yOneBaseIso_hom_prodMap :
    (yOneBaseIso B N).hom ≫ prod.map (𝟙 B) (UniversalTate.yOneι N) = (yOneι B N).base :=
  Subobject.ofMkLEMk_comp (subobject_mk_yOneι_base B N).le

/-- Under `yOneBaseIso`, the inclusion of the base of `EllObj.yOne B N` into
`B × Spec ℤ[A, B][Δ⁻¹]` is the inclusion of `B × Y₁(N)`. -/
@[reassoc (attr := simp)]
theorem yOneBaseIso_inv_yOneι_base :
    (yOneBaseIso B N).inv ≫ (yOneι B N).base = prod.map (𝟙 B) (UniversalTate.yOneι N) :=
  Subobject.ofMkLEMk_comp (subobject_mk_yOneι_base B N).ge

/-- Under `yOneBaseIso`, the first projection of `B × Y₁(N)` is the structure morphism of
`EllObj.yOne B N`. -/
@[reassoc (attr := simp)]
theorem yOneBaseIso_hom_fst : (yOneBaseIso B N).hom ≫ prod.fst = (yOne B N).structureMap := by
  rw [yOne_structureMap, ← yOneBaseIso_hom_prodMap, Category.assoc, prod.map_fst, Category.comp_id]

end EllObj

namespace UniversalTate

variable {N : ℕ}

/-- **`Y₁(N)` is empty for `0 < N < 4`**: on the universal Tate normal form, `(0, 0)`,
`2 • (0, 0)` and `3 • (0, 0)` miss the zero section at every point of the base. -/
theorem isEmpty_yOne (hN : N ≠ 0) (h4 : N < 4) : IsEmpty (yOne.{u} N) := by
  have h1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
  refine ⟨fun z ↦ ?_⟩
  -- at the image of `z`, `N • (0, 0)` meets the zero section
  have h := congrArg (· z) ((exists_comp_yOneι_eq_iff (yOneι N) N).mp ⟨𝟙 _, Category.id_comp _⟩).1
  simp only [Scheme.Hom.comp_apply] at h
  rw [pointHom_pow_left_apply_eq_zero_iff] at h
  interval_cases N <;> simp only [Nat.cast_one, Nat.cast_ofNat] at h
  · rw [projModelMulBy_one, Category.comp_id] at h
    exact WeierstrassCurve.UniversalTate.point_ne_projModelZero _ h
  · exact WeierstrassCurve.UniversalTate.point_projModelMulBy_two_ne_projModelZero _ h
  · exact WeierstrassCurve.UniversalTate.point_projModelMulBy_three_ne_projModelZero _ h

variable {B : Scheme.{u}}

/-- **`Y₁(N)` is a smooth curve where `N` is invertible.** The base change `B × Y₁(N) ⟶ B` of
`Y₁(N)` over `ℤ` to a scheme `B` on which `N` is invertible is smooth of relative dimension one.
For `N ≥ 4` it is the base of the fine moduli scheme `EllObj.yOne B N`, and for `N < 4` it is
empty. -/
theorem smoothOfRelativeDimension_one_prod_fst_yOne (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    SmoothOfRelativeDimension 1 (prod.fst : B ⨯ yOne.{u} N ⟶ B) := by
  by_cases h4 : 4 ≤ N
  · have : NeZero N := ⟨by omega⟩
    have := EllObj.smoothOfRelativeDimension_one_yOne_structureMap B N hN h4
    rw [← EllObj.yOneBaseIso_hom_fst] at this
    exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension 1) _ _).mp this
  · -- `B × Y₁(N)` is empty: a point lies over a point of `B`, where `N ≠ 0`, and `N < 4`
    refine ⟨fun x ↦ ?_⟩
    have hN0 : N ≠ 0 := by
      obtain ⟨b⟩ : Nonempty B := ⟨(prod.fst : B ⨯ yOne.{u} N ⟶ B) x⟩
      rintro rfl
      exact hN b Nat.cast_zero
    exact (isEmpty_yOne hN0 (by omega)).elim ((prod.snd : B ⨯ yOne.{u} N ⟶ _) x)

/-- **`Y₁(N)` is smooth of relative dimension one over `ℤ[1/N]`**: its base change
`Spec ℤ[1/N] × Y₁(N) ⟶ Spec ℤ[1/N]` is smooth of relative dimension one. For `N = 0` the ring
`ℤ[1/0]` is zero, so both schemes are empty. -/
theorem smoothOfRelativeDimension_one_prod_fst_yOne_away :
    SmoothOfRelativeDimension 1
      (prod.fst : Spec (.of (Localization.Away (N : ℤ))) ⨯ yOne.{0} N ⟶ _) := by
  refine smoothOfRelativeDimension_one_prod_fst_yOne fun x ↦ ?_
  -- `N` is a unit of `ℤ[1/N]`, so its value at every point is a unit
  have hN : IsUnit ((N : ℕ) : Localization.Away (N : ℤ)) := by
    exact_mod_cast IsLocalization.Away.algebraMap_isUnit (N : ℤ)
  have hu : IsUnit ((N : ℕ) : Γ(Spec (.of (Localization.Away (N : ℤ))), ⊤)) := by
    rw [← map_natCast (Scheme.ΓSpecIso (.of (Localization.Away (N : ℤ)))).inv.hom]
    exact hN.map _
  rw [← map_natCast ((Spec _).evaluation ⊤ x trivial).hom]
  exact (hu.map _).ne_zero

end UniversalTate

end TauCeti.AlgebraicGeometry
