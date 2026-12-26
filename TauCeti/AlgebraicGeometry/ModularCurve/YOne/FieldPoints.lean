/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TateNormalForm
public import TauCeti.AlgebraicGeometry.ModularCurve.Ell.Weierstrass
public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Geom

/-!
# The points of `Y₁(N)` with values in a field

Let `F` be a field and `N ≥ 1`. The modular curve `Y₁(N)` is cut out of the base
`Spec ℤ[A, B][Δ⁻¹]` of the universal Tate normal form `Y² + AXY + BY = X³ + BX²` by the conditions
that `N • (0, 0)` is the zero section and that no `k • (0, 0)`, `0 < k < N`, meets it
(`TauCeti.AlgebraicGeometry.UniversalTate.yOne`). This file reads these scheme-theoretic conditions
at the `F`-points: a morphism `Spec F ⟶ Y₁(N)` is the same as a pair `(a, b)` of elements of `F` for
which the Tate normal form `Y² + aXY + bY = X³ + bX²` is an elliptic curve on which `(0, 0)` has
exact order `N` (`TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv`). The pair is the image
of `(A, B)` under the ring homomorphism `ℤ[A, B][Δ⁻¹] →+* F` of the composite
`Spec F ⟶ Y₁(N) ⟶ Spec ℤ[A, B][Δ⁻¹]`.

Base changing the universal Tate normal form along `Spec F ⟶ Spec ℤ[A, B][Δ⁻¹]` gives the elliptic
curve over `Spec F` of the Tate normal form with coefficients `(a, b)`, with the point `(0, 0)`.
Over a field, the scheme-theoretic multiple `n • (0, 0)` is the zero section exactly when it
meets it at the one point of `Spec F`, and exactly when `n • (0, 0) = 0` in the group of points of
the Weierstrass curve (`WeierstrassCurve.toEllipticCurveGeomPointsMulEquiv`).

Together with the classification of pointed curves by their Tate normal forms
(`TauCeti.PointedWeierstrassCurve.exactOrderQuotientEquivTateNormalForm`), this identifies, for
`N ≥ 4`, the `F`-points of `Y₁(N)` with the isomorphism classes of elliptic curves over `F` with a
point of exact order `N`. Under this identification, the point classifying `(W, P)`, for the
object `EllObj.yOne` that represents the moduli problem over `F` when `N ≥ 4`, is the pair of
coefficients of the Tate normal form of `(W, P)`.

## Main definitions

* `TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv F N`: for `N ≥ 1`, the bijection from
  the morphisms `Spec F ⟶ Y₁(N)` to the pairs `(a, b)` whose Tate normal form is elliptic with
  `(0, 0)` of exact order `N`.

## Main results

* `TauCeti.AlgebraicGeometry.UniversalTate.exists_comp_yOneι_eq_SpecMap_iff_isOfNaiveExactOrder`:
  over any commutative ring `R`, a morphism `Spec R ⟶ Spec ℤ[A, B][Δ⁻¹]` factors through `Y₁(N)`
  exactly when `(0, 0)` has naive exact order `N` on the corresponding Tate normal form.
* `TauCeti.AlgebraicGeometry.UniversalTate.exists_comp_yOneι_eq_SpecMap_iff`: a morphism
  `Spec F ⟶ Spec ℤ[A, B][Δ⁻¹]` factors through `Y₁(N)` exactly when the images of `A` and `B` are
  the coefficients of an elliptic Tate normal form on which `(0, 0)` has exact order `N`.
* `TauCeti.AlgebraicGeometry.UniversalTate.coe_yOnePointsEquiv_apply`,
  `TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv_symm_comp_yOneι`: the bijection reads off
  the images of `A` and `B`, and the inverse of `(a, b)` lies over the classifying homomorphism
  `A ↦ a`, `B ↦ b`.
* `TauCeti.AlgebraicGeometry.UniversalTate.coe_yOnePointsEquiv_base_comp_yOneBaseIso_hom_snd`: the
  point classifying an elliptic curve with a marked point has as coordinates the coefficients of
  its Tate normal form.

## References

* D. S. Kubert, *Universal bounds on the torsion of elliptic curves*, Proc. London Math. Soc. (3)
  33 (1976), 193–237.
* D. Loeffler, *Modular curves*, lecture notes, §3.3.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory MonObj TauCeti.AlgebraicGeometry
  WeierstrassCurve WeierstrassCurve.UniversalTate

namespace TauCeti.AlgebraicGeometry.UniversalTate

/-- **Points of `Y₁(N)` over an affine base.** Let `φ : ℤ[A, B][Δ⁻¹] →+* R` be a homomorphism to a
commutative ring `R` and `W` the Tate normal form over `R` with coefficients `φ(A)` and `φ(B)`. The
morphism `Spec φ` factors through `Y₁(N)` exactly when the point `(0, 0)` of `W` has naive exact
order `N`. -/
theorem exists_comp_yOneι_eq_SpecMap_iff_isOfNaiveExactOrder {R : Type u} [CommRing R]
    {φ : ULift.{u} UniversalTate.Ring →+* R} {W : WeierstrassCurve R} [W.IsElliptic]
    (hW : curveULift.map φ = W) (h : W.toAffine.Equation 0 0) (N : ℕ) [NeZero N] :
    (∃ f : Spec (.of R) ⟶ yOne.{u} N, f ≫ yOneι N = Spec.map (CommRingCat.ofHom φ)) ↔
      W.toEllipticCurveGeom.IsOfNaiveExactOrder (W.affineSection h) N := by
  subst hW
  have hP := EllipticCurveGeom.pointsPullback_left_comp
    (isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange curveULift φ)
    (zero_toEllipticCurveGeomIso_hom_projModelBaseChange curveULift φ) pointHom
  have hs : (curveULift.map φ).affineSection (equation_curveULift_zero.map φ) =
      (curveULift.map φ).affineSection h := (affineSection_inj _).mpr (by simp)
  rw [pointHom_def, pointsPullback_affineSection, ← pointHom_def, hs] at hP
  rw [EllipticCurveGeom.exists_comp_yOneι_eq_iff_of_isPullback
    (isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange curveULift φ)
    (zero_toEllipticCurveGeomIso_hom_projModelBaseChange curveULift φ) hP N,
    EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt]
  simp only [EllipticCurveGeom.isEmpty_equalizer_one_iff]

variable {F : Type u} [Field F] [DecidableEq F]

-- Read exact order on the pulled-back universal section through the existing naive-order API.
private theorem exists_comp_yOneι_eq_SpecMap_iff_addOrderOf
    (φ : ULift.{u} UniversalTate.Ring →+* F) {W : WeierstrassCurve F} (hW : curveULift.map φ = W)
    (h : W.toAffine.Nonsingular 0 0) (N : ℕ) [NeZero N] :
    (∃ f : Spec (.of F) ⟶ yOne.{u} N, f ≫ yOneι N = Spec.map (CommRingCat.ofHom φ)) ↔
      addOrderOf (Affine.Point.some 0 0 h) = N := by
  subst hW
  rw [exists_comp_yOneι_eq_SpecMap_iff_isOfNaiveExactOrder rfl h.1 N,
    EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq,
    ← (curveULift.map φ).toEllipticCurveGeomPointsMulEquiv.orderOf_eq,
    toEllipticCurveGeomPointsMulEquiv_affineSection, orderOf_ofAdd_eq_addOrderOf]

/-- **The `F`-points of `Y₁(N)`.** For a field `F` and `N ≥ 1`, the morphism
`Spec φ : Spec F ⟶ Spec ℤ[A, B][Δ⁻¹]` of a ring homomorphism `φ` factors through `Y₁(N)` exactly
when the images `a = φ(A)` and `b = φ(B)` are the coefficients of a Tate normal form
`Y² + aXY + bY = X³ + bX²` which is elliptic and on which `(0, 0)` has exact order `N`. -/
theorem exists_comp_yOneι_eq_SpecMap_iff (φ : ULift.{u} UniversalTate.Ring →+* F) (N : ℕ)
    [NeZero N] :
    (∃ f : Spec (.of F) ⟶ yOne.{u} N, f ≫ yOneι N = Spec.map (CommRingCat.ofHom φ)) ↔
      (φ curveULift.a₁, φ curveULift.a₃) ∈
        PointedWeierstrassCurve.tateNormalFormExactOrder F N := by
  have hb : φ curveULift.a₃ ≠ 0 := (isUnit_of_isUnit_tateNormalForm_Δ (a := φ curveULift.a₁)
    (by simpa using (curveULift.map φ).isUnit_Δ)).ne_zero
  have hW : (WeierstrassCurve.tateNormalForm (φ curveULift.a₁) (φ curveULift.a₃)).IsElliptic := by
    rw [← map_curveULift]
    infer_instance
  rw [exists_comp_yOneι_eq_SpecMap_iff_addOrderOf φ (map_curveULift φ)
    (nonsingular_tateNormalForm_zero (φ curveULift.a₁) hb) N]
  simp only [PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff,
    PointedWeierstrassCurve.tateNormalForm_def, PointedWeierstrassCurve.mem_exactOrder_iff]
  constructor
  · intro hn
    exact ⟨hb, hW, hn⟩
  · rintro ⟨_, _, hn⟩
    exact hn

variable {N : ℕ} [NeZero N]

-- The coefficients `(a, b)` of an `F`-point `f` of `Y₁(N)`: the images of `A` and `B` under the
-- ring homomorphism of `f ≫ yOneι N`.
private noncomputable def yOnePointsFun (f : Spec (.of F) ⟶ yOne.{u} N) :
    PointedWeierstrassCurve.tateNormalFormExactOrder F N :=
  ⟨((Spec.preimage (f ≫ yOneι N)).hom curveULift.a₁,
      (Spec.preimage (f ≫ yOneι N)).hom curveULift.a₃),
    (exists_comp_yOneι_eq_SpecMap_iff _ N).mp ⟨f, by simp⟩⟩

-- Equal coefficients give equal ring homomorphisms, and `yOneι N` is a monomorphism.
private theorem yOnePointsFun_injective :
    Function.Injective (yOnePointsFun (F := F) (N := N)) := by
  intro f f' h
  simp only [yOnePointsFun, Subtype.mk.injEq, Prod.mk.injEq] at h
  have := ringHom_ext_uLift h.1 h.2
  rwa [← CommRingCat.hom_ext_iff, Spec.preimage_inj, cancel_mono] at this

-- Retain the classifying factorization when choosing the inverse point.
private theorem exists_yOnePointsFun_preimage
    (p : PointedWeierstrassCurve.tateNormalFormExactOrder F N) :
    ∃ f : Spec (.of F) ⟶ yOne.{u} N, f ≫ yOneι N =
      Spec.map (CommRingCat.ofHom (liftULift
        (PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder p.property))) := by
  apply (exists_comp_yOneι_eq_SpecMap_iff _ N).mpr
  simp

-- The chosen factorization has the prescribed coefficients.
private theorem yOnePointsFun_choose_preimage
    (p : PointedWeierstrassCurve.tateNormalFormExactOrder F N) :
    yOnePointsFun (exists_yOnePointsFun_preimage p).choose = p := by
  apply Subtype.ext
  simp [yOnePointsFun, (exists_yOnePointsFun_preimage p).choose_spec]

variable (F N) in
/-- **The `F`-points of `Y₁(N)` are the Tate normal forms of level `N`.** For a field `F` and
`N ≥ 1`, a morphism `Spec F ⟶ Y₁(N)` is the same as a pair `(a, b)` for which the Tate normal form
`Y² + aXY + bY = X³ + bX²` is elliptic and `(0, 0)` has exact order `N`. The pair is the image of
`(A, B)` under the ring homomorphism of `Spec F ⟶ Y₁(N) ⟶ Spec ℤ[A, B][Δ⁻¹]`
(`coe_yOnePointsEquiv_apply`). -/
noncomputable def yOnePointsEquiv :
    (Spec (.of F) ⟶ yOne.{u} N) ≃ PointedWeierstrassCurve.tateNormalFormExactOrder F N :=
  { toFun := yOnePointsFun
    invFun := fun p ↦ (exists_yOnePointsFun_preimage p).choose
    left_inv := fun _ ↦ yOnePointsFun_injective (yOnePointsFun_choose_preimage _)
    right_inv := yOnePointsFun_choose_preimage }

/-- The pair `(a, b)` of an `F`-point `f` of `Y₁(N)` is the image of `(A, B)` under the ring
homomorphism `ℤ[A, B][Δ⁻¹] →+* F` of `f ≫ yOneι N : Spec F ⟶ Spec ℤ[A, B][Δ⁻¹]`. -/
@[simp]
theorem coe_yOnePointsEquiv_apply (f : Spec (.of F) ⟶ yOne.{u} N) :
    (yOnePointsEquiv F N f : F × F) = ((Spec.preimage (f ≫ yOneι N)).hom curveULift.a₁,
      (Spec.preimage (f ≫ yOneι N)).hom curveULift.a₃) :=
  (rfl)

/-- The `F`-point of `Y₁(N)` with coefficients `(a, b)` lies over the point of
`Spec ℤ[A, B][Δ⁻¹]` of the classifying homomorphism `A ↦ a`, `B ↦ b`. -/
theorem yOnePointsEquiv_symm_comp_yOneι
    (p : PointedWeierstrassCurve.tateNormalFormExactOrder F N) :
    (yOnePointsEquiv F N).symm p ≫ yOneι N = Spec.map (CommRingCat.ofHom (liftULift
      (PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder p.property))) :=
  (exists_yOnePointsFun_preimage p).choose_spec

/-! ### The coordinates of a classified point -/

omit [DecidableEq F] in
-- An arrow from an elliptic curve to the universal Tate normal form along which `(0, 0)` pulls back
-- to `(x, y)` lies over the classifying homomorphism of the Tate normal form of the pointed curve.
private theorem base_comp_snd_eq_of_smul_eq {W V : WeierstrassCurve F} [W.IsElliptic] {x y : F}
    {h : W.toAffine.Nonsingular x y} {φ : ULift.{u} UniversalTate.Ring →+* F}
    (hV : curveULift.map φ = V) {h' : V.toAffine.Nonsingular 0 0} {C : VariableChange F}
    (hC : C • (⟨W, .some x y h⟩ : PointedWeierstrassCurve F) = ⟨V, .some 0 0 h'⟩)
    {k : W.toEllObj ⟶ EllObj.universalTate (Spec (.of F))}
    (hk : EllipticCurveGeom.pointsPullback k.isPullback k.zero_total
      (EllObj.universalTatePoint (Spec (.of F))) = W.affineSection h.1)
    (hT : W.toEllipticCurveGeom.IsTatePoint (W.affineSection h.1)) :
    k.base ≫ prod.snd = Spec.map (CommRingCat.ofHom φ) := by
  subst hV
  rw [PointedWeierstrassCurve.smul_mk_some_eq_mk_some_iff] at hC
  obtain ⟨hCW, hx, hy⟩ := hC
  -- one classifying pair of `(W, (x, y))` is given by `k`
  obtain ⟨hg, h₀⟩ := (EllObj.homProdCurveEquiv _ k).property
  rw [EllObj.universalTatePoint_def, EllObj.pointsPullback_prodCurvePoint_eq_iff] at hk
  -- the other is the change of variables to the Tate normal form, followed by base change
  let e := toEllipticCurveGeomVariableChangeIso hCW
  have he : IsPullback e.inv W.toEllipticCurveGeom.structureMap
      (curveULift.map φ).toEllipticCurveGeom.structureMap (𝟙 _) :=
    .of_horiz_isIso ⟨by simp [e, Iso.inv_comp_eq]⟩
  have he₀ : W.toEllipticCurveGeom.zero ≫ e.inv = (curveULift.map φ).toEllipticCurveGeom.zero := by
    rw [Iso.comp_inv_eq, zero_toEllipticCurveGeomVariableChangeIso_hom]
  have hP : (W.affineSection h.1).left ≫ e.inv = ((curveULift.map φ).affineSection h'.1).left := by
    rw [Iso.comp_inv_eq, affineSection_left_toEllipticCurveGeomVariableChangeIso_hom]
    congr 1
    simp [← hx, ← hy]
  have hP' := EllipticCurveGeom.pointsPullback_left_comp
    (curveULift.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange φ)
    (curveULift.zero_toEllipticCurveGeomIso_hom_projModelBaseChange φ) pointHom
  have hP₀ : (curveULift.map φ).affineSection (equation_curveULift_zero.map φ) =
      (curveULift.map φ).affineSection h'.1 := by simp
  rw [pointHom_def, pointsPullback_affineSection, hP₀] at hP'
  obtain ⟨h₁, h₂, h₃⟩ := EllipticCurveGeom.isTatePoint_iff.mp hT
  have := (W.toEllipticCurveGeom.existsUnique_tateNormalForm_curveGeom
    (EllipticCurveGeom.left_comp_structureMap _) h₁ h₂ h₃).unique ⟨hg, h₀, hk⟩
      (y₂ := (_, e.inv ≫ _)) ⟨he.paste_horiz
        (curveULift.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange φ), by
          simp [reassoc_of% he₀], by rw [reassoc_of% hP, hP', pointHom_def, Category.id_comp]⟩
  rw [← EllObj.homProdCurveEquiv_apply_fst]
  exact (congrArg Prod.fst this).trans (Category.id_comp _)

open EllipticCurveGeom in
/-- **The coordinates of the point of `Y₁(N)` classifying a pointed curve.** Let `W` be an elliptic
curve over a field `F` with a point `P`, and `f` an arrow to `EllObj.yOne (Spec F) N`, the universal
Tate normal form over `Y₁(N)`, along which the point `(0, 0)` pulls back to `P`. Then the `F`-point
of `Y₁(N)` underlying `f` has as coordinates the coefficients of the Tate normal form of `(W, P)`.
For `N ≥ 4` and `P` of exact order `N` there is exactly one such arrow
(`EllObj.existsUnique_hom_yOne`). -/
theorem coe_yOnePointsEquiv_base_comp_yOneBaseIso_hom_snd {W : WeierstrassCurve F}
    [W.IsElliptic] {P : W.toAffine.Point} (f : W.toEllObj ⟶ EllObj.yOne (Spec (.of F)) N)
    (hf : pointsPullback (f ≫ EllObj.yOneι _ N).isPullback (f ≫ EllObj.yOneι _ N).zero_total
      (EllObj.universalTatePoint _) = W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd P)) :
    (yOnePointsEquiv F N (f.base ≫ (EllObj.yOneBaseIso _ N).hom ≫ prod.snd) : F × F) =
      (⟨W, P⟩ : PointedWeierstrassCurve F).tateNormalFormCoeffs := by
  -- `P` is a pull-back of `(0, 0)`, so none of `P`, `2P` and `3P` is zero
  have hT : W.toEllipticCurveGeom.IsTatePoint
      (W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd P)) := by
    rw [← hf, EllObj.universalTatePoint_def, EllObj.prodCurvePoint_def]
    exact (isTatePoint_pointHom.pointsPullback _ _).pointsPullback _ _
  have hn (n : ℕ) (h : ∀ s, ((W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd P)).left ≫
      (W.toEllipticCurveGeom.mulBy n).left) s ≠ W.toEllipticCurveGeom.zero s) : n • P ≠ 0 := by
    obtain ⟨s⟩ : Nonempty (Spec (.of F)) := inferInstance
    have h1 := (W.comp_mulBy_eq_one_iff _ n).not.mp
      ((eq_one_iff_left_apply_eq_zero _ _ s).not.mpr (by simpa only [Over.comp_left] using h s))
    simpa only [MulEquiv.apply_symm_apply, toAdd_ofAdd, natCast_zsmul] using h1
  obtain ⟨-, h₂, h₃⟩ := isTatePoint_iff.mp hT
  obtain ⟨hb, C, hC⟩ := PointedWeierstrassCurve.exists_smul_eq_tateNormalForm ⟨W, P⟩
    (hn 2 h₂) (hn 3 h₃)
  obtain _ | ⟨x, y, h⟩ := P
  · exact absurd (nsmul_zero 2) (hn 2 h₂)
  rw [PointedWeierstrassCurve.tateNormalForm_def] at hC
  have hΔ := (C • W).isUnit_Δ
  rw [((PointedWeierstrassCurve.smul_mk_some_eq_mk_some_iff _ h _).mp hC).left] at hΔ
  rw [← toEllipticCurveGeomPointsMulEquiv_affineSection, MulEquiv.symm_apply_apply] at hf hT
  have hφ : (f.base ≫ (EllObj.yOneBaseIso _ N).hom ≫ prod.snd) ≫ yOneι N =
      Spec.map (CommRingCat.ofHom (liftULift hΔ)) := by
    rw [← base_comp_snd_eq_of_smul_eq (map_liftULift hΔ) hC hf hT, EllObj.comp_base,
      ← EllObj.yOneBaseIso_hom_prodMap]
    simp only [Category.assoc, prod.map_snd]
  rw [coe_yOnePointsEquiv_apply, hφ]
  simp

end TauCeti.AlgebraicGeometry.UniversalTate
