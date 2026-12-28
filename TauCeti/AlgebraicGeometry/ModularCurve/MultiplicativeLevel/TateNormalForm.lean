/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Weierstrass
public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.FieldPoints

/-!
# The Tate normal form of a marked curve

Let `A` be a commutative ring with a primitive section `ζ` of `μ_N`, for instance the section given
by a primitive `N`-th root of unity of a field. A `μ_N`-marked Weierstrass curve `(E, α)` over `A`
is then a curve with a point `α(ζ)` of exact order `N`. An `A`-point `f` of the scheme `Y₁(N)` gives
such a curve, `MuMarkedWeierstrassCurve.ofYOnePoint hζ f`: the Tate normal form
`Y² + aXY + bY = X³ + bX²`, for `(a, b)` the coordinates of `f`, with the marking which carries `ζ`
to `(0, 0)`.

For `N ≥ 4` every marked curve `X` over `A` has a unique Tate normal form. That is, there is exactly
one pair of a change of variables `C` and an `A`-point `f` of `Y₁(N)` with `C • X` the marked curve
of `f` (`MuMarkedWeierstrassCurve.existsUnique_smul_eq_ofYOnePoint`). So the `A`-points of
`Y₁(N)` classify the marked curves over `A` up to changes of variables, and only the identity change
of variables fixes a marked curve. No other condition is imposed on `A`.

Both members of the pair are compatible with base change, so that they can be used to define and to
study rules on marked curves over varying rings.

## Main definitions

* `TauCeti.MuMarkedWeierstrassCurve.ofYOnePoint`: the marked curve of a point of `Y₁(N)`.
* `TauCeti.MuMarkedWeierstrassCurve.toTateNormalForm`: for `N ≥ 4`, the change of variables from a
  marked curve to its Tate normal form.
* `TauCeti.MuMarkedWeierstrassCurve.toYOnePoint`: for `N ≥ 4`, the point of `Y₁(N)` given by a
  marked curve.

## Main results

* `TauCeti.MuMarkedWeierstrassCurve.existsUnique_smul_eq_ofYOnePoint`: existence and uniqueness of
  the Tate normal form.
* `TauCeti.MuMarkedWeierstrassCurve.toYOnePoint_eq_iff`: two marked curves give the same point of
  `Y₁(N)` exactly when a change of variables carries one to the other.
* `TauCeti.MuMarkedWeierstrassCurve.map_ofYOnePoint`,
  `TauCeti.MuMarkedWeierstrassCurve.toTateNormalForm_map` and
  `TauCeti.MuMarkedWeierstrassCurve.toYOnePoint_map`: compatibility with base change.
* `TauCeti.MuMarkedWeierstrassCurve.ofPoint_exactOrderOfTateNormalForm`: over a field, the marked
  curve of a point of `Y₁(N)` is the one given by the pointed curve with the same coordinates.

## References

* D. S. Kubert, *Universal bounds on the torsion of elliptic curves*, Proc. London Math. Soc. (3)
  33 (1976), 193–237.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Chapter 4.
* D. Loeffler, *Modular curves*, lecture notes, §3.3.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry WeierstrassCurve
  WeierstrassCurve.UniversalTate
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.UniversalTate TauCeti.GroupScheme

universe u

namespace TauCeti.MuMarkedWeierstrassCurve

variable {A B : Type u} [CommRing A] [CommRing B] {N : ℕ} [NeZero N]
  {ζ : 𝟙_ (Over (Spec (.of A))) ⟶ (mu (Spec (.of A)) N).X} (hζ : IsPrimitiveSection ζ)

/-! ### The marked curve of a point of `Y₁(N)` -/

/-- **The marked curve of a point of `Y₁(N)`**: for an `A`-point `f` of `Y₁(N)`, the Tate normal
form `Y² + aXY + bY = X³ + bX²` whose coefficients `(a, b)` are the coordinates of `f`, with the
marking which carries `ζ` to the point `(0, 0)` of exact order `N`. -/
noncomputable def ofYOnePoint (f : Spec (.of A) ⟶ yOne.{u} N) : MuMarkedWeierstrassCurve A N :=
  ofSection hζ (curveULift.map (Spec.preimage (f ≫ yOneι N)).hom) (affineSection _ (by simp))
    (((exists_comp_yOneι_eq_SpecMap_iff_isOfNaiveExactOrder rfl _ N).mp
      ⟨f, by simp⟩).isOfExactOrder hζ.natCast_residueField_ne_zero)

/-- If the homomorphism of `f` carries the universal Tate normal form to `W`, then the marked curve
of `f` is `W` with the marking which carries `ζ` to `(0, 0)`. -/
theorem ofYOnePoint_eq_ofSection {W : WeierstrassCurve A} [W.IsElliptic]
    (h : W.toAffine.Equation 0 0) (hP : W.toEllipticCurveGeom.IsOfExactOrder (W.affineSection h) N)
    {f : Spec (.of A) ⟶ yOne.{u} N} {φ : ULift.{u} UniversalTate.Ring →+* A}
    (hf : f ≫ yOneι N = Spec.map (CommRingCat.ofHom φ)) (hW : curveULift.map φ = W) :
    ofYOnePoint hζ f = ofSection hζ W (W.affineSection h) hP := by
  obtain rfl : (Spec.preimage (f ≫ yOneι N)).hom = φ := by
    rw [hf, Spec.preimage_map, CommRingCat.hom_ofHom]
  subst hW
  rw [ofYOnePoint]

-- The marked curve of `f` as a value of `ofSection`, with the point given by affine coordinates.
private theorem exists_ofYOnePoint_eq_ofSection (f : Spec (.of A) ⟶ yOne.{u} N) :
    ∃ (h : (curveULift.map (Spec.preimage (f ≫ yOneι N)).hom).toAffine.Equation 0 0)
      (hP : EllipticCurveGeom.IsOfExactOrder _ (affineSection _ h) N),
        ofYOnePoint hζ f = ofSection hζ _ (affineSection _ h) hP :=
  ⟨_, _, by rw [ofYOnePoint]⟩

/-- Every Tate normal form on which `(0, 0)` has exact order `N`, marked by that point, is the
marked curve of a point of `Y₁(N)`. -/
theorem exists_ofYOnePoint_eq {W : WeierstrassCurve A} [W.IsElliptic] {a b : A}
    (hW : W = tateNormalForm a b) (h : W.toAffine.Equation 0 0)
    (hP : W.toEllipticCurveGeom.IsOfExactOrder (W.affineSection h) N) :
    ∃ f : Spec (.of A) ⟶ yOne.{u} N, ofYOnePoint hζ f = ofSection hζ W (W.affineSection h) hP := by
  have hφ := map_liftULift (hW ▸ W.isUnit_Δ) |>.trans hW.symm
  obtain ⟨f, hf⟩ := (exists_comp_yOneι_eq_SpecMap_iff_isOfNaiveExactOrder hφ h N).mpr
    ((EllipticCurveGeom.isOfExactOrder_iff_isOfNaiveExactOrder
      hζ.natCast_residueField_ne_zero).mp hP)
  exact ⟨f, ofYOnePoint_eq_ofSection hζ h hP hf hφ⟩

/-- The curve underlying the marked curve of `f` is the Tate normal form with coefficients the
coordinates of `f`. -/
@[simp]
theorem ofYOnePoint_curve (f : Spec (.of A) ⟶ yOne.{u} N) : (ofYOnePoint hζ f).curve =
    tateNormalForm ((Spec.preimage (f ≫ yOneι N)).hom curveULift.a₁)
      ((Spec.preimage (f ≫ yOneι N)).hom curveULift.a₃) := by
  rw [ofYOnePoint, ofSection_curve, map_curveULift]

/-- The marking of the marked curve of `f` carries `ζ` to the point `(0, 0)`. -/
@[simp]
theorem comp_ofYOnePoint_marking (f : Spec (.of A) ⟶ yOne.{u} N) :
    ζ ≫ (ofYOnePoint hζ f).marking ≫ (ofYOnePoint hζ f).curve.toEllipticCurveGeom.torsionι N =
      (ofYOnePoint hζ f).curve.affineSection (x := 0) (y := 0) (by simp) := by
  obtain ⟨h, hP, hf⟩ := exists_ofYOnePoint_eq_ofSection hζ f
  have key {X : MuMarkedWeierstrassCurve A N} (hX : X = ofSection hζ _ _ hP)
      (h' : X.curve.toAffine.Equation 0 0) :
      ζ ≫ X.marking ≫ X.curve.toEllipticCurveGeom.torsionι N = X.curve.affineSection h' := by
    subst hX
    exact comp_ofSection_marking hζ _ _ hP
  exact key hf _

/-- The marked curves of `f` for equal primitive sections are equal. -/
theorem ofYOnePoint_congr {ζ' : 𝟙_ (Over (Spec (.of A))) ⟶ (mu (Spec (.of A)) N).X}
    {hζ' : IsPrimitiveSection ζ'} (h : ζ = ζ') (f : Spec (.of A) ⟶ yOne.{u} N) :
    ofYOnePoint hζ f = ofYOnePoint hζ' f := by
  subst h
  rfl

/-- A point of `Y₁(N)` is determined by its marked curve. -/
theorem ofYOnePoint_injective : Function.Injective (ofYOnePoint (N := N) hζ) := by
  intro f f' h
  have hW := congrArg curve h
  rw [ofYOnePoint_curve, ofYOnePoint_curve] at hW
  exact yOne_hom_ext (by simpa using congrArg a₁ hW) (by simpa using congrArg a₃ hW)

/-- Points of `Y₁(N)` with the same marked curve are equal. -/
@[simp]
theorem ofYOnePoint_inj {f f' : Spec (.of A) ⟶ yOne.{u} N} :
    ofYOnePoint hζ f = ofYOnePoint hζ f' ↔ f = f' :=
  (ofYOnePoint_injective hζ).eq_iff

/-- **Base change**: the base change along `φ` of the marked curve of `f` is the marked curve of the
image of `f` in the `B`-points of `Y₁(N)`. -/
@[simp]
theorem map_ofYOnePoint (f : Spec (.of A) ⟶ yOne.{u} N) (φ : A →+* B) :
    (ofYOnePoint hζ f).map φ = ofYOnePoint (hζ.pullback (Spec.map (CommRingCat.ofHom φ)))
      (Spec.map (CommRingCat.ofHom φ) ≫ f) := by
  let ψ := (Spec.preimage (f ≫ yOneι N)).hom
  have h : (curveULift.map ψ).toAffine.Equation 0 0 := by simp
  have hP := (((exists_comp_yOneι_eq_SpecMap_iff_isOfNaiveExactOrder rfl h N).mp
    ⟨f, by simp [ψ]⟩).isOfExactOrder hζ.natCast_residueField_ne_zero).pointsPullback
      (isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange _ φ)
      (zero_toEllipticCurveGeomIso_hom_projModelBaseChange _ φ)
  have hs := (pointsPullback_affineSection _ φ h).trans
    ((affineSection_inj (h' := by simp) _).mpr ⟨map_zero φ, map_zero φ⟩)
  rw [ofYOnePoint, map_ofSection]
  refine (ofSection_congr _ (hP' := hs ▸ hP) rfl hs).trans
    (ofYOnePoint_eq_ofSection _ _ _ (φ := φ.comp ψ) ?_ (curveULift.map_map ψ φ).symm).symm
  rw [Category.assoc, CommRingCat.ofHom_comp, Spec.map_comp]
  simp [ψ]

/-! ### Existence and uniqueness of the Tate normal form -/

-- The Tate normal form of a curve marked by the point `[x : y : 1]`.
private theorem existsUnique_smul_ofSection_eq_ofYOnePoint {W : WeierstrassCurve A} [W.IsElliptic]
    {x y : A} (h : W.toAffine.Equation x y)
    (hP : W.toEllipticCurveGeom.IsOfExactOrder (W.affineSection h) N)
    (hT : W.toEllipticCurveGeom.IsTatePoint (W.affineSection h)) :
    ∃! p : VariableChange A × (Spec (.of A) ⟶ yOne.{u} N),
      p.1 • ofSection hζ W (W.affineSection h) hP = ofYOnePoint hζ p.2 := by
  obtain ⟨hψ₂, hΨ₃⟩ := (isTatePoint_affineSection_iff h).mp hT
  refine existsUnique_of_exists_of_unique ?_ ?_
  · have hC := toTateNormalForm_smul hψ₂ hΨ₃ h
    have h0 : (toTateNormalForm hψ₂ hΨ₃ • W).toAffine.Equation 0 0 :=
      hC ▸ equation_tateNormalForm_zero _ _
    have hP' : (toTateNormalForm hψ₂ hΨ₃ • W).toEllipticCurveGeom.IsOfExactOrder
        (affineSection _ h0) N := by
      rw [← pointsPullback_affineSection_of_smul_eq rfl h h0 (by simp) (by simp)]
      exact hP.pointsPullback _ _
    obtain ⟨f, hf⟩ := exists_ofYOnePoint_eq hζ hC h0 hP'
    exact ⟨(_, f), hf ▸ (smul_ofSection_affineSection_eq_iff hζ rfl h h0 hP hP').mpr (by simp)⟩
  · have key (p : VariableChange A × (Spec (.of A) ⟶ yOne.{u} N))
        (hp : p.1 • ofSection hζ W (W.affineSection h) hP = ofYOnePoint hζ p.2) :
        p.1 = toTateNormalForm hψ₂ hΨ₃ := by
      have hC := congrArg curve hp
      rw [smul_curve, ofSection_curve, ofYOnePoint_curve] at hC
      obtain ⟨h', hP', hf⟩ := exists_ofYOnePoint_eq_ofSection hζ p.2
      have hrt := (smul_ofSection_affineSection_eq_iff hζ (hC.trans (map_curveULift _).symm) h h'
        hP hP').mp (hp.trans hf)
      exact eq_toTateNormalForm hψ₂ hΨ₃ (by simpa using hrt.1) (by simpa using hrt.2) hC
    intro p q hp hq
    have hpq := (key p hp).trans (key q hq).symm
    exact Prod.ext hpq (ofYOnePoint_injective hζ (hp.symm.trans (hpq ▸ hq)))

/-- **The Tate normal form of a marked curve.** Let `A` be a commutative ring with a primitive
section of `μ_N`, for `N ≥ 4`. For every marked curve `X` over `A` there is exactly one pair of a
change of variables `C` over `A` and an `A`-point `f` of `Y₁(N)` such that `C • X` is the marked
curve of `f`. -/
theorem existsUnique_smul_eq_ofYOnePoint (hN : 4 ≤ N) (X : MuMarkedWeierstrassCurve A N) :
    ∃! p : VariableChange A × (Spec (.of A) ⟶ yOne.{u} N), p.1 • X = ofYOnePoint hζ p.2 := by
  obtain ⟨P, hP, hX⟩ := exists_eq_ofSection hζ X
  have hT := ((EllipticCurveGeom.isOfExactOrder_iff_isOfNaiveExactOrder
    hζ.natCast_residueField_ne_zero).mp hP).isTatePoint hN
  obtain ⟨x, y, h, rfl⟩ := X.curve.exists_eq_affineSection
    (EllipticCurveGeom.isTatePoint_iff.mp hT).1
  rw [hX]
  exact existsUnique_smul_ofSection_eq_ofYOnePoint hζ h hP hT

/-! ### The change of variables and the point of `Y₁(N)` -/

section Classifying

variable (hN : 4 ≤ N)

/-- The change of variables from a marked curve to its Tate normal form, for `N ≥ 4`. -/
noncomputable def toTateNormalForm (X : MuMarkedWeierstrassCurve A N) : VariableChange A :=
  (existsUnique_smul_eq_ofYOnePoint hζ hN X).choose.1

/-- The point of `Y₁(N)` given by a marked curve, for `N ≥ 4`: its coordinates are the coefficients
of the Tate normal form. -/
noncomputable def toYOnePoint (X : MuMarkedWeierstrassCurve A N) : Spec (.of A) ⟶ yOne.{u} N :=
  (existsUnique_smul_eq_ofYOnePoint hζ hN X).choose.2

/-- `toTateNormalForm` carries `X` to the marked curve of the point given by `X`. -/
@[simp]
theorem toTateNormalForm_smul (X : MuMarkedWeierstrassCurve A N) :
    X.toTateNormalForm hζ hN • X = ofYOnePoint hζ (X.toYOnePoint hζ hN) :=
  (existsUnique_smul_eq_ofYOnePoint hζ hN X).choose_spec.1

/-- The changes of variables to Tate normal form for equal primitive sections are equal. -/
theorem toTateNormalForm_congr {ζ' : 𝟙_ (Over (Spec (.of A))) ⟶ (mu (Spec (.of A)) N).X}
    {hζ' : IsPrimitiveSection ζ'} (h : ζ = ζ') (X : MuMarkedWeierstrassCurve A N) :
    X.toTateNormalForm hζ hN = X.toTateNormalForm hζ' hN := by
  subst h
  rfl

/-- The points of `Y₁(N)` given by `X` for equal primitive sections are equal. -/
theorem toYOnePoint_congr {ζ' : 𝟙_ (Over (Spec (.of A))) ⟶ (mu (Spec (.of A)) N).X}
    {hζ' : IsPrimitiveSection ζ'} (h : ζ = ζ') (X : MuMarkedWeierstrassCurve A N) :
    X.toYOnePoint hζ hN = X.toYOnePoint hζ' hN := by
  subst h
  rfl

/-- The defining property of `toTateNormalForm` and `toYOnePoint`: they are the only `C` and `f`
such that `C • X` is the marked curve of `f`. -/
theorem smul_eq_ofYOnePoint_iff {X : MuMarkedWeierstrassCurve A N} {C : VariableChange A}
    {f : Spec (.of A) ⟶ yOne.{u} N} : C • X = ofYOnePoint hζ f ↔
      C = X.toTateNormalForm hζ hN ∧ f = X.toYOnePoint hζ hN :=
  ⟨fun h ↦ Prod.ext_iff.mp ((existsUnique_smul_eq_ofYOnePoint hζ hN X).unique (y₁ := (C, f)) h
    (toTateNormalForm_smul hζ hN X)), fun ⟨hC, hf⟩ ↦ by rw [hC, hf, toTateNormalForm_smul]⟩

/-- The marked curve of a point of `Y₁(N)` is in Tate normal form already. -/
@[simp]
theorem toTateNormalForm_ofYOnePoint (f : Spec (.of A) ⟶ yOne.{u} N) :
    (ofYOnePoint hζ f).toTateNormalForm hζ hN = 1 :=
  ((smul_eq_ofYOnePoint_iff hζ hN).mp (one_smul _ _)).1.symm

/-- The marked curve of `f` gives the point `f`. -/
@[simp]
theorem toYOnePoint_ofYOnePoint (f : Spec (.of A) ⟶ yOne.{u} N) :
    (ofYOnePoint hζ f).toYOnePoint hζ hN = f :=
  ((smul_eq_ofYOnePoint_iff hζ hN).mp (one_smul _ _)).2.symm

private theorem mul_inv_smul_smul (C : VariableChange A) (X : MuMarkedWeierstrassCurve A N) :
    (X.toTateNormalForm hζ hN * C⁻¹) • C • X = ofYOnePoint hζ (X.toYOnePoint hζ hN) := by
  rw [mul_smul, inv_smul_smul, toTateNormalForm_smul]

/-- The change of variables to Tate normal form for `C • X` is the one for `X` after `C⁻¹`. -/
@[simp]
theorem toTateNormalForm_variableChange (C : VariableChange A) (X : MuMarkedWeierstrassCurve A N) :
    (C • X).toTateNormalForm hζ hN = X.toTateNormalForm hζ hN * C⁻¹ :=
  ((smul_eq_ofYOnePoint_iff hζ hN).mp (mul_inv_smul_smul hζ hN C X)).1.symm

/-- The point of `Y₁(N)` given by a marked curve does not change under changes of variables. -/
@[simp]
theorem toYOnePoint_variableChange (C : VariableChange A) (X : MuMarkedWeierstrassCurve A N) :
    (C • X).toYOnePoint hζ hN = X.toYOnePoint hζ hN :=
  ((smul_eq_ofYOnePoint_iff hζ hN).mp (mul_inv_smul_smul hζ hN C X)).2.symm

/-- **`Y₁(N)` classifies marked curves**: two marked curves over `A` give the same point of `Y₁(N)`
exactly when a change of variables carries one to the other. -/
theorem toYOnePoint_eq_iff {X Y : MuMarkedWeierstrassCurve A N} :
    X.toYOnePoint hζ hN = Y.toYOnePoint hζ hN ↔ ∃ C : VariableChange A, C • X = Y := by
  refine ⟨fun h ↦ ⟨(Y.toTateNormalForm hζ hN)⁻¹ * X.toTateNormalForm hζ hN, ?_⟩, ?_⟩
  · rw [mul_smul, inv_smul_eq_iff, toTateNormalForm_smul, toTateNormalForm_smul, h]
  · rintro ⟨C, rfl⟩
    exact (toYOnePoint_variableChange hζ hN C X).symm

private theorem map_smul_map (φ : A →+* B) (X : MuMarkedWeierstrassCurve A N) :
    (X.toTateNormalForm hζ hN).map φ • X.map φ =
      ofYOnePoint (hζ.pullback (Spec.map (CommRingCat.ofHom φ)))
        (Spec.map (CommRingCat.ofHom φ) ≫ X.toYOnePoint hζ hN) := by
  rw [← map_variableChange, toTateNormalForm_smul, map_ofYOnePoint]

/-- The change of variables to Tate normal form commutes with base change. -/
@[simp]
theorem toTateNormalForm_map (φ : A →+* B) (X : MuMarkedWeierstrassCurve A N) :
    (X.map φ).toTateNormalForm (hζ.pullback (Spec.map (CommRingCat.ofHom φ))) hN =
      (X.toTateNormalForm hζ hN).map φ :=
  ((smul_eq_ofYOnePoint_iff _ hN).mp (map_smul_map hζ hN φ X)).1.symm

/-- The point of `Y₁(N)` given by a marked curve commutes with base change. -/
@[simp]
theorem toYOnePoint_map (φ : A →+* B) (X : MuMarkedWeierstrassCurve A N) :
    (X.map φ).toYOnePoint (hζ.pullback (Spec.map (CommRingCat.ofHom φ))) hN =
      Spec.map (CommRingCat.ofHom φ) ≫ X.toYOnePoint hζ hN :=
  ((smul_eq_ofYOnePoint_iff _ hN).mp (map_smul_map hζ hN φ X)).2.symm

end Classifying

/-! ### Marked curves over a field -/

section Field

variable {F : Type u} [Field F] [DecidableEq F]
  {ζ : 𝟙_ (Over (Spec (.of F))) ⟶ (mu (Spec (.of F)) N).X} (hζ : IsPrimitiveSection ζ)

/-- **Comparison over a field**: the marked curve given by the Tate normal form with coefficients
`p = (a, b)` and its point `(0, 0)` is the marked curve of the point of `Y₁(N)` with coordinates
`(a, b)`. -/
theorem ofPoint_exactOrderOfTateNormalForm
    (p : PointedWeierstrassCurve.tateNormalFormExactOrder F N) :
    ofPoint hζ (PointedWeierstrassCurve.exactOrderOfTateNormalForm p) =
      ofYOnePoint hζ ((yOnePointsEquiv F N).symm p) := by
  have hW := (WeierstrassCurve.UniversalTate.map_liftULift
    (PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder p.property))
  obtain ⟨hb, hp⟩ := PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff.mp p.property
  have hell := ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hp).1
  simp only [PointedWeierstrassCurve.tateNormalForm_def] at hp hell
  have h0 : (tateNormalForm p.val.1 p.val.2).toAffine.Nonsingular 0 0 :=
    nonsingular_tateNormalForm_zero _ hb
  have hP := ((exists_comp_yOneι_eq_SpecMap_iff_isOfNaiveExactOrder hW h0.1 N).mp
    ⟨_, yOnePointsEquiv_symm_comp_yOneι p⟩).isOfExactOrder hζ.natCast_residueField_ne_zero
  rw [ofYOnePoint_eq_ofSection hζ h0.1 hP (yOnePointsEquiv_symm_comp_yOneι p) hW,
    ofSection_affineSection_eq_ofPoint hζ rfl h0.1 h0 hP hp]
  exact congrArg _ (Subtype.ext (by simp [PointedWeierstrassCurve.tateNormalForm_def]))

end Field

end TauCeti.MuMarkedWeierstrassCurve
