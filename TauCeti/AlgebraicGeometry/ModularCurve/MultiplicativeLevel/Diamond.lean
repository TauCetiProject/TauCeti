/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.WeakArithmeticForm
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Pointed.Units
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Weierstrass.Level

/-!
# Diamonds on weak arithmetic modular forms

The diamond operator of a unit `d` modulo `N` evaluates a rule on the marking `α ∘ [d]`.
This is the action of `TauCeti.AlgebraicGeometry.ModuliProblem.multiplicativeLevelDiamondHom`
on the marking of a Weierstrass equation (`MuMarkedWeierstrassCurve.level_units_smul`). It
commutes with changes of variables and base change, so acts on weak arithmetic forms over any
commutative ring. Over a field with a primitive root,
`MuMarkedWeierstrassCurve.ofPoint_units_smul` identifies it with multiplication of the marked
point by `d`. This fixes the convention for comparison with analytic diamonds. Another
primitive root gives the same markings up to a diamond
(`MuMarkedWeierstrassCurve.exists_ofPoint_eq_ofPoint_units_smul`).

The diamond of `-1` is the change of variables `[-1]` of the curve
(`MuMarkedWeierstrassCurve.negVariableChange_smul`). So it acts on forms of weight `k` by
`(-1) ^ k`, and there are no forms of odd weight at the levels `1` and `2` if `2` is invertible
(`IsWeakArithmeticForm.eq_zero_of_odd`).

See Katz and Mazur, *Arithmetic Moduli of Elliptic Curves*, Chapter 4.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry WeierstrassCurve
open scoped MonObj
open TauCeti.AlgebraicGeometry TauCeti.GroupScheme

universe u

namespace TauCeti
namespace MuMarkedWeierstrassCurve

variable {A B : Type u} [CommRing A] [CommRing B] {N : ℕ} [NeZero N]

/-- A unit acts by precomposing the marking with its power map on `μ_N`. -/
noncomputable instance instSMulUnits : SMul (ZMod N)ˣ (MuMarkedWeierstrassCurve A N) where
  smul d X := ⟨X.curve, (muPow (Spec (.of A)) N d).hom.hom ≫ X.marking⟩

variable (d : (ZMod N)ˣ) (X : MuMarkedWeierstrassCurve A N)

/-- The diamond action on an equation with a multiplicative marking. -/
theorem units_smul_def :
    d • X = ⟨X.curve, (muPow (Spec (.of A)) N d).hom.hom ≫ X.marking⟩ := (rfl)

@[simp]
theorem units_smul_curve : (d • X).curve = X.curve := (rfl)

@[simp]
theorem units_smul_marking :
    (d • X).marking = (muPow (Spec (.of A)) N d).hom.hom ≫ X.marking := (rfl)

/-- The diamond action of the units modulo `N` on marked equations. -/
noncomputable instance instMulActionUnits :
    MulAction (ZMod N)ˣ (MuMarkedWeierstrassCurve A N) where
  one_smul X := by simp [units_smul_def]
  mul_smul a b X := by simp [units_smul_def, Units.val_mul, muPow_mul]

/-- Pullback of marked equations commutes with diamonds. -/
theorem pullback_units_smul (W : WeierstrassCurve B) [W.IsElliptic]
    {g : W.toEllipticCurveGeom.carrier ⟶ X.curve.toEllipticCurveGeom.carrier}
    {f : Spec (.of B) ⟶ Spec (.of A)}
    (hg : IsPullback g W.toEllipticCurveGeom.structureMap
      X.curve.toEllipticCurveGeom.structureMap f)
    (h0 : W.toEllipticCurveGeom.zero ≫ g = f ≫ X.curve.toEllipticCurveGeom.zero) :
    (d • X).pullback W hg h0 = d • X.pullback W hg h0 := by
  -- Both pullbacks have curve W, so transport of their markings is the identity.
  refine ext_eqToHom rfl ?_
  exact (Category.comp_id _).trans (EllipticCurveGeom.muHomPullback_muPow N hg h0 X.marking d)

/-- The diamond action commutes with changes of Weierstrass coordinates. -/
instance instSMulCommClassVariableChangeUnits :
    SMulCommClass (VariableChange A) (ZMod N)ˣ (MuMarkedWeierstrassCurve A N) where
  smul_comm C a Y := by
    rw [smul_def, smul_def C Y]
    exact pullback_units_smul a Y _ _ _

/-- Base change preserves the diamond action. -/
@[simp]
theorem map_units_smul (φ : A →+* B) : (d • X).map φ = d • X.map φ := by
  rw [map_def, map_def X]
  exact pullback_units_smul d X _ _ _

section Level

open Opposite TauCeti.AlgebraicGeometry.ModuliProblem

variable {K : Type u} [CommRing K] [Algebra K A]

/-- The diamond operators on level structures and on marked equations agree. -/
@[simp]
theorem ofLevel_multiplicativeLevelDiamondHom_app (W : WeierstrassCurve A) [W.IsElliptic]
    (α : (multiplicativeLevel (Spec (.of K)) N).obj (op (W.toEllObjOver K))) :
    ofLevel W ((multiplicativeLevelDiamondHom d).app _ α) = d • ofLevel W α :=
  -- both sides have the curve `W`, so the transport of markings between them is the identity
  ext_eqToHom rfl ((Category.comp_id _).trans
    (multiplicativeLevelEquiv_multiplicativeLevelDiamondHom_app d _ α))

/-- The level structure of a diamond translate of a marked equation. -/
@[simp]
theorem level_units_smul :
    (d • X).level K = (multiplicativeLevelDiamondHom d).app _ (X.level K) := by
  -- `d • X` and `X` have the same curve, so both sides are level structures on one object
  refine ofLevel_injective X.curve ((ofLevel_level (d • X)).trans ?_)
  rw [ofLevel_multiplicativeLevelDiamondHom_app, ofLevel_level]

end Level

/-- A diamond raises the distinguished section to any integer power representing the unit. -/
theorem units_smul_ofSection
    {ζ : 𝟙_ (Over (Spec (.of A))) ⟶ (mu (Spec (.of A)) N).X} (hζ : IsPrimitiveSection ζ)
    (W : WeierstrassCurve A) [W.IsElliptic]
    (P : 𝟙_ (Over (Spec (.of A))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap)
    (hP : W.toEllipticCurveGeom.IsOfExactOrder P N) {n : ℤ} (hn : (n : ZMod N) = d) :
    d • ofSection hζ W P hP = ofSection hζ W (P ^ n) (hP.zpow (hn.symm ▸ d.isUnit)) := by
  let α : (mu (Spec (.of A)) N).X ⟶ (W.toEllipticCurveGeom.torsion N).X :=
    (ofSection hζ W P hP).marking
  have : IsMonHom α := (ofSection hζ W P hP).isMonHom
  have : IsClosedImmersion α.left := (ofSection hζ W P hP).isClosedImmersion
  refine (mk_eq_ofSection_iff hζ W _ _ ((muPow (Spec (.of A)) N d).hom.hom ≫ α)).mpr ?_
  rw [Category.assoc, ← Category.assoc, comp_muPow_of_intCast_eq _ hn, GrpObj.zpow_comp]
  exact congrArg (· ^ n) (comp_ofSection_marking hζ W P hP)

/-- **The diamond of `-1` is the change of variables `[-1]`.** Negation of the curve carries the
marking `α` to `α ∘ [-1]`. -/
theorem negVariableChange_smul : X.curve.negVariableChange • X = (-1 : (ZMod N)ˣ) • X := by
  obtain ⟨W, α⟩ := X
  -- both sides are pullbacks of `(W, α)` along endomorphisms of `W`
  have hneg : IsPullback W.toEllipticCurveGeom.neg W.toEllipticCurveGeom.structureMap
      W.toEllipticCurveGeom.structureMap (𝟙 _) := by
    rw [← toEllipticCurveGeomVariableChangeIso_negVariableChange_hom]
    exact .of_horiz_isIso ⟨by simp⟩
  have h0 : W.toEllipticCurveGeom.zero ≫ W.toEllipticCurveGeom.neg =
      𝟙 _ ≫ W.toEllipticCurveGeom.zero := by simp
  rw [smul_def]
  refine (pullback_congr _ _ _ hneg h0 W.negVariableChange_smul_self ?_).trans ?_
  · simp [projModelNeg_def]
  refine ext_eqToHom rfl ((Category.comp_id _).trans
    ((EllipticCurveGeom.eq_muHomPullback_iff N hneg h0 α _).mpr ?_).symm)
  -- the points of `W` with values in `μ_N` form a group with inversion `neg`
  have h : (muPow (Spec (.of A)) N (-1)).hom.hom ≫ α ≫ W.toEllipticCurveGeom.torsionι N =
      (α ≫ W.toEllipticCurveGeom.torsionι N)⁻¹ := by
    rw [← Category.id_comp (muPow _ _ _).hom.hom, comp_muPow_of_intCast_eq (n := -1) _ (by simp),
      GrpObj.zpow_comp, Category.id_comp, zpow_neg_one]
  have h' := congrArg (fun x ↦ x⁻¹.left) h
  simpa using h'

/-- With a primitive section fixed, multiplying the marked point by `d` corresponds to
precomposition of the marking by `[d]`. -/
@[simp]
theorem ofPoint_units_smul {F : Type u} [Field F] [DecidableEq F]
    {ζ : 𝟙_ (Over (Spec (.of F))) ⟶ (mu (Spec (.of F)) N).X} (hζ : IsPrimitiveSection ζ)
    (Y : PointedWeierstrassCurve.exactOrder F N) :
    ofPoint hζ (d • Y) = d • ofPoint hζ Y := by
  have hd : (((d : ZMod N).val : ℤ) : ZMod N) = d := by simp
  have he := PointedWeierstrassCurve.val_units_smul_of_intCast_eq d Y hd
  obtain ⟨⟨W, P⟩, hP⟩ := Y
  have := ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hP).1
  -- Project the subtype equality before substituting the new marked point.
  generalize d • (⟨⟨W, P⟩, hP⟩ : PointedWeierstrassCurve.exactOrder F N) = Z at he ⊢
  obtain ⟨Q, hQ⟩ := Z
  dsimp only at he
  subst Q
  rw [ofPoint_mk hζ hP, ofPoint_mk hζ hQ, units_smul_ofSection d hζ W _ _ hd]
  exact ofSection_congr _ rfl (by rw [ofAdd_zsmul, map_zpow])

/-- **Change of the primitive section**: replacing `ζ` by another primitive section `ξ` changes the
marking given by a point as the diamond operator of a unit does, the same unit for all points. -/
theorem exists_ofPoint_eq_ofPoint_units_smul {F : Type u} [Field F] [DecidableEq F]
    {ζ ξ : 𝟙_ (Over (Spec (.of F))) ⟶ (mu (Spec (.of F)) N).X}
    (hζ : IsPrimitiveSection ζ) (hξ : IsPrimitiveSection ξ) :
    ∃ d : (ZMod N)ˣ, ∀ Y : PointedWeierstrassCurve.exactOrder F N,
      ofPoint hξ Y = ofPoint hζ (d • Y) := by
  obtain ⟨j, hj, h⟩ := hξ.exists_eq_pow hζ
  refine ⟨ZMod.unitOfCoprime j hj, fun Y ↦ ?_⟩
  have hd := PointedWeierstrassCurve.val_units_smul_of_intCast_eq (ZMod.unitOfCoprime j hj) Y
    (n := j) (by simp)
  obtain ⟨⟨W, P⟩, hP⟩ := Y
  -- Project the subtype equality before substituting the new marked point.
  generalize ZMod.unitOfCoprime j hj • (⟨⟨W, P⟩, hP⟩ : PointedWeierstrassCurve.exactOrder F N) = Z
    at hd ⊢
  obtain ⟨Z, hZ⟩ := Z
  dsimp only at hd
  subst hd
  exact (ofPoint_eq_of_eq_pow hξ hζ h hP hZ (natCast_zsmul _ _)).symm

end MuMarkedWeierstrassCurve

variable {K : Type u} [CommRing K] {N : ℕ} [NeZero N] {k : ℤ}

/-- Evaluating a weak arithmetic form on the diamond translate of its argument
preserves the weight and base change laws. -/
theorem IsWeakArithmeticForm.units_smul
    {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A}
    (hf : IsWeakArithmeticForm k f) (d : (ZMod N)ˣ) :
    IsWeakArithmeticForm k (fun A X ↦ f A (d • X)) where
  hasWeight A := WeierstrassCurve.hasWeight_iff.mpr fun C X ↦ by
    rw [← smul_comm C d, (hf.hasWeight A).apply_smul]
  apply_map φ X := by rw [← MuMarkedWeierstrassCurve.map_units_smul, hf.apply_map]

variable (K N k) in
/-- The diamond representation on weak arithmetic forms, by precomposition on the marking. -/
noncomputable def weakArithmeticDiamond :
    (ZMod N)ˣ →* Module.End K (weakArithmeticForms K N k) where
  toFun d :=
    { toFun f := ⟨fun A X ↦ f.val A (d • X),
        mem_weakArithmeticForms.mpr ((mem_weakArithmeticForms.mp f.property).units_smul d)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by
    ext f A X
    simp
  map_mul' d e := by
    ext f A X
    simp [mul_comm d e, mul_smul]

/-- The value of a diamond translate at a marked equation. -/
@[simp]
theorem weakArithmeticDiamond_apply (d : (ZMod N)ˣ) (f : weakArithmeticForms K N k)
    (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A N) :
    (weakArithmeticDiamond K N k d f).val A X = f.val A (d • X) := (rfl)

/-- **The diamond of `-1` acts by `(-1) ^ k`** on the values of a weak arithmetic form of
weight `k`. -/
theorem IsWeakArithmeticForm.apply_neg_one_smul
    {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A}
    (hf : IsWeakArithmeticForm k f) (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A N) :
    f A ((-1 : (ZMod N)ˣ) • X) = ↑((-1 : Aˣ) ^ k) * f A X := by
  rw [← MuMarkedWeierstrassCurve.negVariableChange_smul, (hf.hasWeight A).apply_smul,
    negVariableChange_u, zpow_neg, ← inv_zpow, inv_neg_one]

/-- The diamond operator of `-1` on weak arithmetic forms of weight `k` is the scalar
`(-1) ^ k`. -/
@[simp]
theorem weakArithmeticDiamond_neg_one :
    weakArithmeticDiamond K N k (-1) = (((-1 : Kˣ) ^ k : Kˣ) : K) • 1 := by
  ext f A X
  rw [weakArithmeticDiamond_apply, (mem_weakArithmeticForms.mp f.property).apply_neg_one_smul]
  obtain h | h := Int.even_or_odd k <;> simp [h.neg_one_zpow]

/-- **There are no forms of odd weight and level `1` or `2`** over a ring in which `2` is
invertible: the marked curves of these levels have the automorphism `-1`. -/
theorem IsWeakArithmeticForm.eq_zero_of_odd
    {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A}
    (hf : IsWeakArithmeticForm k f) (h2 : IsUnit (2 : K)) (hN : N ∣ 2) (hk : Odd k) : f = 0 := by
  funext A X
  have h1 : (-1 : (ZMod N)ˣ) = 1 :=
    Units.ext (by simpa using ZMod.neg_one_eq_one_iff.mpr ((Nat.dvd_prime Nat.prime_two).mp hN))
  have h := hf.apply_neg_one_smul A X
  rw [h1, one_smul, hk.neg_one_zpow] at h
  have h2' : IsUnit (2 : A) := map_ofNat (algebraMap K A) 2 ▸ h2.map (algebraMap K A)
  refine h2'.mul_left_cancel ?_
  simp only [Units.val_neg, Units.val_one] at h
  rw [Pi.zero_apply, Pi.zero_apply]
  linear_combination h

end TauCeti
