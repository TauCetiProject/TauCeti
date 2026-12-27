/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.GeometricJ
public import TauCeti.AlgebraicGeometry.AffineSpace.Line
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-!
# The relative j-line

The classifying morphism to the affine line over a ring records both the structure map and
the geometric j-invariant. It commutes with base change. The line is the product of the
`j`-line over `ℤ` with the spectrum of the ring (`jLineIsoProd`), and the classifying morphism is
then the pair of the `j`-invariant and the structure map.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Polynomial

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

universe u

variable {R : Type u} [CommRing R] {S : Scheme.{u}} (E : EllipticCurveGeom S)
  (s : S ⟶ Spec (.of R))

variable (R) in
/-- The morphism `Spec R[j] ⟶ Spec ℤ[j]` from the relative `j`-line to the `j`-line over `ℤ`, given
by the coordinate `j`. -/
noncomputable abbrev jLineToInt :
    Spec (.of R[X]) ⟶ Spec (.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ))) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
    ((Int.castRingHom R[X]).comp ((ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ) : ULift ℤ →+* ℤ))
    (fun _ : PUnit.{u + 1} ↦ X)))

/-- The point of the relative affine line with coordinate the j-invariant of the family. -/
noncomputable def toJLine : S ⟶ Spec (.of R[X]) :=
  S.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (eval₂RingHom ((Scheme.ΓSpecIso (.of R)).inv ≫ s.appTop).hom E.j))

/-- Pullback along the classifying map evaluates a polynomial at the j-invariant. -/
@[simp] theorem toJLine_appTop (p : R[X]) :
    (E.toJLine s).appTop ((Scheme.ΓSpecIso (.of R[X])).inv p) =
      p.eval₂ ((Scheme.ΓSpecIso (.of R)).inv ≫ s.appTop).hom E.j := by
  let φ := CommRingCat.ofHom (eval₂RingHom ((Scheme.ΓSpecIso (.of R)).inv ≫ s.appTop).hom E.j)
  have h : (Scheme.ΓSpecIso (.of R[X])).inv ≫ (E.toJLine s).appTop = φ :=
    (Scheme.toSpecΓ_SpecMap_eq_iff.mp rfl).symm
  rw [← CommRingCat.comp_apply, h]
  dsimp only [φ]
  rw [CommRingCat.ofHom_apply, coe_eval₂RingHom]

/-- The classifying morphism lies over the coefficient ring. -/
@[reassoc (attr := simp)] theorem toJLine_comp_SpecMap_C :
    E.toJLine s ≫ Spec.map (CommRingCat.ofHom (C : R →+* R[X])) = s := by
  apply ext_of_isAffine
  apply (cancel_epi (Scheme.ΓSpecIso (.of R)).inv).mp
  rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  apply ConcreteCategory.hom_ext
  intro x
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, CommRingCat.ofHom_apply,
    toJLine_appTop, eval₂_C]

/-- Forgetting the coefficient map gives the absolute j-map. -/
@[reassoc (attr := simp)] theorem toJLine_comp_jLineToInt :
    E.toJLine s ≫ jLineToInt R = E.jMap := by
  apply (AffineSpace.toSpecMvPolyIntEquiv PUnit).injective
  funext i
  rw [jMap_eq, Equiv.apply_symm_apply, AffineSpace.toSpecMvPolyIntEquiv_apply,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Spec.map_appTop_ΓSpecIso_inv,
    CommRingCat.ofHom_apply, MvPolynomial.eval₂Hom_X', toJLine_appTop, eval₂_X]

/-- Over a fixed base map, equality on the relative j-line is equality of j-invariants. -/
theorem toJLine_eq_iff (F : EllipticCurveGeom S) : E.toJLine s = F.toJLine s ↔ E.j = F.j := by
  constructor
  · intro h
    have hx := congrArg (fun f ↦ f.appTop ((Scheme.ΓSpecIso (.of R[X])).inv X)) h
    rwa [toJLine_appTop, toJLine_appTop, eval₂_X, eval₂_X] at hx
  · intro h
    apply Scheme.Hom.ext_toSpecPolynomial (by simp)
    rw [toJLine_appTop, toJLine_appTop, eval₂_X, eval₂_X, h]

/-- The classifying map commutes with base change. -/
@[simp] theorem toJLine_baseChange {S' : Scheme.{u}} (f : S' ⟶ S) :
    (E.baseChange f).toJLine (f ≫ s) = f ≫ E.toJLine s := by
  apply Scheme.Hom.ext_toSpecPolynomial
  · simp
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [toJLine_appTop, toJLine_appTop, eval₂_X, eval₂_X, j_baseChange]

variable {E} {S' : Scheme.{u}} {E' : EllipticCurveGeom S'} {f : S' ⟶ S}
  {g : E'.carrier ⟶ E.carrier}

/-- Compatibility of the relative j-invariant with pullback squares. -/
@[reassoc] theorem comp_toJLine (hg : IsPullback g E'.structureMap E.structureMap f) :
    f ≫ E.toJLine s = E'.toJLine (f ≫ s) := by
  rw [← toJLine_baseChange, toJLine_eq_iff]
  have h := E.isPullback_baseChange f
  exact j_eq_of_unpointed_iso (h.isoIsPullback _ _ hg) (h.isoIsPullback_hom_snd _ _ hg)

variable {K : Type u} [Field K]

/-- Each field-valued point of the relative j-line comes from an elliptic curve over that field,
with structure map given by the point's restriction to the coefficients. -/
theorem exists_toJLine_eq (v : Spec (.of K) ⟶ Spec (.of R[X])) :
    ∃ E : EllipticCurveGeom (Spec (.of K)),
      E.toJLine (v ≫ Spec.map (CommRingCat.ofHom (C : R →+* R[X]))) = v := by
  obtain ⟨F, hF⟩ := j_surjective (v.appTop ((Scheme.ΓSpecIso (.of R[X])).inv X))
  exact ⟨F, Scheme.Hom.ext_toSpecPolynomial (by simp) (by rw [toJLine_appTop, eval₂_X, hF])⟩

/-- Over a separably closed field the fibres of the relative j-map are pointed isomorphism
classes of elliptic curves. -/
theorem toJLine_eq_iff_exists_iso [IsSepClosed K] (b : Spec (.of K) ⟶ Spec (.of R))
    (F G : EllipticCurveGeom (Spec (.of K))) :
    F.toJLine b = G.toJLine b ↔ ∃ e : F.carrier ≅ G.carrier,
      e.hom ≫ G.structureMap = F.structureMap ∧ F.zero ≫ e.hom = G.zero := by
  rw [toJLine_eq_iff, j_eq_iff_exists_iso]

/-! ### The relative `j`-line and the `j`-line over `ℤ` -/

section Product

variable (R : Type u) [CommRing R]

/-- The square of affine lines over `R` and over `ℤ` is cartesian. -/
private theorem isPullback_jLineToInt : IsPullback (jLineToInt R)
    (Spec.map (CommRingCat.ofHom (C : R →+* R[X])))
    (specULiftZIsTerminal.from _) (specULiftZIsTerminal.from _) := by
  let := ((Int.castRingHom R).comp
    ((ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ) : ULift ℤ →+* ℤ)).toAlgebra
  let e := (MvPolynomial.uniqueAlgEquiv (ULift.{u} ℤ) PUnit.{u + 1}).toRingEquiv.toCommRingCatIso
  refine (isPullback_SpecMap_polynomial (ULift.{u} ℤ) R).of_iso (.refl _)
    (Scheme.Spec.mapIso e.op) (.refl _) (.refl _) ?_ (by simp [Polynomial.algebraMap_eq])
    (specULiftZIsTerminal.hom_ext _ _) (specULiftZIsTerminal.hom_ext _ _)
  rw [Iso.refl_hom, Category.id_comp, Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map,
    Quiver.Hom.unop_op, ← Spec.map_comp, jLineToInt]
  refine congrArg Spec.map (CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun n ↦ ?_) fun i ↦ ?_))
  · simp [e, MvPolynomial.uniqueAlgEquiv_apply, RingHom.algebraMap_toAlgebra]
  · simp [e, MvPolynomial.uniqueAlgEquiv_apply]

/-- The relative `j`-line `Spec R[j]` is the product `Spec ℤ[j] × Spec R`. The morphism `toJLine` to
it is the pair of the `j`-invariant and the structure morphism
(`toJLine_comp_jLineIsoProd_hom`). -/
noncomputable def jLineIsoProd :
    Spec (.of R[X]) ≅ Spec (.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ))) ⨯ Spec (.of R) :=
  (isProductOfIsTerminalIsPullback _ _ _ _ specULiftZIsTerminal
    (isPullback_jLineToInt R).isLimit).conePointUniqueUpToIso (limit.isLimit _)

/-- The first projection of `Spec R[j] ≅ Spec ℤ[j] × Spec R` is given by the coordinate `j`. -/
@[reassoc (attr := simp)]
theorem jLineIsoProd_hom_fst : (jLineIsoProd R).hom ≫ prod.fst = jLineToInt R :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ (limit.isLimit _) (Discrete.mk WalkingPair.left)

/-- The isomorphism `Spec R[j] ≅ Spec ℤ[j] × Spec R` lies over `Spec R`. -/
@[reassoc (attr := simp)]
theorem jLineIsoProd_hom_snd :
    (jLineIsoProd R).hom ≫ prod.snd = Spec.map (CommRingCat.ofHom C) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ (limit.isLimit _) (Discrete.mk WalkingPair.right)

/-- The first projection of `Spec ℤ[j] × Spec R`, in terms of the coordinate `j` of `Spec R[j]`. -/
@[reassoc (attr := simp)]
theorem jLineIsoProd_inv_jLineToInt : (jLineIsoProd R).inv ≫ jLineToInt R = prod.fst := by
  rw [Iso.inv_comp_eq, jLineIsoProd_hom_fst]

/-- The isomorphism `Spec ℤ[j] × Spec R ≅ Spec R[j]` lies over `Spec R`. -/
@[reassoc (attr := simp)]
theorem jLineIsoProd_inv_SpecMap_C :
    (jLineIsoProd R).inv ≫ Spec.map (CommRingCat.ofHom C) = prod.snd := by
  rw [Iso.inv_comp_eq, jLineIsoProd_hom_snd]

/-- As a morphism to `Spec ℤ[j] × Spec R`, the classifying morphism of an elliptic curve over an
`R`-scheme is the pair of its `j`-invariant and the structure morphism. -/
@[reassoc (attr := simp)]
theorem toJLine_comp_jLineIsoProd_hom {S : Scheme.{u}} (E : EllipticCurveGeom S)
    (s : S ⟶ Spec (.of R)) : E.toJLine s ≫ (jLineIsoProd R).hom = prod.lift E.jMap s := by
  ext1
  · rw [Category.assoc, jLineIsoProd_hom_fst, prod.lift_fst, toJLine_comp_jLineToInt]
  · rw [Category.assoc, jLineIsoProd_hom_snd, prod.lift_snd, toJLine_comp_SpecMap_C]

/-- Over `ℤ`, the relative `j`-line is the target `Spec ℤ[j]` of `jMap`. -/
noncomputable def jLineIntIso : Spec (.of (ULift.{u} ℤ)[X]) ≅
    Spec (.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ))) :=
  have := (isPullback_jLineToInt (ULift.{u} ℤ)).isIso_fst_of_isIso
    (isIso_of_isTerminal specULiftZIsTerminal specULiftZIsTerminal _)
  asIso (jLineToInt (ULift.{u} ℤ))

/-- The isomorphism `jLineIntIso` is given by the coordinate `j`. -/
@[simp]
theorem jLineIntIso_hom : jLineIntIso.hom = jLineToInt (ULift.{u} ℤ) :=
  (rfl)

/-- Over `ℤ`, the classifying morphism to the relative `j`-line is the `j`-invariant `jMap`. -/
theorem toJLine_comp_jLineIntIso_hom {S : Scheme.{u}} (E : EllipticCurveGeom S)
    (s : S ⟶ Spec (.of (ULift.{u} ℤ))) : E.toJLine s ≫ jLineIntIso.hom = E.jMap := by
  rw [jLineIntIso_hom, toJLine_comp_jLineToInt]

end Product

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
