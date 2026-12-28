/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.GeometricJ
public import TauCeti.AlgebraicGeometry.AffineSpace.Line
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Pullback.SpecMap

/-!
# The relative j-line

The classifying morphism to the affine line over a ring records both the structure map and
the geometric j-invariant. It commutes with base change, and with change of the coefficient ring.
The line is the product of the `j`-line over `ℤ` with the spectrum of the ring
(`AffineSpace.affineLineIsoProd`), and the classifying morphism is then the pair of the
`j`-invariant and the structure map.
-/

public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace Polynomial

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

universe u

variable {R : Type u} [CommRing R] {S : Scheme.{u}} (E : EllipticCurveGeom S)
  (s : S ⟶ Spec (.of R))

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
@[reassoc (attr := simp)] theorem toJLine_comp_affineLineToInt :
    E.toJLine s ≫ affineLineToInt R = E.jMap := by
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

/-- The relative j-line over `R` is compatible with change of the coefficient ring: for a family
over an `R'`-scheme and a ring homomorphism `φ : R →+* R'`, the classifying map to `Spec R[X]` is
the one to `Spec R'[X]` followed by `Spec φ[X]`. -/
@[reassoc] theorem toJLine_comp_SpecMap_mapRingHom {R' : Type u} [CommRing R'] (φ : R →+* R')
    (s : S ⟶ Spec (.of R')) :
    E.toJLine s ≫ Spec.map (CommRingCat.ofHom (mapRingHom φ)) =
      E.toJLine (s ≫ Spec.map (CommRingCat.ofHom φ)) := by
  apply Scheme.Hom.ext_toSpecPolynomial
  · -- the structure morphism of the affine line is by definition the spectrum of `C`
    have h : Spec.map (CommRingCat.ofHom (mapRingHom φ)) ≫ Spec.map (CommRingCat.ofHom C) =
        Spec.map (CommRingCat.ofHom C) ≫ Spec.map (CommRingCat.ofHom φ) :=
      SpecMap_polynomial_comp_algebraMap φ
    simp [h]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Spec.map_appTop_ΓSpecIso_inv,
      CommRingCat.ofHom_apply, coe_mapRingHom, map_X, toJLine_appTop, toJLine_appTop, eval₂_X,
      eval₂_X]

/-- If the relative j-map of a family over an `R`-scheme locally of finite type is integral, then it
is finite. -/
theorem isFinite_toJLine_of_isIntegralHom [LocallyOfFiniteType s] [IsIntegralHom (E.toJLine s)] :
    IsFinite (E.toJLine s) := by
  have : LocallyOfFiniteType (E.toJLine s ≫ Spec.map (CommRingCat.ofHom (C : R →+* R[X]))) := by
    rwa [toJLine_comp_SpecMap_C]
  exact (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr
    ⟨inferInstance, locallyOfFiniteType_of_comp _ (Spec.map (CommRingCat.ofHom (C : R →+* R[X])))⟩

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

/-- As a morphism to `Spec ℤ[j] × Spec R`, the classifying morphism of an elliptic curve over an
`R`-scheme is the pair of its `j`-invariant and the structure morphism. -/
@[reassoc (attr := simp)]
theorem toJLine_comp_affineLineIsoProd_hom {S : Scheme.{u}} (E : EllipticCurveGeom S)
    (s : S ⟶ Spec (.of R)) : E.toJLine s ≫ (affineLineIsoProd R).hom = prod.lift E.jMap s := by
  ext1
  · rw [Category.assoc, affineLineIsoProd_hom_fst, prod.lift_fst, toJLine_comp_affineLineToInt]
  · rw [Category.assoc, affineLineIsoProd_hom_snd, prod.lift_snd, toJLine_comp_SpecMap_C]

end Product

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
