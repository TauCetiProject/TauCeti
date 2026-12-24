/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ConstantExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.GroupLaw
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.CategoryTheory.Monoidal.Grp.Translation.BaseChange
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Model

/-!
# A pointed Weierstrass model of a smooth genus-one curve over a perfect field

A rational point provides a degree-one place. Riemann–Roch supplies generators with pole
orders two and three and an elliptic Weierstrass equation. An isomorphism of regular proper
curves gives the global model.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace TauCeti.AlgebraicGeometry

universe u

attribute [local instance high] Scheme.functionFieldBaseAlgebra

/-- A smooth proper geometrically connected curve of genus one with a rational point over a
perfect field has an elliptic Weierstrass model. -/
theorem exists_iso_projModel_of_genus_eq_one (k : Type u) [Field k] [PerfectField k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [GeometricallyConnected (X ↘ Spec (.of k))]
    (hg : X.genus k = 1) (s : Spec (.of k) ⟶ X) (hs : s ≫ (X ↘ Spec (.of k)) = 𝟙 _) :
    ∃ (W : WeierstrassCurve k) (_ : W.IsElliptic) (e : X ≅ W.projModel),
      e.hom.IsOver (Spec (.of k)) := by
  classical
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have : AlgebraicGeometry.IsIntegral X :=
    GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  have := Scheme.IsCurveOver.of_smooth k X
  have := isDiscreteValuationRing_stalk_of_smooth (X := X) k
  let p : CodimensionOnePoint X := ⟨_, Scheme.IsCurveOver.coheight_section_eq_one k hs⟩
  let P := X.toPlace (k := k) (p : X)
  have hP : P.degree = 1 := by
    rw [show P = X.toPlace (k := k) (p : X) from rfl, Scheme.toPlace_degree_eq_residueDegree]
    exact residueDegree_eq_one_of_section hs _
  have hF := Scheme.IsCurveOver.isFunctionField (k := k) (X := X)
  have hgF : genus k X.functionField = 1 := X.genus_eq_genus_functionField_of_smooth.symm.trans hg
  obtain ⟨W, x, y, h⟩ := P.exists_isWeierstrassCoordinates_of_genus_eq_one hF
    (P.isIntegrallyClosedIn_of_degree_eq_one hP) hgF hP
  have : W.IsElliptic := (h.isElliptic_iff_genus_eq_one hF hP).mpr hgF
  let e := W.projModelFunctionFieldBaseAlgEquiv.trans
    (W.toAffine.functionFieldEquivOfAdjoinEqTop h.equation h.transcendental_x
      (h.adjoin_eq_top hF hP))
  exact ⟨W, inferInstance, Scheme.isoOfFunctionFieldAlgEquiv
    (Scheme.IsCurveOver.valuationRing_stalk k X) (Scheme.IsCurveOver.valuationRing_stalk k _) e,
    inferInstance⟩


/-- Adjust a model isomorphism by translation so that it sends a given section to the origin. -/
theorem exists_pointed_iso_projModel_of_iso {R : Type u} [CommRing R] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of R)) (s : Spec (.of R) ⟶ X) (hs : s ≫ π = 𝟙 _)
    (W : WeierstrassCurve R) [W.IsElliptic] (e : X ≅ W.projModel)
    (he : e.hom ≫ W.projModelOver = π) :
    ∃ e' : X ≅ W.projModel, e'.hom ≫ W.projModelOver = π ∧ s ≫ e'.hom = W.projModelZero := by
  let P : 𝟙_ (Over (Spec (.of R))) ⟶ Over.mk W.projModelOver :=
    Over.homMk (s ≫ e.hom) (by simpa [Category.assoc, he] using hs)
  let t := leftTranslation P⁻¹
  refine ⟨e ≪≫ (Over.forget _).mapIso t, ?_, ?_⟩
  · change e.hom ≫ t.hom.left ≫ W.projModelOver = _
    rw [show t.hom.left ≫ W.projModelOver = W.projModelOver from t.hom.w, he]
  · have h : P ≫ t.hom = 1 := by simp [t]
    have hleft := congrArg Over.Hom.left h
    change (s ≫ e.hom) ≫ t.hom.left =
      (1 : 𝟙_ (Over (Spec (.of R))) ⟶ Over.mk W.projModelOver).left at hleft
    rw [Category.assoc] at hleft
    exact hleft.trans (by simp [Hom.one_def])

/-- The rational point on a smooth proper geometrically connected curve of genus one over a
perfect field makes it a pointed elliptic curve. -/
theorem nonempty_pointedWeierstrassAtlas_of_genus_eq_one (k : Type u) [Field k] [PerfectField k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [GeometricallyConnected (X ↘ Spec (.of k))]
    (hg : X.genus k = 1) (s : Spec (.of k) ⟶ X) (hs : s ≫ (X ↘ Spec (.of k)) = 𝟙 _) :
    Nonempty (PointedWeierstrassAtlas (X ↘ Spec (.of k)) s) := by
  obtain ⟨W, _, e, he⟩ := exists_iso_projModel_of_genus_eq_one k X hg s hs
  obtain ⟨e', he', h0⟩ := exists_pointed_iso_projModel_of_iso _ s hs W e he.comp_over
  exact ⟨{
    index := PUnit
    chart _ := {
      base := Spec (.of k)
      baseMap := 𝟙 _
      baseMap_open := inferInstance
      ring := .of k
      baseIso := Iso.refl _
      equation := W
      equation_elliptic := inferInstance
      pullbackCarrier := X
      toTotal := 𝟙 _
      toBase := X ↘ Spec (.of k)
      isPullback := .of_id_fst
      modelIso := e'
      modelIso_over := by simpa using he'
      pulledZero := s
      pulledZero_toBase := hs
      pulledZero_toTotal := by simp
      modelIso_zero := by simpa using h0 }
    covers z := ⟨PUnit.unit, z, rfl⟩ }⟩

end TauCeti.AlgebraicGeometry
