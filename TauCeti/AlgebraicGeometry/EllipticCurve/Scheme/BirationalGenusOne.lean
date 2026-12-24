/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Birationality
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ConstantExtension
public import TauCeti.AlgebraicGeometry.Curves.Genus.One
import TauCeti.AlgebraicGeometry.Birational.AlgHom
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Model
public import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback.Basic

/-!
# Degree-one maps from a genus-one curve to a Weierstrass cubic

Over a perfect field, a Weierstrass cubic birational to a smooth proper genus-one curve
is elliptic. The given morphism to the cubic is then an isomorphism.
-/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

attribute [local instance high] Scheme.functionFieldBaseAlgebra

variable {k : Type u} [Field k] [PerfectField k] (W : WeierstrassCurve k)
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [GeometricallyIntegral (X ↘ Spec (.of k))]

attribute [local instance] finiteDimensional_cohomology_one_trivial_of_smooth

/-- A morphism of degree one from a smooth proper genus-one curve onto a Weierstrass cubic over
a perfect field identifies the curve with that elliptic cubic. -/
theorem isElliptic_and_isIso_of_degree_one (f : X ⟶ W.projModel) [f.IsOver (Spec (.of k))]
    [IsDominant f] (hg : X.genus k = 1) (hd : f.toRationalMap.topologicalDegree = 1) :
    W.IsElliptic ∧ IsIso f := by
  have hb := (Scheme.RationalMap.topologicalDegree_eq_one_iff_bijective _).mp hd
  rw [Scheme.Hom.functionFieldMap_toRationalMap] at hb
  have hb' : Function.Bijective (f.functionFieldAlgHom k) := by
    have he := funext (f.functionFieldAlgHom_apply k)
    simpa only [he] using hb
  let e := AlgEquiv.ofBijective (f.functionFieldAlgHom k) hb'
  let a := W.projModelFunctionFieldBaseAlgEquiv.symm.trans e
  have hgen := genus_eq_of_ringEquiv (RingEquiv.refl k) a.toRingEquiv a.commutes
  have hgF : genus k X.functionField = 1 := X.genus_eq_genus_functionField_of_smooth.symm.trans hg
  have hcoord := Place.isWeierstrassCoordinates_infinity W
  have hEll : W.IsElliptic := (hcoord.isElliptic_iff_genus_eq_one W.toAffine.isFunctionField
    Place.degree_infinity).mpr (hgen.symm.trans hgF)
  refine ⟨hEll, ?_⟩
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have := Scheme.IsCurveOver.of_smooth k X
  have := isDiscreteValuationRing_stalk_of_smooth (X := X) k
  let i := Scheme.isoOfFunctionFieldAlgEquiv (Scheme.IsCurveOver.valuationRing_stalk k X)
    (Scheme.IsCurveOver.valuationRing_stalk k W.projModel) e
  have hi : i.hom = f := by
    rw [show i.hom = _ from Scheme.isoOfFunctionFieldAlgEquiv_hom ..]
    exact Scheme.homOfFunctionFieldAlgHom_functionFieldAlgHom _ f
  exact hi ▸ i.isIso_hom

end WeierstrassCurve
