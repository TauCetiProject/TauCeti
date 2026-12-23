/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.CurveDifference

import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.PicardScheme
import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints
import TauCeti.AlgebraicGeometry.Rigidity.Relative

/-!
# Point displacement under connected algebraic actions on curves

Let a geometrically integral monoid scheme act on a smooth proper geometrically connected
curve over a field. The class of the displacement of a point is independent of that point:
the curve difference satisfies `j(x, g • x) = j(y, g • y)` whenever the degree-zero Picard
component is representable, with no section of the curve required.
This identity holds on points valued in every test scheme, including nonreduced ones.
At field-valued points it is an equality of actual line-bundle classes
`𝒪(Γ_{g • x} - Γ_x)`, rather than just their images in the Picard sheaf; over a separably
closed field no representability hypothesis is needed.

The comparison joins the section-free rigidity lemma to the graph-divisor description
of the Abel map. For a connected algebraic family of automorphisms, it supplies the constant
point-displacement class used to detect the identity in genus at least two. No characteristic
or genus restriction is needed for the displacement identity itself; translations of elliptic
curves satisfy the same identity.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §2, proof of the theorem, p. 4.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj ModObj
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  {G : Over (Spec (.of k))} [MonObj G] [ModObj G (Over.mk f)]
  [GeometricallyIntegral G.hom]

/-- For a geometrically integral monoid acting on a smooth proper geometrically connected
curve, the curve difference between a point and its translate does not depend on the point:
`j(x, g • x) = j(y, g • y)`. The identity holds over every test scheme, whenever the
degree-zero Picard component is representable; no section of `f` is needed. -/
theorem lift_smul_comp_curveDifference [HasPicardComponent f 0] {T : Over (Spec (.of k))}
    (g : T ⟶ G) (x y : T ⟶ Over.mk f) :
    lift x (g • x) ≫ curveDifference f = lift y (g • y) ≫ curveDifference f := by
  have : IsProper (Over.mk f).hom := ‹IsProper f›
  have : GeometricallyIntegral (Over.mk f).hom := inferInstanceAs (GeometricallyIntegral f)
  have : IsSeparated (picardComponent f 0).hom := isSeparated_of_grpObj _
  -- Rigidity makes the displacement class a function of the acting point alone.
  let d : Over.mk f ⊗ G ⟶ picardComponent f 0 :=
    lift (fst (Over.mk f) G) (snd (Over.mk f) G • fst (Over.mk f) G) ≫ curveDifference f
  have key {Z : Over (Spec (.of k))} (a : Z ⟶ Over.mk f) (b : Z ⟶ G) :
      lift a b ≫ d = lift a (b • a) ≫ curveDifference f := by
    simp only [d, ← Category.assoc, comp_lift, comp_smul, lift_fst, lift_snd]
  obtain ⟨h, hh, -⟩ := existsUnique_snd_comp_eq d η[G] η[picardComponent f 0] (by
    simp only [key, ← Hom.one_def, _root_.one_smul, lift_self_comp_curveDifference])
  rw [← key, ← key, ← hh, lift_snd_assoc, lift_snd_assoc]

/-- The line-bundle class of the displacement of a field-valued point under a geometrically
integral monoid action is independent of the point. Here `graphDivisorIdealClass f x` is
`𝒪(-Γ_x)`, so the quotient on the left is `𝒪(Γ_{g • x} - Γ_x)` on the fibre over `ξ`.
The ground field is arbitrary, provided the degree-zero Picard component is representable;
no rational point is needed. -/
theorem graphDivisorIdealClass_div_smul_eq [HasPicardComponent f 0] {K : Type u} [Field K]
    (ξ : Spec (.of K) ⟶ Spec (.of k)) (g : Over.mk ξ ⟶ G)
    (x y : Over.mk ξ ⟶ Over.mk f) :
    graphDivisorIdealClass f x / graphDivisorIdealClass f (g • x) =
      graphDivisorIdealClass f y / graphDivisorIdealClass f (g • y) := by
  have h := congrArg (fun z ↦ Multiplicative.ofAdd
    ((picardComponentRepresentableBy f 0).homEquiv z).val)
    (lift_smul_comp_curveDifference f g x y)
  simp only [picardComponentRepresentableBy_homEquiv_lift_comp_curveDifference_val] at h
  rw [abelMapToPicFppf_app_apply f (g • x), abelMapToPicFppf_app_apply f x,
    abelMapToPicFppf_app_apply f (g • y), abelMapToPicFppf_app_apply f y] at h
  let e := relativePicardFppfSheafObjMulEquivOfSection f ξ (graphSection x) (graphSection_fst x)
  rw [ofAdd_sub, ofAdd_sub] at h
  simp only [← relativePicardFppfSheafObjMulEquivOfSection_symm_apply f ξ (graphSection x)
    (graphSection_fst x)] at h
  rw [← map_div, ← map_div] at h
  simpa only [inv_div_inv] using e.symm.injective h

/-- Over a separably closed ground field, the line-bundle class `𝒪(Γ_{g • x} - Γ_x)` of the
displacement of a field-valued point under a geometrically integral monoid action is
independent of the point, with no Picard representability hypothesis
(`graphDivisorIdealClass_div_smul_eq`). -/
theorem graphDivisorIdealClass_div_smul_eq_of_isSepClosed [IsSepClosed k] {K : Type u}
    [Field K] (ξ : Spec (.of K) ⟶ Spec (.of k)) (g : Over.mk ξ ⟶ G)
    (x y : Over.mk ξ ⟶ Over.mk f) :
    graphDivisorIdealClass f x / graphDivisorIdealClass f (g • x) =
      graphDivisorIdealClass f y / graphDivisorIdealClass f (g • y) := by
  let : X.Over (Spec (.of k)) := ⟨f⟩
  have : IsProper (X ↘ Spec (.of k)) := ‹IsProper f›
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 f›
  have : GeometricallyConnected (X ↘ Spec (.of k)) := ‹GeometricallyConnected f›
  have : HasPicardComponent f 0 := inferInstanceAs (HasPicardComponent (X ↘ Spec (.of k)) 0)
  exact graphDivisorIdealClass_div_smul_eq f ξ g x y

end

end AlgebraicGeometry.Scheme.Hom
