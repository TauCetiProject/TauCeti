/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.CurveDifference

import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Displacement
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.PicardScheme
import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints
import TauCeti.AlgebraicGeometry.RationalPoint.AlgClosed
import TauCeti.AlgebraicGeometry.Rigidity.Action

/-!
# Connected algebraic actions on curves: point displacement and triviality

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

In genus at least two over an algebraically closed field, constant displacement forces the
identity. So translation by every rational point of a geometrically integral group scheme
acting on such a curve is the identity
(`TauCeti.AlgebraicGeometry.translation_hom_eq_id_of_two_le_genus`). When the group is
locally of finite type, its rational points determine the action, which is therefore the
second projection `G × X ⟶ X` (`TauCeti.AlgebraicGeometry.smul_eq_snd_of_two_le_genus`).
This is the step of Rosenlicht's finiteness theorem for automorphism groups in genus at
least two showing that the reduced identity component of an algebraic group acting on the
curve, such as that of the stabilizer of a projective model, acts trivially. The elliptic
translations show that the genus bound is needed.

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
theorem lift_smul_comp_curveDifference_eq [HasPicardComponent f 0] {T : Over (Spec (.of k))}
    (g : T ⟶ G) (x y : T ⟶ Over.mk f) :
    lift x (g • x) ≫ curveDifference f = lift y (g • y) ≫ curveDifference f := by
  have : IsProper (Over.mk f).hom := ‹IsProper f›
  have : GeometricallyIntegral (Over.mk f).hom := inferInstanceAs (GeometricallyIntegral f)
  have : IsSeparated (picardComponent f 0).hom := isSeparated_of_grpObj _
  exact lift_smul_comp_eq_of_isProper (curveDifference f) η[picardComponent f 0]
    (by rw [lift_self_comp_curveDifference, Hom.one_def]) g x y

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
    (lift_smul_comp_curveDifference_eq f g x y)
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

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsIntegral X] [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  {G : Over (Spec (.of k))} [GrpObj G] [ModObj G (Over.mk (X ↘ Spec (.of k)))]
  [GeometricallyIntegral G.hom]

/-- **A connected algebraic group acts trivially on a curve of genus at least two**
(Rosenlicht, §2). Over an algebraically closed field, let a geometrically integral group scheme
act on a smooth proper integral curve whose function field has genus at least two. Then
translation by every rational point of the group is the identity of the curve. -/
theorem translation_hom_eq_id_of_two_le_genus (hg : 2 ≤ TauCeti.genus k X.functionField)
    (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    (translation (Over.mk (X ↘ Spec (.of k))) g).hom = 𝟙 _ := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  obtain ⟨z, -, hz⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := X))
  have : LocallyOfFiniteType (Over.mk (X ↘ Spec (.of k))).hom :=
    inferInstanceAs (LocallyOfFiniteType (X ↘ Spec (.of k)))
  let x₀ := RationalPoint.pointOfClosedPoint (A := Over.mk (X ↘ Spec (.of k))) z hz
  -- A connected curve with a rational point is geometrically connected.
  have : GeometricallyConnected (X ↘ Spec (.of k)) :=
    TauCeti.geometricallyConnected_of_section (s := x₀.left) (Over.w x₀)
  refine Iso.hom_eq_id_of_forall_graphDivisorIdealClass_div_eq _ hg x₀ fun x ↦ ?_
  have h := Scheme.Hom.graphDivisorIdealClass_div_smul_eq_of_isSepClosed (X ↘ Spec (.of k))
    (𝟙 _) (toUnit _ ≫ g) x x₀
  rw [comp_translation_hom, comp_translation_hom]
  simpa only [inv_div] using congrArg Inv.inv h

/-- **A connected algebraic group acts trivially on a curve of genus at least two**, as a
morphism of schemes. Over an algebraically closed field, the action morphism `G × X ⟶ X` of a
geometrically integral group scheme locally of finite type on a smooth proper integral curve of
genus at least two is the second projection. The identity holds on points valued in every test
scheme, not only on rational points. -/
theorem smul_eq_snd_of_two_le_genus [LocallyOfFiniteType G.hom]
    (hg : 2 ≤ TauCeti.genus k X.functionField) :
    γ[G, Over.mk (X ↘ Spec (.of k))] = snd G (Over.mk (X ↘ Spec (.of k))) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  -- The product `G ⊗ X` in `Over (Spec k)` is the fibre product over `Spec k` by definition, so
  -- it is reduced and locally of finite type.
  have : IsReduced (G ⊗ Over.mk (X ↘ Spec (.of k))).left :=
    inferInstanceAs (IsReduced (pullback G.hom (X ↘ Spec (.of k))))
  have : LocallyOfFiniteType (G ⊗ Over.mk (X ↘ Spec (.of k))).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst G.hom (X ↘ Spec (.of k)) ≫ G.hom))
  ext1
  refine Scheme.Hom.ext_of_rationalPoints (G ⊗ Over.mk (X ↘ Spec (.of k))).hom fun p hp ↦ ?_
  let q : 𝟙_ (Over (Spec (.of k))) ⟶ G ⊗ Over.mk (X ↘ Spec (.of k)) := Over.homMk p hp
  have h : (q ≫ snd _ _) ≫ (translation _ (q ≫ fst _ _)).hom = q ≫ snd _ _ := by
    rw [translation_hom_eq_id_of_two_le_genus hg, Category.comp_id]
  rw [comp_translation_hom, toUnit_unit, Category.id_comp, ← comp_smul_eq_fst_smul_snd] at h
  simpa only [Over.comp_left, q, Over.homMk_left] using congrArg CommaMorphism.left h

end TauCeti.AlgebraicGeometry
