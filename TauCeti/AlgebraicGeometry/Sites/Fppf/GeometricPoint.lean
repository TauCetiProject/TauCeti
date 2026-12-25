/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Fppf.EtaleComparison
public import TauCeti.AlgebraicGeometry.Sites.FppfAlgClosed

/-!
# The inverse images of `π_X` and `a_X` at geometric points

Let `X` be a scheme and `t : Spec Ω ⟶ X` a geometric point. If `Ω` is separably closed, every
étale covering of `Spec Ω` has a section, so the only covering sieve of the `X`-scheme `t` in the
big étale site of `X` is the maximal one
(`AlgebraicGeometry.Scheme.eq_top_of_mem_etaleTopology_over_of_isSepClosed`). Hence
`T ↦ Hom_X(Spec Ω, T)` is a point of the big étale site of `X`
(`CategoryTheory.GrothendieckTopology.Point.ofEqTop`), at which the stalk of a big étale sheaf is
its value on `t`. If `Ω` is algebraically closed, the same holds for the big fppf site of `X`
(`AlgebraicGeometry.Scheme.eq_top_of_mem_fppfTopology_over_of_isAlgClosed`).

Restricted to étale `X`-schemes, both points are Mathlib's point
`AlgebraicGeometry.Scheme.pointSmallEtale t` of the small étale site, whose stalk is the stalk
`F_t` of an étale sheaf `F` at `t`. Since the stalk of an inverse image along a continuous functor
at a point is the stalk at the restricted point
(`CategoryTheory.GrothendieckTopology.Point.sheafPullbackCompSheafFiberIso`), whose specialisation
to sections at `Z` is `CategoryTheory.GrothendieckTopology.Point.sheafPullbackCompEvaluationIso`,
this computes the values of the inverse images of the comparison morphisms
`π_X : (Sch/X)_ét → X_ét` and `a_X : (Sch/X)_fppf → X_ét` of
`TauCeti/AlgebraicGeometry/Sites/Etale/BigComparison.lean` and
`TauCeti/AlgebraicGeometry/Sites/Fppf/EtaleComparison.lean` on geometric points:

* `π_X⁻¹ F (Spec Ω) = F_t` for `Ω` separably closed
  (`AlgebraicGeometry.Scheme.piXPullbackCompEvaluationIso`, in `BigComparison.lean`);
* `a_X⁻¹ F (Spec Ω) = F_t` for `Ω` algebraically closed
  (`AlgebraicGeometry.Scheme.aXPullbackCompEvaluationIso`).

In both cases the image in `F_t` of the restriction to `t` of the section of the inverse image
defined by `s ∈ F(U)` is the germ of `s` at a lift of `t` to `U`. Consequently the canonical
comparison `π_X⁻¹ F ⟶ ε_* a_X⁻¹ F` (`AlgebraicGeometry.Scheme.piXPullbackToAXPullback`), the mate of
the unit of `a_X`, is an isomorphism on sections over every algebraically closed geometric point
(`AlgebraicGeometry.Scheme.isIso_piXPullbackToAXPullback_app`). The comparison is the unit of
fppf sheafification at `π_X⁻¹ F` (`AlgebraicGeometry.Scheme.piXPullbackToAXPullback_eq`), and
Stacks, Lemma 59.100.1, `a_X⁻¹ F (T) = Γ(T_ét, F|_T)`, states that it is an isomorphism on
sections over every `X`-scheme `T`, as `π_X⁻¹ F` is an fppf sheaf; the isomorphism above is its
case `T = Spec Ω`. The general case is `AlgebraicGeometry.Scheme.isIso_piXPullbackToAXPullback`, in
`TauCeti/AlgebraicGeometry/Sites/Fppf/InverseImage.lean`.

## Main declarations

* `AlgebraicGeometry.Scheme.aXPullbackCompEvaluationIso`: sections of `a_X⁻¹ F` over an
  algebraically closed geometric point are the stalk of `F`, with its action on germs
  (`AlgebraicGeometry.Scheme.unit_map_aXPullbackCompEvaluationIso_hom`).
* `AlgebraicGeometry.Scheme.piXPullbackToAXPullback`,
  `AlgebraicGeometry.Scheme.isIso_piXPullbackToAXPullback_app`: the comparison
  `π_X⁻¹ F ⟶ ε_* a_X⁻¹ F` is an isomorphism on sections over algebraically closed geometric
  points. It is natural in `F` (`AlgebraicGeometry.Scheme.piXPullbackToAXPullback_naturality`).

## References

* [Stacks Project, Lemma 59.39.2](https://stacks.math.columbia.edu/tag/09XN).
* [Stacks Project, Section 59.100](https://stacks.math.columbia.edu/tag/0DDK), *Comparing
  fppf and étale topologies*.
-/

public section

universe v' u u'

open CategoryTheory Limits Opposite GrothendieckTopology

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] (A : Type u') [Category.{v'} A]

/-! ### Sections of `a_X⁻¹ F` over a geometric point -/

section AX

variable [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A] [IsAlgClosed Ω]
  (t : Spec (.of Ω) ⟶ X) [(aXPushforward X A).IsRightAdjoint]

/-- **Sections of `a_X⁻¹ F` over a geometric point.** For a geometric point `t : Spec Ω ⟶ X` with
`Ω` algebraically closed, the sections of the big fppf sheaf `a_X⁻¹ F` over the `X`-scheme `t`
are the stalk `F_t`, naturally in the étale sheaf `F`. -/
noncomputable def aXPullbackCompEvaluationIso :
    aXPullback X A ⋙ sheafToPresheaf _ A ⋙
        (CategoryTheory.evaluation (Over X)ᵒᵖ A).obj (op (Over.mk t)) ≅
      (pointSmallEtale t).sheafFiber :=
  Point.sheafPullbackCompEvaluationIso _ (Over.mk t)
    (eq_top_of_mem_fppfTopology_over_of_isAlgClosed Ω t) A (Etale.forget X)
    (Ψ := pointSmallEtale t) (Iso.refl _)

/-- `aXPullbackCompEvaluationIso` sends the restriction to `t` of the section of `a_X⁻¹ F`
defined by `s ∈ F(U)` to the germ of `s` at a lift `y` of `t` to the étale `X`-scheme `U`. -/
@[reassoc]
theorem unit_map_aXPullbackCompEvaluationIso_hom (F : Sheaf (smallEtaleTopology X) A) (U : X.Etale)
    (y : Over.mk t ⟶ (Etale.forget X).obj U) :
    ((aXAdjunction X A).unit.app F).hom.app (op U) ≫
        ((aXPullback X A).obj F).obj.map y.op ≫ (aXPullbackCompEvaluationIso A t).hom.app F =
      (pointSmallEtale t).toPresheafFiber U y F.obj :=
  Point.unit_map_sheafPullbackCompEvaluationIso_hom _ _ _ A _ _ F U y

end AX

/-! ### The comparison from `π_X⁻¹ F` to `a_X⁻¹ F` -/

section Comparison

variable [(piXPushforward X A).IsRightAdjoint] [(aXPushforward X A).IsRightAdjoint]

/-- The comparison `π_X⁻¹ F ⟶ ε_* a_X⁻¹ F` from the inverse image of an étale sheaf on `X` to the
big étale site to its inverse image to the big fppf site, regarded as a big étale sheaf: the mate,
under the adjunction of `π_X`, of the unit `F ⟶ a_{X,*} a_X⁻¹ F` of `a_X`. Stacks, Lemma 59.100.1
asserts that it is an isomorphism. -/
noncomputable def piXPullbackToAXPullback (F : Sheaf (smallEtaleTopology X) A) :
    (piXPullback X A).obj F ⟶ (epsilonFppfEtalePushforward X A).obj ((aXPullback X A).obj F) :=
  ((piXAdjunction X A).homEquiv _ _).symm
    ((aXAdjunction X A).unit.app F ≫ (aXPushforwardIsoComp X A).hom.app _)

/-- `piXPullbackToAXPullback` carries the unit of `π_X` to the unit of `a_X`. -/
@[reassoc]
theorem unit_map_piXPullbackToAXPullback (F : Sheaf (smallEtaleTopology X) A) :
    (piXAdjunction X A).unit.app F ≫ (piXPushforward X A).map (piXPullbackToAXPullback A F) =
      (aXAdjunction X A).unit.app F ≫ (aXPushforwardIsoComp X A).hom.app _ :=
  ((piXAdjunction X A).homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

/-- On sections over an étale `X`-scheme `U`, `piXPullbackToAXPullback` carries the section of
`π_X⁻¹ F` defined by `s ∈ F(U)` to the section of `a_X⁻¹ F` defined by `s`. -/
@[reassoc]
theorem unit_app_piXPullbackToAXPullback_app (F : Sheaf (smallEtaleTopology X) A)
    (U : X.Etale) :
    ((piXAdjunction X A).unit.app F).hom.app (op U) ≫
        (piXPullbackToAXPullback A F).hom.app (op ((Etale.forget X).obj U)) =
      ((aXAdjunction X A).unit.app F).hom.app (op U) := by
  -- The components of `aXPushforwardIsoComp` are identities.
  have h := congrArg (fun φ ↦ φ.hom.app (op U)) (unit_map_piXPullbackToAXPullback A F)
  have h' := congrArg (fun φ ↦ ((aXAdjunction X A).unit.app F).hom.app (op U) ≫ φ.app (op U))
    (aXPushforwardIsoComp_hom_app_hom X A ((aXPullback X A).obj F))
  exact h.trans (h'.trans (Category.comp_id _))

/-- `piXPullbackToAXPullback` is natural in the étale sheaf `F`. -/
@[reassoc]
theorem piXPullbackToAXPullback_naturality {F G : Sheaf (smallEtaleTopology X) A} (φ : F ⟶ G) :
    (piXPullback X A).map φ ≫ piXPullbackToAXPullback A G =
      piXPullbackToAXPullback A F ≫
        (epsilonFppfEtalePushforward X A).map ((aXPullback X A).map φ) := by
  apply ((piXAdjunction X A).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    piXPullbackToAXPullback, piXPullbackToAXPullback, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, ← (aXAdjunction X A).unit_naturality_assoc, Category.assoc,
    (aXPushforwardIsoComp X A).hom.naturality, Functor.comp_map]

/-- `piXPullbackToAXPullback` is the unit of fppf sheafification at `π_X⁻¹ F`, followed by the
identification `a_X⁻¹ = ε⁻¹ ∘ π_X⁻¹` of `aXPullbackIsoComp`. So it is an isomorphism because
`π_X⁻¹ F` is an fppf sheaf (Stacks, Lemma 59.39.2,
`CategoryTheory.Sheaf.isSheaf_piXPullback_of_le`); this is
`AlgebraicGeometry.Scheme.isIso_piXPullbackToAXPullback` in
`TauCeti/AlgebraicGeometry/Sites/Fppf/InverseImage.lean` (Stacks, Lemma 59.100.1). -/
theorem piXPullbackToAXPullback_eq [HasWeakSheafify (fppfTopology.over X) A]
    (F : Sheaf (smallEtaleTopology X) A) :
    piXPullbackToAXPullback A F =
      (epsilonFppfEtaleAdjunction X A).unit.app ((piXPullback X A).obj F) ≫
        (epsilonFppfEtalePushforward X A).map ((aXPullbackIsoComp X A).inv.app F) := by
  apply ((piXAdjunction X A).homEquiv _ _).injective
  rw [piXPullbackToAXPullback, Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
  have h := NatTrans.congr_app (unit_aXPullbackIsoComp_hom X A) F
  simp only [Functor.comp_obj, NatTrans.comp_app, Functor.whiskerRight_app,
    Adjunction.comp_unit_app, Functor.whiskerLeft_app, Category.assoc] at h
  have h₁ : (aXAdjunction X A).unit.app F =
      (piXAdjunction X A).unit.app F ≫
        (piXPushforward X A).map ((epsilonFppfEtaleAdjunction X A).unit.app _) ≫
          (aXPushforwardIsoComp X A).inv.app _ ≫
            (aXPushforward X A).map ((aXPullbackIsoComp X A).inv.app F) :=
    ((Iso.eq_comp_inv ((aXPushforward X A).mapIso ((aXPullbackIsoComp X A).app F))).2 h).trans
      ((Category.assoc _ _ _).trans (_ ≫= Category.assoc _ _ _))
  rw [h₁]
  simp only [Category.assoc, ← (aXPushforwardIsoComp X A).inv.naturality_assoc,
    Iso.inv_hom_id_app, Category.comp_id]
  rw [Functor.comp_map, Functor.map_comp]

variable [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ X)

/-- On sections over an algebraically closed geometric point `t`, `piXPullbackToAXPullback` is
compatible with the identifications of both sides with the stalk `F_t`. -/
@[reassoc]
theorem piXPullbackToAXPullback_app_aXPullbackCompEvaluationIso_hom
    (F : Sheaf (smallEtaleTopology X) A) :
    (piXPullbackToAXPullback A F).hom.app (op (Over.mk t)) ≫
        (aXPullbackCompEvaluationIso A t).hom.app F =
      (piXPullbackCompEvaluationIso A t).hom.app F := by
  refine (cancel_epi ((piXPullbackCompEvaluationIso A t).inv.app F)).1 ?_
  refine Point.presheafFiber_hom_ext _ (fun U (y : Over.mk t ⟶ (Etale.forget X).obj U) ↦ ?_)
  -- A germ `s_y` of `F` at `t` is sent by the inverse of `piXPullbackCompEvaluationIso` to the
  -- restriction of `s` along `y`, which the comparison sends to the restriction along `y` of the
  -- section of `a_X⁻¹ F` defined by `s`, whose image under `aXPullbackCompEvaluationIso` is `s_y`
  -- again. The objects of the big sites involved agree with each other only up to unfolding the
  -- direct images, so `rw` and `simp` reject the composites as ill-typed at reducible
  -- transparency; each step below is a term.
  have hπ : (pointSmallEtale t).toPresheafFiber U y F.obj ≫
      (piXPullbackCompEvaluationIso A t).inv.app F =
      ((piXAdjunction X A).unit.app F).hom.app (op U) ≫ ((piXPullback X A).obj F).obj.map y.op :=
    (Iso.comp_inv_eq ((piXPullbackCompEvaluationIso A t).app F)).2
      ((unit_map_piXPullbackCompEvaluationIso_hom A t F U y).symm.trans (Category.assoc _ _ _).symm)
  have hnat := (piXPullbackToAXPullback A F).hom.naturality y.op
  have hunit := unit_app_piXPullbackToAXPullback_app A F U
  have ha := unit_map_aXPullbackCompEvaluationIso_hom A t F U y
  calc _ = (((piXAdjunction X A).unit.app F).hom.app (op U) ≫
          ((piXPullback X A).obj F).obj.map y.op) ≫
          (piXPullbackToAXPullback A F).hom.app (op (Over.mk t)) ≫
            (aXPullbackCompEvaluationIso A t).hom.app F :=
        (Category.assoc _ _ _).symm.trans (hπ =≫ _)
    _ = ((piXAdjunction X A).unit.app F).hom.app (op U) ≫
          ((piXPullback X A).obj F).obj.map y.op ≫
          (piXPullbackToAXPullback A F).hom.app (op (Over.mk t)) ≫
            (aXPullbackCompEvaluationIso A t).hom.app F :=
        Category.assoc _ _ _
    _ = ((piXAdjunction X A).unit.app F).hom.app (op U) ≫
          (piXPullbackToAXPullback A F).hom.app (op ((Etale.forget X).obj U)) ≫
          ((aXPullback X A).obj F).obj.map y.op ≫ (aXPullbackCompEvaluationIso A t).hom.app F :=
        _ ≫= ((Category.assoc _ _ _).symm.trans ((hnat =≫ _).trans (Category.assoc _ _ _)))
    _ = ((aXAdjunction X A).unit.app F).hom.app (op U) ≫
          ((aXPullback X A).obj F).obj.map y.op ≫ (aXPullbackCompEvaluationIso A t).hom.app F :=
        (Category.assoc _ _ _).symm.trans (hunit =≫ _)
    -- By `ha` this is the germ `s_y`, which `inv_hom_id_app` rewrites as the right-hand side.
    _ = (pointSmallEtale t).toPresheafFiber U y F.obj ≫
          (piXPullbackCompEvaluationIso A t).inv.app F ≫
            (piXPullbackCompEvaluationIso A t).hom.app F :=
        ha.trans ((Category.comp_id _).symm.trans
          (_ ≫= ((piXPullbackCompEvaluationIso A t).inv_hom_id_app F).symm))

/-- **`π_X⁻¹ F` and `a_X⁻¹ F` agree on algebraically closed geometric points.** The comparison
`π_X⁻¹ F ⟶ ε_* a_X⁻¹ F` is an isomorphism on sections over every geometric point
`t : Spec Ω ⟶ X` with `Ω` algebraically closed: both sides are the stalk `F_t`. -/
instance isIso_piXPullbackToAXPullback_app (F : Sheaf (smallEtaleTopology X) A) :
    IsIso ((piXPullbackToAXPullback A F).hom.app (op (Over.mk t))) := by
  -- The source of this component is that of the comparison only up to unfolding `ε_*`, so the
  -- instance is stated with the comparison's target for `IsIso.of_isIso_comp_right` to find it.
  have : IsIso (X := ((epsilonFppfEtalePushforward X A).obj ((aXPullback X A).obj F)).obj.obj
      (op (Over.mk t))) ((aXPullbackCompEvaluationIso A t).hom.app F) :=
    ((aXPullbackCompEvaluationIso A t).app F).isIso_hom
  have : IsIso ((piXPullbackToAXPullback A F).hom.app (op (Over.mk t)) ≫
      (aXPullbackCompEvaluationIso A t).hom.app F) := by
    rw [piXPullbackToAXPullback_app_aXPullbackCompEvaluationIso_hom]
    exact ((piXPullbackCompEvaluationIso A t).app F).isIso_hom
  exact IsIso.of_isIso_comp_right _ ((aXPullbackCompEvaluationIso A t).hom.app F)

end Comparison

end AlgebraicGeometry.Scheme
