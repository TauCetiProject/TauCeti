/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat
import all TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Pullback

/-!
# Projections and iterated base change of finite locally free commutative group schemes

The projection of a base change is natural in the group scheme, and base change preserves étaleness.
The comparison between iterated and direct base change respects the projections to
the original group. These projections detect equality of homomorphisms into a pullback.
-/

public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

variable {X Y Z : Scheme.{u}} (G : FiniteFlatCommGroupScheme X) (f : Y ⟶ X)

section

/-- Projection of a base change to the original group scheme. -/
noncomputable def baseChangeπ : (G.baseChange f).carrier ⟶ G.carrier :=
  pullback.fst G.structureMap f

/-- The base-change projection is the first projection of the chosen pullback. -/
theorem baseChangeπ_eq :
    G.baseChangeπ f = eqToHom (G.baseChange_carrier f) ≫ pullback.fst G.structureMap f :=
  -- baseChange_carrier is reflexive for the chosen pullback, so eqToHom is the identity.
  (Category.id_comp _).symm

private theorem baseChangeπ_eq_fst : G.baseChangeπ f = pullback.fst G.structureMap f :=
  (G.baseChangeπ_eq f).trans (Category.id_comp _)

/-- Base change gives a cartesian square of schemes. -/
theorem isPullback_baseChangeπ :
    IsPullback (G.baseChangeπ f) (G.baseChange f).structureMap G.structureMap f :=
  -- baseChangeπ and the structure map of baseChange are definitionally fst and snd.
  IsPullback.of_hasPullback _ _

instance [IsOpenImmersion f] : IsOpenImmersion (G.baseChangeπ f) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (G.isPullback_baseChangeπ f).flip
    inferInstance

/-- The base change of an étale finite flat group scheme is étale. -/
instance etale_structureMap_baseChange [Etale G.structureMap] :
    Etale (G.baseChange f).structureMap :=
  MorphismProperty.of_isPullback (P := @Etale) (G.isPullback_baseChangeπ f) inferInstance

variable {G H : FiniteFlatCommGroupScheme X}

/-- Pulling back a homomorphism gives the pullback of its underlying slice map. -/
private theorem map_over (a : G ⟶ H) :
    ((baseChangeFunctor f).map a).hom.hom.hom = (Over.pullback f).map a.hom.hom.hom := by
  rw [map_grp, Functor.mapGrp_map_hom_hom]

/-- The projection from a base change is natural in the group scheme. -/
@[reassoc (attr := simp↓)]
theorem baseChangeFunctor_map_baseChangeπ (a : G ⟶ H) :
    ((baseChangeFunctor f).map a).hom.hom.hom.left ≫ H.baseChangeπ f =
      G.baseChangeπ f ≫ a.hom.hom.hom.left := by
  rw [map_over, baseChangeπ_eq_fst, baseChangeπ_eq_fst]
  exact (Over.isPullback_pullback_map_left f a.hom.hom.hom).w

end

/-- Direct base change agrees with base change in stages. -/
noncomputable def baseChangeCompIso (t : Z ⟶ Y) :
    G.baseChange (t ≫ f) ≅ (G.baseChange f).baseChange t :=
  isoMk ((Over.mapGrpPullbackCompOfEq t (rfl : t ≫ f = _)).app (Grp.mk G.toOver)).symm

/-- On group objects, direct to iterated base change uses the inverse pullback comparison. -/
@[simp] theorem baseChangeCompIso_hom_hom (t : Z ⟶ Y) :
    (G.baseChangeCompIso f t).hom.hom =
      eqToHom (G.grpMk_baseChange (t ≫ f)) ≫
        (Over.mapGrpPullbackCompOfEq t (rfl : t ≫ f = _)).inv.app (Grp.mk G.toOver) ≫
        eqToHom (((G.baseChange f).grpMk_baseChange t).trans
          (congrArg (Over.pullback t).mapGrp.obj (G.grpMk_baseChange f))).symm := by
  rw [baseChangeCompIso, isoMk_hom (G := G.baseChange (t ≫ f)) (H := (G.baseChange f).baseChange t)
    ((Over.mapGrpPullbackCompOfEq t (rfl : t ≫ f = _)).app (Grp.mk G.toOver)).symm,
    homMk_hom, Iso.symm_hom, Iso.app_inv]
  exact eq_conj_eqToHom _ -- Both transports are reflexive on the chosen pullbacks.

/-- On group objects, iterated to direct base change uses the forward pullback comparison. -/
@[simp] theorem baseChangeCompIso_inv_hom (t : Z ⟶ Y) :
    (G.baseChangeCompIso f t).inv.hom =
      eqToHom (((G.baseChange f).grpMk_baseChange t).trans
        (congrArg (Over.pullback t).mapGrp.obj (G.grpMk_baseChange f))) ≫
        (Over.mapGrpPullbackCompOfEq t (rfl : t ≫ f = _)).hom.app (Grp.mk G.toOver) ≫
        eqToHom (G.grpMk_baseChange (t ≫ f)).symm := by
  rw [baseChangeCompIso, isoMk_inv (G := G.baseChange (t ≫ f)) (H := (G.baseChange f).baseChange t)
    ((Over.mapGrpPullbackCompOfEq t (rfl : t ≫ f = _)).app (Grp.mk G.toOver)).symm,
    homMk_hom, Iso.symm_inv, Iso.app_hom]
  exact eq_conj_eqToHom _ -- Both transports are reflexive on the chosen pullbacks.

/-- Projection from the iterated pullback is the projection from the direct pullback. -/
@[reassoc (attr := simp↓)]
theorem baseChangeCompIso_inv_baseChangeπ (t : Z ⟶ Y) :
    (G.baseChangeCompIso f t).inv.hom.hom.hom.left ≫ G.baseChangeπ (t ≫ f) =
      (G.baseChange f).baseChangeπ t ≫ G.baseChangeπ f := by
  simp only [baseChangeπ_eq_fst]
  -- The chosen pullbacks make the endpoint transports reflexive.
  rw [(G.baseChangeCompIso_inv_hom f t).trans (eq_conj_eqToHom _).symm]
  have e := Over.mapGrpPullbackCompOfEq_hom_app_hom_hom_eq_pullbackCompIsoOfEq_hom_app
    t (rfl : t ≫ f = _) (Grp.mk G.toOver)
  exact (congrArg (fun a ↦ a.left ≫ pullback.fst G.structureMap (t ≫ f)) e).trans
    (Over.pullbackCompIsoOfEq_hom_app_left_fst (rfl : t ≫ f = _) G.toOver)

/-- The two successive projections after the comparison give the direct projection. -/
@[reassoc (attr := simp↓)]
theorem baseChangeCompIso_hom_baseChangeπ (t : Z ⟶ Y) :
    (G.baseChangeCompIso f t).hom.hom.hom.hom.left ≫
        (G.baseChange f).baseChangeπ t ≫ G.baseChangeπ f = G.baseChangeπ (t ≫ f) := by
  rw [← baseChangeCompIso_inv_baseChangeπ]
  exact (G.baseChangeCompIso f t).hom_inv_id_map_assoc
    (toGrp Z ⋙ Grp.forget _ ⋙ Over.forget _) (G.baseChangeπ (t ≫ f))

/-- Homomorphisms into a base change agree if they agree after projection. -/
theorem baseChange_hom_ext {A : FiniteFlatCommGroupScheme Y} {p q : A ⟶ G.baseChange f}
    (h : p.hom.hom.hom.left ≫ G.baseChangeπ f = q.hom.hom.hom.left ≫ G.baseChangeπ f) :
    p = q := by
  rw [baseChangeπ_eq_fst] at h
  apply hom_ext
  -- The target of p.hom and q.hom is implicit, and grpMk_baseChange is reflexive
  -- for the chosen group pullback.
  exact Over.pullback_mapGrp_hom_ext (f := f) (G := Grp.mk G.toOver) h

/-- Two successive projections determine homomorphisms into an iterated base change. -/
theorem baseChange_baseChange_hom_ext (t : Z ⟶ Y)
    {A : FiniteFlatCommGroupScheme Z} {p q : A ⟶ (G.baseChange f).baseChange t}
    (h : p.hom.hom.hom.left ≫ (G.baseChange f).baseChangeπ t ≫ G.baseChangeπ f =
      q.hom.hom.hom.left ≫ (G.baseChange f).baseChangeπ t ≫ G.baseChangeπ f) : p = q := by
  apply (cancel_mono (G.baseChangeCompIso f t).inv).mp
  apply G.baseChange_hom_ext (t ≫ f)
  simpa only [comp_hom, Grp.comp_hom_hom, Over.comp_left, Category.assoc,
    baseChangeCompIso_inv_baseChangeπ] using h

/-- The comparison of successive base changes is natural in the group. -/
@[reassoc]
theorem baseChangeCompIso_hom_naturality
    {G H : FiniteFlatCommGroupScheme X} (a : G ⟶ H) (t : Z ⟶ Y) :
    (baseChangeFunctor (t ≫ f)).map a ≫ (H.baseChangeCompIso f t).hom =
      (G.baseChangeCompIso f t).hom ≫ (baseChangeFunctor t).map ((baseChangeFunctor f).map a) := by
  apply hom_ext
  -- Cancel the reflexive transports on both group pullback comparisons.
  simp only [comp_hom, map_grp,
    (G.baseChangeCompIso_hom_hom f t).trans (eq_conj_eqToHom _).symm,
    (H.baseChangeCompIso_hom_hom f t).trans (eq_conj_eqToHom _).symm]
  exact (Over.mapGrpPullbackCompOfEq t (rfl : t ≫ f = _)).inv.naturality a.hom

/-- Pullback along a composite is naturally isomorphic to successive pullback. -/
noncomputable def baseChangeFunctorCompIso (t : Z ⟶ Y) :
    baseChangeFunctor (t ≫ f) ≅ baseChangeFunctor f ⋙ baseChangeFunctor t :=
  NatIso.ofComponents (fun G ↦ G.baseChangeCompIso f t)
    (fun a ↦ baseChangeCompIso_hom_naturality f a t)

/-- The forward component for composite pullback is the objectwise comparison. -/
@[simp]
theorem baseChangeFunctorCompIso_hom_app (t : Z ⟶ Y) :
    (baseChangeFunctorCompIso f t).hom.app G = (G.baseChangeCompIso f t).hom := (rfl)

/-- The inverse component for composite pullback is the objectwise comparison. -/
@[simp]
theorem baseChangeFunctorCompIso_inv_app (t : Z ⟶ Y) :
    (baseChangeFunctorCompIso f t).inv.app G = (G.baseChangeCompIso f t).inv := (rfl)

/-- The forward map from the identity base change is the base-change projection. -/
@[simp↓]
theorem baseChangeIdIso_hom_hom_hom_hom_left :
    G.baseChangeIdIso.hom.hom.hom.hom.left = G.baseChangeπ (𝟙 X) := by
  -- grpMk_baseChange is reflexive here, so the initial transport is the identity.
  rw [G.baseChangeIdIso_hom_hom.trans (Category.id_comp _), baseChangeπ_eq_fst]
  simp only [Iso.trans_hom, NatTrans.comp_app, Grp.comp', Mon.comp_hom',
    Functor.mapGrpNatIso_hom_app_hom_hom, Functor.mapGrpIdIso_hom_app_hom_hom]
  -- The component of mapGrpIdIso contributes the trailing identity in the slice.
  exact (congrArg Over.Hom.left (Category.comp_id _)).trans (Over.pullbackId_hom_app_left _)

/-- Projection undoes the inverse identity comparison. -/
@[reassoc (attr := simp↓)]
theorem baseChangeIdIso_inv_baseChangeπ :
    G.baseChangeIdIso.inv.hom.hom.hom.left ≫ G.baseChangeπ (𝟙 X) = 𝟙 _ := by
  rw [← baseChangeIdIso_hom_hom_hom_hom_left]
  exact G.baseChangeIdIso.inv_hom_id_map (toGrp X ⋙ Grp.forget _ ⋙ Over.forget _)

/-- The identity base change comparison is natural in the group scheme. -/
@[reassoc]
theorem baseChangeIdIso_hom_naturality {G H : FiniteFlatCommGroupScheme X} (a : G ⟶ H) :
    (baseChangeFunctor (𝟙 X)).map a ≫ H.baseChangeIdIso.hom = G.baseChangeIdIso.hom ≫ a := by
  apply hom_ext
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  simp only [comp_hom, Grp.comp_hom_hom, Over.comp_left,
    baseChangeIdIso_hom_hom_hom_hom_left]
  exact baseChangeFunctor_map_baseChangeπ (𝟙 X) a

/-- Pullback along the identity is naturally isomorphic to the identity functor. -/
noncomputable def baseChangeFunctorIdIso (X : Scheme.{u}) :
    baseChangeFunctor (𝟙 X) ≅ 𝟭 (FiniteFlatCommGroupScheme X) :=
  NatIso.ofComponents baseChangeIdIso (fun a ↦ baseChangeIdIso_hom_naturality a)

/-- The forward component for identity pullback is the objectwise comparison. -/
@[simp]
theorem baseChangeFunctorIdIso_hom_app :
    (baseChangeFunctorIdIso X).hom.app G = G.baseChangeIdIso.hom := (rfl)

/-- The inverse component for identity pullback is the objectwise comparison. -/
@[simp]
theorem baseChangeFunctorIdIso_inv_app :
    (baseChangeFunctorIdIso X).inv.app G = G.baseChangeIdIso.inv := (rfl)

end TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme
