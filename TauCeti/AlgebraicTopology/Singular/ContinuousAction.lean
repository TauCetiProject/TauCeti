/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.TopologicalSimplex
public import TauCeti.CategoryTheory.Monoidal.Mod.Limits
public import TauCeti.Topology.Category.TopCat.InternalAction

/-!
# The singular complex of a continuous action

A continuous action of a topological monoid gives an internal action on singular
simplicial sets. The acting element is itself a singular simplex and may vary over
the domain. The functor intertwines restriction of scalars. It preserves limits of
every size (`toSSetMod_preservesLimitsOfSize`).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonObj Functor
open scoped CategoryTheory.Obj
open TauCeti.TopCat

attribute [local instance] TauCeti.topCatIdentityForget

universe u v w

namespace ContAction

variable (T : Type u) [Monoid T] [TopologicalSpace T] [ContinuousMul T]

/-- Take the singular complex of a continuous action with the action of the singular monoid. -/
@[expose]
def toSSetMod : ContAction TopCat.{u} T ⥤ Mod SSet (TopCat.toSSet.obj (TopCat.of T)) :=
  toMod T ⋙ TopCat.toSSet.mapMod (TopCat.of T)

@[simp]
lemma toSSetMod_obj_X (X : ContAction TopCat.{u} T) :
    ((toSSetMod T).obj X).X = TopCat.toSSet.obj X.obj.V := rfl

/-- The underlying simplicial set is the singular complex of the underlying space. -/
theorem toSSetMod_comp_forget :
    toSSetMod T ⋙ Mod.forget _ = forget₂ (ContAction TopCat.{u} T) TopCat ⋙ TopCat.toSSet :=
  rfl

instance toSSetMod_preservesLimitsOfSize :
    Limits.PreservesLimitsOfSize.{v, w} (toSSetMod T) := by
  unfold toSSetMod
  infer_instance

variable {n : SimplexCategoryᵒᵖ}

/-- The transported internal action evaluates pointwise on singular simplices. -/
@[simp↓]
lemma simplexMap_mapMod_smul_apply (X : Mod TopCat (TopCat.of T))
    (g : (TopCat.toSSet.obj (TopCat.of T)).obj n)
    (x : (TopCat.toSSet.obj X.X).obj n)
    (t : SimplexCategory.toTop.{u}.obj n.unop) :
    simplexMap (((TopCat.toSSet.mapMod (TopCat.of T)).obj X).mod.smul.app n (g, x)) t =
      X.mod.smul (simplexMap g t, simplexMap x t) := by
  rw [mapMod_obj_smul]
  -- Composition of simplicial maps evaluates componentwise by definition.
  change simplexMap ((TopCat.toSSet.map X.mod.smul).app n
    ((LaxMonoidal.μ TopCat.toSSet (TopCat.of T) X.X).app n (g, x))) t = _
  rw [simplexMap_app,
    ContinuousMap.comp_apply, simplexMap_μ_apply]

/-- The induced action on singular simplices is pointwise evaluation of the original action. -/
@[simp↓]
theorem simplexMap_toSSetMod_smul_apply (X : ContAction TopCat.{u} T)
    (g : (TopCat.toSSet.obj (TopCat.of T)).obj n)
    (x : (TopCat.toSSet.obj X.obj.V).obj n)
    (t : SimplexCategory.toTop.{u}.obj n.unop) :
    simplexMap (((toSSetMod T).obj X).mod.smul.app n (g, x)) t =
      (X.obj.ρ (simplexMap g t)).asHom (simplexMap x t) := by
  refine (simplexMap_mapMod_smul_apply T ((toMod T).obj X) g x t).trans ?_
  exact toMod_smul_apply T X (simplexMap g t) (simplexMap x t)

variable {T} {U : Type u} [Monoid U] [TopologicalSpace U] [ContinuousMul U] (f : T →ₜ* U)

/-- Singular complexes of continuous actions commute with restriction of the acting monoid. -/
def resToSSetModIso :
    res TopCat f ⋙ toSSetMod T ≅
      toSSetMod U ⋙ Mod.comap (TopCat.toSSet.map (TopCat.ofHom f.toContinuousMap)) :=
  isoWhiskerRight (resToModIso f) (TopCat.toSSet.mapMod (TopCat.of T)) ≪≫
    isoWhiskerLeft (toMod U) (TopCat.toSSet.comapMapModIso (TopCat.ofHom f.toContinuousMap))

/-- The restriction comparison is the identity on the underlying singular complexes. -/
@[simp]
lemma resToSSetModIso_hom_app_hom (X : ContAction TopCat.{u} U) :
    ((resToSSetModIso f).hom.app X).hom = 𝟙 (TopCat.toSSet.obj X.obj.V) := by
  unfold resToSSetModIso
  -- Both whiskered components act on the same carrier after forgetting the action.
  erw [Iso.trans_hom, NatTrans.comp_app, Mod.comp_hom',
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, mapMod_map_hom, resToModIso_hom_app_hom,
    comapMapModIso_hom_app_hom]
  exact (Category.comp_id (TopCat.toSSet.map (𝟙 X.obj.V))).trans (TopCat.toSSet.map_id _)

end ContAction
