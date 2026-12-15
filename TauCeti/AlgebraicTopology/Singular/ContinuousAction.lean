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
the domain. The functor intertwines restriction of scalars. As a composite of an equivalence
and module transport by a right adjoint, it preserves limits of every size by
`Limits.comp_preservesLimits`.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonObj Functor
open scoped CategoryTheory.Obj
open TauCeti.TopCat

attribute [local instance] TauCeti.topCatIdentityForget

universe u

namespace ContAction

variable (T : Type u) [Monoid T] [TopologicalSpace T] [ContinuousMul T]

/-- Take the singular complex of a continuous action with the action of the singular monoid. -/
abbrev toSSetMod : ContAction TopCat.{u} T ⥤ Mod SSet (TopCat.toSSet.obj (TopCat.of T)) :=
  toMod T ⋙ TopCat.toSSet.mapMod (TopCat.of T)

/-- The underlying simplicial set is the singular complex of the underlying space. -/
theorem toSSetMod_comp_forget :
    toSSetMod T ⋙ Mod.forget _ = forget₂ (ContAction TopCat.{u} T) TopCat ⋙ TopCat.toSSet :=
  rfl

variable {n : SimplexCategoryᵒᵖ}

/-- The induced action on singular simplices is pointwise evaluation of the original action. -/
@[simp↓]
theorem simplexMap_toSSetMod_smul_apply (X : ContAction TopCat.{u} T)
    (g : (TopCat.toSSet.obj (TopCat.of T)).obj n)
    (x : (TopCat.toSSet.obj X.obj.V).obj n)
    (t : SimplexCategory.toTop.{u}.obj n.unop) :
    simplexMap (((toSSetMod T).obj X).mod.smul.app n (g, x)) t =
      (X.obj.ρ (simplexMap g t)).asHom (simplexMap x t) := by
  -- The product in TopCat and the underlying objects of the composite functor
  -- reduce to the corresponding spaces in the two evaluation lemmas.
  let := ((toMod T).obj X).mod
  erw [TopCat.toSSet.modObjObj_smul (TopCat.of T) ((toMod T).obj X).X]
  simp only [NatTrans.comp_app, types_comp_apply]
  erw [simplexMap_app, ContinuousMap.comp_apply, simplexMap_μ_apply]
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
  simp only [comp_obj, resToSSetModIso, Iso.trans_hom, isoWhiskerRight_hom,
    isoWhiskerLeft_hom, NatTrans.comp_app, whiskerRight_app, resToModIso_hom_app_hom,
    whiskerLeft_app, Mod.comp_hom', comapMapModIso_hom_app_hom]
  exact (Category.comp_id (TopCat.toSSet.map (𝟙 X.obj.V))).trans (TopCat.toSSet.map_id _)

end ContAction
