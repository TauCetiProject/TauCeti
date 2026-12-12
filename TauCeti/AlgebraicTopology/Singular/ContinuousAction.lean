/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.Topology.Category.TopCat.InternalAction
public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.SimplicialGroup.Internal
public import TauCeti.CategoryTheory.Monoidal.Mod.Map
public import TauCeti.AlgebraicTopology.TopologicalSimplex

/-!
# The singular complex of a continuous action

A continuous action of a topological monoid gives an internal action on singular
simplicial sets. The acting element is itself a singular simplex and may vary over
the domain. The functor preserves limits and intertwines restriction of scalars.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonObj Limits Functor
open scoped CategoryTheory.Obj
open TauCeti.TopCat

attribute [local instance] TauCeti.topCatIdentityForget TauCeti.topCatMonObj
  TauCeti.topCatGrpObj

universe u

namespace ContAction

variable (T : Type u) [Monoid T] [TopologicalSpace T] [ContinuousMul T]

/-- Take the singular complex of a continuous action with the action of the singular monoid. -/
abbrev toSSet : ContAction TopCat.{u} T ⥤ Mod SSet (TopCat.toSSet.obj (TopCat.of T)) :=
  toMod T ⋙ TopCat.toSSet.mapMod (TopCat.of T)

/-- The underlying simplicial set is the singular complex of the underlying space. -/
theorem toSSet_comp_forget :
    toSSet T ⋙ Mod.forget _ = forget₂ (ContAction TopCat.{u} T) TopCat ⋙ TopCat.toSSet :=
  rfl

/-- On equivariant maps the underlying simplicial map is postcomposition. -/
lemma toSSet_map_hom {X Y : ContAction TopCat.{u} T} (f : X ⟶ Y) :
    ((toSSet T).map f).hom = TopCat.toSSet.map f.hom.hom := rfl

instance : PreservesLimitsOfSize.{u, u} (toSSet T) := by
  unfold toSSet
  infer_instance

variable {n : SimplexCategoryᵒᵖ}

/-- The induced action on singular simplices is pointwise evaluation of the original action. -/
theorem simplexMap_toSSet_smul_apply (X : ContAction TopCat.{u} T)
    (g : (TopCat.toSSet.obj (TopCat.of T)).obj n)
    (x : (TopCat.toSSet.obj X.obj.V).obj n)
    (t : SimplexCategory.toTop.{u}.obj n.unop) :
    simplexMap (((toSSet T).obj X).mod.smul.app n (g, x)) t =
      (X.obj.ρ (simplexMap g t)).asHom (simplexMap x t) := by
  change simplexMap (((TopCat.toSSet.mapMod (TopCat.of T)).obj
    ((toMod T).obj X)).mod.smul.app n (g, x)) t = _
  rw [Functor.mapMod_obj_smul]
  exact congrArg (fun z : T × X.obj.V ↦ (X.obj.ρ z.1).asHom z.2)
    (simplexMap_μ_apply g x t)

variable {T} {U : Type u} [Monoid U] [TopologicalSpace U] [ContinuousMul U] (f : T →ₜ* U)

/-- Singular complexes of continuous actions commute with restriction of the acting monoid. -/
def resToSSetIso :
    res TopCat f ⋙ toSSet T ≅
      toSSet U ⋙ Mod.comap (TopCat.toSSet.map (TopCat.ofHom f.toContinuousMap)) :=
  isoWhiskerRight (resToModIso f) (TopCat.toSSet.mapMod (TopCat.of T)) ≪≫
    isoWhiskerLeft (toMod U) (TopCat.toSSet.comapMapModIso (TopCat.ofHom f.toContinuousMap))

/-- The restriction comparison is the identity on the underlying singular complexes. -/
@[simp]
lemma resToSSetIso_hom_app_hom (X : ContAction TopCat.{u} U) :
    ((resToSSetIso f).hom.app X).hom = 𝟙 (TopCat.toSSet.obj X.obj.V) := by
  unfold resToSSetIso
  erw [Iso.trans_hom, NatTrans.comp_app, Mod.comp_hom', isoWhiskerRight_hom,
    isoWhiskerLeft_hom, whiskerRight_app, whiskerLeft_app, Functor.mapMod_map_hom,
    resToModIso_hom_app_hom, Functor.comapMapModIso_hom_app_hom]
  rfl

end ContAction

namespace TauCeti.TopCat

variable {T : Type u} [Monoid T] [TopologicalSpace T] [ContinuousMul T]
  {n : SimplexCategoryᵒᵖ}

/-- The singular monoid unit is constant with value the identity. -/
theorem simplexMap_toSSet_one_apply (t : SimplexCategory.toTop.{u}.obj n.unop) :
    simplexMap (η[TopCat.toSSet.obj (TopCat.of T)].app n PUnit.unit) t = (1 : T) := by
  rfl

/-- Multiplication of singular simplices in a topological monoid is pointwise. -/
theorem simplexMap_toSSet_mul_apply
    (g h : (TopCat.toSSet.obj (TopCat.of T)).obj n)
    (t : SimplexCategory.toTop.{u}.obj n.unop) :
    simplexMap (μ[TopCat.toSSet.obj (TopCat.of T)].app n (g, h)) t =
      (simplexMap g t : T) * simplexMap h t := by
  exact congrArg (fun z : T × T ↦ z.1 * z.2) (simplexMap_μ_apply g h t)

/-- Inversion of singular simplices in a topological group is pointwise. -/
theorem simplexMap_toSSet_inv_apply {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (g : (TopCat.toSSet.obj (TopCat.of G)).obj n)
    (t : SimplexCategory.toTop.{u}.obj n.unop) :
    simplexMap (ι[TopCat.toSSet.obj (TopCat.of G)].app n g) t = (simplexMap g t : G)⁻¹ := by
  rfl

attribute [local instance] SSet.monObjMonoid

/-- The degreewise monoid of the singular complex is the pointwise monoid of continuous maps
from the corresponding topological simplex. -/
@[expose]
def simplexMapMulEquiv (T : Type u) [Monoid T] [TopologicalSpace T] [ContinuousMul T]
    (n : SimplexCategoryᵒᵖ) :
    (TopCat.toSSet.obj (TopCat.of T)).obj n ≃* C(SimplexCategory.toTop.{u}.obj n.unop, T) where
  toFun := simplexMap
  invFun f := ULift.up (TopCat.ofHom f)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' g h := ContinuousMap.ext fun t ↦ simplexMap_toSSet_mul_apply g h t

/-- Simplicial operators, including faces and degeneracies, act by precomposition under the
degreewise multiplicative equivalence. -/
theorem simplexMapMulEquiv_map {m : SimplexCategoryᵒᵖ} (α : m ⟶ n)
    (g : (TopCat.toSSet.obj (TopCat.of T)).obj m) :
    simplexMapMulEquiv T n (SSet.monObjMap _ α g) =
      (simplexMapMulEquiv T m g).comp (SimplexCategory.toTop.map α.unop).hom := rfl

/-- The multiplicative equivalence is natural for continuous monoid homomorphisms. -/
theorem simplexMapMulEquiv_app {U : Type u} [Monoid U] [TopologicalSpace U] [ContinuousMul U]
    (f : T →ₜ* U) (g : (TopCat.toSSet.obj (TopCat.of T)).obj n) :
    simplexMapMulEquiv U n (SSet.monObjApp (TopCat.toSSet.map (TopCat.ofHom f.toContinuousMap))
      n g) = f.toContinuousMap.comp (simplexMapMulEquiv T n g) := rfl

end TauCeti.TopCat
