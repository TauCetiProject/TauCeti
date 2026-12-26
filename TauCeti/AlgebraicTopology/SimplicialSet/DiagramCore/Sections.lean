/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# Sections of the simplicial space of diagrams

A diagram `K ⟶ Q` is determined by a compatible choice of diagrams in `Q` on all the
simplices of `K`. The bijection `SSet.diagramCore.sectionsEquiv` is natural in `K`.
For a quasicategory `Q`, a path between two such sections gives an isomorphism between
their diagrams in the homotopy category of `Fun(K, Q)`.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Proposition 2.14.
-/

public section

noncomputable section

open CategoryTheory Opposite Simplicial MonoidalClosed

universe u

namespace SSet.diagramCore

variable {K L A Q : SSet.{u}}

/-- A family of diagrams restricts to a compatible family on the simplices. -/
private def restrict (v : A ⟶ ((ihom K).obj Q).core) :
    (Functor.const K.Elements).obj A ⟶ Functor.Elements.π K ⋙ diagramCore Q where
  app x := v ≫ core.map ((pre (yonedaEquiv.symm x.val)).app Q)
  naturality x y f := by
    change 𝟙 A ≫ (v ≫ core.map ((pre (yonedaEquiv.symm y.val)).app Q)) =
      (v ≫ core.map ((pre (yonedaEquiv.symm x.val)).app Q)) ≫
        core.map ((pre (stdSimplex.map f.hom.unop)).app Q)
    rw [Category.id_comp, Category.assoc, ← core.map_comp, ← NatTrans.comp_app, ← pre_map,
      ← yonedaEquiv_symm_map, Quiver.Hom.op_unop, f.map_val]

private def component
    (s : (Functor.const K.Elements).obj A ⟶ Functor.Elements.π K ⋙ diagramCore Q)
    (x : K.Elements) : A ⟶ ((ihom (stdSimplex.obj x.obj.unop)).obj Q).core :=
  s.app x

private lemma component_naturality
    (s : (Functor.const K.Elements).obj A ⟶ Functor.Elements.π K ⋙ diagramCore Q)
    {x y : K.Elements} (f : x ⟶ y) :
    component s y = component s x ≫ core.map ((pre (stdSimplex.map f.hom.unop)).app Q) :=
  (Category.id_comp (component s y)).symm.trans (s.naturality f)

/-- Exchange the parameter and the simplex to assemble the diagrams by Yoneda. -/
private def desc (s : (Functor.const K.Elements).obj A ⟶ Functor.Elements.π K ⋙ diagramCore Q) :
    K ⟶ (ihom A).obj Q where
  app n := ↾fun x ↦ yonedaEquiv (ihomSwapEquiv (stdSimplex.obj n.unop) A Q
    (component s (K.elementsMk n x) ≫ ((ihom (stdSimplex.obj n.unop)).obj Q).core.ι))
  naturality n m f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    let g : K.elementsMk n x ⟶ K.elementsMk m (K.map f x) := Functor.Elements.homMk f rfl
    change yonedaEquiv (ihomSwapEquiv _ _ _ (component s (K.elementsMk m (K.map f x)) ≫ _)) =
      ((ihom A).obj Q).map f.unop.op
        (yonedaEquiv (ihomSwapEquiv _ _ _ (component s (K.elementsMk n x) ≫ _)))
    rw [component_naturality s g, Category.assoc, core.map_ι,
      ← Category.assoc, ihomSwapEquiv_comp_pre_app, yonedaEquiv_naturality]

private def glue (s : (Functor.const K.Elements).obj A ⟶ Functor.Elements.π K ⋙ diagramCore Q) :
    A ⟶ (ihom K).obj Q :=
  (ihomSwapEquiv K A Q).symm (desc s)

private lemma glue_comp_pre
    (s : (Functor.const K.Elements).obj A ⟶ Functor.Elements.π K ⋙ diagramCore Q)
    (x : K.Elements) :
    glue s ≫ (pre (yonedaEquiv.symm x.val)).app Q =
      component s x ≫ ((ihom (stdSimplex.obj x.obj.unop)).obj Q).core.ι := by
  apply (ihomSwapEquiv _ _ Q).injective
  rw [ihomSwapEquiv_comp_pre_app, glue, Equiv.apply_symm_apply, yonedaEquiv_symm_comp,
    Equiv.symm_apply_eq]
  rfl

private lemma glue_injective : Function.Injective (glue (K := K) (A := A) (Q := Q)) := by
  intro s t h
  refine NatTrans.ext (funext fun x ↦ ?_)
  change component s x = component t x
  rw [← cancel_mono ((ihom (stdSimplex.obj x.obj.unop)).obj Q).core.ι,
    ← glue_comp_pre, ← glue_comp_pre, h]

private lemma glue_eq
    (s : (Functor.const K.Elements).obj A ⟶ Functor.Elements.π K ⋙ diagramCore Q)
    (v : A ⟶ (ihom K).obj Q)
    (h : ∀ x : K.Elements, v ≫ (pre (yonedaEquiv.symm x.val)).app Q =
      component s x ≫ ((ihom (stdSimplex.obj x.obj.unop)).obj Q).core.ι) : glue s = v := by
  apply (ihomSwapEquiv _ _ Q).injective
  refine hom_ext_uliftYoneda fun n p ↦ ?_
  change stdSimplex.obj n ⟶ K at p
  change p ≫ ihomSwapEquiv K A Q (glue s) = p ≫ ihomSwapEquiv K A Q v
  obtain ⟨x, rfl⟩ := yonedaEquiv.symm.surjective p
  rw [← ihomSwapEquiv_comp_pre_app, ← ihomSwapEquiv_comp_pre_app]
  exact congrArg (ihomSwapEquiv _ _ Q)
    ((glue_comp_pre s (K.elementsMk _ x)).trans (h (K.elementsMk _ x)).symm)

private lemma glue_restrict (v : A ⟶ ((ihom K).obj Q).core) :
    glue (restrict v) = v ≫ ((ihom K).obj Q).core.ι := by
  refine glue_eq _ _ fun x ↦ ?_
  change _ = (v ≫ core.map ((pre (yonedaEquiv.symm x.val)).app Q)) ≫ _
  rw [Category.assoc, Category.assoc, core.map_ι]

private lemma glue_naturality (f : L ⟶ K)
    (s : (Functor.const K.Elements).obj A ⟶ Functor.Elements.π K ⋙ diagramCore Q) :
    glue (K := L) (Q := Q) (A := A) (Functor.whiskerLeft f.mapElements s) =
      glue s ≫ (pre f).app Q := by
  refine glue_eq _ _ fun x ↦ ?_
  rw [Category.assoc, ← NatTrans.comp_app, ← pre_map, yonedaEquiv_symm_comp]
  exact glue_comp_pre s (f.mapElements.obj x)

private lemma glue_comp {B : SSet.{u}} (f : A ⟶ B)
    (s : (Functor.const K.Elements).obj A ⟶ Functor.Elements.π K ⋙ diagramCore Q)
    (t : (Functor.const K.Elements).obj B ⟶ Functor.Elements.π K ⋙ diagramCore Q)
    (h : ∀ x, f ≫ t.app x = s.app x) : glue s = f ≫ glue t := by
  refine glue_eq _ _ fun x ↦ ?_
  have he : f ≫ component t x = component s x := h x
  rw [Category.assoc, glue_comp_pre, ← Category.assoc, he]

/-- Every diagram is a vertex of the core of the functor simplicial set. -/
def vertex (f : K ⟶ Q) : Δ[0] ⟶ ((ihom K).obj Q).core :=
  yonedaEquiv.symm ⟨(ihomObj₀Equiv K Q).symm f, mem_core_obj_zero _⟩

lemma vertex_ι (f : K ⟶ Q) :
    vertex f ≫ ((ihom K).obj Q).core.ι = yonedaEquiv.symm ((ihomObj₀Equiv K Q).symm f) := by
  rw [vertex, yonedaEquiv_symm_comp]
  rfl

/-- Sections of the space of diagrams over the simplices of `K` are diagrams on `K`. -/
def sectionsEquiv (K Q : SSet.{u}) :
    ((Functor.const K.Elements).obj Δ[0] ⟶ Functor.Elements.π K ⋙ diagramCore Q) ≃ (K ⟶ Q) where
  toFun s := ihomObj₀Equiv K Q (yonedaEquiv (glue s))
  invFun f := restrict (vertex f)
  left_inv s := by
    apply glue_injective
    rw [glue_restrict, vertex_ι, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  right_inv f := by
    simp only [glue_restrict, vertex_ι, Equiv.apply_symm_apply]

private lemma ihomObj₀Equiv_symm_sectionsEquiv
    (s : (Functor.const K.Elements).obj Δ[0] ⟶ Functor.Elements.π K ⋙ diagramCore Q) :
    (ihomObj₀Equiv K Q).symm (sectionsEquiv K Q s) = yonedaEquiv (glue s) :=
  (ihomObj₀Equiv K Q).symm_apply_apply _

/-- The section of a diagram assigns its restriction to each simplex. -/
lemma sectionsEquiv_symm_app (f : K ⟶ Q) (x : K.Elements) :
    ((sectionsEquiv K Q).symm f).app x =
      (yonedaEquiv.symm ⟨(ihomObj₀Equiv (stdSimplex.obj x.obj.unop) Q).symm
        (yonedaEquiv.symm x.val ≫ f), mem_core_obj_zero _⟩ :
          Δ[0] ⟶ ((ihom (stdSimplex.obj x.obj.unop)).obj Q).core) := by
  change vertex f ≫ core.map ((pre (yonedaEquiv.symm x.val)).app Q) =
    vertex (yonedaEquiv.symm x.val ≫ f)
  rw [← cancel_mono ((ihom (stdSimplex.obj x.obj.unop)).obj Q).core.ι, Category.assoc,
    core.map_ι, ← Category.assoc, vertex_ι, vertex_ι, yonedaEquiv_symm_comp,
    pre_app_app_ihomObj₀Equiv_symm]

/-- Restricting a section along a simplicial map restricts its associated diagram. -/
lemma sectionsEquiv_naturality (f : L ⟶ K)
    (s : (Functor.const K.Elements).obj Δ[0] ⟶ Functor.Elements.π K ⋙ diagramCore Q) :
    sectionsEquiv L Q (Functor.whiskerLeft f.mapElements s) = f ≫ sectionsEquiv K Q s := by
  apply (ihomObj₀Equiv L Q).symm.injective
  rw [← pre_app_app_ihomObj₀Equiv_symm, ihomObj₀Equiv_symm_sectionsEquiv,
    ihomObj₀Equiv_symm_sectionsEquiv,
    glue_naturality f s, yonedaEquiv_comp]

/-- On a given simplex the associated diagram is the chosen member of the family. -/
lemma yonedaEquiv_symm_comp_sectionsEquiv
    (s : (Functor.const K.Elements).obj Δ[0] ⟶ Functor.Elements.π K ⋙ diagramCore Q)
    (x : K.Elements) :
    yonedaEquiv.symm x.val ≫ sectionsEquiv K Q s =
      ihomObj₀Equiv (stdSimplex.obj x.obj.unop) Q (yonedaEquiv (s.app x)).val := by
  change _ = ihomObj₀Equiv (stdSimplex.obj x.obj.unop) Q (yonedaEquiv (component s x)).val
  apply (ihomObj₀Equiv (stdSimplex.obj x.obj.unop) Q).symm.injective
  rw [← pre_app_app_ihomObj₀Equiv_symm, ihomObj₀Equiv_symm_sectionsEquiv,
    Equiv.symm_apply_apply, ← yonedaEquiv_comp, glue_comp_pre]
  rfl

/-- For a quasicategory, the assembled family takes values in the core: it suffices to
check equivalences on the restrictions to vertices. -/
private lemma range_glue_le_core [Q.Quasicategory]
    (s : (Functor.const K.Elements).obj A ⟶ Functor.Elements.π K ⋙ diagramCore Q) :
    Subcomplex.range (glue s) ≤ ((ihom K).obj Q).core := by
  rw [range_le_core_iff]
  intro a
  apply Edge.isEquivalence_of_forall_exists_map_pre
  intro x
  let z := K.elementsMk (op ⦋0⦌) x
  refine ⟨Δ[0], yonedaEquiv.symm x, yonedaEquiv (𝟙 _), yonedaEquiv_symm_app_id x,
    (Edge.edge_mem_core_iff _).mp ?_⟩
  rw [Edge.map_edge, Edge.mk'_edge, ← NatTrans.comp_app_apply, glue_comp_pre s z]
  exact ((component s z).app _ a).property

/-- Families of sections parameterized by any simplicial set `A` are maps from `A` to
the core of the functor quasicategory. -/
def sectionsCoreEquiv (K Q A : SSet.{u}) [Q.Quasicategory] :
    ((Functor.const K.Elements).obj A ⟶ Functor.Elements.π K ⋙ diagramCore Q) ≃
      (A ⟶ ((ihom K).obj Q).core) where
  toFun s := Subcomplex.lift (glue s) (range_glue_le_core s)
  invFun v := restrict v
  left_inv s := by
    apply glue_injective
    rw [glue_restrict, Subcomplex.lift_ι]
  right_inv v := by
    rw [← cancel_mono ((ihom K).obj Q).core.ι]
    simp only [Subcomplex.lift_ι, glue_restrict]

/-- Changing parameters acts on the associated family by precomposition. -/
lemma sectionsCoreEquiv_comp [Q.Quasicategory] {B : SSet.{u}} (f : A ⟶ B)
    (s : (Functor.const K.Elements).obj A ⟶ Functor.Elements.π K ⋙ diagramCore Q)
    (t : (Functor.const K.Elements).obj B ⟶ Functor.Elements.π K ⋙ diagramCore Q)
    (h : ∀ x, f ≫ t.app x = s.app x) :
    f ≫ sectionsCoreEquiv K Q B t = sectionsCoreEquiv K Q A s := by
  rw [← cancel_mono ((ihom K).obj Q).core.ι, Category.assoc]
  simp only [sectionsCoreEquiv, Equiv.coe_fn_mk, Subcomplex.lift_ι, glue_comp f s t h]

/-- At a point the two descriptions of sections agree. -/
lemma sectionsCoreEquiv_vertex [Q.Quasicategory]
    (s : (Functor.const K.Elements).obj Δ[0] ⟶ Functor.Elements.π K ⋙ diagramCore Q) :
    sectionsCoreEquiv K Q Δ[0] s = vertex (sectionsEquiv K Q s) := by
  rw [← cancel_mono ((ihom K).obj Q).core.ι, vertex_ι, ihomObj₀Equiv_symm_sectionsEquiv,
    Equiv.symm_apply_apply]
  exact Subcomplex.lift_ι _ (range_glue_le_core s)

/-- The family associated to a map into the core is given by restriction. -/
lemma sectionsCoreEquiv_symm_app [Q.Quasicategory] (v : A ⟶ ((ihom K).obj Q).core)
    (x : K.Elements) :
    ((sectionsCoreEquiv K Q A).symm v).app x =
      v ≫ core.map ((pre (yonedaEquiv.symm x.val)).app Q) := by
  rfl

/-- Restriction of families in the parameterized case. -/
lemma sectionsCoreEquiv_naturality [Q.Quasicategory] (f : L ⟶ K)
    (s : (Functor.const K.Elements).obj A ⟶ Functor.Elements.π K ⋙ diagramCore Q) :
    sectionsCoreEquiv L Q A (Functor.whiskerLeft f.mapElements s) =
      sectionsCoreEquiv K Q A s ≫ core.map ((pre f).app Q) := by
  rw [← cancel_mono ((ihom L).obj Q).core.ι, Category.assoc, core.map_ι]
  simp only [sectionsCoreEquiv, Equiv.coe_fn_mk, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
  exact glue_naturality f s

/-- A path of sections yields an isomorphism of diagrams in the homotopy category. -/
lemma nonempty_iso_sectionsEquiv [Q.Quasicategory]
    {s t : (Functor.const K.Elements).obj Δ[0] ⟶ Functor.Elements.π K ⋙ diagramCore Q}
    (H : (Functor.const K.Elements).obj Δ[1] ⟶ Functor.Elements.π K ⋙ diagramCore Q)
    (h₀ : ∀ x, stdSimplex.δ 1 ≫ H.app x = s.app x)
    (h₁ : ∀ x, stdSimplex.δ 0 ≫ H.app x = t.app x) :
    Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv K Q).symm (sectionsEquiv K Q s)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv K Q).symm (sectionsEquiv K Q t))) := by
  rw [ihomObj₀Equiv_symm_sectionsEquiv, ihomObj₀Equiv_symm_sectionsEquiv]
  apply HomotopyCategory.nonempty_iso_mk_iff.mpr
  refine ⟨Edge.mk (yonedaEquiv (glue H)) ?_ ?_, (Edge.edge_mem_core_iff _).mp ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← glue_comp _ s H h₀]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← glue_comp _ t H h₁]
  · exact range_glue_le_core H _ ⟨yonedaEquiv (𝟙 Δ[1]), rfl⟩

end SSet.diagramCore
