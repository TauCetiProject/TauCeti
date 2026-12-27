/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Nerves of functor categories

The evaluation functor `C × (C ⥤ D) ⥤ D` induces a comparison map
`N(C ⥤ D) ⟶ Fun(N C, N D)` from the nerve of the functor category to the internal hom of
nerves. It sends the vertex `F` to the vertex classifying `nerveMap F`.

Together with the isomorphisms in the homotopy category of a nerve given by isomorphisms of the
category, this turns a natural isomorphism `F ≅ G` into an isomorphism between the vertices
`nerveMap F` and `nerveMap G` of the homotopy category of `Fun(N C, N D)`.

## Main declarations

* `CategoryTheory.Iso.toNerveHomotopyCategory`: an isomorphism `a ≅ b` in `E` gives an
  isomorphism between the corresponding objects of the homotopy category of `nerve E`.
* `TauCeti.nerveFunctorCategoryToIhom`: the comparison map `N(C ⥤ D) ⟶ Fun(N C, N D)`.
* `TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm`: it sends the vertex `F` to the vertex
  classifying `nerveMap F`.
* `TauCeti.nerveFunctorCategoryToIhom_app_mk₁`: a natural transformation gives the
  edge of its nerve homotopy.
* `TauCeti.nerveFunctorCategoryToIhom_app_mk₁_evalAt`: evaluation at an object gives
  the edge of the corresponding component.
-/

public section

universe v u

open CategoryTheory MonoidalCategory Simplicial SSet

namespace CategoryTheory.Iso

variable {E : Type u} [Category.{v} E]

/-- An isomorphism `a ≅ b` in a category `E` gives an isomorphism between the corresponding
objects of the homotopy category of the nerve of `E`. -/
noncomputable def toNerveHomotopyCategory {a b : E} (u : a ≅ b) :
    HomotopyCategory.mk (X := nerve E) (nerveEquiv.symm a) ≅ .mk (nerveEquiv.symm b) where
  hom := HomotopyCategory.homMk (nerve.edgeMk u.hom)
  inv := HomotopyCategory.homMk (nerve.edgeMk u.inv)
  hom_inv_id := (HomotopyCategory.homMk_comp_homMk
    ((nerve.nonempty_compStruct_iff u.hom u.inv (𝟙 a)).2 u.hom_inv_id).some).trans
      ((congrArg HomotopyCategory.homMk (nerve.edgeMk_id a)).trans (HomotopyCategory.homMk_id _))
  inv_hom_id := (HomotopyCategory.homMk_comp_homMk
    ((nerve.nonempty_compStruct_iff u.inv u.hom (𝟙 b)).2 u.inv_hom_id).some).trans
      ((congrArg HomotopyCategory.homMk (nerve.edgeMk_id b)).trans (HomotopyCategory.homMk_id _))

@[simp]
lemma toNerveHomotopyCategory_hom {a b : E} (u : a ≅ b) :
    u.toNerveHomotopyCategory.hom = HomotopyCategory.homMk (nerve.edgeMk u.hom) := (rfl)

@[simp]
lemma toNerveHomotopyCategory_inv {a b : E} (u : a ≅ b) :
    u.toNerveHomotopyCategory.inv = HomotopyCategory.homMk (nerve.edgeMk u.inv) := (rfl)

end CategoryTheory.Iso

namespace TauCeti

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

variable (C D) in
/-- The comparison map `N(C ⥤ D) ⟶ Fun(N C, N D)`, adjoint to the nerve of the evaluation
functor `C × (C ⥤ D) ⥤ D`. -/
noncomputable def nerveFunctorCategoryToIhom : nerve (C ⥤ D) ⟶ (ihom (nerve C)).obj (nerve D) :=
  (Functor.functorHomEquiv _ _ _).symm
    { app _ Φ := ↾fun c ↦ c.prod' Φ ⋙ evaluationUncurried C D
      naturality _ _ := rfl }

/-- The comparison map `N(C ⥤ D) ⟶ Fun(N C, N D)` sends the vertex `F` to the vertex
classifying `nerveMap F`. -/
@[simp]
lemma nerveFunctorCategoryToIhom_app_nerveEquiv_symm (F : C ⥤ D) :
    (nerveFunctorCategoryToIhom C D).app (Opposite.op ⦋0⦌) (nerveEquiv.symm F) =
      unitHomEquiv _ (Functor.natTransEquiv.symm (nerveMap F)) := by
  refine Functor.functorHom_ext fun n f ↦ ConcreteCategory.hom_ext _ _ fun c ↦
    CategoryTheory.Functor.ext (F := c.prod' ((nerve (C ⥤ D)).map f (nerveEquiv.symm F)) ⋙
      evaluationUncurried C D) (G := c ⋙ F) (fun _ ↦ rfl) (fun i j g ↦ ?_)
  -- The simplex of `N(C ⥤ D)` is constant at `F`, so its edges are identities.
  exact (Category.id_comp (F.map (c.map g) ≫ 𝟙 _)).symm

/-- The comparison sends the edge of a natural transformation to the edge of its nerve
homotopy in the internal hom. -/
@[simp]
lemma nerveFunctorCategoryToIhom_app_mk₁ {F G : C ⥤ D} (η : F ⟶ G) :
    (nerveFunctorCategoryToIhom C D).app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ η) =
      ((ihomEdgeEquiv (nerveMap F) (nerveMap G)).symm η.nerveHomotopy).edge := by
  rw [ihomEdgeEquiv_symm_apply_edge]
  refine Functor.functorHom_ext fun n f ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_
  let a := (Δ[1] : SSet.{max u v}).map f (SSet.yonedaEquiv (𝟙 Δ[1]))
  refine Eq.trans ?_ (η.nerveHomotopy_h_app (m := n) (c, a)).symm
  let s := (stdSimplex.asOrderHom a).monotone.functor
  let t := s ⋙ ComposableArrows.mk₁ η
  -- The two evaluations use opposite orders for the two factors of the cylinder.
  exact CategoryTheory.Functor.ext (F := c.prod' t ⋙ evaluationUncurried C D)
    (G := s.prod' c ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ η))
    (fun _ ↦ rfl) (fun _ _ g ↦ by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact (t.map g).naturality (c.map g))

/-- At each object, the image of the edge of a natural transformation evaluates to the edge
of its component. -/
lemma nerveFunctorCategoryToIhom_app_mk₁_evalAt {F G : C ⥤ D} (η : F ⟶ G) (x : C) :
    (evalAt (nerveEquiv.symm x) (nerve D)).app _
      ((nerveFunctorCategoryToIhom C D).app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ η)) =
        (nerve.edgeMk (η.app x)).edge := by
  -- The comparison itself simplifies first, so this is a rewrite lemma.
  rw [nerveFunctorCategoryToIhom_app_mk₁, ← Edge.map_edge]
  refine (ihomEdgeEquiv_symm_map_evalAt_edge (nerve C) η.nerveHomotopy (nerveEquiv.symm x)).trans ?_
  rw [SSet.yonedaEquiv_comp]
  refine (congrArg (fun z ↦ η.nerveHomotopy.h.app _ z)
    (yonedaEquiv_lift_const_id (X := nerve C) (nerveEquiv.symm x))).trans ?_
  exact η.nerveHomotopy_h_app_verticalEdge x

end TauCeti
