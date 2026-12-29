/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.HeteroMap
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
* `CategoryTheory.ComposableArrows.nerveFunctorCategoryToIhom_app_app_apply`:
    the formula on arbitrary simplices.
* `TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm`: it sends the vertex `F` to the vertex
  classifying `nerveMap F`.
* `CategoryTheory.NatTrans.nerveFunctorCategoryToIhom_app_mk₁`: a natural transformation gives the
  edge of its nerve homotopy.
* `TauCeti.nerveFunctorCategoryToIhom_evalAt`: evaluation at a vertex is the nerve of
  evaluation at the corresponding object.
* `CategoryTheory.NatTrans.evalAt_app_nerveFunctorCategoryToIhom_app_mk₁`:
    evaluation at an object gives
  the edge of the corresponding component.
-/

public section

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet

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

/-- On a simplex `Φ`, the comparison evaluates the pullback of `Φ` along `f` at `c`. -/
lemma _root_.CategoryTheory.ComposableArrows.nerveFunctorCategoryToIhom_app_app_apply
    {m n : SimplexCategoryᵒᵖ} (Φ : (nerve (C ⥤ D)).obj m)
    (f : m ⟶ n) (c : (nerve C).obj n) :
    ((nerveFunctorCategoryToIhom C D).app m Φ).app n f c =
      c.prod' ((nerve (C ⥤ D)).map f Φ) ⋙ evaluationUncurried C D :=
  (rfl)

/-- The comparison map `N(C ⥤ D) ⟶ Fun(N C, N D)` sends the vertex `F` to the vertex
classifying `nerveMap F`. -/
@[simp]
lemma nerveFunctorCategoryToIhom_app_nerveEquiv_symm (F : C ⥤ D) :
    (nerveFunctorCategoryToIhom C D).app (Opposite.op ⦋0⦌) (nerveEquiv.symm F) =
      unitHomEquiv _ (Functor.natTransEquiv.symm (nerveMap F)) := by
  refine Functor.functorHom_ext fun n f ↦ ConcreteCategory.hom_ext _ _ fun c ↦
    (ComposableArrows.nerveFunctorCategoryToIhom_app_app_apply _ f c).trans <|
    CategoryTheory.Functor.ext
      (F := c.prod' ((nerve (C ⥤ D)).map f (nerveEquiv.symm F)) ⋙ evaluationUncurried C D)
      (G := c ⋙ F) (fun _ ↦ rfl) (fun i j g ↦ ?_)
  -- The simplex of `N(C ⥤ D)` is constant at `F`, so its edges are identities.
  exact (Category.id_comp (F.map (c.map g) ≫ 𝟙 _)).symm

/-- The comparison sends the edge of a natural transformation to the edge of its nerve
homotopy in the internal hom. -/
@[simp]
lemma _root_.CategoryTheory.NatTrans.nerveFunctorCategoryToIhom_app_mk₁ {F G : C ⥤ D} (η : F ⟶ G) :
    (nerveFunctorCategoryToIhom C D).app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ η) =
      ((ihomEdgeEquiv (nerveMap F) (nerveMap G)).symm η.nerveHomotopy).edge := by
  rw [ihomEdgeEquiv_symm_apply_edge]
  refine Functor.functorHom_ext fun n f ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_
  let a := (Δ[1] : SSet.{max u v}).map f (SSet.yonedaEquiv (𝟙 Δ[1]))
  refine (ComposableArrows.nerveFunctorCategoryToIhom_app_app_apply
    (C := C) (D := D) (m := Opposite.op ⦋1⦌)
    (ComposableArrows.mk₁ η) f c).trans ?_
  -- The Yoneda image of the curried homotopy evaluates at f by applying the
  -- cylinder map to c and the pullback a of the identity simplex.
  refine Eq.trans ?_ (η.nerveHomotopy_h_app (m := n) (c, a)).symm
  let s := (stdSimplex.asOrderHom a).monotone.functor
  let t := s ⋙ ComposableArrows.mk₁ η
  -- Pullback of mk₁ η along f is precomposition by s, giving t.
  -- The two evaluations use opposite orders for the two factors of the cylinder.
  exact CategoryTheory.Functor.ext (F := c.prod' t ⋙ evaluationUncurried C D)
    (G := s.prod' c ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ η))
    (fun _ ↦ rfl) (fun _ _ g ↦ by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact (t.map g).naturality (c.map g))

/-- Evaluation at the vertex corresponding to `x` agrees in every degree with the nerve
of the evaluation functor at `x`. -/
@[reassoc (attr := simp)]
lemma nerveFunctorCategoryToIhom_evalAt (x : C) :
    nerveFunctorCategoryToIhom C D ≫ evalAt (nerveEquiv.symm x) (nerve D) =
      nerveMapMax ((evaluation C D).obj x) := by
  refine (congrArg (fun k : (ihom (nerve C)).obj (nerve D) ⟶ nerve D ↦
    nerveFunctorCategoryToIhom C D ≫ k)
    (evalAt_eq (K := nerve C) (nerveEquiv.symm x) (nerve D))).trans ?_
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro Φ
  rw [nerveMapMax_app]
  -- The lift pairs the degenerate simplex at x with the comparison at Φ.
  -- Internal evaluation applies that comparison at the identity of n.
  -- The degenerate simplex is definitionally the constant functor at x.
  let c := (Functor.const (Fin (n.unop.len + 1))).obj x
  have heval :
      (nerveFunctorCategoryToIhom C D ≫ lift (const (nerveEquiv.symm x)) (𝟙 _) ≫
        (ihom.ev _).app _).app n Φ =
      ((nerveFunctorCategoryToIhom C D).app n Φ).app n (𝟙 n) c := (rfl)
  refine heval.trans <| (ComposableArrows.nerveFunctorCategoryToIhom_app_app_apply
    Φ (𝟙 n) c).trans ?_
  have hid : (nerve (C ⥤ D)).map (𝟙 n) Φ = Φ := by
    rw [(nerve (C ⥤ D)).map_id n, ConcreteCategory.id_apply]
  refine (congrArg (fun s : (nerve (C ⥤ D)).obj n ↦
    c.prod' s ⋙ evaluationUncurried C D) hid).trans ?_
  -- evaluationUncurried is the uncurrying of evaluation, and mapComposableArrows
  -- acts on objects by postcomposition.
  exact Functor.const_obj_prod'_comp_uncurry_obj (evaluation C D) x Φ

/-- At each object, the image of the edge of a natural transformation evaluates to the edge
of its component. -/
lemma _root_.CategoryTheory.NatTrans.evalAt_app_nerveFunctorCategoryToIhom_app_mk₁
    {F G : C ⥤ D} (η : F ⟶ G) (x : C) :
    (evalAt (nerveEquiv.symm x) (nerve D)).app _
      ((nerveFunctorCategoryToIhom C D).app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ η)) =
        (nerve.edgeMk (η.app x)).edge := by
  let n := Opposite.op ⦋1⦌
  let f := nerveFunctorCategoryToIhom C D
  let g := evalAt (K := nerve C) (nerveEquiv.symm x) (nerve D)
  let a := ComposableArrows.mk₁ η
  have heval := congrArg (fun (k : nerve (C ⥤ D) ⟶ nerve D) ↦ k.app n a)
    (nerveFunctorCategoryToIhom_evalAt (D := D) x)
  have hmap := nerveMapMax_app ((evaluation C D).obj x) (n := n) a
  rw [nerve.edgeMk_edge]
  -- The map of evaluation at x is definitionally the component at x.
  exact (NatTrans.comp_app_apply f g n a).symm.trans (heval.trans
    (hmap.trans (((evaluation C D).obj x).mapComposableArrows_obj_mk₁ η)))

end TauCeti
