/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialObject.Op
public import TauCeti.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Data.Set.SymmDiff

/-!
# Reversal of selected simplicial directions

For any type of directions, a subset with decidable membership and any target category,
`multisimplicialOp` reverses the chosen directions by precomposition. The degree tuple
is unchanged, so in particular the vertices are unchanged. The theorem
`multisimplicialOp_comp_self` gives the involution law. Reversing no directions gives the identity.
Two successive reversals select the symmetric difference of their directions,
which is the union for disjoint selections.
The reversal defines a self-equivalence with identity components for the unit and counit.
Evaluation at a selected coordinate gives
ordinary simplex reversal there. Evaluation at any other coordinate is unchanged.
For a diagram pulled back along a selected coordinate, the comparison with ordinary
simplicial reversal has components given by `SimplicialObject.opObjIso`. For one direction,
this specializes to the comparison along `Pi.uniqueEquivalence`.
When a diagram of categories admits partial adjoints along the directions in `J`,
taking those adjoints reverses the selected edges. The resulting diagram is indexed
by `X^{op_J}`, the reversal constructed here.

## References

* Y. Liu and W. Zheng, *Enhanced six operations and base change theorem for higher
  Artin stacks*, arXiv:1211.5948v4, Proposition 2.2.4 and Remark 2.2.5.
  These results use `X^{op_J}` for partial left and right adjoints, respectively.
  This file proves the reversal laws only.
* Mathlib's `SimplexCategory.rev` and `SimplicialObject.opFunctor` for one direction.
-/

public section

open CategoryTheory Opposite
open scoped symmDiff

namespace TauCeti.Multisimplicial

variable {I : Type*} (J : Set I) [DecidablePred (· ∈ J)]

/-- Reverse the simplex maps in the directions in `J`. -/
-- The map involution uses the definitional equality of the source and target degrees.
@[expose, implicit_reducible]
def multisimplicialRev : (I → SimplexCategoryᵒᵖ) ⥤ (I → SimplexCategoryᵒᵖ) :=
  Functor.pi fun i => {
    obj := id
    map := fun f => if i ∈ J then (SimplexCategory.rev.map f.unop).op else f
    map_id := by
      intro n
      by_cases hi : i ∈ J <;> simp [hi]
    map_comp := by
      intro n m k f g
      by_cases hi : i ∈ J <;> simp [hi] }

/-- Reversal fixes the degree tuple. -/
@[simp] lemma multisimplicialRev_obj (n : I → SimplexCategoryᵒᵖ) :
    (multisimplicialRev J).obj n = n := by
  rfl

/-- The component at `i` is reversed exactly when `i` belongs to `J`. -/
@[simp] lemma multisimplicialRev_map_apply {n m : I → SimplexCategoryᵒᵖ} (f : n ⟶ m) (i : I) :
    ((multisimplicialRev J).map f) i =
      if i ∈ J then (SimplexCategory.rev.map (f i).unop).op else f i := by
  rfl

/-- Reversing the same directions twice fixes each simplex map. -/
@[simp] lemma multisimplicialRev_map_multisimplicialRev_map
    {n m : I → SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    (multisimplicialRev J).map ((multisimplicialRev J).map f) = f := by
  apply Pi.ext
  intro i
  -- State the two coordinate actions at the original degree to avoid transports.
  let reverse (g : n i ⟶ m i) := if i ∈ J then (SimplexCategory.rev.map g.unop).op else g
  have involution : reverse (reverse (f i)) = f i := by
    by_cases hi : i ∈ J <;> simp [reverse, hi]
  exact involution

/-- Reversing the same directions twice is the identity functor on degree tuples. -/
@[simp] lemma multisimplicialRev_comp_self :
    multisimplicialRev J ⋙ multisimplicialRev J = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro n m f
  -- The object function is definitionally the identity, so both transports are identities.
  exact (multisimplicialRev_map_multisimplicialRev_map J f).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Reversing no directions is the identity functor on degree tuples. -/
@[simp] lemma multisimplicialRev_empty [DecidablePred (· ∈ (∅ : Set I))] :
    multisimplicialRev (∅ : Set I) = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro n m f
  have h : (multisimplicialRev (∅ : Set I)).map f = f := by
    apply Pi.ext
    intro i
    exact (multisimplicialRev_map_apply _ f i).trans (ite_eq_right (Set.notMem_empty i))
  -- The degree tuple is definitionally unchanged.
  exact h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Two reversals act in precisely the directions selected once. -/
lemma multisimplicialRev_comp (K : Set I) [DecidablePred (· ∈ K)]
    [DecidablePred (· ∈ J ∆ K)] :
    multisimplicialRev J ⋙ multisimplicialRev K = multisimplicialRev (J ∆ K) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro n m f
  -- Both functors fix the degrees definitionally, so the transports are identities.
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  apply Pi.ext
  intro i
  -- Keep the two actions at the original degree to avoid transports.
  let reverse (L : Set I) [DecidablePred (· ∈ L)] (g : n i ⟶ m i) :=
    if i ∈ L then (SimplexCategory.rev.map g.unop).op else g
  change reverse K (reverse J (f i)) = reverse (J ∆ K) (f i)
  by_cases hj : i ∈ J <;> by_cases hk : i ∈ K <;>
    simp [reverse, Set.mem_symmDiff, hj, hk]

/-- For disjoint selections the two reversals act in their union. -/
lemma multisimplicialRev_comp_of_disjoint (K : Set I) [DecidablePred (· ∈ K)]
    [DecidablePred (· ∈ J ∪ K)] (h : Disjoint J K) :
    multisimplicialRev J ⋙ multisimplicialRev K = multisimplicialRev (J ∪ K) := by
  have he : J ∆ K = J ∪ K := h.symmDiff_eq_sup
  let inst : DecidablePred (· ∈ J ∆ K) := he.symm ▸ (inferInstance : DecidablePred (· ∈ J ∪ K))
  refine (multisimplicialRev_comp J K).trans ?_
  congr 1

variable (C : Type*) [Category* C]

/-- Precompose a multisimplicial object with reversal in the directions in `J`. -/
-- Double evaluation of the diagram unit and counit requires unchanged degrees.
@[expose, implicit_reducible, simps!]
def multisimplicialOp : ((I → SimplexCategoryᵒᵖ) ⥤ C) ⥤ ((I → SimplexCategoryᵒᵖ) ⥤ C) :=
  (Functor.whiskeringLeft _ _ C).obj (multisimplicialRev J)

/-- Reversing the same directions twice gives the identity functor on diagrams. -/
@[simp] lemma multisimplicialOp_comp_self :
    multisimplicialOp J C ⋙ multisimplicialOp J C = 𝟭 _ := by
  rw [multisimplicialOp, ← Functor.whiskeringLeft_obj_comp, multisimplicialRev_comp_self,
    Functor.whiskeringLeft_obj_id]

/-- Successive diagram reversals select the symmetric difference. -/
lemma multisimplicialOp_comp (K : Set I) [DecidablePred (· ∈ K)]
    [DecidablePred (· ∈ J ∆ K)] :
    multisimplicialOp J C ⋙ multisimplicialOp K C = multisimplicialOp (J ∆ K) C := by
  -- Precomposition reverses the order of the indexing functors.
  have he : J ∆ K = K ∆ J := symmDiff_comm J K
  let inst : DecidablePred (· ∈ K ∆ J) :=
    he ▸ (inferInstance : DecidablePred (· ∈ J ∆ K))
  unfold multisimplicialOp
  rw [← Functor.whiskeringLeft_obj_comp,
    multisimplicialRev_comp K J]
  congr 2
  exact he.symm

/-- Successive diagram reversals in disjoint directions select their union. -/
lemma multisimplicialOp_comp_of_disjoint (K : Set I) [DecidablePred (· ∈ K)]
    [DecidablePred (· ∈ J ∪ K)] (h : Disjoint J K) :
    multisimplicialOp J C ⋙ multisimplicialOp K C = multisimplicialOp (J ∪ K) C := by
  -- Precomposition reverses the order of the indexing functors.
  have he : J ∪ K = K ∪ J := Set.union_comm J K
  let inst : DecidablePred (· ∈ K ∪ J) :=
    he ▸ (inferInstance : DecidablePred (· ∈ J ∪ K))
  unfold multisimplicialOp
  rw [← Functor.whiskeringLeft_obj_comp,
    multisimplicialRev_comp_of_disjoint K J h.symm]
  congr 2
  exact he.symm

/-- Reversing the same directions twice fixes each multisimplicial object. -/
@[simp] lemma multisimplicialOp_obj_multisimplicialOp_obj (X : (I → SimplexCategoryᵒᵖ) ⥤ C) :
    (multisimplicialOp J C).obj ((multisimplicialOp J C).obj X) = X :=
  Functor.congr_obj (multisimplicialOp_comp_self J C) X

/-- Reversing no directions is the identity functor on multisimplicial diagrams. -/
@[simp] lemma multisimplicialOp_empty [DecidablePred (· ∈ (∅ : Set I))] :
    multisimplicialOp (∅ : Set I) C = 𝟭 _ := by
  rw [multisimplicialOp, multisimplicialRev_empty, Functor.whiskeringLeft_obj_id]

/-- The indexing reversal is involutive up to natural isomorphism. -/
def multisimplicialRevCompSelfIso :
    multisimplicialRev J ⋙ multisimplicialRev J ≅ 𝟭 _ :=
  NatIso.ofComponents (fun n => Iso.refl n) (by
    intro n m f
    -- Reversal leaves the degree tuple definitionally unchanged, so both Iso.refl
    -- components are identities at the original degrees.
    exact (Category.comp_id _).trans
      ((multisimplicialRev_map_multisimplicialRev_map J f).trans (Category.id_comp f).symm))

/-- The comparison acts by the identity at each degree. -/
@[simp] lemma multisimplicialRevCompSelfIso_hom_app
    (n : I → SimplexCategoryᵒᵖ) :
    (multisimplicialRevCompSelfIso J).hom.app n = 𝟙 n := by
  rfl

/-- The inverse comparison acts by the identity at each degree. -/
@[simp] lemma multisimplicialRevCompSelfIso_inv_app
    (n : I → SimplexCategoryᵒᵖ) :
    (multisimplicialRevCompSelfIso J).inv.app n = 𝟙 n := by
  rfl

/-- Reversal of the selected coordinates as a self-equivalence. -/
-- Its functor and inverse must reduce to reversal in the diagram equivalence below.
@[expose, implicit_reducible, simps]
def multisimplicialRevEquivalence :
    (I → SimplexCategoryᵒᵖ) ≌ (I → SimplexCategoryᵒᵖ) where
  functor := multisimplicialRev J
  inverse := multisimplicialRev J
  unitIso := (multisimplicialRevCompSelfIso J).symm
  counitIso := multisimplicialRevCompSelfIso J
  functor_unitIso_comp n := by
    simp only [Iso.symm_hom, multisimplicialRevCompSelfIso_inv_app,
      multisimplicialRevCompSelfIso_hom_app]
    -- The reversed degree is definitionally n, so the counit is the identity at n.
    exact (Category.comp_id _).trans ((multisimplicialRev J).map_id n)

/-- Reversal of the selected coordinates is an equivalence of indexing categories. -/
instance : (multisimplicialRev J).IsEquivalence :=
  (multisimplicialRevEquivalence J).isEquivalence_functor

/-- Reversal of the selected directions as a self-equivalence on diagrams. -/
-- Its functors must reduce at each degree to type the identity components below.
@[expose, implicit_reducible]
def multisimplicialOpEquivalence :
    ((I → SimplexCategoryᵒᵖ) ⥤ C) ≌ ((I → SimplexCategoryᵒᵖ) ⥤ C) :=
  (multisimplicialRevEquivalence J).congrLeft (E := C)

/-- The forward functor reverses the selected directions. -/
@[simp] lemma multisimplicialOpEquivalence_functor :
    (multisimplicialOpEquivalence J C).functor = multisimplicialOp J C := by
  rfl

/-- The inverse reverses the same directions. -/
@[simp] lemma multisimplicialOpEquivalence_inverse :
    (multisimplicialOpEquivalence J C).inverse = multisimplicialOp J C := by
  rfl

/-- The unit acts by the identity at every degree. -/
@[simp] lemma multisimplicialOpEquivalence_unitIso_hom_app_app
    (X : (I → SimplexCategoryᵒᵖ) ⥤ C) (n : I → SimplexCategoryᵒᵖ) :
    ((multisimplicialOpEquivalence J C).unitIso.hom.app X).app n = 𝟙 (X.obj n) := by
  -- For all four formulas, congrLeft reduces the unit to the inverse of
  -- funInvIdAssoc and the counit to invFunIdAssoc. The indexing unit is
  -- the symmetric comparison and the indexing counit is the comparison itself.
  exact (Equivalence.funInvIdAssoc_inv_app (multisimplicialRevEquivalence J) X n).trans
    ((congrArg X.map (multisimplicialRevCompSelfIso_inv_app J n)).trans (X.map_id n))

/-- The inverse unit acts by the identity at every degree. -/
@[simp] lemma multisimplicialOpEquivalence_unitIso_inv_app_app
    (X : (I → SimplexCategoryᵒᵖ) ⥤ C) (n : I → SimplexCategoryᵒᵖ) :
    ((multisimplicialOpEquivalence J C).unitIso.inv.app X).app n = 𝟙 (X.obj n) := by
  exact (Equivalence.funInvIdAssoc_hom_app (multisimplicialRevEquivalence J) X n).trans
    ((congrArg X.map (multisimplicialRevCompSelfIso_hom_app J n)).trans (X.map_id n))

/-- The counit acts by the identity at every degree. -/
@[simp] lemma multisimplicialOpEquivalence_counitIso_hom_app_app
    (X : (I → SimplexCategoryᵒᵖ) ⥤ C) (n : I → SimplexCategoryᵒᵖ) :
    ((multisimplicialOpEquivalence J C).counitIso.hom.app X).app n = 𝟙 (X.obj n) := by
  exact (Equivalence.invFunIdAssoc_hom_app (multisimplicialRevEquivalence J) X n).trans
    ((congrArg X.map (multisimplicialRevCompSelfIso_hom_app J n)).trans (X.map_id n))

/-- The inverse counit acts by the identity at every degree. -/
@[simp] lemma multisimplicialOpEquivalence_counitIso_inv_app_app
    (X : (I → SimplexCategoryᵒᵖ) ⥤ C) (n : I → SimplexCategoryᵒᵖ) :
    ((multisimplicialOpEquivalence J C).counitIso.inv.app X).app n = 𝟙 (X.obj n) := by
  exact (Equivalence.invFunIdAssoc_inv_app (multisimplicialRevEquivalence J) X n).trans
    ((congrArg X.map (multisimplicialRevCompSelfIso_inv_app J n)).trans (X.map_id n))

/-- Reversal of the selected directions is an equivalence of diagram categories. -/
instance : (multisimplicialOp J C).IsEquivalence :=
  (multisimplicialOpEquivalence J C).isEquivalence_functor

/-- Evaluation in a selected direction gives ordinary simplex reversal. -/
def multisimplicialRevEvalMemIso (i : I) (hi : i ∈ J) :
    multisimplicialRev J ⋙ Pi.eval (fun _ => SimplexCategoryᵒᵖ) i ≅
      Pi.eval (fun _ => SimplexCategoryᵒᵖ) i ⋙ SimplexCategory.rev.op :=
  NatIso.ofComponents (fun n => Iso.refl (n i)) (by
    intro n m f
    -- Both composites evaluate the same degree, so the components are identities.
    let a : n i ⟶ m i := (multisimplicialRev J).map f i
    let b : n i ⟶ m i := (SimplexCategory.rev.map (f i).unop).op
    have hab : a = b :=
      (multisimplicialRev_map_apply J f i).trans (ite_eq_left hi)
    exact (Category.comp_id a).trans (hab.trans (Category.id_comp b).symm))

/-- The comparison acts by the identity at each degree. -/
@[simp] lemma multisimplicialRevEvalMemIso_hom_app (i : I) (hi : i ∈ J)
    (n : I → SimplexCategoryᵒᵖ) :
    (multisimplicialRevEvalMemIso J i hi).hom.app n = 𝟙 (n i) := by
  rfl

/-- The inverse comparison acts by the identity at each degree. -/
@[simp] lemma multisimplicialRevEvalMemIso_inv_app (i : I) (hi : i ∈ J)
    (n : I → SimplexCategoryᵒᵖ) :
    (multisimplicialRevEvalMemIso J i hi).inv.app n = 𝟙 (n i) := by
  rfl

/-- Evaluation in a direction outside the selection is unchanged. -/
def multisimplicialRevEvalNotMemIso (i : I) (hi : i ∉ J) :
    multisimplicialRev J ⋙ Pi.eval (fun _ => SimplexCategoryᵒᵖ) i ≅
      Pi.eval (fun _ => SimplexCategoryᵒᵖ) i :=
  NatIso.ofComponents (fun n => Iso.refl (n i)) (by
    intro n m f
    -- Both composites evaluate the same degree, so the components are identities.
    let a : n i ⟶ m i := (multisimplicialRev J).map f i
    let b : n i ⟶ m i := f i
    have hab : a = b :=
      (multisimplicialRev_map_apply J f i).trans (ite_eq_right hi)
    exact (Category.comp_id a).trans (hab.trans (Category.id_comp b).symm))

/-- The comparison acts by the identity at each degree. -/
@[simp] lemma multisimplicialRevEvalNotMemIso_hom_app (i : I) (hi : i ∉ J)
    (n : I → SimplexCategoryᵒᵖ) :
    (multisimplicialRevEvalNotMemIso J i hi).hom.app n = 𝟙 (n i) := by
  rfl

/-- The inverse comparison acts by the identity at each degree. -/
@[simp] lemma multisimplicialRevEvalNotMemIso_inv_app (i : I) (hi : i ∉ J)
    (n : I → SimplexCategoryᵒᵖ) :
    (multisimplicialRevEvalNotMemIso J i hi).inv.app n = 𝟙 (n i) := by
  rfl

/-- Pulling a simplicial diagram back along evaluation at a selected coordinate
intertwines ordinary reversal with reversal in the selected directions. -/
def multisimplicialOpEvalMemIso (i : I) (hi : i ∈ J) :
    SimplicialObject.opFunctor (C := C) ⋙
      (Functor.whiskeringLeft _ _ C).obj (Pi.eval (fun _ => SimplexCategoryᵒᵖ) i) ≅
    (Functor.whiskeringLeft _ _ C).obj (Pi.eval (fun _ => SimplexCategoryᵒᵖ) i) ⋙
      multisimplicialOp J C :=
  (Functor.whiskeringLeftObjCompIso _ _).symm ≪≫
    (Functor.whiskeringLeft _ _ C).mapIso (multisimplicialRevEvalMemIso J i hi).symm ≪≫
    Functor.whiskeringLeftObjCompIso _ _

/-- The comparison at a selected coordinate has component `SimplicialObject.opObjIso.hom`. -/
@[simp] lemma multisimplicialOpEvalMemIso_hom_app_app (i : I) (hi : i ∈ J)
    (X : SimplicialObject C) (n : I → SimplexCategoryᵒᵖ) :
    ((multisimplicialOpEvalMemIso J C i hi).hom.app X).app n =
      (SimplicialObject.opObjIso (X := X) (n := n i)).hom := by
  -- The whiskering comparisons and opObjIso have identity components at this degree.
  exact (Category.id_comp _).trans ((Category.comp_id _).trans
    ((congrArg X.map (multisimplicialRevEvalMemIso_inv_app J i hi n)).trans (X.map_id (n i))))

/-- The inverse at a selected coordinate has component `SimplicialObject.opObjIso.inv`. -/
@[simp] lemma multisimplicialOpEvalMemIso_inv_app_app (i : I) (hi : i ∈ J)
    (X : SimplicialObject C) (n : I → SimplexCategoryᵒᵖ) :
    ((multisimplicialOpEvalMemIso J C i hi).inv.app X).app n =
      (SimplicialObject.opObjIso (X := X) (n := n i)).inv := by
  -- The inverse has the same identity components in the opposite order.
  exact (Category.comp_id _).trans ((Category.id_comp _).trans
    ((congrArg X.map (multisimplicialRevEvalMemIso_hom_app J i hi n)).trans (X.map_id (n i))))

/-- Under precomposition with evaluation, ordinary reversal agrees with reversal in
the unique direction. -/
def multisimplicialOpSingleDirectionIso [Unique I] [DecidablePred (· ∈ (Set.univ : Set I))] :
    SimplicialObject.opFunctor (C := C) ⋙
      (Functor.whiskeringLeft _ _ C).obj
        (Pi.uniqueEquivalence (fun _ : I => SimplexCategoryᵒᵖ)).functor ≅
    (Functor.whiskeringLeft _ _ C).obj
        (Pi.uniqueEquivalence (fun _ : I => SimplexCategoryᵒᵖ)).functor ⋙
      multisimplicialOp Set.univ C :=
  multisimplicialOpEvalMemIso (Set.univ : Set I) C default (Set.mem_univ _)

/-- The comparison has component `SimplicialObject.opObjIso.hom` at each degree. -/
@[simp] lemma multisimplicialOpSingleDirectionIso_hom_app_app
    [Unique I] [DecidablePred (· ∈ (Set.univ : Set I))]
    (X : SimplicialObject C)
    (n : I → SimplexCategoryᵒᵖ) :
    ((multisimplicialOpSingleDirectionIso (I := I) C).hom.app X).app n =
      (SimplicialObject.opObjIso (X := X) (n := n default)).hom :=
  multisimplicialOpEvalMemIso_hom_app_app Set.univ C default (Set.mem_univ _) X n

/-- The inverse comparison has component `SimplicialObject.opObjIso.inv` at each degree. -/
@[simp] lemma multisimplicialOpSingleDirectionIso_inv_app_app
    [Unique I] [DecidablePred (· ∈ (Set.univ : Set I))]
    (X : SimplicialObject C)
    (n : I → SimplexCategoryᵒᵖ) :
    ((multisimplicialOpSingleDirectionIso (I := I) C).inv.app X).app n =
      (SimplicialObject.opObjIso (X := X) (n := n default)).inv :=
  multisimplicialOpEvalMemIso_inv_app_app Set.univ C default (Set.mem_univ _) X n

end TauCeti.Multisimplicial
