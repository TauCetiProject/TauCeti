/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Span

/-!
# Reversal of correspondences

When all right legs are allowed, reversal of intervals exchanges the two kinds of
coordinate edges and transposes the Cartesian rectangles. It gives an isomorphism of
simplicial sets between the opposite of the correspondence construction and itself.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace SSet.corr

variable {C : SSet.{u}} {m n : SimplexCategory}

/-- Reverse the numbering and interchange the endpoints of each interval. -/
def reverseShape (n : SimplexCategory) : shape.{u}.obj n ⟶ shape.obj n :=
  nerveMap (Monotone.functor (show Monotone (fun x : Index n ↦
    interval (n := n) (OrderDual.ofDual x.down).snd.rev (OrderDual.ofDual x.down).fst.rev
      (Fin.rev_le_rev.mpr (OrderDual.ofDual x.down).fst_le_snd)) from
    fun _ _ h ↦ ⟨Fin.rev_le_rev.mpr h.2, Fin.rev_le_rev.mpr h.1⟩))

@[reassoc (attr := simp)]
lemma reverseShape_twice (n : SimplexCategory) :
    reverseShape.{u} n ≫ reverseShape n = 𝟙 _ := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  apply ULift.ext
  apply OrderDual.ofDual.injective
  apply NonemptyInterval.toProd_injective
  exact Prod.ext (Fin.rev_rev _) (Fin.rev_rev _)

@[reassoc]
lemma shape_map_reverseShape (θ : m ⟶ n) :
    shape.{u}.map θ ≫ reverseShape n =
      reverseShape m ≫ shape.map (SimplexCategory.rev.map θ) := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  apply ULift.ext
  apply OrderDual.ofDual.injective
  apply NonemptyInterval.toProd_injective
  exact Prod.ext (congrArg (fun j ↦ (θ.toOrderHom j).rev)
    (Fin.rev_rev (OrderDual.ofDual (x.obj i).down).snd).symm)
    (congrArg (fun j ↦ (θ.toOrderHom j).rev)
      (Fin.rev_rev (OrderDual.ofDual (x.obj i).down).fst).symm)

@[reassoc]
lemma rect_reverseShape (a b : ⦋1⦌ ⟶ n) (h : a.toOrderHom 1 ≤ b.toOrderHom 0) :
    rect.{u} a b h ≫ reverseShape n =
      (β_ _ _).hom ≫ rect (SimplexCategory.rev.map b) (SimplexCategory.rev.map a)
        (Fin.rev_le_rev.mpr h) := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  apply ULift.ext
  apply OrderDual.ofDual.injective
  apply NonemptyInterval.toProd_injective
  exact Prod.ext rfl (congrArg (fun j ↦ (a.toOrderHom j).rev)
    (Fin.rev_rev (x.1.down.toOrderHom i)).symm)

lemma IsSimplex.reverse {s : shape.obj n ⟶ C} (hs : IsSimplex Set.univ s) :
    IsSimplex Set.univ (reverseShape n ≫ s) where
  mem _ _ _ := Set.mem_univ _
  cartesian a b h := by
    rw [rect_reverseShape_assoc, square.isPullbackSquare_flip_iff]
    exact hs.cartesian _ _ _

/-- Reversal in each simplicial degree. -/
def reverse {d : SimplexCategoryᵒᵖ} (s : (corr C Set.univ).obj d) :
    (corr C Set.univ).obj d := ⟨_, s.property.reverse⟩

lemma reverse_involutive {d : SimplexCategoryᵒᵖ} :
    Function.Involutive (reverse (C := C) (d := d)) := by
  intro s
  exact Subtype.ext (reverseShape_twice_assoc _ s.val)

/-- Reversing all correspondences is a strict simplicial isomorphism from the opposite.
No choice of pullbacks is required. -/
def opIso (C : SSet.{u}) : (corr C Set.univ).op ≅ corr C Set.univ :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    (opObjEquiv.trans (reverse_involutive (C := C) (d := d)).toPerm)) (by
      intro d d' θ
      refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
      exact (shape_map_reverseShape_assoc θ.unop (opObjEquiv x).val).symm)

lemma obj_reverse (x : (corr C Set.univ) _⦋0⦌) : obj (reverse x) = obj x :=
  congrArg (x.val.app _) (ComposableArrows.ext₀ rfl)

lemma fstLeg_reverse (s : (corr C Set.univ) _⦋1⦌) : fstLeg (reverse s) = sndLeg s := by
  have h : left ≫ reverseShape.{u} ⦋1⦌ = right := by
    apply yonedaEquiv.injective
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    match i with
    | 0 | 1 => rfl
  change yonedaEquiv (left ≫ reverseShape _ ≫ s.val) = _
  rw [← Category.assoc, h]
  rfl

lemma sndLeg_reverse (s : (corr C Set.univ) _⦋1⦌) : sndLeg (reverse s) = fstLeg s := by
  rw [← fstLeg_reverse, reverse_involutive s]

@[simp]
lemma opIso_hom_app {d : SimplexCategoryᵒᵖ} (x : (corr C Set.univ).op.obj d) :
    (opIso C).hom.app d x = reverse (opObjEquiv x) := rfl

@[simp]
lemma opIso_inv_app {d : SimplexCategoryᵒᵖ} (x : (corr C Set.univ).obj d) :
    (opIso C).inv.app d x = opObjEquiv.symm (reverse x) := rfl

/-- Reversal commutes with the maps induced by pullback-preserving functors. -/
@[reassoc]
lemma opIso_naturality {D : SSet.{u}} {f : C ⟶ D}
    (hf : IsGeometricSetupHom Set.univ Set.univ f) :
    opFunctor.map (map hf) ≫ (opIso D).hom = (opIso C).hom ≫ map hf := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_)
  exact (Category.assoc (reverseShape d.unop) (opObjEquiv x).val f).symm

end SSet.corr
