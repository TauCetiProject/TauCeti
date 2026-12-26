/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Span
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.WideSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare

/-!
# The two canonical functors into correspondences

The lower endpoint of an interval gives the covariant embedding of the wide subcategory.
The upper endpoint, with the numbering reversed, gives a functor from the opposite of the
ambient quasicategory. Both constructions are natural in morphisms of geometric setups.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr

variable {C D : SSet.{u}} {E : Set (C _⦋1⦌)} {F : Set (D _⦋1⦌)}
  {m n : SimplexCategory}

@[reassoc]
lemma shape_map_lower (θ : m ⟶ n) :
    shape.{u}.map θ ≫ lower n = lower m ≫ stdSimplex.map θ := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  apply stdSimplex.objEquiv.injective
  ext i : 3
  rfl

@[reassoc]
lemma shape_map_upper (θ : m ⟶ n) :
    shape.{u}.map θ ≫ upper n = upper m ≫ stdSimplex.map (SimplexCategory.rev.map θ) := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  apply stdSimplex.objEquiv.injective
  ext i : 3
  exact congrArg (fun j ↦ (θ.toOrderHom j).rev)
    (Fin.rev_rev (OrderDual.ofDual (x.obj i).down).snd).symm

@[reassoc]
lemma horizontal_lower (a : ⦋1⦌ ⟶ n) (j : Fin (n.len + 1)) (h : a.toOrderHom 1 ≤ j) :
    horizontal.{u} a j h ≫ lower n = stdSimplex.map a := by
  apply yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  ext i : 3
  rfl

@[reassoc]
lemma horizontal_upper (a : ⦋1⦌ ⟶ n) (j : Fin (n.len + 1)) (h : a.toOrderHom 1 ≤ j) :
    horizontal.{u} a j h ≫ upper n = const (stdSimplex.objEquiv.symm
      (SimplexCategory.const ⦋0⦌ n j.rev)) := by
  apply yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  ext i : 3
  rfl

lemma rect_lower (a b : ⦋1⦌ ⟶ n) (h : a.toOrderHom 1 ≤ b.toOrderHom 0) :
    rect.{u} a b h ≫ lower n = fst _ _ ≫ stdSimplex.map a := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  apply stdSimplex.objEquiv.injective
  ext i : 3
  rfl

lemma rect_upper (a b : ⦋1⦌ ⟶ n) (h : a.toOrderHom 1 ≤ b.toOrderHom 0) :
    rect.{u} a b h ≫ upper n = snd _ _ ≫ stdSimplex.map (SimplexCategory.rev.map b) := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  apply stdSimplex.objEquiv.injective
  ext i : 3
  rfl

variable [Quasicategory C]

lemma isSimplex_lower {d : SimplexCategoryᵒᵖ} (x : C.obj d)
    (hx : x ∈ (wideSubcategory C E).obj d) :
    IsSimplex E (lower d.unop ≫ yonedaEquiv.symm x) where
  mem a j h := by
    rw [horizontal_lower_assoc, yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]
    exact hx a
  cartesian a b h := by
    rw [← Category.assoc, rect_lower, Category.assoc, ← square.isPullbackSquare_flip_iff]
    exact square.isPullbackSquare_snd_comp (stdSimplex.map a ≫ yonedaEquiv.symm x)

lemma isSimplex_upper (hE : IsGeometricSetup C E) (x : C.obj (op n)) :
    IsSimplex E (upper n ≫ yonedaEquiv.symm x) where
  mem a j h := by
    rw [horizontal_upper_assoc, const_comp, ← σ_zero_eq_yonedaEquiv_const]
    exact hE.mem_of_isEquivalence _ (Edge.isEquivalence_id _)
  cartesian a b h := by
    rw [← Category.assoc, rect_upper, Category.assoc]
    exact square.isPullbackSquare_snd_comp _

/-- An admissible arrow gives a correspondence whose left leg is an identity. -/
def covariant (E : Set (C _⦋1⦌)) : (wideSubcategory C E : SSet) ⟶ corr C E where
  app _ := ↾fun s ↦ ⟨_, isSimplex_lower s.val s.property⟩
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    change lower _ ≫ yonedaEquiv.symm (C.map θ x.val) =
      shape.map θ.unop ≫ lower _ ≫ yonedaEquiv.symm x.val
    rw [shape_map_lower_assoc, yonedaEquiv_symm_naturality_left]
    rfl

/-- An arbitrary arrow gives a correspondence in the reverse direction with identity
right leg. -/
def contravariant (hE : IsGeometricSetup C E) : C.op ⟶ corr C E where
  app d := ↾fun s ↦ ⟨_, isSimplex_upper hE (n := d.unop) (opObjEquiv s)⟩
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    change upper _ ≫ yonedaEquiv.symm (C.map (SimplexCategory.rev.map θ.unop).op
      (opObjEquiv x)) = shape.map θ.unop ≫ upper _ ≫ yonedaEquiv.symm (opObjEquiv x)
    rw [shape_map_upper_assoc, yonedaEquiv_symm_naturality_left]
    rfl

lemma covariant_naturality [Quasicategory D] {f : C ⟶ D} (hf : IsGeometricSetupHom E F f) :
    covariant E ≫ map hf = wideSubcategory.map f hf.mapsTo ≫ covariant F := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_)
  exact (Category.assoc _ _ _).trans (congrArg (lower d.unop ≫ ·)
    (yonedaEquiv_symm_comp x.val f))

lemma contravariant_naturality [Quasicategory D] (hE : IsGeometricSetup C E)
    (hF : IsGeometricSetup D F) {f : C ⟶ D} (hf : IsGeometricSetupHom E F f) :
    contravariant hE ≫ map hf = opFunctor.map f ≫ contravariant hF := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_)
  exact (Category.assoc _ _ _).trans (congrArg (upper d.unop ≫ ·)
    (yonedaEquiv_symm_comp (opObjEquiv x) f))

@[simp]
lemma obj_covariant (x : (wideSubcategory C E : SSet) _⦋0⦌) :
    obj ((covariant E).app _ x) = x.val := by
  refine Eq.trans ?_ (yonedaEquiv.apply_symm_apply x.val)
  apply congrArg ((yonedaEquiv.symm x.val).app (op ⦋0⦌))
  exact stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

@[simp]
lemma obj_contravariant (hE : IsGeometricSetup C E) (x : C.op _⦋0⦌) :
    obj ((contravariant hE).app _ x) = opObjEquiv x := by
  refine Eq.trans ?_ (yonedaEquiv.apply_symm_apply (opObjEquiv x))
  apply congrArg ((yonedaEquiv.symm (opObjEquiv x)).app (op ⦋0⦌))
  exact stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

@[simp]
lemma fstLeg_covariant (x : (wideSubcategory C E : SSet) _⦋1⦌) :
    fstLeg ((covariant E).app _ x) = C.σ 0 (C.δ 1 x.val) := by
  have h : left ≫ lower.{u} ⦋1⦌ = stdSimplex.σ 0 ≫ stdSimplex.δ 1 := by
    apply yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    exact SimplexCategory.Hom.ext_one_left _ _ rfl rfl
  change yonedaEquiv (left ≫ lower ⦋1⦌ ≫ yonedaEquiv.symm x.val) = _
  rw [reassoc_of% h, stdSimplex.δ_comp_yonedaEquiv_symm,
    stdSimplex.σ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]

@[simp]
lemma sndLeg_covariant (x : (wideSubcategory C E : SSet) _⦋1⦌) :
    sndLeg ((covariant E).app _ x) = x.val := by
  have h : right ≫ lower.{u} ⦋1⦌ = 𝟙 _ :=
    NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ lower_right)
  change yonedaEquiv (right ≫ lower ⦋1⦌ ≫ yonedaEquiv.symm x.val) = _
  rw [← Category.assoc, h, Category.id_comp, Equiv.apply_symm_apply]

@[simp]
lemma fstLeg_contravariant (hE : IsGeometricSetup C E) (x : C.op _⦋1⦌) :
    fstLeg ((contravariant hE).app _ x) = opObjEquiv x := by
  have h : left ≫ upper.{u} ⦋1⦌ = 𝟙 _ :=
    NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ upper_left)
  change yonedaEquiv (left ≫ upper ⦋1⦌ ≫ yonedaEquiv.symm (opObjEquiv x)) = _
  rw [← Category.assoc, h, Category.id_comp, Equiv.apply_symm_apply]

@[simp]
lemma sndLeg_contravariant (hE : IsGeometricSetup C E) (x : C.op _⦋1⦌) :
    sndLeg ((contravariant hE).app _ x) = C.σ 0 (C.δ 1 (opObjEquiv x)) := by
  have h : right ≫ upper.{u} ⦋1⦌ = stdSimplex.σ 0 ≫ stdSimplex.δ 1 := by
    apply yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    exact SimplexCategory.Hom.ext_one_left _ _ rfl rfl
  change yonedaEquiv (right ≫ upper ⦋1⦌ ≫ yonedaEquiv.symm (opObjEquiv x)) = _
  rw [reassoc_of% h, stdSimplex.δ_comp_yonedaEquiv_symm,
    stdSimplex.σ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]

end SSet.corr
