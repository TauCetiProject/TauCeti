/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.HomotopyGroup

/-!
# The classifying space of a monoidal category

Let `C` be a monoidal category. Its tensor product is a functor and induces a map
`B(C × C) ⟶ BC`. Since `B(C × C) ⟶ BC × BC` is a weak homotopy equivalence, this gives an operation
on the homotopy groups of `BC` at the vertex of `𝟙_ C`, and the unitors show that it is their group
law. Two consequences follow. A pointwise tensor product `X ↦ F X ⊗ G X` of functors induces the
product of the homomorphisms induced by `F` and by `G`. And the homotopy groups of `BC` at the
vertex of `𝟙_ C` are commutative; for the fundamental group this is not automatic. No H-space
structure on `BC` is constructed.

No symmetry or braiding of `C` is needed.

## Main results

* `CategoryTheory.Functor.classifyingSpaceHomotopyGroupHom_prod'_comp_tensor`: a pointwise tensor
  product of functors induces the product of the induced homomorphisms.
* `TauCeti.CategoryTheory.classifyingSpace.isMulCommutative_homotopyGroup_tensorUnit`: the homotopy
  groups at the vertex of the unit object are commutative.

## References

* D. Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics 341, Springer, 1973, §2, pp. 99--104.
* C. A. Weibel, *The K-book: An introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Chapter IV, §4.
-/

public section

universe v u

open CategoryTheory MonoidalCategory
open TauCeti TauCeti.CategoryTheory TauCeti.CategoryTheory.classifyingSpace

namespace CategoryTheory.Functor

variable {A C : Type u} [Category.{v} A] [Category.{v} C] [MonoidalCategory C]
  {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]

/-- **Tensor products of functors.** The homomorphism of homotopy groups induced by the pointwise
tensor product `X ↦ F X ⊗ G X` of two functors into a monoidal category, based at the unit object,
is the product of the homomorphisms induced by `F` and by `G`. -/
theorem classifyingSpaceHomotopyGroupHom_prod'_comp_tensor (F G : A ⥤ C) {a : A}
    (f : F.obj a ⟶ 𝟙_ C) (g : G.obj a ⟶ 𝟙_ C)
    (x : HomotopyGroup N (classifyingSpace A) (vertex a)) :
    (F.prod' G ⋙ tensor C).classifyingSpaceHomotopyGroupHom ((f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom) x =
      F.classifyingSpaceHomotopyGroupHom f x * G.classifyingSpaceHomotopyGroupHom g x := by
  -- The restrictions `X ↦ X ⊗ 𝟙_ C` and `Y ↦ 𝟙_ C ⊗ Y` of the tensor product are isomorphic to the
  -- identity by the unitors.
  have hl : (CategoryTheory.Prod.sectL C (𝟙_ C) ⋙ tensor C).classifyingSpaceHomotopyGroupHom
      (N := N) (c := 𝟙_ C) (λ_ (𝟙_ C)).hom = .id _ := by
    let η : CategoryTheory.Prod.sectL C (𝟙_ C) ⋙ tensor C ⟶ 𝟭 C :=
      { app X := (ρ_ X).hom }
    exact (congrArg _ (by simp [η, unitors_equal])).trans
      ((NatTrans.classifyingSpaceHomotopyGroupHom_app_comp η (𝟙 (𝟙_ C))).trans
        (classifyingSpaceHomotopyGroupHom_id _))
  have hr : (CategoryTheory.Prod.sectR (𝟙_ C) C ⋙ tensor C).classifyingSpaceHomotopyGroupHom
      (N := N) (c := 𝟙_ C) (λ_ (𝟙_ C)).hom = .id _ := by
    let η : CategoryTheory.Prod.sectR (𝟙_ C) C ⋙ tensor C ⟶ 𝟭 C :=
      { app X := (λ_ X).hom }
    exact (congrArg _ (by simp [η])).trans
      ((NatTrans.classifyingSpaceHomotopyGroupHom_app_comp η (𝟙 (𝟙_ C))).trans
        (classifyingSpaceHomotopyGroupHom_id _))
  have h := classifyingSpaceHomotopyGroupHom_comp (N := N) (F.prod' G) (tensor C)
    (d := (𝟙_ C, 𝟙_ C)) (Prod.mkHom f g) (λ_ (𝟙_ C)).hom
  have hF := DFunLike.congr_fun (classifyingSpaceHomotopyGroupHom_comp (N := N) (F.prod' G)
    (CategoryTheory.Prod.fst C C) (d := (𝟙_ C, 𝟙_ C)) (Prod.mkHom f g) (𝟙 (𝟙_ C))) x
  have hG := DFunLike.congr_fun (classifyingSpaceHomotopyGroupHom_comp (N := N) (F.prod' G)
    (CategoryTheory.Prod.snd C C) (d := (𝟙_ C, 𝟙_ C)) (Prod.mkHom f g) (𝟙 (𝟙_ C))) x
  refine (DFunLike.congr_fun h x).trans ?_
  rw [MonoidHom.comp_apply, classifyingSpaceHomotopyGroupHom_eq_sectL_mul_sectR, hl, hr,
    MonoidHom.id_apply, MonoidHom.id_apply]
  -- The composites of `(F, G)` with the two projections are `F` and `G` by definition.
  exact congrArg₂ (· * ·)
    (hF.symm.trans (congrArg (F.classifyingSpaceHomotopyGroupHom · x) (Category.comp_id f)))
    (hG.symm.trans (congrArg (G.classifyingSpaceHomotopyGroupHom · x) (Category.comp_id g)))

end CategoryTheory.Functor

namespace TauCeti.CategoryTheory.classifyingSpace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {N : Type*} [DecidableEq N] [Nonempty N]

/-- **The homotopy groups of the classifying space of a monoidal category** at the vertex of the
unit object are commutative. -/
instance isMulCommutative_homotopyGroup_tensorUnit :
    IsMulCommutative (HomotopyGroup N (classifyingSpace C) (vertex (𝟙_ C))) where
  is_comm.comm a b := by
    cases finite_or_infinite N
    swap
    · exact Subsingleton.elim _ _
    have := Fintype.ofFinite N
    -- The tensor product functor induces the homomorphism `m` which multiplies the two components
    -- of an element. The elements `y` and `z` with components `(a, 1)` and `(1, b)` satisfy
    -- `a * b = m (z * y) = m z * m y = b * a`.
    have : ((_root_.CategoryTheory.Prod.fst C C).prod'
        (_root_.CategoryTheory.Prod.snd C C)).IsEquivalence :=
      inferInstanceAs (𝟭 (C × C)).IsEquivalence
    let p : HomotopyGroup N (classifyingSpace (C × C)) (vertex (𝟙_ C, 𝟙_ C)) →*
        HomotopyGroup N (classifyingSpace C) (vertex (𝟙_ C)) :=
      (_root_.CategoryTheory.Prod.fst C C).classifyingSpaceHomotopyGroupHom (𝟙 (𝟙_ C))
    let q : HomotopyGroup N (classifyingSpace (C × C)) (vertex (𝟙_ C, 𝟙_ C)) →*
        HomotopyGroup N (classifyingSpace C) (vertex (𝟙_ C)) :=
      (_root_.CategoryTheory.Prod.snd C C).classifyingSpaceHomotopyGroupHom (𝟙 (𝟙_ C))
    have hpq : Function.Surjective (p.prod q) :=
      (Functor.classifyingSpaceHomotopyGroupHom_prod_bijective
        (Functor.isWeakHomotopyEquivalence_classifyingSpaceMap _) _ _).2
    have hm (x y) : p (x * y) * q (x * y) = p x * q x * (p y * q y) := by
      have h := Functor.classifyingSpaceHomotopyGroupHom_prod'_comp_tensor (N := N)
        (_root_.CategoryTheory.Prod.fst C C) (_root_.CategoryTheory.Prod.snd C C)
        (a := (𝟙_ C, 𝟙_ C)) (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C))
      exact (h _).symm.trans ((map_mul _ x y).trans (congrArg₂ (· * ·) (h x) (h y)))
    obtain ⟨y, hy⟩ := hpq (a, 1)
    obtain ⟨z, hz⟩ := hpq (1, b)
    rw [MonoidHom.prod_apply, Prod.mk.injEq] at hy hz
    simpa only [map_mul, hy.1, hy.2, hz.1, hz.2, mul_one, one_mul] using hm z y

end TauCeti.CategoryTheory.classifyingSpace
