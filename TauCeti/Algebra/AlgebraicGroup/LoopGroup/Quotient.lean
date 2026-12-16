/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic

/-!
# Naive affine Grassmannian and Hecke double cosets

For a group-valued functor `G` on commutative `k`-algebras, the loops over `A` are
`G(A((t)))`, and the positive loops are `G(A[[t]])`. We take the image of the
positive loops in the loop group and form cosets on each algebra. The resulting
set-valued functors are presheaves on affine schemes over `k`. Here “naive” means
that we take the quotient on each algebra before any sheafification.

For the points functor of a commutative Hopf algebra, these are quotients of
`TauCeti.HopfAlgebra.loopGroup` by the image of `TauCeti.HopfAlgebra.positiveLoopToLoop`.

## Main results

* `TauCeti.positiveLoopImage`: the image of the positive loops in the loop group.
* `TauCeti.naiveAffineGrassmannian`: the presheaf of left cosets of the positive loop image.
* `TauCeti.naiveHeckeDoubleCosets`: the presheaf of double cosets of the positive loop image.

## References

* K. Česnavičius, *The affine Grassmannian as a presheaf quotient*.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v w

variable {k : Type u} [CommRing k] (G : CommAlgCat.{w} k ⥤ GrpCat.{v})

/-- The subgroup of loops over `A` in the image of the positive loops. -/
@[expose] noncomputable def positiveLoopImage (A : CommAlgCat.{w} k) :
    Subgroup ((CommAlgCat.laurentSeries k ⋙ G).obj A) :=
  ((Functor.whiskerRight (CommAlgCat.ofPowerSeries k) G).app A).hom.range

/-- A coefficient map sends elements of the positive loop image into that image. -/
private theorem map_mem_positiveLoopImage {A B : CommAlgCat.{w} k} (f : A ⟶ B)
    {x : (CommAlgCat.laurentSeries k ⋙ G).obj A} (hx : x ∈ positiveLoopImage G A) :
    ((CommAlgCat.laurentSeries k ⋙ G).map f).hom x ∈ positiveLoopImage G B := by
  let α := Functor.whiskerRight (CommAlgCat.ofPowerSeries k) G
  change x ∈ (α.app A).hom.range at hx
  obtain ⟨p, rfl⟩ := MonoidHom.mem_range.mp hx
  change _ ∈ (α.app B).hom.range
  apply MonoidHom.mem_range.mpr
  refine ⟨(CommAlgCat.powerSeries k ⋙ G).map f p, ?_⟩
  change ((CommAlgCat.powerSeries k ⋙ G).map f ≫ α.app B) p =
    (α.app A ≫ (CommAlgCat.laurentSeries k ⋙ G).map f) p
  rw [α.naturality f]

/-- The presheaf whose value on `A` is the set of left cosets `LG(A)/L⁺G(A)`. -/
@[expose] noncomputable def naiveAffineGrassmannian : CommAlgCat.{w} k ⥤ Type v where
  obj A := (CommAlgCat.laurentSeries k ⋙ G).obj A ⧸ positiveLoopImage G A
  map {A B} f := TypeCat.ofHom <|
    Quotient.map ((CommAlgCat.laurentSeries k ⋙ G).map f).hom (by
      intro x y h
      let φ := ((CommAlgCat.laurentSeries k ⋙ G).map f).hom
      change QuotientGroup.leftRel (positiveLoopImage G A) x y at h
      change QuotientGroup.leftRel (positiveLoopImage G B) (φ x) (φ y)
      rw [QuotientGroup.leftRel_apply] at h ⊢
      rw [← map_inv, ← map_mul]
      exact map_mem_positiveLoopImage G f h)
  map_id A := by
    apply TypeCat.homEquiv.injective
    funext q
    refine Quotient.inductionOn q fun x => ?_
    change QuotientGroup.mk (s := positiveLoopImage G A)
      (((CommAlgCat.laurentSeries k ⋙ G).map (𝟙 A)).hom x) = QuotientGroup.mk x
    simp
  map_comp {A B C} f g := by
    apply TypeCat.homEquiv.injective
    funext q
    refine Quotient.inductionOn q fun x => ?_
    change QuotientGroup.mk (s := positiveLoopImage G C)
      ((CommAlgCat.laurentSeries k ⋙ G).map (f ≫ g) x) =
        QuotientGroup.mk ((CommAlgCat.laurentSeries k ⋙ G).map g
          ((CommAlgCat.laurentSeries k ⋙ G).map f x))
    rw [Functor.map_comp, GrpCat.comp_apply]

/-- The presheaf whose value on `A` is the set of double cosets `L⁺G(A)\LG(A)/L⁺G(A)`. -/
@[expose] noncomputable def naiveHeckeDoubleCosets : CommAlgCat.{w} k ⥤ Type v where
  obj A := DoubleCoset.Quotient (positiveLoopImage G A : Set _) (positiveLoopImage G A)
  map {A B} f := TypeCat.ofHom <|
    Quotient.map ((CommAlgCat.laurentSeries k ⋙ G).map f).hom (by
      intro x y h
      let φ := ((CommAlgCat.laurentSeries k ⋙ G).map f).hom
      change DoubleCoset.setoid (positiveLoopImage G A : Set _)
        (positiveLoopImage G A) x y at h
      change DoubleCoset.setoid (positiveLoopImage G B : Set _)
        (positiveLoopImage G B) (φ x) (φ y)
      rw [DoubleCoset.rel_iff] at h ⊢
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      exact ⟨φ a, map_mem_positiveLoopImage G f ha,
        φ b, map_mem_positiveLoopImage G f hb, by simp only [map_mul]⟩)
  map_id A := by
    apply TypeCat.homEquiv.injective
    funext q
    refine Quotient.inductionOn q fun x => ?_
    change DoubleCoset.mk (positiveLoopImage G A) (positiveLoopImage G A)
      (((CommAlgCat.laurentSeries k ⋙ G).map (𝟙 A)).hom x) =
        DoubleCoset.mk (positiveLoopImage G A) (positiveLoopImage G A) x
    simp
  map_comp {A B C} f g := by
    apply TypeCat.homEquiv.injective
    funext q
    refine Quotient.inductionOn q fun x => ?_
    change DoubleCoset.mk (positiveLoopImage G C) (positiveLoopImage G C)
      ((CommAlgCat.laurentSeries k ⋙ G).map (f ≫ g) x) =
        DoubleCoset.mk (positiveLoopImage G C) (positiveLoopImage G C)
          ((CommAlgCat.laurentSeries k ⋙ G).map g
            ((CommAlgCat.laurentSeries k ⋙ G).map f x))
    rw [Functor.map_comp, GrpCat.comp_apply]

end TauCeti
