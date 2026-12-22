/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.FunctorOfLattices
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Basic
public import TauCeti.CategoryTheory.Functor.OfSequence

/-!
# The diagram of lattice charts and its functors of points

Let `R` be a commutative ring and `n` a natural number. The lattices in `A⸨X⸩ⁿ`, for commutative
`R`-algebras `A`, form the functor `TauCeti.AffineGrassmannian.latticeFunctor R n`, the union of
the increasing subfunctors `TauCeti.AffineGrassmannian.boundedLatticeSubfunctor R n N` of lattices
of pole order at most `N`. This file presents that union by schemes: it identifies each bounded
subfunctor with the functor of points of the chart `TauCeti.AffineGrassmannian.latticeChart R n N`,
and the inclusions between the subfunctors with closed immersions between the charts. The test
algebras are arbitrary and may be nonreduced.

The functor of points of a scheme over `Spec R` is `TauCeti.CommAlgCat.pointsFunctor`, which is
defined on the double opposite of `CommAlgCat R`. It is read here on `CommAlgCat R` by composing
with `CategoryTheory.opOp`. As in `TauCeti.AffineGrassmannian.latticeChartEquiv`, Laurent series
carry Mathlib's localization algebra structure over power series.

## Main declarations

* `TauCeti.AffineGrassmannian.latticeChartDiagram`: the diagram of the charts over `Spec R`,
  indexed by the pole order. All of its maps are closed immersions
  (`TauCeti.AffineGrassmannian.isClosedImmersion_latticeChartDiagram_map_left`).
* `TauCeti.AffineGrassmannian.boundedLatticeSubfunctorIso`: the subfunctor of lattices of pole
  order at most `N` is the functor of points of the chart of pole order `N`.
* `TauCeti.AffineGrassmannian.homOfLe_comp_boundedLatticeSubfunctorIso_hom`: for `N ≤ M`, the map
  of the diagram induces on points the inclusion of the bounded subfunctors.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.1.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped LaurentSeries PowerSeries

namespace TauCeti.AffineGrassmannian

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

section Diagram

/-- The diagram of the lattice charts of `GL_n` over `Spec R`, indexed by the pole order `N`. Its
maps are composites of the closed transitions `latticeChartTransition`.

The body is exposed and `implicit_reducible`, like Mathlib's `CategoryTheory.Functor.ofSequence`, so
that the objects are definitionally the charts, which the statements about the maps need. -/
@[expose, implicit_reducible]
noncomputable def latticeChartDiagram : ℕ ⥤ Over (Spec (.of R)) :=
  Functor.ofSequence (X := fun N ↦ Over.mk (latticeChartToSpec R n N)) fun N ↦
    Over.homMk (latticeChartTransition R n N) latticeChartTransition_toSpec

/-- The object of the diagram at `N` is the chart of pole order `N`. -/
@[simp]
theorem latticeChartDiagram_obj (N : ℕ) :
    (latticeChartDiagram R n).obj N = Over.mk (latticeChartToSpec R n N) :=
  (rfl)

/-- The morphism of schemes underlying the map of the diagram from `N` to `N + 1` is the chart
transition. -/
@[simp]
theorem latticeChartDiagram_map_homOfLE_succ_left (N : ℕ) :
    ((latticeChartDiagram R n).map (homOfLE N.le_succ)).left = latticeChartTransition R n N :=
  congrArg Over.Hom.left (Functor.ofSequence_map_homOfLE_succ _ N)

/-- Every map of the diagram of lattice charts is a closed immersion. -/
instance isClosedImmersion_latticeChartDiagram_map_left {N M : ℕ} (f : N ⟶ M) :
    IsClosedImmersion ((latticeChartDiagram R n).map f).left := by
  have h : N ≤ M := leOfHom f
  induction M, h using Nat.le_induction with
  | base =>
    rw [Subsingleton.elim f (𝟙 N), CategoryTheory.Functor.map_id, Over.id_left]
    infer_instance
  | succ M h ih =>
    have := ih (homOfLE h)
    rw [Subsingleton.elim f (homOfLE h ≫ homOfLE M.le_succ), Functor.map_comp, Over.comp_left,
      latticeChartDiagram_map_homOfLE_succ_left]
    exact IsClosedImmersion.comp _ _

end Diagram

section Points

variable {R n} in
/-- **The maps of the diagram on points.** For `N ≤ M`, the map of the diagram sends the point of a
lattice of pole order at most `N` to the point of the same lattice, of pole order at most `M`. -/
theorem latticeChartEquiv_comp_latticeChartDiagram_map {N M : ℕ} (h : N ≤ M) {A : Type u}
    [CommRing A] [Algebra R A]
    (Λ : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩) // Λ.IsBounded N}) :
    (latticeChartEquiv R n N A Λ).val ≫ ((latticeChartDiagram R n).map (homOfLE h)).left =
      (latticeChartEquiv R n M A ⟨Λ.val, Λ.property.mono h⟩).val := by
  induction M, h using Nat.le_induction with
  | base =>
    rw [Subsingleton.elim (homOfLE _) (𝟙 N), CategoryTheory.Functor.map_id, Over.id_left]
    exact Category.comp_id _
  | succ M h ih =>
    rw [Subsingleton.elim (homOfLE _) (homOfLE h ≫ homOfLE M.le_succ), Functor.map_comp,
      Over.comp_left, latticeChartDiagram_map_homOfLE_succ_left, reassoc_of% ih,
      latticeChartEquiv_comp_latticeChartTransition]

/-- **The bounded lattices are the points of the chart.** The subfunctor of lattices of pole order
at most `N` is isomorphic to the functor of points of the chart of pole order `N` over `Spec R`.
Its component at an `R`-algebra `A` is `latticeChartEquiv R n N A`. -/
noncomputable def boundedLatticeSubfunctorIso (N : ℕ) :
    (boundedLatticeSubfunctor R n N).toFunctor ≅
      opOp (CommAlgCat.{u} R) ⋙
        (CommAlgCat.pointsFunctor R).obj (Over.mk (latticeChartToSpec R n N)) :=
  NatIso.ofComponents
    (fun A ↦ Equiv.toIso
      { toFun Λ :=
          Over.homMk (latticeChartEquiv R n N A Λ).val (latticeChartEquiv R n N A Λ).property
        invFun x := (latticeChartEquiv R n N A).symm ⟨x.left, Over.w x⟩
        left_inv Λ := (latticeChartEquiv R n N A).symm_apply_apply Λ
        right_inv x := Over.OverMorphism.ext <|
          congrArg Subtype.val ((latticeChartEquiv R n N A).apply_symm_apply ⟨x.left, Over.w x⟩) })
    fun f ↦ ConcreteCategory.hom_ext _ _ fun Λ ↦
      Over.OverMorphism.ext (latticeChartEquiv_latticeMap n f Λ)

variable {R n} {N : ℕ}

/-- The morphism of schemes underlying the point of a bounded lattice is its chart point. -/
@[simp]
theorem boundedLatticeSubfunctorIso_hom_app_left {A : CommAlgCat.{u} R}
    (Λ : (boundedLatticeSubfunctor R n N).toFunctor.obj A) :
    dsimp% Over.Hom.left ((boundedLatticeSubfunctorIso R n N).hom.app A Λ) =
      (latticeChartEquiv R n N A Λ).val :=
  (rfl)

/-- The bounded lattice of a point of the chart is the one given by the inverse of
`latticeChartEquiv`. -/
@[simp]
theorem boundedLatticeSubfunctorIso_inv_app {A : CommAlgCat.{u} R}
    (x : (algSpec (.of R)).obj (.op A) ⟶ Over.mk (latticeChartToSpec R n N)) :
    dsimp% (boundedLatticeSubfunctorIso R n N).inv.app A x =
      (latticeChartEquiv R n N A).symm ⟨x.left, Over.w x⟩ :=
  (rfl)

variable (R n N) in
/-- **The chart transition on functors of points.** Raising the pole order from `N` to `N + 1` on
charts induces on points the inclusion of the bounded subfunctors. -/
@[reassoc]
theorem homOfLe_succ_comp_boundedLatticeSubfunctorIso_hom :
    Subfunctor.homOfLe (boundedLatticeSubfunctor_monotone R n N.le_succ) ≫
        (boundedLatticeSubfunctorIso R n (N + 1)).hom =
      (boundedLatticeSubfunctorIso R n N).hom ≫
        Functor.whiskerLeft (opOp (CommAlgCat.{u} R)) ((CommAlgCat.pointsFunctor R).map
          (Over.homMk (V := Over.mk (latticeChartToSpec R n (N + 1)))
            (latticeChartTransition R n N) latticeChartTransition_toSpec)) :=
  NatTrans.ext <| funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun Λ ↦
    Over.OverMorphism.ext (latticeChartEquiv_comp_latticeChartTransition Λ).symm

/-- **The diagram of charts on functors of points.** For `N ≤ M`, the map of the diagram from the
chart of pole order `N` to the chart of pole order `M` induces on points the inclusion of the
bounded subfunctors. -/
@[reassoc]
theorem homOfLe_comp_boundedLatticeSubfunctorIso_hom {M : ℕ} (h : N ≤ M) :
    Subfunctor.homOfLe (boundedLatticeSubfunctor_monotone R n h) ≫
        (boundedLatticeSubfunctorIso R n M).hom =
      (boundedLatticeSubfunctorIso R n N).hom ≫
        Functor.whiskerLeft (opOp (CommAlgCat.{u} R))
          ((CommAlgCat.pointsFunctor R).map ((latticeChartDiagram R n).map (homOfLE h))) :=
  NatTrans.ext <| funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun Λ ↦
    Over.OverMorphism.ext (latticeChartEquiv_comp_latticeChartDiagram_map h Λ).symm

end Points

end TauCeti.AffineGrassmannian
