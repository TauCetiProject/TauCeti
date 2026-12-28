/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.ChartDiagram
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.IndScheme.Basic

/-!
# The ind-projective presentation of the Laurent-series lattice functor

The projective charts of bounded pole order, with their closed transition maps, present the
functor of Laurent-series lattices for `GL_n` as a filtered colimit. The presentation works over
any commutative base ring and on all commutative test algebras. It uses
`boundedLatticeSubfunctorIso` to identify the chart points and
`CategoryTheory.Functor.IsIndSchemeOf.of_isColimit` for the fpqc sheaf condition.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  §1.1, Theorem 1.1.3.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.CommAlgCat

namespace TauCeti.AffineGrassmannian

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The inclusions of the bounded lattice charts into the lattice functor. Each component
sends a chart point to its lattice, forgetting the bound. -/
noncomputable def latticeChartInclusion :
    latticeChartDiagram R n ⋙ pointsFunctor R ⟶
      (Functor.const ℕ).obj (unopUnop (CommAlgCat.{u} R) ⋙ latticeFunctor R n) where
  app N := Functor.whiskerLeft (unopUnop (CommAlgCat.{u} R))
    ((boundedLatticeSubfunctorIso R n N).inv ≫ (boundedLatticeSubfunctor R n N).ι)
  naturality N M f := by
    have h := homOfLe_comp_boundedLatticeSubfunctorIso_hom (R := R) (n := n) (leOfHom f)
    rw [← homOfLE_leOfHom f]
    apply NatTrans.ext
    funext A
    apply ConcreteCategory.hom_ext
    intro x
    have hx := ConcreteCategory.congr_hom (congrArg (fun η ↦ η.app A.unop.unop) h)
      ((boundedLatticeSubfunctorIso R n N).inv.app A.unop.unop x)
    simp only [NatTrans.comp_app, types_comp_apply,
      Iso.inv_hom_id_app_apply, Functor.whiskerLeft_app] at hx
    simpa using (congrArg (fun y ↦ ((boundedLatticeSubfunctorIso R n M).inv.app
      A.unop.unop y).val) hx).symm

/-- Evaluating an inclusion recovers the underlying lattice of the inverse chart point. -/
@[simp]
theorem latticeChartInclusion_app_apply (N : ℕ) (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (x : ((latticeChartDiagram R n ⋙ pointsFunctor R).obj N).obj A) :
    dsimp% ((latticeChartInclusion R n).app N).app A x =
      ((boundedLatticeSubfunctorIso R n N).inv.app A.unop.unop x).val :=
  (rfl)

/-- The bounded charts exhaust the lattice functor. Any lattice comes from a chart containing it,
and each chart maps injectively on the points of every test algebra. -/
noncomputable def latticeChartIsColimit :
    IsColimit (Cocone.mk _ (latticeChartInclusion R n)) := by
  refine evaluationJointlyReflectsColimits _ fun A ↦
    Types.FilteredColimit.isColimitOf' _ _ (fun Λ ↦ ?_) fun N x y hxy ↦ ⟨N, 𝟙 _, ?_⟩
  · obtain ⟨N, hN⟩ := Λ.exists_isBounded
    exact ⟨N, (boundedLatticeSubfunctorIso R n N).hom.app A.unop.unop ⟨Λ, hN⟩, by simp⟩
  · simp only [Functor.mapCocone_ι_app, evaluation_obj_map] at hxy
    have h : x = y := ((boundedLatticeSubfunctorIso R n N).app A.unop.unop).toEquiv.symm.injective
      (Subtype.ext (by simpa using hxy))
    rw [h]

/-- The Laurent-series lattice functor of `GL_n` is an ind-projective ind-scheme. Its projective
terms are the charts of bounded pole order, and its transitions are closed immersions. -/
theorem isIndProjectiveIndScheme_latticeFunctor :
    (unopUnop (CommAlgCat.{u} R) ⋙ latticeFunctor R n).IsIndProjectiveIndScheme := by
  -- Compare the projective chart's structure map with the one carried by the diagram.
  have hP (N : ℕ) : ((latticeChartDiagram R n).obj N).left.IsProjectiveOver R := by
    let i : ((latticeChartDiagram R n).obj N).left ⟶ latticeChart R n N := 𝟙 _
    have : i.IsOver (Spec (.of R)) :=
      ⟨(Category.id_comp _).trans (Module.Grassmannian.over_schemeStableLocusCoproduct _ _)⟩
    have : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (𝟙 _))
    exact .of_isClosedImmersion R i
  exact Functor.IsIndSchemeOf.of_isColimit (latticeChartIsColimit R n)
    (fun N ↦ QuasiCompact.compactSpace_of_compactSpace
      (((latticeChartDiagram R n).obj N).left ↘ Spec (.of R))) hP inferInstance

end TauCeti.AffineGrassmannian
