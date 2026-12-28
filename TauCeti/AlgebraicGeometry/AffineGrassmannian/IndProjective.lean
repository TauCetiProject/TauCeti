/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.ChartDiagram
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.IndScheme.Basic

/-!
# Ind-projectivity of the Laurent-series lattice functor

The functor of lattices for `GL_n` over a commutative ring is the filtered colimit of the
projective charts indexed by the pole bound. The colimit is taken on functors of points, so
the presentation applies to all coefficient algebras.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  Theorem 1.1.3.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AffineGrassmannian

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

private theorem isProjectiveOver_latticeChartDiagram_obj (N : ℕ) :
    ((latticeChartDiagram R n).obj N).left.IsProjectiveOver R := by
  -- The identity compares the structure maps of the bundled chart and the coproduct chart.
  let i : ((latticeChartDiagram R n).obj N).left ⟶ latticeChart R n N := 𝟙 _
  have : i.IsOver (Spec (.of R)) :=
    ⟨(Category.id_comp _).trans (Module.Grassmannian.over_schemeStableLocusCoproduct _ _)⟩
  have : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (𝟙 _))
  exact .of_isClosedImmersion R i

/-- The cocone of the lattice charts, sending a chart point to its underlying lattice.
An abbreviation so its vertex is definitionally the lattice functor. -/
noncomputable abbrev latticeChartCocone :
    Cocone (latticeChartDiagram R n ⋙ CommAlgCat.pointsFunctor R) where
  pt := unopUnop (CommAlgCat.{u} R) ⋙ latticeFunctor R n
  ι :=
    { app := fun N ↦ Functor.whiskerLeft (unopUnop (CommAlgCat.{u} R))
        ((boundedLatticeSubfunctorIso R n N).inv ≫ (boundedLatticeSubfunctor R n N).ι)
      naturality := fun {N M} f ↦ by
        have h := homOfLe_comp_boundedLatticeSubfunctorIso_hom (R := R) (n := n) (leOfHom f)
        rw [Subsingleton.elim (homOfLE (leOfHom f)) f] at h
        have h' := congrArg (fun t ↦ (boundedLatticeSubfunctorIso R n N).inv ≫ t ≫
          (boundedLatticeSubfunctorIso R n M).inv) h
        simp only [Iso.hom_inv_id, Iso.inv_hom_id_assoc, Category.assoc, Category.comp_id] at h'
        apply NatTrans.ext
        funext A
        apply ConcreteCategory.hom_ext
        intro x
        exact congrArg Subtype.val (ConcreteCategory.congr_hom
          (NatTrans.congr_app h' A.unop.unop) x).symm }

/-- The Laurent-series lattice functor is the colimit of its diagram of bounded lattice charts. -/
noncomputable def isColimitLatticeChartCocone : IsColimit (latticeChartCocone R n) := by
  refine evaluationJointlyReflectsColimits _ fun A ↦
    Types.FilteredColimit.isColimitOf' _ _ (fun Λ ↦ ?_) (fun N x y h ↦ ?_)
  · obtain ⟨N, hN⟩ := ProjectiveLattice.exists_isBounded Λ
    let e := boundedLatticeSubfunctorIso R n N
    refine ⟨N, e.hom.app A.unop.unop ⟨Λ, hN⟩, ?_⟩
    simp [e, latticeChartCocone]
  · let e := boundedLatticeSubfunctorIso R n N
    have he : e.inv.app A.unop.unop x = e.inv.app A.unop.unop y :=
      Subtype.ext (by simpa [e, latticeChartCocone] using h)
    exact ⟨N, 𝟙 _, congrArg _ ((injective_of_mono (e.inv.app A.unop.unop)) he)⟩

/-- The Laurent-series lattice functor is an ind-projective ind-scheme over the base ring.
Its bounded subfunctors exhaust it and are represented by the projective lattice charts
with closed immersion transitions. -/
theorem isIndProjectiveIndScheme_latticeFunctor :
    (unopUnop (CommAlgCat.{u} R) ⋙ latticeFunctor R n).IsIndProjectiveIndScheme := by
  have (N : ℕ) := isProjectiveOver_latticeChartDiagram_obj R n N
  exact .of_isColimit (isColimitLatticeChartCocone R n)
    (fun N ↦ QuasiCompact.compactSpace_of_compactSpace
      (((latticeChartDiagram R n).obj N).left ↘ Spec (.of R)))
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)

end TauCeti.AffineGrassmannian
