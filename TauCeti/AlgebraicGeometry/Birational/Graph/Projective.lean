/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.Graph.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Products

/-!
# Projectivity of the graph of a rational map

The graph of a rational map over `Spec R` between projective `R`-schemes is projective over `R`
when the source is reduced. Its structure morphism is the first projection followed by the
structure morphism of the source. In particular, the graph of a rational map between projective
varieties is a projective variety, using `RationalMap.isIntegral_graph`.

The absolute graph `RationalMap.graph` is identified with the closure of the graph of a
representative in the relative product. The latter is a closed subscheme of a projective scheme.
This supplies a projective scheme on which to evaluate intersection numbers of classes pulled
back from either factor.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.RationalMap

/-- The graph of a rational map over an affine base between projective schemes is projective
over that base, provided the source is reduced. The chosen structure morphism on the graph
must be the first projection followed by the source structure morphism. -/
theorem isProjectiveOver_graph {X Y : Scheme.{u}} (f : X ⤏ Y) (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    [X.IsProjectiveOver R] [Y.IsProjectiveOver R] [IsReduced X]
    [f.IsOver (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))]
    [(graph f).Over (Spec (.of R))]
    (h : graph f ↘ Spec (.of R) = graphFst f ≫ X ↘ Spec (.of R)) :
    (graph f).IsProjectiveOver R := by
  let : (pullback (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))).Over (Spec (.of R)) :=
    ⟨pullback.fst _ _ ≫ X ↘ Spec (.of R)⟩
  have : (pullback.fst (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))).IsOver (Spec (.of R)) :=
    ⟨rfl⟩
  obtain ⟨g, hg, hgf⟩ := f.exists_partialMap_over (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))
  let e := graphIsoGraphClosure f (X ↘ Spec (.of R)) (Y ↘ Spec (.of R)) g hgf
  have : e.hom.IsOver (Spec (.of R)) := by
    refine ⟨?_⟩
    rw [IdealSheafData.over_eq_subschemeι_comp,
      ← comp_over (pullback.fst (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))) (Spec (.of R)),
      ← Category.assoc _ (pullback.fst _ _) _, ← graphClosureFst_def]
    exact (graphIsoGraphClosure_hom_graphClosureFst_assoc f (X ↘ Spec (.of R))
      (Y ↘ Spec (.of R)) g hgf _).trans h.symm
  exact IsProjectiveOver.of_isClosedImmersion R e.hom

end AlgebraicGeometry.Scheme.RationalMap
