/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Condensed.Epi
public import Mathlib.Condensed.Module
public import TauCeti.Condensed.Functors

import TauCeti.CategoryTheory.Sites.Projective

/-!
# Extremally disconnected spaces give projective condensed sets

The condensed set represented by an extremally disconnected compact Hausdorff space `S` is a
projective object of `CondensedSet` (`Stonean.projective_toCondensed`): morphisms out of it are
sections over `S`, so lifting a morphism is lifting a section
(`CompHaus.exists_comp_eq_iff_exists_app_eq`), and an epimorphism of condensed sets is surjective
on sections over every extremally disconnected space (Mathlib's
`CondensedSet.epi_iff_surjective_on_stonean`). In particular every morphism from the one-point
condensed set lifts along an epimorphism.

Consequently the free condensed `R`-module `R[S]` on an extremally disconnected `S` is a projective
condensed module (`Stonean.projective_free_toCondensed`).

## References

* D. Clausen and P. Scholze, *Lectures on condensed mathematics*, Lecture II.
-/

public section

universe u

open CategoryTheory

/-- The condensed set of an extremally disconnected compact Hausdorff space is projective. -/
instance Stonean.projective_toCondensed (S : Stonean.{u}) : Projective S.toCondensed where
  factors {_ _} f p _ := by
    obtain ⟨z, hz⟩ := (CondensedSet.epi_iff_surjective_on_stonean p).1 inferInstance S
      ((coherentTopology CompHaus.{u}).uliftYonedaEquiv.{u + 1} f)
    -- `S.toCondensed` is by definition the condensed set of the compact Hausdorff space `S`.
    exact (CompHaus.exists_comp_eq_iff_exists_app_eq (S := S.compHaus) f p).2 ⟨z, hz⟩

/-- The free condensed module on an extremally disconnected compact Hausdorff space is
projective. -/
instance Stonean.projective_free_toCondensed (R : Type (u + 1)) [Ring R] (S : Stonean.{u}) :
    Projective ((Condensed.free R).obj S.toCondensed) :=
  -- `Condensed.free R` is by definition `Sheaf.composeAndSheafify _ (ModuleCat.free R)`.
  Sheaf.projective_composeAndSheafify_obj (ModuleCat.adj R) S.toCondensed
