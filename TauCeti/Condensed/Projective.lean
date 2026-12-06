/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.Condensed.Epi
public import Mathlib.Condensed.Functors

/-!
# Extremally disconnected spaces give projective condensed sets

The condensed set represented by an extremally disconnected compact Hausdorff space `S` is a
projective object of `CondensedSet` (`Stonean.projective_toCondensed`): morphisms out of it are
sections over `S`, and an epimorphism of condensed sets is surjective on sections over every
extremally disconnected space (Mathlib's `CondensedSet.epi_iff_surjective_on_stonean`). In
particular every morphism from the one-point condensed set lifts along an epimorphism.

## References

* D. Clausen and P. Scholze, *Lectures on condensed mathematics*, Lecture II.
-/

public section

universe u

open CategoryTheory

/-- The condensed set of an extremally disconnected compact Hausdorff space is projective. -/
instance Stonean.projective_toCondensed (S : Stonean.{u}) : Projective S.toCondensed where
  factors {_ _} f p _ := by
    let K := coherentTopology CompHaus.{u}
    obtain ⟨z, hz⟩ := (CondensedSet.epi_iff_surjective_on_stonean p).1 inferInstance S
      (K.uliftYonedaEquiv.{u + 1} f)
    -- `uliftYonedaEquiv_comp` holds by `rfl`; it is applied as a term because `rw` cannot see
    -- `S.toCondensed` as the lifted representable sheaf.
    exact ⟨K.uliftYonedaEquiv.{u + 1}.symm z, K.uliftYonedaEquiv.{u + 1}.injective
      ((K.uliftYonedaEquiv_comp _ p).trans (by rwa [Equiv.apply_symm_apply]))⟩
