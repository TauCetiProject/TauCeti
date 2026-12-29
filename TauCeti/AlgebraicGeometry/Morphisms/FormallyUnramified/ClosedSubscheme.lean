/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Formal unramifiedness over a closed subscheme and its complement

Let `f : X ⟶ Y` be a morphism locally of finite type and `Z` a closed subscheme of `Y`, with
ideal sheaf `I`. If the base change of `f` to `Z` and the restriction of `f` over the open
complement of `Z` are formally unramified, then `f` is formally unramified
(`AlgebraicGeometry.FormallyUnramified.of_subschemeι_of_support_compl`).

This holds for every closed subscheme structure on the closed set, since by the fibre criterion
unramifiedness is a condition on the fibres over the points of `Y`, and the residue field of a
point of `Z` maps to `Y` through `Z`. It fails without the finiteness hypothesis: for a discrete
valuation ring `R` with fraction field `K`, the square-zero extension `R ⊕ K/R` of `R` is not
formally unramified over `R`, while its base changes to `K` and to the residue field of `R` are
these two fields.

## References

* The Stacks Project, Tag 02G8 (the fibre criterion for unramified morphisms).
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- A morphism `f : X ⟶ Y` locally of finite type is formally unramified if its base change to
the closed subscheme of an ideal sheaf `I` of `Y` and its restriction over the open complement
of the support of `I` are formally unramified. -/
theorem FormallyUnramified.of_subschemeι_of_support_compl (f : X ⟶ Y) [LocallyOfFiniteType f]
    (I : Y.IdealSheafData) (hI : FormallyUnramified (pullback.snd f I.subschemeι))
    (hU : FormallyUnramified (f ∣_ I.support.compl)) : FormallyUnramified f := by
  refine .of_formallyUnramified_fiberToSpecResidueField f fun y ↦ ?_
  -- The goal is about `f.fiberToSpecResidueField y`, which is by definition the projection
  -- `pullback.snd f (Y.fromSpecResidueField y)`; Mathlib states no equation for it.
  by_cases hy : y ∈ I.support
  · -- The residue field of a point of the support maps to `Y` through the closed subscheme.
    obtain ⟨z, hz⟩ := I.range_subschemeι.ge hy
    obtain ⟨e, he⟩ := I.subschemeι.exists_comp_eq_fromSpecResidueField hz
    exact MorphismProperty.pullback_snd_of_comp_eq (P := @FormallyUnramified) f _ e he hI
  · -- The residue field of any other point maps to `Y` through the open complement.
    obtain ⟨z, hz⟩ : y ∈ Set.range (Scheme.Opens.ι I.support.compl) := by
      rwa [Scheme.Opens.range_ι, TopologicalSpace.Closeds.coe_compl, Set.mem_compl_iff,
        SetLike.mem_coe]
    obtain ⟨e, he⟩ := (Scheme.Opens.ι I.support.compl).exists_comp_eq_fromSpecResidueField hz
    have hs : FormallyUnramified (pullback.snd f (Scheme.Opens.ι I.support.compl)) := by
      rwa [← (isPullback_morphismRestrict f I.support.compl).flip.isoPullback_inv_snd,
        MorphismProperty.cancel_left_of_respectsIso (P := @FormallyUnramified)]
    exact MorphismProperty.pullback_snd_of_comp_eq (P := @FormallyUnramified) f _ e he hs

end AlgebraicGeometry
