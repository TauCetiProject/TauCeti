/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski
import TauCeti.CategoryTheory.Sites.Sieves.Basic

/-!
# Two-member Zariski covers

Two open subschemes whose union is the ambient scheme generate a covering sieve.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

/-- The inclusions of two opens that cover a scheme generate a Zariski covering sieve. -/
theorem ofTwoArrows_mem_zariskiTopology {X : Scheme.{u}} {U V : X.Opens} (h : U ⊔ V = ⊤) :
    Sieve.ofTwoArrows U.ι V.ι ∈ zariskiTopology X := by
  let opens := pairFunction U V
  have cover : TopologicalSpace.IsOpenCover opens := by
    unfold TopologicalSpace.IsOpenCover
    rw [← WalkingPair.equivBool.symm.surjective.iSup_comp opens]
    simpa only [iSup_bool_eq, Function.comp_apply, WalkingPair.equivBool_symm_apply_true,
      WalkingPair.equivBool_symm_apply_false, opens, pairFunction_left, pairFunction_right] using h
  let 𝒰 := X.openCoverOfIsOpenCover opens cover
  refine GrothendieckTopology.superset_covering _ (Sieve.ofArrows_le_iff.mpr ?_)
    𝒰.mem_grothendieckTopology
  intro j
  cases j
  · exact Sieve.ofArrows_mk _ _ WalkingPair.left
  · exact Sieve.ofArrows_mk _ _ WalkingPair.right

end AlgebraicGeometry.Scheme
