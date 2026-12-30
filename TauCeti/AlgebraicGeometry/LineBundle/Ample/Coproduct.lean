/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic

/-!
# Ample line bundles on finite coproducts

A line bundle on a finite coproduct `∐ X` of schemes is ample exactly when its restriction to
each summand is. The summands are the basic opens of the idempotent functions which are `1` on one
summand and `0` on the others, so this is an instance of the criterion for ampleness on a finite
cover by basic opens of global functions.

## Main results

* `TauCeti.AlgebraicGeometry.exists_basicOpen_eq_opensRange_sigmaι`: each summand of a coproduct is
  the basic open of a global function.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_iff_forall_isAmple_pullback_sigmaι`:
  ampleness on a finite coproduct is ampleness on each summand.

## References

* [The Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS), for ample invertible
  sheaves.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u v

namespace TauCeti.AlgebraicGeometry

/-- **Each summand of a coproduct of schemes is a basic open.** It is the nonvanishing locus of the
global function which is `1` on this summand and `0` on the others. -/
theorem exists_basicOpen_eq_opensRange_sigmaι {ι : Type v} [Small.{u} ι] (X : ι → Scheme.{u})
    (i : ι) :
    ∃ g : Γ(∐ X, ⊤), (∐ X).basicOpen g = (Sigma.ι X i).opensRange := by
  classical
  let U (j : ι) : (∐ X).Opens := (Sigma.ι X j).opensRange
  have hdisj {j k : ι} (hjk : j ≠ k) : U j ⊓ U k = ⊥ :=
    (disjoint_opensRange_sigmaι X j k hjk).eq_bot
  -- Glue the functions `1` on the summand `i` and `0` on the others, which are pairwise disjoint.
  obtain ⟨g, hg, -⟩ := (∐ X).sheaf.existsUnique_gluing' U ⊤ (fun j ↦ homOfLE le_top)
    (sigmaOpenCover X).iSup_opensRange.ge (fun j ↦ if j = i then 1 else 0) fun j k ↦ by
      by_cases hjk : j = k
      · subst hjk; rfl
      · have : Subsingleton Γ(∐ X, U j ⊓ U k) := by rw [hdisj hjk]; infer_instance
        exact Subsingleton.elim (α := Γ(∐ X, U j ⊓ U k)) _ _
  have hb (j : ι) : U j ⊓ (∐ X).basicOpen g = if j = i then U j else ⊥ := by
    rw [← Scheme.basicOpen_res _ g (homOfLE le_top).op]
    refine (congrArg (∐ X).basicOpen (hg j)).trans ?_
    split_ifs
    · exact Scheme.basicOpen_one _
    · exact Scheme.basicOpen_zero _ _
  refine ⟨g, ?_⟩
  calc (∐ X).basicOpen g = (⨆ j, U j) ⊓ (∐ X).basicOpen g := by
        rw [show ⨆ j, U j = ⊤ from (sigmaOpenCover X).iSup_opensRange, top_inf_eq]
    _ = U i := by rw [iSup_inf_eq, iSup_congr hb, iSup_ite, iSup_iSup_eq_left]; simp

namespace LineBundleClass

/-- **Ampleness on a finite coproduct.** A line-bundle class on a finite coproduct of schemes is
ample exactly when its restriction to each summand is ample. -/
theorem isAmple_iff_forall_isAmple_pullback_sigmaι {ι : Type v} [Finite ι] {X : ι → Scheme.{u}}
    {a : LineBundleClass (∐ X)} :
    a.IsAmple ↔ ∀ i, (pullback (Sigma.ι X i) a).IsAmple := by
  refine ⟨fun h i ↦ h.pullback _, fun h ↦ ?_⟩
  choose g hg using exists_basicOpen_eq_opensRange_sigmaι X
  refine IsAmple.of_iSup_basicOpen_eq_top g ?_ fun i ↦ ?_
  · simp_rw [hg]
    exact (sigmaOpenCover X).iSup_opensRange
  · rw [hg, ← isAmple_pullback_iff_of_isOpenImmersion]
    exact h i

end LineBundleClass

end TauCeti.AlgebraicGeometry
