/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
import TauCeti.AlgebraicGeometry.Scheme.Opens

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
    ∃ g : Γ(∐ X, ⊤), (∐ X).basicOpen g = (Sigma.ι X i).opensRange :=
  (∐ X).exists_basicOpen_eq_of_isCompl
    (W := ⟨(Set.range (Sigma.ι X i))ᶜ, (isClopen_range_sigmaι X i).compl.isOpen⟩)
    (IsCompl.of_eq (Opens.ext (Set.inter_compl_self _)) (Opens.ext (Set.union_compl_self _)))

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
