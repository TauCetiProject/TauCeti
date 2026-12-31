/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic

/-!
# Ample line bundles over finite coproducts

Let `f : Y ⟶ ∐ X` be a morphism to a finite coproduct of schemes. The summands `X i` are basic opens
of global functions (`TauCeti.AlgebraicGeometry.exists_basicOpen_eq_opensRange_sigmaι`), and hence
so are their inverse images `Y ×[∐ X] X i` in `Y`. By the criterion for ampleness on a finite cover
by basic opens of global functions, a line bundle on `Y` is ample exactly when its restriction to
each of these inverse images is. For `f` the identity these are the summands of the coproduct.

## Main result

* `TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_iff_forall_isAmple_pullback_fst_sigmaι`:
  ampleness over a finite coproduct is ampleness over each summand.

## References

* [The Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS), for ample invertible
  sheaves.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u v

namespace TauCeti.AlgebraicGeometry

namespace LineBundleClass

/-- **Ampleness over a finite coproduct.** Let `f` be a morphism from `Y` to a finite coproduct of
schemes. A line-bundle class on `Y` is ample exactly when its restriction to the inverse image of
each summand is ample. -/
theorem isAmple_iff_forall_isAmple_pullback_fst_sigmaι {ι : Type v} [Finite ι]
    {X : ι → Scheme.{u}} {Y : Scheme.{u}} (f : Y ⟶ ∐ X) {a : LineBundleClass Y} :
    a.IsAmple ↔ ∀ i, (pullback (Limits.pullback.fst f (Sigma.ι X i)) a).IsAmple := by
  refine ⟨fun h i ↦ h.pullback _, fun h ↦ ?_⟩
  choose g hg using exists_basicOpen_eq_opensRange_sigmaι X
  have hf (i : ι) :
      Y.basicOpen (f.appTop (g i)) = (Limits.pullback.fst f (Sigma.ι X i)).opensRange := by
    rw [← Scheme.preimage_basicOpen_top, hg, Scheme.Hom.opensRange_pullbackFst]
  refine IsAmple.of_iSup_basicOpen_eq_top (fun i ↦ f.appTop (g i)) ?_ fun i ↦ ?_
  · simp_rw [← Scheme.preimage_basicOpen_top, hg, ← Scheme.Hom.preimage_iSup]
    exact (congrArg (f ⁻¹ᵁ ·) (sigmaOpenCover X).iSup_opensRange).trans f.preimage_top
  · rw [hf, ← isAmple_pullback_iff_of_isOpenImmersion]
    exact h i

end LineBundleClass

end TauCeti.AlgebraicGeometry
