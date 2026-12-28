/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Dominance
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Cone dominance through coweights

Cone dominance `x ≤ y` (`RootPairing.rootConeLE`) says that `y - x` is a nonnegative combination
of the simple roots. A coweight `c` nonnegative on the simple roots is monotone for it
(`RootPairing.toLinearMap_apply_le_of_rootConeLE`), and over an ordered field these coweights
detect the order: `x ≤ y` exactly when `⟨x, c⟩ ≤ ⟨y, c⟩` for all of them. This is Farkas' lemma
for the finitely generated cone of the simple roots, whose separating linear forms are pairings
with coweights because the root pairing is perfect. The coweights vanishing on the simple roots
are among them, together with their negatives, so the test includes the equality of central
components (`RootPairing.toLinearMap_apply_eq_of_rootConeLE`).

## Main results

* `RootPairing.rootConeLE_iff_forall_toLinearMap_apply_le`: over an ordered field, cone dominance
  is detected by the coweights nonnegative on the simple roots.

## References

* G. Boxer and V. Pilloni, *Higher Coleman theory*, §5.9, where slopes are compared in cone
  dominance.
-/

public section

namespace RootPairing

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] [AddCommGroup N] [Module K N] (P : RootPairing ι K M N) (b : P.Base)

/-- **Cone dominance is detected by the coweights nonnegative on the simple roots**: over an
ordered field, `x ≤ y` exactly when `⟨x, c⟩ ≤ ⟨y, c⟩` for every coweight `c` with `⟨αᵢ, c⟩ ≥ 0`
for all simple roots `αᵢ`. These coweights include those vanishing on the simple roots and their
negatives, so the condition includes the equality of the pairings with these, the central
components. -/
theorem rootConeLE_iff_forall_toLinearMap_apply_le {x y : M} :
    P.rootConeLE b x y ↔
      ∀ c : N, (∀ i ∈ b.support, 0 ≤ P.root' i c) → P.toLinearMap x c ≤ P.toLinearMap y c := by
  refine ⟨fun h c hc ↦ P.toLinearMap_apply_le_of_rootConeLE b h hc, fun h ↦ ?_⟩
  rw [rootConeLE_iff_sub_mem_hull]
  by_contra hxy
  obtain ⟨f, hf, hlt⟩ := Submodule.FG.exists_cone_dual_nonneg_and_lt_zero
    (Submodule.fg_span ((b.support.finite_toSet).image P.root)) hxy
  -- The separating form `f` is the pairing with a coweight, as the root pairing is perfect.
  have hc (m : M) : P.toLinearMap m (P.toLinearMap.flip.toPerfPair.symm f) = f m :=
    P.toLinearMap.apply_toPerfPair_flip f m
  have hle := h (P.toLinearMap.flip.toPerfPair.symm f) fun i hi ↦ by
    rw [root', hc]
    exact hf _ (PointedCone.subset_hull ⟨i, hi, rfl⟩)
  rw [hc, hc] at hle
  rw [map_sub] at hlt
  linarith

end RootPairing
