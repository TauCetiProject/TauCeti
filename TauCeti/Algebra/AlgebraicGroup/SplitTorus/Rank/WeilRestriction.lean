/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Rank.Basic
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.WeilRestriction

/-!
# The split rank of a Weil restriction

Let `L / k` be a finite extension of fields and let `G₀` be an affine group over `L` with coordinate
ring `H`. This file proves that the split rank of the Weil restriction `Res G₀` over `k` is the
split rank of `G₀` over `L`. A homomorphism from a split torus `T` over `k` to `Res G₀` is a closed
immersion if and only if the corresponding homomorphism `T_L → G₀` is.

The statement fails for a finite étale algebra `L` that is not a field: for `L = k × k` and
`G₀ = (𝔾ₘ, 1)` the Weil restriction is `𝔾ₘ`, of split rank `1`, but `𝔾ₘ` over `L` is not a closed
subgroup of `G₀`.

## Main results

* `TauCeti.splitRank_weilRestriction`: the split rank of `Res G₀` over `k` is that of `G₀` over `L`.

## References

* A. Borel, J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), §6.
-/

public section

namespace TauCeti

open Algebra.WeilRestriction in
/-- **The split rank of a Weil restriction.** For a finite extension `L / k` of fields and an affine
group `G₀` over `L`, the split rank of `Res G₀` over `k` is the split rank of `G₀` over `L`. -/
@[simp]
theorem splitRank_weilRestriction (k L H : Type*) [Field k] [Field L] [Algebra k L]
    [Module.Finite k L] [CommRing H] [Bialgebra L H] :
    splitRank k (Algebra.WeilRestriction k L H) = splitRank L H := by
  rw [splitRank_def, splitRank_def]
  refine congrArg sSup (Set.ext fun r ↦ ⟨fun ⟨f, hf⟩ ↦ ⟨_,
    (surjective_monoidAlgebraBaseChange_comp_universalPointBialgHom_iff f).2 hf⟩, fun ⟨g, hg⟩ ↦ ?_⟩)
  obtain ⟨f, rfl⟩ :=
    (bijective_monoidAlgebraBaseChange_comp_universalPointBialgHom (k := k)).surjective g
  exact ⟨f, (surjective_monoidAlgebraBaseChange_comp_universalPointBialgHom_iff f).1 hg⟩

end TauCeti
