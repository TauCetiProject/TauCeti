/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Canonical.Graph.Points
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Canonical.HalfFrobenius.Points
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Datum.Assembly

/-!
# The canonical Steinberg map of every valid Lie-type index

For a valid Lie-type index `d`, the canonical Steinberg map
`TauCeti.ValidLieTypeIndex.canonicalSteinberg` is the endomorphism `Fᶜ_d` of the canonical
ambient group `Gᶜ_d`, the points of the simply connected Chevalley group of the type of `d` over
the algebraic closure of its prime field. It is

* the odd power `τ ^ (2m + 1)` of the exceptional isogeny on the Suzuki, Ree and Tits indices
  (`TauCeti.SuzukiReeIndex.canonicalSteinberg`), and
* the pinned graph automorphism after the `q`-power Frobenius, `γ_σ ∘ Frob_q`, on the other
  thirteen families (`TauCeti.GraphTwistedIndex.canonicalSteinberg`),

selected by the predicate `TauCeti.LieTypeIndex.UsesHalfFrobenius`, exactly as the root-datum
Steinberg map `TauCeti.ValidLieTypeIndex.datumSteinberg` is. On both branches it pulls characters
of the canonical torus back by the weight map of that root-datum map.

## Main definitions

* `TauCeti.ValidLieTypeIndex.canonicalSteinberg`: the canonical Steinberg map of a valid index.

## Main results

* `TauCeti.ValidLieTypeIndex.isCharacterMap_canonicalSteinberg`: the canonical Steinberg map pulls
  characters of the canonical torus back by the weight map of
  `TauCeti.ValidLieTypeIndex.datumSteinberg`.

## References

* R. Steinberg, *Endomorphisms of linear algebraic groups*, Mem. Amer. Math. Soc. **80** (1968),
  §11.
* R. W. Carter, *Finite Groups of Lie Type*, Wiley (1985), §1.17.
-/

public section

namespace TauCeti.ValidLieTypeIndex

noncomputable section

variable (d : ValidLieTypeIndex)

/-- **The canonical Steinberg map of a valid Lie-type index**: the odd power of the exceptional
isogeny on the Suzuki, Ree and Tits indices, and the graph automorphism after the `q`-power
Frobenius on the other thirteen families, as an endomorphism of the canonical ambient group. -/
def canonicalSteinberg : d.CanonicalAmbientGroup →* d.CanonicalAmbientGroup :=
  if h : d.val.UsesHalfFrobenius then SuzukiReeIndex.canonicalSteinberg ⟨d, h⟩
  else GraphTwistedIndex.canonicalSteinberg ⟨d, h⟩

/-- **The half-Frobenius branch of the canonical Steinberg map**: on the Suzuki, Ree and Tits
indices it is `TauCeti.SuzukiReeIndex.canonicalSteinberg`. -/
theorem canonicalSteinberg_of_usesHalfFrobenius (h : d.val.UsesHalfFrobenius) :
    d.canonicalSteinberg = SuzukiReeIndex.canonicalSteinberg ⟨d, h⟩ := by
  rw [canonicalSteinberg, dite_eq_left h]

/-- **The graph-twisted branch of the canonical Steinberg map**: on the other thirteen families it
is `TauCeti.GraphTwistedIndex.canonicalSteinberg`. -/
theorem canonicalSteinberg_of_not_usesHalfFrobenius (h : ¬d.val.UsesHalfFrobenius) :
    d.canonicalSteinberg = GraphTwistedIndex.canonicalSteinberg ⟨d, h⟩ := by
  rw [canonicalSteinberg, dite_eq_right h]

/-- **Character compatibility of the canonical Steinberg map**: on the canonical torus, in
fundamental-weight coordinates, the canonical Steinberg map pulls characters back by the weight
map of the root-datum Steinberg map of the index. -/
theorem isCharacterMap_canonicalSteinberg :
    IsCharacterMap d.canonicalTorus d.canonicalSteinberg d.datumSteinberg.weightMap := by
  by_cases h : d.val.UsesHalfFrobenius
  · rw [canonicalSteinberg_of_usesHalfFrobenius d h, datumSteinberg_of_usesHalfFrobenius d h]
    exact SuzukiReeIndex.isCharacterMap_canonicalSteinberg ⟨d, h⟩
  · rw [canonicalSteinberg_of_not_usesHalfFrobenius d h,
      datumSteinberg_of_not_usesHalfFrobenius d h]
    exact GraphTwistedIndex.isCharacterMap_canonicalSteinberg ⟨d, h⟩

end

end TauCeti.ValidLieTypeIndex
