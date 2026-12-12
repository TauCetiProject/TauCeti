/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
import TauCeti.LinearAlgebra.RootSystem.Finite.G2.RootString
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced

/-!
# The positive roots of the pinned `G₂` datum as reflections of its simple roots

Let `α` be the short and `β` the long simple root of the pinned simply connected root datum of
type `G₂`, so that `⟨β, α^∨⟩ = -3`. With these two roots the datum is an embedded `G₂` root
pairing in the sense of Mathlib's `RootPairing.EmbeddedG2`, whose four further positive roots are
iterated reflections of `α` and `β` in each other:

```text
α + β = s_β α,    2α + β = s_α (α + β),    3α + β = s_α β,    3α + 2β = s_β (3α + β).
```

This file records these roots with their additive relations, read off from
`RootPairing.EmbeddedG2`, and the reflections relating them.

## Main results

* `TauCeti.DynkinType.exists_g2_roots`: the roots `α + β`, `2α + β`, `3α + β` and `3α + 2β`,
  written as sums of roots and as reflections of one another in the simple roots.

## References

* N. Bourbaki, *Groupes et algèbres de Lie*, Chapitre VI, Planche IX.
-/

public section

namespace TauCeti.DynkinType

/-- **The positive roots of `G₂` as reflections of the simple roots.** For the short simple root
`α` and the long simple root `β`, the roots `γ = α + β`, `δ = 2α + β`, `ε = 3α + β` and
`ζ = 3α + 2β` satisfy `s_β γ = α`, `s_α δ = γ`, `s_α ε = β` and `s_β ζ = ε`. -/
theorem exists_g2_roots {ht : G2.Valid} {i j : Fin G2.rank} (hji : G2.cartanMatrix j i = -3) :
    ∃ γ δ ε ζ : Fin G2.numRoots,
      (G2.simplyConnectedRootDatum ht).root γ =
        (G2.simplyConnectedRootDatum ht).root (G2.simpleIndex ht i) +
          (G2.simplyConnectedRootDatum ht).root (G2.simpleIndex ht j) ∧
      (G2.simplyConnectedRootDatum ht).root δ =
        (G2.simplyConnectedRootDatum ht).root (G2.simpleIndex ht i) +
          (G2.simplyConnectedRootDatum ht).root γ ∧
      (G2.simplyConnectedRootDatum ht).root ε =
        (G2.simplyConnectedRootDatum ht).root (G2.simpleIndex ht i) +
          (G2.simplyConnectedRootDatum ht).root δ ∧
      (G2.simplyConnectedRootDatum ht).root ζ =
        (G2.simplyConnectedRootDatum ht).root δ + (G2.simplyConnectedRootDatum ht).root γ ∧
      (G2.simplyConnectedRootDatum ht).reflectionPerm (G2.simpleIndex ht j) γ =
        G2.simpleIndex ht i ∧
      (G2.simplyConnectedRootDatum ht).reflectionPerm (G2.simpleIndex ht i) δ = γ ∧
      (G2.simplyConnectedRootDatum ht).reflectionPerm (G2.simpleIndex ht i) ε =
        G2.simpleIndex ht j ∧
      (G2.simplyConnectedRootDatum ht).reflectionPerm (G2.simpleIndex ht j) ζ = ε := by
  have := G2.isReduced_simplyConnectedRootDatum ht
  -- The pinned datum is an embedded `G₂` with short root `α_i` and long root `α_j`.
  let _ : (G2.simplyConnectedRootDatum ht).EmbeddedG2 :=
    { long := G2.simpleIndex ht j
      short := G2.simpleIndex ht i
      pairingIn_long_short := by rw [pairingIn_simpleIndex, hji] }
  exact ⟨_, _, _, _, RootPairing.EmbeddedG2.shortAddLongRoot_eq _,
    RootPairing.EmbeddedG2.twoShortAddLongRoot_eq_shortRoot_add _,
    RootPairing.EmbeddedG2.threeShortAddLongRoot_eq_shortRoot_add _,
    RootPairing.EmbeddedG2.threeShortAddTwoLongRoot_eq_twoShortAddLongRoot_add _,
    RootPairing.reflectionPerm_self _ _ _, RootPairing.reflectionPerm_self _ _ _,
    RootPairing.reflectionPerm_self _ _ _, RootPairing.reflectionPerm_self _ _ _⟩

end TauCeti.DynkinType
