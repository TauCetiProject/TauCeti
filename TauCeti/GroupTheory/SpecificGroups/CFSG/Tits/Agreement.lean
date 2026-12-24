/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.SpecialIsogeny.F4.Basic
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Tits.CharacterMap

/-!
# The Tits carrier of type `F₄` and the simply connected group

The Tits construction is built on an explicit carrier: the points over the algebraic closure `K`
of `𝔽₂` of the twenty-six-dimensional short-root group scheme over `𝔽₂`, with Steinberg
endomorphism its exceptional endomorphism `σ`. This file relates that carrier to the elementary
subgroup `E(K)` of the simply connected Chevalley group `G_sc(F₄)` over the same field, through
the comparison `TauCeti.DynkinType.f4ShortRootComparison`, an injective homomorphism
`ι : E(K) → AmbientGroup`.

For the Tits index `d`, with its Bourbaki-numbered simple root subgroups `x_{±i}`, its weight
torus `T` and its Steinberg endomorphism `F_d`, and for `τ` the exceptional isogeny
`TauCeti.DynkinType.f4ChevalleySpecialIsogeny` of `E(K)`,

```text
ι (x_{±αᵢ}(u)) = x_{±i}(u),        ι (T(s)) = T(s),        ι (τ g) = F_d (ι g).
```

The node and coordinate indices of the index are carried to those of `F₄` by the rank
identification `d.rank_eq_four`, with no permutation. The same statements for the Ree indices,
whose Steinberg endomorphism is matched with the odd iterate `τ^[2m+1]`, are in
`TauCeti.GroupTheory.SpecificGroups.CFSG.ReeF4.Agreement`.

Nothing here asserts that `ι` is surjective, nor that `E(K)` is the whole group of points of
`G_sc(F₄)` over `K`.

## Main results

* `TauCeti.TitsLieIndex.f4ShortRootComparison_eq_simpleRootSubgroup`,
  `TauCeti.TitsLieIndex.f4ShortRootComparison_eq_negativeSimpleRootSubgroup` and
  `TauCeti.TitsLieIndex.f4ShortRootComparison_eq_weightTorus`: the comparison matches the signed
  simple root subgroups and the torus of the Tits index.
* `TauCeti.TitsLieIndex.f4ShortRootComparison_f4ChevalleySpecialIsogeny_eq_steinberg`: the
  comparison carries `τ` to the Steinberg endomorphism of the index.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 10, Theorem 28.
* R. W. Carter, *Simple Groups of Lie Type*, §§12.3–12.4 and 14.4.
-/

public section

open Multiplicative TauCeti.DynkinType

namespace TauCeti.TitsLieIndex

variable (d : TitsLieIndex)

-- A high-priority pre-simplification lemma: the F₄-level `simp↓` lemma on the same left-hand side
-- would otherwise rewrite it to the carrier's form, which the index's simp lemmas do not match.
/-- **The comparison on the positive simple root subgroups of the Tits index**: the positive
simple root element of `G_sc(F₄)` at the node of `i` goes to the index's positive simple root
element at `i`, with the same parameter. -/
@[simp↓ high]
theorem f4ShortRootComparison_eq_simpleRootSubgroup (i : Fin d.val.rank)
    (u : Multiplicative d.val.Closure) :
    f4ShortRootComparison valid_F4 d.val.Closure
        ⟨(F4.scChevalleyDatum valid_F4).rootSubgroupPoints
            (F4.simpleIndex valid_F4 (finCongr d.rank_eq_four i)) d.val.Closure u,
          (F4.scChevalleyDatum valid_F4).rootSubgroupPoints_mem_elementarySubgroup _ _ u⟩ =
      d.simpleRootSubgroup i u := by
  rw [simpleRootSubgroup_def]
  exact f4ShortRootComparison_rootSubgroupPoints_simpleIndex _ u

-- A high-priority pre-simplification lemma: the F₄-level `simp↓` lemma on the same left-hand side
-- would otherwise rewrite it to the carrier's form, which the index's simp lemmas do not match.
/-- **The comparison on the negative simple root subgroups of the Tits index**: the negative
simple root element of `G_sc(F₄)` at the node of `i` goes to the index's negative simple root
element at `i`, with the same parameter. -/
@[simp↓ high]
theorem f4ShortRootComparison_eq_negativeSimpleRootSubgroup (i : Fin d.val.rank)
    (u : Multiplicative d.val.Closure) :
    f4ShortRootComparison valid_F4 d.val.Closure
        ⟨(F4.scChevalleyDatum valid_F4).rootSubgroupPoints
            ((F4.simplyConnectedRootDatum valid_F4).reflectionPerm
              (F4.simpleIndex valid_F4 (finCongr d.rank_eq_four i))
              (F4.simpleIndex valid_F4 (finCongr d.rank_eq_four i))) d.val.Closure u,
          (F4.scChevalleyDatum valid_F4).rootSubgroupPoints_mem_elementarySubgroup _ _ u⟩ =
      d.negativeSimpleRootSubgroup i u := by
  rw [negativeSimpleRootSubgroup_def]
  exact f4ShortRootComparison_rootSubgroupPoints_reflectionPerm_simpleIndex _ u

-- A high-priority pre-simplification lemma: the F₄-level `simp↓` lemma on the same left-hand side
-- would otherwise rewrite it to the carrier's form, which the index's simp lemmas do not match.
/-- **The comparison on the torus of the Tits index**: the torus point of `G_sc(F₄)` whose
fundamental-weight coordinates are those of `s`, read through the rank identification, goes to
the index's weight torus point at `s`. -/
@[simp↓ high]
theorem f4ShortRootComparison_eq_weightTorus (s : Fin d.val.rank → d.val.Closureˣ) :
    f4ShortRootComparison valid_F4 d.val.Closure
        (F4.scElementaryTorusPoints valid_F4 d.val.Closure
          (fun j => s (finCongr d.rank_eq_four.symm j))) =
      d.weightTorus s := by
  rw [weightTorus_apply]
  exact f4ShortRootComparison_scElementaryTorusPoints _

-- A pre-simplification lemma: `f4ShortRootComparison_f4ChevalleySpecialIsogeny` rewrites the same
-- left-hand side to the carrier's exceptional endomorphism, so this equation must fire first.
/-- **The comparison intertwines the Steinberg endomorphism of the Tits index with `τ`**: the
image of `τ g`, for `τ` the exceptional isogeny of `E(K)`, is the Steinberg endomorphism of the
index applied to the image of `g`. -/
@[simp↓]
theorem f4ShortRootComparison_f4ChevalleySpecialIsogeny_eq_steinberg
    (g : (F4.scChevalleyDatum valid_F4).elementarySubgroup d.val.Closure) :
    f4ShortRootComparison valid_F4 d.val.Closure
        (f4ChevalleySpecialIsogeny valid_F4 d.val.Closure g) =
      d.steinberg (f4ShortRootComparison valid_F4 d.val.Closure g) := by
  rw [f4ShortRootComparison_f4ChevalleySpecialIsogeny, steinberg_def]

end TauCeti.TitsLieIndex
