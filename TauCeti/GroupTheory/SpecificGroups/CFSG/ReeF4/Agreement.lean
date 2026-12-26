/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.SpecialIsogeny.F4.Basic
public import TauCeti.GroupTheory.SpecificGroups.CFSG.ReeF4.CharacterMap

/-!
# The Ree carrier of type `F₄` and the simply connected group

The Ree groups `²F₄(2^(2m+1))` are built on an explicit carrier: the points over the algebraic
closure `K` of `𝔽₂` of the twenty-six-dimensional short-root group scheme over `𝔽₂`, with
Steinberg endomorphism the odd power `σ ^ (2m+1)` of its exceptional endomorphism `σ`. This file
relates that carrier to the elementary subgroup `E(K)` of the simply connected Chevalley group
`G_sc(F₄)` over the same field, through the comparison `TauCeti.DynkinType.f4ShortRootComparison`,
an injective homomorphism `ι : E(K) → AmbientGroup`.

For a Ree index `d` of type `F₄`, with its Bourbaki-numbered simple root subgroups `x_{±i}`, its
weight torus `T` and its Steinberg endomorphism `F_d`, and for `τ` the exceptional isogeny
`TauCeti.DynkinType.f4ChevalleySpecialIsogeny` of `E(K)`,

```text
ι (x_{±αᵢ}(u)) = x_{±i}(u),        ι (T(s)) = T(s),        ι (τ^[2m+1] g) = F_d (ι g).
```

The node and coordinate indices of the index are carried to those of `F₄` by the rank
identification `d.rank_eq_four`, with no permutation. The same statements for the Tits index are
in `TauCeti.GroupTheory.SpecificGroups.CFSG.Tits.Agreement`.

Nothing here asserts that `ι` is surjective, nor that `E(K)` is the whole group of points of
`G_sc(F₄)` over `K`.

## Main results

* `TauCeti.ReeF4LieIndex.f4ShortRootComparison_eq_simpleRootSubgroup`,
  `TauCeti.ReeF4LieIndex.f4ShortRootComparison_eq_negativeSimpleRootSubgroup` and
  `TauCeti.ReeF4LieIndex.f4ShortRootComparison_eq_weightTorus`: the comparison matches the signed
  simple root subgroups and the torus of a Ree index of type `F₄`.
* `TauCeti.ReeF4LieIndex.f4ShortRootComparison_iterate_eq_steinberg`: the comparison carries the
  odd iterate `τ^[2m+1]` to the Steinberg endomorphism of the index.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 10, Theorem 28.
* R. W. Carter, *Simple Groups of Lie Type*, §§12.3–12.4 and 14.4.
* A.-C. Radu, *On the cohomology of the Ree groups and kernels of exceptional isogenies*,
  arXiv:2108.06291v2, §2.2, for the odd-power construction.
-/

public section

open Multiplicative TauCeti.DynkinType

namespace TauCeti.ReeF4LieIndex

variable (d : ReeF4LieIndex)

-- A high-priority pre-simplification lemma: the F₄-level `simp↓` lemma on the same left-hand side
-- would otherwise rewrite it to the carrier's form, which the index's simp lemmas do not match.
/-- **The comparison on the positive simple root subgroups of a Ree index of type `F₄`**: the
positive simple root element of `G_sc(F₄)` at the node of `i` goes to the index's positive simple
root element at `i`, with the same parameter. -/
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
/-- **The comparison on the negative simple root subgroups of a Ree index of type `F₄`**: the
negative simple root element of `G_sc(F₄)` at the node of `i` goes to the index's negative simple
root element at `i`, with the same parameter. -/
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
/-- **The comparison on the torus of a Ree index of type `F₄`**: the torus point of `G_sc(F₄)`
whose fundamental-weight coordinates are those of `s`, read through the rank identification,
goes to the index's weight torus point at `s`. -/
@[simp↓ high]
theorem f4ShortRootComparison_eq_weightTorus (s : Fin d.val.rank → d.val.Closureˣ) :
    f4ShortRootComparison valid_F4 d.val.Closure
        (F4.scElementaryTorusPoints valid_F4 d.val.Closure
          (fun j => s (finCongr d.rank_eq_four.symm j))) =
      d.weightTorus s := by
  rw [weightTorus_apply]
  exact f4ShortRootComparison_scElementaryTorusPoints _

/-- **The comparison intertwines the Steinberg endomorphisms of a Ree index of type `F₄`**: the
image of `τ^[2m+1] g`, the `(2m+1)`-st iterate of the exceptional isogeny `τ` of `E(K)` at `g`, is
the Steinberg endomorphism of the index applied to the image of `g`, for `2m+1` the odd field
exponent of the index. -/
@[simp]
theorem f4ShortRootComparison_iterate_eq_steinberg
    (g : (F4.scChevalleyDatum valid_F4).elementarySubgroup d.val.Closure) :
    f4ShortRootComparison valid_F4 d.val.Closure
        ((f4ChevalleySpecialIsogeny valid_F4 d.val.Closure)^[d.val.fieldExponent] g) =
      d.steinberg (f4ShortRootComparison valid_F4 d.val.Closure g) := by
  rw [steinberg_def]
  -- The Steinberg endomorphism is a power in `Monoid.End`, whose coercion is the iterate.
  refine Eq.trans ?_ (congrFun (FunLike.coe_pow_eq_iterate (F := Monoid.End _) d.halfFrobenius
    d.val.fieldExponent) _).symm
  rw [halfFrobenius_def]
  exact Function.Semiconj.iterate_right
    (f4ShortRootComparison_f4ChevalleySpecialIsogeny (ht := valid_F4)) _ g

end TauCeti.ReeF4LieIndex
