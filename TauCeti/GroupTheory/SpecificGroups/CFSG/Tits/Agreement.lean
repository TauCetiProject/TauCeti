/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.SpecialIsogeny.F4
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

Since `K` is algebraically closed, `ι` is an isomorphism,
`TauCeti.DynkinType.f4ShortRootComparisonEquiv`. Its inverse satisfies the reverse equations, and
it identifies the Steinberg fixed points of the index with the fixed points of `τ` in `E(K)`, and
the group of the index, the derived subgroup of its Steinberg fixed points modulo its centre, with
the same quotient formed from `E(K)` and `τ`.

Nothing here asserts that `E(K)` is the whole group of points of `G_sc(F₄)` over `K`.

## Main definitions

* `TauCeti.TitsLieIndex.elementaryFixedSubgroupEquivFixedPoints`: the isomorphism from the fixed
  points of `τ` in `E(K)` onto the Steinberg fixed points of the index.
* `TauCeti.TitsLieIndex.elementaryCandidateEquivGroup`: the isomorphism from the derived central
  quotient of the fixed points of `τ` in `E(K)` onto the group of the index.

## Main results

* `TauCeti.TitsLieIndex.f4ShortRootComparison_eq_simpleRootSubgroup`,
  `TauCeti.TitsLieIndex.f4ShortRootComparison_eq_negativeSimpleRootSubgroup` and
  `TauCeti.TitsLieIndex.f4ShortRootComparison_eq_weightTorus`: the comparison matches the signed
  simple root subgroups and the torus of the Tits index.
* `TauCeti.TitsLieIndex.f4ShortRootComparison_f4ChevalleySpecialIsogeny_eq_steinberg`: the
  comparison carries `τ` to the Steinberg endomorphism of the index.
* `TauCeti.TitsLieIndex.f4ShortRootComparisonEquiv_symm_simpleRootSubgroup`,
  `TauCeti.TitsLieIndex.f4ShortRootComparisonEquiv_symm_negativeSimpleRootSubgroup` and
  `TauCeti.TitsLieIndex.f4ShortRootComparisonEquiv_symm_weightTorus`: the inverse comparison on
  the signed simple root subgroups and the torus of the index.
* `TauCeti.TitsLieIndex.f4ShortRootComparisonEquiv_comp_f4ChevalleySpecialIsogeny_eq_steinberg_comp`
  and `TauCeti.TitsLieIndex.f4ShortRootComparisonEquiv_symm_steinberg`: the comparison
  isomorphism and its inverse intertwine `τ` with the Steinberg endomorphism of the index.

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

/-! ### The comparison as an isomorphism -/

/-- **The inverse comparison on the positive simple root subgroups of the Tits index**: the
index's positive simple root element at `i` comes from the positive simple root element of
`G_sc(F₄)` at the node of `i`, with the same parameter. -/
@[simp]
theorem f4ShortRootComparisonEquiv_symm_simpleRootSubgroup (i : Fin d.val.rank)
    (u : Multiplicative d.val.Closure) :
    (f4ShortRootComparisonEquiv valid_F4 d.val.Closure).symm (d.simpleRootSubgroup i u) =
      ⟨(F4.scChevalleyDatum valid_F4).rootSubgroupPoints
          (F4.simpleIndex valid_F4 (finCongr d.rank_eq_four i)) d.val.Closure u,
        (F4.scChevalleyDatum valid_F4).rootSubgroupPoints_mem_elementarySubgroup _ _ u⟩ := by
  rw [simpleRootSubgroup_def]
  exact f4ShortRootComparisonEquiv_symm_rootSubgroupPoints_inl _ u

/-- **The inverse comparison on the negative simple root subgroups of the Tits index**: the
index's negative simple root element at `i` comes from the negative simple root element of
`G_sc(F₄)` at the node of `i`, with the same parameter. -/
@[simp]
theorem f4ShortRootComparisonEquiv_symm_negativeSimpleRootSubgroup (i : Fin d.val.rank)
    (u : Multiplicative d.val.Closure) :
    (f4ShortRootComparisonEquiv valid_F4 d.val.Closure).symm (d.negativeSimpleRootSubgroup i u) =
      ⟨(F4.scChevalleyDatum valid_F4).rootSubgroupPoints
          ((F4.simplyConnectedRootDatum valid_F4).reflectionPerm
            (F4.simpleIndex valid_F4 (finCongr d.rank_eq_four i))
            (F4.simpleIndex valid_F4 (finCongr d.rank_eq_four i))) d.val.Closure u,
        (F4.scChevalleyDatum valid_F4).rootSubgroupPoints_mem_elementarySubgroup _ _ u⟩ := by
  rw [negativeSimpleRootSubgroup_def]
  exact f4ShortRootComparisonEquiv_symm_rootSubgroupPoints_inr _ u

/-- **The inverse comparison on the torus of the Tits index**: the index's weight torus point at
`s` comes from the torus point of `G_sc(F₄)` whose fundamental-weight coordinates are those of
`s`, read through the rank identification. -/
@[simp]
theorem f4ShortRootComparisonEquiv_symm_weightTorus (s : Fin d.val.rank → d.val.Closureˣ) :
    (f4ShortRootComparisonEquiv valid_F4 d.val.Closure).symm (d.weightTorus s) =
      F4.scElementaryTorusPoints valid_F4 d.val.Closure
        (fun j => s (finCongr d.rank_eq_four.symm j)) := by
  rw [weightTorus_apply]
  exact f4ShortRootComparisonEquiv_symm_weightTorusPoints _

/-- **The comparison isomorphism intertwines `τ` with the Steinberg endomorphism of the Tits
index**: following the exceptional isogeny `τ` of `E(K)` by the comparison is the comparison
followed by the Steinberg endomorphism of the index. -/
theorem f4ShortRootComparisonEquiv_comp_f4ChevalleySpecialIsogeny_eq_steinberg_comp :
    (f4ShortRootComparisonEquiv valid_F4 d.val.Closure :
          (F4.scChevalleyDatum valid_F4).elementarySubgroup d.val.Closure →* d.AmbientGroup).comp
        (f4ChevalleySpecialIsogeny valid_F4 d.val.Closure) =
      d.steinberg.comp
        (f4ShortRootComparisonEquiv valid_F4 d.val.Closure :
          (F4.scChevalleyDatum valid_F4).elementarySubgroup d.val.Closure →* d.AmbientGroup) := by
  rw [steinberg_def]
  exact f4ShortRootComparisonEquiv_comp_f4ChevalleySpecialIsogeny

/-- **The inverse comparison intertwines the Steinberg endomorphism of the Tits index with `τ`**:
the Steinberg endomorphism of the index corresponds to the exceptional isogeny `τ` of `E(K)`. -/
@[simp]
theorem f4ShortRootComparisonEquiv_symm_steinberg (g : d.AmbientGroup) :
    (f4ShortRootComparisonEquiv valid_F4 d.val.Closure).symm (d.steinberg g) =
      f4ChevalleySpecialIsogeny valid_F4 d.val.Closure
        ((f4ShortRootComparisonEquiv valid_F4 d.val.Closure).symm g) := by
  rw [steinberg_def]
  exact f4ShortRootComparisonEquiv_symm_specialIsogeny g

/-! ### Fixed points and the group of the index -/

/-- **The Steinberg fixed points of the Tits index are the fixed points of `τ` in `E(K)`.** This
is the isomorphism from the subgroup of the elementary subgroup `E(K)` of `G_sc(F₄)` fixed by its
exceptional isogeny `τ` onto the fixed points of the Steinberg endomorphism of the index, induced
by the comparison `TauCeti.DynkinType.f4ShortRootComparisonEquiv`. -/
noncomputable def elementaryFixedSubgroupEquivFixedPoints :
    ↥(fixedSubgroup (f4ChevalleySpecialIsogeny valid_F4 d.val.Closure)) ≃* d.FixedPoints :=
  fixedSubgroupCongr (f4ShortRootComparisonEquiv valid_F4 d.val.Closure)
    d.f4ShortRootComparisonEquiv_comp_f4ChevalleySpecialIsogeny_eq_steinberg_comp

/-- The isomorphism onto the Steinberg fixed points of the Tits index applies the comparison
`TauCeti.DynkinType.f4ShortRootComparison` to a fixed point of `τ`. -/
@[simp]
theorem coe_elementaryFixedSubgroupEquivFixedPoints_apply
    (x : ↥(fixedSubgroup (f4ChevalleySpecialIsogeny valid_F4 d.val.Closure))) :
    (d.elementaryFixedSubgroupEquivFixedPoints x : d.AmbientGroup) =
      f4ShortRootComparison valid_F4 d.val.Closure x := by
  rw [elementaryFixedSubgroupEquivFixedPoints, coe_fixedSubgroupCongr_apply,
    f4ShortRootComparisonEquiv_apply]

/-- The inverse of the isomorphism onto the Steinberg fixed points of the Tits index applies the
inverse comparison to a Steinberg fixed point. -/
@[simp]
theorem coe_elementaryFixedSubgroupEquivFixedPoints_symm_apply (y : d.FixedPoints) :
    (d.elementaryFixedSubgroupEquivFixedPoints.symm y :
        (F4.scChevalleyDatum valid_F4).elementarySubgroup d.val.Closure) =
      (f4ShortRootComparisonEquiv valid_F4 d.val.Closure).symm (y : d.AmbientGroup) := by
  rw [elementaryFixedSubgroupEquivFixedPoints, coe_fixedSubgroupCongr_symm_apply]

/-- **The group of the Tits index is the derived central quotient of the fixed points of `τ` in
`E(K)`.** This is the isomorphism from the derived subgroup, modulo its centre, of the subgroup of
`E(K)` fixed by the exceptional isogeny `τ` onto the group of the index, induced by the comparison
`TauCeti.DynkinType.f4ShortRootComparisonEquiv`. -/
noncomputable def elementaryCandidateEquivGroup :
    FixedPointCandidate (f4ChevalleySpecialIsogeny valid_F4 d.val.Closure) ≃* d.Group :=
  FixedPointCandidate.congr (f4ShortRootComparisonEquiv valid_F4 d.val.Closure)
    d.f4ShortRootComparisonEquiv_comp_f4ChevalleySpecialIsogeny_eq_steinberg_comp

/-- The isomorphism onto the group of the Tits index sends the class of an element of the derived
subgroup of the fixed points of `τ` to the class of its image under
`TauCeti.TitsLieIndex.elementaryFixedSubgroupEquivFixedPoints`. -/
@[simp]
theorem elementaryCandidateEquivGroup_mk
    (x : ↥(commutator ↥(fixedSubgroup (f4ChevalleySpecialIsogeny valid_F4 d.val.Closure)))) :
    d.elementaryCandidateEquivGroup
        (x : FixedPointCandidate (f4ChevalleySpecialIsogeny valid_F4 d.val.Closure)) =
      (MulEquiv.commutatorCongr d.elementaryFixedSubgroupEquivFixedPoints x : d.Group) := by
  rw [elementaryCandidateEquivGroup, FixedPointCandidate.congr_mk,
    elementaryFixedSubgroupEquivFixedPoints]

/-- The inverse of the isomorphism onto the group of the Tits index sends the class of an element
of the derived subgroup of the Steinberg fixed points to the class of its image under the inverse
of `TauCeti.TitsLieIndex.elementaryFixedSubgroupEquivFixedPoints`. -/
@[simp]
theorem elementaryCandidateEquivGroup_symm_mk (y : ↥(commutator d.FixedPoints)) :
    d.elementaryCandidateEquivGroup.symm (y : d.Group) =
      (MulEquiv.commutatorCongr d.elementaryFixedSubgroupEquivFixedPoints.symm y :
        FixedPointCandidate (f4ChevalleySpecialIsogeny valid_F4 d.val.Closure)) := by
  rw [elementaryCandidateEquivGroup, FixedPointCandidate.congr_symm, FixedPointCandidate.congr_mk,
    elementaryFixedSubgroupEquivFixedPoints, fixedSubgroupCongr_symm]

end TauCeti.TitsLieIndex
