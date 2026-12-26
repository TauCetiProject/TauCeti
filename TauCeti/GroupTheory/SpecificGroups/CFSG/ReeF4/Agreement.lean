/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.SpecialIsogeny.F4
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

Since `K` is algebraically closed, `ι` is an isomorphism,
`TauCeti.DynkinType.f4ShortRootComparisonEquiv`. Its inverse satisfies the reverse equations, and
it identifies the Steinberg fixed points of the index with the fixed points of `τ^[2m+1]` in
`E(K)`, and the group of the index, the derived subgroup of its Steinberg fixed points modulo its
centre, with the same quotient formed from `E(K)` and `τ^[2m+1]`.

Nothing here asserts that `E(K)` is the whole group of points of `G_sc(F₄)` over `K`.

## Main definitions

* `TauCeti.ReeF4LieIndex.elementarySteinberg`: the Steinberg endomorphism `τ^[2m+1]` of `E(K)`.
* `TauCeti.ReeF4LieIndex.elementaryFixedSubgroupEquivFixedPoints`: the isomorphism from the fixed
  points of `τ^[2m+1]` in `E(K)` onto the Steinberg fixed points of the index.
* `TauCeti.ReeF4LieIndex.elementaryCandidateEquivGroup`: the isomorphism from the derived central
  quotient of the fixed points of `τ^[2m+1]` in `E(K)` onto the group of the index.

## Main results

* `TauCeti.ReeF4LieIndex.f4ShortRootComparison_eq_simpleRootSubgroup`,
  `TauCeti.ReeF4LieIndex.f4ShortRootComparison_eq_negativeSimpleRootSubgroup` and
  `TauCeti.ReeF4LieIndex.f4ShortRootComparison_eq_weightTorus`: the comparison matches the signed
  simple root subgroups and the torus of a Ree index of type `F₄`.
* `TauCeti.ReeF4LieIndex.f4ShortRootComparison_iterate_eq_steinberg`: the comparison carries the
  odd iterate `τ^[2m+1]` to the Steinberg endomorphism of the index.
* `TauCeti.ReeF4LieIndex.f4ShortRootComparisonEquiv_symm_simpleRootSubgroup`,
  `TauCeti.ReeF4LieIndex.f4ShortRootComparisonEquiv_symm_negativeSimpleRootSubgroup` and
  `TauCeti.ReeF4LieIndex.f4ShortRootComparisonEquiv_symm_weightTorus`: the inverse comparison on
  the signed simple root subgroups and the torus of the index.
* `TauCeti.ReeF4LieIndex.elementarySteinberg_rootSubgroupPoints_simpleIndex`,
  `TauCeti.ReeF4LieIndex.elementarySteinberg_rootSubgroupPoints_reflectionPerm_simpleIndex` and
  `TauCeti.ReeF4LieIndex.isCharacterMap_elementarySteinberg`: the Steinberg endomorphism
  `τ^[2m+1]` of `E(K)` on the signed simple root elements and on the torus.
* `TauCeti.ReeF4LieIndex.f4ShortRootComparisonEquiv_comp_elementarySteinberg` and
  `TauCeti.ReeF4LieIndex.f4ShortRootComparisonEquiv_symm_steinberg`: the comparison isomorphism
  and its inverse intertwine `τ^[2m+1]` with the Steinberg endomorphism of the index.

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
  refine Eq.trans ?_ (congrFun (Monoid.End.coe_pow (f := d.halfFrobenius)
    (n := d.val.fieldExponent)) _).symm
  rw [halfFrobenius_def]
  exact Function.Semiconj.iterate_right
    (f4ShortRootComparison_f4ChevalleySpecialIsogeny (ht := valid_F4)) _ g

/-! ### The Steinberg endomorphism of `E(K)` -/

/-- **The Steinberg endomorphism of `E(K)` for a Ree index of type `F₄`**: the power
`τ ^ (2m+1)` of the exceptional isogeny `τ` of the elementary subgroup `E(K)` of `G_sc(F₄)` over
the algebraic closure `K` of `𝔽₂`, for `2m+1` the odd field exponent of the index. The comparison
with the carrier of the index carries it to the Steinberg endomorphism of the index
(`TauCeti.ReeF4LieIndex.f4ShortRootComparison_elementarySteinberg`). -/
noncomputable def elementarySteinberg :
    (F4.scChevalleyDatum valid_F4).elementarySubgroup d.val.Closure →*
      (F4.scChevalleyDatum valid_F4).elementarySubgroup d.val.Closure :=
  HPow.hPow (α := Monoid.End _) (f4ChevalleySpecialIsogeny valid_F4 d.val.Closure)
    d.val.fieldExponent

/-- The Steinberg endomorphism of `E(K)` is the recorded odd power of the exceptional isogeny in
the monoid of endomorphisms. -/
theorem elementarySteinberg_def :
    d.elementarySteinberg =
      HPow.hPow (α := Monoid.End _) (f4ChevalleySpecialIsogeny valid_F4 d.val.Closure)
        d.val.fieldExponent :=
  (rfl)

/-- The Steinberg endomorphism of `E(K)` is the `(2m+1)`-st iterate of the exceptional
isogeny. -/
theorem elementarySteinberg_apply
    (g : (F4.scChevalleyDatum valid_F4).elementarySubgroup d.val.Closure) :
    d.elementarySteinberg g =
      (f4ChevalleySpecialIsogeny valid_F4 d.val.Closure)^[d.val.fieldExponent] g := by
  rw [elementarySteinberg_def]
  exact congrFun (Monoid.End.coe_pow (f := f4ChevalleySpecialIsogeny valid_F4 d.val.Closure)
    (n := d.val.fieldExponent)) g

/-- **The comparison intertwines the Steinberg endomorphism of `E(K)` with that of a Ree index of
type `F₄`**: the image of `τ ^ (2m+1)` applied to `g` is the Steinberg endomorphism of the index
applied to the image of `g`. -/
@[simp]
theorem f4ShortRootComparison_elementarySteinberg
    (g : (F4.scChevalleyDatum valid_F4).elementarySubgroup d.val.Closure) :
    f4ShortRootComparison valid_F4 d.val.Closure (d.elementarySteinberg g) =
      d.steinberg (f4ShortRootComparison valid_F4 d.val.Closure g) := by
  rw [elementarySteinberg_apply, f4ShortRootComparison_iterate_eq_steinberg]

/-- **The character map of the Steinberg endomorphism of `E(K)`.** On the torus of `G_sc(F₄)` in
its elementary subgroup, `τ ^ (2m+1)` pulls characters back by the `(2m+1)`-st power of the weight
map of the special isogeny `TauCeti.DynkinType.f4SpecialIsogeny` of the root datum. -/
theorem isCharacterMap_elementarySteinberg :
    IsCharacterMap (F4.scElementaryTorusPoints valid_F4 d.val.Closure) d.elementarySteinberg
      (f4SpecialIsogeny.weightMap ^ d.val.fieldExponent) :=
  (isCharacterMap_f4ChevalleySpecialIsogeny valid_F4 d.val.Closure).pow d.val.fieldExponent

-- A pre-simplification lemma: simp rewrites the root index inside the left-hand side, as for
-- `f4ShortRootComparison_eq_simpleRootSubgroup`, so the equation must fire before its arguments
-- are simplified.
/-- **The Steinberg endomorphism of `E(K)` on a positive simple root element**: `τ ^ (2m+1)`
sends the positive simple root element at the node of `i` with parameter `u` to the one at the
node of the image of `i` under the length permutation, with parameter `u ^ (p ^ m * aᵢ)`, where
`p = 2` is the characteristic and `aᵢ` is the exceptional exponent at `i`. -/
@[simp↓]
theorem elementarySteinberg_rootSubgroupPoints_simpleIndex (i : Fin d.val.rank)
    (u : Multiplicative d.val.Closure) :
    d.elementarySteinberg
        ⟨(F4.scChevalleyDatum valid_F4).rootSubgroupPoints
            (F4.simpleIndex valid_F4 (finCongr d.rank_eq_four i)) d.val.Closure u,
          (F4.scChevalleyDatum valid_F4).rootSubgroupPoints_mem_elementarySubgroup _ _ u⟩ =
      ⟨(F4.scChevalleyDatum valid_F4).rootSubgroupPoints
            (F4.simpleIndex valid_F4 (finCongr d.rank_eq_four (d.toSuzukiReeIndex.lengthPerm i)))
            d.val.Closure
            (ofAdd (toAdd u ^ (d.val.characteristic ^ d.toSuzukiReeIndex.halfExponent *
              d.toSuzukiReeIndex.exponent i))),
        (F4.scChevalleyDatum valid_F4).rootSubgroupPoints_mem_elementarySubgroup _ _ _⟩ := by
  apply f4ShortRootComparison_injective
  rw [f4ShortRootComparison_elementarySteinberg, f4ShortRootComparison_eq_simpleRootSubgroup,
    steinberg_simpleRootSubgroup, f4ShortRootComparison_eq_simpleRootSubgroup]

-- A pre-simplification lemma, for the same reason as
-- `elementarySteinberg_rootSubgroupPoints_simpleIndex`.
/-- **The Steinberg endomorphism of `E(K)` on a negative simple root element**: `τ ^ (2m+1)`
sends the negative simple root element at the node of `i` with parameter `u` to the one at the
node of the image of `i` under the length permutation, with parameter `u ^ (p ^ m * aᵢ)`, where
`p = 2` is the characteristic and `aᵢ` is the exceptional exponent at `i`. -/
@[simp↓]
theorem elementarySteinberg_rootSubgroupPoints_reflectionPerm_simpleIndex (i : Fin d.val.rank)
    (u : Multiplicative d.val.Closure) :
    d.elementarySteinberg
        ⟨(F4.scChevalleyDatum valid_F4).rootSubgroupPoints
            ((F4.simplyConnectedRootDatum valid_F4).reflectionPerm
              (F4.simpleIndex valid_F4 (finCongr d.rank_eq_four i))
              (F4.simpleIndex valid_F4 (finCongr d.rank_eq_four i))) d.val.Closure u,
          (F4.scChevalleyDatum valid_F4).rootSubgroupPoints_mem_elementarySubgroup _ _ u⟩ =
      ⟨(F4.scChevalleyDatum valid_F4).rootSubgroupPoints
            ((F4.simplyConnectedRootDatum valid_F4).reflectionPerm
              (F4.simpleIndex valid_F4
                (finCongr d.rank_eq_four (d.toSuzukiReeIndex.lengthPerm i)))
              (F4.simpleIndex valid_F4
                (finCongr d.rank_eq_four (d.toSuzukiReeIndex.lengthPerm i)))) d.val.Closure
            (ofAdd (toAdd u ^ (d.val.characteristic ^ d.toSuzukiReeIndex.halfExponent *
              d.toSuzukiReeIndex.exponent i))),
        (F4.scChevalleyDatum valid_F4).rootSubgroupPoints_mem_elementarySubgroup _ _ _⟩ := by
  apply f4ShortRootComparison_injective
  rw [f4ShortRootComparison_elementarySteinberg,
    f4ShortRootComparison_eq_negativeSimpleRootSubgroup, steinberg_negativeSimpleRootSubgroup,
    f4ShortRootComparison_eq_negativeSimpleRootSubgroup]

/-! ### The comparison as an isomorphism -/

/-- **The inverse comparison on the positive simple root subgroups of a Ree index of type `F₄`**:
the index's positive simple root element at `i` comes from the positive simple root element of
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

/-- **The inverse comparison on the negative simple root subgroups of a Ree index of type `F₄`**:
the index's negative simple root element at `i` comes from the negative simple root element of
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

/-- **The inverse comparison on the torus of a Ree index of type `F₄`**: the index's weight torus
point at `s` comes from the torus point of `G_sc(F₄)` whose fundamental-weight coordinates are
those of `s`, read through the rank identification. -/
@[simp]
theorem f4ShortRootComparisonEquiv_symm_weightTorus (s : Fin d.val.rank → d.val.Closureˣ) :
    (f4ShortRootComparisonEquiv valid_F4 d.val.Closure).symm (d.weightTorus s) =
      F4.scElementaryTorusPoints valid_F4 d.val.Closure
        (fun j => s (finCongr d.rank_eq_four.symm j)) := by
  rw [weightTorus_apply]
  exact f4ShortRootComparisonEquiv_symm_weightTorusPoints _

/-- **The comparison isomorphism intertwines the Steinberg endomorphisms of a Ree index of type
`F₄`**: following the Steinberg endomorphism `τ ^ (2m+1)` of `E(K)` by the comparison is the
comparison followed by the Steinberg endomorphism of the index. -/
theorem f4ShortRootComparisonEquiv_comp_elementarySteinberg :
    (f4ShortRootComparisonEquiv valid_F4 d.val.Closure :
          (F4.scChevalleyDatum valid_F4).elementarySubgroup d.val.Closure →* d.AmbientGroup).comp
        d.elementarySteinberg =
      d.steinberg.comp
        (f4ShortRootComparisonEquiv valid_F4 d.val.Closure :
          (F4.scChevalleyDatum valid_F4).elementarySubgroup d.val.Closure →* d.AmbientGroup) := by
  rw [coe_f4ShortRootComparisonEquiv]
  exact MonoidHom.ext d.f4ShortRootComparison_elementarySteinberg

/-- **The inverse comparison intertwines the Steinberg endomorphisms of a Ree index of type
`F₄`**: the Steinberg endomorphism of the index corresponds to the Steinberg endomorphism
`τ ^ (2m+1)` of `E(K)`. -/
@[simp]
theorem f4ShortRootComparisonEquiv_symm_steinberg (g : d.AmbientGroup) :
    (f4ShortRootComparisonEquiv valid_F4 d.val.Closure).symm (d.steinberg g) =
      d.elementarySteinberg ((f4ShortRootComparisonEquiv valid_F4 d.val.Closure).symm g) :=
  DFunLike.congr_fun
    ((f4ShortRootComparisonEquiv valid_F4 d.val.Closure).symm_comp_eq_comp_symm_iff.mpr
      d.f4ShortRootComparisonEquiv_comp_elementarySteinberg) g

/-! ### Fixed points and the group of the index -/

/-- **The Steinberg fixed points of a Ree index of type `F₄` are the fixed points of
`τ ^ (2m+1)` in `E(K)`.** This is the isomorphism from the subgroup of the elementary subgroup
`E(K)` of `G_sc(F₄)` fixed by its Steinberg endomorphism `τ ^ (2m+1)` onto the fixed points of the
Steinberg endomorphism of the index, induced by the comparison
`TauCeti.DynkinType.f4ShortRootComparisonEquiv`. -/
noncomputable def elementaryFixedSubgroupEquivFixedPoints :
    ↥(fixedSubgroup d.elementarySteinberg) ≃* d.FixedPoints :=
  fixedSubgroupCongr (f4ShortRootComparisonEquiv valid_F4 d.val.Closure)
    d.f4ShortRootComparisonEquiv_comp_elementarySteinberg

/-- The isomorphism onto the Steinberg fixed points of a Ree index of type `F₄` applies the
comparison `TauCeti.DynkinType.f4ShortRootComparison` to a fixed point of `τ ^ (2m+1)`. -/
@[simp]
theorem coe_elementaryFixedSubgroupEquivFixedPoints_apply
    (x : ↥(fixedSubgroup d.elementarySteinberg)) :
    (d.elementaryFixedSubgroupEquivFixedPoints x : d.AmbientGroup) =
      f4ShortRootComparison valid_F4 d.val.Closure x := by
  rw [elementaryFixedSubgroupEquivFixedPoints, coe_fixedSubgroupCongr_apply,
    f4ShortRootComparisonEquiv_apply]

/-- The inverse of the isomorphism onto the Steinberg fixed points of a Ree index of type `F₄`
applies the inverse comparison to a Steinberg fixed point. -/
@[simp]
theorem coe_elementaryFixedSubgroupEquivFixedPoints_symm_apply (y : d.FixedPoints) :
    (d.elementaryFixedSubgroupEquivFixedPoints.symm y :
        (F4.scChevalleyDatum valid_F4).elementarySubgroup d.val.Closure) =
      (f4ShortRootComparisonEquiv valid_F4 d.val.Closure).symm (y : d.AmbientGroup) := by
  rw [elementaryFixedSubgroupEquivFixedPoints, coe_fixedSubgroupCongr_symm_apply]

/-- **The group of a Ree index of type `F₄` is the derived central quotient of the fixed points of
`τ ^ (2m+1)` in `E(K)`.** This is the isomorphism from the derived subgroup, modulo its centre, of
the subgroup of `E(K)` fixed by its Steinberg endomorphism `τ ^ (2m+1)` onto the group of the
index, induced by the comparison `TauCeti.DynkinType.f4ShortRootComparisonEquiv`. -/
noncomputable def elementaryCandidateEquivGroup :
    FixedPointCandidate d.elementarySteinberg ≃* d.Group :=
  FixedPointCandidate.congr (f4ShortRootComparisonEquiv valid_F4 d.val.Closure)
    d.f4ShortRootComparisonEquiv_comp_elementarySteinberg

/-- The isomorphism onto the group of a Ree index of type `F₄` sends the class of an element of
the derived subgroup of the fixed points of `τ ^ (2m+1)` to the class of its image under
`TauCeti.ReeF4LieIndex.elementaryFixedSubgroupEquivFixedPoints`. -/
@[simp]
theorem elementaryCandidateEquivGroup_mk
    (x : ↥(commutator ↥(fixedSubgroup d.elementarySteinberg))) :
    d.elementaryCandidateEquivGroup (x : FixedPointCandidate d.elementarySteinberg) =
      (MulEquiv.commutatorCongr d.elementaryFixedSubgroupEquivFixedPoints x : d.Group) := by
  rw [elementaryCandidateEquivGroup, FixedPointCandidate.congr_mk,
    elementaryFixedSubgroupEquivFixedPoints]

/-- The inverse of the isomorphism onto the group of a Ree index of type `F₄` sends the class of
an element of the derived subgroup of the Steinberg fixed points to the class of its image under
the inverse of `TauCeti.ReeF4LieIndex.elementaryFixedSubgroupEquivFixedPoints`. -/
@[simp]
theorem elementaryCandidateEquivGroup_symm_mk (y : ↥(commutator d.FixedPoints)) :
    d.elementaryCandidateEquivGroup.symm (y : d.Group) =
      (MulEquiv.commutatorCongr d.elementaryFixedSubgroupEquivFixedPoints.symm y :
        FixedPointCandidate d.elementarySteinberg) := by
  rw [elementaryCandidateEquivGroup, FixedPointCandidate.congr_symm, FixedPointCandidate.congr_mk,
    elementaryFixedSubgroupEquivFixedPoints, fixedSubgroupCongr_symm]

end TauCeti.ReeF4LieIndex
