/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.F4.ShortRoot.PrimeField.QuotientSpecialIsogeny
public import TauCeti.Algebra.Lie.F4.ShortRoot.PrimeField.SpecialIsogeny.RootSubgroup
public import TauCeti.GroupTheory.SpecificGroups.CFSG.ReeF4.Carrier
public import TauCeti.GroupTheory.SpecificGroups.CFSG.OddPowerSteinberg
public import TauCeti.GroupTheory.FixedPointCandidate

/-!
# The Ree F4 Steinberg map and candidate group

The represented quotient constructs the exceptional endomorphism of the characteristic-two
short-root carrier. Its odd power is the Steinberg map for a validated Ree F4 index. The candidate
is the derived subgroup of its fixed points modulo the centre of that derived subgroup.

The ambient group consists of algebraic-closure points of the explicit prime-field short-root
carrier. A comparison with the pinned simply connected F4 group scheme requires an isomorphism
preserving the root subgroups and exceptional endomorphism. No finiteness or simplicity is assumed
or proved here. The conventions follow Carter, *Simple Groups of Lie Type*, §14.

The root equations cover both positive and negative simple roots, indexed by the nodes of the
index and, in `steinberg_rootSubgroupPoints`, by the node labels of the carrier itself. They
specialize `F4ShortRoot.PrimeField.specialIsogeny_rootSubgroupPoints` and use
`SuzukiReeIndex.pow_fieldExponent_apply_lengthPerm` for the odd iterate, following A.-C. Radu,
*On the cohomology of the Ree groups and kernels of exceptional isogenies*,
arXiv:2108.06291v2, §2.2. The same equation on every Weyl-transported root subgroup,
`steinberg_weylRootSubgroupPoints`, specializes
`F4ShortRoot.PrimeField.specialIsogeny_weylRootSubgroupPoints`.
-/

/- Adapted from the family interface and odd-iterate construction in
`TauCeti/GroupTheory/SpecificGroups/CFSG/Suzuki/Basic.lean`. -/

public section

namespace TauCeti.ReeF4LieIndex

noncomputable section

variable (d : ReeF4LieIndex)

/-- The exceptional endomorphism of the Ree F4 ambient carrier. -/
def halfFrobenius : d.AmbientGroup →* d.AmbientGroup :=
  F4ShortRoot.PrimeField.specialIsogeny d.val.Closure

/-- The half-Frobenius is the characteristic-two carrier's special isogeny. -/
theorem halfFrobenius_def :
    d.halfFrobenius = F4ShortRoot.PrimeField.specialIsogeny d.val.Closure := by rfl

/-- The half-Frobenius squares to the prime-field Frobenius. -/
@[simp] theorem halfFrobenius_halfFrobenius (g : d.AmbientGroup) :
    d.halfFrobenius (d.halfFrobenius g) = d.primeFrobenius g := by
  rw [halfFrobenius_def, primeFrobenius_def,
    F4ShortRoot.PrimeField.specialIsogeny_specialIsogeny]

/-- The carrier's positive-root exponent agrees with the indexed source-root exponent. -/
theorem isogenyExponent_inl_finCongr (i : Fin d.val.rank) :
    F4ShortRoot.isogenyExponent (.inl (finCongr d.rank_eq_four i)) =
      d.toSuzukiReeIndex.exponent i := by
  rw [exponent_eq]
  have h : ∀ j : Fin 4, F4ShortRoot.isogenyExponent (.inl j) =
      if (j : ℕ) < 2 then 1 else 2 := by decide
  exact h (finCongr d.rank_eq_four i)

/-- The half-Frobenius has the index's own root permutation and long/short exponents. -/
@[simp] theorem halfFrobenius_simpleRootSubgroup (i : Fin d.val.rank)
    (u : Multiplicative d.val.Closure) :
    d.halfFrobenius (d.simpleRootSubgroup i u) =
      d.simpleRootSubgroup (d.toSuzukiReeIndex.lengthPerm i)
        (Multiplicative.ofAdd (Multiplicative.toAdd u ^ d.toSuzukiReeIndex.exponent i)) := by
  rw [halfFrobenius_def, simpleRootSubgroup_def,
    F4ShortRoot.PrimeField.specialIsogeny_rootSubgroupPoints, simpleRootSubgroup_def,
    finCongr_lengthPerm, ← isogenyExponent_inl_finCongr]
  simp only [F4ShortRoot.isogenyReverse, Sum.map_inl]

/-- The exceptional endomorphism reverses negative simple roots with the indexed source-root
exponent: one on the long roots and two on the short roots. -/
@[simp]
theorem halfFrobenius_negativeSimpleRootSubgroup (i : Fin d.val.rank)
    (u : Multiplicative d.val.Closure) :
    d.halfFrobenius (d.negativeSimpleRootSubgroup i u) =
      d.negativeSimpleRootSubgroup (d.toSuzukiReeIndex.lengthPerm i)
        (Multiplicative.ofAdd (Multiplicative.toAdd u ^ d.toSuzukiReeIndex.exponent i)) := by
  rw [halfFrobenius_def, negativeSimpleRootSubgroup_def,
    F4ShortRoot.PrimeField.specialIsogeny_rootSubgroupPoints, negativeSimpleRootSubgroup_def,
    finCongr_lengthPerm, ← isogenyExponent_inl_finCongr]
  simp only [F4ShortRoot.isogenyReverse, Sum.map_inr,
    F4ShortRoot.isogenyExponent_inr]

/-- The Steinberg endomorphism is the recorded odd power of the exceptional endomorphism. -/
def steinberg : d.AmbientGroup →* d.AmbientGroup :=
  HPow.hPow (α := Monoid.End d.AmbientGroup) d.halfFrobenius d.val.fieldExponent

/-- The Steinberg map is the recorded power in the monoid of endomorphisms. -/
theorem steinberg_def :
    d.steinberg = HPow.hPow (α := Monoid.End d.AmbientGroup)
      d.halfFrobenius d.val.fieldExponent := by rfl

/-- The square of the Steinberg endomorphism is the field-order Frobenius. -/
@[simp] theorem steinberg_steinberg (g : d.AmbientGroup) :
    d.steinberg (d.steinberg g) = d.frobenius g := by
  rw [d.frobenius_eq_primeFrobenius_pow]
  exact d.toSuzukiReeIndex.pow_fieldExponent_pow_fieldExponent d.halfFrobenius_halfFrobenius g

/-- The odd iterate exchanges the numbered roots with the prescribed parameter power. -/
@[simp] theorem steinberg_simpleRootSubgroup (i : Fin d.val.rank)
    (u : Multiplicative d.val.Closure) :
    d.steinberg (d.simpleRootSubgroup i u) =
      d.simpleRootSubgroup (d.toSuzukiReeIndex.lengthPerm i)
        (Multiplicative.ofAdd (Multiplicative.toAdd u ^
          (d.val.characteristic ^ d.toSuzukiReeIndex.halfExponent *
            d.toSuzukiReeIndex.exponent i))) :=
  d.toSuzukiReeIndex.pow_fieldExponent_apply_lengthPerm
    (x := fun j t => d.simpleRootSubgroup j t)
    (fun j t => d.halfFrobenius_simpleRootSubgroup j t) i u

/-- The Ree Steinberg map has parameter exponent `p^m * aᵢ` on each negative simple root,
where `aᵢ` is the exceptional exponent at the source node. -/
@[simp]
theorem steinberg_negativeSimpleRootSubgroup (i : Fin d.val.rank)
    (u : Multiplicative d.val.Closure) :
    d.steinberg (d.negativeSimpleRootSubgroup i u) =
      d.negativeSimpleRootSubgroup (d.toSuzukiReeIndex.lengthPerm i)
        (Multiplicative.ofAdd (Multiplicative.toAdd u ^
          (d.val.characteristic ^ d.toSuzukiReeIndex.halfExponent *
            d.toSuzukiReeIndex.exponent i))) := by
  rw [steinberg_def]
  exact d.toSuzukiReeIndex.pow_fieldExponent_apply_lengthPerm
    (x := fun j t => d.negativeSimpleRootSubgroup j t)
    (fun j t => d.halfFrobenius_negativeSimpleRootSubgroup j t) i u

/-- **The Ree Steinberg map on a one-parameter map.** Let the parameters `t` range over a monoid
`A`. If the half-Frobenius carries the map `x` to the map `y`, raising the parameter to its `c`-th
power, and its square squares the parameter of `y`, then the Steinberg map carries `x` to `y` and
raises the parameter to the power `2^m * c`, for the parameter `q = 2^(2m+1)`. This is
`SuzukiReeIndex.pow_fieldExponent_apply_pow` stated for the homomorphisms `d.halfFrobenius` and
`d.steinberg` in characteristic two. -/
theorem steinberg_apply_pow {A : Type*} [Monoid A] {x y : A → d.AmbientGroup} {c : ℕ}
    (hxy : ∀ t, d.halfFrobenius (x t) = y (t ^ c))
    (hyy : ∀ t, d.halfFrobenius (d.halfFrobenius (y t)) = y (t ^ 2)) (t : A) :
    d.steinberg (x t) = y (t ^ (2 ^ d.toSuzukiReeIndex.halfExponent * c)) := by
  -- The odd-power lemma reads the half-Frobenius in the composition monoid of endomorphisms; the
  -- two pointwise rules are the same equations for the underlying homomorphism.
  have h := d.toSuzukiReeIndex.pow_fieldExponent_apply_pow (τ := d.halfFrobenius) (x := x)
    (y := y) (c := c) hxy (fun t ↦ by simpa only [characteristic_eq_two] using! hyy t) t
  simpa only [characteristic_eq_two] using! h

/-- **The Ree Steinberg map on the carrier's own numbered simple-root subgroups**, positive and
negative at once: it reverses the node and raises the parameter to the power `2^m` at a long node
and `2^(m+1)` at a short one, for the parameter `q = 2^(2m+1)`. -/
@[simp]
theorem steinberg_rootSubgroupPoints (k : Fin 4 ⊕ Fin 4) (u : Multiplicative d.val.Closure) :
    d.steinberg (F4ShortRoot.PrimeField.rootSubgroupPoints k d.val.Closure u) =
      F4ShortRoot.PrimeField.rootSubgroupPoints (F4ShortRoot.isogenyReverse k) d.val.Closure
        (Multiplicative.ofAdd (Multiplicative.toAdd u ^
          (2 ^ d.toSuzukiReeIndex.halfExponent * F4ShortRoot.isogenyExponent k))) := by
  have hτ : ∀ (k : Fin 4 ⊕ Fin 4) (t : d.val.Closure),
      d.halfFrobenius
          (F4ShortRoot.PrimeField.rootSubgroupPoints k d.val.Closure (Multiplicative.ofAdd t)) =
        F4ShortRoot.PrimeField.rootSubgroupPoints (F4ShortRoot.isogenyReverse k) d.val.Closure
          (Multiplicative.ofAdd (t ^ F4ShortRoot.isogenyExponent k)) := fun k t ↦ by
    rw [halfFrobenius_def, F4ShortRoot.PrimeField.specialIsogeny_rootSubgroupPoints, toAdd_ofAdd]
  have hττ : ∀ t : d.val.Closure,
      d.halfFrobenius (d.halfFrobenius (F4ShortRoot.PrimeField.rootSubgroupPoints
          (F4ShortRoot.isogenyReverse k) d.val.Closure (Multiplicative.ofAdd t))) =
        F4ShortRoot.PrimeField.rootSubgroupPoints (F4ShortRoot.isogenyReverse k) d.val.Closure
          (Multiplicative.ofAdd (t ^ 2)) := fun t ↦ by
    rw [hτ, hτ, F4ShortRoot.isogenyReverse_isogenyReverse, ← pow_mul,
      F4ShortRoot.isogenyExponent_mul_isogenyExponent_eq_two]
  simpa only [ofAdd_toAdd] using d.steinberg_apply_pow
    (x := fun t ↦ F4ShortRoot.PrimeField.rootSubgroupPoints k d.val.Closure
      (Multiplicative.ofAdd t))
    (y := fun t ↦ F4ShortRoot.PrimeField.rootSubgroupPoints (F4ShortRoot.isogenyReverse k)
      d.val.Closure (Multiplicative.ofAdd t)) (hτ k) hττ (Multiplicative.toAdd u)

/-- **The Ree Steinberg map on a Weyl-transported root subgroup**: every node of the Weyl word
and its starting node are reversed, and the parameter is raised to the power `2^m` when the
starting node is long and `2^(m+1)` when it is short, for the parameter `q = 2^(2m+1)`. -/
-- Rewrite before the pointwise conjugation formula of the transported root subgroup expands.
@[simp↓]
theorem steinberg_weylRootSubgroupPoints (l : List (Fin 4)) (i : Fin 4)
    (u : Multiplicative d.val.Closure) :
    d.steinberg (F4ShortRoot.PrimeField.weylRootSubgroupPoints l i d.val.Closure u) =
      F4ShortRoot.PrimeField.weylRootSubgroupPoints (l.map lengthPermF4) (lengthPermF4 i)
        d.val.Closure (Multiplicative.ofAdd (Multiplicative.toAdd u ^
          (2 ^ d.toSuzukiReeIndex.halfExponent * F4ShortRoot.isogenyExponent (.inl i)))) := by
  have hτ : ∀ (l : List (Fin 4)) (i : Fin 4) (t : d.val.Closure),
      d.halfFrobenius (F4ShortRoot.PrimeField.weylRootSubgroupPoints l i d.val.Closure
          (Multiplicative.ofAdd t)) =
        F4ShortRoot.PrimeField.weylRootSubgroupPoints (l.map lengthPermF4) (lengthPermF4 i)
          d.val.Closure (Multiplicative.ofAdd (t ^ F4ShortRoot.isogenyExponent (.inl i))) :=
    fun l i t ↦ by
      rw [halfFrobenius_def, F4ShortRoot.PrimeField.specialIsogeny_weylRootSubgroupPoints,
        toAdd_ofAdd]
  have he : ∀ j : Fin 4, F4ShortRoot.isogenyExponent (.inl j) *
      F4ShortRoot.isogenyExponent (.inl (lengthPermF4 j)) = 2 := fun j ↦ by
    rw [lengthPermF4_apply]
    exact F4ShortRoot.isogenyExponent_mul_isogenyExponent_eq_two (.inl j)
  have hττ : ∀ t : d.val.Closure,
      d.halfFrobenius (d.halfFrobenius (F4ShortRoot.PrimeField.weylRootSubgroupPoints
          (l.map lengthPermF4) (lengthPermF4 i) d.val.Closure (Multiplicative.ofAdd t))) =
        F4ShortRoot.PrimeField.weylRootSubgroupPoints (l.map lengthPermF4) (lengthPermF4 i)
          d.val.Closure (Multiplicative.ofAdd (t ^ 2)) := fun t ↦ by
    rw [hτ, hτ, ← pow_mul, he, List.map_map, lengthPermF4_lengthPermF4]
    simp [Function.comp_def]
  simpa only [ofAdd_toAdd] using d.steinberg_apply_pow
    (x := fun t ↦ F4ShortRoot.PrimeField.weylRootSubgroupPoints l i d.val.Closure
      (Multiplicative.ofAdd t))
    (y := fun t ↦ F4ShortRoot.PrimeField.weylRootSubgroupPoints (l.map lengthPermF4)
      (lengthPermF4 i) d.val.Closure (Multiplicative.ofAdd t)) (hτ l i) hττ
    (Multiplicative.toAdd u)

/-- The fixed subgroup of the Ree F4 Steinberg endomorphism. -/
abbrev FixedPoints : Type := ↥(fixedSubgroup d.steinberg)

/-- The Ree F4 candidate: the derived subgroup of the Steinberg fixed points modulo its own
centre. This definition carries no assertion of finiteness, perfectness, or simplicity. -/
abbrev Group : Type := FixedPointCandidate d.steinberg

example : _root_.Group d.Group := inferInstance

end

end TauCeti.ReeF4LieIndex
