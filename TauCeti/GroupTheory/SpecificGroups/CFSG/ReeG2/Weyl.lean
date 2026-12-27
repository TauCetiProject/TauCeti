/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.G2.ShortRoot.PrimeField.LongestWeyl
public import TauCeti.GroupTheory.SpecificGroups.CFSG.ReeG2.Torus

/-!
# The Weyl representative in the Ree G₂ fixed-point group

The Steinberg endomorphism of the Ree group `²G₂(q)`, `q = 3^(2m+1)`, is an odd power of the
exceptional isogeny `τ` of the characteristic-three carrier of type `G₂`. It induces on the Weyl
group, dihedral of order twelve, the automorphism exchanging the two simple reflections, whose
only nontrivial fixed element is the longest element `w₀ = (s₀ s₁)³`. So the Weyl group of the
Ree group has order two, and the Ree group has Lie rank one.

This file constructs the representative of `w₀` inside the Steinberg fixed points. The pinned
words `nᵢ = xᵢ(1) x₋ᵢ(-1) xᵢ(1)` are exchanged by `τ`, and the braid relation gives

```text
n = (n₀ n₁)³ = (n₁ n₀)³,
```

so `n` is fixed by `τ`, hence by the Steinberg endomorphism. No torus correction is needed. The
element `n` is an involution of the fixed-point group, it normalizes the torus of
`TauCeti.ReeG2LieIndex.fixedTorus` and inverts each of its elements, it does not lie in that
torus, and in the ambient group it exchanges each simple root subgroup with its opposite.

An element of the fixed-point group that normalizes the torus, has its square in the torus and
conjugates some element of the upper triangular subgroup out of that subgroup is what the
rank-one construction `TauCeti.TitsSystem.ofRankOneOfTorus` takes as its Weyl element. The Bruhat
decomposition and the Tits system themselves are not constructed here: they are in
`TauCeti.GroupTheory.SpecificGroups.CFSG.ReeG2.Bruhat` and
`TauCeti.GroupTheory.SpecificGroups.CFSG.ReeG2.TitsSystem`. No comparison with a different
realization of the Ree groups is used.

## Main declarations

* `TauCeti.ReeG2LieIndex.steinberg_longestWeylPoint`: the Steinberg endomorphism fixes `n`.
* `TauCeti.ReeG2LieIndex.fixedWeylRepresentative`: the element `n` of the fixed-point group.
* `TauCeti.ReeG2LieIndex.fixedWeylRepresentative_mul_self`: it is an involution.
* `TauCeti.ReeG2LieIndex.fixedWeylRepresentative_conj_fixedTorus`: it inverts the torus.
* `TauCeti.ReeG2LieIndex.fixedWeylRepresentative_notMem_range_fixedTorus`: it is not in the
  torus.
* `TauCeti.ReeG2LieIndex.longestWeylPoint_conj_simpleRootSubgroup`: it exchanges the simple
  root subgroups of the ambient group with their opposites.

## References

* R. W. Carter, *Simple Groups of Lie Type*, Wiley (1972), §§13.7 and 14.1.
* R. Steinberg, *Lectures on Chevalley Groups*, §11.
* R. Ree, *A family of simple groups associated with the simple Lie algebra of type (G₂)*,
  Amer. J. Math. **83** (1961), 432–462.
-/

public section

noncomputable section

namespace TauCeti.ReeG2LieIndex

open G2ShortRoot.PrimeField

variable (d : ReeG2LieIndex)

/-! ### The longest Weyl representative in the ambient group -/

/-- The longest Weyl representative inverts the indexed weight torus of the ambient group. -/
@[simp]
theorem longestWeylPoint_conj_weightTorus (s : Fin d.val.rank → d.val.Closureˣ) :
    longestWeylPoint d.val.Closure * d.weightTorus s * (longestWeylPoint d.val.Closure)⁻¹ =
      (d.weightTorus s)⁻¹ := by
  rw [weightTorus_apply, longestWeylPoint_conj_weightTorusPoints]

/-- The longest Weyl representative carries each positive simple root subgroup of the ambient
group to the negative one at the same node, negating the parameter. -/
@[simp]
theorem longestWeylPoint_conj_simpleRootSubgroup (i : Fin d.val.rank)
    (u : Multiplicative d.val.Closure) :
    longestWeylPoint d.val.Closure * d.simpleRootSubgroup i u *
        (longestWeylPoint d.val.Closure)⁻¹ = d.negativeSimpleRootSubgroup i u⁻¹ := by
  rw [simpleRootSubgroup_def, longestWeylPoint_conj_rootSubgroupPoints, Sum.swap_inl,
    negativeSimpleRootSubgroup_def]

/-- The longest Weyl representative carries each negative simple root subgroup of the ambient
group to the positive one at the same node, negating the parameter. -/
@[simp]
theorem longestWeylPoint_conj_negativeSimpleRootSubgroup (i : Fin d.val.rank)
    (u : Multiplicative d.val.Closure) :
    longestWeylPoint d.val.Closure * d.negativeSimpleRootSubgroup i u *
        (longestWeylPoint d.val.Closure)⁻¹ = d.simpleRootSubgroup i u⁻¹ := by
  rw [negativeSimpleRootSubgroup_def, longestWeylPoint_conj_rootSubgroupPoints, Sum.swap_inr,
    simpleRootSubgroup_def]

/-- The exceptional endomorphism fixes the longest Weyl representative. -/
@[simp]
theorem halfFrobenius_longestWeylPoint :
    d.halfFrobenius (longestWeylPoint d.val.Closure) = longestWeylPoint d.val.Closure := by
  rw [halfFrobenius_def, specialIsogeny_longestWeylPoint]

/-- **The Ree Steinberg endomorphism fixes the longest Weyl representative.** -/
@[simp]
theorem steinberg_longestWeylPoint :
    d.steinberg (longestWeylPoint d.val.Closure) = longestWeylPoint d.val.Closure := by
  rw [steinberg_def]
  exact mem_fixedSubgroup.mp (fixedSubgroup_le_fixedSubgroup_pow d.halfFrobenius
    d.val.fieldExponent (mem_fixedSubgroup.mpr d.halfFrobenius_longestWeylPoint))

/-! ### The Weyl representative in the fixed-point group -/

/-- The Weyl representative of the Ree group: the longest Weyl representative `(n₀ n₁)³` of the
ambient group, as an element of the Steinberg fixed points. -/
def fixedWeylRepresentative : d.FixedPoints :=
  ⟨longestWeylPoint d.val.Closure, mem_fixedSubgroup.mpr d.steinberg_longestWeylPoint⟩

/-- The Weyl representative of the Ree group is the longest Weyl representative of the ambient
group. -/
@[simp]
theorem coe_fixedWeylRepresentative :
    (d.fixedWeylRepresentative : d.AmbientGroup) = longestWeylPoint d.val.Closure :=
  (rfl)

/-- **The Weyl representative of the Ree group is an involution.** -/
@[simp]
theorem fixedWeylRepresentative_mul_self :
    d.fixedWeylRepresentative * d.fixedWeylRepresentative = 1 :=
  Subtype.ext (longestWeylPoint_mul_self d.val.Closure)

/-- The Weyl representative of the Ree group is its own inverse. -/
theorem inv_fixedWeylRepresentative : d.fixedWeylRepresentative⁻¹ = d.fixedWeylRepresentative :=
  inv_eq_of_mul_eq_one_left d.fixedWeylRepresentative_mul_self

/-- **Left multiplication by the Weyl representative of the Ree group reverses the rows of a
matrix**, with the sign `(-1) ^ a` at the row `a`. -/
theorem coe_fixedWeylRepresentative_mul_apply (g : d.FixedPoints) (a b : Fin 7) :
    ((((d.fixedWeylRepresentative * g : d.FixedPoints) : d.AmbientGroup) :
        Matrix.GeneralLinearGroup (Fin 7) d.val.Closure) :
          Matrix (Fin 7) (Fin 7) d.val.Closure) a b =
      (-1) ^ (a : ℕ) * (((g : d.AmbientGroup) : Matrix.GeneralLinearGroup (Fin 7) d.val.Closure) :
        Matrix (Fin 7) (Fin 7) d.val.Closure) a.rev b := by
  rw [Subgroup.coe_mul, Subgroup.coe_mul, coe_fixedWeylRepresentative, coe_longestWeylPoint,
    G2ShortRoot.IntegralToralClosure.coe_longestWeylPoint_mul_apply]

/-- **The Weyl representative inverts the torus of the Ree group.** -/
@[simp]
theorem fixedWeylRepresentative_conj_fixedTorus (t : d.val.fixedFieldˣ) :
    d.fixedWeylRepresentative * d.fixedTorus t * d.fixedWeylRepresentative⁻¹ =
      (d.fixedTorus t)⁻¹ := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv,
    coe_fixedWeylRepresentative, coe_fixedTorus, longestWeylPoint_conj_weightTorus]

/-- The Weyl representative normalizes the torus of the Ree group. -/
theorem fixedWeylRepresentative_mem_normalizer_range_fixedTorus :
    d.fixedWeylRepresentative ∈ Subgroup.normalizer d.fixedTorus.range :=
  d.fixedTorus.mem_normalizer_range_of_surjective inv_surjective fun t => by
    rw [fixedWeylRepresentative_conj_fixedTorus, map_inv]

/-- **The Weyl representative does not lie in the torus of the Ree group**, so its class in the
quotient of the normalizer by the torus is nontrivial. -/
theorem fixedWeylRepresentative_notMem_range_fixedTorus :
    d.fixedWeylRepresentative ∉ d.fixedTorus.range := by
  rw [mem_range_fixedTorus_iff, coe_fixedWeylRepresentative]
  rintro ⟨s, hs⟩
  exact longestWeylPoint_notMem_range_weightTorusPoints ⟨_, (d.weightTorus_apply s).symm.trans hs⟩

/-- The Weyl representative of the Ree group is not the identity. -/
theorem fixedWeylRepresentative_ne_one : d.fixedWeylRepresentative ≠ 1 := fun h =>
  d.fixedWeylRepresentative_notMem_range_fixedTorus (h ▸ one_mem _)

end TauCeti.ReeG2LieIndex
