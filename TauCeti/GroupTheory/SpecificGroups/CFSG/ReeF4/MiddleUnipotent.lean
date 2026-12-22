/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.F4.ShortRoot.PrimeField.RootRelations.DoubleBond
public import TauCeti.GroupTheory.SpecificGroups.CFSG.ReeF4.Weyl
import TauCeti.Algebra.Lie.F4.ShortRoot.PrimeField.RootRelations.MiddleNodesWeyl

/-!
# The twisted root group of the Ree F₄ fixed-point group at the middle nodes

For `q = 2^(2m+1)` put `θ = 2^m`, so that `2θ² = q`. The Steinberg endomorphism `F` of the Ree
group `²F₄(q)` reverses the four nodes `0 — 1 ⇒ 2 — 3` of the Dynkin diagram, so on the simple
roots it has the two orbits `{α₀, α₃}` and `{α₁, α₂}`. This file treats the second orbit. The
positive roots in the span of `α₁` and `α₂` are the four roots

```text
α₁,   α₂,   α₁ + α₂,   α₁ + 2α₂
```

of a subsystem of type `B₂`, and their root subgroups generate the unipotent subgroup
`TauCeti.F4ShortRoot.PrimeField.doubleBondUnipotentSubgroup` of the ambient group, whose elements
are the products `u(a, b, c, e) = x₁(a) x₂(b) x₁₂(c) x₁₂₂(e)`. The Steinberg endomorphism exchanges
`α₁` with `α₂` and `α₁ + α₂` with `α₁ + 2α₂`, raising the parameter to the power `θ` on a long
root and `2θ` on a short root, so

```text
F(u(a, b, c, e)) = u(b^(2θ), a^θ, e^θ + a^θ b^(2θ), c^(2θ) + a^(2θ) b^(2θ)).
```

Hence `u(a, b, c, e)` is fixed exactly when `b` and `c` lie in the field with `q` elements,
`a = b^(2θ)` and `e = c^(2θ) + b^(2θ + 2)`. The fixed points are therefore the elements

```text
u(t, s) = x₁(t^(2θ)) x₂(t) x₁₂(s) x₁₂₂(s^(2θ) + t^(2θ + 2)),      t, s ∈ 𝔽_q,
```

which form the twisted root group of the orbit `{α₁, α₂}`: a group of order `q²` with the group
law

```text
u(t, s) u(t', s') = u(t + t', s + s' + t t'^(2θ)),
```

the group law of a Sylow `2`-subgroup of the Suzuki group `²B₂(q)`. Its elements `u(0, s)` are
the identity and the involutions, and every other element has order four.

The torus of the fixed-point group normalizes the twisted root group: its element `h(a, b)`, with
ambient fundamental-weight coordinates `(a, b, b^θ, a^θ)`, acts by

```text
h(a, b) u(t, s) h(a, b)⁻¹ = u(b^(2θ) / (a^θ b) · t, b / a^(θ + 1) · s),
```

the two factors being the values of the roots `α₂` and `α₁ + α₂`.

The Weyl representative `n = n₁ n₂ n₁ n₂` of the orbit `{α₁, α₂}`, an involution, is a product of
two elements of the twisted root group and a conjugate of a third under `n` itself:

```text
n = u(0, 1) · n u(1, 1) n⁻¹ · u(1, 0).
```

The three elements `u(0, 1)`, `u(1, 1)` and `u(1, 0)` have their parameters in the field with two
elements. The conjugates `n u(t, s) n⁻¹` are not studied further here.

The twisted root groups of the remaining positive root classes, the unipotent radical and the
Bruhat decomposition of the fixed-point group are not constructed here.

## Main declarations

* `TauCeti.ReeF4LieIndex.steinberg_doubleBondUnipotentPoints`: the Steinberg endomorphism on the
  unipotent elements of the double bond.
* `TauCeti.ReeF4LieIndex.doubleBondUnipotentPoints_mem_fixedSubgroup_steinberg_iff`: the fixed
  points among them.
* `TauCeti.ReeF4LieIndex.fixedMiddleUnipotent`: the elements `u(t, s)`.
* `TauCeti.ReeF4LieIndex.fixedMiddleUnipotent_mul_fixedMiddleUnipotent`,
  `TauCeti.ReeF4LieIndex.fixedMiddleUnipotent_inv` and
  `TauCeti.ReeF4LieIndex.commute_fixedMiddleUnipotent_iff`: the group law.
* `TauCeti.ReeF4LieIndex.fixedMiddleUnipotentSubgroup`: the twisted root group, the fixed points
  in the unipotent subgroup of the double bond.
* `TauCeti.ReeF4LieIndex.mem_fixedMiddleUnipotentSubgroup_iff_exists`: it consists of the
  elements `u(t, s)`.
* `TauCeti.ReeF4LieIndex.fixedMiddleWeylRepresentative_eq_mul_fixedMiddleUnipotent`: the Weyl
  representative of the orbit as a product of elements of the twisted root group and of one
  conjugate of such an element.
* `TauCeti.ReeF4LieIndex.natCard_fixedMiddleUnipotentSubgroup` and
  `TauCeti.ReeF4LieIndex.isPGroup_fixedMiddleUnipotentSubgroup`: it has order `q²`, so it is a
  `2`-group.
* `TauCeti.ReeF4LieIndex.fixedTorus_conj_fixedMiddleUnipotent`,
  `TauCeti.ReeF4LieIndex.commutatorElement_fixedTorus_fixedMiddleUnipotent` and
  `TauCeti.ReeF4LieIndex.range_fixedTorus_le_normalizer_fixedMiddleUnipotentSubgroup`: the action
  of the torus.

## References

* R. W. Carter, *Simple Groups of Lie Type*, Wiley (1972), §§13.5, 13.6 and 14.1.
* R. Steinberg, *Lectures on Chevalley Groups*, §11.
* R. Ree, *A family of simple groups associated with the simple Lie algebra of type (F₄)*,
  Amer. J. Math. **83** (1961), 401–420.
-/

public section

open scoped commutatorElement

namespace TauCeti.ReeF4LieIndex

open F4ShortRoot.PrimeField

noncomputable section

variable (d : ReeF4LieIndex)

/-! ### The Steinberg endomorphism on the unipotent elements of the double bond -/

/-- **The Ree Steinberg map on the unipotent elements of the double bond.** It exchanges the
simple roots `α₁` and `α₂` and the roots `α₁ + α₂` and `α₁ + 2α₂`; restoring the order of the
root elements of `α₁` and `α₂` contributes their commutator. Here `q = 2^(2m+1)`. -/
@[simp]
theorem steinberg_doubleBondUnipotentPoints (a b c e : d.val.Closure) :
    d.steinberg (doubleBondUnipotentPoints d.val.Closure a b c e) =
      doubleBondUnipotentPoints d.val.Closure (b ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1))
        (a ^ 2 ^ d.toSuzukiReeIndex.halfExponent)
        (e ^ 2 ^ d.toSuzukiReeIndex.halfExponent +
          a ^ 2 ^ d.toSuzukiReeIndex.halfExponent *
            b ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1))
        (c ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1) +
          a ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1) *
            b ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1)) := by
  have h1 : F4ShortRoot.isogenyReverse (.inl 1) = .inl 2 := by decide
  have h2 : F4ShortRoot.isogenyReverse (.inl 2) = .inl 1 := by decide
  have e1 : F4ShortRoot.isogenyExponent (.inl 1) = 1 := by decide
  have e2 : F4ShortRoot.isogenyExponent (.inl 2) = 2 := by decide
  have p1 : lengthPermF4 1 = 2 := (lengthPermF4_apply 1).trans (by decide)
  have p2 : lengthPermF4 2 = 1 := (lengthPermF4_apply 2).trans (by decide)
  -- The image is `x₂(a^θ) x₁(b^(2θ)) x₁₂₂(c^(2θ)) x₁₂(e^θ)` with `θ = 2^m`.
  rw [doubleBondUnipotentPoints_def]
  simp only [map_mul, steinberg_rootSubgroupPoints, steinberg_weylRootSubgroupPoints, h1, h2, e1,
    e2, p1, p2, List.map_singleton, toAdd_ofAdd, mul_one, ← pow_succ]
  -- Each factor is a unipotent element of the double bond; multiply them by the group law.
  rw [rootSubgroupPoints_one_eq_doubleBondUnipotentPoints,
    rootSubgroupPoints_two_eq_doubleBondUnipotentPoints,
    weylRootSubgroupPoints_one_two_eq_doubleBondUnipotentPoints,
    weylRootSubgroupPoints_two_one_eq_doubleBondUnipotentPoints,
    doubleBondUnipotentPoints_mul_doubleBondUnipotentPoints,
    doubleBondUnipotentPoints_mul_doubleBondUnipotentPoints,
    doubleBondUnipotentPoints_mul_doubleBondUnipotentPoints, doubleBondUnipotentPoints_inj]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-! ### The fixed points among the unipotent elements of the double bond -/

/-- **The fixed points of the Steinberg map among the unipotent elements of the double bond.** The
element with parameters `(a, b, c, e)` is fixed exactly when `b` and `c` lie in the field with
`q = 2^(2m+1)` elements and, with `θ = 2^m`, the other two parameters are `a = b^(2θ)` and
`e = c^(2θ) + b^(2θ + 2)`. -/
theorem doubleBondUnipotentPoints_mem_fixedSubgroup_steinberg_iff {a b c e : d.val.Closure} :
    doubleBondUnipotentPoints d.val.Closure a b c e ∈ fixedSubgroup d.steinberg ↔
      b ∈ d.val.fixedField ∧ c ∈ d.val.fixedField ∧
        a = b ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1) ∧
        e = c ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1) +
          b ^ (2 ^ (d.toSuzukiReeIndex.halfExponent + 1) + 2) := by
  have hq := d.two_pow_halfExponent_mul_two_pow_halfExponent_add_one
  set m := d.toSuzukiReeIndex.halfExponent
  have hs : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  have hT : (2 ^ (m + 1) + 2) * 2 ^ m = d.val.fieldOrder + 2 ^ (m + 1) := by
    rw [← hq, hs]
    ring
  -- Fixedness is four equations between the parameters, since these determine the element.
  rw [mem_fixedSubgroup, steinberg_doubleBondUnipotentPoints, doubleBondUnipotentPoints_inj,
    d.val.mem_fixedField, d.val.mem_fixedField]
  -- For `b` in the field with `q` elements, the `θ`-th power of the fourth parameter of a fixed
  -- element is `c^q + b * b^(2θ)`.
  have key : b ^ d.val.fieldOrder = b →
      (c ^ 2 ^ (m + 1) + b ^ (2 ^ (m + 1) + 2)) ^ 2 ^ m =
        c ^ d.val.fieldOrder + b * b ^ 2 ^ (m + 1) := fun hb ↦ by
    rw [add_pow_char_pow, ← pow_mul c, ← pow_mul b, hT, pow_add b, hb,
      mul_comm (2 ^ (m + 1)) (2 ^ m), hq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    -- The first two equations fix `b` under `x ↦ x^q`; the last two then express `e` and fix `c`,
    -- the two terms `b * b^(2θ)` cancelling in characteristic two.
    have hb : b ^ d.val.fieldOrder = b := by rw [← hq, mul_comm, pow_mul, h1, h2]
    have ha : a ^ 2 ^ (m + 1) = b ^ 2 := by rw [hs, pow_mul, h2]
    have he : e = c ^ 2 ^ (m + 1) + b ^ (2 ^ (m + 1) + 2) := by
      rw [← h4, ha, pow_add b, mul_comm]
    have heT : e ^ 2 ^ m = c ^ d.val.fieldOrder + b * b ^ 2 ^ (m + 1) := by rw [he, key hb]
    refine ⟨hb, ?_, h1.symm, he⟩
    calc c ^ d.val.fieldOrder
        = c ^ d.val.fieldOrder + (b * b ^ 2 ^ (m + 1) + b * b ^ 2 ^ (m + 1)) := by
          rw [CharTwo.add_self_eq_zero, add_zero]
      _ = e ^ 2 ^ m + a ^ 2 ^ m * b ^ 2 ^ (m + 1) := by rw [heT, h2, add_assoc]
      _ = c := h3
  · rintro ⟨hb, hc, rfl, rfl⟩
    -- Conversely the four equations follow from `b^q = b` and `c^q = c`.
    have hbb : (b ^ 2 ^ (m + 1)) ^ 2 ^ m = b := by rw [← pow_mul, mul_comm, hq, hb]
    have hb2 : (b ^ 2 ^ (m + 1)) ^ 2 ^ (m + 1) = b ^ 2 :=
      calc (b ^ 2 ^ (m + 1)) ^ 2 ^ (m + 1) = (b ^ 2 ^ (m + 1)) ^ (2 ^ m * 2) := by rw [← hs]
        _ = b ^ 2 := by rw [pow_mul, hbb]
    refine ⟨rfl, hbb, ?_, ?_⟩
    · rw [hbb, key hb, hc, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · rw [hb2, pow_add b, mul_comm]

/-! ### The twisted root group -/

/-- **The elements of the twisted root group of the Ree group `²F₄(q)` at the orbit `{α₁, α₂}` of
simple roots**: for `t` and `s` in the field with `q = 2^(2m+1)` elements and `θ = 2^m`, the
product

```text
u(t, s) = x₁(t^(2θ)) x₂(t) x₁₂(s) x₁₂₂(s^(2θ) + t^(2θ + 2))
```

of root elements at the four positive roots `α₁`, `α₂`, `α₁ + α₂` and `α₁ + 2α₂`. -/
def fixedMiddleUnipotent (t s : d.val.fixedField) : d.FixedPoints :=
  ⟨doubleBondUnipotentPoints d.val.Closure
      ((t : d.val.Closure) ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1)) t s
      ((s : d.val.Closure) ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1) +
        (t : d.val.Closure) ^ (2 ^ (d.toSuzukiReeIndex.halfExponent + 1) + 2)),
    d.doubleBondUnipotentPoints_mem_fixedSubgroup_steinberg_iff.mpr
      ⟨t.property, s.property, rfl, rfl⟩⟩

/-- The element `u(t, s)` of the twisted root group as an element of the ambient group. -/
@[simp]
theorem coe_fixedMiddleUnipotent (t s : d.val.fixedField) :
    (d.fixedMiddleUnipotent t s : d.AmbientGroup) =
      doubleBondUnipotentPoints d.val.Closure
        ((t : d.val.Closure) ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1)) t s
        ((s : d.val.Closure) ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1) +
          (t : d.val.Closure) ^ (2 ^ (d.toSuzukiReeIndex.halfExponent + 1) + 2)) := (rfl)

/-- **A fixed point that is a unipotent element of the double bond is an element of the twisted
root group**, with parameters the second and third parameters of the unipotent element. -/
theorem exists_eq_fixedMiddleUnipotent {g : d.FixedPoints} {a b c e : d.val.Closure}
    (h : (g : d.AmbientGroup) = doubleBondUnipotentPoints d.val.Closure a b c e) :
    ∃ (hb : b ∈ d.val.fixedField) (hc : c ∈ d.val.fixedField),
      g = d.fixedMiddleUnipotent ⟨b, hb⟩ ⟨c, hc⟩ := by
  have hg := g.property
  rw [h, doubleBondUnipotentPoints_mem_fixedSubgroup_steinberg_iff] at hg
  obtain ⟨hb, hc, rfl, rfl⟩ := hg
  exact ⟨hb, hc, Subtype.ext (h.trans (d.coe_fixedMiddleUnipotent ⟨b, hb⟩ ⟨c, hc⟩).symm)⟩

variable {d} in
/-- The parameters of an element of the twisted root group are determined by it. -/
@[simp]
theorem fixedMiddleUnipotent_inj {t s t' s' : d.val.fixedField} :
    d.fixedMiddleUnipotent t s = d.fixedMiddleUnipotent t' s' ↔ t = t' ∧ s = s' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h' := congrArg (Subtype.val : d.FixedPoints → d.AmbientGroup) h
  rw [coe_fixedMiddleUnipotent, coe_fixedMiddleUnipotent, doubleBondUnipotentPoints_inj] at h'
  exact ⟨Subtype.ext h'.2.1, Subtype.ext h'.2.2.1⟩

/-- The element of the twisted root group with both parameters zero is the identity. -/
@[simp]
theorem fixedMiddleUnipotent_zero : d.fixedMiddleUnipotent 0 0 = 1 :=
  Subtype.ext <| by
    rw [coe_fixedMiddleUnipotent, OneMemClass.coe_one, doubleBondUnipotentPoints_eq_one_iff]
    simp

variable {d} in
/-- An element of the twisted root group is the identity exactly when its parameters vanish. -/
@[simp]
theorem fixedMiddleUnipotent_eq_one_iff {t s : d.val.fixedField} :
    d.fixedMiddleUnipotent t s = 1 ↔ t = 0 ∧ s = 0 := by
  rw [← d.fixedMiddleUnipotent_zero, fixedMiddleUnipotent_inj]

/-- **The group law of the twisted root group of the Ree group at the orbit `{α₁, α₂}`**, with
`θ = 2^m` for the parameter `q = 2^(2m+1)`:
`u(t, s) u(t', s') = u(t + t', s + s' + t t'^(2θ))`. -/
@[simp]
theorem fixedMiddleUnipotent_mul_fixedMiddleUnipotent (t s t' s' : d.val.fixedField) :
    d.fixedMiddleUnipotent t s * d.fixedMiddleUnipotent t' s' =
      d.fixedMiddleUnipotent (t + t')
        (s + s' + t * t' ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1)) := by
  obtain ⟨hb, hc, h⟩ := d.exists_eq_fixedMiddleUnipotent
    (g := d.fixedMiddleUnipotent t s * d.fixedMiddleUnipotent t' s')
    (doubleBondUnipotentPoints_mul_doubleBondUnipotentPoints d.val.Closure ..)
  rw [h, fixedMiddleUnipotent_inj]
  exact ⟨Subtype.ext (by simp), Subtype.ext (by push_cast; ring)⟩

/-- The inverse of an element of the twisted root group, with `θ = 2^m` for the parameter
`q = 2^(2m+1)`: `u(t, s)⁻¹ = u(t, s + t^(2θ + 1))`. -/
@[simp]
theorem fixedMiddleUnipotent_inv (t s : d.val.fixedField) :
    (d.fixedMiddleUnipotent t s)⁻¹ =
      d.fixedMiddleUnipotent t (s + t ^ (2 ^ (d.toSuzukiReeIndex.halfExponent + 1) + 1)) := by
  obtain ⟨hb, hc, h⟩ := d.exists_eq_fixedMiddleUnipotent
    (g := (d.fixedMiddleUnipotent t s)⁻¹)
    (doubleBondUnipotentPoints_inv d.val.Closure ..)
  rw [h, fixedMiddleUnipotent_inj]
  exact ⟨rfl, Subtype.ext (by push_cast; ring)⟩

variable {d} in
/-- Two elements of the twisted root group commute exactly when their first parameters satisfy
`t t'^(2θ) = t' t^(2θ)`, with `θ = 2^m` for the parameter `q = 2^(2m+1)`. -/
theorem commute_fixedMiddleUnipotent_iff {t s t' s' : d.val.fixedField} :
    Commute (d.fixedMiddleUnipotent t s) (d.fixedMiddleUnipotent t' s') ↔
      t * t' ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1) =
        t' * t ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1) := by
  rw [commute_iff_eq, fixedMiddleUnipotent_mul_fixedMiddleUnipotent,
    fixedMiddleUnipotent_mul_fixedMiddleUnipotent, fixedMiddleUnipotent_inj]
  exact ⟨fun h ↦ by linear_combination h.2, fun h ↦ ⟨add_comm _ _, by linear_combination h⟩⟩

/-- The square of an element of the twisted root group, with `θ = 2^m` for the parameter
`q = 2^(2m+1)`: `u(t, s)² = u(0, t^(2θ + 1))`. So the elements `u(0, s)` are the involutions and
the identity, and every other element has order four. -/
theorem fixedMiddleUnipotent_mul_self (t s : d.val.fixedField) :
    d.fixedMiddleUnipotent t s * d.fixedMiddleUnipotent t s =
      d.fixedMiddleUnipotent 0 (t ^ (2 ^ (d.toSuzukiReeIndex.halfExponent + 1) + 1)) := by
  rw [fixedMiddleUnipotent_mul_fixedMiddleUnipotent, fixedMiddleUnipotent_inj,
    CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_add, pow_succ' t]
  exact ⟨rfl, rfl⟩

/-- **The twisted root group of the Ree group `²F₄(q)` at the orbit `{α₁, α₂}` of simple roots**:
the Steinberg fixed points in the subgroup of the ambient group generated by the root subgroups
of the four positive roots `α₁`, `α₂`, `α₁ + α₂` and `α₁ + 2α₂`. -/
def fixedMiddleUnipotentSubgroup : Subgroup d.FixedPoints :=
  (doubleBondUnipotentSubgroup d.val.Closure).subgroupOf (fixedSubgroup d.steinberg)

variable {d} in
/-- A Steinberg fixed point lies in the twisted root group exactly when it lies in the unipotent
subgroup of the double bond. -/
theorem mem_fixedMiddleUnipotentSubgroup_iff {g : d.FixedPoints} :
    g ∈ d.fixedMiddleUnipotentSubgroup ↔
      (g : d.AmbientGroup) ∈ doubleBondUnipotentSubgroup d.val.Closure :=
  Subgroup.mem_subgroupOf

/-- The elements `u(t, s)` lie in the twisted root group. -/
@[simp]
theorem fixedMiddleUnipotent_mem_fixedMiddleUnipotentSubgroup (t s : d.val.fixedField) :
    d.fixedMiddleUnipotent t s ∈ d.fixedMiddleUnipotentSubgroup :=
  mem_fixedMiddleUnipotentSubgroup_iff.mpr
    (mem_doubleBondUnipotentSubgroup_iff.mpr ⟨_, _, _, _, rfl⟩)

variable {d} in
/-- **The twisted root group consists of the elements `u(t, s)`** with `t` and `s` in the field
with `q` elements. -/
theorem mem_fixedMiddleUnipotentSubgroup_iff_exists {g : d.FixedPoints} :
    g ∈ d.fixedMiddleUnipotentSubgroup ↔ ∃ t s, d.fixedMiddleUnipotent t s = g := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨a, b, c, e, h⟩ :=
      mem_doubleBondUnipotentSubgroup_iff.mp (mem_fixedMiddleUnipotentSubgroup_iff.mp hg)
    obtain ⟨hb, hc, h'⟩ := d.exists_eq_fixedMiddleUnipotent h.symm
    exact ⟨_, _, h'.symm⟩
  · rintro ⟨t, s, rfl⟩
    exact d.fixedMiddleUnipotent_mem_fixedMiddleUnipotentSubgroup t s

/-- **The twisted root group of the Ree group `²F₄(q)` at the orbit `{α₁, α₂}` has order `q²`.** -/
theorem natCard_fixedMiddleUnipotentSubgroup :
    Nat.card d.fixedMiddleUnipotentSubgroup = d.val.fieldOrder ^ 2 := by
  let f : d.val.fixedField × d.val.fixedField → d.fixedMiddleUnipotentSubgroup := fun p ↦
    ⟨d.fixedMiddleUnipotent p.1 p.2, d.fixedMiddleUnipotent_mem_fixedMiddleUnipotentSubgroup _ _⟩
  have hf : Function.Bijective f := by
    refine ⟨fun p p' h ↦ ?_, fun g ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := fixedMiddleUnipotent_inj.mp (congrArg Subtype.val h)
      exact Prod.ext h1 h2
    · obtain ⟨t, s, h⟩ := mem_fixedMiddleUnipotentSubgroup_iff_exists.mp g.property
      exact ⟨(t, s), Subtype.ext h⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, d.val.card_fixedField, sq]

/-- The twisted root group of the Ree group at the orbit `{α₁, α₂}` is a `2`-group. -/
theorem isPGroup_fixedMiddleUnipotentSubgroup : IsPGroup 2 d.fixedMiddleUnipotentSubgroup :=
  IsPGroup.of_card (n := d.val.fieldExponent * 2) <| by
    rw [natCard_fixedMiddleUnipotentSubgroup, d.fieldOrder_eq_two_pow, pow_mul]

/-! ### The action of the torus -/

/-- **The torus of the Ree F₄ fixed-point group acts on the twisted root group at the orbit
`{α₁, α₂}`**: with `θ = 2^m` for the parameter `q = 2^(2m+1)`, the torus element of parameters
`(a, b)` sends `u(t, s)` to `u(b^(2θ) / (a^θ b) · t, b / a^(θ + 1) · s)`. -/
@[simp]
theorem fixedTorus_conj_fixedMiddleUnipotent (h : d.val.fixedFieldˣ × d.val.fixedFieldˣ)
    (t s : d.val.fixedField) :
    d.fixedTorus h * d.fixedMiddleUnipotent t s * (d.fixedTorus h)⁻¹ =
      d.fixedMiddleUnipotent
        (↑(h.2 ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1) /
          (h.1 ^ 2 ^ d.toSuzukiReeIndex.halfExponent * h.2)) * t)
        (↑(h.2 / h.1 ^ (2 ^ d.toSuzukiReeIndex.halfExponent + 1)) * s) := by
  obtain ⟨hb, hc, hg⟩ := d.exists_eq_fixedMiddleUnipotent
    (g := d.fixedTorus h * d.fixedMiddleUnipotent t s * (d.fixedTorus h)⁻¹) (by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_fixedTorus, coe_fixedMiddleUnipotent]
      exact weightTorusPoints_conj_doubleBondUnipotentPoints _ _ _ _ _ _)
  rw [hg, fixedMiddleUnipotent_inj]
  -- The two parameters are the values of the roots `α₂` and `α₁ + α₂` at `(a, b, b^θ, a^θ)`.
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · simp [pow_succ, pow_mul, mul_comm, mul_pow]
  · simp [pow_succ, mul_comm]

/-- The commutator of a torus element of the Ree F₄ fixed-point group with an element of the
twisted root group at the orbit `{α₁, α₂}`: with `θ = 2^m` for the parameter `q = 2^(2m+1)`, and
`λ` and `μ` the two factors by which the torus element scales the parameters, the commutator
with `u(t, s)` is `u((λ + 1) t, (μ + 1) s + (λ + 1) t^(2θ + 1))`. -/
@[simp]
theorem commutatorElement_fixedTorus_fixedMiddleUnipotent
    (h : d.val.fixedFieldˣ × d.val.fixedFieldˣ) (t s : d.val.fixedField) :
    ⁅d.fixedTorus h, d.fixedMiddleUnipotent t s⁆ =
      d.fixedMiddleUnipotent
        ((↑(h.2 ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1) /
          (h.1 ^ 2 ^ d.toSuzukiReeIndex.halfExponent * h.2)) + 1) * t)
        ((↑(h.2 / h.1 ^ (2 ^ d.toSuzukiReeIndex.halfExponent + 1)) + 1) * s +
          (↑(h.2 ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1) /
            (h.1 ^ 2 ^ d.toSuzukiReeIndex.halfExponent * h.2)) + 1) *
              t ^ (2 ^ (d.toSuzukiReeIndex.halfExponent + 1) + 1)) := by
  rw [commutatorElement_def, fixedTorus_conj_fixedMiddleUnipotent, fixedMiddleUnipotent_inv,
    fixedMiddleUnipotent_mul_fixedMiddleUnipotent, fixedMiddleUnipotent_inj]
  exact ⟨by ring, by ring⟩

/-- **The torus of the Ree F₄ fixed-point group normalizes the twisted root group at the orbit
`{α₁, α₂}`.** -/
theorem range_fixedTorus_le_normalizer_fixedMiddleUnipotentSubgroup :
    d.fixedTorus.range ≤ Subgroup.normalizer d.fixedMiddleUnipotentSubgroup := by
  rw [Subgroup.le_normalizer_iff]
  rintro _ ⟨h, rfl⟩ _ hu
  obtain ⟨t, s, rfl⟩ := mem_fixedMiddleUnipotentSubgroup_iff_exists.mp hu
  rw [fixedTorus_conj_fixedMiddleUnipotent]
  exact d.fixedMiddleUnipotent_mem_fixedMiddleUnipotentSubgroup _ _

/-! ### The Weyl representative as a product of twisted root elements -/

/-- **The Weyl representative of the Ree F₄ fixed-point group at the orbit `{α₁, α₂}` is a product
of elements of the twisted root group at that orbit and of one conjugate of such an element under
the representative**: `n = u(0, 1) · n · u(1, 1) · n · u(1, 0)`, where `n` is its own inverse. The
three elements `u(t, s)` have their parameters in the field with two elements. -/
theorem fixedMiddleWeylRepresentative_eq_mul_fixedMiddleUnipotent :
    d.fixedMiddleWeylRepresentative =
      d.fixedMiddleUnipotent 0 1 * d.fixedMiddleWeylRepresentative *
        d.fixedMiddleUnipotent 1 1 * d.fixedMiddleWeylRepresentative *
        d.fixedMiddleUnipotent 1 0 := by
  have h2 : (1 : d.val.Closure) + 1 = 0 := CharTwo.add_self_eq_zero 1
  apply Subtype.ext
  simpa [coe_fixedMiddleUnipotent, h2] using
    middleNodesWeylPoint_eq_mul_doubleBondUnipotentPoints d.val.Closure

end

end TauCeti.ReeF4LieIndex
