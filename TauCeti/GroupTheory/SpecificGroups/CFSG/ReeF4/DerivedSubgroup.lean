/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.ReeF4.EndRankOne
public import TauCeti.GroupTheory.SpecificGroups.CFSG.ReeF4.MiddleUnipotent
public import Mathlib.GroupTheory.IsPerfect
import TauCeti.FieldTheory.Finite.PowNeOne
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect

/-!
# Subgroups of the Ree F₄ fixed-point group inside its derived subgroup

For `q = 2^(2m+1)` put `θ = 2^m`, so that `2θ² = q`. The fixed-point group of the Steinberg
endomorphism of the Ree group `²F₄(q)` contains the torus of the elements `h(a, b)`, the rank-one
subgroup `SL₂(q)` at the orbit `{α₀, α₃}` of simple roots, and the twisted root group of the
elements `u(t, s)` at the orbit `{α₁, α₂}`. This file shows that all three lie in the derived
subgroup of the fixed-point group.

* The rank-one subgroup is perfect, because `SL₂(q)` is perfect for `q ≥ 4` and here `q ≥ 8`.
* The torus element `h(1, b)` scales the two parameters of `u(t, s)` by `b^(2θ - 1)` and by `b`,
  so that

  ```text
  [h(1, b), u(t, s)] = u((b^(2θ - 1) + 1) t, (b + 1) s + (b^(2θ - 1) + 1) t^(2θ + 1)).
  ```

  For `b ≠ 1` neither `b` nor `b^(2θ - 1)` is one: an element of the field with `q` elements
  fixed by `x ↦ x^(2θ)` is fixed by `x ↦ x^θ`, since `x^q = x`, hence by `x ↦ x²`. So both
  equations can be solved for `t` and `s`, every element of the twisted root group is such a
  commutator, and the commutator of the torus with the twisted root group is the whole twisted
  root group.
* The torus elements `h(a, 1)` are the diagonal matrices of the rank-one subgroup, and
  `h(1, b)` is the commutator of the Weyl representative of the orbit `{α₁, α₂}`, which sends
  `h(1, c)` to `h(1, c⁻¹)`, with a torus element `h(1, c)` such that `c⁻² = b`.

The fixed-point group is not shown to be perfect here: that needs the twisted root groups of the
remaining root classes and the generation of the fixed-point group by root elements.

## Main declarations

* `TauCeti.ReeF4LieIndex.isPerfect_range_fixedEndRankOne` and
  `TauCeti.ReeF4LieIndex.range_fixedEndRankOne_le_commutator`: the rank-one subgroup is perfect.
* `TauCeti.ReeF4LieIndex.exists_commutatorElement_fixedTorus_eq_fixedMiddleUnipotent` and
  `TauCeti.ReeF4LieIndex.commutator_range_fixedTorus_fixedMiddleUnipotentSubgroup`: the twisted
  root group at the orbit `{α₁, α₂}` consists of commutators with torus elements.
* `TauCeti.ReeF4LieIndex.fixedMiddleUnipotentSubgroup_le_commutator` and
  `TauCeti.ReeF4LieIndex.range_fixedTorus_le_commutator`: the twisted root group and the torus lie
  in the derived subgroup.

## References

* R. W. Carter, *Simple Groups of Lie Type*, Wiley (1972), §§11.1, 13.7 and 14.4.
* R. Steinberg, *Lectures on Chevalley Groups*, §§4 and 11.
* R. Ree, *A family of simple groups associated with the simple Lie algebra of type (F₄)*,
  Amer. J. Math. **83** (1961), 401–420.
-/

public section

open scoped commutatorElement

namespace TauCeti.ReeF4LieIndex

open Matrix.SpecialLinearGroup

open scoped MatrixGroups

noncomputable section

variable (d : ReeF4LieIndex)

/-! ### The rank-one subgroup -/

/-- **The rank-one subgroup `SL₂(q)` of the Ree group `²F₄(q)` is perfect**, because `q ≥ 8`. -/
theorem isPerfect_range_fixedEndRankOne : Group.IsPerfect d.fixedEndRankOne.range := by
  have : Group.IsPerfect SL(2, d.val.fixedField) :=
    ⟨commutator_eq_top_of_four_le_natCard <| by
      rw [d.val.card_fixedField]
      exact le_trans (by norm_num) d.eight_le_fieldOrder⟩
  exact Group.IsPerfect.range d.fixedEndRankOne

/-- The rank-one subgroup `SL₂(q)` of the Ree group `²F₄(q)` lies in the derived subgroup of the
fixed-point group. -/
theorem range_fixedEndRankOne_le_commutator :
    d.fixedEndRankOne.range ≤ commutator d.FixedPoints := by
  have := d.isPerfect_range_fixedEndRankOne
  calc d.fixedEndRankOne.range
      = ⁅d.fixedEndRankOne.range, d.fixedEndRankOne.range⁆ := Subgroup.commutator_eq_self.symm
    _ ≤ commutator d.FixedPoints := Subgroup.commutator_mono le_top le_top

/-! ### The twisted root group at the middle nodes -/

/-- **Every element of the twisted root group of the Ree group `²F₄(q)` at the orbit `{α₁, α₂}`
is the commutator of a torus element with an element of that group.** -/
theorem exists_commutatorElement_fixedTorus_eq_fixedMiddleUnipotent (t s : d.val.fixedField) :
    ∃ h t' s', ⁅d.fixedTorus h, d.fixedMiddleUnipotent t' s'⁆ = d.fixedMiddleUnipotent t s := by
  obtain ⟨b, hb0, hb1⟩ := FiniteField.exists_ne_zero_pow_ne_one (F := d.val.fixedField)
    one_ne_zero (by rw [d.val.card_fixedField]; exact le_trans (by norm_num) d.eight_le_fieldOrder)
  rw [pow_one] at hb1
  have hq : b ^ (2 ^ d.toSuzukiReeIndex.halfExponent *
      2 ^ (d.toSuzukiReeIndex.halfExponent + 1)) = b := Subtype.ext <| by
    rw [d.two_pow_halfExponent_mul_two_pow_halfExponent_add_one, SubmonoidClass.coe_pow]
    exact d.val.mem_fixedField.mp b.property
  -- An element fixed by `x ↦ x^(2θ)` is fixed by `x ↦ x^θ`, hence by `x ↦ x²`, so it is not `b`.
  have hb : b ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1) ≠ b := fun h ↦ by
    have h1 : b ^ 2 ^ d.toSuzukiReeIndex.halfExponent = b := by
      calc b ^ 2 ^ d.toSuzukiReeIndex.halfExponent
          = (b ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1)) ^
              2 ^ d.toSuzukiReeIndex.halfExponent := by rw [h]
        _ = b := by rw [← pow_mul, mul_comm, hq]
    have h2 : b * b = b * 1 := by
      calc b * b = (b ^ 2 ^ d.toSuzukiReeIndex.halfExponent) ^ 2 := by rw [h1, sq]
        _ = b * 1 := by rw [← pow_mul, ← pow_succ, h, mul_one]
    exact hb1 (mul_left_cancel₀ hb0 h2)
  have hl1 : b ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1) / b + 1 ≠ 0 := fun h ↦
    hb ((div_eq_one_iff_eq hb0).mp (CharTwo.add_eq_zero.mp h))
  have hm1 : b + 1 ≠ 0 := fun h ↦ hb1 (CharTwo.add_eq_zero.mp h)
  refine ⟨(1, Units.mk0 b hb0), t / (b ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1) / b + 1),
    (s + (b ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1) / b + 1) *
      (t / (b ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1) / b + 1)) ^
        (2 ^ (d.toSuzukiReeIndex.halfExponent + 1) + 1)) / (b + 1), ?_⟩
  rw [commutatorElement_fixedTorus_fixedMiddleUnipotent]
  -- The torus element of parameters `(1, b)` scales the parameters by `b^(2θ) / b` and by `b`.
  simp only [one_pow, one_mul, div_one, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
    Units.val_mk0]
  rw [fixedMiddleUnipotent_inj, mul_div_cancel₀ _ hl1, mul_div_cancel₀ _ hm1, add_assoc,
    CharTwo.add_self_eq_zero, add_zero]
  exact ⟨rfl, rfl⟩

/-- **The commutator of the torus of the Ree group `²F₄(q)` with the twisted root group at the
orbit `{α₁, α₂}` is the whole twisted root group.** -/
theorem commutator_range_fixedTorus_fixedMiddleUnipotentSubgroup :
    ⁅d.fixedTorus.range, d.fixedMiddleUnipotentSubgroup⁆ = d.fixedMiddleUnipotentSubgroup := by
  refine le_antisymm (Subgroup.commutator_le.mpr ?_) fun g hg ↦ ?_
  · rintro _ ⟨h, rfl⟩ _ hu
    obtain ⟨t, s, rfl⟩ := mem_fixedMiddleUnipotentSubgroup_iff_exists.mp hu
    rw [commutatorElement_fixedTorus_fixedMiddleUnipotent]
    exact d.fixedMiddleUnipotent_mem_fixedMiddleUnipotentSubgroup _ _
  · obtain ⟨t, s, rfl⟩ := mem_fixedMiddleUnipotentSubgroup_iff_exists.mp hg
    obtain ⟨h, t', s', hc⟩ := d.exists_commutatorElement_fixedTorus_eq_fixedMiddleUnipotent t s
    rw [← hc]
    exact Subgroup.commutator_mem_commutator ⟨h, rfl⟩
      (d.fixedMiddleUnipotent_mem_fixedMiddleUnipotentSubgroup t' s')

/-- The twisted root group of the Ree group `²F₄(q)` at the orbit `{α₁, α₂}` lies in the derived
subgroup of the fixed-point group. -/
theorem fixedMiddleUnipotentSubgroup_le_commutator :
    d.fixedMiddleUnipotentSubgroup ≤ commutator d.FixedPoints :=
  calc d.fixedMiddleUnipotentSubgroup
      = ⁅d.fixedTorus.range, d.fixedMiddleUnipotentSubgroup⁆ :=
        d.commutator_range_fixedTorus_fixedMiddleUnipotentSubgroup.symm
    _ ≤ commutator d.FixedPoints := Subgroup.commutator_mono le_top le_top

/-! ### The torus -/

/-- **The torus of the Ree group `²F₄(q)` lies in the derived subgroup of the fixed-point
group.** The element `h(a, 1)` is a diagonal matrix of the perfect rank-one subgroup, and
`h(1, b)` is the commutator of the Weyl representative of the orbit `{α₁, α₂}` with the torus
element `h(1, c⁻¹)`, where `c = b^(q / 2)` is the square root of `b`. -/
theorem range_fixedTorus_le_commutator : d.fixedTorus.range ≤ commutator d.FixedPoints := by
  rintro _ ⟨⟨a, b⟩, rfl⟩
  have hsplit : d.fixedTorus (a, b) = d.fixedTorus (a, 1) * d.fixedTorus (1, b) := by
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  have hq : b ^ (2 ^ d.toSuzukiReeIndex.halfExponent *
      2 ^ (d.toSuzukiReeIndex.halfExponent + 1)) = b := Units.ext <| Subtype.ext <| by
    rw [d.two_pow_halfExponent_mul_two_pow_halfExponent_add_one, Units.val_pow_eq_pow_val,
      SubmonoidClass.coe_pow]
    exact d.val.mem_fixedField.mp (b : d.val.fixedField).property
  have hcomm : ⁅d.fixedMiddleWeylRepresentative,
      d.fixedTorus (1, (b ^ (2 ^ d.toSuzukiReeIndex.halfExponent *
        2 ^ d.toSuzukiReeIndex.halfExponent))⁻¹)⁆ = d.fixedTorus (1, b) := by
    rw [commutatorElement_def, fixedMiddleWeylRepresentative_conj_fixedTorus, ← map_inv,
      ← map_mul, Prod.inv_mk, Prod.mk_mul_mk, inv_inv, one_pow, one_mul, inv_one, one_mul,
      ← pow_two, ← pow_mul, mul_assoc, ← pow_succ, hq]
  rw [hsplit]
  refine mul_mem (d.range_fixedEndRankOne_le_commutator ⟨_, d.fixedEndRankOne_diag2nUnit a⟩) ?_
  rw [← hcomm, commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end

end TauCeti.ReeF4LieIndex
