/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.ReeF4.EndRankOne
public import TauCeti.GroupTheory.SpecificGroups.CFSG.ReeF4.MiddleUnipotent
import TauCeti.FieldTheory.Finite.PowNeOne
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect

/-!
# Subgroups of the Ree F₄ fixed-point group inside its derived subgroup

For `q = 2^(2m+1)` with `m ≥ 1`, so that `q ≥ 8`, put `θ = 2^m`, so that `2θ² = q`. The Steinberg
endomorphism acts on the ambient group of type `F₄` over the algebraic closure of the field with
two elements, and its fixed-point group is the Ree group `²F₄(q)`. The fixed-point group contains
the torus of the elements `h(a, b)`, the rank-one subgroup `SL₂(q)` at the orbit `{α₀, α₃}` of
simple roots, and the twisted root group of the elements `u(t, s)` at the orbit `{α₁, α₂}`. This
file shows that all three lie in the derived subgroup of the fixed-point group.

* The rank-one subgroup is perfect, because `SL₂(q)` is perfect for `q ≥ 4` and here `q ≥ 8`.
* A torus element `h` scales the two parameters of `u(t, s)` by two factors `λ` and `μ`, so that

  ```text
  [h, u(t, s)] = u((λ + 1) t, (μ + 1) s + (λ + 1) t^(2θ + 1)).
  ```

  When neither `λ` nor `μ` is one, both equations can be solved for `t` and `s`, and every element
  of the twisted root group is a commutator with `h`. For `h = h(1, b)` the factors are
  `λ = b^(2θ - 1)` and `μ = b`. As `m ≥ 1`, the field has `q = 2θ² > 2θ` elements, so some nonzero
  `b` has `b^(2θ) ≠ b`, and then neither factor is one. Hence the commutator of the torus with
  the twisted root group is the whole twisted root group.
* The torus elements `h(a, 1)` are the diagonal matrices of the rank-one subgroup, and
  `h(1, b)` is the commutator of the Weyl representative of the orbit `{α₁, α₂}`, which sends
  `h(1, c)` to `h(1, c⁻¹)`, with the torus element `h(1, c⁻¹)` for a square root `c` of `b`.

The fixed-point group is not shown to be perfect here: that needs the twisted root groups of the
remaining root classes and the generation of the fixed-point group by root elements.

## Main declarations

* `TauCeti.ReeF4LieIndex.isPerfect_range_fixedEndRankOne` and
  `TauCeti.ReeF4LieIndex.range_fixedEndRankOne_le_commutator`: the rank-one subgroup is perfect.
* `TauCeti.ReeF4LieIndex.exists_commutatorElement_fixedTorus_eq_fixedMiddleUnipotent_of_ne_one`,
  `TauCeti.ReeF4LieIndex.exists_commutatorElement_fixedTorus_eq_fixedMiddleUnipotent` and
  `TauCeti.ReeF4LieIndex.commutator_range_fixedTorus_fixedMiddleUnipotentSubgroup_eq_right`: the
  twisted root group at the orbit `{α₁, α₂}` consists of commutators with torus elements.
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

/-- **A torus element of the Ree group `²F₄(q)` whose two scaling factors on the twisted root
group at the orbit `{α₁, α₂}` are not one takes every element of that group as a commutator**:
with `θ = 2^m` for the parameter `q = 2^(2m+1)`, if the torus element `h` of parameters `(a, b)`
has `b^(2θ) / (a^θ b) ≠ 1` and `b / a^(θ + 1) ≠ 1`, then every `u(t, s)` is the commutator of `h`
with an element of the twisted root group. -/
theorem exists_commutatorElement_fixedTorus_eq_fixedMiddleUnipotent_of_ne_one
    {h : d.val.fixedFieldˣ × d.val.fixedFieldˣ}
    (hl : h.2 ^ 2 ^ (d.toSuzukiReeIndex.halfExponent + 1) /
      (h.1 ^ 2 ^ d.toSuzukiReeIndex.halfExponent * h.2) ≠ 1)
    (hm : h.2 / h.1 ^ (2 ^ d.toSuzukiReeIndex.halfExponent + 1) ≠ 1) (t s : d.val.fixedField) :
    ∃ t' s', ⁅d.fixedTorus h, d.fixedMiddleUnipotent t' s'⁆ = d.fixedMiddleUnipotent t s := by
  -- In characteristic two the equations `(l + 1) t' = t` and `(m + 1) s' + (l + 1) t'ⁿ = s` can
  -- be solved for `t'` and `s'` when the units `l` and `m` are not one.
  have key (l m : d.val.fixedFieldˣ) (hl : l ≠ 1) (hm : m ≠ 1) (n : ℕ) :
      ∃ t' s' : d.val.fixedField, ((l : d.val.fixedField) + 1) * t' = t ∧
        ((m : d.val.fixedField) + 1) * s' + ((l : d.val.fixedField) + 1) * t' ^ n = s := by
    have hl1 : (l : d.val.fixedField) + 1 ≠ 0 := fun h0 ↦
      hl (Units.ext (CharTwo.add_eq_zero.mp h0))
    have hm1 : (m : d.val.fixedField) + 1 ≠ 0 := fun h0 ↦
      hm (Units.ext (CharTwo.add_eq_zero.mp h0))
    refine ⟨t / (l + 1), (s + (l + 1) * (t / (l + 1)) ^ n) / (m + 1), mul_div_cancel₀ _ hl1, ?_⟩
    rw [mul_div_cancel₀ _ hm1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  obtain ⟨t', s', ht', hs'⟩ := key _ _ hl hm (2 ^ (d.toSuzukiReeIndex.halfExponent + 1) + 1)
  exact ⟨t', s', by rw [commutatorElement_fixedTorus_fixedMiddleUnipotent, ht', hs']⟩

/-- **Every element of the twisted root group of the Ree group `²F₄(q)`, `q ≥ 8`, at the orbit
`{α₁, α₂}` is the commutator of a torus element with an element of that group.** The field has
more than `2θ` elements, for `θ = 2^m` and `q = 2^(2m+1)`, so the torus has an element `h(1, b)`
with `b^(2θ) ≠ b`, to which
`exists_commutatorElement_fixedTorus_eq_fixedMiddleUnipotent_of_ne_one` applies. -/
theorem exists_commutatorElement_fixedTorus_eq_fixedMiddleUnipotent (t s : d.val.fixedField) :
    ∃ h t' s', ⁅d.fixedTorus h, d.fixedMiddleUnipotent t' s'⁆ = d.fixedMiddleUnipotent t s := by
  -- The field has `2^m * 2^(m+1)` elements with `m ≠ 0`, which is more than `2^(m+1)`.
  have hm : d.toSuzukiReeIndex.halfExponent ≠ 0 := fun h0 ↦ by
    have h8 := d.eight_le_fieldOrder
    rw [← d.two_pow_halfExponent_mul_two_pow_halfExponent_add_one, h0] at h8
    norm_num at h8
  have hcard : 2 ^ (d.toSuzukiReeIndex.halfExponent + 1) - 1 + 1 <
      Nat.card d.val.fixedField := by
    rw [Nat.sub_add_cancel Nat.one_le_two_pow, d.val.card_fixedField,
      ← d.two_pow_halfExponent_mul_two_pow_halfExponent_add_one]
    exact lt_mul_of_one_lt_left (Nat.two_pow_pos _) (Nat.one_lt_two_pow hm)
  obtain ⟨b, hb0, hb⟩ := FiniteField.exists_ne_zero_pow_ne_pow
    (Nat.one_lt_two_pow (Nat.succ_ne_zero d.toSuzukiReeIndex.halfExponent)) hcard
  rw [pow_one] at hb
  -- The torus element of parameters `(1, b)` scales the parameters by `b^(2θ) / b` and by `b`.
  refine ⟨(1, Units.mk0 b hb0),
    d.exists_commutatorElement_fixedTorus_eq_fixedMiddleUnipotent_of_ne_one ?_ ?_ t s⟩
  · rw [one_pow, one_mul, Ne, div_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0]
    exact fun h ↦ hb h.symm
  · rw [one_pow, div_one, Ne, Units.ext_iff, Units.val_mk0, Units.val_one]
    exact fun h ↦ hb (by rw [h, one_pow])

/-- **The commutator of the torus of the Ree group `²F₄(q)`, `q ≥ 8`, with the twisted root group
at the orbit `{α₁, α₂}` is the whole twisted root group.** -/
@[simp]
theorem commutator_range_fixedTorus_fixedMiddleUnipotentSubgroup_eq_right :
    ⁅d.fixedTorus.range, d.fixedMiddleUnipotentSubgroup⁆ = d.fixedMiddleUnipotentSubgroup := by
  refine le_antisymm (Subgroup.le_normalizer_iff_commutator_le_right.mp
    d.range_fixedTorus_le_normalizer_fixedMiddleUnipotentSubgroup) fun g hg ↦ ?_
  obtain ⟨t, s, rfl⟩ := mem_fixedMiddleUnipotentSubgroup_iff_exists.mp hg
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
        d.commutator_range_fixedTorus_fixedMiddleUnipotentSubgroup_eq_right.symm
    _ ≤ commutator d.FixedPoints := Subgroup.commutator_mono le_top le_top

/-! ### The torus -/

/-- **The torus of the Ree group `²F₄(q)` lies in the derived subgroup of the fixed-point
group.** The element `h(a, 1)` is a diagonal matrix of the perfect rank-one subgroup, and
`h(1, b)` is the commutator of the Weyl representative of the orbit `{α₁, α₂}` with the torus
element `h(1, c⁻¹)`, where `c` is the square root of `b`. -/
theorem range_fixedTorus_le_commutator : d.fixedTorus.range ≤ commutator d.FixedPoints := by
  rintro _ ⟨⟨a, b⟩, rfl⟩
  -- Every element of a finite field of characteristic two is a square.
  obtain ⟨c, rfl⟩ : ∃ c : d.val.fixedFieldˣ, c ^ 2 = b := by
    obtain ⟨c, hc⟩ := (isSquare_iff_exists_sq (b : d.val.fixedField)).mp (isSquare_of_charTwo' _)
    have hc0 : c ≠ 0 := fun h0 ↦ b.ne_zero (by rw [hc, h0, zero_pow two_ne_zero])
    exact ⟨Units.mk0 c hc0, Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hc])⟩
  have hcomm : ⁅d.fixedMiddleWeylRepresentative, d.fixedTorus (1, c⁻¹)⁆ =
      d.fixedTorus (1, c ^ 2) := by
    rw [commutatorElement_def, fixedMiddleWeylRepresentative_conj_fixedTorus, ← map_inv,
      ← map_mul]
    simp [pow_two]
  have hsplit : d.fixedTorus (a, c ^ 2) = d.fixedTorus (a, 1) * d.fixedTorus (1, c ^ 2) := by
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  rw [hsplit]
  refine mul_mem (d.range_fixedEndRankOne_le_commutator ⟨_, d.fixedEndRankOne_diag2nUnit a⟩) ?_
  rw [← hcomm, commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end

end TauCeti.ReeF4LieIndex
