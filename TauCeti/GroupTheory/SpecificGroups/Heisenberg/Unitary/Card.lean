/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CharP.Frobenius.Fixed
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Unitary.Commutator
import TauCeti.FieldTheory.Finite.Frobenius.Basic

/-!
# Unitary root groups of Frobenius maps: order and descent to the fixed subfield

Let `K` be a field of exponential characteristic `p`, let `q = p ^ n` and let `σ` be the `q`-th
power Frobenius map `TauCeti.iterateFrobenius K p n` of `K`. The unitary root group
`TauCeti.HeisenbergGroup.unitarySubgroup σ` consists of the triples `(x, y, z)` with `y = x ^ q`,
`x = y ^ q` and `z + z ^ q = x y`. All three coordinates are fixed by the `q²`-th power map, so
the group only depends on the subfield `TauCeti.frobeniusFixedSubfield K p (n * 2)` of the
elements `a` with `a ^ q ^ 2 = a`
(`TauCeti.HeisenbergGroup.unitarySubgroup.map_subtype_frobeniusFixedSubfield`,
`TauCeti.HeisenbergGroup.unitarySubgroup.frobeniusFixedSubfieldEquiv`).

When that subfield has `q²` elements, the unitary root group has `q³` elements and its centre has
`q` elements. As `q > 1`, it is not commutative. Its centre is then also its derived subgroup, and
both are the central axis of the elements `(0, 0, z)` with `z + z ^ q = 0`, as over the field with
`q²` elements itself. The hypothesis holds for every separably closed field of prime
characteristic `p` when `n ≠ 0`, by `TauCeti.card_frobeniusFixedSubfield`. These are the order,
the centre and the derived subgroup of the root groups of `SU₃(q)`, the Sylow `p`-subgroups of
that group, and of the twisted root groups of type `A₂` in the twisted groups of type `²A₂ₙ`.

## Main results

* `TauCeti.HeisenbergGroup.unitarySubgroup.natCard_iterateFrobenius` and
  `TauCeti.HeisenbergGroup.unitarySubgroup.natCard_center_iterateFrobenius`: over a field with
  `q²` elements the unitary root group has `q³` elements and its centre has `q`.
* `TauCeti.HeisenbergGroup.unitarySubgroup.map_subtype_frobeniusFixedSubfield`: the unitary root
  group of the `q`-th power map of a field is the image of the unitary root group of its subfield
  of fixed points of the `q²`-th power map.
* `TauCeti.HeisenbergGroup.unitarySubgroup.frobeniusFixedSubfieldEquiv`: the resulting isomorphism
  between the two unitary root groups.
* `TauCeti.HeisenbergGroup.unitarySubgroup.natCard_of_natCard_frobeniusFixedSubfield` and
  `TauCeti.HeisenbergGroup.unitarySubgroup.natCard_center_of_natCard_frobeniusFixedSubfield`: the
  same two orders over every field in which `q²` elements are fixed by the `q²`-th power map.
* `commutator_eq_zAxis_subgroupOf_of_natCard_frobeniusFixedSubfield`,
  `center_eq_zAxis_subgroupOf_of_natCard_frobeniusFixedSubfield` and
  `commutator_eq_center_of_natCard_frobeniusFixedSubfield`, in the namespace
  `TauCeti.HeisenbergGroup.unitarySubgroup`: over every such field the derived subgroup and the
  centre of the unitary root group are its central axis.

## References

* R. W. Carter, *Simple Groups of Lie Type*, Wiley (1972), Chapter 13.
* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 11.
-/

public section

namespace TauCeti.HeisenbergGroup.unitarySubgroup

variable {K : Type*} [Field K] {p n : ℕ} [ExpChar K p]

/-- **The order of the unitary root group over a quadratic finite field.** Over a field with
`q²` elements, `q = p ^ n`, the unitary root group of the `q`-th power map has `q³` elements: the
triples `(x, x ^ q, z)` with `z + z ^ q = x ^ (q + 1)`. -/
theorem natCard_iterateFrobenius (hK : Nat.card K = (p ^ n) ^ 2) :
    Nat.card (unitarySubgroup (iterateFrobenius K p n)) = (p ^ n) ^ 3 := by
  have hσ : Function.Involutive (iterateFrobenius K p n) :=
    FiniteField.iterateFrobenius_involutive (by simpa [pow_mul] using hK)
  -- A unitary root element is a solution `(z, x)` of the trace equation.
  let e : unitarySubgroup (iterateFrobenius K p n) ≃
      {c : K × K // c.1 + c.1 ^ p ^ n = c.2 ^ p ^ n * c.2} :=
    { toFun a := ⟨((a : HeisenbergGroup K).z, (a : HeisenbergGroup K).x), by
        simpa [iterateFrobenius_def, mul_comm] using z_add_map_z a⟩
      invFun c := unitaryMk _ hσ c.val.2 c.val.1 (by
        simpa [iterateFrobenius_def, mul_comm] using c.property)
      left_inv a := unitaryMk_eta hσ a
      right_inv c := by simp }
  rw [Nat.card_congr e, FiniteField.natCard_add_pow_eq_pow_mul hK]

/-- **The order of the centre of the unitary root group over a quadratic finite field.** Over a
field with `q²` elements, `q = p ^ n`, the centre of the unitary root group of the `q`-th power
map has `q` elements: the triples `(0, 0, z)` with `z + z ^ q = 0`. -/
theorem natCard_center_iterateFrobenius (hK : Nat.card K = (p ^ n) ^ 2) :
    Nat.card (Subgroup.center (unitarySubgroup (iterateFrobenius K p n))) = p ^ n := by
  have hσ : Function.Involutive (iterateFrobenius K p n) :=
    FiniteField.iterateFrobenius_involutive (by simpa [pow_mul] using hK)
  have hq : p ^ n ≠ 0 := (pow_pos (expChar_pos K p) n).ne'
  -- A central element is a solution `z` of the homogeneous trace equation.
  let e : Subgroup.center (unitarySubgroup (iterateFrobenius K p n)) ≃
      {b : K // b ^ p ^ n + b = 0} :=
    { toFun a := ⟨((a : unitarySubgroup (iterateFrobenius K p n)) : HeisenbergGroup K).z, by
        have h := z_add_map_z (a : unitarySubgroup (iterateFrobenius K p n))
        rw [(mem_center_iterateFrobenius_iff hK _).mp a.property, zero_mul] at h
        simpa [iterateFrobenius_def, add_comm] using h⟩
      invFun b := ⟨unitaryMk _ hσ 0 b.val (by
          simpa [iterateFrobenius_def, add_comm] using b.property),
        (mem_center_iterateFrobenius_iff hK _).mpr (by simp)⟩
      left_inv a := by
        refine Subtype.ext (unitarySubgroup.ext ?_ ?_)
        · simpa using ((mem_center_iterateFrobenius_iff hK _).mp a.property).symm
        · simp
      right_inv b := by simp }
  rw [Nat.card_congr e, FiniteField.natCard_pow_add_self_eq hq hK (zero_pow hq)]

/-- **The unitary root group of a Frobenius map lives over the field fixed by its square.** For
a field `K` of exponential characteristic `p` and `q = p ^ n`, the unitary root group of the
`q`-th power map of `K` is the image of the unitary root group of the `q`-th power map of the
subfield of the elements `a` with `a ^ q ^ 2 = a`. -/
theorem map_subtype_frobeniusFixedSubfield :
    (unitarySubgroup (iterateFrobenius (frobeniusFixedSubfield K p (n * 2)) p n)).map
        (map (frobeniusFixedSubfield K p (n * 2)).subtype) =
      unitarySubgroup (iterateFrobenius K p n) := by
  refine map_unitarySubgroup (fun r ↦ ?_) Subtype.val_injective fun s hs ↦ ?_
  · simp [iterateFrobenius_def]
  · refine ⟨⟨s, ?_⟩, rfl⟩
    rw [mem_frobeniusFixedSubfield, mul_two, pow_add, pow_mul]
    simpa [iterateFrobenius_def] using hs

variable (K p n) in
/-- **The unitary root group of a Frobenius map descends to the field fixed by its square.** For
a field `K` of exponential characteristic `p` and `q = p ^ n`, the unitary root group of the
`q`-th power map of the subfield of the elements `a` with `a ^ q ^ 2 = a` is isomorphic to the
unitary root group of the `q`-th power map of `K`, by the inclusion of the subfield on each
coordinate. -/
noncomputable def frobeniusFixedSubfieldEquiv :
    unitarySubgroup (iterateFrobenius (frobeniusFixedSubfield K p (n * 2)) p n) ≃*
      unitarySubgroup (iterateFrobenius K p n) :=
  (Subgroup.equivMapOfInjective _ (map (frobeniusFixedSubfield K p (n * 2)).subtype)
      (map_injective Subtype.val_injective)).trans
    (MulEquiv.subgroupCongr map_subtype_frobeniusFixedSubfield)

/-- The isomorphism from the unitary root group over the field fixed by the squared Frobenius map
applies the inclusion of that subfield to each coordinate. -/
@[simp]
theorem coe_frobeniusFixedSubfieldEquiv
    (a : unitarySubgroup (iterateFrobenius (frobeniusFixedSubfield K p (n * 2)) p n)) :
    (frobeniusFixedSubfieldEquiv K p n a : HeisenbergGroup K) =
      map (frobeniusFixedSubfield K p (n * 2)).subtype (a : HeisenbergGroup _) := by
  rw [frobeniusFixedSubfieldEquiv, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    Subgroup.coe_equivMapOfInjective_apply]

/-- The isomorphism from the unitary root group over the field fixed by the squared Frobenius map
carries the central axis onto the central axis. -/
theorem map_frobeniusFixedSubfieldEquiv_zAxis_subgroupOf :
    (zAxis.subgroupOf
        (unitarySubgroup (iterateFrobenius (frobeniusFixedSubfield K p (n * 2)) p n))).map
        (frobeniusFixedSubfieldEquiv K p n :
          unitarySubgroup (iterateFrobenius (frobeniusFixedSubfield K p (n * 2)) p n) →*
            unitarySubgroup (iterateFrobenius K p n)) =
      zAxis.subgroupOf (unitarySubgroup (iterateFrobenius K p n)) := by
  ext b
  obtain ⟨a, rfl⟩ := (frobeniusFixedSubfieldEquiv K p n).surjective b
  simp [Subgroup.mem_subgroupOf, mem_zAxis_iff]

variable (hK : Nat.card (frobeniusFixedSubfield K p (n * 2)) = (p ^ n) ^ 2)
include hK

/-- **The order of the unitary root group of a Frobenius map.** Let `K` be a field of exponential
characteristic `p` in which `q²` elements are fixed by the `q²`-th power map, `q = p ^ n`: `K`
contains a field with `q²` elements. Then the unitary root group of the `q`-th power map of `K`
has `q³` elements. -/
theorem natCard_of_natCard_frobeniusFixedSubfield :
    Nat.card (unitarySubgroup (iterateFrobenius K p n)) = (p ^ n) ^ 3 := by
  rw [← natCard_iterateFrobenius hK, ← map_subtype_frobeniusFixedSubfield]
  exact Subgroup.card_map_of_injective (map_injective Subtype.val_injective)

/-- **The order of the centre of the unitary root group of a Frobenius map.** Let `K` be a field
of exponential characteristic `p` in which `q²` elements are fixed by the `q²`-th power map,
`q = p ^ n`. Then the centre of the unitary root group of the `q`-th power map of `K` has `q`
elements. The group itself has `q³` elements and `q > 1`, so it is not commutative. -/
theorem natCard_center_of_natCard_frobeniusFixedSubfield :
    Nat.card (Subgroup.center (unitarySubgroup (iterateFrobenius K p n))) = p ^ n := by
  rw [← natCard_center_iterateFrobenius hK]
  exact Nat.card_congr (Subgroup.centerCongr (frobeniusFixedSubfieldEquiv K p n)).symm.toEquiv

/-- **The derived subgroup of the unitary root group of a Frobenius map.** Let `K` be a field of
exponential characteristic `p` in which `q²` elements are fixed by the `q²`-th power map,
`q = p ^ n`. Then the derived subgroup of the unitary root group of the `q`-th power map of `K`
is its central axis: the elements `(0, 0, z)` with `z + z ^ q = 0`. -/
theorem commutator_eq_zAxis_subgroupOf_of_natCard_frobeniusFixedSubfield :
    commutator (unitarySubgroup (iterateFrobenius K p n)) =
      zAxis.subgroupOf (unitarySubgroup (iterateFrobenius K p n)) := by
  rw [← map_commutator_of_surjective (f := MonoidHom.ofClass (frobeniusFixedSubfieldEquiv K p n))
      (frobeniusFixedSubfieldEquiv K p n).surjective,
    commutator_eq_zAxis_subgroupOf_iterateFrobenius hK,
    map_frobeniusFixedSubfieldEquiv_zAxis_subgroupOf]

/-- **The centre of the unitary root group of a Frobenius map.** Let `K` be a field of
exponential characteristic `p` in which `q²` elements are fixed by the `q²`-th power map,
`q = p ^ n`. Then the centre of the unitary root group of the `q`-th power map of `K` is its
central axis: the elements `(0, 0, z)` with `z + z ^ q = 0`. -/
theorem center_eq_zAxis_subgroupOf_of_natCard_frobeniusFixedSubfield :
    Subgroup.center (unitarySubgroup (iterateFrobenius K p n)) =
      zAxis.subgroupOf (unitarySubgroup (iterateFrobenius K p n)) := by
  rw [← Subgroup.map_center_eq (frobeniusFixedSubfieldEquiv K p n),
    center_eq_zAxis_subgroupOf_iterateFrobenius hK,
    map_frobeniusFixedSubfieldEquiv_zAxis_subgroupOf]

/-- **The derived subgroup of the unitary root group of a Frobenius map is its centre.** Let `K`
be a field of exponential characteristic `p` in which `q²` elements are fixed by the `q²`-th
power map, `q = p ^ n`. Then the derived subgroup of the unitary root group of the `q`-th power
map of `K` is its centre, in every characteristic. -/
theorem commutator_eq_center_of_natCard_frobeniusFixedSubfield :
    commutator (unitarySubgroup (iterateFrobenius K p n)) =
      Subgroup.center (unitarySubgroup (iterateFrobenius K p n)) := by
  rw [commutator_eq_zAxis_subgroupOf_of_natCard_frobeniusFixedSubfield hK,
    center_eq_zAxis_subgroupOf_of_natCard_frobeniusFixedSubfield hK]

end TauCeti.HeisenbergGroup.unitarySubgroup
