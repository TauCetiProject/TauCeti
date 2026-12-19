/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.ReeG2.Borel
public import Mathlib.GroupTheory.DoubleCoset
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Algebra.Lie.G2.ShortRoot.CrossProduct.TwistedFixedPoint
import TauCeti.GroupTheory.GroupAction.TwoTransitive.DoubleCoset

/-!
# The Bruhat decomposition of the Ree G₂ fixed-point group

For `q = 3^(2m+1)`, let `G` be the group of Steinberg fixed points of the Ree family `²G₂(q)`,
with its Borel subgroup `B` of `TauCeti.GroupTheory.SpecificGroups.CFSG.ReeG2.Borel`, its
unipotent elements `u(x, y, z)` and its Weyl representative `n`. This file proves the Bruhat
decomposition of rank one

```text
G = B ⊔ U n B,
```

in which every element outside `B` is `u(x, y, z) n b` for unique `x`, `y`, `z` in the field
with `q` elements and a unique `b` in `B`. Hence `G` has order `q³ (q³ + 1) (q - 1)`.

The matrices of `G` act on a space of dimension seven, and `B` consists of the upper-triangular
ones. The proof reads everything off the first column `v` of a matrix `g` of `G`.

* If the last entry of `v` vanishes then `g` lies in `B`
  (`TauCeti.ReeG2LieIndex.mem_fixedBorelSubgroup_iff_apply_six_zero_eq_zero`). This is the
  statement that `B` is the stabilizer of a line; it rests on the criterion
  `TauCeti.G2ShortRoot.isUpperTriangular_of_g2SpecialIsogeny_map_eq` for the matrices that
  preserve the cross product and are fixed by the twisted special isogeny.
* Otherwise some unipotent element `u` clears the entries of the first column of `u g` at the
  indices `3`, `4` and `5`, and then that column is a multiple of the last basis vector
  (`TauCeti.G2ShortRoot.apply_zero_eq_zero_of_g2SpecialIsogeny_map_eq_of_apply_six_zero_ne_zero`).
  The Weyl representative reverses the rows, so `n u g` lies in `B`.

Uniqueness comes from the fact that `n B n⁻¹` meets the unipotent subgroup trivially. No
comparison with a different group realization is used.

## Main results

* `TauCeti.ReeG2LieIndex.mem_fixedBorelSubgroup_iff_apply_six_zero_eq_zero`: a Steinberg fixed
  point lies in the Borel subgroup exactly when the last entry of its first column vanishes.
* `TauCeti.ReeG2LieIndex.exists_eq_fixedUnipotent_mul_fixedWeylRepresentative_mul` and
  `TauCeti.ReeG2LieIndex.fixedUnipotent_mul_fixedWeylRepresentative_mul_inj`: the normal form
  `u(x, y, z) n b` of the elements outside the Borel subgroup, and its uniqueness.
* `TauCeti.ReeG2LieIndex.mul_fixedWeylRepresentative_mul_inj`: an element `u` of the unipotent
  subgroup `U` and an element `b` of `B` are determined by `u n b`.
* `TauCeti.ReeG2LieIndex.mem_fixedBorelSubgroup_or_mem_doubleCoset_fixedUnipotentSubgroup`: the
  Bruhat decomposition `G = B ⊔ U n B`.
* `TauCeti.ReeG2LieIndex.mem_doubleCoset_fixedWeylRepresentative_iff` and
  `TauCeti.ReeG2LieIndex.mem_fixedBorelSubgroup_or_mem_doubleCoset`: the Bruhat decomposition
  `G = B ⊔ B n B`.
* `TauCeti.ReeG2LieIndex.natCard_fixedPoints`: the group of Steinberg fixed points has order
  `q³ (q³ + 1) (q - 1)`.

## References

* R. W. Carter, *Simple Groups of Lie Type*, Wiley (1972), §§13.5, 13.6 and 14.1.
* R. Ree, *A family of simple groups associated with the simple Lie algebra of type (G₂)*,
  Amer. J. Math. **83** (1961), 432--462.
* J. Tits, *Les groupes simples de Suzuki et de Ree*, Séminaire Bourbaki **210** (1960/61).
-/

public section

noncomputable section

open Matrix

namespace TauCeti.ReeG2LieIndex

open G2ShortRoot G2ShortRoot.PrimeField

variable (d : ReeG2LieIndex)

/-! ### The Borel subgroup as the stabilizer of a line -/

/-- The element `2` of the algebraic closure of the field with three elements is nonzero. -/
private theorem two_ne_zero_closure : (2 : d.val.Closure) ≠ 0 :=
  ((CharP.isUnit_ofNat_iff (p := 3) Nat.prime_three).mpr (by decide)).ne_zero

/-- **A Steinberg fixed point lies in the Borel subgroup of the Ree group exactly when the last
entry of the first column of its matrix vanishes**: the Borel subgroup is the stabilizer of the
line spanned by the first basis vector. -/
theorem mem_fixedBorelSubgroup_iff_apply_six_zero_eq_zero (g : d.FixedPoints) :
    g ∈ d.fixedBorelSubgroup ↔
      (((g : d.AmbientGroup) : GL (Fin 7) d.val.Closure) :
        Matrix (Fin 7) (Fin 7) d.val.Closure) 6 0 = 0 := by
  rw [mem_fixedBorelSubgroup_iff]
  exact ⟨fun h ↦ h (by decide), fun h ↦
    isUpperTriangular_of_g2SpecialIsogeny_map_eq d.two_ne_zero_closure (RingHom.injective _)
      (preservesG2Cross_of_mem_points (g : d.AmbientGroup).property) (d.g2SpecialIsogeny_map_coe g)
      (Matrix.isUnits_det_units _).ne_zero h⟩

/-! ### The big cell -/

/-- The last four entries of the first column of the product of a unipotent element and a
Steinberg fixed point, with `s = 3^(m+1)` for the parameter `q = 3^(2m+1)`. -/
private theorem coe_fixedUnipotent_mul_apply_zero (x y z : d.val.fixedField) (g : d.FixedPoints) :
    letI M := (((g : d.AmbientGroup) : GL (Fin 7) d.val.Closure) :
      Matrix (Fin 7) (Fin 7) d.val.Closure)
    letI N := ((((d.fixedUnipotent x y z * g : d.FixedPoints) : d.AmbientGroup) :
      GL (Fin 7) d.val.Closure) : Matrix (Fin 7) (Fin 7) d.val.Closure)
    N 3 0 = M 3 0 + x * M 4 0 + y * M 5 0 + z * M 6 0 ∧
    N 4 0 = M 4 0 + (x : d.val.Closure) ^ 3 ^ (d.toSuzukiReeIndex.halfExponent + 1) * M 5 0 +
      ((x : d.val.Closure) * (x : d.val.Closure) ^ 3 ^ (d.toSuzukiReeIndex.halfExponent + 1) - y) *
        M 6 0 ∧
    N 5 0 = M 5 0 + x * M 6 0 ∧ N 6 0 = M 6 0 := by
  simp only [Subgroup.coe_mul, Units.val_mul, coe_fixedUnipotent, reeUnipotentMatrix_def,
    crossUnipotentMatrix_def, Matrix.mul_apply, Fin.sum_univ_seven, iterateFrobenius_def,
    ← pow_mul, ← pow_succ]
  simp

/-- For a Steinberg fixed point `g` outside the Borel subgroup of the Ree group, some unipotent
element `u` puts `n u g` in the Borel subgroup: it clears the entries of the first column at the
indices `3`, `4` and `5`, and then that column is a multiple of the last basis vector. -/
private theorem exists_fixedWeylRepresentative_mul_fixedUnipotent_mul_mem {g : d.FixedPoints}
    (hg : g ∉ d.fixedBorelSubgroup) :
    ∃ x y z, d.fixedWeylRepresentative * d.fixedUnipotent x y z * g ∈ d.fixedBorelSubgroup := by
  rw [mem_fixedBorelSubgroup_iff_apply_six_zero_eq_zero] at hg
  -- The first column of the matrix, with entries in the field with `q` elements.
  obtain ⟨v, hv⟩ : ∃ v : Fin 7 → d.val.fixedField, ∀ i, (v i : d.val.Closure) =
      (((g : d.AmbientGroup) : GL (Fin 7) d.val.Closure) :
        Matrix (Fin 7) (Fin 7) d.val.Closure) i 0 :=
    ⟨fun i ↦ ⟨_, d.coe_apply_mem_fixedField g i 0⟩, fun _ ↦ rfl⟩
  have hv6 : (v 6 : d.val.Closure) ≠ 0 := (hv 6).trans_ne hg
  -- Parameters clearing the entries of the first column at the indices `3`, `4` and `5`.
  let x : d.val.fixedField := -(v 5 / v 6)
  let y : d.val.fixedField :=
    x * x ^ 3 ^ (d.toSuzukiReeIndex.halfExponent + 1) +
      (v 4 + x ^ 3 ^ (d.toSuzukiReeIndex.halfExponent + 1) * v 5) / v 6
  let z : d.val.fixedField := -((v 3 + x * v 4 + y * v 5) / v 6)
  refine ⟨x, y, z, ?_⟩
  obtain ⟨h3, h4, h5, h6⟩ := d.coe_fixedUnipotent_mul_apply_zero x y z g
  -- The Weyl representative moves the first entry of the first column to the last place.
  rw [mul_assoc, mem_fixedBorelSubgroup_iff_apply_six_zero_eq_zero,
    coe_fixedWeylRepresentative_mul_apply, mul_eq_zero]
  refine Or.inr (apply_zero_eq_zero_of_g2SpecialIsogeny_map_eq_of_apply_six_zero_ne_zero
    d.two_ne_zero_closure (RingHom.injective _)
    (preservesG2Cross_of_mem_points (Subtype.property _)) (d.g2SpecialIsogeny_map_coe _)
    ?_ ?_ ?_ ?_ (by decide))
  · rw [h3, ← hv 3, ← hv 4, ← hv 5, ← hv 6]
    simp only [z]
    push_cast
    field_simp
    ring
  · rw [h4, ← hv 4, ← hv 5, ← hv 6]
    simp only [y]
    push_cast
    field_simp
    ring
  · rw [h5, ← hv 5, ← hv 6]
    simp only [x]
    push_cast
    field_simp
    ring
  · rwa [h6]

/-- **The big cell of the Ree group**: every Steinberg fixed point outside the Borel subgroup is
`u(x, y, z) n b` for a unipotent element `u(x, y, z)`, the Weyl representative `n` and an element
`b` of the Borel subgroup. -/
theorem exists_eq_fixedUnipotent_mul_fixedWeylRepresentative_mul {g : d.FixedPoints}
    (hg : g ∉ d.fixedBorelSubgroup) :
    ∃ x y z, ∃ b ∈ d.fixedBorelSubgroup,
      g = d.fixedUnipotent x y z * d.fixedWeylRepresentative * b := by
  obtain ⟨x, y, z, hb⟩ := d.exists_fixedWeylRepresentative_mul_fixedUnipotent_mul_mem hg
  refine ⟨-x, x * x ^ 3 ^ (d.toSuzukiReeIndex.halfExponent + 1) - y, -z, _, hb, ?_⟩
  rw [← fixedUnipotent_inv, mul_assoc, mul_assoc, ← mul_assoc d.fixedWeylRepresentative,
    fixedWeylRepresentative_mul_self, one_mul, inv_mul_cancel_left]

/-- A product `a n b` of the Weyl representative `n` of the Ree group with elements `a` and `b` of
the Borel subgroup does not lie in the Borel subgroup. -/
theorem mul_fixedWeylRepresentative_mul_notMem_fixedBorelSubgroup {a b : d.FixedPoints}
    (ha : a ∈ d.fixedBorelSubgroup) (hb : b ∈ d.fixedBorelSubgroup) :
    a * d.fixedWeylRepresentative * b ∉ d.fixedBorelSubgroup := fun h ↦
  d.fixedWeylRepresentative_notMem_fixedBorelSubgroup <|
    (Subgroup.mul_mem_cancel_left _ ha).mp ((Subgroup.mul_mem_cancel_right _ hb).mp h)

/-- An element `u(x, y, z) n b` of the big cell of the Ree group does not lie in the Borel
subgroup. -/
@[simp]
theorem fixedUnipotent_mul_fixedWeylRepresentative_mul_notMem_fixedBorelSubgroup
    (x y z : d.val.fixedField) {b : d.FixedPoints} (hb : b ∈ d.fixedBorelSubgroup) :
    d.fixedUnipotent x y z * d.fixedWeylRepresentative * b ∉ d.fixedBorelSubgroup :=
  d.mul_fixedWeylRepresentative_mul_notMem_fixedBorelSubgroup
    (d.fixedUnipotent_mem_fixedBorelSubgroup x y z) hb

/-- **The factors of an element of the big cell of the Ree group are unique**: an element `u` of
the unipotent subgroup and an element `b` of the Borel subgroup are determined by `u n b`, since
the unipotent subgroup meets `n B n⁻¹` trivially. -/
theorem mul_fixedWeylRepresentative_mul_inj {u u' b b' : d.FixedPoints}
    (hu : u ∈ d.fixedUnipotentSubgroup) (hu' : u' ∈ d.fixedUnipotentSubgroup)
    (hb : b ∈ d.fixedBorelSubgroup) (hb' : b' ∈ d.fixedBorelSubgroup) :
    u * d.fixedWeylRepresentative * b = u' * d.fixedWeylRepresentative * b' ↔
      u = u' ∧ b = b' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hp := Subgroup.mul_mul_injective_of_disjoint _ _
      d.disjoint_fixedUnipotentSubgroup_map_conj_fixedBorelSubgroup
      (a₁ := (⟨u, hu⟩, ⟨b, hb⟩)) (a₂ := (⟨u', hu'⟩, ⟨b', hb'⟩)) h
    exact ⟨congrArg (fun p ↦ (p.1 : d.FixedPoints)) hp,
      congrArg (fun p ↦ (p.2 : d.FixedPoints)) hp⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **The normal form of the big cell of the Ree group is unique**: the parameters of the
unipotent element and the element of the Borel subgroup are determined by `u(x, y, z) n b`. -/
@[simp]
theorem fixedUnipotent_mul_fixedWeylRepresentative_mul_inj {x y z x' y' z' : d.val.fixedField}
    {b b' : d.FixedPoints} (hb : b ∈ d.fixedBorelSubgroup) (hb' : b' ∈ d.fixedBorelSubgroup) :
    d.fixedUnipotent x y z * d.fixedWeylRepresentative * b =
        d.fixedUnipotent x' y' z' * d.fixedWeylRepresentative * b' ↔
      (x = x' ∧ y = y' ∧ z = z') ∧ b = b' := by
  rw [d.mul_fixedWeylRepresentative_mul_inj (d.fixedUnipotent_mem_fixedUnipotentSubgroup x y z)
    (d.fixedUnipotent_mem_fixedUnipotentSubgroup x' y' z') hb hb', d.fixedUnipotent_inj]

/-! ### The Bruhat decomposition -/

/-- **The rank-one Bruhat decomposition of the Ree group, with the unipotent subgroup**: every
Steinberg fixed point lies in the Borel subgroup `B` or in the double coset `U n B` of the Weyl
representative, where `U` is the unipotent subgroup. -/
theorem mem_fixedBorelSubgroup_or_mem_doubleCoset_fixedUnipotentSubgroup (g : d.FixedPoints) :
    g ∈ d.fixedBorelSubgroup ∨
      g ∈ DoubleCoset.doubleCoset d.fixedWeylRepresentative
        (d.fixedUnipotentSubgroup : Set d.FixedPoints) d.fixedBorelSubgroup := by
  refine (em _).imp_right fun hg ↦ ?_
  obtain ⟨x, y, z, b, hb, rfl⟩ := d.exists_eq_fixedUnipotent_mul_fixedWeylRepresentative_mul hg
  exact DoubleCoset.mem_doubleCoset.mpr
    ⟨_, d.fixedUnipotent_mem_fixedUnipotentSubgroup x y z, b, hb, rfl⟩

/-- **The double coset of the Weyl representative of the Ree group is the complement of the Borel
subgroup**: the Bruhat decomposition `G = B ⊔ B n B`. -/
theorem mem_doubleCoset_fixedWeylRepresentative_iff (g : d.FixedPoints) :
    g ∈ DoubleCoset.doubleCoset d.fixedWeylRepresentative d.fixedBorelSubgroup
        d.fixedBorelSubgroup ↔ g ∉ d.fixedBorelSubgroup := by
  refine ⟨fun h ↦ ?_, fun hg ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp h
    exact d.mul_fixedWeylRepresentative_mul_notMem_fixedBorelSubgroup ha hb
  · -- The double coset `U n B` lies in `B n B`.
    obtain ⟨u, hu, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp <|
      (d.mem_fixedBorelSubgroup_or_mem_doubleCoset_fixedUnipotentSubgroup g).resolve_left hg
    exact DoubleCoset.mem_doubleCoset.mpr
      ⟨u, d.fixedUnipotentSubgroup_le_fixedBorelSubgroup hu, b, hb, rfl⟩

/-- **The rank-one Bruhat decomposition of the Ree group**: every Steinberg fixed point lies in
the Borel subgroup `B` or in the double coset `B n B` of the Weyl representative. -/
theorem mem_fixedBorelSubgroup_or_mem_doubleCoset (g : d.FixedPoints) :
    g ∈ d.fixedBorelSubgroup ∨
      g ∈ DoubleCoset.doubleCoset d.fixedWeylRepresentative d.fixedBorelSubgroup
        d.fixedBorelSubgroup :=
  (em _).imp_right (d.mem_doubleCoset_fixedWeylRepresentative_iff g).mpr

/-! ### The order -/

/-- **The group of Steinberg fixed points of the Ree family has order `q³ (q³ + 1) (q - 1)`**: the
Borel subgroup has order `q³ (q - 1)` and the big cell is the product of the unipotent subgroup,
of order `q³`, and the Borel subgroup. -/
theorem natCard_fixedPoints :
    Nat.card d.FixedPoints =
      d.val.fieldOrder ^ 3 * (d.val.fieldOrder ^ 3 + 1) * (d.val.fieldOrder - 1) := by
  -- Lagrange, and the Bruhat decomposition with unique factors `G = B ⊔ U n B`.
  rw [d.fixedBorelSubgroup.card_eq_card_quotient_mul_card_subgroup,
    Subgroup.natCard_quotient_eq_one_add_natCard_of_mem_or_mem_doubleCoset
      d.fixedUnipotentSubgroup_le_fixedBorelSubgroup
      d.fixedWeylRepresentative_notMem_fixedBorelSubgroup
      d.mem_fixedBorelSubgroup_or_mem_doubleCoset_fixedUnipotentSubgroup
      fun _ hu _ hu' _ hb _ hb' h ↦ ((d.mul_fixedWeylRepresentative_mul_inj hu hu' hb hb').mp h).1,
    natCard_fixedUnipotentSubgroup, natCard_fixedBorelSubgroup]
  ring

end TauCeti.ReeG2LieIndex
