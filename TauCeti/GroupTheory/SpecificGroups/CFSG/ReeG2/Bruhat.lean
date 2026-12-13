/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.ReeG2.Borel
public import Mathlib.GroupTheory.DoubleCoset
import TauCeti.Algebra.Lie.G2.ShortRoot.CrossProduct.TwistedFixedPoint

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

/-- An element `u(x, y, z) n b` of the big cell of the Ree group does not lie in the Borel
subgroup. -/
theorem fixedUnipotent_mul_fixedWeylRepresentative_mul_notMem_fixedBorelSubgroup
    (x y z : d.val.fixedField) {b : d.FixedPoints} (hb : b ∈ d.fixedBorelSubgroup) :
    d.fixedUnipotent x y z * d.fixedWeylRepresentative * b ∉ d.fixedBorelSubgroup := fun h ↦
  d.fixedWeylRepresentative_notMem_fixedBorelSubgroup <|
    (Subgroup.mul_mem_cancel_left _ (d.fixedUnipotent_mem_fixedBorelSubgroup x y z)).mp
      ((Subgroup.mul_mem_cancel_right _ hb).mp h)

/-- **The normal form of the big cell of the Ree group is unique**: the parameters of the
unipotent element and the element of the Borel subgroup are determined by `u(x, y, z) n b`. -/
theorem fixedUnipotent_mul_fixedWeylRepresentative_mul_inj {x y z x' y' z' : d.val.fixedField}
    {b b' : d.FixedPoints} (hb : b ∈ d.fixedBorelSubgroup) (hb' : b' ∈ d.fixedBorelSubgroup) :
    d.fixedUnipotent x y z * d.fixedWeylRepresentative * b =
        d.fixedUnipotent x' y' z' * d.fixedWeylRepresentative * b' ↔
      (x = x' ∧ y = y' ∧ z = z') ∧ b = b' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- The quotient of the unipotent elements lies in `U` and in `n B n⁻¹`, so it is trivial.
    have hu : (d.fixedUnipotent x' y' z')⁻¹ * d.fixedUnipotent x y z =
        d.fixedWeylRepresentative * (b' * b⁻¹) * d.fixedWeylRepresentative⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, eq_comm, ← mul_assoc, mul_inv_eq_iff_eq_mul, ← mul_assoc,
        ← mul_assoc, mul_inv_eq_iff_eq_mul, h]
    have h1 := Subgroup.disjoint_def.mp
      d.disjoint_fixedUnipotentSubgroup_map_conj_fixedBorelSubgroup
      (mul_mem (inv_mem (d.fixedUnipotent_mem_fixedUnipotentSubgroup x' y' z'))
        (d.fixedUnipotent_mem_fixedUnipotentSubgroup x y z))
      (hu ▸ Subgroup.mem_map_of_mem _ (mul_mem hb' (inv_mem hb)))
    rw [inv_mul_eq_one] at h1
    rw [← h1] at h
    exact ⟨d.fixedUnipotent_inj.mp h1.symm, mul_left_cancel h⟩
  · rintro ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    rfl

/-! ### The Bruhat decomposition -/

/-- **The double coset of the Weyl representative of the Ree group is the complement of the Borel
subgroup**: the Bruhat decomposition `G = B ⊔ B n B`. -/
theorem mem_doubleCoset_fixedWeylRepresentative_iff (g : d.FixedPoints) :
    g ∈ DoubleCoset.doubleCoset d.fixedWeylRepresentative d.fixedBorelSubgroup
        d.fixedBorelSubgroup ↔ g ∉ d.fixedBorelSubgroup := by
  refine ⟨fun h hg ↦ ?_, fun hg ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp h
    exact d.fixedWeylRepresentative_notMem_fixedBorelSubgroup <|
      (Subgroup.mul_mem_cancel_left _ ha).mp ((Subgroup.mul_mem_cancel_right _ hb).mp hg)
  · obtain ⟨x, y, z, b, hb, rfl⟩ := d.exists_eq_fixedUnipotent_mul_fixedWeylRepresentative_mul hg
    exact DoubleCoset.mem_doubleCoset.mpr
      ⟨_, d.fixedUnipotent_mem_fixedBorelSubgroup x y z, b, hb, rfl⟩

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
  let e : d.fixedBorelSubgroup ⊕
      (d.val.fixedField × d.val.fixedField × d.val.fixedField) × d.fixedBorelSubgroup →
        d.FixedPoints :=
    Sum.elim (↑) fun p ↦ d.fixedUnipotent p.1.1 p.1.2.1 p.1.2.2 * d.fixedWeylRepresentative * p.2
  have he : Function.Bijective e := by
    refine ⟨?_, fun g ↦ ?_⟩
    · rintro (b | ⟨p, b⟩) (b' | ⟨p', b'⟩) h <;> simp only [e, Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact absurd b.property (h ▸
          d.fixedUnipotent_mul_fixedWeylRepresentative_mul_notMem_fixedBorelSubgroup _ _ _
            b'.property)
      · exact absurd b'.property (h ▸
          d.fixedUnipotent_mul_fixedWeylRepresentative_mul_notMem_fixedBorelSubgroup _ _ _
            b.property)
      · obtain ⟨⟨h1, h2, h3⟩, h4⟩ :=
          (d.fixedUnipotent_mul_fixedWeylRepresentative_mul_inj b.property b'.property).mp h
        exact congrArg Sum.inr (Prod.ext (Prod.ext h1 (Prod.ext h2 h3)) (Subtype.ext h4))
    · by_cases hg : g ∈ d.fixedBorelSubgroup
      · exact ⟨.inl ⟨g, hg⟩, rfl⟩
      · obtain ⟨x, y, z, b, hb, rfl⟩ :=
          d.exists_eq_fixedUnipotent_mul_fixedWeylRepresentative_mul hg
        exact ⟨.inr ((x, y, z), ⟨b, hb⟩), rfl⟩
  have : Finite d.fixedBorelSubgroup := Nat.finite_of_card_ne_zero <| by
    rw [natCard_fixedBorelSubgroup]
    exact mul_ne_zero (pow_ne_zero _ d.val.fieldOrder_pos.ne')
      (Nat.sub_ne_zero_of_lt d.val.val.one_lt_fieldOrder)
  rw [← Nat.card_congr (Equiv.ofBijective e he), Nat.card_sum, Nat.card_prod, Nat.card_prod,
    Nat.card_prod, d.val.card_fixedField, natCard_fixedBorelSubgroup]
  ring

end TauCeti.ReeG2LieIndex
