/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.Algebra.Module.Torsion.Free

/-!
# Free abelian groups

The free abelian group `FreeAddCommGroup α` is isomorphic to the group `α →₀ ℤ` of finitely
supported integer-valued functions (`FreeAddCommGroup.equivFinsupp`), so it has unique division:
`n • a = n • b` with `n ≠ 0` forces `a = b`. In particular it is torsion-free.

Mathlib identifies the free commutative group `FreeCommGroup α` with `FreeAddCommGroup α` in two
directions, by `FreeCommGroup.freeCommGroupEquivMultiplicative` and by the inverse of
`FreeAddCommGroup.freeAddCommGroupEquivAdditive`; these two identifications agree.

## Main results
* `FreeCommGroup.equivFinsupp` identifies the multiplicative group with finitely supported
  integer functions. `FreeCommGroup.equivFinsupp_of` sends each generator to its unit vector.

* `FreeAddCommGroup.instHasUniqueDiv`: a free abelian group has unique division.
* `FreeAddCommGroup.freeAddCommGroupEquivAdditive_symm_ofMul`: the two identifications of
  `FreeCommGroup α` with `FreeAddCommGroup α` agree.
* `FreeAddCommGroup.hasUniqueDiv_quotient_range_map`: for a map `g : α → β`, the quotient of
  `FreeAddCommGroup β` by the image of `FreeAddCommGroup α` has unique division, so it is
  torsion-free.
-/

public section

/-- A free abelian group has unique division: `n • a = n • b` with `n ≠ 0` forces `a = b`. -/
instance FreeAddCommGroup.instHasUniqueDiv {α : Type*} : HasUniqueDiv (FreeAddCommGroup α) :=
  (FreeAddCommGroup.equivFinsupp α).injective.hasUniqueDiv
    (FreeAddCommGroup.equivFinsupp α).toAddMonoidHom

/-- The two identifications of the free commutative group `FreeCommGroup α` with the free abelian
group `FreeAddCommGroup α` agree: the inverse of
`FreeAddCommGroup.freeAddCommGroupEquivAdditive` is `FreeCommGroup.freeCommGroupEquivMultiplicative`
written additively. -/
theorem FreeAddCommGroup.freeAddCommGroupEquivAdditive_symm_ofMul {α : Type*}
    (x : FreeCommGroup α) :
    freeAddCommGroupEquivAdditive.symm (Additive.ofMul x) =
      (FreeCommGroup.freeCommGroupEquivMultiplicative x).toAdd := by
  induction x using FreeCommGroup.induction_on with
  | one => simp
  | of i => simp
  | inv i h => simp [h]
  | mul x y hx hy => simp [hx, hy]

namespace FreeCommGroup

/-- Equivalence between `FreeCommGroup ι` and `Multiplicative (ι →₀ ℤ)`. -/
noncomputable def equivFinsupp (ι : Type*) : FreeCommGroup ι ≃* Multiplicative (ι →₀ ℤ) :=
  FreeCommGroup.freeCommGroupEquivMultiplicative.trans
    (AddEquiv.toMultiplicative (FreeAddCommGroup.equivFinsupp ι))

@[simp]
theorem equivFinsupp_of {ι : Type*} (i : ι) :
    equivFinsupp ι (FreeCommGroup.of i) = Multiplicative.ofAdd (Finsupp.single i 1) := by
  simp [equivFinsupp]

end FreeCommGroup

/-- For a map `g : α → β`, the quotient of `ℤ[β]` by the image of `ℤ[α]` has unique division,
so it is torsion-free: it embeds into `ℤ[β]` by sending the generators of points outside the range
of `g` to themselves and the others to zero. -/
instance FreeAddCommGroup.hasUniqueDiv_quotient_range_map {α β : Type*} (g : α → β) :
    HasUniqueDiv (FreeAddCommGroup β ⧸ (FreeAddCommGroup.map g).range) := by
  classical
  let R := (FreeAddCommGroup.map g).range
  let p : FreeAddCommGroup β →+ FreeAddCommGroup β :=
    FreeAddCommGroup.lift fun b ↦ if b ∈ Set.range g then 0 else FreeAddCommGroup.of b
  have hR : R ≤ p.ker := by
    rintro _ ⟨z, rfl⟩
    induction z using FreeAddCommGroup.induction_on with
    | zero => simp
    | of a => simp [p, FreeAddCommGroup.map_of_apply]
    | neg z hz => simpa using hz
    | add z z' hz hz' => simpa using add_mem hz hz'
  have hsub (z : FreeAddCommGroup β) : z - p z ∈ R := by
    induction z using FreeAddCommGroup.induction_on with
    | zero => simp
    | of b =>
      by_cases hb : b ∈ Set.range g
      · obtain ⟨a, rfl⟩ := hb
        exact ⟨FreeAddCommGroup.of a, by simp [p, FreeAddCommGroup.map_of_apply]⟩
      · have hp : p (FreeAddCommGroup.of b) = FreeAddCommGroup.of b := by
          simp only [p, FreeAddCommGroup.lift_apply_of, hb, ite_false]
        simp [hp]
    | neg z hz => simpa [neg_add_eq_sub] using neg_mem hz
    | add z z' hz hz' => simpa [add_sub_add_comm] using add_mem hz hz'
  let s := QuotientAddGroup.lift R p hR
  have hs : Function.Injective s := by
    refine (injective_iff_map_eq_zero s).2 fun x hx ↦ ?_
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine (QuotientAddGroup.eq_zero_iff z).2 ?_
    have hz : p z = 0 := by simpa [s, QuotientAddGroup.lift_mk] using hx
    simpa [s, hz] using hsub z
  exact hs.hasUniqueDiv s
