/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import TauCeti.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Algebra.Field.Equiv
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Set.Card
import TauCeti.LinearAlgebra.LinearIndependent.Automorphisms
import TauCeti.LinearAlgebra.LinearIndependent.TwoElements

/-!
# Multiple transitivity of the affine group

For a ring `K`, a `K`-module `V` and an affine space `P` over `V`, the group `P ≃ᵃ[K] P` of affine
automorphisms of `P` acts on `P` by evaluation (`AffineEquiv.applyMulAction`). This file proves
that the action is 2-pretransitive over a division ring, that it is 3-pretransitive over a ring
with two elements, and that it is not 3-pretransitive over a domain with at least three elements
when the module is torsion-free and `P` has at least four points. Transitivity is Mathlib's
`MulAction.IsMultiplyPretransitive`, which asks for no minimum number of points.

An affine automorphism is determined by its linear part and the image of one point, and the linear
part may be any linear automorphism of `V`. So the affine automorphisms carrying a point `a` to a
point `c` carry the other points `b` to the points `e (b -ᵥ a) +ᵥ c`, for `e` a linear automorphism.

* Over a division ring, the linear automorphisms are transitive on the nonzero vectors, so the
  affine group is 2-pretransitive.
* Over a ring with exactly two elements, which is the field with two elements, two distinct
  nonzero vectors are linearly independent, and the linear automorphisms are transitive on
  linearly independent pairs, so the affine group is 3-pretransitive.
* Over a domain `K` with at least three elements and a torsion-free `K`-module, for instance a
  vector space over a division ring with at least three elements, the line through two distinct
  points `a` and `b` has a third point, and an affine automorphism fixing `a` and `b` fixes it. So
  when `P` has at least four points the affine group is not 3-pretransitive. The bound is needed:
  the affine group of the field with three elements is the full symmetric group on its three
  points.

## Main results

* `TauCeti.isMultiplyPretransitive_two_affineEquiv`: over a division ring, the affine group of an
  affine space is 2-pretransitive.
* `TauCeti.isMultiplyPretransitive_three_affineEquiv_of_natCard_eq_two`: over a ring with two
  elements, the affine group of an affine space is 3-pretransitive.
* `TauCeti.isMultiplyPretransitive_three_affineEquiv_zmod_two`: the case of `ZMod 2`, as an
  instance.
* `TauCeti.not_isMultiplyPretransitive_three_affineEquiv`: over a domain with at least three
  elements, the affine group of an affine space with at least four points over a torsion-free
  module is not 3-pretransitive.

## References

* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, §2.8.
-/

public section

open MulAction

namespace TauCeti

variable {K V P : Type*} [AddCommGroup V]

/-- Over a division ring `K`, the group of affine automorphisms of an affine space `P` over a
`K`-vector space is 2-pretransitive on `P` (Mathlib's `MulAction.IsMultiplyPretransitive`, which
asks for no minimum number of points): it carries any two distinct points to any two distinct
points. -/
instance isMultiplyPretransitive_two_affineEquiv [DivisionRing K] [Module K V] [AddTorsor V P] :
    IsMultiplyPretransitive (P ≃ᵃ[K] P) P 2 := by
  rw [is_two_pretransitive_iff]
  intro a b c d hab hcd
  obtain ⟨e, he⟩ := exists_linearEquiv_apply_eq_of_ne_zero (K := K) (vsub_ne_zero.mpr hab.symm)
    (vsub_ne_zero.mpr hcd.symm)
  exact ⟨AffineEquiv.ofLinearEquiv e a c, by simp, by simp [he]⟩

/-- Over a ring `K` with exactly two elements, the group of affine automorphisms of an affine
space `P` over a `K`-module is 3-pretransitive on `P` (Mathlib's
`MulAction.IsMultiplyPretransitive`, which asks for no minimum number of points): it carries any
three distinct points to any three distinct points. -/
theorem isMultiplyPretransitive_three_affineEquiv_of_natCard_eq_two [Ring K] [Module K V]
    [AddTorsor V P] (hK : Nat.card K = 2) : IsMultiplyPretransitive (P ≃ᵃ[K] P) P 3 := by
  -- A ring with two elements is a field, which makes the theory of vector spaces available.
  -- `IsField.toField` extends the given ring structure, so `Module K V` is unchanged.
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite K
  let : Field K := ((ZMod.ringEquivOfPrime K Nat.prime_two
    (by rw [← Nat.card_eq_fintype_card, hK])).symm.toMulEquiv.isField (Field.toIsField _)).toField
  obtain ⟨a⟩ := AddTorsor.nonempty (G := V) (P := P)
  have key (b c : SubMulAction.ofStabilizer (P ≃ᵃ[K] P) a) (hbc : b ≠ c) :
      LinearIndependent K ![(b : P) -ᵥ a, (c : P) -ᵥ a] :=
    .pair_of_natCard_eq_two hK (vsub_ne_zero.mpr b.property) (vsub_ne_zero.mpr c.property)
      fun h ↦ hbc (Subtype.ext (vsub_left_injective a h))
  -- It is enough that the stabilizer of `a` is 2-pretransitive on the other points.
  rw [SubMulAction.ofStabilizer.isMultiplyPretransitive (a := a), is_two_pretransitive_iff]
  intro b c b' c' hbc hbc'
  obtain ⟨e, he⟩ := (key b c hbc).exists_linearEquiv_apply_eq (key b' c' hbc')
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at he
  refine ⟨(affineEquivStabilizerMulEquiv K a).symm e, Subtype.ext ?_, Subtype.ext ?_⟩ <;>
    simp [Subgroup.smul_def, he]

/-- The group of affine automorphisms of an affine space `P` over a `ZMod 2`-module is
3-pretransitive on `P`. -/
instance isMultiplyPretransitive_three_affineEquiv_zmod_two [Module (ZMod 2) V] [AddTorsor V P] :
    IsMultiplyPretransitive (P ≃ᵃ[ZMod 2] P) P 3 :=
  isMultiplyPretransitive_three_affineEquiv_of_natCard_eq_two (Nat.card_zmod 2)

/-- Over a domain `K` with at least three elements, the group of affine automorphisms of an affine
space `P` with at least four points over a torsion-free `K`-module is not 3-pretransitive on `P`.
This covers every vector space over a division ring with at least three elements. -/
theorem not_isMultiplyPretransitive_three_affineEquiv [Ring K] [IsDomain K] [Module K V]
    [Module.IsTorsionFree K V] [AddTorsor V P] (hK : 3 ≤ ENat.card K) (hP : 4 ≤ ENat.card P) :
    ¬ IsMultiplyPretransitive (P ≃ᵃ[K] P) P 3 := by
  classical
  obtain ⟨r, hr0, hr1⟩ := ENat.exists_ne_ne_of_three_le hK 0 1
  obtain ⟨a⟩ := AddTorsor.nonempty (G := V) (P := P)
  obtain ⟨b, hb, -⟩ := ENat.exists_ne_ne_of_three_le (le_trans (by norm_num) hP) a a
  -- The line through `a` and `b` has a third point `AffineMap.lineMap a b r`; let `d` be a fourth
  -- point of `P`.
  have hca : AffineMap.lineMap a b r ≠ a := by simp [hb.symm, hr0]
  have hcb : AffineMap.lineMap a b r ≠ b := by simp [hb.symm, hr1]
  obtain ⟨d, hd⟩ := Finset.exists_notMem_of_card_lt_enatCard (s := {a, b, AffineMap.lineMap a b r})
    ((Nat.cast_le.mpr Finset.card_le_three).trans_lt (lt_of_lt_of_le (by norm_num) hP))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  -- An affine automorphism fixing `a` and `b` fixes every point of the line through them, but
  -- one of them would have to carry the third point to `d`.
  intro h
  rw [SubMulAction.ofStabilizer.isMultiplyPretransitive (a := a), is_two_pretransitive_iff] at h
  obtain ⟨g, hgb, hgd⟩ := h (a := ⟨b, hb⟩) (b := ⟨AffineMap.lineMap a b r, hca⟩) (c := ⟨b, hb⟩)
    (d := ⟨d, hd.1⟩) (Subtype.coe_ne_coe.mp hcb.symm) (Subtype.coe_ne_coe.mp (Ne.symm hd.2.1))
  have hga : (g : P ≃ᵃ[K] P) a = a :=
    (AffineEquiv.smul_def _ a).symm.trans (mem_stabilizer_iff.mp g.property)
  have hgb' : (g : P ≃ᵃ[K] P) b = b := by simpa [Subgroup.smul_def, Subtype.ext_iff] using hgb
  refine hd.2.2 ((Subtype.ext_iff.mp hgd).symm.trans ?_)
  simp [Subgroup.smul_def, hga, hgb']

end TauCeti
