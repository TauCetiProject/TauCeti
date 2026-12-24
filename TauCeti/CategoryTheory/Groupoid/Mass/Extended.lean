/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import TauCeti.CategoryTheory.Groupoid.Mass.Basic

import TauCeti.CategoryTheory.Aut.Basic
import TauCeti.CategoryTheory.IsomorphismClasses

/-!
# The extended mass of a groupoid

The mass `∑_{[x]} 1 / #Aut x` of a category with infinitely many isomorphism classes is an infinite
sum of nonnegative terms. The rational number `TauCeti.groupoidMass` is a finite sum, and has a junk
value in that case. This file defines the mass as an element of `ℝ≥0∞`, where the sum always makes
sense: `TauCeti.groupoidEMass`. An object with infinitely many automorphisms contributes `0`. For
example the groupoid of vector bundles of fixed rank and degree on a curve over a finite field has
infinitely many isomorphism classes in rank at least two, and its mass is an infinite sum.

## Main declarations

* `TauCeti.groupoidEMass`: the mass of a category, in `ℝ≥0∞`.
* `TauCeti.groupoidEMass_eq_tsum`: the mass is the sum of `1 / #Aut (s i)` over any family `s` of
  objects meeting every isomorphism class exactly once.
* `TauCeti.groupoidEMass_eq_ofReal`: for finitely many isomorphism classes this is
  `TauCeti.groupoidMass`.
* `CategoryTheory.Equivalence.groupoidEMass_eq`: equivalent categories have the same mass.
* `TauCeti.groupoidEMass_eq_tsum_mul`: the mass of a category whose objects are, uniquely up to
  isomorphism, built from pairs of objects of two other categories.
-/

public section

open CategoryTheory Function
open scoped ENNReal

universe v₁ v₂ u₁ u₂

namespace TauCeti

variable (C : Type u₁) [Category.{v₁} C]

/-- The **extended mass** of a category: the sum in `ℝ≥0∞`, over the isomorphism classes of objects,
of the inverse of the order of the automorphism group of a representative. An object with infinitely
many automorphisms contributes `0`. -/
noncomputable def groupoidEMass : ℝ≥0∞ :=
  ∑' c : _root_.Quotient (isIsomorphicSetoid C),
    Quotient.lift (s := isIsomorphicSetoid C) (fun x ↦ (ENat.card (Aut x) : ℝ≥0∞)⁻¹)
      (fun _ _ h ↦ by rw [ENat.card_congr (Aut.autMulEquivOfIso h.some).toEquiv]) c

variable {C}

/-- The extended mass is the sum of `1 / #Aut (s i)` over any family `s` of objects which meets
every isomorphism class exactly once. -/
theorem groupoidEMass_eq_tsum {ι : Type*} (s : ι → C)
    (hs : Bijective fun i ↦ (⟦s i⟧ : _root_.Quotient (isIsomorphicSetoid C))) :
    groupoidEMass C = ∑' i, (ENat.card (Aut (s i)) : ℝ≥0∞)⁻¹ := by
  rw [groupoidEMass, ← (Equiv.ofBijective _ hs).tsum_eq]
  simp only [Equiv.ofBijective_apply, Quotient.lift_mk]

/-- A category without objects has extended mass zero. -/
@[simp]
theorem groupoidEMass_of_isEmpty [IsEmpty C] : groupoidEMass C = 0 := by
  rw [groupoidEMass_eq_tsum (ι := Empty) nofun ⟨nofun, fun q ↦ isEmptyElim q.out⟩, tsum_empty]

/-- The extended mass is the sum of `1 / #Aut x` over chosen representatives `x` of the isomorphism
classes. -/
theorem groupoidEMass_eq_tsum_out :
    groupoidEMass C = ∑' c : _root_.Quotient (isIsomorphicSetoid C),
      (ENat.card (Aut c.out) : ℝ≥0∞)⁻¹ :=
  groupoidEMass_eq_tsum Quotient.out (by convert bijective_id; exact Quotient.out_eq _)

/-- For a category with finitely many isomorphism classes, the extended mass is the mass. -/
theorem groupoidEMass_eq_ofReal [Finite (_root_.Quotient (isIsomorphicSetoid C))] :
    groupoidEMass C = ENNReal.ofReal (groupoidMass C : ℝ) := by
  have := Fintype.ofFinite (_root_.Quotient (isIsomorphicSetoid C))
  rw [groupoidEMass_eq_tsum_out, tsum_fintype, groupoidMass_eq_finsum_out,
    finsum_eq_sum_of_fintype, ← Rat.coe_castHom, map_sum,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by simp only [map_inv₀, map_natCast]; positivity]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Rat.coe_castHom]
  cases finite_or_infinite (Aut c.out)
  · rw [ENat.card_eq_coe_natCard, Rat.cast_inv, Rat.cast_natCast,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Nat.card_pos), ENNReal.ofReal_natCast]
    simp
  · simp

/-- **Masses from decompositions.** Suppose that every object of `C` is isomorphic to some
`s i x y`, with `x : D i` and `y : E i`, that `i` and the isomorphism classes of `x` and `y` are
determined by it, and that `1 / #Aut (s i x y) = w i / (#Aut x * #Aut y)`. Then the mass of `C` is
`∑_i w i * mass (D i) * mass (E i)`. -/
theorem groupoidEMass_eq_tsum_mul {ι : Type*} {D : ι → Type u₂} {E : ι → Type*}
    [∀ i, Category.{v₂} (D i)] [∀ i, Category* (E i)] (s : ∀ i, D i → E i → C)
    (hs : ∀ z, ∃ i x y, Nonempty (z ≅ s i x y))
    (hindex : ∀ i x y j x' y', Nonempty (s i x y ≅ s j x' y') → i = j)
    (hiso : ∀ i x y x' y', Nonempty (s i x y ≅ s i x' y') ↔ Nonempty (x ≅ x') ∧ Nonempty (y ≅ y'))
    (w : ι → ℝ≥0∞) (haut : ∀ i x y, (ENat.card (Aut (s i x y)) : ℝ≥0∞)⁻¹ =
      w i * ((ENat.card (Aut x) : ℝ≥0∞)⁻¹ * (ENat.card (Aut y) : ℝ≥0∞)⁻¹)) :
    groupoidEMass C = ∑' i, w i * (groupoidEMass (D i) * groupoidEMass (E i)) := by
  let t : (Σ i, _root_.Quotient (isIsomorphicSetoid (D i)) ×
      _root_.Quotient (isIsomorphicSetoid (E i))) → C := fun p ↦ s p.1 p.2.1.out p.2.2.out
  have ht : Bijective fun p ↦ (⟦t p⟧ : _root_.Quotient (isIsomorphicSetoid C)) := by
    refine ⟨fun ⟨i, x, y⟩ ⟨j, x', y'⟩ h ↦ ?_, fun q ↦ ?_⟩
    · have h := _root_.Quotient.exact h
      obtain rfl := hindex _ _ _ _ _ _ h
      obtain ⟨hx, hy⟩ := (hiso _ _ _ _ _).mp h
      obtain rfl : x = x' := _root_.Quotient.out_equiv_out.mp hx
      obtain rfl : y = y' := _root_.Quotient.out_equiv_out.mp hy
      rfl
    · induction q using _root_.Quotient.inductionOn with
      | h z =>
        obtain ⟨i, x, y, ⟨e⟩⟩ := hs z
        obtain ⟨e'⟩ := (hiso i _ _ x y).mpr ⟨_root_.Quotient.mk_out (s := isIsomorphicSetoid _) x,
          _root_.Quotient.mk_out (s := isIsomorphicSetoid _) y⟩
        exact ⟨⟨i, ⟦x⟧, ⟦y⟧⟩, _root_.Quotient.sound ⟨e' ≪≫ e.symm⟩⟩
  rw [groupoidEMass_eq_tsum t ht,
    tsum_sigma fun i p ↦ (ENat.card (Aut (t ⟨i, p⟩)) : ℝ≥0∞)⁻¹]
  refine tsum_congr fun i ↦ ?_
  rw [groupoidEMass_eq_tsum_out, groupoidEMass_eq_tsum_out, ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_left,
    tsum_prod (f := fun x y ↦ (ENat.card (Aut (t ⟨i, x, y⟩)) : ℝ≥0∞)⁻¹)]
  refine tsum_congr fun x ↦ ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun y ↦ haut _ _ _

end TauCeti

namespace CategoryTheory.Equivalence

open TauCeti

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Equivalent categories have the same extended mass. -/
theorem groupoidEMass_eq (e : C ≌ D) : groupoidEMass C = groupoidEMass D := by
  have hs : Bijective fun c : _root_.Quotient (isIsomorphicSetoid C) ↦
      (⟦e.functor.obj c.out⟧ : _root_.Quotient (isIsomorphicSetoid D)) := by
    convert e.isomorphismClassesEquiv.bijective with c
    rw [← isomorphismClassesEquiv_mk, Quotient.out_eq]
  rw [groupoidEMass_eq_tsum _ hs, groupoidEMass_eq_tsum_out]
  exact tsum_congr fun c ↦ by
    rw [ENat.card_congr (e.fullyFaithfulFunctor.autMulEquivOfFullyFaithful c.out).toEquiv]

end CategoryTheory.Equivalence
