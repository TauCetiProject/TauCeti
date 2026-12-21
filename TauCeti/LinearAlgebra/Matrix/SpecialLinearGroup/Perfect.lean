/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.IsPerfect
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.FieldTheory.Finite.PowNeOne
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.FiniteQuotient

/-!
# Perfectness of special linear groups

Over a field containing a nonzero element whose square is not one, the special linear group
on any finite coordinate type is perfect. Conjugation by the determinant-one diagonal matrix
with entries `a` and `a⁻¹` rescales a transvection by `a²`. Every transvection is consequently
a commutator, and transvections generate the special linear group. The hypothesis holds over
every infinite field and every finite field with at least four elements; it excludes the
small-field exceptions in rank two. Even at `𝔽₃`, where `SL₂(𝔽₃)` is solvable rather than
perfect, `2 ≠ 0` makes every transvection a square, so `SL(ι, F)` has no subgroup of index `2`
over any field of characteristic other than `2`. Over every field `F`, the special linear group
has no nontrivial homomorphism to `Fˣ`: an infinite field gives a perfect group, and over a finite
field the order of `Fˣ` is invertible in `F`.

On three or more coordinates no hypothesis on the field is needed: for distinct `i`, `k`, `j` the
type-`A` commutator relation `⁅xᵢₖ(c), xₖⱼ(1)⁆ = xᵢⱼ(c)` exhibits every transvection as a
commutator, so the special linear group is perfect over every field.

The commutator calculation generalizes Mathlib's `Matrix.commutator_diag2_transvection`
and the perfectness statement generalizes `Matrix.SL2.commutator_eq_top` to arbitrary finite
coordinate types. Generation is reused from
`Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field`.

## Main results

* `Matrix.SpecialLinearGroup.commutator_eq_top`: perfectness over a field containing a nonzero
  element whose square is not one.
* `Matrix.SpecialLinearGroup.commutator_eq_top_of_four_le_natCard`: perfectness over a field with
  at least four elements.
* `Matrix.SpecialLinearGroup.isPerfect_of_infinite`: perfectness over an infinite field, as an
  instance.
* `Matrix.SpecialLinearGroup.commutator_eq_top_of_three_le_card`: perfectness on at least three
  coordinates over every field.
* `Subgroup.index_specialLinearGroup_ne_two`: absence of index-two subgroups over a field of
  characteristic other than `2`.
* `Matrix.SpecialLinearGroup.instSubsingletonMonoidHomUnits`: triviality of every homomorphism
  `SL(ι, F) →* Fˣ`, over every field.

## References

* J. S. Milne, *Algebraic Groups* (2017), §6d.
-/

public section

open scoped commutatorElement

namespace Matrix.SpecialLinearGroup

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] {i j : ι}

/-- Conjugation by the determinant-one two-coordinate diagonal matrix rescales a transvection
by `a²`, so its commutator has parameter `b * (a² - 1)`. -/
theorem commutatorElement_diag2n_transvection (hij : i ≠ j) (a : F) (ha : a ≠ 0)
    (b : F) :
    ⁅diag2n hij a ha, transvection hij b⁆ = transvection hij (b * (a ^ 2 - 1)) := by
  have hinv : (diag2n hij a ha)⁻¹ = diag2n hij a⁻¹ (inv_ne_zero ha) := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    simp only [coe_mul, diag2n_coe, diagonal_mul_diagonal, coe_one]
    apply diagonal_eq_one.mpr
    funext k
    split_ifs <;> simp_all
  have hconj : diag2n hij a ha * transvection hij b * (diag2n hij a ha)⁻¹ =
      transvection hij (a ^ 2 * b) := by
    rw [hinv]
    apply Subtype.ext
    simp only [coe_mul, diag2n_coe, transvection_coe]
    have hc := TauCeti.diagonal_mul_transvection_mul_diagonal (i := i) (j := j)
      (v := fun k ↦ if k = i then a else if k = j then a⁻¹ else 1)
      (w := fun k ↦ if k = i then a⁻¹ else if k = j then a⁻¹⁻¹ else 1)
      (by intro k; split_ifs <;> simp_all) b
    simpa [Matrix.transvection, hij, hij.symm, pow_two, mul_assoc, mul_comm, mul_left_comm]
      using hc
  rw [commutatorElement_def, hconj, transvection_inv, ← transvection_add]
  congr 1
  ring

/-- Every transvection is in the commutator subgroup if the field contains a nonzero element
whose square is not one. -/
theorem transvection_mem_commutator (hij : i ≠ j) {a : F}
    (ha : a ≠ 0) (hasq : a ^ 2 ≠ 1) (c : F) :
    transvection hij c ∈ commutator (SpecialLinearGroup ι F) := by
  have hc : c / (a ^ 2 - 1) * (a ^ 2 - 1) = c :=
    div_mul_cancel₀ c (sub_ne_zero.mpr hasq)
  rw [← hc, ← commutatorElement_diag2n_transvection hij a ha]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- The special linear group over a field with a nonzero element whose square is not one
is perfect, in every finite rank, including ranks zero and one. -/
theorem commutator_eq_top {a : F} (ha : a ≠ 0) (hasq : a ^ 2 ≠ 1) :
    commutator (SpecialLinearGroup ι F) = ⊤ := by
  apply le_antisymm le_top
  rw [← closure_range_toSpecialLinearGroup_eq_top_of_field (ι := ι) (K := F),
    Subgroup.closure_le]
  rintro _ ⟨⟨i, j, hij, c⟩, rfl⟩
  rw [TransvectionStruct.toSpecialLinearGroup_mk]
  exact transvection_mem_commutator hij ha hasq c

/-- The special linear group over a field with at least four elements is perfect, in every finite
rank. -/
theorem commutator_eq_top_of_four_le_natCard (hF : 4 ≤ Nat.card F) :
    commutator (SpecialLinearGroup ι F) = ⊤ :=
  have ⟨_, ha, hasq⟩ := TauCeti.FiniteField.exists_ne_zero_pow_ne_one two_ne_zero hF
  commutator_eq_top ha hasq

/-- The special linear group over an infinite field is perfect, in every finite rank: an
infinite field has an element outside `{0, 1, -1}`. -/
instance isPerfect_of_infinite [Infinite F] : Group.IsPerfect (SpecialLinearGroup ι F) := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset F)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  exact ⟨commutator_eq_top ha.1 (sq_ne_one_iff.mpr ha.2)⟩

/-- A transvection `xᵢⱼ(c)` is a commutator as soon as a third index `k` is available: it is
`⁅xᵢₖ(c), xₖⱼ(1)⁆`. -/
theorem transvection_mem_commutator_of_ne {A : Type*} [CommRing A] {k : ι} (hij : i ≠ j)
    (hik : i ≠ k) (hkj : k ≠ j) (c : A) :
    transvection hij c ∈ commutator (SpecialLinearGroup ι A) := by
  rw [← mul_one c, ← commutatorElement_transvection hik hkj hij]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- The special linear group on at least three coordinates is perfect over every field. -/
theorem commutator_eq_top_of_three_le_card (h : 3 ≤ Fintype.card ι) :
    commutator (SpecialLinearGroup ι F) = ⊤ := by
  apply le_antisymm le_top
  rw [← closure_range_toSpecialLinearGroup_eq_top_of_field (ι := ι) (K := F),
    Subgroup.closure_le]
  rintro _ ⟨⟨i, j, hij, c⟩, rfl⟩
  obtain ⟨k, hki, hkj⟩ :=
    ENat.exists_ne_ne_of_three_le (by simpa [ENat.card_eq_coe_fintype_card] using h) i j
  rw [TransvectionStruct.toSpecialLinearGroup_mk]
  exact transvection_mem_commutator_of_ne hij hki.symm hkj c

/-- **The special linear group has no nontrivial character with values in the units of its
field**, in every finite rank and over every field. Over an infinite field the group is perfect.
Over a finite field with `q` elements the unit group has `q - 1` elements, a number that is `-1`
in the field, so `MonoidHom.eq_one_of_specialLinearGroup_of_card_units_cast_ne_zero` applies. -/
instance instSubsingletonMonoidHomUnits : Subsingleton (SpecialLinearGroup ι F →* Fˣ) := by
  suffices h : ∀ ψ : SpecialLinearGroup ι F →* Fˣ, ψ = 1 from
    ⟨fun ψ ψ' ↦ (h ψ).trans (h ψ').symm⟩
  intro ψ
  cases finite_or_infinite F
  · have := Fintype.ofFinite F
    have hcard : (Nat.card Fˣ : F) ≠ 0 := by
      have h0 : (Nat.card F : F) = 0 := by
        rw [Nat.card_eq_fintype_card]
        exact Nat.cast_card_eq_zero F
      rw [Nat.card_eq_card_units_add_one, Nat.cast_add, Nat.cast_one,
        add_eq_zero_iff_eq_neg] at h0
      rw [h0]
      exact neg_ne_zero.mpr one_ne_zero
    ext g
    simpa using DFunLike.congr_fun
      (((Units.coeHom F).comp ψ).eq_one_of_specialLinearGroup_of_card_units_cast_ne_zero hcard) g
  · rw [← MonoidHom.ker_eq_top_iff, eq_top_iff, ← Group.IsPerfect.commutator_eq_top]
    exact Group.Abelianization.commutator_le_ker ψ

end Matrix.SpecialLinearGroup

namespace Subgroup

open Matrix Matrix.SpecialLinearGroup in
/-- Over a field of characteristic other than `2`, `SL(ι, F)` has no subgroup of index `2` (in
every finite rank, including `SL₂(𝔽₃)` where the group is solvable rather than perfect). -/
theorem index_specialLinearGroup_ne_two {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    [NeZero (2 : F)] (H : Subgroup (Matrix.SpecialLinearGroup ι F)) :
    H.index ≠ 2 := by
  -- Every transvection is the square of the half-parameter transvection, hence lies in `H`.
  intro hH
  have htop : H = ⊤ := by
    rw [eq_top_iff, ← closure_range_toSpecialLinearGroup_eq_top_of_field (ι := ι) (K := F),
      Subgroup.closure_le]
    rintro _ ⟨⟨i, j, hij, c⟩, rfl⟩
    rw [TransvectionStruct.toSpecialLinearGroup_mk]
    have hsq := H.sq_mem_of_index_two hH (transvection hij (c / 2))
    have h2 : (2 : ℕ) • (c / 2) = c := by rw [two_nsmul, add_halves]
    rwa [transvection_pow, h2] at hsq
  rw [htop, Subgroup.index_top] at hH
  omega

end Subgroup
