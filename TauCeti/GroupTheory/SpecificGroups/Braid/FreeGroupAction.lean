/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
public import TauCeti.GroupTheory.SpecificGroups.Braid.Hurwitz
import Mathlib.Data.List.FinRange
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Group

/-!
# Half twists and the action of the braid group on the free group

Let `x_0, ..., x_(n-1)` be the free generators of `F_n = FreeGroup (Fin n)`. The algebraic half
twist at the index `i` is the endomorphism `halfTwistHom i` of `F_n`:

`x_i ↦ x_(i+1)`, `x_(i+1) ↦ x_(i+1) x_i x_(i+1)⁻¹`, `x_j ↦ x_j` for `j ≠ i, i + 1`.

These endomorphisms are automorphisms and satisfy the braid relations, so `σ_i ↦ halfTwistHom i`
defines a homomorphism `halfTwistRep n : BraidGroup n →* MulAut (FreeGroup (Fin n))`. Every braid
fixes the boundary word `x_(n-1) ⋯ x_0`, and on `F_2` the square of the half twist is the
conjugation by `x_1 x_0`.

The intended geometric interpretation is as follows. The generators are the meridians about the
marked points of a disc, read from a base point on the boundary below the points, and
`halfTwistHom i` is the action of the counterclockwise half twist that exchanges the marked points
`i` and `i + 1`. Then the conjugation by `x_1 x_0` on `F_2` is the action of the twist about the
boundary of the disc. This file does not prove this identification: it proves only the algebraic
statements below.

The relations come from the Hurwitz action of `TauCeti.BraidGroup.Hurwitz`: precomposition with
`halfTwistHom i`, on homomorphisms out of `F_n` written as `FreeGroup.lift (s ∘ Fin.rev)`, is the
Hurwitz move at the reversed index `i.rev` on the tuple `s`.

## Main definitions

* `TauCeti.BraidGroup.halfTwistHom i`: the half-twist endomorphism of `FreeGroup (Fin n)`.
* `TauCeti.BraidGroup.halfTwistEquiv i`: the half twist as an automorphism.
* `TauCeti.BraidGroup.halfTwistRep n`: the homomorphism
  `BraidGroup n →* MulAut (FreeGroup (Fin n))` sending `σ_i` to the half twist.

## Main statements

* `TauCeti.BraidGroup.lift_comp_rev_comp_halfTwistHom`: precomposition with a half twist is the
  Hurwitz move at the reversed index.
* `TauCeti.BraidGroup.halfTwistHom_comp_comm` and `TauCeti.BraidGroup.halfTwistHom_braid`: the
  braid relations.
* `TauCeti.BraidGroup.exists_braidGroup_hom_halfTwistHom`: the half-twist endomorphisms are the
  images of the elementary braids under a homomorphism `BraidGroup n →* MulAut (FreeGroup (Fin n))`.
* `TauCeti.BraidGroup.halfTwistRep_apply_prod_map_of_reverse_finRange`: every braid fixes the
  boundary word `x_(n-1) ⋯ x_0`.
* `TauCeti.BraidGroup.halfTwistRep_sigma_sq_two`: on `F_2`, the square of the half twist is the
  conjugation by `x_1 x_0`.

## References

* J. S. Birman, *Braids, links, and mapping class groups*, Ann. of Math. Stud. 82, Princeton, 1974.
-/

public section

namespace TauCeti

namespace BraidGroup

variable {n : ℕ}

/-- The algebraic half twist at the index `i`: the endomorphism of the free group `F_n` with
`x_i ↦ x_(i+1)`, `x_(i+1) ↦ x_(i+1) x_i x_(i+1)⁻¹`, other generators fixed. Its intended
geometric interpretation, which this file does not prove, is the action of the counterclockwise
half twist `H_i` that exchanges the marked points `i` and `i + 1` of a disc (base point on the
boundary below the marked points, counterclockwise meridians, words read as paths from left to
right). -/
def halfTwistHom {n : ℕ} (i : Fin (n - 1)) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun j =>
    if j.val = i.val then FreeGroup.of ⟨i.val + 1, by omega⟩
    else if j.val = i.val + 1 then
      FreeGroup.of j * FreeGroup.of ⟨i.val, by omega⟩ * (FreeGroup.of j)⁻¹
    else FreeGroup.of j

/-- The half twist sends `x_i` to `x_(i+1)`. -/
@[simp]
theorem halfTwistHom_of_strand (i : Fin (n - 1)) :
    halfTwistHom i (FreeGroup.of (strand i)) = FreeGroup.of (strandSucc i) := by
  simp [halfTwistHom, mk_eq_strandSucc]

/-- The half twist sends `x_(i+1)` to `x_(i+1) x_i x_(i+1)⁻¹`. -/
@[simp]
theorem halfTwistHom_of_strandSucc (i : Fin (n - 1)) :
    halfTwistHom i (FreeGroup.of (strandSucc i)) =
      FreeGroup.of (strandSucc i) * FreeGroup.of (strand i) * (FreeGroup.of (strandSucc i))⁻¹ := by
  simp [halfTwistHom, mk_eq_strand]

/-- The half twist fixes the generators other than `x_i` and `x_(i+1)`. -/
@[simp]
theorem halfTwistHom_of_ne (i : Fin (n - 1)) {j : Fin n} (h₁ : j ≠ strand i)
    (h₂ : j ≠ strandSucc i) : halfTwistHom i (FreeGroup.of j) = FreeGroup.of j := by
  have h₁' : (j : ℕ) ≠ i := fun h ↦ h₁ (Fin.ext (by rw [h, val_strand]))
  have h₂' : (j : ℕ) ≠ i + 1 := fun h ↦ h₂ (Fin.ext (by rw [h, val_strandSucc]))
  simp [halfTwistHom, h₁', h₂']

/-- The half twist as an automorphism of `F_n`; its inverse sends `x_(i+1)` to `x_i` and `x_i` to
`x_i⁻¹ x_(i+1) x_i`. -/
def halfTwistEquiv (i : Fin (n - 1)) : MulAut (FreeGroup (Fin n)) :=
  MonoidHom.toMulEquiv (halfTwistHom i)
    (FreeGroup.lift fun j ↦
      if j = strand i then
        (FreeGroup.of (strand i))⁻¹ * FreeGroup.of (strandSucc i) * FreeGroup.of (strand i)
      else if j = strandSucc i then FreeGroup.of (strand i) else FreeGroup.of j)
    (FreeGroup.ext_hom _ _ fun k ↦ by
      by_cases h₁ : k = strand i
      · subst h₁; simp [(strand_ne_strandSucc _).symm, mul_assoc]
      by_cases h₂ : k = strandSucc i
      · subst h₂; simp [(strand_ne_strandSucc _).symm, mul_assoc]
      · simp [h₁, h₂])
    (FreeGroup.ext_hom _ _ fun k ↦ by
      by_cases h₁ : k = strand i
      · subst h₁; simp [mul_assoc]
      by_cases h₂ : k = strandSucc i
      · subst h₂; simp [(strand_ne_strandSucc _).symm]
      · simp [h₁, h₂])

/-- The automorphism `halfTwistEquiv i` applies `halfTwistHom i`. -/
@[simp]
theorem halfTwistEquiv_apply (i : Fin (n - 1)) (x : FreeGroup (Fin n)) :
    halfTwistEquiv i x = halfTwistHom i x := by
  simp [halfTwistEquiv]

/-- The underlying endomorphism of `halfTwistEquiv i` is `halfTwistHom i`. -/
@[simp]
theorem coe_halfTwistEquiv (i : Fin (n - 1)) :
    (halfTwistEquiv i : FreeGroup (Fin n) →* FreeGroup (Fin n)) = halfTwistHom i :=
  MonoidHom.ext fun x ↦ by simp

/-- The inverse half twist sends `x_i` to `x_i⁻¹ x_(i+1) x_i`. -/
@[simp]
theorem halfTwistEquiv_symm_of_strand (i : Fin (n - 1)) :
    (halfTwistEquiv i).symm (FreeGroup.of (strand i)) =
      (FreeGroup.of (strand i))⁻¹ * FreeGroup.of (strandSucc i) * FreeGroup.of (strand i) := by
  simp [halfTwistEquiv]

/-- The inverse half twist sends `x_(i+1)` to `x_i`. -/
@[simp]
theorem halfTwistEquiv_symm_of_strandSucc (i : Fin (n - 1)) :
    (halfTwistEquiv i).symm (FreeGroup.of (strandSucc i)) = FreeGroup.of (strand i) := by
  simp [halfTwistEquiv, (strand_ne_strandSucc i).symm]

/-- The inverse half twist fixes the generators other than `x_i` and `x_(i+1)`. -/
@[simp]
theorem halfTwistEquiv_symm_of_ne (i : Fin (n - 1)) {j : Fin n} (h₁ : j ≠ strand i)
    (h₂ : j ≠ strandSucc i) : (halfTwistEquiv i).symm (FreeGroup.of j) = FreeGroup.of j := by
  simp [halfTwistEquiv, h₁, h₂]

section Hurwitz

variable {G : Type*} [Group G]

/-- Precomposition with the half twist `halfTwistHom i`, on the homomorphism out of `F_n` that
sends `x_j` to `s (Fin.rev j)`, is the Hurwitz move at the reversed index `i.rev` on `s`. -/
theorem lift_comp_rev_comp_halfTwistHom (s : Fin n → G) (i : Fin (n - 1)) :
    (FreeGroup.lift (s ∘ Fin.rev)).comp (halfTwistHom i) =
      FreeGroup.lift (hurwitzMove i.rev s ∘ Fin.rev) := by
  refine FreeGroup.ext_hom _ _ fun k ↦ ?_
  by_cases h₁ : k = strand i
  · subst h₁
    simp [← strand_rev, ← strandSucc_rev]
  by_cases h₂ : k = strandSucc i
  · subst h₂
    simp [← strand_rev, ← strandSucc_rev]
  · simp [h₁, h₂]

end Hurwitz

/-- Reading the generators through `Fin.rev` twice gives the identity of `F_n`. -/
private theorem lift_of_comp_rev_comp_rev :
    FreeGroup.lift ((FreeGroup.of ∘ Fin.rev) ∘ Fin.rev) = MonoidHom.id (FreeGroup (Fin n)) :=
  FreeGroup.ext_hom _ _ fun k ↦ by simp

/-- The half twist on the generators listed in decreasing order is the Hurwitz move at the
reversed index. -/
theorem halfTwistHom_comp_of_comp_rev (i : Fin (n - 1)) :
    ⇑(halfTwistHom i) ∘ (FreeGroup.of ∘ Fin.rev) =
      hurwitzMoveFun i.rev (FreeGroup.of ∘ Fin.rev) := by
  have h := lift_comp_rev_comp_halfTwistHom (FreeGroup.of ∘ Fin.rev) i
  rw [lift_of_comp_rev_comp_rev, MonoidHom.id_comp] at h
  funext p
  simp [h]

/-- Half twists at indices two or more apart commute. -/
theorem halfTwistHom_comp_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    (halfTwistHom i).comp (halfTwistHom j) = (halfTwistHom j).comp (halfTwistHom i) := by
  have h' : (i.rev : ℕ) + 2 ≤ j.rev ∨ (j.rev : ℕ) + 2 ≤ i.rev := by
    simp only [Fin.val_rev]
    omega
  have key := congrArg (fun π : Equiv.Perm (Fin n → FreeGroup (Fin n)) ↦
    FreeGroup.lift (π (FreeGroup.of ∘ Fin.rev) ∘ Fin.rev)) (hurwitzMove_comm h')
  simp only [Equiv.Perm.mul_apply, ← lift_comp_rev_comp_halfTwistHom,
    lift_of_comp_rev_comp_rev, MonoidHom.id_comp] at key
  exact key.symm

/-- Half twists at adjacent indices satisfy the braid relation. -/
theorem halfTwistHom_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    ((halfTwistHom i).comp (halfTwistHom j)).comp (halfTwistHom i) =
      ((halfTwistHom j).comp (halfTwistHom i)).comp (halfTwistHom j) := by
  have h' : (j.rev : ℕ) + 1 = i.rev := by
    simp only [Fin.val_rev]
    omega
  have key := congrArg (fun π : Equiv.Perm (Fin n → FreeGroup (Fin n)) ↦
    FreeGroup.lift (π (FreeGroup.of ∘ Fin.rev) ∘ Fin.rev)) (hurwitzMove_braid h')
  simp only [Equiv.Perm.mul_apply, ← lift_comp_rev_comp_halfTwistHom,
    lift_of_comp_rev_comp_rev, MonoidHom.id_comp] at key
  exact key.symm

/-- The half-twist automorphisms at indices two or more apart commute. -/
theorem halfTwistEquiv_mul_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    halfTwistEquiv i * halfTwistEquiv j = halfTwistEquiv j * halfTwistEquiv i :=
  MulEquiv.ext fun x ↦ by
    simpa only [MulAut.mul_apply, halfTwistEquiv_apply, MonoidHom.comp_apply] using
      DFunLike.congr_fun (halfTwistHom_comp_comm h) x

/-- The half-twist automorphisms at adjacent indices satisfy the braid relation. -/
theorem halfTwistEquiv_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    halfTwistEquiv i * halfTwistEquiv j * halfTwistEquiv i =
      halfTwistEquiv j * halfTwistEquiv i * halfTwistEquiv j :=
  MulEquiv.ext fun x ↦ by
    simpa only [MulAut.mul_apply, halfTwistEquiv_apply, MonoidHom.comp_apply] using
      DFunLike.congr_fun (halfTwistHom_braid h) x

variable (n) in
/-- The action of the braid group on the free group `F_n` by half twists: the elementary braid
`σ_i` acts by the automorphism `halfTwistEquiv i`. -/
def halfTwistRep : BraidGroup n →* MulAut (FreeGroup (Fin n)) :=
  lift halfTwistEquiv (fun h ↦ halfTwistEquiv_mul_comm h) fun {_ _} h ↦ by
    rcases h with h | h
    · exact halfTwistEquiv_braid h
    · exact (halfTwistEquiv_braid h).symm

/-- The elementary braid `σ_i` acts by the half twist `halfTwistEquiv i`. -/
@[simp]
theorem halfTwistRep_sigma (i : Fin (n - 1)) : halfTwistRep n (sigma i) = halfTwistEquiv i :=
  lift_sigma _ _ _ i

/-- The half-twist endomorphisms are automorphisms satisfying the braid relations, so they define
a homomorphism from the braid group. -/
theorem exists_braidGroup_hom_halfTwistHom (n : ℕ) :
    ∃ ψ : TauCeti.BraidGroup n →* MulAut (FreeGroup (Fin n)),
      ∀ i, (ψ (TauCeti.BraidGroup.sigma i) : FreeGroup (Fin n) →* FreeGroup (Fin n)) =
        halfTwistHom i :=
  ⟨halfTwistRep n, fun i ↦ by rw [halfTwistRep_sigma, coe_halfTwistEquiv]⟩

/-- The half twist `halfTwistHom i` fixes the boundary word `x_(n-1) ⋯ x_1 x_0`. -/
theorem halfTwistHom_prod_map_of_reverse_finRange (i : Fin (n - 1)) :
    halfTwistHom i ((List.finRange n).reverse.map FreeGroup.of).prod =
      ((List.finRange n).reverse.map FreeGroup.of).prod := by
  have hw : (List.finRange n).reverse.map FreeGroup.of = List.ofFn (FreeGroup.of ∘ Fin.rev) := by
    rw [List.finRange_reverse, List.map_map, List.ofFn_eq_map]
  rw [hw, map_list_prod, List.map_ofFn, halfTwistHom_comp_of_comp_rev, prod_ofFn_hurwitzMoveFun]

/-- Every braid fixes the boundary word `x_(n-1) ⋯ x_1 x_0` under the half-twist action. -/
theorem halfTwistRep_apply_prod_map_of_reverse_finRange (b : BraidGroup n) :
    halfTwistRep n b ((List.finRange n).reverse.map FreeGroup.of).prod =
      ((List.finRange n).reverse.map FreeGroup.of).prod := by
  induction b using sigma_induction_on with
  | sigma i =>
    rw [halfTwistRep_sigma, halfTwistEquiv_apply, halfTwistHom_prod_map_of_reverse_finRange]
  | one => rw [map_one, MulAut.one_apply]
  | mul b b' hb hb' => rw [map_mul, MulAut.mul_apply, hb', hb]
  | inv b hb => rw [map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq, hb]

/-- On the free group `F_2` of rank two, the square of the half twist is the conjugation by
`x_1 x_0`. Here `i` is the only index of `Fin (2 - 1)`, so `strand i` is `0` and `strandSucc i`
is `1`. -/
theorem halfTwistRep_sigma_sq_two (i : Fin (2 - 1)) :
    halfTwistRep 2 (sigma i ^ 2) =
      MulAut.conj (FreeGroup.of (strandSucc i) * FreeGroup.of (strand i)) := by
  refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun k ↦ ?_)
  have hi := i.isLt
  have hk := k.isLt
  obtain rfl | rfl : k = strand i ∨ k = strandSucc i := by
    simp only [Fin.ext_iff, val_strand, val_strandSucc]
    omega
  all_goals
    simp only [MulEquiv.coe_toMonoidHom, pow_two, map_mul, MulAut.mul_apply, halfTwistRep_sigma,
      halfTwistEquiv_apply, halfTwistHom_of_strand, halfTwistHom_of_strandSucc, map_inv,
      MulAut.conj_apply]
    group

/-- On `F_2`, the half twist fixes `x_1 x_0` and sends `x_0 x_1` to `x_1 x_1 x_0 x_1⁻¹`. -/
example (i : Fin (2 - 1)) :
    halfTwistRep 2 (sigma i) (FreeGroup.of (strandSucc i) * FreeGroup.of (strand i)) =
        FreeGroup.of (strandSucc i) * FreeGroup.of (strand i) ∧
      halfTwistRep 2 (sigma i) (FreeGroup.of (strand i) * FreeGroup.of (strandSucc i)) =
        FreeGroup.of (strandSucc i) * FreeGroup.of (strandSucc i) * FreeGroup.of (strand i) *
          (FreeGroup.of (strandSucc i))⁻¹ := by
  simp only [halfTwistRep_sigma, halfTwistEquiv_apply, map_mul, halfTwistHom_of_strand,
    halfTwistHom_of_strandSucc]
  constructor <;> group

/-- The half twist is not the Artin automorphism `x_i ↦ x_i x_(i+1) x_i⁻¹`, `x_(i+1) ↦ x_i`,
other generators fixed: at `x_(i+1)` the half twist gives `x_(i+1) x_i x_(i+1)⁻¹`, not `x_i`. -/
example (i : Fin (n - 1)) :
    (halfTwistRep n (sigma i) : FreeGroup (Fin n) →* FreeGroup (Fin n)) ≠
      FreeGroup.lift fun j ↦
        if j = strand i then
          FreeGroup.of (strand i) * FreeGroup.of (strandSucc i) * (FreeGroup.of (strand i))⁻¹
        else if j = strandSucc i then FreeGroup.of (strand i) else FreeGroup.of j := by
  rw [halfTwistRep_sigma, coe_halfTwistEquiv]
  intro h
  have h₁ := DFunLike.congr_fun h (FreeGroup.of (strandSucc i))
  simp only [halfTwistHom_of_strandSucc, FreeGroup.lift_apply_of,
    (strand_ne_strandSucc i).symm, ↓reduceIte] at h₁
  exact strand_ne_strandSucc i
    (FreeGroup.eq_of_commute_of_of (mul_inv_eq_iff_eq_mul.mp h₁)).symm

end BraidGroup

end TauCeti
