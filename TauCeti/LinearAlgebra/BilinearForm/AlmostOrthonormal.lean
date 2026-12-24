/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.Ring.Semireal.Basic
import TauCeti.Data.Int.SumSquares
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.BilinearMap.Sum
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Determinant.Valuation
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.FormallyReal
import TauCeti.RingTheory.Valuation.ResidueCharacteristic

/-!
# Almost orthonormal families over a valued field

Let `K` be a field with a valuation `v`, and let `B` be a bilinear form on a `K`-vector space. Call
a family `b` almost orthonormal if `B (b i) (b j)` is congruent to `1` for `i = j` and to `0` for
`i ≠ j`, modulo the maximal ideal of `v`. Such a family is linearly independent. For this statement
`K` may be any commutative ring without zero divisors.

**Theorem.** Suppose that the residue field of `v` is formally real. If `x = ∑ i, l i • b i`, then
`v (B x x)` is the square of the largest `v (l i)`.

So `x` is in the lattice spanned by `b` over the valuation ring exactly when `v (B x x) ≤ 1`. If
moreover every coefficient `l i` with `v (l i) ≤ 1` is an integer, and `B x x` is congruent to `1`,
then `x = b i` or `x = - b i` for some `i`: the squares of the integers `l i` add up to `1`.

This is how canonical bases of quantum groups are characterized up to signs. There `K = ℚ(q)`, `v`
is the valuation at `q = ∞`, and the coefficients are Laurent polynomials with integer coefficients
fixed by `q ↦ q⁻¹`. Such a polynomial is an integer if it has no pole at `∞`: it then has no
positive powers of `q`, and by the symmetry no negative ones.

## Main results

* `LinearMap.BilinForm.valuation_apply_self_eq_sup_sq`: the theorem.
* `LinearMap.BilinForm.valuation_apply_self_le_one_iff`: the lattice spanned by `b` over the
  valuation ring is given by `v (B x x) ≤ 1`.
* `LinearMap.BilinForm.linearIndependent_of_valuation_apply_sub_lt_one`: an almost orthonormal
  family is linearly independent, over any commutative ring without zero divisors with a valuation.
* `LinearMap.BilinForm.exists_eq_or_eq_neg_of_valuation_apply_self_sub_one_lt_one`: the consequence
  for integral coefficients.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Section 14.2.
-/

public section

namespace LinearMap.BilinForm

open TauCeti

section CommRing

variable {R Γ₀ M ι : Type*} [CommRing R] [NoZeroDivisors R] [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation R Γ₀} [AddCommMonoid M] [Module R M] {B : LinearMap.BilinForm R M} {b : ι → M}

/-- An almost orthonormal family is linearly independent. The scalars may be any
commutative ring without zero divisors, with any valuation. -/
theorem linearIndependent_of_valuation_apply_sub_lt_one [DecidableEq ι]
    (hb : ∀ i j, v (B (b i) (b j) - if i = j then 1 else 0) < 1) : LinearIndependent R b := by
  refine linearIndependent_iff_linearIndepOn_finset.2 fun s ↦ ?_
  rw [LinearIndepOn]
  -- `Matrix.det_ne_zero_of_valuation_col` needs linearly ordered indices; any order will do.
  let : LinearOrder (s : Set ι) := IsWellOrder.linearOrder WellOrderingRel
  have hdiag (i : (s : Set ι)) : v (B (b i) (b i)) = 1 :=
    v.map_eq_one_of_sub_one_lt_one (by simpa using hb i i)
  have hoff (i j : (s : Set ι)) (hij : i ≠ j) : v (B (b i) (b j)) < 1 := by
    simpa [Subtype.coe_injective.ne hij] using hb i j
  -- The Gram matrix is congruent to the identity matrix, so its determinant is nonzero.
  refine B.linearIndependent_of_det_ne_zero (Matrix.det_ne_zero_of_valuation_col _ v ?_ ?_ ?_)
  · intro i
    simp [hdiag]
  · intro i j hij
    simpa [hdiag] using (hoff i j hij.ne).le
  · intro i j hij
    simpa [hdiag] using hoff i j hij.ne'

end CommRing

variable {K Γ₀ V ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀}
  [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V} {b : ι → V}

/-- For integral coefficients, the value of the form is congruent to the sum of their squares. -/
private theorem valuation_apply_self_sub_sum_lt_one [DecidableEq ι]
    (hb : ∀ i j, v (B (b i) (b j) - if i = j then 1 else 0) < 1) {l : ι →₀ K}
    (hl : ∀ i, v (l i) ≤ 1) :
    v (B (Finsupp.linearCombination K b l) (Finsupp.linearCombination K b l) -
      ∑ i ∈ l.support, l i * l i) < 1 := by
  have h : B (Finsupp.linearCombination K b l) (Finsupp.linearCombination K b l) -
      ∑ i ∈ l.support, l i * l i = ∑ i ∈ l.support, ∑ j ∈ l.support,
        l i * l j * (B (b i) (b j) - if i = j then 1 else 0) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.apply_sum_smul_sum_smul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [mul_sub, mul_assoc, Finset.sum_sub_distrib, Finsupp.mem_support_iff.1 hi]
  rw [h]
  refine v.map_sum_lt one_ne_zero fun i _ ↦ v.map_sum_lt one_ne_zero fun j _ ↦ ?_
  rw [map_mul, map_mul]
  exact (mul_le_of_le_one_left' (mul_le_one (hl i) (hl j))).trans_lt (hb i j)

variable [IsFormallyReal (IsLocalRing.ResidueField v.valuationSubring)]

private theorem valuation_apply_self_eq_one [DecidableEq ι]
    (hb : ∀ i j, v (B (b i) (b j) - if i = j then 1 else 0) < 1) {l : ι →₀ K}
    (hl : ∀ i, v (l i) ≤ 1) {m : ι} (hm : v (l m) = 1) :
    v (B (Finsupp.linearCombination K b l) (Finsupp.linearCombination K b l)) = 1 := by
  have hsub := valuation_apply_self_sub_sum_lt_one hb hl
  have hm0 : m ∈ l.support := Finsupp.mem_support_iff.2 fun h ↦ by simp [h] at hm
  have hsum : v (∑ i ∈ l.support, l i * l i) = 1 := by
    refine le_antisymm (v.map_sum_le fun i _ ↦ ?_) (not_lt.1 fun h ↦ ?_)
    · rw [map_mul]
      exact mul_le_one (hl i) (hl i)
    · exact (v.lt_one_of_sum_mul_self_lt_one h hm0).ne hm
  rw [← hsum]
  exact v.map_eq_of_sub_lt (by rwa [hsum])

/-- **The norm of a combination of an almost orthonormal family.** If the residue field of `v` is
formally real and `B (b i) (b j) ≡ δᵢⱼ` modulo the maximal ideal, then the value of `B x x` for
`x = ∑ i, l i • b i` is the square of the largest value of a coefficient. -/
theorem valuation_apply_self_eq_sup_sq [DecidableEq ι]
    (hb : ∀ i j, v (B (b i) (b j) - if i = j then 1 else 0) < 1) (l : ι →₀ K) :
    v (B (Finsupp.linearCombination K b l) (Finsupp.linearCombination K b l)) =
      (l.support.sup fun i ↦ v (l i)) ^ 2 := by
  rcases l.support.eq_empty_or_nonempty with h0 | hne
  · simp [Finsupp.support_eq_empty.1 h0, bot_eq_zero]
  obtain ⟨m, hm, hsup⟩ := l.support.exists_mem_eq_sup hne fun i ↦ v (l i)
  have hc : l m ≠ 0 := Finsupp.mem_support_iff.1 hm
  -- Divide by a coefficient of largest value.
  have hle (i : ι) : v (l i) ≤ v (l m) := by
    by_cases hi : l i = 0
    · simp [hi]
    · rw [← hsup]
      exact Finset.le_sup (f := fun i ↦ v (l i)) (Finsupp.mem_support_iff.2 hi)
  have hvc : 0 < v (l m) := v.pos_iff.2 hc
  have h := valuation_apply_self_eq_one hb (l := (l m)⁻¹ • l) (m := m)
    (fun i ↦ by simpa [inv_mul_le_iff₀ hvc] using hle i) (by simp [hc])
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, map_inv₀] at h
  rw [hsup, sq]
  rwa [inv_mul_eq_one₀ hvc.ne', eq_comm, inv_mul_eq_iff_eq_mul₀ hvc.ne'] at h

/-- **The lattice of an almost orthonormal family.** If the residue field of `v` is formally real,
then `x = ∑ i, l i • b i` has `B x x` in the valuation ring exactly when every coefficient is in the
valuation ring. -/
theorem valuation_apply_self_le_one_iff [DecidableEq ι]
    (hb : ∀ i j, v (B (b i) (b j) - if i = j then 1 else 0) < 1) (l : ι →₀ K) :
    v (B (Finsupp.linearCombination K b l) (Finsupp.linearCombination K b l)) ≤ 1 ↔
      ∀ i, v (l i) ≤ 1 := by
  rw [valuation_apply_self_eq_sup_sq hb, pow_le_one_iff two_ne_zero, Finset.sup_le_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ h i⟩
  by_cases hi : l i = 0
  · simp [hi]
  · exact h i (Finsupp.mem_support_iff.2 hi)

/-- Let `b` be almost orthonormal, with formally real residue field. If `x` is a combination of the
`b i` whose coefficients are integers as soon as their value is at most `1`, and `B x x ≡ 1` modulo
the maximal ideal, then `x` is one of the `b i` up to sign. -/
theorem exists_eq_or_eq_neg_of_valuation_apply_self_sub_one_lt_one [DecidableEq ι]
    (hb : ∀ i j, v (B (b i) (b j) - if i = j then 1 else 0) < 1) {l : ι →₀ K}
    (hl : ∀ i, v (l i) ≤ 1 → ∃ n : ℤ, l i = n)
    (hx : v (B (Finsupp.linearCombination K b l) (Finsupp.linearCombination K b l) - 1) < 1) :
    ∃ i, Finsupp.linearCombination K b l = b i ∨ Finsupp.linearCombination K b l = -b i := by
  -- The coefficients are integral.
  have hle : ∀ i, v (l i) ≤ 1 :=
    (valuation_apply_self_le_one_iff hb l).1 (v.map_eq_one_of_sub_one_lt_one hx).le
  choose n hn using fun i ↦ hl i (hle i)
  -- Their squares add up to `1`.
  have hsum : ∑ i : l.support, n i ^ 2 = 1 := by
    rw [Finset.sum_coe_sort l.support fun i ↦ n i ^ 2]
    -- The residue field has characteristic zero: `Mathlib.Algebra.Ring.Semireal.Basic` has the
    -- instance `IsFormallyReal → IsSemireal`, and semireal rings have characteristic zero.
    refine sub_eq_zero.1 (v.eq_zero_of_intCast_lt_one ?_)
    have h := v.map_sub_lt hx (valuation_apply_self_sub_sum_lt_one hb hle)
    rw [sub_sub_sub_cancel_left] at h
    simpa [hn, sq] using h
  -- So there is only one coefficient, and it is `1` or `-1`.
  have hx' : Finsupp.linearCombination K b l = ∑ i : l.support, ((n i : ℤ) : K) • b i := by
    rw [Finsupp.linearCombination_eq_sum_coe_of_support_subset subset_rfl]
    simp only [hn]
  obtain ⟨i, hi⟩ := sum_sq_eq_one_iff.1 hsum
  refine ⟨i, hi.imp (fun h ↦ ?_) fun h ↦ ?_⟩ <;>
    simp [hx', fun j ↦ congrFun h j, Pi.single_apply, apply_ite (Int.cast : ℤ → K), ite_smul]

end LinearMap.BilinForm
