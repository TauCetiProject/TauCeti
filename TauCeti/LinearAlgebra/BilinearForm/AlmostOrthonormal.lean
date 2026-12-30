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
import TauCeti.LinearAlgebra.Matrix.BilinearForm.Rank
import TauCeti.LinearAlgebra.Matrix.Determinant.Valuation
import TauCeti.LinearAlgebra.Matrix.Valuation.Dominant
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

Two constructions preserve almost orthonormal families, over any commutative ring with a
valuation. One may add to the vectors combinations of the family with coefficients of value less
than `1`. And one may change some of the vectors by combinations of other members of the family so
that they become orthogonal to these members, modulo elements of value less than `1`: the
coefficients of these combinations then have value less than `1`.

## Main results

* `LinearMap.BilinForm.valuation_apply_self_eq_sup_sq`: the theorem.
* `LinearMap.BilinForm.valuation_apply_self_le_one_iff`: the lattice spanned by `b` over the
  valuation ring is given by `v (B x x) ≤ 1`.
* `LinearMap.BilinForm.linearIndependent_of_valuation_apply_sub_lt_one`: an almost orthonormal
  family is linearly independent, over any commutative ring without zero divisors with a valuation.
* `LinearMap.BilinForm.exists_eq_or_eq_neg_of_valuation_apply_self_sub_one_lt_one`: the consequence
  for integral coefficients.
* `LinearMap.BilinForm.exists_mem_support_valuation_le_valuation_apply`: the coefficients of a
  combination `x` of the family are bounded by the values of the products `B (b m) x`.
* `LinearMap.BilinForm.valuation_apply_sub_lt_one_of_eq_add_linearCombination`: adding combinations
  with coefficients of value less than `1`.
* `LinearMap.BilinForm.valuation_apply_sub_lt_one_of_sub_mem_span_image`: projecting away from a
  part of the family.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Section 14.2.
-/

public section

namespace LinearMap.BilinForm

open TauCeti

section Perturbation

variable {R Γ₀ M ι κ : Type*} [CommRing R] [LinearOrderedCommMonoidWithZero Γ₀]
  {v : Valuation R Γ₀}

section AddCommMonoid

variable [AddCommMonoid M] [Module R M] {B : LinearMap.BilinForm R M} {b : ι → M}

/-- The products of the vectors of an almost orthonormal family have value at most `1`. -/
theorem valuation_apply_le_one_of_valuation_apply_sub_lt_one [DecidableEq ι]
    (hb : ∀ i j, v (B (b i) (b j) - if i = j then 1 else 0) < 1) (i j : ι) :
    v (B (b i) (b j)) ≤ 1 := by
  rw [← sub_add_cancel (B (b i) (b j)) (if i = j then 1 else 0)]
  refine v.map_add_le (hb i j).le ?_
  split_ifs <;> simp

/-- **The coefficients of a combination of an almost orthonormal family** are bounded by its
products with the vectors of the family: if `x = ∑ i, l i • b i`, then for every `i` in the support
of `l` there is an `m` in the support with `v (l i) ≤ v (B (b m) x)`. -/
theorem exists_mem_support_valuation_le_valuation_apply [DecidableEq ι]
    (hb : ∀ i j, v (B (b i) (b j) - if i = j then 1 else 0) < 1) {l : ι →₀ R} {i : ι}
    (hi : i ∈ l.support) :
    ∃ m ∈ l.support, v (l i) ≤ v (B (b m) (Finsupp.linearCombination R b l)) := by
  -- Take a coefficient `l m` of largest value, and compare the entries of the Gram matrix.
  obtain ⟨m, hm, hmax⟩ := l.support.exists_max_image (fun i ↦ v (l i)) ⟨i, hi⟩
  have hdiag : v (B (b m) (b m)) = 1 := v.map_eq_one_of_sub_one_lt_one (by simpa using hb m m)
  have h := v.map_mulVec_of_forall_lt_diag (p := (⟨m, hm⟩ : l.support))
    (A := BilinForm.toMatrixAux (fun k : l.support ↦ b k) B) (x := fun k ↦ l k)
    (fun k hk ↦ by
      have hmk : m ≠ k := fun h ↦ hk (Subtype.ext h.symm)
      simpa [BilinForm.toMatrixAux_apply, hdiag, hmk] using hb m k)
    fun k ↦ hmax k k.property
  rw [toMatrixAux_mulVec_apply, Fintype.linearCombination_apply, BilinForm.toMatrixAux_apply,
    hdiag, one_mul, ← Finsupp.linearCombination_eq_sum_coe_of_support_subset subset_rfl] at h
  exact ⟨m, hm, (hmax i hi).trans_eq h.symm⟩

/-- **Small changes of an almost orthonormal family.** If to distinct vectors `b (f k)` of an almost
orthonormal family one adds combinations of the family with coefficients of value less than `1`,
then the resulting family is almost orthonormal. -/
theorem valuation_apply_sub_lt_one_of_eq_add_linearCombination [DecidableEq ι] [DecidableEq κ]
    (hb : ∀ i j, v (B (b i) (b j) - if i = j then 1 else 0) < 1) {f : κ → ι}
    (hf : Function.Injective f) {c : κ → M} {l : κ → ι →₀ R} (hl : ∀ k i, v (l k i) < 1)
    (hc : ∀ k, c k = b (f k) + Finsupp.linearCombination R b (l k)) (k m : κ) :
    v (B (c k) (c m) - if k = m then 1 else 0) < 1 := by
  have hbb := valuation_apply_le_one_of_valuation_apply_sub_lt_one hb
  -- A functional with values at most `1` on the family has value less than `1` on the combinations.
  have hlt (g : M →ₗ[R] R) (hg : ∀ i, v (g (b i)) ≤ 1) (k : κ) :
      v (g (Finsupp.linearCombination R b (l k))) < 1 := by
    rw [Finsupp.apply_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum]
    refine v.map_sum_lt' (zero_le.trans_lt (hb (f k) (f k))) fun i _ ↦ ?_
    rw [smul_eq_mul, map_mul]
    exact mul_lt_one_of_lt_of_le (hl k i) (hg i)
  have hbc (i : ι) : v (B (b i) (c m)) ≤ 1 := by
    rw [hc, map_add]
    exact v.map_add_le (hbb i _) (hlt (B (b i)) (hbb i) m).le
  have hsplit : B (c k) (c m) - (if k = m then 1 else 0) =
      (B (b (f k)) (b (f m)) - if f k = f m then 1 else 0) +
        B (b (f k)) (Finsupp.linearCombination R b (l m)) +
        LinearMap.flip B (c m) (Finsupp.linearCombination R b (l k)) := by
    rw [LinearMap.flip_apply, hc k, map_add, LinearMap.add_apply]
    nth_rw 1 [hc m]
    rw [map_add]
    simp only [hf.eq_iff]
    ring
  rw [hsplit]
  exact v.map_add_lt (v.map_add_lt (hb _ _) (hlt (B (b (f k))) (hbb _) m))
    (hlt (LinearMap.flip B (c m)) (fun i ↦ by rw [LinearMap.flip_apply]; exact hbc i) k)

end AddCommMonoid

/-- **Projections of an almost orthonormal family.** Let `b` be an almost orthonormal family and `t`
a set of indices. Suppose that each `s k` differs from a vector `b (f k)` with `f k ∉ t` by a
combination of the `b j` with `j ∈ t`, that the products `B (b j) (s k)` with `j ∈ t` have value
less than `1`, for instance because they are zero, and that `f` is injective. Then the family `s` is
almost orthonormal. -/
theorem valuation_apply_sub_lt_one_of_sub_mem_span_image [DecidableEq ι] [DecidableEq κ]
    [AddCommGroup M] [Module R M] {B : LinearMap.BilinForm R M} {b : ι → M}
    (hb : ∀ i j, v (B (b i) (b j) - if i = j then 1 else 0) < 1) {t : Set ι} {f : κ → ι}
    (hf : Function.Injective f) (hft : ∀ k, f k ∉ t) {s : κ → M}
    (hs : ∀ k, s k - b (f k) ∈ Submodule.span R (b '' t))
    (hst : ∀ k, ∀ j ∈ t, v (B (b j) (s k)) < 1) (k m : κ) :
    v (B (s k) (s m) - if k = m then 1 else 0) < 1 := by
  choose l hlt hl using fun k ↦ (Finsupp.mem_span_image_iff_linearCombination R).1 (hs k)
  refine valuation_apply_sub_lt_one_of_eq_add_linearCombination hb hf (l := l) (fun k i ↦ ?_)
    (fun k ↦ by rw [hl, add_sub_cancel]) k m
  by_cases hi : i ∈ (l k).support
  · obtain ⟨j, hj, hle⟩ := exists_mem_support_valuation_le_valuation_apply hb hi
    have hjt : j ∈ t := (Finsupp.mem_supported R (l k)).1 (hlt k) hj
    have hjf : j ≠ f k := fun h ↦ hft k (h ▸ hjt)
    refine hle.trans_lt ?_
    rw [hl, map_sub]
    exact v.map_sub_lt (hst k j hjt) (by simpa [hjf] using hb j (f k))
  · rw [Finsupp.notMem_support_iff.1 hi, map_zero]
    exact zero_le.trans_lt (hb (f k) (f k))

end Perturbation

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
