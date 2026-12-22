/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Almost orthonormal families over a valued field

Let `K` be a field with a valuation `v` whose residue field is formally real, and let `B` be a
bilinear form on a `K`-vector space. Call a family `b` almost orthonormal if `B (b i) (b j)` is
congruent to `1` for `i = j` and to `0` for `i ≠ j`, modulo the maximal ideal of `v`.

**Theorem.** If `x = ∑ i, l i • b i`, then `v (B x x)` is the square of the largest `v (l i)`.

So `x` is in the lattice spanned by `b` over the valuation ring exactly when `v (B x x) ≤ 1`. If
moreover every coefficient `l i` with `v (l i) ≤ 1` is an integer, and `B x x` is congruent to `1`,
then `x = b i` or `x = - b i` for some `i`: the squares of the integers `l i` add up to `1`.

This is how canonical bases of quantum groups are characterized up to signs. There `K = ℚ(q)`, `v`
is the valuation at `q = ∞`, and the coefficients are Laurent polynomials with integer coefficients
fixed by `q ↦ q⁻¹`, which are integers if they have no pole at `∞`
(`TauCeti.laurentToRatFunc_mem_regularSubring_zero_and_mem_integers_infty_iff`).

## Main results

* `LinearMap.BilinForm.valuation_apply_self_eq_sup_sq`: the theorem.
* `LinearMap.BilinForm.eq_or_eq_neg_of_valuation_apply_self_sub_one_lt_one`: the consequence for
  integral coefficients.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Section 14.2.
-/

public section

namespace Valuation

variable {K Γ₀ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
  [IsFormallyReal (IsLocalRing.ResidueField v.valuationSubring)]

/-- Over a valued field with formally real residue field, a sum of squares of integral elements is
in the maximal ideal only if each of the elements is. -/
theorem lt_one_of_sum_mul_self_lt_one {s : Finset ι} {f : ι → K} (hf : ∀ i ∈ s, v (f i) ≤ 1)
    (h : v (∑ i ∈ s, f i * f i) < 1) {i : ι} (hi : i ∈ s) : v (f i) < 1 := by
  classical
  let g (j : s) : v.valuationSubring := ⟨f j, hf j j.property⟩
  have hres (x : v.valuationSubring) : IsLocalRing.residue _ x = 0 ↔ v (x : K) < 1 := by
    rw [IsLocalRing.residue_eq_zero_iff, v.valuationSubring.valuation_lt_one_iff]
    exact (v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm
  have hsum : IsLocalRing.residue _ (∑ j, g j * g j) = 0 := by
    rw [hres]
    convert h using 2
    simp [g, Finset.sum_attach s fun j ↦ f j * f j]
  rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨i, hi⟩)] at hsum
  simp only [map_mul] at hsum
  have h0 := IsFormallyReal.eq_zero_of_add_right (.mul_self _)
    (IsSumSq.sum fun j _ ↦ .mul_self _) hsum
  exact (hres _).1 (mul_self_eq_zero.1 h0)

/-- If the residue field is formally real, then no nonzero integer is in the maximal ideal. -/
theorem intCast_eq_zero_of_lt_one {n : ℤ} (h : v (n : K) < 1) : n = 0 := by
  by_contra hn
  have hpos : 0 < n.natAbs := Int.natAbs_pos.2 hn
  have habs : v (∑ _i : Fin n.natAbs, (1 : K) * 1) < 1 := by
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> simpa using h
  simpa using v.lt_one_of_sum_mul_self_lt_one (f := fun _ ↦ (1 : K)) (by simp) habs
    (Finset.mem_univ (⟨0, hpos⟩ : Fin n.natAbs))

end Valuation

namespace LinearMap.BilinForm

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
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    · exact Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left hi]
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
    · exact (v.lt_one_of_sum_mul_self_lt_one (fun i _ ↦ hl i) h hm0).ne hm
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
  obtain ⟨m, hm, hmax⟩ := l.support.exists_max_image (fun i ↦ v (l i)) hne
  have hsup : (l.support.sup fun i ↦ v (l i)) = v (l m) :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun i ↦ v (l i)) hm)
  have hc : l m ≠ 0 := Finsupp.mem_support_iff.1 hm
  -- Divide by a coefficient of largest value.
  have hle (i : ι) : v (l i) ≤ v (l m) := by
    by_cases hi : l i = 0
    · simp [hi]
    · exact hmax i (Finsupp.mem_support_iff.2 hi)
  have hvc : 0 < v (l m) := pos_iff_ne_zero.2 (v.ne_zero_iff.2 hc)
  have h := valuation_apply_self_eq_one hb (l := (l m)⁻¹ • l) (m := m)
    (fun i ↦ by simpa [inv_mul_le_iff₀ hvc] using hle i) (by simp [hc])
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, map_inv₀] at h
  rw [hsup, sq]
  rwa [inv_mul_eq_one₀ hvc.ne', eq_comm, inv_mul_eq_iff_eq_mul₀ hvc.ne'] at h

/-- Let `b` be almost orthonormal, with formally real residue field. If `x` is a combination of the
`b i` whose coefficients are integers as soon as their value is at most `1`, and `B x x ≡ 1` modulo
the maximal ideal, then `x` is one of the `b i` up to sign. -/
theorem eq_or_eq_neg_of_valuation_apply_self_sub_one_lt_one [DecidableEq ι]
    (hb : ∀ i j, v (B (b i) (b j) - if i = j then 1 else 0) < 1) {l : ι →₀ K}
    (hl : ∀ i, v (l i) ≤ 1 → ∃ n : ℤ, l i = n)
    (hx : v (B (Finsupp.linearCombination K b l) (Finsupp.linearCombination K b l) - 1) < 1) :
    ∃ i, Finsupp.linearCombination K b l = b i ∨ Finsupp.linearCombination K b l = -b i := by
  -- The coefficients are integral.
  have h1 : v (B (Finsupp.linearCombination K b l) (Finsupp.linearCombination K b l)) = 1 := by
    rw [← v.map_one]
    exact v.map_eq_of_sub_lt (by rwa [v.map_one])
  have hle (i : ι) : v (l i) ≤ 1 := by
    by_cases hi : l i = 0
    · simp [hi]
    · rw [valuation_apply_self_eq_sup_sq hb, pow_eq_one_iff] at h1
      rw [← h1.resolve_right two_ne_zero]
      exact Finset.le_sup (f := fun i ↦ v (l i)) (Finsupp.mem_support_iff.2 hi)
  choose n hn using fun i ↦ hl i (hle i)
  -- Their squares add up to `1`.
  have hsum : ∑ i ∈ l.support, n i * n i = 1 := by
    refine sub_eq_zero.1 (v.intCast_eq_zero_of_lt_one ?_)
    have h := v.map_sub_lt hx (valuation_apply_self_sub_sum_lt_one hb hle)
    rw [sub_sub_sub_cancel_left] at h
    simpa [hn] using h
  have hn0 (i : ι) (hi : i ∈ l.support) : n i ≠ 0 := fun h ↦
    Finsupp.mem_support_iff.1 hi (by rw [hn, h, Int.cast_zero])
  have hpos (i : ι) (hi : i ∈ l.support) : 1 ≤ n i * n i :=
    Int.add_one_le_iff.2 (mul_self_pos.2 (hn0 i hi))
  -- So there is only one coefficient, and it is `1` or `-1`.
  have hcard : l.support.card ≤ 1 := by
    have h := Finset.card_nsmul_le_sum l.support _ _ hpos
    rw [hsum, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h
  obtain ⟨i, hi⟩ : ∃ i, l.support = {i} := by
    refine Finset.card_eq_one.1 (le_antisymm hcard (Finset.one_le_card.2 ?_))
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.1 h] at hsum
  rw [hi, Finset.sum_singleton] at hsum
  refine ⟨i, ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum, hi, Finset.sum_singleton, hn]
  exact (mul_self_eq_one_iff.1 hsum).imp (fun h ↦ by simp [h]) fun h ↦ by simp [h]

end LinearMap.BilinForm
