/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.AdjacentQuotient

/-!
# Conjugation by sparse lifts in the upper-unitriangular group

For a ring `R`, `n : ℕ` and `a = (a₀, …, aₙ₋₁) ∈ Rⁿ`, let `S = 1 + ∑ᵢ aᵢ E_{i,i+1}` be the sparse
lift of `a` to `U = Uₙ₊₁(R)` (`TauCeti.UpperUnitriangularGroup.sparseLift`). It represents the
class `a` of the adjacent quotient `U ⧸ U^2 ≅ Rⁿ`, and conjugation by it describes the action of
that quotient on the higher layers of `U`. This file computes `S⁻¹` and the conjugates `S Q S⁻¹`
of the elements `Q` of the derived subgroup `U^2` (Harpaz–Wittenberg's `U¹`) exactly, entry by
entry, and not only modulo `U^4` as the action on the abelianized stabilizer `U^2 ⧸ U^4` does.

Multiplying by `S` on the right adds `aⱼ` times column `j` to column `j + 1`, and multiplying by
`S` on the left adds `aᵢ` times row `i + 1` to row `i`. Comparing the entries of `M S = S Q` for
`M = S Q S⁻¹` gives the recursion

```text
M_{i,j+1} = Q_{i,j+1} + aᵢ Q_{i+1,j+1} - M_{i,j} aⱼ
```

along each row, valid over every ring and for every `Q ∈ U`. Solving it, for `Q ∈ U^2` and over a
commutative ring,

```text
(S⁻¹)_{ij} = (-1)^{j-i} ∏_{i ≤ l < j} a_l                                    (i ≤ j),
M_{ij}     = Q_{ij} + ∑_{m=i+2}^{j-1} (-1)^{j-m} (Q_{im} a_m - aᵢ Q_{i+1,m+1}) ∏_{l=m+1}^{j-1} a_l,
```

with empty sums zero and empty products one. In particular `M_{ij} = Q_{ij}` for `j - i ≤ 2`, and

```text
M_{i,i+3} = Q_{i,i+3} - Q_{i,i+2} a_{i+2} + aᵢ Q_{i+1,i+3},
```

where the term `Q_{i,i+2} a_{i+2}` keeps its minus sign. These two special cases hold over every
ring. The entries at distance four and more are invisible in `U^2 ⧸ U^4`; the closed formula
controls them, which is what deciding whether two elements of `U^2` are conjugate under `U` needs.

## Main declarations

* `TauCeti.UpperUnitriangularGroup.mul_coe_sparseLift_apply_succ` and
  `TauCeti.UpperUnitriangularGroup.coe_sparseLift_mul_apply_castSucc`: multiplying a matrix by
  the sparse lift on the right or on the left.
* `TauCeti.UpperUnitriangularGroup.sparseLift_inv_apply_of_le`: the entries of `S⁻¹`.
* `TauCeti.UpperUnitriangularGroup.conj_sparseLift_apply_castSucc_succ`: the recursion along the
  rows of `S Q S⁻¹`.
* `TauCeti.UpperUnitriangularGroup.conj_sparseLift_apply_of_le_add_two` and
  `TauCeti.UpperUnitriangularGroup.conj_sparseLift_apply_of_eq_add_three`: the entries of
  `S Q S⁻¹` at distance at most three, for `Q ∈ U^2`.
* `TauCeti.UpperUnitriangularGroup.conj_sparseLift_apply`: every entry of `S Q S⁻¹`, for
  `Q ∈ U^2`.

## References

* Y. Harpaz and O. Wittenberg, *The Massey vanishing conjecture for number fields*, Duke Math. J.
  172 (2023), §4, Remark 4.10, formula (4.8), p. 15.
-/

public section

open Matrix

namespace TauCeti.UpperUnitriangularGroup

variable {R : Type*} {n : ℕ}

section Ring

variable [Ring R]

/-- Multiplying a matrix `X` on the right by the sparse lift `S` of `a` adds `aⱼ` times column `j`
to column `j + 1`: `(X S)_{i,j+1} = X_{i,j+1} + X_{i,j} aⱼ`. -/
theorem mul_coe_sparseLift_apply_succ (X : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (a : Fin n → R) (i : Fin (n + 1)) (j : Fin n) :
    (X * ((sparseLift R a : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R)) i
        j.succ =
      X i j.succ + X i j.castSucc * a j := by
  rw [coe_sparseLift, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_sum,
    Matrix.sum_apply, Finset.sum_eq_single j (fun k _ hkj ↦ mul_single_apply_of_ne _ _ _ _ _
      (fun h ↦ hkj (Fin.succ_injective _ h).symm) _) (by simp), mul_single_apply_same]

/-- Multiplying a matrix `X` on the left by the sparse lift `S` of `a` adds `aᵢ` times row `i + 1`
to row `i`: `(S X)_{i,j} = X_{i,j} + aᵢ X_{i+1,j}`. -/
theorem coe_sparseLift_mul_apply_castSucc (X : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (a : Fin n → R) (i : Fin n) (j : Fin (n + 1)) :
    (((sparseLift R a : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) * X)
        i.castSucc j =
      X i.castSucc j + a i * X i.succ j := by
  rw [coe_sparseLift, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.sum_mul,
    Matrix.sum_apply, Finset.sum_eq_single i (fun k _ hki ↦ single_mul_apply_of_ne _ _ _ _ _
      (fun h ↦ hki (Fin.castSucc_injective _ h).symm) _) (by simp), single_mul_apply_same]

/-- **The recursion along the rows of `S Q S⁻¹`.** For the sparse lift `S` of `a` and any
`Q ∈ U`, the matrix `M = S Q S⁻¹` satisfies `M_{i,j+1} = Q_{i,j+1} + aᵢ Q_{i+1,j+1} - M_{i,j} aⱼ`.
This is the `(i, j + 1)` entry of `M S = S Q`. -/
theorem conj_sparseLift_apply_castSucc_succ (a : Fin n → R)
    (Q : upperUnitriangularGroup (Fin (n + 1)) R) (i j : Fin n) :
    ((sparseLift R a * Q * (sparseLift R a)⁻¹ : upperUnitriangularGroup (Fin (n + 1)) R) :
        GL (Fin (n + 1)) R) i.castSucc j.succ =
      (Q : GL (Fin (n + 1)) R) i.castSucc j.succ +
        a i * (Q : GL (Fin (n + 1)) R) i.succ j.succ -
        ((sparseLift R a * Q * (sparseLift R a)⁻¹ : upperUnitriangularGroup (Fin (n + 1)) R) :
          GL (Fin (n + 1)) R) i.castSucc j.castSucc *
          a j := by
  have h : (((sparseLift R a * Q * (sparseLift R a)⁻¹ : upperUnitriangularGroup (Fin (n + 1)) R) :
      GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
        ((sparseLift R a : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) =
      ((sparseLift R a : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
        ((Q : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
    rw [← coe_mul, ← coe_mul, inv_mul_cancel_right]
  have hij := congrFun (congrFun h i.castSucc) j.succ
  rw [mul_coe_sparseLift_apply_succ, coe_sparseLift_mul_apply_castSucc] at hij
  rw [← hij, add_sub_cancel_right]

/-- **Sparse conjugation at distance at most two.** For the sparse lift `S` of `a` and `Q ∈ U^2`,
the matrix `S Q S⁻¹` agrees with `Q` at every position `(i, j)` with `j ≤ i + 2`. -/
theorem conj_sparseLift_apply_of_le_add_two (a : Fin n → R)
    {Q : upperUnitriangularGroup (Fin (n + 1)) R} (hQ : Q ∈ superdiagonalSubgroup 2)
    {i j : Fin (n + 1)} (hij : (j : ℕ) ≤ i + 2) :
    ((sparseLift R a * Q * (sparseLift R a)⁻¹ : upperUnitriangularGroup (Fin (n + 1)) R) :
        GL (Fin (n + 1)) R) i j =
      (Q : GL (Fin (n + 1)) R) i j := by
  have hM : sparseLift R a * Q * (sparseLift R a)⁻¹ ∈ superdiagonalSubgroup (R := R) 2 :=
    (superdiagonalSubgroup_normal 2).conj_mem Q hQ _
  have hQ' := (mem_superdiagonalSubgroup_iff 2 Q).1 hQ
  have hM' := (mem_superdiagonalSubgroup_iff 2 _).1 hM
  rcases Nat.lt_or_ge (j : ℕ) (i + 2) with hlt | hge
  · rw [hM' i j hlt, hQ' i j hlt]
  -- At distance exactly two, use the recursion from the entries at distance one, where both
  -- `S Q S⁻¹` and `Q` vanish.
  obtain ⟨t, rfl⟩ : ∃ t : Fin n, i = t.castSucc := ⟨⟨i, by omega⟩, rfl⟩
  obtain ⟨u, rfl⟩ : ∃ u : Fin n, j = u.succ := ⟨⟨(j : ℕ) - 1, by omega⟩, Fin.ext (by simp; omega)⟩
  simp only [Fin.val_castSucc, Fin.val_succ] at hij hge
  have hut : (u : ℕ) ≠ t := by omega
  rw [conj_sparseLift_apply_castSucc_succ,
    hM' t.castSucc u.castSucc (by simp only [Fin.val_castSucc]; omega),
    hQ' t.succ u.succ (by simp only [Fin.val_succ]; omega),
    Matrix.one_apply_ne (Fin.castSucc_injective n |>.ne (Fin.ne_of_val_ne hut.symm)),
    Matrix.one_apply_ne (Fin.succ_injective n |>.ne (Fin.ne_of_val_ne hut.symm)),
    zero_mul, mul_zero, add_zero, sub_zero]

/-- **Sparse conjugation at distance three.** For the sparse lift `S` of `a` and `Q ∈ U^2`, the
matrix `M = S Q S⁻¹` satisfies `M_{i,i+3} = Q_{i,i+3} - Q_{i,i+2} a_{i+2} + aᵢ Q_{i+1,i+3}`. -/
theorem conj_sparseLift_apply_of_eq_add_three (a : Fin n → R)
    {Q : upperUnitriangularGroup (Fin (n + 1)) R} (hQ : Q ∈ superdiagonalSubgroup 2)
    {i j : Fin (n + 1)} (hij : (j : ℕ) = i + 3) :
    ((sparseLift R a * Q * (sparseLift R a)⁻¹ : upperUnitriangularGroup (Fin (n + 1)) R) :
        GL (Fin (n + 1)) R) i j =
      (Q : GL (Fin (n + 1)) R) i j -
        (Q : GL (Fin (n + 1)) R) i
            ⟨i + 2, by omega⟩ * a ⟨i + 2, by omega⟩ +
        a ⟨i, by omega⟩ *
          (Q : GL (Fin (n + 1)) R) ⟨i + 1, by omega⟩ j := by
  obtain ⟨t, rfl⟩ : ∃ t : Fin n, i = t.castSucc := ⟨⟨i, by omega⟩, rfl⟩
  have ht : (t : ℕ) + 2 < n := by simp only [Fin.val_castSucc] at hij; omega
  obtain rfl : j = (⟨t + 2, ht⟩ : Fin n).succ :=
    Fin.ext (by simp only [Fin.val_castSucc] at hij; simp only [Fin.val_succ]; omega)
  rw [conj_sparseLift_apply_castSucc_succ, conj_sparseLift_apply_of_le_add_two a hQ (by simp),
    show (⟨(t.castSucc : ℕ) + 1, by omega⟩ : Fin (n + 1)) = t.succ from Fin.ext (by simp),
    show (⟨(t.castSucc : ℕ), by omega⟩ : Fin n) = t from Fin.ext (by simp)]
  abel

end Ring

section CommRing

variable [CommRing R]

omit [CommRing R] in
/-- Extending the range `l < j` of a filtered product over `Fin n` by its top index `j`. -/
@[to_additive /-- Extending the range `l < j` of a filtered sum over `Fin n` by its top index
`j`. -/]
private theorem prod_filter_lt_succ {M : Type*} [CommMonoid M] {p : Fin n → Prop}
    [DecidablePred p] (f : Fin n → M) {j : Fin n} (hj : p j) :
    ∏ l ∈ Finset.univ.filter (fun l : Fin n ↦ p l ∧ (l : ℕ) < j + 1), f l =
      (∏ l ∈ Finset.univ.filter (fun l : Fin n ↦ p l ∧ (l : ℕ) < j), f l) * f j := by
  have : Finset.univ.filter (fun l : Fin n ↦ p l ∧ (l : ℕ) < j + 1) =
      insert j (Finset.univ.filter fun l : Fin n ↦ p l ∧ (l : ℕ) < j) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hl : l = j
    · subst hl
      simp [hj]
    · have : (l : ℕ) ≠ j := Fin.val_ne_of_ne hl
      simp only [hl, false_or]
      constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by omega⟩
  rw [this, Finset.prod_insert (by simp), mul_comm]

/-- One step of the recursion `M_{i,j+1} = … - M_{i,j} aⱼ` for the sums in the entries of a
sparse conjugate: extending the range `m < j` by `j` multiplies the old sum by `-aⱼ` and adds the
new summand. -/
private theorem sum_filter_lt_succ_mul_prod (a c : Fin n → R) (k : ℕ) {j : Fin n}
    (hk : k ≤ j) :
    ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ k ≤ m ∧ (m : ℕ) < j + 1),
        (-1) ^ ((j : ℕ) + 1 - m) * c m *
          ∏ l ∈ Finset.univ.filter (fun l : Fin n ↦ (m : ℕ) < l ∧ (l : ℕ) < j + 1), a l =
      -((∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ k ≤ m ∧ (m : ℕ) < j),
        (-1) ^ ((j : ℕ) - m) * c m *
          ∏ l ∈ Finset.univ.filter (fun l : Fin n ↦ (m : ℕ) < l ∧ (l : ℕ) < j), a l) * a j) -
        c j := by
  rw [sum_filter_lt_succ (M := R) (p := fun m : Fin n ↦ k ≤ m) _ hk, Nat.add_sub_cancel_left,
    pow_one, Finset.prod_eq_one (fun l hl ↦ by simp only [Finset.mem_filter] at hl; omega), mul_one,
    neg_one_mul, ← sub_eq_add_neg, Finset.sum_mul, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [Finset.mem_filter] at hm
  rw [prod_filter_lt_succ (M := R) (p := fun l : Fin n ↦ (m : ℕ) < l) _ hm.2.2,
    show (j : ℕ) + 1 - m = (j - m) + 1 by omega, pow_succ]
  ring

/-- **The inverse of a sparse lift.** The entries of the inverse of `S = 1 + ∑ᵢ aᵢ E_{i,i+1}` on and
above the diagonal are `(S⁻¹)_{ij} = (-1)^{j-i} ∏_{i ≤ l < j} a_l`. -/
theorem sparseLift_inv_apply_of_le (a : Fin n → R) {i j : Fin (n + 1)} (hij : i ≤ j) :
    (((sparseLift R a)⁻¹ : upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) i j =
      (-1) ^ ((j : ℕ) - i) *
        ∏ l ∈ Finset.univ.filter (fun l : Fin n ↦ (i : ℕ) ≤ l ∧ (l : ℕ) < j), a l := by
  induction j using Fin.induction with
  | zero =>
    obtain rfl : i = 0 := le_antisymm hij (Fin.zero_le i)
    rw [apply_diag, Fin.val_zero, Nat.sub_self, pow_zero, one_mul, Finset.prod_eq_one]
    intro l hl
    simp only [Finset.mem_filter] at hl
    omega
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rw [apply_diag, Nat.sub_self, pow_zero, one_mul, Finset.prod_eq_one]
      intro l hl
      simp only [Finset.mem_filter] at hl
      omega
    -- The `(i, j + 1)` entry of `S⁻¹ S = 1` gives `(S⁻¹)_{i,j+1} = -(S⁻¹)_{i,j} aⱼ`.
    have hle : i ≤ j.castSucc := Fin.le_castSucc_iff.2 hlt
    have h := congrFun (congrFun (coe_inv_mul_coe (sparseLift R a)) i) j.succ
    rw [mul_coe_sparseLift_apply_succ, ih hle, Matrix.one_apply_ne hlt.ne] at h
    have hi : (i : ℕ) ≤ j := hle
    rw [eq_neg_of_add_eq_zero_left h, Fin.val_succ, prod_filter_lt_succ _ hi,
      Fin.val_castSucc, show (j : ℕ) + 1 - i = (j - i) + 1 by omega, pow_succ]
    ring

/-- **Sparse conjugation** (Harpaz–Wittenberg, (4.8)). For the sparse lift `S` of `a` and
`Q ∈ U^2`, every entry of `M = S Q S⁻¹` off the last row is
`M_{ij} = Q_{ij} + ∑_{m=i+2}^{j-1} (-1)^{j-m} (Q_{im} a_m - aᵢ Q_{i+1,m+1}) ∏_{l=m+1}^{j-1} a_l`.
The last row of `M` is that of `Q`, by
`TauCeti.UpperUnitriangularGroup.conj_sparseLift_apply_of_le_add_two`. -/
theorem conj_sparseLift_apply (a : Fin n → R) {Q : upperUnitriangularGroup (Fin (n + 1)) R}
    (hQ : Q ∈ superdiagonalSubgroup 2) (i : Fin n) (j : Fin (n + 1)) :
    ((sparseLift R a * Q * (sparseLift R a)⁻¹ : upperUnitriangularGroup (Fin (n + 1)) R) :
        GL (Fin (n + 1)) R) i.castSucc j =
      (Q : GL (Fin (n + 1)) R) i.castSucc j +
        ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ (i : ℕ) + 2 ≤ m ∧ (m : ℕ) < j),
          (-1) ^ ((j : ℕ) - m) *
            ((Q : GL (Fin (n + 1)) R) i.castSucc
                m.castSucc * a m -
              a i * (Q : GL (Fin (n + 1)) R) i.succ
                m.succ) *
            ∏ l ∈ Finset.univ.filter (fun l : Fin n ↦ (m : ℕ) < l ∧ (l : ℕ) < j), a l := by
  induction j using Fin.induction with
  | zero =>
    rw [conj_sparseLift_apply_of_le_add_two a hQ (by simp), Finset.sum_eq_zero, add_zero]
    intro m hm
    have := (Finset.mem_filter.1 hm).2.2
    simp at this
  | succ j ih =>
    rcases Nat.lt_or_ge (j : ℕ) (i + 2) with hlt | hge
    · -- Below distance three the sum is empty and the entry is that of `Q`.
      have hle : ((j.succ : Fin (n + 1)) : ℕ) ≤ (i.castSucc : ℕ) + 2 := by
        simp only [Fin.val_castSucc, Fin.val_succ]; omega
      rw [conj_sparseLift_apply_of_le_add_two a hQ hle, Finset.sum_eq_zero, add_zero]
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hm
      omega
    -- Otherwise apply the recursion and `ih`, and split off the summand `m = j`.
    rw [conj_sparseLift_apply_castSucc_succ, ih, Fin.val_succ, Fin.val_castSucc,
      sum_filter_lt_succ_mul_prod _ _ _ hge]
    ring

end CommRing

end TauCeti.UpperUnitriangularGroup
