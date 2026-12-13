/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.TwoLineArray
public import TauCeti.RingTheory.MvPowerSeries.Inverse

/-!
# The generating function of symmetric matrices of natural numbers

For a finite linear order `σ`, the symmetric `σ × σ` matrices of natural numbers, counted by their
column sums, have the generating function
`∏ᵢ (1 - xᵢ)⁻¹ ∏_(i<j) (1 - xᵢ xⱼ)⁻¹`: a symmetric matrix is determined by its diagonal entries
`aᵢᵢ`, which add `aᵢᵢ` to the `i`-th column sum, and its entries `aᵢⱼ` above the diagonal, which
add `aᵢⱼ` to both the `i`-th and the `j`-th column sums. Through the correspondence between
matrices and two-line arrays (`TauCeti.twoLineArrayEquivMatrix`), the same series counts the
two-line arrays that are unchanged, up to order, by swapping their lines, by the multiplicities of
their bottom letters. This is the matrix side of Littlewood's identity
`∑_λ s_λ(x) = ∏ᵢ (1 - xᵢ)⁻¹ ∏_(i<j) (1 - xᵢ xⱼ)⁻¹`, the sum over all partitions: the
Robinson--Schensted--Knuth correspondence matches these arrays with the semistandard tableaux of
the same content.

## Main statements

* `TauCeti.mul_prod_one_sub_X_mul_prod_one_sub_X_mul_X_eq_one_iff_natCard_isSymm`: the inverse of
  `∏ᵢ (1 - xᵢ) ∏_(i<j) (1 - xᵢ xⱼ)` counts symmetric matrices of natural numbers by their column
  sums.
* `TauCeti.mul_prod_one_sub_X_mul_prod_one_sub_X_mul_X_eq_one_iff_natCard_twoLineArray`: it counts
  symmetric two-line arrays by the multiplicities of their bottom letters.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press
  (1995), Chapter I, Section 5.
* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34
  (1970), 709--727.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press (1999),
  Section 7.13.
-/

public section

namespace TauCeti

open Finset MvPowerSeries

variable {σ R : Type*} [LinearOrder σ] [CommRing R]

/-- The monomial contributed to the column sums of a symmetric matrix by one of its free entries:
`xᵢ` for the diagonal entry at `(i, i)`, and `xᵢ xⱼ` for the entries at `(i, j)` and `(j, i)`,
where `i < j`. -/
private noncomputable def symmWeight : σ ⊕ {p : σ × σ // p.1 < p.2} → σ →₀ ℕ
  | .inl i => Finsupp.single i 1
  | .inr p => Finsupp.single p.val.1 1 + Finsupp.single p.val.2 1

/-- The free parameter of a symmetric matrix that the entry at `(i, j)` equals. -/
private def symmPos (i j : σ) : σ ⊕ {p : σ × σ // p.1 < p.2} :=
  if h : i = j then .inl i else .inr ⟨(min i j, max i j), min_lt_max.mpr h⟩

private theorem symmPos_comm (i j : σ) : symmPos i j = symmPos j i := by
  unfold symmPos
  by_cases h : i = j
  · subst h; rfl
  · simp [h, Ne.symm h, min_comm, max_comm]

private theorem symmPos_self (i : σ) : symmPos i i = .inl i := by
  simp [symmPos]

private theorem symmPos_of_lt {i j : σ} (h : i < j) : symmPos i j = .inr ⟨(i, j), h⟩ := by
  simp [symmPos, h.ne, min_eq_left h.le, max_eq_right h.le]

variable [Fintype σ]

/-- The weight of a parameter at `j` counts the entries of column `j` it fills. -/
private theorem symmWeight_apply (k : σ ⊕ {p : σ × σ // p.1 < p.2}) (j : σ) :
    symmWeight k j = #{i | symmPos i j = k} := by
  rcases k with a | ⟨⟨a, b⟩, hab⟩
  · have : ∀ i, symmPos i j = .inl a ↔ i = j ∧ j = a := fun i => by
      rcases lt_trichotomy i j with h | rfl | h
      · simp [symmPos_of_lt h, h.ne]
      · simp [symmPos_self, eq_comm]
      · simp [symmPos_comm i, symmPos_of_lt h, h.ne']
    by_cases h : a = j
    · subst h
      simp [symmWeight, this, filter_eq']
    · simp [symmWeight, this, Ne.symm h]
  · have : ∀ i, symmPos i j = .inr ⟨(a, b), hab⟩ ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := fun i => by
      rcases lt_trichotomy i j with h | rfl | h
      · rw [symmPos_of_lt h]
        grind
      · simp only [symmPos_self, reduceCtorEq, false_iff]
        grind
      · rw [symmPos_comm i, symmPos_of_lt h]
        grind
    by_cases ha : a = j
    · subst ha
      simp [symmWeight, this, hab.ne, filter_eq']
    · by_cases hb : b = j
      · subst hb
        simp [symmWeight, this, hab.ne', filter_eq']
      · simp [symmWeight, this, Ne.symm ha, Ne.symm hb]

/-- Column sums of the symmetric matrix with free parameters `m`. -/
private theorem sum_smul_symmWeight_apply (m : σ ⊕ {p : σ × σ // p.1 < p.2} → ℕ) (j : σ) :
    (∑ k, m k • symmWeight k) j = ∑ i, m (symmPos i j) := by
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    symmWeight_apply, card_eq_sum_ones, mul_sum, sum_filter]
  rw [sum_comm]
  simp

/-- Symmetric matrices of natural numbers are determined by their entries on and above the
diagonal. -/
private def symmEquiv : (σ ⊕ {p : σ × σ // p.1 < p.2} → ℕ) ≃ {A : Matrix σ σ ℕ // A.IsSymm} where
  toFun m := ⟨Matrix.of fun i j => m (symmPos i j),
    Matrix.IsSymm.ext fun i j => by rw [Matrix.of_apply, Matrix.of_apply, symmPos_comm]⟩
  invFun A := fun
    | .inl i => A.val i i
    | .inr p => A.val p.val.1 p.val.2
  left_inv m := by
    ext (i | ⟨⟨i, j⟩, h⟩)
    · simp [symmPos_self]
    · simp [symmPos_of_lt h]
  right_inv A := by
    ext i j
    simp only [Matrix.of_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [symmPos_of_lt h]
    · simp [symmPos_self]
    · rw [symmPos_comm, symmPos_of_lt h]
      exact (A.property.apply j i).symm

/-- **The generating function of symmetric matrices of natural numbers**: a power series `g` in
the variables `xᵢ`, `i ∈ σ`, is the inverse of `∏ᵢ (1 - xᵢ) ∏_(i<j) (1 - xᵢ xⱼ)` exactly when its
coefficient at `t` is the number of symmetric `σ × σ` matrices of natural numbers whose `j`-th
column sum is `tⱼ` for every `j`. -/
theorem mul_prod_one_sub_X_mul_prod_one_sub_X_mul_X_eq_one_iff_natCard_isSymm
    {g : MvPowerSeries σ R} :
    g * ((∏ i, (1 - X i)) * ∏ p ∈ ({p | p.1 < p.2} : Finset (σ × σ)), (1 - X p.1 * X p.2)) = 1 ↔
      ∀ t, coeff t g = Nat.card {A : Matrix σ σ ℕ // A.IsSymm ∧ ∀ j, ∑ i, A i j = t j} := by
  have hprod : (∏ i, (1 - X i)) * ∏ p ∈ ({p | p.1 < p.2} : Finset (σ × σ)), (1 - X p.1 * X p.2) =
      ∏ k, (1 - monomial (symmWeight k) (1 : R)) := by
    rw [Fintype.prod_sum_type, prod_subtype ({p | p.1 < p.2} : Finset (σ × σ))
      (p := fun p => p.1 < p.2) (F := inferInstance) (fun p => by simp)]
    simp [symmWeight, X_def, monomial_mul_monomial]
  rw [hprod, mul_prod_one_sub_monomial_eq_one_iff (fun k => by cases k <;> simp [symmWeight])]
  refine forall_congr' fun t => ?_
  rw [Nat.card_congr ((symmEquiv.subtypeEquiv (q := fun A => ∀ j, ∑ i, A.val i j = t j)
    fun m => ?_).trans (Equiv.subtypeSubtypeEquivSubtypeInter (fun A : Matrix σ σ ℕ => A.IsSymm)
      fun A => ∀ j, ∑ i, A i j = t j))]
  refine Finsupp.ext_iff.trans (forall_congr' fun j => ?_)
  simp only [sum_smul_symmWeight_apply, symmEquiv, Equiv.coe_fn_mk, Matrix.of_apply]

/-- **The generating function of symmetric two-line arrays**: a power series `g` in the variables
`xᵢ`, `i ∈ σ`, is the inverse of `∏ᵢ (1 - xᵢ) ∏_(i<j) (1 - xᵢ xⱼ)` exactly when its coefficient at
`t` is the number of two-line arrays over `σ` that are unchanged, up to order, by swapping their
lines, and in which each `j` occurs `tⱼ` times as a bottom letter. -/
theorem mul_prod_one_sub_X_mul_prod_one_sub_X_mul_X_eq_one_iff_natCard_twoLineArray
    {g : MvPowerSeries σ R} :
    g * ((∏ i, (1 - X i)) * ∏ p ∈ ({p | p.1 < p.2} : Finset (σ × σ)), (1 - X p.1 * X p.2)) = 1 ↔
      ∀ t, coeff t g = Nat.card {ws : List (σ × σ) // (ws.map toLex).SortedLE ∧
        ws.Perm (ws.map Prod.swap) ∧ ∀ j, (ws.map Prod.snd).count j = t j} := by
  rw [mul_prod_one_sub_X_mul_prod_one_sub_X_mul_X_eq_one_iff_natCard_isSymm]
  refine forall_congr' fun t => ?_
  rw [Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter
    (fun ws : List (σ × σ) => (ws.map toLex).SortedLE) fun ws =>
      ws.Perm (ws.map Prod.swap) ∧ ∀ j, (ws.map Prod.snd).count j = t j).symm.trans
    (twoLineArrayEquivMatrix.subtypeEquiv fun ws => ?_))]
  rw [perm_map_swap_iff_isSymm_twoLineArrayEquivMatrix]
  simp only [count_map_snd_eq_sum_twoLineArrayEquivMatrix]

end TauCeti
