/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.ZMod.RadixTwo

/-!
# Arithmetic cost of the radix-2 FFT

We count real multiplications and real additions when applying the factors of a Fourier matrix
in succession. The cost of a sparse matrix-vector product counts one multiplication for each
nonzero entry, followed by the additions needed to sum each row. The complex multiplication
cost depends on the constant. Fourth roots of unity cost nothing, primitive eighth roots
cost two real operations of each kind, and the general multiplication rule costs three
of each kind.

For either radix-2 factor list, the number of real multiplications is
`(3/2)Nt - 5N + 8` and the number of real additions is `(7/2)Nt - 5N + 8`,
where `N = 2^t` and `2 ≤ t`. Each stage contributes `2N` real butterfly additions.
In each block of size at least eight, the upper half of the twiddle diagonal has two
fourth roots of unity and two primitive eighth roots of unity. This gives the same
twiddle contribution to both operation counts.

## References

* G. Plonka, D. Potts, G. Steidl, M. Tasche, *Numerical Fourier Analysis*, Birkhäuser, 2018,
  §5.2.5, pp. 250–253.
-/

public section

open Complex Finset Matrix
open scoped Real

namespace TauCeti

/-- The real multiplication and addition counts for a complex constant multiplication.
Fourth roots of unity are free and primitive eighth roots cost two operations of each kind. -/
noncomputable def constMulCost (c : ℂ) : ℕ × ℕ :=
  if c ^ 4 = 1 then (0, 0) else if c ^ 4 = -1 then (2, 2) else (3, 3)

/-- The cost is determined by whether the fourth power is `1`, `-1`, or neither. -/
theorem constMulCost_def (c : ℂ) :
    constMulCost c = if c ^ 4 = 1 then (0, 0) else if c ^ 4 = -1 then (2, 2) else (3, 3) := (rfl)

/-- Fourth roots of unity can act by sign changes and exchanges of coordinates. -/
theorem constMulCost_of_pow_four_eq_one {c : ℂ} (hc : c ^ 4 = 1) :
    constMulCost c = 0 := by
  simp [constMulCost, hc]

/-- Multiplication by a primitive eighth root costs two operations of each kind. -/
theorem constMulCost_of_pow_four_eq_neg_one {c : ℂ} (hc : c ^ 4 = -1) :
    constMulCost c = (2, 2) := by
  norm_num [constMulCost, hc]

/-- Constants whose fourth power differs from either sign use the general multiplication rule. -/
theorem constMulCost_of_pow_four_ne {c : ℂ} (h₁ : c ^ 4 ≠ 1) (h₂ : c ^ 4 ≠ -1) :
    constMulCost c = (3, 3) := by
  simp [constMulCost, h₁, h₂]

/-- Multiplication by `1` is free. -/
@[simp] theorem constMulCost_one : constMulCost 1 = 0 :=
  constMulCost_of_pow_four_eq_one (by simp)

/-- A sign change is free. -/
@[simp] theorem constMulCost_neg_one : constMulCost (-1) = 0 :=
  constMulCost_of_pow_four_eq_one (by norm_num)

/-- A quarter turn is free. -/
@[simp] theorem constMulCost_I : constMulCost I = 0 :=
  constMulCost_of_pow_four_eq_one (by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]; simp)

/-- A negative quarter turn is free. -/
@[simp] theorem constMulCost_neg_I : constMulCost (-I) = 0 :=
  constMulCost_of_pow_four_eq_one (by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]; simp)

end TauCeti

open TauCeti (constMulCost)

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The real multiplication and addition counts for applying a complex matrix row by row.
Each nonzero entry incurs its constant multiplication cost. A row with `k` nonzero entries
then takes `k - 1` complex additions, at two real additions each. -/
noncomputable def mulVecCost (A : Matrix ι κ ℂ) : ℕ × ℕ := by
  classical
  exact ∑ i, ((0, 2 * ((univ.filter fun j => A i j ≠ 0).card - 1)) +
    ∑ j ∈ univ.filter (fun j => A i j ≠ 0), constMulCost (A i j))

/-- The contribution of each row consists of summation and constant multiplication costs. -/
theorem mulVecCost_def (A : Matrix ι κ ℂ) :
    letI := Classical.decEq ℂ
    A.mulVecCost = ∑ i, ((0, 2 * ((univ.filter fun j => A i j ≠ 0).card - 1)) +
      ∑ j ∈ univ.filter (fun j => A i j ≠ 0), constMulCost (A i j)) := by
  classical
  rfl

/-- Empty rows of the zero matrix incur no arithmetic cost. -/
@[simp] theorem mulVecCost_zero : (0 : Matrix ι κ ℂ).mulVecCost = 0 := by
  classical
  rw [mulVecCost_def]
  simp

/-- In each row of a diagonal matrix, only the diagonal entry can contribute to the cost. -/
theorem mulVecCost_diagonal [DecidableEq ι] (d : ι → ℂ) :
    (diagonal d).mulVecCost = ∑ i, if d i = 0 then 0 else constMulCost (d i) := by
  classical
  rw [mulVecCost_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : d i = 0
  · simp [diagonal_apply, h]
  · have hs : univ.filter (fun j => diagonal d i j ≠ 0) = {i} := by
      ext j
      by_cases hij : i = j
      · subst j
        simp [h]
      · simp [diagonal_apply, hij, Ne.symm hij]
    simp [hs, h]

/-- A permutation has one unit entry per row and incurs zero arithmetic cost. -/
@[simp] theorem mulVecCost_permMatrix [DecidableEq ι] (e : Equiv.Perm ι) :
    (e.permMatrix ℂ).mulVecCost = 0 := by
  classical
  rw [mulVecCost_def]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hs : univ.filter (fun j => e.permMatrix ℂ i j ≠ 0) = {e i} := by
    ext j
    simp [eq_comm]
  rw [hs]
  simp

end Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The cost of applying a list of matrix factors, adding the costs of the individual factors. -/
noncomputable def factorizationCost (l : List (Matrix ι ι ℂ)) : ℕ × ℕ :=
  (l.map Matrix.mulVecCost).sum

/-- The cost of a factor list is the sum of its sparse matrix-vector costs. -/
theorem factorizationCost_def (l : List (Matrix ι ι ℂ)) :
    factorizationCost l = (l.map Matrix.mulVecCost).sum := (rfl)

/-- The empty factor list incurs zero arithmetic cost. -/
@[simp] theorem factorizationCost_nil :
    factorizationCost ([] : List (Matrix ι ι ℂ)) = 0 := (rfl)

/-- The cost of prepending a factor is the sum of its cost and the cost of the other factors. -/
@[simp] theorem factorizationCost_cons (A : Matrix ι ι ℂ) (l : List (Matrix ι ι ℂ)) :
    factorizationCost (A :: l) = A.mulVecCost + factorizationCost l := (rfl)

/-- Concatenating lists of factors adds their costs. -/
@[simp] theorem factorizationCost_append (l m : List (Matrix ι ι ℂ)) :
    factorizationCost (l ++ m) = factorizationCost l + factorizationCost m := by
  simp [factorizationCost]

/-- Reversing the order of the factors has the same arithmetic cost. -/
@[simp] theorem factorizationCost_reverse (l : List (Matrix ι ι ℂ)) :
    factorizationCost l.reverse = factorizationCost l := by
  simp [factorizationCost, List.map_reverse, List.sum_reverse]

/-! ### Costs of the radix-2 factors -/

/-- Stage indices arranged as the block number, the half-block bit, and the offset. -/
private def stageIndex {t n : ℕ} (hn : n + 1 ≤ t) :
    Fin (2 ^ (t - (n + 1))) × (Fin 2 × Fin (2 ^ n)) ≃ ZMod (2 ^ t) :=
  ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv).trans
    ((finCongr (by rw [← pow_succ' 2 n, ← pow_add, Nat.sub_add_cancel hn])).trans
      (ZMod.finEquiv _).toEquiv)

private theorem stageIndex_val {t n : ℕ} (hn : n + 1 ≤ t)
    (x : Fin (2 ^ (t - (n + 1))) × (Fin 2 × Fin (2 ^ n))) :
    (stageIndex hn x).val = x.2.2.val + 2 ^ n * x.2.1.val + 2 ^ (n + 1) * x.1.val := by
  have hfin (m : ℕ) [NeZero m] (i : Fin m) : ((ZMod.finEquiv m).toEquiv i).val = i.val := by
    cases m with
    | zero => exact Fin.elim0 i
    | succ m => rfl
  simp only [stageIndex, Equiv.trans_apply]
  rw [hfin, finCongr_apply_coe, pow_succ']
  rfl

private theorem stageIndex_div {t n : ℕ} (hn : n + 1 ≤ t)
    (x : Fin (2 ^ (t - (n + 1))) × (Fin 2 × Fin (2 ^ n))) :
    (stageIndex hn x).val / 2 ^ (n + 1) = x.1.val := by
  have hn' : x.2.2.val + 2 ^ n * x.2.1.val < 2 ^ (n + 1) := by
    rw [pow_succ']
    exact (finProdFinEquiv x.2).isLt
  rw [stageIndex_val, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hn', zero_add]

private theorem stageIndex_mod {t n : ℕ} (hn : n + 1 ≤ t)
    (x : Fin (2 ^ (t - (n + 1))) × (Fin 2 × Fin (2 ^ n))) :
    (stageIndex hn x).val % 2 ^ n = x.2.2.val := by
  rw [stageIndex_val, pow_succ', mul_assoc, mul_left_comm 2, Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2.2.isLt]

private theorem stageIndex_mod_succ {t n : ℕ} (hn : n + 1 ≤ t)
    (x : Fin (2 ^ (t - (n + 1))) × (Fin 2 × Fin (2 ^ n))) :
    (stageIndex hn x).val % 2 ^ (n + 1) = x.2.2.val + 2 ^ n * x.2.1.val := by
  rw [stageIndex_val, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  rw [pow_succ']
  exact (finProdFinEquiv x.2).isLt

private theorem butterflyMatrix_apply_ne_zero_iff (t n : ℕ) (i j : ZMod (2 ^ t)) :
    butterflyMatrix t n i j ≠ 0 ↔
      i.val / 2 ^ n = j.val / 2 ^ n ∧ i.val % 2 ^ (n - 1) = j.val % 2 ^ (n - 1) := by
  rw [butterflyMatrix_apply]
  split_ifs <;> simp_all

private theorem card_filter_butterflyMatrix {t n : ℕ} (hn : n + 1 ≤ t) (i : ZMod (2 ^ t)) :
    #{j | butterflyMatrix t (n + 1) i j ≠ 0} = 2 := by
  classical
  let e := stageIndex hn
  rw [← e.apply_symm_apply i, Finset.card_filter]
  rw [← e.sum_comp (fun j => if butterflyMatrix t (n + 1) (e (e.symm i)) j ≠ 0 then 1 else 0)]
  simp only [butterflyMatrix_apply_ne_zero_iff, Nat.add_sub_cancel]
  simp only [e, stageIndex_div, stageIndex_mod, Fin.val_inj]
  simp only [Fintype.sum_prod_type]
  calc
    _ = ∑ a, if ((stageIndex hn).symm i).1 = a then 2 else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : ((stageIndex hn).symm i).1 = a <;> simp [ha]
    _ = 2 := by simp

/-- Each butterfly row adds or subtracts two complex inputs with free sign changes. -/
theorem mulVecCost_butterflyMatrix {t n : ℕ} (hn : n + 1 ≤ t) :
    (butterflyMatrix t (n + 1)).mulVecCost = (0, 2 * 2 ^ t) := by
  classical
  rw [mulVecCost_def]
  have hcost (i j : ZMod (2 ^ t))
      (h : j ∈ univ.filter (fun j => butterflyMatrix t (n + 1) i j ≠ 0)) :
      constMulCost (butterflyMatrix t (n + 1) i j) = 0 := by
    have hj := (Finset.mem_filter.mp h).2
    rw [butterflyMatrix_apply_ne_zero_iff] at hj
    rw [butterflyMatrix_apply, ite_eq_left hj]
    split_ifs <;> simp
  simp_rw [card_filter_butterflyMatrix hn, Finset.sum_eq_zero (hcost _)]
  simp [Prod.smul_mk, Nat.mul_comm]

/-- The twiddle cost is the sum over the roots on the upper half of one block,
repeated for every block. -/
theorem mulVecCost_twiddleMatrix {t n : ℕ} (hn : n + 1 ≤ t) :
    (twiddleMatrix t (n + 1)).mulVecCost =
      2 ^ (t - (n + 1)) • ∑ r : Fin (2 ^ n),
        constMulCost (cexp (-(2 * π * I * (r.val : ℂ) / (2 ^ (n + 1) : ℕ)))) := by
  classical
  rw [twiddleMatrix_eq_diagonal, mulVecCost_diagonal]
  simp only [Nat.add_sub_cancel, apply_ite, ite_self, constMulCost_one]
  rw [← (stageIndex hn).sum_comp]
  simp only [Fintype.sum_prod_type, stageIndex_mod_succ, Fin.sum_univ_two, Fin.val_zero,
    Fin.val_one, mul_zero, mul_one, add_zero, Nat.not_le_of_lt (Fin.isLt _), ite_false,
    le_add_self, ite_true, Nat.add_sub_cancel, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Complex.exp_ne_zero, nsmul_zero, zero_add]

private theorem twiddle_pow_eq_one_iff (n r k : ℕ) :
    cexp (-(2 * π * I * (r : ℂ) / (2 ^ n : ℕ))) ^ k = 1 ↔ 2 ^ n ∣ r * k := by
  have he : cexp (-(2 * π * I * (r : ℂ) / (2 ^ n : ℕ))) =
      (cexp (2 * π * I / (2 ^ n : ℕ)))⁻¹ ^ r := by
    rw [← Complex.exp_neg, ← Complex.exp_natCast_mul]
    congr 1
    ring
  rw [he, ← pow_mul, inv_pow, inv_eq_one]
  exact (Complex.isPrimitiveRoot_exp (2 ^ n) (by positivity)).pow_eq_one_iff_dvd _

/-- In the half-block of a stage of size `2^(n+3)`, offset `r` costs zero for
multiples of `2^(n+1)`, two for the other multiples of `2^n`, and three otherwise. -/
private theorem constMulCost_twiddle_pow (n r : ℕ) :
    constMulCost (cexp (-(2 * π * I * (r : ℂ) / (2 ^ (n + 3) : ℕ)))) =
      if 2 ^ (n + 1) ∣ r then 0 else if 2 ^ n ∣ r then (2, 2) else (3, 3) := by
  let c := cexp (-(2 * π * I * (r : ℂ) / (2 ^ (n + 3) : ℕ)))
  have h4 : c ^ 4 = 1 ↔ 2 ^ (n + 1) ∣ r := by
    rw [twiddle_pow_eq_one_iff, show n + 3 = n + 1 + 2 by omega, pow_add]
    exact mul_dvd_mul_iff_right (by decide : (4 : ℕ) ≠ 0)
  have h8 : (c ^ 4) ^ 2 = 1 ↔ 2 ^ n ∣ r := by
    rw [← pow_mul, twiddle_pow_eq_one_iff, pow_add]
    exact mul_dvd_mul_iff_right (by decide : (8 : ℕ) ≠ 0)
  rw [sq_eq_one_iff] at h8
  by_cases h : 2 ^ (n + 1) ∣ r
  · rw [ite_eq_left h, constMulCost_of_pow_four_eq_one (h4.mpr h)]
  · have h₁ := h4.not.mpr h
    simp only [ite_eq_right h, h₁, false_or] at h8 ⊢
    by_cases h' : 2 ^ n ∣ r
    · rw [ite_eq_left h', constMulCost_of_pow_four_eq_neg_one (h8.mpr h')]
    · rw [ite_eq_right h', constMulCost_of_pow_four_ne h₁ (h8.not.mpr h')]

private theorem sum_cost_twiddle_block (n : ℕ) :
    (∑ r : Fin (2 ^ (n + 2)),
      constMulCost (cexp (-(2 * π * I * (r.val : ℂ) / (2 ^ (n + 3) : ℕ))))) =
      (3 * 2 ^ (n + 2) - 8, 3 * 2 ^ (n + 2) - 8) := by
  let e : Fin 4 × Fin (2 ^ n) ≃ Fin (2 ^ (n + 2)) :=
    finProdFinEquiv.trans (finCongr (by rw [pow_add, mul_comm]; rfl))
  simp_rw [constMulCost_twiddle_pow]
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  -- Residue zero gives the four exceptional offsets and the other residues give only
  -- general multiplications.
  have hlocal (r : Fin (2 ^ n)) :
      (∑ q : Fin 4, if 2 ^ (n + 1) ∣ (e (q, r)).val then (0 : ℕ × ℕ)
        else if 2 ^ n ∣ (e (q, r)).val then (2, 2) else (3, 3)) =
        if r = 0 then (4, 4) else (12, 12) := by
    have hv (q : Fin 4) : (e (q, r)).val = r.val + 2 ^ n * q.val := (rfl)
    simp only [hv, pow_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    by_cases hr : r = 0
    · subst r
      have h2 : ¬ 2 ^ n * 2 ∣ 2 ^ n := by
        simpa only [mul_one] using
          (mul_dvd_mul_iff_left (pow_ne_zero n (by decide : (2 : ℕ) ≠ 0))
            (b := 2) (c := 1)).not.mpr (by decide)
      simp [h2, mul_dvd_mul_iff_left (pow_ne_zero n (by decide : (2 : ℕ) ≠ 0))]
    · have hnd : ¬ 2 ^ n ∣ r.val :=
        fun h => hr (Fin.val_eq_zero_iff.mp (Nat.eq_zero_of_dvd_of_lt h r.isLt))
      have hnd' (q : ℕ) : ¬ 2 ^ n ∣ r.val + 2 ^ n * q := by
        intro h
        apply hnd
        simpa only [Nat.add_sub_cancel] using Nat.dvd_sub h (dvd_mul_right (2 ^ n) q)
      have hnd'' (q : ℕ) : ¬ 2 ^ n * 2 ∣ r.val + 2 ^ n * q :=
        fun h => hnd' q (dvd_trans (dvd_mul_right _ _) h)
      have hnd₀ : ¬ 2 ^ n * 2 ∣ r.val := by simpa using hnd'' 0
      have hnd₁ : ¬ 2 ^ n * 2 ∣ r.val + 2 ^ n := by simpa using hnd'' 1
      simp [hr, hnd, hnd', hnd'', hnd₀, hnd₁]
  simp_rw [hlocal]
  rw [Finset.sum_ite]
  simp only [Finset.filter_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_singleton, one_nsmul]
  have hcard : (univ.filter (fun r : Fin (2 ^ n) => ¬ r = 0)).card = 2 ^ n - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  rw [hcard]
  simp only [Prod.smul_mk, nsmul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq, pow_add]
  have hp : 0 < 2 ^ n := by positivity
  norm_num; omega

/-- A stage on blocks of size `2^(n+3)` has two free twiddles and two primitive eighth roots
in each upper half-block. Every other upper-half entry incurs three operations of each kind. -/
theorem mulVecCost_twiddleMatrix_add_three {t n : ℕ} (hn : n + 3 ≤ t) :
    (twiddleMatrix t (n + 3)).mulVecCost =
      2 ^ (t - (n + 3)) • (3 * 2 ^ (n + 2) - 8, 3 * 2 ^ (n + 2) - 8) := by
  rw [← sum_cost_twiddle_block]
  exact mulVecCost_twiddleMatrix (n := n + 2) hn

/-- The first two twiddle stages use only fourth roots of unity and incur zero cost. -/
theorem mulVecCost_twiddleMatrix_of_le_one (t : ℕ) {n : ℕ} (hs : n ≤ 1) :
    (twiddleMatrix t (n + 1)).mulVecCost = 0 := by
  classical
  rw [twiddleMatrix_eq_diagonal, mulVecCost_diagonal]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [Nat.add_sub_cancel, apply_ite, ite_self, constMulCost_one]
  by_cases h : 2 ^ n ≤ i.val % 2 ^ (n + 1)
  · simp only [h, ite_true, Complex.exp_ne_zero, ite_false]
    apply constMulCost_of_pow_four_eq_one
    rw [twiddle_pow_eq_one_iff]
    exact dvd_trans (by interval_cases n <;> decide : 2 ^ (n + 1) ∣ 4) (dvd_mul_left 4 _)
  · simp [h]

private theorem cast_mulVecCost_twiddleMatrix_add_three {t n : ℕ} (hn : n + 3 ≤ t) :
    let c := (twiddleMatrix t (n + 3)).mulVecCost
    ((c.1 : ℤ), (c.2 : ℤ)) =
      (3 * 2 ^ (t - 1) - 8 * 2 ^ (t - (n + 3)), 3 * 2 ^ (t - 1) - 8 * 2 ^ (t - (n + 3))) := by
  dsimp only
  rw [mulVecCost_twiddleMatrix_add_three hn, Prod.smul_mk, nsmul_eq_mul]
  have hle : 8 ≤ 3 * 2 ^ (n + 2) := by
    rw [pow_add]
    have hp : 0 < 2 ^ n := by positivity
    omega
  push_cast [Nat.cast_sub hle]
  have he : t - (n + 3) + (n + 2) = t - 1 := by omega
  simp only [Prod.mk.injEq, and_self]
  rw [mul_sub, mul_left_comm _ 3, ← pow_add, he, mul_comm _ 8]

/-! ### The total cost of the factorizations -/

/-- The partial cost through stage `k + 2`, excluding the permutation. -/
private theorem cast_factorizationCost_stagePrefix {t k : ℕ} (hk : k + 2 ≤ t) :
    let c := factorizationCost ((List.range (k + 2)).flatMap
      fun i => [twiddleMatrix t (i + 1), butterflyMatrix t (i + 1)])
    let m : ℤ := 3 * 2 ^ (t - 1) * k - 8 * 2 ^ (t - 2) + 8 * 2 ^ (t - (k + 2))
    ((c.1 : ℤ), (c.2 : ℤ)) = (m, m + 2 * 2 ^ t * (k + 2)) := by
  dsimp only
  induction k with
  | zero =>
    have h₁ : 0 + 1 ≤ t := by omega
    simp [List.range_succ, mulVecCost_twiddleMatrix_of_le_one t (n := 0) (by decide),
      mulVecCost_twiddleMatrix_of_le_one t (n := 1) (by decide),
      mulVecCost_butterflyMatrix h₁, mulVecCost_butterflyMatrix (n := 1) hk]
    ring
  | succ k ih =>
    have hk' : k + 2 ≤ t := by omega
    have hn : k + 3 ≤ t := by omega
    -- Adding the next twiddle stage halves the number of blocks in the remaining correction term.
    have hpow : (2 : ℤ) ^ (t - (k + 2)) = 2 * 2 ^ (t - (k + 3)) := by
      rw [show t - (k + 2) = t - (k + 3) + 1 by omega, pow_succ']
    have hcast := cast_mulVecCost_twiddleMatrix_add_three hn
    simp only [List.range_succ (n := k + 2), List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, factorizationCost_append,
      factorizationCost_cons, factorizationCost_nil, add_zero, Prod.fst_add, Prod.snd_add,
      Nat.cast_add, mulVecCost_butterflyMatrix hn, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    have hfst := congrArg Prod.fst (ih hk')
    have hsnd := congrArg Prod.snd (ih hk')
    have ht₁ := congrArg Prod.fst hcast
    have ht₂ := congrArg Prod.snd hcast
    simp only at hfst hsnd ht₁ ht₂
    rw [hfst, hsnd, ht₁, ht₂, hpow]
    push_cast
    congr 1 <;> ring

/-- Both radix-2 factorizations use `(3/2)Nt - 5N + 8` real multiplications and
`(7/2)Nt - 5N + 8` real additions, for `N = 2^t` and `t ≥ 2`. -/
theorem factorizationCost_sandeTukey_and_cooleyTukey (t : ℕ) (ht : 2 ≤ t) :
    ((factorizationCost (sandeTukeyFactors t)).1 : ℤ) = 3 * 2 ^ (t - 1) * t - 5 * 2 ^ t + 8 ∧
      ((factorizationCost (sandeTukeyFactors t)).2 : ℤ) = 7 * 2 ^ (t - 1) * t - 5 * 2 ^ t + 8 ∧
      factorizationCost (cooleyTukeyFactors t) = factorizationCost (sandeTukeyFactors t) := by
  refine ⟨?_, ?_, by rw [cooleyTukeyFactors_eq_reverse, factorizationCost_reverse]⟩
  all_goals
    simp only [sandeTukeyFactors_def, factorizationCost_cons, mulVecCost_permMatrix, zero_add]
    have hk : t - 2 + 2 = t := Nat.sub_add_cancel ht
    have h := cast_factorizationCost_stagePrefix (t := t) (k := t - 2) hk.le
    simp only [hk, Nat.sub_self, pow_zero, mul_one] at h
    have h₁ : (2 : ℤ) ^ t = 2 * 2 ^ (t - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ t)]
    have h₂ : (2 : ℤ) ^ (t - 1) = 2 * 2 ^ (t - 2) := by
      rw [← pow_succ', show t - 2 + 1 = t - 1 by omega]
    have hf := congrArg Prod.fst h
    have hs := congrArg Prod.snd h
    simp only at hf hs
    first | rw [hf] | rw [hs]
    push_cast [Nat.cast_sub ht]
    rw [h₁, h₂]
    ring

end TauCeti
