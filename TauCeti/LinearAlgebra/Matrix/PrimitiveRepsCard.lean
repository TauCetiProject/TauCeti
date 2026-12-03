/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
public import TauCeti.NumberTheory.ArithmeticFunction.DedekindPsi
import Mathlib.Data.Finset.NatDivisors

/-!
# Counting primitive upper-triangular representatives

Over a factor pair `a * d = |n|`, primitivity requires the upper-right entry modulo `d` to be
coprime to `gcd a d`. The resulting divisor sum is multiplicative and equals Dedekind's ψ on
prime powers, which determines it at every level.

The divisor-sum argument is adapted from Xiangmiao Yin's proof in
`SmwYin/XYin` (commit `4a4dad60387c`), `XYin/PhD/Cox/CoxMatrices/Cardinality.lean`.
-/

public section

open Matrix

namespace FixedDetMatrices

private theorem isPrimitive_iff_coprime_entries {n : ℤ} (A : reps n) :
    TauCeti.IsPrimitive A.val.val ↔
      ((A.val.val 0 0).natAbs.gcd (A.val.val 1 1).natAbs).Coprime (A.val.val 0 1).natAbs := by
  let g := ((A.val.val 0 0).natAbs.gcd (A.val.val 1 1).natAbs).gcd (A.val.val 0 1).natAbs
  change _ ↔ g = 1
  constructor
  · intro h
    have hdiv (i j : Fin 2) : (g : ℤ) ∣ A.val.val i j := by
      rw [Int.natCast_dvd]
      fin_cases i <;> fin_cases j
      exacts [(Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _), Nat.gcd_dvd_right _ _,
        by simp [A.property.1], (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)]
    apply h.eq_one_of_eq_nsmul (w := Matrix.of fun i j ↦ A.val.val i j / g)
    ext i j
    exact (Int.mul_ediv_cancel' (hdiv i j)).symm
  · intro hg
    have hne : A.val.val ≠ 0 := fun h ↦ (ne_of_gt A.property.2.1) (congrFun (congrFun h 0) 0)
    obtain ⟨k, B, hk, hB, he⟩ := TauCeti.exists_eq_zsmul_isPrimitive hne
    have hd (i j : Fin 2) : k.natAbs ∣ (A.val.val i j).natAbs := by
      rw [he, Matrix.smul_apply, zsmul_eq_mul, Int.natAbs_mul]
      exact dvd_mul_right _ _
    have hone : k.natAbs ∣ 1 :=
      hg ▸ (Nat.dvd_gcd (Nat.dvd_gcd (hd 0 0) (hd 1 1)) (hd 0 1) : k.natAbs ∣ g)
    have hk1 : k = 1 := by
      have := Nat.dvd_one.mp hone
      omega
    simpa [he, hk1] using hB

private theorem card_filter_range_coprime_mul (g k : ℕ) :
    ((Finset.range (k * g)).filter (g.Coprime ·)).card = k * g.totient := by
  rw [← Nat.count_eq_card_filter_range]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.count_add']
    simp only [Nat.coprime_add_self_right]
    rw [ih, Nat.count_eq_card_filter_range, ← Nat.totient_eq_card_coprime, Nat.succ_mul]

private def fiberCount (n d : ℕ) : ℕ :=
  (d / Nat.gcd (n / d) d) * (Nat.gcd (n / d) d).totient

private theorem fiberCount_mul_of_coprime {m n d e : ℕ}
    (hmn : m.Coprime n) (hd : d ∣ m) (he : e ∣ n) :
    fiberCount (m * n) (d * e) =
      fiberCount m d * fiberCount n e := by
  have hMd : m / d ∣ m := ⟨d, (Nat.div_mul_cancel hd).symm⟩
  have hNe : n / e ∣ n := ⟨e, (Nat.div_mul_cancel he).symm⟩
  have hde : d.Coprime e :=
    (hmn.coprime_dvd_left hd).coprime_dvd_right he
  have hNd : (n / e).Coprime d :=
    ((hmn.coprime_dvd_left hd).coprime_dvd_right hNe).symm
  have hMe : (m / d).Coprime e :=
    (hmn.coprime_dvd_left hMd).coprime_dvd_right he
  have hgcd : Nat.gcd (m / d * (n / e)) (d * e) =
      Nat.gcd (m / d) d * Nat.gcd (n / e) e := by
    rw [hde.gcd_mul, hNd.gcd_mul_right_cancel, hMe.gcd_mul_left_cancel]
  have hgg : (Nat.gcd (m / d) d).Coprime (Nat.gcd (n / e) e) :=
    (hmn.coprime_dvd_left ((Nat.gcd_dvd_right _ _).trans hd)).coprime_dvd_right
      ((Nat.gcd_dvd_right _ _).trans he)
  unfold fiberCount
  rw [← Nat.div_mul_div_comm hd he, hgcd,
    ← Nat.div_mul_div_comm (Nat.gcd_dvd_right (m / d) d)
      (Nat.gcd_dvd_right (n / e) e), Nat.totient_mul hgg]
  ring

private def primitiveCount (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, fiberCount n d

private theorem primitiveCount_mul_of_coprime {m n : ℕ} (hmn : m.Coprime n) :
    primitiveCount (m * n) = primitiveCount m * primitiveCount n := by
  classical
  unfold primitiveCount
  rw [hmn.divisors_mul, Finset.sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach,
    fiberCount (m * n) (x.val.1 * x.val.2)) = _
  rw [Finset.sum_attach _ (fun x : ℕ × ℕ ↦ fiberCount (m * n) (x.1 * x.2)),
    Finset.sum_product, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  exact fiberCount_mul_of_coprime hmn
    (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors he)

private theorem fiberCount_prime_pow_of_lt {p e i : ℕ}
    (hp : p.Prime) (hie : i < e) :
    fiberCount (p ^ e) (p ^ i) = (p ^ i).totient := by
  have hle : i ≤ e := hie.le
  have hsub : 0 < e - i := Nat.sub_pos_of_lt hie
  rw [fiberCount, Nat.pow_div hle hp.pos]
  by_cases hhalf : e - i ≤ i
  · have hgcd : Nat.gcd (p ^ (e - i)) (p ^ i) = p ^ (e - i) :=
      Nat.gcd_eq_left_iff_dvd.mpr (Nat.pow_dvd_pow p hhalf)
    have hi : 0 < i := by omega
    rw [hgcd, Nat.pow_div hhalf hp.pos,
      Nat.totient_prime_pow hp (n := e - i) hsub,
      Nat.totient_prime_pow hp (n := i) hi]
    rw [← mul_assoc, ← Nat.pow_add]
    have hexp : i - (e - i) + (e - i - 1) = i - 1 := by omega
    rw [hexp]
  · have hil : i ≤ e - i := Nat.le_of_not_ge hhalf
    have hgcd : Nat.gcd (p ^ (e - i)) (p ^ i) = p ^ i :=
      Nat.gcd_eq_right_iff_dvd.mpr (Nat.pow_dvd_pow p hil)
    rw [hgcd, Nat.div_self (pow_pos hp.pos i), one_mul]

private theorem fiberCount_self (n : ℕ) : fiberCount n n = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [fiberCount]
  · simp [fiberCount, Nat.div_self (Nat.pos_of_ne_zero hn)]

private theorem primitiveCount_prime_pow {p e : ℕ}
    (hp : p.Prime) (he : 0 < e) :
    primitiveCount (p ^ e) = p ^ e + p ^ (e - 1) := by
  rw [primitiveCount, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ]
  have hsum :
      (∑ i ∈ Finset.range e, fiberCount (p ^ e) (p ^ i)) =
        p ^ (e - 1) := by
    calc
      _ = ∑ i ∈ Finset.range e, (p ^ i).totient := by
        apply Finset.sum_congr rfl
        intro i hi
        exact fiberCount_prime_pow_of_lt hp (Finset.mem_range.mp hi)
      _ = ∑ d ∈ (p ^ (e - 1)).divisors, d.totient := by
        rw [Nat.sum_divisors_prime_pow hp]
        congr 2
        omega
      _ = p ^ (e - 1) := Nat.sum_totient _
  rw [hsum, fiberCount_self, add_comm]

private theorem primitiveCount_eq_psi (n : ℕ) :
    (primitiveCount n : ℤ) = ArithmeticFunction.dedekindPsi n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    rw [primitiveCount_prime_pow hp hk, ArithmeticFunction.dedekindPsi_apply_prime_pow hp hk.ne']
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp [pow_succ, mul_add]
  | zero => simp [primitiveCount]
  | one => simp [primitiveCount, fiberCount]
  | coprime a b _ _ hab ha hb =>
    rw [primitiveCount_mul_of_coprime hab, Nat.cast_mul, ha, hb,
      ArithmeticFunction.isMultiplicative_dedekindPsi.map_mul_of_coprime hab]

private theorem sum_coprime_residues (a d : ℕ) :
    (∑ b : Fin d, if (a.gcd d).Coprime b.val then 1 else 0) =
      d / a.gcd d * (a.gcd d).totient := by
  rw [Fin.sum_univ_eq_sum_range (fun b ↦ if (a.gcd d).Coprime b then 1 else 0) d,
    ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  have h := card_filter_range_coprime_mul (a.gcd d) (d / a.gcd d)
  rwa [Nat.div_mul_cancel (Nat.gcd_dvd_right a d)] at h

/-- The primitive representatives of determinant `n` are counted by Dedekind's ψ of `|n|`. -/
theorem card_primitiveReps (n : ℤ) :
    ((primitiveReps n).card : ℤ) = ArithmeticFunction.dedekindPsi n.natAbs := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · have h : primitiveReps 0 = ∅ := by ext; simp
    simp [h]
  rw [← primitiveCount_eq_psi]
  congr 1
  have hcard : (primitiveReps n).card =
      ∑ A : reps n, if TauCeti.IsPrimitive A.val.val then 1 else 0 := by
    have he : primitiveReps n = (reps n).toFinset.filter (fun A ↦ TauCeti.IsPrimitive A.val) := by
      ext
      simp
    rw [he, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_subtype (reps n).toFinset (fun _ ↦ Set.mem_toFinset) _
  rw [hcard, ← (repsEquiv hn).symm.sum_comp, Fintype.sum_sigma]
  simp_rw [isPrimitive_iff_coprime_entries, coe_repsEquiv_symm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.of_apply, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hn, one_mul]
  simp_rw [sum_coprime_residues]
  rw [Finset.sum_coe_sort n.natAbs.divisorsAntidiagonal
    (fun p ↦ p.2 / p.1.gcd p.2 * (p.1.gcd p.2).totient),
    Nat.sum_divisorsAntidiagonal' (fun a d ↦ d / a.gcd d * (a.gcd d).totient)]
  rfl

end FixedDetMatrices
