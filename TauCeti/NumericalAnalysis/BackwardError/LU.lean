/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.NumericalAnalysis.BackwardError.Residual
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Backward error of LU factorization

Computed LU factors `L̂`, `Û` of an `m × n` matrix `A`, `n ≤ m`, by Doolittle's formulas with the
inner sums in any order, satisfy `|L̂ Û - A| ≤ γₙ |L̂| |Û|` entrywise. All variants of Gaussian
elimination perform the same operations up to the order of the inner sums, so this covers them.
Each entry of `L̂ Û - A` is the error of one computed residual (`IsComputedResidual`) or residual
quotient (`IsComputedResidualQuotient`).

## Main definitions

* `TauCeti.IsRoundedLU rnd u hnm A L U`: `L`, `U` are computed LU factors of `A`.

## Main results

* `TauCeti.IsRoundedLU.abs_residual_le`: `|L̂ Û - A| ≤ γₙ |L̂| |Û|` if the pivots used as divisors
  are nonzero and `n u < 1`.
* `TauCeti.exists_backwardError_of_factors`: **composition of backward errors**, if
  `|L U - A| ≤ α |L| |U|`, `(L + ΔL) y = b` with `|ΔL| ≤ β |L|` and `(U + ΔU) x = y` with
  `|ΔU| ≤ γ |U|`, then `(A + ΔA) x = b` with `|ΔA| ≤ (α + β + γ + β γ) |L| |U|`.
* `TauCeti.IsRoundedLU.abs_mul_abs_le`: for nonnegative factors and `n u < 1/2`,
  `|L̂| |Û| ≤ |A| / (1 - γₙ)`.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  Theorem 9.3, p. 175 (the residual bound), proof of Theorem 9.4, p. 175 (the composition), and
  (9.8), p. 176 (nonnegative factors).
* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997, § 2.4.2, pp. 46–48.

The residual bound has the shape of `IsRoundedElimination.abs_residual_le` in
`NASC/DirectMethods/BackwardError.lean` of B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>), which treats a fixed summation order.
-/

public section

noncomputable section

namespace TauCeti

open Matrix

/-- `L`, `U` are computed LU factors of the `m × n` matrix `A`, `n ≤ m`, by Doolittle's
formulas with the inner sums in any order: `L` is unit lower trapezoidal, `U` upper triangular,
`uᵢⱼ` (`i ≤ j`) a computed residual `aᵢⱼ - ∑_{p<i} lᵢₚ uₚⱼ`, and `lᵢⱼ` (`j < i`) a computed
residual quotient `(aᵢⱼ - ∑_{p<j} lᵢₚ uₚⱼ) / uⱼⱼ`. -/
def IsRoundedLU (rnd : ℝ → ℝ) (u : ℝ) {m n : ℕ} (hnm : n ≤ m) (A L : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ (i : Fin m) (j : Fin n), (i : ℕ) < j → L i j = 0) ∧
    (∀ (i : Fin m) (j : Fin n), (i : ℕ) = j → L i j = 1) ∧ U.IsUpperTriangular ∧
    (∀ i j : Fin n, i ≤ j → IsComputedResidual rnd u (A (Fin.castLE hnm i) j)
      (fun p : Fin i ↦ L (Fin.castLE hnm i) (Fin.castLE i.isLt.le p))
      (fun p ↦ U (Fin.castLE i.isLt.le p) j) (U i j)) ∧
    ∀ (i : Fin m) (j : Fin n), (j : ℕ) < i → IsComputedResidualQuotient rnd u (A i j)
      (fun p : Fin j ↦ L i (Fin.castLE j.isLt.le p)) (fun p ↦ U (Fin.castLE j.isLt.le p) j)
      (U j j) (L i j)

/-- A sum over `Fin n` of a function vanishing above `k` splits into the sum over the indices
below `k` and the term at `k`. -/
private theorem sum_eq_sum_castLE_add {M : Type*} [AddCommMonoid M] {n : ℕ} (k : Fin n)
    (f : Fin n → M) (hf : ∀ p : Fin n, k < p → f p = 0) :
    ∑ p, f p = ∑ p : Fin k, f (Fin.castLE k.isLt.le p) + f k := by
  have hk : k ∉ Finset.univ.map (Fin.castLEEmb k.isLt.le) := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    exact fun p hp ↦ p.isLt.ne (by simpa using congrArg Fin.val hp)
  rw [← Finset.sum_subset (Finset.subset_univ (insert k (Finset.univ.map
    (Fin.castLEEmb k.isLt.le)))) fun p _ hp ↦ hf p ?_, Finset.sum_insert hk, Finset.sum_map,
    add_comm]
  · simp only [Fin.castLEEmb_apply]
  · simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and, not_or,
      not_exists] at hp
    exact lt_of_le_of_ne (not_lt.1 fun h ↦ hp.2 ⟨p, h⟩ (Fin.ext (Fin.val_castLE k.isLt.le _)))
      (Ne.symm hp.1)

/-- If `y (1 + θ₀) = c - ∑ aₚ bₚ (1 + θₚ)` with all `|θ| ≤ g`, then
`|∑ aₚ bₚ + y - c| ≤ g (∑ |aₚ| |bₚ| + |y|)`. -/
private theorem abs_sum_add_sub_le {k : ℕ} {a b θ : Fin k → ℝ} {c y θ₀ g : ℝ}
    (hθ₀ : |θ₀| ≤ g) (hθ : ∀ p, |θ p| ≤ g)
    (heq : y * (1 + θ₀) = c - ∑ p, a p * b p * (1 + θ p)) :
    |∑ p, a p * b p + y - c| ≤ g * (∑ p, |a p| * |b p| + |y|) := by
  have hc : ∑ p, a p * b p + y - c = -(y * θ₀) - ∑ p, a p * b p * θ p := by
    have : ∑ p, a p * b p * (1 + θ p) = ∑ p, a p * b p + ∑ p, a p * b p * θ p := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    linarith
  rw [hc, mul_add, Finset.mul_sum]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul, add_comm]
  refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_))
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hθ₀ (abs_nonneg _))
  rw [abs_mul, abs_mul, mul_comm g]
  exact mul_le_mul_of_nonneg_left (hθ p) (by positivity)

/-- If the products `aₚ bₚ` vanish for `p > k` and
`aₖ bₖ (1 + θ₀) = c - ∑_{p<k} aₚ bₚ (1 + θₚ)` with all `|θ| ≤ g`, then
`|∑ aₚ bₚ - c| ≤ g ∑ |aₚ| |bₚ|`. -/
private theorem abs_sum_mul_sub_le {n : ℕ} (k : Fin n) {a b : Fin n → ℝ} {θ : Fin k → ℝ}
    {c θ₀ g : ℝ} (hab : ∀ p, k < p → a p * b p = 0) (hθ₀ : |θ₀| ≤ g) (hθ : ∀ p, |θ p| ≤ g)
    (heq : a k * b k * (1 + θ₀) =
      c - ∑ p : Fin k, a (Fin.castLE k.isLt.le p) * b (Fin.castLE k.isLt.le p) * (1 + θ p)) :
    |∑ p, a p * b p - c| ≤ g * ∑ p, |a p| * |b p| := by
  have habs (p : Fin n) (hp : k < p) : |a p| * |b p| = 0 := by
    rw [← abs_mul, hab p hp, abs_zero]
  rw [sum_eq_sum_castLE_add k _ hab, sum_eq_sum_castLE_add k _ habs, ← abs_mul]
  exact abs_sum_add_sub_le hθ₀ hθ heq

/-- **Backward error of LU factorization.** If the pivots used as divisors are nonzero and
`n u < 1`, computed LU factors satisfy `|L̂ Û - A| ≤ γₙ |L̂| |Û|` entrywise. -/
theorem IsRoundedLU.abs_residual_le {rnd : ℝ → ℝ} {u : ℝ} {m n : ℕ} {hnm : n ≤ m}
    {A L : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsRoundedLU rnd u hnm A L U) (hpiv : ∀ (i : Fin m) (j : Fin n), (j : ℕ) < i → U j j ≠ 0)
    (hu : 0 ≤ u) (hn : (n : ℝ) * u < 1) :
    ∀ i j, |(L * U) i j - A i j| ≤ roundingGamma u n * (L.map abs * U.map abs) i j := by
  obtain ⟨hL0, hL1, hU, hres, hquot⟩ := h
  intro i j
  simp only [Matrix.mul_apply, Matrix.map_apply]
  rcases le_or_gt (i : ℕ) j with hij | hji
  · -- On and above the diagonal, `U i j` is a computed residual.
    obtain ⟨i, rfl⟩ : ∃ i' : Fin n, Fin.castLE hnm i' = i :=
      ⟨⟨i, hij.trans_lt j.isLt⟩, Fin.ext (Fin.val_castLE _ _)⟩
    rw [Fin.val_castLE] at hij
    obtain ⟨θ₀, θ, hθ₀, hθ, heq⟩ :=
      (hres i j (Fin.le_def.2 hij)).exists_eq (natCast_mul_lt_one_of_le i.isLt.le hn)
    refine (abs_sum_mul_sub_le i (fun p hp ↦ ?_) hθ₀ hθ ?_).trans
      (mul_le_mul_of_nonneg_right (roundingGamma_mono hu i.isLt.le hn)
        (Finset.sum_nonneg fun _ _ ↦ by positivity))
    · rw [hL0 _ _ (by rw [Fin.val_castLE]; exact Fin.lt_def.1 hp), zero_mul]
    · rwa [hL1 _ _ (Fin.val_castLE _ _), one_mul]
  · -- Below the diagonal, `L i j` is a computed residual quotient by the pivot `U j j`.
    obtain ⟨θ₀, θ, hθ₀, hθ, heq⟩ := (hquot i j hji).exists_eq (hpiv i j hji)
      (natCast_mul_lt_one_of_le (Nat.succ_le_of_lt j.isLt) hn)
    refine (abs_sum_mul_sub_le j (fun p hp ↦ ?_) hθ₀ hθ ?_).trans
      (mul_le_mul_of_nonneg_right (roundingGamma_mono hu (Nat.succ_le_of_lt j.isLt) hn)
        (Finset.sum_nonneg fun _ _ ↦ by positivity))
    · rw [hU hp, mul_zero]
    · rwa [mul_comm (L i j)]

/-- **Composition of backward errors.** If `|L U - A| ≤ α |L| |U|`, `(L + ΔL) y = b` with
`|ΔL| ≤ β |L|`, and `(U + ΔU) x = y` with `|ΔU| ≤ γ |U|`, then `(A + ΔA) x = b` with
`|ΔA| ≤ (α + β + γ + β γ) |L| |U|`. -/
theorem exists_backwardError_of_factors {l m o : Type*} [Fintype m] [Fintype o]
    {A : Matrix l o ℝ} {L ΔL : Matrix l m ℝ} {U ΔU : Matrix m o ℝ} {b : l → ℝ} {y : m → ℝ}
    {x : o → ℝ} {α β γ : ℝ}
    (hLU : ∀ i j, |(L * U) i j - A i j| ≤ α * (L.map abs * U.map abs) i j)
    (hL : (L + ΔL) *ᵥ y = b) (hΔL : ∀ i j, |ΔL i j| ≤ β * |L i j|)
    (hU : (U + ΔU) *ᵥ x = y) (hΔU : ∀ i j, |ΔU i j| ≤ γ * |U i j|) :
    ∃ ΔA : Matrix l o ℝ, (A + ΔA) *ᵥ x = b ∧
      ∀ i j, |ΔA i j| ≤ (α + β + γ + β * γ) * (L.map abs * U.map abs) i j := by
  refine ⟨L * U - A + L * ΔU + ΔL * U + ΔL * ΔU, ?_, fun i j ↦ ?_⟩
  · have hA : A + (L * U - A + L * ΔU + ΔL * U + ΔL * ΔU) = (L + ΔL) * (U + ΔU) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      abel
    rw [hA, ← Matrix.mulVec_mulVec, hU, hL]
  · -- Each product of a factor and a perturbation is bounded through `|L| |U|`.
    have hprod {s t : ℝ} {X : Matrix l m ℝ} {Y : Matrix m o ℝ}
        (hX : ∀ p, |X i p| ≤ s * |L i p|) (hY : ∀ p, |Y p j| ≤ t * |U p j|) :
        |(X * Y) i j| ≤ s * t * (L.map abs * U.map abs) i j := by
      have h := Matrix.abs_mul_apply_le_mul_apply (P := s • L.map abs) (Q := t • U.map abs)
        (fun p ↦ by rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]; exact hX p)
        (fun p ↦ by rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]; exact hY p)
      rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, smul_eq_mul] at h
    have h₁ := hprod (s := 1) (fun p ↦ (one_mul _).ge) (hΔU · j)
    have h₂ := hprod (t := 1) (hΔL i) fun p ↦ (one_mul _).ge
    have h₃ := hprod (hΔL i) (hΔU · j)
    simp only [Matrix.add_apply, Matrix.sub_apply]
    linarith [hLU i j, abs_add_le ((L * U) i j - A i j + (L * ΔU) i j + (ΔL * U) i j)
      ((ΔL * ΔU) i j), abs_add_le ((L * U) i j - A i j + (L * ΔU) i j) ((ΔL * U) i j),
      abs_add_le ((L * U) i j - A i j) ((L * ΔU) i j)]

/-- **Nonnegative factors.** If computed LU factors are nonnegative, the pivots used as divisors
are nonzero and `n u < 1/2`, then `|L̂| |Û| ≤ |A| / (1 - γₙ)` entrywise. -/
theorem IsRoundedLU.abs_mul_abs_le {rnd : ℝ → ℝ} {u : ℝ} {m n : ℕ} {hnm : n ≤ m}
    {A L : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsRoundedLU rnd u hnm A L U) (hpiv : ∀ (i : Fin m) (j : Fin n), (j : ℕ) < i → U j j ≠ 0)
    (hL : ∀ i j, 0 ≤ L i j) (hU : ∀ i j, 0 ≤ U i j) (hu : 0 ≤ u) (hn : (n : ℝ) * u < 1 / 2) :
    ∀ i j, (L.map abs * U.map abs) i j ≤ |A i j| / (1 - roundingGamma u n) := by
  intro i j
  have hγ : roundingGamma u n < 1 := by
    rw [roundingGamma_def, div_lt_one (by linarith)]
    linarith
  have habs : L.map abs * U.map abs = L * U := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, abs_of_nonneg (hL _ _), abs_of_nonneg (hU _ _)]
  have hres := h.abs_residual_le hpiv hu (by linarith) i j
  rw [habs] at hres ⊢
  rw [le_div_iff₀ (by linarith)]
  linarith [le_abs_self ((L * U) i j - A i j), abs_sub_abs_le_abs_sub ((L * U) i j) (A i j),
    le_abs_self ((L * U) i j)]

end TauCeti
