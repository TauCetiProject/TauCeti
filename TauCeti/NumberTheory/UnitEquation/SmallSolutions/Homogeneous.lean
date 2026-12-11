/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.UnitEquation.SmallSolutions.RatioInduction

import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Length
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.SupportCollision
import TauCeti.NumberTheory.Height.PowerVanishing
import TauCeti.NumberTheory.UnitEquation.SmallSolutions.DeterminantCutoff

/-!
# A uniform count for normalized homogeneous unit equations at small height

Square matrices whose rows lie on a fixed hyperplane are singular. At sufficiently small
scalar-sum height, the generic determinant gives a collision of two powered support monomials
at every such matrix. The resulting finite cover by fixed coordinate ratios allows one term
to be eliminated on each locus, keeping the coordinate normalized to one.

## References

* E. Bombieri and U. Zannier, *Algebraic points on subvarieties of G_m^n*, Theorem 1.
* W. M. Schmidt, *Heights of points on subvarieties of G_m^n*, Theorem 4.
* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables which lie
  in a multiplicative group*, Annals of Mathematics 155 (2002), Proposition 11.1.
-/

public section

open Finset Matrix MvPolynomial NumberField Real

namespace TauCeti

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι]

/-- Reindexing the generic determinant to use `Fin` variables preserves the estimates
needed in the small-height monomial collision theorem. -/
private theorem det_cutoff_of_row_height [DecidableEq ι] {m N : ℕ} {H : ℝ}
    (e : ι × ι ≃ Fin m) (y : Fin m → K)
    (hy : absoluteLogHeightAff y ≤ Fintype.card ι * H)
    (hN : log ((Fintype.card ι).factorial : ℝ) +
      (N.factorial * (Fintype.card ι).factorial + 1 : ℕ) * (Fintype.card ι : ℝ) ^ 2 * H <
        log (N + 1 : ℝ)) :
    log (∑ s ∈ (rename e (mvPolynomialX ι ι ℤ).det).support,
      |((rename e (mvPolynomialX ι ι ℤ).det).coeff s : ℝ)|) +
      (N.factorial * (rename e (mvPolynomialX ι ι ℤ).det).support.card + 1 : ℕ) *
        (rename e (mvPolynomialX ι ι ℤ).det).totalDegree * absoluteLogHeightAff y <
      log (N + 1 : ℝ) := by
  let D := (mvPolynomialX ι ι ℤ).det
  let P := rename e D
  rw [← l1Norm_eq_sum_abs_coeff]
  have hsupp : P.support.card ≤ (Fintype.card ι).factorial := by
    rw [support_rename_of_injective e.injective, card_image_of_injective _
      (Finsupp.mapDomain_injective e.injective)]
    exact card_support_det_mvPolynomialX_le
  have hdegree : P.totalDegree ≤ Fintype.card ι :=
    (totalDegree_rename_le e D).trans_eq totalDegree_det_mvPolynomialX
  have hlength : 0 < P.l1Norm := by
    rw [l1Norm_rename_of_injective _ e.injective]
    exact lt_of_le_of_ne D.l1Norm_nonneg
      (Ne.symm fun h ↦ det_mvPolynomialX_ne_zero ι ℤ ((l1Norm_eq_zero_iff D).mp h))
  refine lt_of_le_of_lt (add_le_add (log_le_log hlength ?_) ?_) hN
  · rw [l1Norm_rename_of_injective _ e.injective]
    exact l1Norm_det_mvPolynomialX_le
  · have hy₀ := absoluteLogHeightAff_nonneg y
    calc
      _ ≤ ((N.factorial * (Fintype.card ι).factorial + 1 : ℕ) : ℝ) *
          (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * H) := by gcongr
      _ = _ := by ring

variable [Algebra.IsAlgebraic ℚ K]

/-- Apply the generic determinant to rows of small scalar-sum height on one hyperplane. -/
private theorem exists_ratio_cover_of_small_height (k : ι) (a : ι → K) (ha : a k ≠ 0)
    (S : Set (ι → Kˣ)) {N : ℕ} {H : ℝ}
    (hN : log ((Fintype.card ι).factorial : ℝ) +
      (N.factorial * (Fintype.card ι).factorial + 1 : ℕ) * (Fintype.card ι : ℝ) ^ 2 * H <
        log (N + 1 : ℝ))
    (hS : ∀ x ∈ S, (∑ i, a i * (x i : K)) = 0 ∧ scalarSumHeight (fun i ↦ (x i : K)) < H) :
    ∃ C : Finset (ι × ι × K), C.card ≤ (Fintype.card ι).factorial ^ 2 * N.factorial ∧
      (∀ c ∈ C, c.1 ≠ c.2.1) ∧
      ∀ x ∈ S, ∃ c ∈ C, (x c.1 : K) = c.2.2 * (x c.2.1 : K) := by
  classical
  refine S.exists_finset_coordinate_eq_mul_cover_of_det_support_collision (Nat.factorial_pos N) ?_
  intro x hx
  let A : Matrix ι ι K := of fun i j ↦ x i j
  have hdet : A.det = 0 := by
    refine det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := a) (i := k) ?_
      (mem_nonZeroDivisors_of_ne_zero ha)
    ext i
    simpa only [mulVec, dotProduct, A, of_apply, Pi.zero_apply, mul_comm] using (hS _ (hx i)).1
  let D := (mvPolynomialX ι ι ℤ).det
  let e := Fintype.equivFin (ι × ι)
  let P := rename e D
  let y := (fun ij : ι × ι ↦ (x ij.1 ij.2 : K)) ∘ e.symm
  have hP : P ≠ 0 :=
    (rename_eq_zero_iff_of_injective D e.injective).not.mpr (det_mvPolynomialX_ne_zero ι ℤ)
  have hy : aeval y P = 0 := by
    have he : y ∘ e = Function.uncurry A :=
      funext fun ⟨i, j⟩ ↦ by simp [y, A, Function.uncurry]
    rw [aeval_rename, he]
    simpa only [submatrix_id_id, hdet] using
      aeval_det_submatrix_mvPolynomialX (R := ℤ) A (id : ι → ι) id
  have hheight : absoluteLogHeightAff y ≤ Fintype.card ι * H := by
    refine (absoluteLogHeightAff_le_scalarSumHeight y).trans ?_
    rw [scalarSumHeight_comp_equiv, scalarSumHeight_def,
      Fintype.sum_prod_type' (fun i j ↦ absLogHeight₁ (x i j : K)), ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i _ ↦ by
      simpa only [scalarSumHeight_def] using (hS _ (hx i)).2.le
  obtain ⟨u, hu, v, hv, huv, hpow⟩ := exists_ne_support_monomial_pow_eq_of_small_height
    hP (fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _) (fun i ↦ (x _ _).ne_zero) hy N
    (det_cutoff_of_row_height e y hheight hN)
  rw [support_rename_of_injective e.injective] at hu hv
  obtain ⟨u', hu', rfl⟩ := mem_image.mp hu
  obtain ⟨v', hv', rfl⟩ := mem_image.mp hv
  simp only [Finsupp.prod_mapDomain_index_inj e.injective, Equiv.symm_apply_apply] at hpow
  exact ⟨u', hu', v', hv', fun h ↦ huv (congrArg _ h), hpow⟩

/-- A homogeneous equation in at most `n + 1` coordinates has at most
`exp ((4n)^(3n))` nondegenerate unit-valued solutions whose `k`-th coordinate is one
and whose scalar-sum height is below `exp ((4n)^(3n))⁻¹`. The bound is independent
of the coefficient heights and of the degrees of the solutions. -/
theorem encard_isNondegenerateHomogeneousSolution_le_of_small_height {n : ℕ} (hn : 0 < n)
    (hdim : Fintype.card ι ≤ n + 1) (k : ι) (a : ι → K) :
    let q := exp ((4 * n : ℝ) ^ (3 * n))
    {x : ι → Kˣ | x k = 1 ∧ IsNondegenerateHomogeneousSolution a (fun i ↦ (x i : K)) ∧
      scalarSumHeight (fun i ↦ (x i : K)) < q⁻¹}.encard ≤ ⌊q⌋₊ := by
  intro q
  obtain ⟨N, -, hN, hcount⟩ := exists_factorial_cutoff_for_small_height_determinant hn
  let B (m : ℕ) := m.factorial ^ 2 * N.factorial
  refine (encard_isNondegenerateHomogeneousSolution_le_of_ratio_cover q⁻¹ B
    (fun κ _ _ hm k b hb ↦ ?_) k a).trans ?_
  · let S : Set (κ → Kˣ) := {x | IsNondegenerateHomogeneousSolution b (fun i ↦ (x i : K)) ∧
      scalarSumHeight (fun i ↦ (x i : K)) < q⁻¹}
    obtain ⟨C, hC, hne, hcover⟩ := exists_ratio_cover_of_small_height k b (hb k) S
      (hN _ (hm.trans hdim)) fun _ hx ↦ ⟨hx.1.sum_eq_zero, hx.2⟩
    exact ⟨C, hC, hne, fun x _ hx hheight ↦ hcover x ⟨hx, hheight⟩⟩
  have hprod : ∏ m ∈ Ico 3 (Fintype.card ι + 1), B m ≤ ∏ m ∈ Ico 3 (n + 2), B m :=
    prod_le_prod_of_subset_of_one_le (Ico_subset_Ico_right (by omega)) (fun _ _ _ ↦ by
      dsimp [B]
      exact Nat.succ_le_of_lt (by positivity))
  exact Nat.cast_le.mpr (hprod.trans (Nat.le_floor hcount))

end TauCeti
