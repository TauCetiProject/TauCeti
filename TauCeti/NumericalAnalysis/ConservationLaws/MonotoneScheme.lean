/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import TauCeti.Algebra.Order.Pi
public import TauCeti.NumericalAnalysis.ConservationLaws.ConservativeScheme
public import TauCeti.NumericalAnalysis.ConservationLaws.Grid.Basic

/-!
# Monotone schemes and Harten's lemma

This file uses `TauCeti.gridTV` from
`TauCeti.NumericalAnalysis.ConservationLaws.Grid.Basic`. A grid operator `S` is monotone on
the data with values in a set `I` of states if it is
`MonotoneOn` the set `Set.univ.pi fun _ ↦ I` of grid functions.

## Main results

* `TauCeti.gridTV_incremental_le` (Harten's lemma): the incremental form
  `u j - A (j - 1) • (u j - u (j - 1)) + B j • (u (j + 1) - u j)` does not increase the total
  variation if `A j, B j ≥ 0` and `A j + B j ≤ 1`.
* `TauCeti.incremental_mem_of_convex`: the incremental update preserves convex sets containing
  its three input states when the off-centre coefficients are nonnegative with sum at most one.
* `TauCeti.incremental_mem_Icc` (maximum principle): if `A (j - 1), B j ≥ 0` and
  `A (j - 1) + B j ≤ 1`, the value of the incremental form at `j` lies in every interval that
  contains `u (j - 1)`, `u j` and `u (j + 1)`.
* `TauCeti.monotoneOn_conservativeUpdate_laxFriedrichsFlux`: the Lax–Friedrichs update is
  monotone on the data with values in `I` if `f` is `L`-Lipschitz on `I`, `μ ≥ 0` and `μ L ≤ 1`.
* `TauCeti.lipschitzOnWith_of_monotoneOn_conservativeUpdate`: the numerical flux of a monotone
  conservative update with mesh ratio `μ ≠ 0` is Lipschitz on the stencil values in `I`.
* `TauCeti.monotoneUpdate_entropy_inequality` (Crandall–Majda): for a conservative update
  monotone on grid data valued in `I`, grid data valued in `I` and entropy levels `k ∈ I`
  satisfy the cell entropy inequality `|S v j - k| ≤ |v j - k| - μ (G_{j+1/2} - G_{j-1/2})`
  for the Kruzhkov entropies, with the numerical entropy flux `G = F (v ⊔ k) - F (v ⊓ k)`.
  It follows from `MonotoneOn.abs_apply_sub_le` in `TauCeti.Algebra.Order.Pi`.

## References

* H. Holden and N. H. Risebro, *Front Tracking for Hyperbolic Conservation Laws*, 2nd ed.,
  Springer, 2015: Example 3.7, p. 109 (Lax–Friedrichs), (3.32)–(3.33), p. 111 (the cell entropy
  inequality), Lemma 3.12, p. 118 (Harten's lemma).
* R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University Press,
  2002, Theorem 6.1, p. 116.
* E. Godlewski and P.-A. Raviart, *Numerical Approximation of Hyperbolic Systems of
  Conservation Laws*, 2nd ed., Springer, 2021, Chapter IV, Proposition 1.3, p. 221.
* M. G. Crandall and A. Majda, *Monotone difference approximations for scalar conservation
  laws*, Mathematics of Computation 34 (1980), 1–21.

The cell entropy inequality is adapted from `monotoneUpdate_entropy_inequality` (the three-point
case) in `NASC/ConservationLaws/Basic.lean` of B. Braams, `lean-NASC`,
<https://github.com/bjbraams/lean-NASC>.
-/

public section

open Set
open scoped ENNReal NNReal

namespace TauCeti

section GridVariation

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Harten's lemma, variation.** With `A j` and `B j` the coefficients of the interface
`j + 1/2`, the incremental form
`u j - A (j - 1) • (u j - u (j - 1)) + B j • (u (j + 1) - u j)` does
not increase the total variation if `A j, B j ≥ 0` and `A j + B j ≤ 1` for all `j`. -/
theorem gridTV_incremental_le (u : ℤ → E) (A B : ℤ → ℝ) (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j)
    (hAB : ∀ j, A j + B j ≤ 1) :
    gridTV (fun j ↦ u j - A (j - 1) • (u j - u (j - 1)) + B j • (u (j + 1) - u j)) ≤
      gridTV u := by
  set d : ℤ → E := fun j ↦ u (j + 1) - u j with hd
  -- A jump of the update is a combination of three consecutive jumps of `u`.
  have hjump (j : ℤ) :
      u (j + 1) - A (j + 1 - 1) • (u (j + 1) - u (j + 1 - 1)) +
          B (j + 1) • (u (j + 1 + 1) - u (j + 1)) -
        (u j - A (j - 1) • (u j - u (j - 1)) + B j • (u (j + 1) - u j)) =
      (1 - A j - B j) • d j + A (j - 1) • d (j - 1) + B (j + 1) • d (j + 1) := by
    simp only [hd, add_sub_cancel_right, sub_add_cancel]
    module
  have hstep (j : ℤ) :
      ‖u (j + 1) - A (j + 1 - 1) • (u (j + 1) - u (j + 1 - 1)) +
          B (j + 1) • (u (j + 1 + 1) - u (j + 1)) -
        (u j - A (j - 1) • (u j - u (j - 1)) + B j • (u (j + 1) - u j))‖ₑ ≤
      ‖(1 - A j - B j) • d j‖ₑ + ‖A (j - 1) • d (j - 1)‖ₑ + ‖B (j + 1) • d (j + 1)‖ₑ :=
    (hjump j).symm ▸ (eNorm_add_le _ _).trans (add_le_add_left (eNorm_add_le _ _) _)
  -- The three coefficients are nonnegative with sum `1`.
  have hcoef (j : ℤ) : ‖1 - A j - B j‖ₑ + ‖A j‖ₑ + ‖B j‖ₑ = 1 := by
    have hC : 0 ≤ 1 - A j - B j := by linarith [hAB j]
    have htotal : 1 - A j - B j + A j + B j = 1 := by ring
    simpa only [ENNReal.ofReal_add hC (hA j),
      ENNReal.ofReal_add (add_nonneg hC (hA j)) (hB j),
      Real.eNorm_of_nonneg hC, Real.eNorm_of_nonneg (hA j),
      Real.eNorm_of_nonneg (hB j), ENNReal.ofReal_one] using
        congrArg ENNReal.ofReal htotal
  have hsum (j : ℤ) : ‖(1 - A j - B j) • d j‖ₑ + ‖A j • d j‖ₑ + ‖B j • d j‖ₑ = ‖d j‖ₑ := by
    simp only [eNorm_smul, ← add_mul, hcoef, one_mul]
  calc gridTV (fun j ↦ u j - A (j - 1) • (u j - u (j - 1)) + B j • (u (j + 1) - u j))
    _ ≤ ∑' j, (‖(1 - A j - B j) • d j‖ₑ + ‖A (j - 1) • d (j - 1)‖ₑ +
          ‖B (j + 1) • d (j + 1)‖ₑ) := by
      rw [gridTV_def]
      exact tsum_le_tsum hstep
    _ = ∑' j, ‖(1 - A j - B j) • d j‖ₑ + ∑' j, ‖A j • d j‖ₑ + ∑' j, ‖B j • d j‖ₑ := by
      have hA' : ∑' j, ‖A (j - 1) • d (j - 1)‖ₑ = ∑' j, ‖A j • d j‖ₑ :=
        (Equiv.subRight (1 : ℤ)).tsum_eq fun j ↦ ‖A j • d j‖ₑ
      have hB' : ∑' j, ‖B (j + 1) • d (j + 1)‖ₑ = ∑' j, ‖B j • d j‖ₑ :=
        (Equiv.addRight (1 : ℤ)).tsum_eq fun j ↦ ‖B j • d j‖ₑ
      rw [tsum_add, tsum_add, hA', hB']
    _ = gridTV u := by
      rw [← tsum_add, ← tsum_add, gridTV_def]
      exact tsum_congr hsum

/-- The incremental update preserves every convex set containing its three input states
when the two off-centre coefficients are nonnegative and have sum at most one. -/
theorem incremental_mem_of_convex {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (u : ℤ → E) (A B : ℤ → 𝕜) {s : Set E} (hs : Convex 𝕜 s) (j : ℤ)
    (hA : 0 ≤ A (j - 1)) (hB : 0 ≤ B j) (hAB : A (j - 1) + B j ≤ 1)
    (hu₁ : u (j - 1) ∈ s) (hu₂ : u j ∈ s) (hu₃ : u (j + 1) ∈ s) :
    u j - A (j - 1) • (u j - u (j - 1)) + B j • (u (j + 1) - u j) ∈ s := by
  have hC : 0 ≤ 1 - A (j - 1) - B j := by linarith
  have h := hs.sum_mem (t := Finset.univ)
    (w := ![1 - A (j - 1) - B j, A (j - 1), B j])
    (z := ![u j, u (j - 1), u (j + 1)])
    (by intro i _; fin_cases i <;> simp [hC, hA, hB])
    (by simp [Fin.sum_univ_succ])
    (by intro i _; fin_cases i <;> assumption)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  convert h using 1
  module

/-- **Harten's lemma, maximum principle.** If `A (j - 1), B j ≥ 0` and `A (j - 1) + B j ≤ 1`,
the value `u j - A (j - 1) (u j - u (j - 1)) + B j (u (j + 1) - u j)` of the incremental form
lies in every interval `[m, M]` that contains `u (j - 1)`, `u j` and `u (j + 1)`. -/
theorem incremental_mem_Icc (u A B : ℤ → ℝ) {m M : ℝ} (j : ℤ) (hA : 0 ≤ A (j - 1))
    (hB : 0 ≤ B j) (hAB : A (j - 1) + B j ≤ 1) (hu₁ : u (j - 1) ∈ Icc m M)
    (hu₂ : u j ∈ Icc m M) (hu₃ : u (j + 1) ∈ Icc m M) :
    u j - A (j - 1) * (u j - u (j - 1)) + B j * (u (j + 1) - u j) ∈ Icc m M := by
  simpa only [smul_eq_mul] using
    incremental_mem_of_convex u A B (convex_Icc m M) j hA hB hAB hu₁ hu₂ hu₃

end GridVariation

section Monotone

variable {p q : ℕ}

/-- **The Lax–Friedrichs scheme is monotone under the CFL condition.** If `f` is `L`-Lipschitz
on `I`, `μ ≥ 0` and `μ L ≤ 1`, the Lax–Friedrichs update is monotone on the grid functions with
values in `I`. -/
theorem monotoneOn_conservativeUpdate_laxFriedrichsFlux {f : ℝ → ℝ} {L : ℝ≥0} {I : Set ℝ}
    {μ : ℝ} (hf : LipschitzOnWith L f I) (hμ : 0 ≤ μ) (hCFL : μ * L ≤ 1) :
    MonotoneOn (conservativeUpdate 0 1 (laxFriedrichsFlux f μ) μ) (Set.univ.pi fun _ ↦ I) := by
  intro v hv w hw hvw j
  rcases hμ.eq_or_lt with rfl | hμ
  · simp only [conservativeUpdate_zero]
    exact hvw j
  -- `μ |f b - f a| ≤ b - a` for `a ≤ b` in `I`, written without the absolute value.
  have key {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
      μ * (f b - f a) ≤ b - a ∧ μ * (f a - f b) ≤ b - a := by
    have h := hf.dist_le_mul b hb a ha
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hab)] at h
    have hL : μ * (L * (b - a)) ≤ b - a :=
      calc μ * (L * (b - a)) = μ * L * (b - a) := (mul_assoc _ _ _).symm
        _ ≤ 1 * (b - a) := mul_le_mul_of_nonneg_right hCFL (sub_nonneg.2 hab)
        _ = b - a := one_mul _
    exact ⟨(mul_le_mul_of_nonneg_left (abs_le.1 h).2 hμ.le).trans hL,
      (mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h).1]) hμ.le).trans hL⟩
  have h₁ := key (hv (j + 1) (Set.mem_univ _)) (hw (j + 1) (Set.mem_univ _)) (hvw (j + 1))
  have h₂ := key (hv (j - 1) (Set.mem_univ _)) (hw (j - 1) (Set.mem_univ _)) (hvw (j - 1))
  rw [conservativeUpdate_laxFriedrichsFlux f hμ.ne', conservativeUpdate_laxFriedrichsFlux f hμ.ne']
  linarith [h₁.1, h₂.2]

/-- If `e i ≥ 0`, `μ (D (i + 1) - D i) ≤ e i` for all `i`, and `D` vanishes at `0` and at `2 N`,
then `|μ D N|` is at most the sum of `e i` over `i < 2 N`. -/
private theorem abs_mul_le_sum_of_mul_sub_le {e D : ℕ → ℝ} {μ : ℝ} {N : ℕ} (hD0 : D 0 = 0)
    (hD2 : D (2 * N) = 0) (he0 : ∀ i, 0 ≤ e i) (he : ∀ i, μ * (D (i + 1) - D i) ≤ e i) :
    |μ * D N| ≤ ∑ i ∈ Finset.range (2 * N), e i := by
  have h1 : μ * D N ≤ ∑ i ∈ Finset.range N, e i := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) ↦ he i
    rwa [← Finset.mul_sum, Finset.sum_range_sub, hD0, sub_zero] at h
  have h2 : -(μ * D N) ≤ ∑ i ∈ Finset.range N, e (N + i) := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) ↦ he (N + i)
    simp only [add_assoc] at h
    rwa [← Finset.mul_sum, Finset.sum_range_sub (fun i ↦ D (N + i)), ← two_mul, hD2, add_zero,
      zero_sub, mul_neg] at h
  have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.range N) ↦ he0 i
  have h4 := Finset.sum_nonneg fun i (_ : i ∈ Finset.range N) ↦ he0 (N + i)
  rw [two_mul, Finset.sum_range_add]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Stencil values `a ≤ b` in `I` extend to grid functions `v ≤ w` with values in `I` that agree
outside the stencil of the interface `1/2`. -/
private theorem exists_extension_of_le {I : Set ℝ} {a b : Fin (p + q + 1) → ℝ}
    (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I) (hab : a ≤ b) :
    ∃ v ∈ univ.pi fun _ : ℤ ↦ I, ∃ w ∈ univ.pi fun _ : ℤ ↦ I, v ≤ w ∧
      (∀ j : ℤ, j < -p ∨ q < j → v j = w j) ∧
      (∀ i : Fin (p + q + 1), v (-p + i) = a i) ∧ ∀ i : Fin (p + q + 1), w (-p + i) = b i := by
  let idx (i : Fin (p + q + 1)) : ℤ := -p + i
  have hinj : Function.Injective idx := by
    intro i k h
    exact Fin.ext (by simpa [idx] using h)
  let ext (c : Fin (p + q + 1) → ℝ) := Function.extend idx c (fun _ ↦ a 0)
  have hval (c : Fin (p + q + 1) → ℝ) (i) : ext c (idx i) = c i :=
    hinj.extend_apply c _ i
  have hout (c : Fin (p + q + 1) → ℝ) (j) (hj : ¬∃ i, idx i = j) : ext c j = a 0 :=
    Function.extend_apply' c _ j hj
  have hext {c : Fin (p + q + 1) → ℝ} (hc : ∀ i, c i ∈ I) : ext c ∈ univ.pi fun _ ↦ I := by
    intro j _
    by_cases hj : ∃ i, idx i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hval]
      exact hc i
    · rw [hout c j hj]
      exact ha 0
  refine ⟨ext a, hext ha, ext b, hext hb, fun j ↦ ?_, fun j hj ↦ ?_, hval a, hval b⟩
  · by_cases hj : ∃ i, idx i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hval, hval]
      exact hab i
    · rw [hout a j hj, hout b j hj]
  · have h : ¬∃ i, idx i = j := by
      rintro ⟨i, rfl⟩
      unfold idx at hj
      lia
    rw [hout a j h, hout b j h]

/-- For `a ≤ b` with values in `I`, monotonicity and conservation bound the difference of the
fluxes at `a` and `b` by the `ℓ¹` distance of `a` and `b`. -/
private theorem abs_mul_sub_le_of_monotoneOn_conservativeUpdate {F : (Fin (p + q + 1) → ℝ) → ℝ}
    {μ : ℝ} {I : Set ℝ} (hmono : MonotoneOn (conservativeUpdate p q F μ) (univ.pi fun _ ↦ I))
    {a b : Fin (p + q + 1) → ℝ} (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I) (hab : a ≤ b) :
    |μ * (F b - F a)| ≤ ∑ i, (b i - a i) := by
  obtain ⟨v, hv, w, hw, hle, hout, hva, hwb⟩ := exists_extension_of_le ha hb hab
  -- `D i` is the difference of the fluxes through the interface `i - (p + q + 1) + 1/2`.
  let D (i : ℕ) : ℝ := numericalFlux p q F w (i - (p + q + 1)) -
    numericalFlux p q F v (i - (p + q + 1))
  have hD0 : D 0 = 0 := by
    simp only [D, numericalFlux_def, sub_eq_zero]
    exact congrArg F (funext fun i ↦ (hout _ (by lia)).symm)
  have hD2 : D (2 * (p + q + 1)) = 0 := by
    simp only [D, numericalFlux_def, sub_eq_zero]
    exact congrArg F (funext fun i ↦ (hout _ (by lia)).symm)
  have hD1 : D (p + q + 1) = F b - F a := by
    have h0 : ((p + q + 1 : ℕ) : ℤ) - (p + q + 1) - p = -p := by push_cast; ring
    simp only [D, numericalFlux_def, h0, hva, hwb]
  -- The update of `w` minus that of `v` is nonnegative.
  let e (i : ℕ) : ℝ := w (i - (p + q)) - v (i - (p + q))
  have he (i : ℕ) : μ * (D (i + 1) - D i) ≤ e i := by
    have h := hmono hv hw hle ((i : ℤ) - (p + q))
    rw [conservativeUpdate_def, conservativeUpdate_def] at h
    have h1 : (((i + 1 : ℕ) : ℤ) - (p + q + 1)) = i - (p + q) := by push_cast; ring
    have h2 : ((i : ℤ) - (p + q + 1)) = i - (p + q) - 1 := by ring
    simp only [e, D, h1, h2]
    linarith
  have h := abs_mul_le_sum_of_mul_sub_le (N := p + q + 1) hD0 hD2 (fun i ↦ sub_nonneg.2 (hle _)) he
  rw [hD1] at h
  -- Only the cells of the stencil contribute to the sum.
  have he0 (i : ℕ) (hi : i < q ∨ q + (p + q + 1) ≤ i) : e i = 0 :=
    sub_eq_zero.2 (hout _ (by lia)).symm
  have hsum : ∑ i ∈ Finset.range (2 * (p + q + 1)), e i = ∑ i, (b i - a i) := by
    rw [show 2 * (p + q + 1) = q + (p + q + 1) + (p + 1) by ring, Finset.sum_range_add,
      Finset.sum_range_add, Finset.sum_eq_zero fun i hi ↦ he0 i (.inl (Finset.mem_range.1 hi)),
      Finset.sum_eq_zero fun i _ ↦ he0 _ (.inr (Nat.le_add_right _ i)), zero_add, add_zero,
      Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : ((q + i : ℕ) : ℤ) - (p + q) = -p + i := by push_cast; ring
    simp only [e, hi, hva, hwb]
  exact h.trans_eq hsum

/-- **The flux of a monotone conservative scheme is Lipschitz.** If the conservative update with
mesh ratio `μ ≠ 0` is monotone on the data with values in `I`, then its numerical flux is
Lipschitz on the stencil values in `I`, for the sup norm, with constant `(p + q + 1) / |μ|`. -/
theorem lipschitzOnWith_of_monotoneOn_conservativeUpdate {F : (Fin (p + q + 1) → ℝ) → ℝ}
    {μ : ℝ} {I : Set ℝ} (hμ : μ ≠ 0)
    (hmono : MonotoneOn (conservativeUpdate p q F μ) (univ.pi fun _ ↦ I)) :
    LipschitzOnWith ((p + q + 1) / ‖μ‖₊) F (univ.pi fun _ ↦ I) := by
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  have hc (i : Fin (p + q + 1)) : (a ⊔ b) i ∈ I := by
    rw [Pi.sup_apply]
    rcases max_choice (a i) (b i) with h | h <;> rw [h]
    exacts [ha i (mem_univ i), hb i (mem_univ i)]
  have h1 := abs_mul_sub_le_of_monotoneOn_conservativeUpdate hmono (fun i ↦ ha i (mem_univ i)) hc
    le_sup_left
  have h2 := abs_mul_sub_le_of_monotoneOn_conservativeUpdate hmono (fun i ↦ hb i (mem_univ i)) hc
    le_sup_right
  have key : |μ| * |F a - F b| ≤ (p + q + 1) * ‖a - b‖ := by
    rw [← abs_mul, show μ * (F a - F b) = μ * (F (a ⊔ b) - F b) - μ * (F (a ⊔ b) - F a) by ring]
    refine (abs_sub _ _).trans ((add_le_add h2 h1).trans ?_)
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_card_nsmul _ _ ‖a - b‖ fun i _ ↦ ?_).trans_eq (by simp)
    refine le_trans (le_of_eq ?_) (norm_le_pi_norm (a - b) i)
    rw [Pi.sup_apply, Pi.sub_apply, Real.norm_eq_abs]
    rcases le_total (a i) (b i) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]
      ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]
      ring
  rw [Real.dist_eq, dist_eq_norm]
  push_cast
  rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.2 hμ), mul_comm, Real.norm_eq_abs]
  exact key

variable {R : Type*} [NonUnitalNonAssocRing R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- **The cell entropy inequality of Crandall and Majda.** For a conservative update that is
monotone on the grid functions with values in `I`, data `v` with values in `I` and `k ∈ I`, the
Kruzhkov entropy `|v - k|` satisfies the discrete entropy inequality
`|S v j - k| ≤ |v j - k| - μ (G_{j+1/2} - G_{j-1/2})` with the numerical entropy flux
`G = F (v ⊔ k) - F (v ⊓ k)`. -/
theorem monotoneUpdate_entropy_inequality {F : (Fin (p + q + 1) → R) → R} {μ : R} {I : Set R}
    (hmono : MonotoneOn (conservativeUpdate p q F μ) (Set.univ.pi fun _ ↦ I))
    {v : ℤ → R} (hv : ∀ j, v j ∈ I) {k : R} (hk : k ∈ I) (j : ℤ) :
    |conservativeUpdate p q F μ v j - k| ≤ |v j - k| -
      μ * ((numericalFlux p q F (v ⊔ fun _ ↦ k) j - numericalFlux p q F (v ⊓ fun _ ↦ k) j) -
        (numericalFlux p q F (v ⊔ fun _ ↦ k) (j - 1) -
          numericalFlux p q F (v ⊓ fun _ ↦ k) (j - 1))) := by
  have h := hmono.abs_apply_sub_le hv (w := fun _ ↦ k) (fun _ ↦ hk) j
  rw [conservativeUpdate_const] at h
  refine h.trans_eq ?_
  simp only [conservativeUpdate_def, Pi.sup_apply, Pi.inf_apply,
    ← max_sub_min_eq_abs' (v j) k, mul_sub]
  abel

end Monotone

end TauCeti
