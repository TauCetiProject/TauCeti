/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.RuelleOperator.Eigentriple
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Exponential convergence of the iterates of the Ruelle operator

Let the transition matrix of `A` be primitive, let the potential `φ` on `sftOneSided A` be Lipschitz
for `d_θ`, `0 ≤ θ < 1`, and let `(r, h, ν)` be the eigentriple of its Ruelle operator `L`
(`TauCeti.IsRuelleEigentriple`). For `f` Lipschitz for `d_θ`, the functions `r^(-n) L^n f` converge
to `(∫ f dν) h` exponentially fast, both in the sup norm and in the Lipschitz constant for `d_θ`,
at a rate `ρ < 1` that depends only on `φ`
(`TauCeti.IsRuelleEigentriple.exists_exponential_convergence`).

It suffices to treat `f` with `∫ f dν = 0`. The uniform convergence over functions with bounded
norm and Lipschitz constant makes the sup norm of `r^(-n) L^n f` small, and then the Lasota–Yorke
inequality makes its Lipschitz constant small after further iterates. So some iterate halves both
bounds, and iterating it gives the exponential rate.
-/

public section

open Set Filter Topology MeasureTheory

namespace TauCeti

namespace IsRuelleEigentriple

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α] {A : α → α → Bool} [Fintype α]
  [MeasurableSpace α] {φ f h : C(sftOneSided A, ℝ)} {θ M r : ℝ} {ν : Measure (sftOneSided A)}

/-- **The normalized Lasota–Yorke inequality.** There is a `C ≥ 1` such that, for all `n`, the
function `r^(-n) L^n f` has norm at most `C ‖f‖`, and Lipschitz constant for `d_θ` at most
`C (θ^n M + ‖f‖)` if `f` has Lipschitz constant `M`. -/
private theorem exists_lasotaYorke (H : IsRuelleEigentriple φ r h ν) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hφ : φ ∈ sftLipschitz A θ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : C(sftOneSided A, ℝ)) (n : ℕ),
      ‖(r ^ n)⁻¹ • (ruelleOperator A φ ^ n) f‖ ≤ C * ‖f‖ ∧
      ∀ M : ℝ, (∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
          |f x - f y| ≤ M * θ ^ m) →
        ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
          |((r ^ n)⁻¹ • (ruelleOperator A φ ^ n) f) x -
            ((r ^ n)⁻¹ • (ruelleOperator A φ ^ n) f) y| ≤ C * (θ ^ n * M + ‖f‖) * θ ^ m := by
  have := H.nonempty
  obtain ⟨K, hK⟩ := mem_sftLipschitz_iff.1 hφ
  have hK0 : 0 ≤ K := by
    simpa using hK 0 (Classical.arbitrary _) (Classical.arbitrary _) fun _ _ ↦ rfl
  have : 0 ≤ K / (1 - θ) := div_nonneg hK0 (sub_nonneg.2 hθ₁.le)
  set D := 2 + K / (1 - θ) * Real.exp (K / (1 - θ))
  have hD1 : 1 ≤ D := by
    have : 0 ≤ K / (1 - θ) * Real.exp (K / (1 - θ)) := by positivity
    linarith
  obtain ⟨_, c, _, hc, hbd⟩ := exists_mul_pow_le_ruelleOperator_pow_one
    H.eigenfunction_pos H.ruelleOperator_eigenfunction
  have hrn (n : ℕ) : 0 < r ^ n := pow_pos H.eigenvalue_pos n
  have hu (n : ℕ) : ‖(ruelleOperator A φ ^ n) 1‖ ≤ max c 1 * r ^ n := by
    refine (ContinuousMap.norm_le _ (by have := hrn n; positivity)).2 fun x ↦ ?_
    rw [Real.norm_of_nonneg (ruelleOperator_pow_one_apply_nonneg φ n x)]
    refine (hbd n x).2.trans ?_
    have := (hrn n).le
    gcongr
    exact le_max_left _ _
  have hc1 : 1 ≤ max c 1 := le_max_right _ _
  refine ⟨D * max c 1, one_le_mul_of_one_le_of_one_le hD1 hc1, fun f n ↦ ⟨?_, ?_⟩⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (hrn n)).le, inv_mul_le_iff₀ (hrn n)]
    refine ((ruelleOperator A φ ^ n).le_opNorm f).trans ?_
    rw [norm_ruelleOperator_pow]
    calc _ ≤ 1 * (max c 1 * r ^ n) * ‖f‖ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (hu n) (norm_nonneg f)
      _ ≤ D * (max c 1 * r ^ n) * ‖f‖ := by
          have := (hrn n).le
          gcongr
      _ = _ := by ring
  · intro M hf m x y hxy
    have hM : 0 ≤ M := by simpa using hf 0 x x fun _ _ ↦ rfl
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.2 (hrn n)), inv_mul_le_iff₀ (hrn n)]
    refine (abs_ruelleOperator_pow_sub_le hθ₀ hθ₁ hK hf n m hxy).trans ?_
    calc _ ≤ D * (max c 1 * r ^ n) * (θ ^ n * M + ‖f‖) * θ ^ m := by
          gcongr
          exact hu n
      _ = _ := by ring

variable [MeasurableSingletonClass α] [DecidableEq α]

/-- Some iterate `r^(-p) L^p`, `p > 0`, halves the bounds for the norm and for the Lipschitz
constant of the functions `f` with `∫ f dν = 0`. -/
private theorem exists_half (H : IsRuelleEigentriple φ r h ν)
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hφ : φ ∈ sftLipschitz A θ) :
    ∃ p : ℕ, 0 < p ∧ ∀ (f : C(sftOneSided A, ℝ)) (M : ℝ), ∫ x, f x ∂ν = 0 → ‖f‖ ≤ M →
      (∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → |f x - f y| ≤ M * θ ^ m) →
      ‖(r ^ p)⁻¹ • (ruelleOperator A φ ^ p) f‖ ≤ M / 2 ∧
      ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
        |((r ^ p)⁻¹ • (ruelleOperator A φ ^ p) f) x -
          ((r ^ p)⁻¹ • (ruelleOperator A φ ^ p) f) y| ≤ M / 2 * θ ^ m := by
  obtain ⟨C, hC1, hC⟩ := H.exists_lasotaYorke hθ₀ hθ₁ hφ
  have : 0 < C := one_pos.trans_le hC1
  obtain ⟨n₀, hn₀⟩ := H.exists_norm_inv_pow_smul_ruelleOperator_pow_sub_le hA hθ₁ hφ
    (ε := 1 / (4 * C)) (by positivity)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, 2 * C ^ 2 * θ ^ a ≤ 1 / 4 := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ₁).const_mul (2 * C ^ 2)
    rw [mul_zero] at this
    exact (this.eventually_le_const (by norm_num)).exists
  refine ⟨a + (n₀ + 1), by omega, fun f M hf₀ hfM hf ↦ ?_⟩
  have hM : 0 ≤ M := (norm_nonneg f).trans hfM
  have hsmall (n : ℕ) (hn : n₀ ≤ n) : ‖(r ^ n)⁻¹ • (ruelleOperator A φ ^ n) f‖ ≤
      1 / (4 * C) * M := by
    simpa [hf₀] using hn₀ n hn f M hfM hf
  refine ⟨(hsmall _ (by omega)).trans ?_, fun m x y hxy ↦ ?_⟩
  · have : 1 / (4 * C) ≤ 1 / 2 := by gcongr; linarith
    calc _ ≤ 1 / 2 * M := by gcongr
      _ = M / 2 := by ring
  · -- Split the iterate: first make the norm small, then the Lipschitz constant.
    set g := (r ^ (n₀ + 1))⁻¹ • (ruelleOperator A φ ^ (n₀ + 1)) f
    have hsplit : (r ^ (a + (n₀ + 1)))⁻¹ • (ruelleOperator A φ ^ (a + (n₀ + 1))) f =
        (r ^ a)⁻¹ • (ruelleOperator A φ ^ a) g := by
      simp only [g, map_smul, smul_smul, pow_add _ a, mul_apply_eq_comp, mul_inv]
    have hg : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
        |g x - g y| ≤ C * (M + M) * θ ^ m := fun m x y hxy ↦ by
      refine ((hC f (n₀ + 1)).2 M hf m x y hxy).trans ?_
      gcongr
      exact mul_le_of_le_one_left hM (pow_le_one₀ hθ₀ hθ₁.le)
    rw [hsplit]
    refine ((hC g a).2 _ hg m x y hxy).trans ?_
    gcongr
    calc C * (θ ^ a * (C * (M + M)) + ‖g‖)
        ≤ C * (θ ^ a * (C * (M + M)) + 1 / (4 * C) * M) := by
          gcongr
          exact hsmall _ (by omega)
      _ = 2 * C ^ 2 * θ ^ a * M + 1 / 4 * M := by
          field_simp
          ring
      _ ≤ 1 / 4 * M + 1 / 4 * M := by gcongr
      _ = M / 2 := by ring

/-- Halving every `p` steps is decay at an exponential rate. -/
private theorem exists_half_pow_le {p : ℕ} (hp : 0 < p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ j i : ℕ, i < p → (1 / 2 : ℝ) ^ j ≤ 2 * ρ ^ (i + p * j) := by
  have hpow : ((1 / 2 : ℝ) ^ ((p : ℝ)⁻¹)) ^ p = 1 / 2 :=
    Real.rpow_inv_natCast_pow (by norm_num) hp.ne'
  have hρ₀ : 0 < (1 / 2 : ℝ) ^ ((p : ℝ)⁻¹) := by positivity
  have hρ₁ : (1 / 2 : ℝ) ^ ((p : ℝ)⁻¹) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  refine ⟨_, hρ₀, hρ₁, fun j i hi ↦ ?_⟩
  set ρ := (1 / 2 : ℝ) ^ ((p : ℝ)⁻¹)
  have h1 : 1 / 2 ≤ ρ ^ i := hpow.symm.le.trans (pow_le_pow_of_le_one hρ₀.le hρ₁.le hi.le)
  rw [pow_add, pow_mul, hpow]
  have h2 : 0 < (1 / 2 : ℝ) ^ j := by positivity
  nlinarith

/-- Exponential decay of `r^(-n) L^n f` for the functions `f` with `∫ f dν = 0`. -/
private theorem exists_exponential_decay (H : IsRuelleEigentriple φ r h ν)
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hφ : φ ∈ sftLipschitz A θ) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (f : C(sftOneSided A, ℝ)) (M : ℝ), ∫ x, f x ∂ν = 0 →
      ‖f‖ ≤ M →
      (∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → |f x - f y| ≤ M * θ ^ m) →
      ∀ n : ℕ, ‖(r ^ n)⁻¹ • (ruelleOperator A φ ^ n) f‖ ≤ C * ρ ^ n * M ∧
        ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
          |((r ^ n)⁻¹ • (ruelleOperator A φ ^ n) f) x -
            ((r ^ n)⁻¹ • (ruelleOperator A φ ^ n) f) y| ≤ C * ρ ^ n * M * θ ^ m := by
  obtain ⟨p, hp, hhalf⟩ := H.exists_half hA hθ₀ hθ₁ hφ
  obtain ⟨C, hC1, hC⟩ := H.exists_lasotaYorke hθ₀ hθ₁ hφ
  obtain ⟨ρ, hρ₀, hρ₁, hρ⟩ := exists_half_pow_le hp
  have : 0 < C := one_pos.trans_le hC1
  refine ⟨4 * C, ρ, by positivity, hρ₀, hρ₁, fun f M hf₀ hfM hf n ↦ ?_⟩
  have hM : 0 ≤ M := (norm_nonneg f).trans hfM
  let g : ℕ → C(sftOneSided A, ℝ) := fun j ↦ (r ^ (p * j))⁻¹ • (ruelleOperator A φ ^ (p * j)) f
  have hcomp (a j : ℕ) : (r ^ (a + p * j))⁻¹ • (ruelleOperator A φ ^ (a + p * j)) f =
      (r ^ a)⁻¹ • (ruelleOperator A φ ^ a) (g j) := by
    simp only [g, map_smul, smul_smul, pow_add _ a, mul_apply_eq_comp, mul_inv]
  have hg₀ (j : ℕ) : ∫ x, g j x ∂ν = 0 := by
    simp only [g, smul_apply, smul_eq_mul, integral_const_mul]
    rw [H.integral_ruelleOperator_pow, hf₀, mul_zero, mul_zero]
  have hg (j : ℕ) : ‖g j‖ ≤ (1 / 2) ^ j * M ∧ ∀ (m : ℕ) (x y : sftOneSided A),
      (∀ k < m, x.val k = y.val k) → |g j x - g j y| ≤ (1 / 2) ^ j * M * θ ^ m := by
    induction j with
    | zero => simpa [g] using And.intro hfM hf
    | succ j ih =>
      have hj : g (j + 1) = (r ^ p)⁻¹ • (ruelleOperator A φ ^ p) (g j) := by
        rw [← hcomp, add_comm p, ← mul_add_one]
      have hM' : (1 / 2 : ℝ) ^ (j + 1) * M = (1 / 2) ^ j * M / 2 := by ring
      rw [hj, hM']
      exact hhalf (g j) _ (hg₀ j) ih.1 ih.2
  -- Write `n = i + p j` with `i < p`; the first `i` steps cost only a constant.
  obtain ⟨i, j, hi, rfl⟩ : ∃ i j, i < p ∧ n = i + p * j :=
    ⟨n % p, n / p, n.mod_lt hp, (n.mod_add_div p).symm⟩
  have hj := hρ j i hi
  rw [hcomp]
  refine ⟨((hC (g j) i).1).trans ?_, fun m x y hxy ↦ ((hC (g j) i).2 _ (hg j).2 m x y hxy).trans ?_⟩
  · calc C * ‖g j‖ ≤ C * (2 * ρ ^ (i + p * j) * M) := by
          gcongr
          exact (hg j).1.trans (by gcongr)
      _ ≤ 4 * C * ρ ^ (i + p * j) * M := by
          have : 0 ≤ C * ρ ^ (i + p * j) * M := by positivity
          linarith
  · refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hθ₀ m)
    calc C * (θ ^ i * ((1 / 2) ^ j * M) + ‖g j‖)
        ≤ C * (1 * ((1 / 2) ^ j * M) + (1 / 2) ^ j * M) := by
          gcongr
          · exact pow_le_one₀ hθ₀ hθ₁.le
          · exact (hg j).1
      _ = 2 * C * M * (1 / 2) ^ j := by ring
      _ ≤ 2 * C * M * (2 * ρ ^ (i + p * j)) := by gcongr
      _ = _ := by ring

/-- **Ruelle–Perron–Frobenius theorem, exponential convergence.** Let the transition matrix be
primitive, and let the potential be Lipschitz for `d_θ`, `θ < 1`. There are `C` and `ρ < 1` such
that, for every `f` with norm and Lipschitz constant for `d_θ` at most `M`, the norm and the
Lipschitz constant of `r^(-n) L^n f - (∫ f dν) h` are at most `C ρ^n M`. -/
theorem exists_exponential_convergence (H : IsRuelleEigentriple φ r h ν)
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₁ : θ < 1) (hφ : φ ∈ sftLipschitz A θ) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (f : C(sftOneSided A, ℝ)) (M : ℝ), ‖f‖ ≤ M →
      (∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → |f x - f y| ≤ M * θ ^ m) →
      ∀ n : ℕ,
        ‖(r ^ n)⁻¹ • (ruelleOperator A φ ^ n) f - (∫ x, f x ∂ν) • h‖ ≤ C * ρ ^ n * M ∧
        ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
          |((r ^ n)⁻¹ • (ruelleOperator A φ ^ n) f - (∫ x, f x ∂ν) • h) x -
            ((r ^ n)⁻¹ • (ruelleOperator A φ ^ n) f - (∫ x, f x ∂ν) • h) y| ≤
              C * ρ ^ n * M * θ ^ m := by
  have := H.isProbabilityMeasure
  have := H.nonempty
  rcases lt_or_ge θ 0 with hθ₀ | hθ₀
  · -- For `θ < 0` only `f = 0` and `M = 0` are left.
    refine ⟨1, 1 / 2, one_pos, by norm_num, by norm_num, fun f M hfM hf n ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := eq_zero_of_abs_sub_le_mul_pow_of_neg hθ₀ hfM hf
    simp
  obtain ⟨C, ρ, hC, hρ₀, hρ₁, hdecay⟩ := H.exists_exponential_decay hA hθ₀ hθ₁ hφ
  obtain ⟨B, hB⟩ := mem_sftLipschitz_iff.1 (H.mem_sftLipschitz hA hθ₀ hφ)
  have hB₀ : 0 ≤ B := by
    simpa using hB 0 (Classical.arbitrary _) (Classical.arbitrary _) fun _ _ ↦ rfl
  refine ⟨C * (1 + ‖h‖ + B), ρ, by positivity, hρ₀, hρ₁, fun f M hfM hf n ↦ ?_⟩
  have hM : 0 ≤ M := (norm_nonneg f).trans hfM
  set I := ∫ x, f x ∂ν
  have hI : |I| ≤ M :=
    ((BoundedContinuousFunction.mkOfCompact f).norm_integral_le_norm ν).trans (by simpa using hfM)
  -- Apply the decay to `f - I h`, whose integral is `0`.
  have hsub : (r ^ n)⁻¹ • (ruelleOperator A φ ^ n) f - I • h =
      (r ^ n)⁻¹ • (ruelleOperator A φ ^ n) (f - I • h) := by
    rw [map_sub, map_smul, H.ruelleOperator_pow_eigenfunction, smul_sub, smul_comm I,
      inv_smul_smul₀ (pow_ne_zero n H.eigenvalue_pos.ne')]
  have hint : ∫ x, (f - I • h) x ∂ν = 0 := by
    simp only [sub_apply, smul_apply, smul_eq_mul]
    rw [integral_sub (f.integrable ν) ((h.integrable ν).const_mul I), integral_const_mul,
      H.integral_eigenfunction, mul_one, sub_self]
  have hnorm : ‖f - I • h‖ ≤ (1 + ‖h‖ + B) * M := by
    calc ‖f - I • h‖ ≤ ‖f‖ + ‖I • h‖ := norm_sub_le _ _
      _ ≤ M + M * ‖h‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
      _ ≤ _ := by linarith [mul_nonneg hB₀ hM]
  have hlip : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
      |(f - I • h) x - (f - I • h) y| ≤ (1 + ‖h‖ + B) * M * θ ^ m := fun m x y hxy ↦ by
    have hxy' : (f - I • h) x - (f - I • h) y = (f x - f y) - I * (h x - h y) := by
      simp only [sub_apply, smul_apply, smul_eq_mul]
      ring
    rw [hxy']
    calc _ ≤ |f x - f y| + |I| * |h x - h y| := by
          rw [← abs_mul]
          exact abs_sub _ _
      _ ≤ M * θ ^ m + M * (B * θ ^ m) := by
          gcongr
          · exact hf m x y hxy
          · exact hB m x y hxy
      _ ≤ _ := by
          have : 0 ≤ ‖h‖ * M * θ ^ m := by positivity
          linarith
  rw [hsub, show C * (1 + ‖h‖ + B) * ρ ^ n * M = C * ρ ^ n * ((1 + ‖h‖ + B) * M) by ring]
  exact hdecay _ _ hint hnorm hlip n

end IsRuelleEigentriple

end TauCeti
