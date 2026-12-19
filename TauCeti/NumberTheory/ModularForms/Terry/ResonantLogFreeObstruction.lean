/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Bornology.BoundedOperation
/-!
# Finite obstructions for resonant log-free Euler equations
This file constructs the finite compatibility problem for a scalar Euler equation
`θˢ h + ∑ j, u j · θʲ h = 0`,  where `θ = q d/dq`.
Unlike a stepwise Frobenius recursion, the finite obstruction retains equations at every later
resonant index.  Thus a coefficient which is free at one index can be removed by a later
compatibility equation.
This is the arbitrary-order regular-singular supplier requested in
`TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md`, §3.5, from accepted Roadmap
PR 5007 (accepted-files packet SHA256
`a5b3f7d59b738920afd55b87424cb0aecf9b22a00fa120067dda9b4c5dbdbeb6`).
-/
@[expose] public noncomputable section
open Asymptotics Complex Finset Polynomial Set
open scoped BigOperators ENNReal
namespace TauCeti
namespace ResonantLogFree
/-- The indicial polynomial of a monic scalar Euler operator. -/
def indicialPolynomial (s : ℕ) (u : Fin s → ℕ → ℂ) : ℂ[X] :=
  X ^ s + ∑ j : Fin s, C (u j 0) * X ^ (j : ℕ)
@[simp]
theorem eval_indicialPolynomial (s : ℕ) (u : Fin s → ℕ → ℂ) (x : ℂ) :
    (indicialPolynomial s u).eval x = x ^ s + ∑ j : Fin s, u j 0 * x ^ (j : ℕ) := by
  rw [indicialPolynomial, eval_add, eval_pow, eval_X, eval_finsetSum]
  simp
/-- The coefficient in the order of the monic indicial polynomial is one. -/
@[simp]
theorem coeff_indicialPolynomial_order (s : ℕ) (u : Fin s → ℕ → ℂ) :
    (indicialPolynomial s u).coeff s = 1 := by
  have hsum : (∑ j : Fin s, if s = (j : ℕ) then u j 0 else 0) = 0 := by
    apply sum_eq_zero
    intro j
    have hne : s ≠ (j : ℕ) := by omega
    simp [hne]
  simp [indicialPolynomial, coeff_X_pow, hsum]
/-- The indicial polynomial has exactly the order of the differential equation as degree. -/
@[simp]
theorem natDegree_indicialPolynomial (s : ℕ) (u : Fin s → ℕ → ℂ) :
    (indicialPolynomial s u).natDegree = s := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [indicialPolynomial]
    apply natDegree_add_le_of_degree_le
    · simp
    · apply natDegree_sum_le_of_forall_le
      intro j _
      calc
        (C (u j 0) * X ^ (j : ℕ)).natDegree ≤
            (C (u j 0)).natDegree + (X ^ (j : ℕ)).natDegree := natDegree_mul_le
        _ ≤ s := by simp
  · simp
@[simp]
theorem leadingCoeff_indicialPolynomial (s : ℕ) (u : Fin s → ℕ → ℂ) :
    (indicialPolynomial s u).leadingCoeff = 1 := by
  rw [leadingCoeff, natDegree_indicialPolynomial]
  exact coeff_indicialPolynomial_order s u
/-- The indicial polynomial is nonzero, including when the order is zero. -/
theorem indicialPolynomial_ne_zero (s : ℕ) (u : Fin s → ℕ → ℂ) :
    indicialPolynomial s u ≠ 0 := by
  intro h
  have := coeff_indicialPolynomial_order s u
  rw [h, coeff_zero] at this
  exact zero_ne_one this
/-- The leading monomial of the indicial polynomial is eventually bounded by a fixed multiple of
the indicial denominator along every shifted natural ray. -/
theorem eventually_le_const_mul_norm_indicialPolynomial (s : ℕ)
    (u : Fin s → ℕ → ℂ) (ρ : ℂ) :
    ∃ C > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ‖(indicialPolynomial s u).leadingCoeff * (ρ + n) ^ (indicialPolynomial s u).natDegree‖ ≤
        C * ‖(indicialPolynomial s u).eval (ρ + n)‖ := by
  let P := indicialPolynomial s u
  change ∃ C > 0, ∀ᶠ n : ℕ in Filter.atTop,
    ‖P.leadingCoeff * (ρ + n) ^ P.natDegree‖ ≤ C * ‖P.eval (ρ + n)‖
  have ht : Filter.Tendsto (fun n : ℕ ↦ ρ + (n : ℂ)) Filter.atTop
      (Bornology.cobounded ℂ) :=
    (tendsto_const_add_cobounded ρ).comp tendsto_natCast_atTop_cobounded
  rcases (P.isEquivalent_cobounded_leading_monomial.isBigO_symm.comp_tendsto ht).exists_pos with
    ⟨C, hC, hbound⟩
  exact ⟨C, hC, by simpa only [Function.comp_apply] using hbound.bound⟩
/-- Quantitative denominator growth in the natural index: up to one fixed constant, the norm of
the shifted indicial denominator dominates `n ^ s`. -/
theorem eventually_natPow_le_const_mul_norm_indicialPolynomial (s : ℕ)
    (u : Fin s → ℕ → ℂ) (ρ : ℂ) :
    ∃ C > 0, ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ s ≤ C * ‖(indicialPolynomial s u).eval (ρ + n)‖ := by
  let P := indicialPolynomial s u
  change ∃ C > 0, ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ s ≤ C * ‖P.eval (ρ + n)‖
  have hnorm : Filter.Tendsto (norm ∘ fun n : ℕ ↦ (n : ℂ)) Filter.atTop Filter.atTop := by
    exact tendsto_norm_atTop_iff_cobounded.mpr
      (tendsto_natCast_atTop_cobounded (α := ℂ))
  have hshift : (fun n : ℕ ↦ ρ + (n : ℂ)) ~[Filter.atTop] fun n : ℕ ↦ (n : ℂ) :=
    Asymptotics.IsEquivalent.refl.const_add_of_norm_tendsto_atTop hnorm
  have ht : Filter.Tendsto (fun n : ℕ ↦ ρ + (n : ℂ)) Filter.atTop
      (Bornology.cobounded ℂ) :=
    (tendsto_const_add_cobounded ρ).comp tendsto_natCast_atTop_cobounded
  have hlead := P.isEquivalent_cobounded_leading_monomial.isBigO_symm.comp_tendsto ht
  rw [show P.leadingCoeff = 1 by simp [P], show P.natDegree = s by simp [P]] at hlead
  simp only [one_mul] at hlead
  have hbig : (fun n : ℕ ↦ ((n : ℂ) ^ s)) =O[Filter.atTop]
      (fun n : ℕ ↦ P.eval (ρ + n)) := by
    exact (hshift.pow s).isBigO_symm.trans hlead
  rcases hbig.exists_pos with ⟨C, hC, hbound⟩
  refine ⟨C, hC, ?_⟩
  simpa only [Complex.norm_natCast, norm_pow] using hbound.bound
/-- The powers occurring in every lower Euler term lose one degree relative to the monic
indicial denominator. -/
private theorem norm_shift_pow_le_order_sub_one {s : ℕ} (hs : 1 ≤ s) (ρ : ℂ)
    {k n : ℕ} (hkn : k ≤ n) (j : Fin s) :
    ‖ρ + k‖ ^ (j : ℕ) ≤ (‖ρ‖ + 1) ^ s * (n + 1 : ℝ) ^ (s - 1) := by
  have hshift : ‖ρ + k‖ ≤ (‖ρ‖ + 1) * (n + 1) := by
    have hk : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have htri := norm_add_le ρ (k : ℂ)
    rw [Complex.norm_natCast] at htri
    nlinarith [norm_nonneg ρ]
  have hbase : 1 ≤ (‖ρ‖ + 1) * (n + 1 : ℝ) := by
    have _hn : 0 ≤ (n : ℝ) := by positivity
    nlinarith [norm_nonneg ρ]
  calc
    ‖ρ + k‖ ^ (j : ℕ) ≤ ((‖ρ‖ + 1) * (n + 1 : ℝ)) ^ (j : ℕ) := by gcongr
    _ ≤ ((‖ρ‖ + 1) * (n + 1 : ℝ)) ^ (s - 1) :=
      pow_le_pow_right₀ hbase (by omega)
    _ = (‖ρ‖ + 1) ^ (s - 1) * (n + 1 : ℝ) ^ (s - 1) := by rw [mul_pow]
    _ ≤ (‖ρ‖ + 1) ^ s * (n + 1 : ℝ) ^ (s - 1) := by
      apply mul_le_mul_of_nonneg_right
      · exact pow_le_pow_right₀ (by nlinarith [norm_nonneg ρ] : 1 ≤ ‖ρ‖ + 1) (by omega)
      · positivity
/-- One summand of the lower Euler convolution, after multiplication by the test radius. -/
private theorem norm_euler_convolution_term_mul_pow_le {s : ℕ} (hs : 1 ≤ s)
    {u : Fin s → ℕ → ℂ} {ρ : ℂ} {c : ℕ → ℂ} {t M B : ℝ} (ht : 0 ≤ t)
    (hM : 0 ≤ M) (hu : ∀ j n, ‖u j n‖ * t ^ n ≤ M)
    {n k : ℕ} (hkn : k ≤ n) (hc : ‖c k‖ * t ^ k ≤ B) (j : Fin s) :
    ‖u j (n + 1 - k) * (ρ + k) ^ (j : ℕ) * c k‖ * t ^ (n + 1) ≤
      M * ((‖ρ‖ + 1) ^ s * (n + 1 : ℝ) ^ (s - 1)) * B := by
  rw [← pow_sub_mul_pow t (by omega : k ≤ n + 1)]
  calc
    ‖u j (n + 1 - k) * (ρ + k) ^ (j : ℕ) * c k‖ *
          (t ^ (n + 1 - k) * t ^ k) =
        (‖u j (n + 1 - k)‖ * t ^ (n + 1 - k)) *
          ‖ρ + k‖ ^ (j : ℕ) * (‖c k‖ * t ^ k) := by
      rw [norm_mul, norm_mul, norm_pow]
      ring
    _ ≤ M * ((‖ρ‖ + 1) ^ s * (n + 1 : ℝ) ^ (s - 1)) * B := by
      gcongr
      · exact hu j (n + 1 - k)
      · exact norm_shift_pow_le_order_sub_one hs ρ hkn j
/-- Natural indices at which the shifted indicial denominator vanishes. -/
def ResonantSet (s : ℕ) (u : Fin s → ℕ → ℂ) (ρ : ℂ) : Set ℕ :=
  {n | (indicialPolynomial s u).eval (ρ + n) = 0}
theorem finite_resonantSet (s : ℕ) (u : Fin s → ℕ → ℂ) (ρ : ℂ) :
    (ResonantSet s u ρ).Finite := by
  let P := indicialPolynomial s u
  let f : ℕ → ℂ := fun n ↦ ρ + n
  have hf : Function.Injective f := by
    intro a b hab
    have : (a : ℂ) = b := by simpa [f] using add_left_cancel hab
    exact_mod_cast this
  have hsub : f '' ResonantSet s u ρ ⊆ (P.roots.toFinset : Set ℂ) := by
    rintro x ⟨n, hn, rfl⟩
    change f n ∈ P.roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (indicialPolynomial_ne_zero s u)]
    exact hn
  exact Set.Finite.of_finite_image
    (P.roots.toFinset.finite_toSet.subset hsub) hf.injOn
/-- The finite set of all resonant natural indices. -/
def resonantIndices (s : ℕ) (u : Fin s → ℕ → ℂ) (ρ : ℂ) : Finset ℕ :=
  (finite_resonantSet s u ρ).toFinset
@[simp]
theorem mem_resonantIndices {s : ℕ} {u : Fin s → ℕ → ℂ} {ρ : ℂ} {n : ℕ} :
    n ∈ resonantIndices s u ρ ↔ (indicialPolynomial s u).eval (ρ + n) = 0 := by
  simp [resonantIndices, ResonantSet]
theorem zero_mem_resonantIndices {s : ℕ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hρ : (indicialPolynomial s u).eval ρ = 0) :
    0 ∈ resonantIndices s u ρ := by
  simpa using hρ
/-- The last resonant index.  It is defined only after fixing an indicial root, so index zero is
always present. -/
def resonanceCutoff (s : ℕ) (u : Fin s → ℕ → ℂ) (ρ : ℂ)
    (hρ : (indicialPolynomial s u).eval ρ = 0) : ℕ :=
  (resonantIndices s u ρ).max' ⟨0, zero_mem_resonantIndices hρ⟩
theorem mem_resonantIndices_le_cutoff {s : ℕ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hρ : (indicialPolynomial s u).eval ρ = 0) {n : ℕ}
    (hn : n ∈ resonantIndices s u ρ) : n ≤ resonanceCutoff s u ρ hρ := by
  exact Finset.le_max' _ _ hn
theorem cutoff_mem_resonantIndices {s : ℕ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hρ : (indicialPolynomial s u).eval ρ = 0) :
    resonanceCutoff s u ρ hρ ∈ resonantIndices s u ρ := by
  exact Finset.max'_mem _ _
theorem indicial_ne_zero_of_cutoff_lt {s : ℕ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    (hρ : (indicialPolynomial s u).eval ρ = 0) {n : ℕ}
    (hn : resonanceCutoff s u ρ hρ < n) :
    (indicialPolynomial s u).eval (ρ + n) ≠ 0 := by
  intro hzero
  have hmem : n ∈ resonantIndices s u ρ := mem_resonantIndices.mpr hzero
  exact (not_le_of_gt hn) (mem_resonantIndices_le_cutoff hρ hmem)
/-- The lower-triangular residual in the coefficient equation at index `n`. -/
def residual (s : ℕ) (u : Fin s → ℕ → ℂ) (ρ : ℂ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ range n, ∑ j : Fin s, u j (n - k) * (ρ + k) ^ (j : ℕ) * c k
/-- The complete lower Euler convolution has one less power of the current index than its
indicial denominator. -/
theorem norm_residual_mul_pow_le {s : ℕ} (hs : 1 ≤ s)
    {u : Fin s → ℕ → ℂ} {ρ : ℂ} {c : ℕ → ℂ} {t M : ℝ} (ht : 0 ≤ t)
    (hM : 0 ≤ M) (hu : ∀ j n, ‖u j n‖ * t ^ n ≤ M)
    {n : ℕ} {b : ℕ → ℝ} (hc : ∀ k ≤ n, ‖c k‖ * t ^ k ≤ b k) :
    ‖residual s u ρ c (n + 1)‖ * t ^ (n + 1) ≤
      s * M * ((‖ρ‖ + 1) ^ s * (n + 1 : ℝ) ^ (s - 1)) *
        ∑ k ∈ range (n + 1), b k := by
  rw [residual]
  calc
    ‖∑ k ∈ range (n + 1), ∑ j : Fin s,
          u j (n + 1 - k) * (ρ + k) ^ (j : ℕ) * c k‖ * t ^ (n + 1) ≤
        (∑ k ∈ range (n + 1), ∑ j : Fin s,
          ‖u j (n + 1 - k) * (ρ + k) ^ (j : ℕ) * c k‖) * t ^ (n + 1) := by
      gcongr
      exact (norm_sum_le _ _).trans <| sum_le_sum fun k _ ↦ norm_sum_le _ _
    _ = ∑ k ∈ range (n + 1), ∑ j : Fin s,
        ‖u j (n + 1 - k) * (ρ + k) ^ (j : ℕ) * c k‖ * t ^ (n + 1) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro k _hk
      rw [sum_mul]
    _ ≤ ∑ k ∈ range (n + 1), ∑ _j : Fin s,
        M * ((‖ρ‖ + 1) ^ s * (n + 1 : ℝ) ^ (s - 1)) * b k := by
      apply sum_le_sum
      intro k hk
      apply sum_le_sum
      intro j _hj
      exact norm_euler_convolution_term_mul_pow_le hs ht hM hu
        (mem_range_succ_iff.mp hk) (hc k (mem_range_succ_iff.mp hk)) j
    _ = s * M * ((‖ρ‖ + 1) ^ s * (n + 1 : ℝ) ^ (s - 1)) *
        ∑ k ∈ range (n + 1), b k := by
      simp only [sum_const, card_univ, Fintype.card_fin]
      calc
        ∑ k ∈ range (n + 1), s •
            (M * ((‖ρ‖ + 1) ^ s * (n + 1 : ℝ) ^ (s - 1)) * b k) =
            ∑ k ∈ range (n + 1),
              (s : ℝ) * M * ((‖ρ‖ + 1) ^ s * (n + 1 : ℝ) ^ (s - 1)) * b k := by
          apply sum_congr rfl
          intro k _hk
          simp only [nsmul_eq_mul]
          ring
        _ = _ := by rw [← mul_sum]
/-- The binomial majorant absorbs the one-degree loss in the lower Euler convolution. -/
theorem mul_pow_sum_choose_le {D B : ℝ} {m n s : ℕ} (hs : 1 ≤ s)
    (hD : D ≤ m) (hB : 0 ≤ B) :
    D * (n + 1 : ℝ) ^ (s - 1) *
        (∑ k ∈ range (n + 1), B * ((k + m).choose m : ℝ)) ≤
      (n + 1 : ℝ) ^ s * (B * ((n + 1 + m).choose m : ℝ)) := by
  have hbinom : (1 : ℝ) + m * ∑ k ∈ range (n + 1), ((k + m).choose m : ℝ) ≤
      (n + 1) * ((n + 1 + m).choose m : ℝ) := by
    have hnat : 1 + m * ∑ k ∈ range (n + 1), (k + m).choose m ≤
        (n + 1) * (n + 1 + m).choose m := by
      rw [Nat.sum_range_add_choose]
      have h1 : 1 ≤ (n + m + 1).choose (m + 1) := Nat.choose_pos (by omega)
      have h2 : (n + m + 1).choose (m + 1) * (m + 1) =
          (n + 1) * (n + 1 + m).choose m := by
        rw [Nat.choose_succ_right_eq (n + m + 1) m, Nat.add_right_comm n m 1,
          Nat.add_sub_cancel, Nat.mul_comm]
      calc
        1 + m * (n + m + 1).choose (m + 1) ≤
            (n + m + 1).choose (m + 1) + m * (n + m + 1).choose (m + 1) :=
          Nat.add_le_add_right h1 _
        _ = (n + m + 1).choose (m + 1) * (m + 1) := by ring
        _ = (n + 1) * (n + 1 + m).choose m := h2
    exact_mod_cast hnat
  have hsum0 : 0 ≤ ∑ k ∈ range (n + 1), ((k + m).choose m : ℝ) := by positivity
  have hcore : D * ∑ k ∈ range (n + 1), ((k + m).choose m : ℝ) ≤
      (n + 1) * ((n + 1 + m).choose m : ℝ) := by
    calc
      D * ∑ k ∈ range (n + 1), ((k + m).choose m : ℝ) ≤
          m * ∑ k ∈ range (n + 1), ((k + m).choose m : ℝ) :=
        mul_le_mul_of_nonneg_right hD hsum0
      _ ≤ 1 + m * ∑ k ∈ range (n + 1), ((k + m).choose m : ℝ) := by linarith
      _ ≤ (n + 1) * ((n + 1 + m).choose m : ℝ) := hbinom
  rw [← mul_sum]
  calc
    D * (n + 1 : ℝ) ^ (s - 1) *
          (B * ∑ k ∈ range (n + 1), ((k + m).choose m : ℝ)) =
        (n + 1 : ℝ) ^ (s - 1) * B *
          (D * ∑ k ∈ range (n + 1), ((k + m).choose m : ℝ)) := by ring
    _ ≤ (n + 1 : ℝ) ^ (s - 1) * B *
        ((n + 1) * ((n + 1 + m).choose m : ℝ)) := by gcongr
    _ = (n + 1 : ℝ) ^ s * (B * ((n + 1 + m).choose m : ℝ)) := by
      have hpow : (n + 1 : ℝ) ^ s = (n + 1 : ℝ) ^ (s - 1) * (n + 1) := by
        conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
      rw [hpow]
      ring
/-- The complete coefficient equation at index `n`. -/
def CoefficientEquation (s : ℕ) (u : Fin s → ℕ → ℂ) (ρ : ℂ)
    (c : ℕ → ℂ) (n : ℕ) : Prop :=
  (indicialPolynomial s u).eval (ρ + n) * c n + residual s u ρ c n = 0
/-- The recurrence is exactly the `n`-th Cauchy coefficient of the full Euler operator. -/
theorem fullCoefficientEquation_of_coefficientEquation {s : ℕ} {u : Fin s → ℕ → ℂ}
    {ρ : ℂ} {c : ℕ → ℂ} {n : ℕ} (h : CoefficientEquation s u ρ c n) :
    (ρ + n) ^ s * c n + ∑ k ∈ range (n + 1), ∑ j : Fin s,
      u j (n - k) * (ρ + k) ^ (j : ℕ) * c k = 0 := by
  rw [CoefficientEquation, eval_indicialPolynomial, residual] at h
  rw [sum_range_succ, Nat.sub_self]
  rw [← Finset.sum_mul]
  linear_combination h
/-- A binomial majorant for every sequence satisfying the arbitrary-order Euler recurrence. -/
theorem norm_mul_pow_le_mul_choose {s : ℕ} (hs : 1 ≤ s)
    {u : Fin s → ℕ → ℂ} {ρ : ℂ} {c : ℕ → ℂ} {t M C B : ℝ} {m N : ℕ}
    (ht : 0 ≤ t) (hM : 0 ≤ M) (hC : 0 ≤ C) (hB0 : 0 ≤ B) (hN : 1 ≤ N)
    (hu : ∀ j n, ‖u j n‖ * t ^ n ≤ M)
    (hq : ∀ n, N ≤ n → (n : ℝ) ^ s ≤
      C * ‖(indicialPolynomial s u).eval (ρ + n)‖)
    (hm : C * s * M * (‖ρ‖ + 1) ^ s ≤ m)
    (hB : ∀ k < N, ‖c k‖ * t ^ k ≤ B)
    (hc : ∀ n, N ≤ n → CoefficientEquation s u ρ c n) (n : ℕ) :
    ‖c n‖ * t ^ n ≤ B * ((n + m).choose m : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases lt_or_ge n N with hn | hn
      · exact (hB n hn).trans <|
          le_mul_of_one_le_right hB0 (by exact_mod_cast Nat.choose_pos (by omega))
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hstep : ‖(indicialPolynomial s u).eval (ρ + ((n + 1 : ℕ) : ℂ))‖ * ‖c (n + 1)‖ =
          ‖residual s u ρ c (n + 1)‖ := by
        have hprod : (indicialPolynomial s u).eval (ρ + ((n + 1 : ℕ) : ℂ)) * c (n + 1) =
            -residual s u ρ c (n + 1) := by
          have heq := hc (n + 1) hn
          rw [CoefficientEquation] at heq
          linear_combination heq
        rw [← norm_mul, hprod, norm_neg]
      have hres := norm_residual_mul_pow_le hs (ρ := ρ) ht hM hu
        (b := fun k ↦ B * ((k + m).choose m : ℝ))
        (n := n) (fun k hk ↦ ih k (by omega))
      have hkey : (n + 1 : ℝ) ^ s * (‖c (n + 1)‖ * t ^ (n + 1)) ≤
          (n + 1 : ℝ) ^ s * (B * ((n + 1 + m).choose m : ℝ)) := by
        calc
          (n + 1 : ℝ) ^ s * (‖c (n + 1)‖ * t ^ (n + 1)) =
              ((n + 1 : ℝ) ^ s * ‖c (n + 1)‖) * t ^ (n + 1) := by ring
          _ ≤ (C * ‖(indicialPolynomial s u).eval (ρ + ((n + 1 : ℕ) : ℂ))‖ *
              ‖c (n + 1)‖) * t ^ (n + 1) := by
            gcongr
            simpa only [Nat.cast_add, Nat.cast_one] using hq (n + 1) hn
          _ = C * (‖residual s u ρ c (n + 1)‖ * t ^ (n + 1)) := by
            calc
              (C * ‖(indicialPolynomial s u).eval (ρ + ((n + 1 : ℕ) : ℂ))‖ *
                  ‖c (n + 1)‖) * t ^ (n + 1) =
                  C * (‖(indicialPolynomial s u).eval (ρ + ((n + 1 : ℕ) : ℂ))‖ *
                    ‖c (n + 1)‖) * t ^ (n + 1) := by ring
              _ = C * ‖residual s u ρ c (n + 1)‖ * t ^ (n + 1) := by rw [hstep]
              _ = C * (‖residual s u ρ c (n + 1)‖ * t ^ (n + 1)) := by ring
          _ ≤ C * (s * M * ((‖ρ‖ + 1) ^ s * (n + 1 : ℝ) ^ (s - 1)) *
              ∑ k ∈ range (n + 1), B * ((k + m).choose m : ℝ)) := by
            gcongr
          _ = (C * s * M * (‖ρ‖ + 1) ^ s) * (n + 1 : ℝ) ^ (s - 1) *
              ∑ k ∈ range (n + 1), B * ((k + m).choose m : ℝ) := by ring
          _ ≤ (n + 1 : ℝ) ^ s * (B * ((n + 1 + m).choose m : ℝ)) :=
            mul_pow_sum_choose_le hs hm hB0
      simpa [add_right_comm n 1 m] using
        le_of_mul_le_mul_left hkey (by positivity)
theorem residual_congr_before {s : ℕ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    {c d : ℕ → ℂ} {n : ℕ} (h : ∀ k < n, c k = d k) :
    residual s u ρ c n = residual s u ρ d n := by
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro j _hj
  rw [h k (mem_range.mp hk)]
/-! ### The finite obstruction operator -/
/-- The residual at an index represented inside a finite coefficient vector. -/
def finiteResidual (s : ℕ) (u : Fin s → ℕ → ℂ) (ρ : ℂ) (N : ℕ)
    (c : Fin (N + 1) → ℂ) (n : Fin (N + 1)) : ℂ :=
  ∑ k : Fin n, ∑ j : Fin s,
    u j (n - k) * (ρ + k) ^ (j : ℕ) * c ⟨k, k.isLt.trans n.isLt⟩
/-- The explicit finite lower-triangular obstruction matrix.  Its `n`-th coordinate is the
complete coefficient equation at `n`; in particular, equations at later resonant indices are not
discarded. -/
def obstructionMap (s : ℕ) (u : Fin s → ℕ → ℂ) (ρ : ℂ) (N : ℕ) :
    (Fin (N + 1) → ℂ) →ₗ[ℂ] Fin (N + 1) → ℂ where
  toFun c n := (indicialPolynomial s u).eval (ρ + (n : ℕ)) * c n +
    finiteResidual s u ρ N c n
  map_add' c d := by
    ext n
    simp only [Pi.add_apply, mul_add, finiteResidual, Finset.sum_add_distrib]
    ring
  map_smul' a c := by
    ext n
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, finiteResidual]
    rw [mul_add, Finset.mul_sum]
    apply congrArg₂ (· + ·) (by ring)
    apply sum_congr rfl
    intro k _hk
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _hj
    ring
@[simp]
theorem obstructionMap_apply {s : ℕ} {u : Fin s → ℕ → ℂ} {ρ : ℂ} {N : ℕ}
    (c : Fin (N + 1) → ℂ) (n : Fin (N + 1)) :
    obstructionMap s u ρ N c n =
      (indicialPolynomial s u).eval (ρ + (n : ℕ)) * c n + finiteResidual s u ρ N c n := rfl
/-- Coefficient vectors passing every equation through the final resonant index. -/
def CompatibleHead (s : ℕ) (u : Fin s → ℕ → ℂ) (ρ : ℂ) (N : ℕ) :
    Submodule ℂ (Fin (N + 1) → ℂ) :=
  LinearMap.ker (obstructionMap s u ρ N)
/-- Extend finite compatible data after a cutoff at which all shifted indicial denominators are
nonzero.  The strong recursion uses only earlier coefficients. -/
def extendCoefficients (s : ℕ) (u : Fin s → ℕ → ℂ) (ρ : ℂ) (N : ℕ)
    (head : Fin (N + 1) → ℂ) (n : ℕ) : ℂ :=
  Nat.strongRec (motive := fun _ ↦ ℂ) (fun n previous ↦
    if hn : n < N + 1 then head ⟨n, hn⟩ else
      -((indicialPolynomial s u).eval (ρ + n))⁻¹ *
        ∑ k : Fin n, ∑ j : Fin s,
          u j (n - k) * (ρ + k) ^ (j : ℕ) * previous k k.isLt) n
@[simp]
theorem extendCoefficients_of_lt {s : ℕ} {u : Fin s → ℕ → ℂ} {ρ : ℂ} {N : ℕ}
    (head : Fin (N + 1) → ℂ) {n : ℕ} (hn : n < N + 1) :
    extendCoefficients s u ρ N head n = head ⟨n, hn⟩ := by
  rw [extendCoefficients, Nat.strongRec_eq]
  simp [hn]
theorem extendCoefficients_of_cutoff_lt {s : ℕ} {u : Fin s → ℕ → ℂ} {ρ : ℂ} {N : ℕ}
    (head : Fin (N + 1) → ℂ) {n : ℕ} (hn : N < n) :
    extendCoefficients s u ρ N head n =
      -((indicialPolynomial s u).eval (ρ + n))⁻¹ *
        residual s u ρ (extendCoefficients s u ρ N head) n := by
  rw [extendCoefficients, Nat.strongRec_eq]
  simp only [show ¬n < N + 1 by omega, ↓reduceDIte]
  let F : ℕ → ℂ := fun k ↦ ∑ j : Fin s,
    u j (n - k) * (ρ + k) ^ (j : ℕ) * extendCoefficients s u ρ N head k
  change -((indicialPolynomial s u).eval (ρ + n))⁻¹ * (∑ k : Fin n, F k) =
    -((indicialPolynomial s u).eval (ρ + n))⁻¹ *
      residual s u ρ (extendCoefficients s u ρ N head) n
  rw [residual]
  change -((indicialPolynomial s u).eval (ρ + n))⁻¹ * (∑ k : Fin n, F k) =
    -((indicialPolynomial s u).eval (ρ + n))⁻¹ * ∑ k ∈ range n, F k
  rw [Fin.sum_univ_eq_sum_range F]
theorem coefficientEquation_extend_of_cutoff_lt {s : ℕ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    {N : ℕ} (hden : ∀ n, N < n → (indicialPolynomial s u).eval (ρ + n) ≠ 0)
    (head : Fin (N + 1) → ℂ) {n : ℕ} (hn : N < n) :
    CoefficientEquation s u ρ (extendCoefficients s u ρ N head) n := by
  rw [CoefficientEquation, extendCoefficients_of_cutoff_lt head hn]
  let a := (indicialPolynomial s u).eval (ρ + n)
  let r := residual s u ρ (extendCoefficients s u ρ N head) n
  change a * (-a⁻¹ * r) + r = 0
  have ha : a ≠ 0 := hden n hn
  calc
    a * (-a⁻¹ * r) + r = -(a * a⁻¹) * r + r := by ring
    _ = 0 := by rw [mul_inv_cancel₀ ha]; ring
/-! ### Complete formal solutions -/
/-- The finite residual is the ordinary residual of the extended sequence at every index in the
finite head. -/
theorem finiteResidual_eq_residual_extend {s : ℕ} {u : Fin s → ℕ → ℂ} {ρ : ℂ} {N : ℕ}
    (head : Fin (N + 1) → ℂ) (n : Fin (N + 1)) :
    finiteResidual s u ρ N head n =
      residual s u ρ (extendCoefficients s u ρ N head) n := by
  rw [finiteResidual, residual, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _hk
  rw [extendCoefficients_of_lt head (k.isLt.trans n.isLt)]
/-- Extending a sum of finite heads is the sum of their extensions. -/
theorem extendCoefficients_add {s : ℕ} {u : Fin s → ℕ → ℂ} {ρ : ℂ} {N : ℕ}
    (a b : Fin (N + 1) → ℂ) (n : ℕ) :
    extendCoefficients s u ρ N (a + b) n =
      extendCoefficients s u ρ N a n + extendCoefficients s u ρ N b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn : n < N + 1
      · rw [extendCoefficients_of_lt (a + b) hn, extendCoefficients_of_lt a hn,
          extendCoefficients_of_lt b hn]
        rfl
      · have hN : N < n := by omega
        rw [extendCoefficients_of_cutoff_lt (a + b) hN,
          extendCoefficients_of_cutoff_lt a hN, extendCoefficients_of_cutoff_lt b hN]
        have hr : residual s u ρ (extendCoefficients s u ρ N (a + b)) n =
            residual s u ρ (extendCoefficients s u ρ N a) n +
              residual s u ρ (extendCoefficients s u ρ N b) n := by
          unfold residual
          rw [← Finset.sum_add_distrib]
          apply sum_congr rfl
          intro k hk
          rw [← Finset.sum_add_distrib]
          apply sum_congr rfl
          intro j _hj
          rw [ih k (mem_range.mp hk)]
          ring
        rw [hr]
        ring
/-- Extending a scalar multiple of a finite head is the scalar multiple of its extension. -/
theorem extendCoefficients_smul {s : ℕ} {u : Fin s → ℕ → ℂ} {ρ : ℂ} {N : ℕ}
    (a : ℂ) (head : Fin (N + 1) → ℂ) (n : ℕ) :
    extendCoefficients s u ρ N (a • head) n =
      a • extendCoefficients s u ρ N head n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn : n < N + 1
      · rw [extendCoefficients_of_lt (a • head) hn, extendCoefficients_of_lt head hn]
        rfl
      · have hN : N < n := by omega
        rw [extendCoefficients_of_cutoff_lt (a • head) hN,
          extendCoefficients_of_cutoff_lt head hN]
        have hr : residual s u ρ (extendCoefficients s u ρ N (a • head)) n =
            a * residual s u ρ (extendCoefficients s u ρ N head) n := by
          unfold residual
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro k hk
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro j _hj
          rw [ih k (mem_range.mp hk)]
          simp only [smul_eq_mul]
          ring
        rw [hr]
        ring
/-- Linear extension of a finite coefficient head by the nonresonant recurrence. -/
def extensionLinearMap (s : ℕ) (u : Fin s → ℕ → ℂ) (ρ : ℂ) (N : ℕ) :
    (Fin (N + 1) → ℂ) →ₗ[ℂ] ℕ → ℂ where
  toFun := extendCoefficients s u ρ N
  map_add' a b := funext (extendCoefficients_add a b)
  map_smul' a head := funext (extendCoefficients_smul a head)
/-- The coefficient operator of the formal Euler equation. -/
def coefficientOperator (s : ℕ) (u : Fin s → ℕ → ℂ) (ρ : ℂ) :
    (ℕ → ℂ) →ₗ[ℂ] ℕ → ℂ where
  toFun c n := (indicialPolynomial s u).eval (ρ + n) * c n + residual s u ρ c n
  map_add' c d := by
    ext n
    simp only [Pi.add_apply, mul_add, residual, Finset.sum_add_distrib]
    ring
  map_smul' a c := by
    ext n
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, residual]
    rw [mul_add, Finset.mul_sum]
    apply congrArg₂ (· + ·) (by ring)
    apply sum_congr rfl
    intro k _hk
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _hj
    ring
/-- All formal power-series solutions in the fixed exponent gauge. -/
def FormalSolution (s : ℕ) (u : Fin s → ℕ → ℂ) (ρ : ℂ) : Submodule ℂ (ℕ → ℂ) :=
  LinearMap.ker (coefficientOperator s u ρ)
@[simp]
theorem mem_FormalSolution {s : ℕ} {u : Fin s → ℕ → ℂ} {ρ : ℂ} {c : ℕ → ℂ} :
    c ∈ FormalSolution s u ρ ↔ ∀ n, CoefficientEquation s u ρ c n := by
  rw [FormalSolution, LinearMap.mem_ker]
  constructor
  · intro hc n
    have hn := congrFun hc n
    exact hn
  · intro hc
    ext n
    exact hc n
/-- A compatible finite head extends to a complete formal solution once every later denominator
is nonzero. -/
theorem extendCoefficients_mem_FormalSolution {s : ℕ} {u : Fin s → ℕ → ℂ} {ρ : ℂ}
    {N : ℕ} (hden : ∀ n, N < n → (indicialPolynomial s u).eval (ρ + n) ≠ 0)
    (head : CompatibleHead s u ρ N) :
    extendCoefficients s u ρ N head ∈ FormalSolution s u ρ := by
  rw [mem_FormalSolution]
  intro n
  by_cases hn : n < N + 1
  · let i : Fin (N + 1) := ⟨n, hn⟩
    have hi := congrFun head.property i
    change CoefficientEquation s u ρ (extendCoefficients s u ρ N head) n
    rw [CoefficientEquation, ← finiteResidual_eq_residual_extend (head : Fin (N + 1) → ℂ) i,
      extendCoefficients_of_lt (head : Fin (N + 1) → ℂ) hn]
    exact hi
  · exact coefficientEquation_extend_of_cutoff_lt hden head (by omega)
/-- Restricting an arbitrary sequence to the finite head preserves the residual at indices in
that head. -/
theorem finiteResidual_restrict {s : ℕ} {u : Fin s → ℕ → ℂ} {ρ : ℂ} {N : ℕ}
    (c : ℕ → ℂ) (n : Fin (N + 1)) :
    finiteResidual s u ρ N (fun k ↦ c k) n = residual s u ρ c n := by
  rw [finiteResidual, residual, ← Fin.sum_univ_eq_sum_range]
/-- The finite restriction of a complete formal solution satisfies every obstruction equation. -/
theorem restrict_mem_CompatibleHead {s : ℕ} {u : Fin s → ℕ → ℂ} {ρ : ℂ} {N : ℕ}
    (c : FormalSolution s u ρ) :
    (fun n : Fin (N + 1) ↦ (c : ℕ → ℂ) (n : ℕ)) ∈ CompatibleHead s u ρ N := by
  rw [CompatibleHead, LinearMap.mem_ker]
  ext n
  have hc := (mem_FormalSolution.mp c.property) (n : ℕ)
  rw [CoefficientEquation] at hc
  change (indicialPolynomial s u).eval (ρ + (n : ℕ)) * (c : ℕ → ℂ) n +
      finiteResidual s u ρ N (fun k : Fin (N + 1) ↦ (c : ℕ → ℂ) (k : ℕ)) n = 0
  rw [finiteResidual_restrict]
  exact hc
/-- Linear restriction from complete formal solutions to their finite coefficient heads. -/
def restrictionLinearMap (s : ℕ) (u : Fin s → ℕ → ℂ) (ρ : ℂ) (N : ℕ) :
    FormalSolution s u ρ →ₗ[ℂ] CompatibleHead s u ρ N where
  toFun c := ⟨fun n ↦ (c : ℕ → ℂ) (n : ℕ), restrict_mem_CompatibleHead c⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- A complete formal solution is uniquely determined by its coefficients through any cutoff
after which all indicial denominators are nonzero. -/
theorem extend_restrict_eq {s : ℕ} {u : Fin s → ℕ → ℂ} {ρ : ℂ} {N : ℕ}
    (hden : ∀ n, N < n → (indicialPolynomial s u).eval (ρ + n) ≠ 0)
    (c : FormalSolution s u ρ) (n : ℕ) :
    extendCoefficients s u ρ N (fun k : Fin (N + 1) ↦ (c : ℕ → ℂ) (k : ℕ)) n =
      (c : ℕ → ℂ) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn : n < N + 1
      · rw [extendCoefficients_of_lt _ hn]
      · have hN : N < n := by omega
        rw [extendCoefficients_of_cutoff_lt _ hN]
        have hr : residual s u ρ
              (extendCoefficients s u ρ N
                (fun k : Fin (N + 1) ↦ (c : ℕ → ℂ) (k : ℕ))) n =
            residual s u ρ (c : ℕ → ℂ) n := by
          apply residual_congr_before
          intro k hk
          exact ih k hk
        rw [hr]
        let a := (indicialPolynomial s u).eval (ρ + n)
        let r := residual s u ρ (c : ℕ → ℂ) n
        have ha : a ≠ 0 := hden n hN
        have hc := (mem_FormalSolution.mp c.property) n
        change a * (c : ℕ → ℂ) n + r = 0 at hc
        have hac : a * (c : ℕ → ℂ) n = -r := by
          calc
            a * (c : ℕ → ℂ) n = (a * (c : ℕ → ℂ) n + r) - r := by ring
            _ = -r := by rw [hc]; ring
        change -a⁻¹ * r = (c : ℕ → ℂ) n
        calc
          -a⁻¹ * r = a⁻¹ * (-r) := by ring
          _ = a⁻¹ * (a * (c : ℕ → ℂ) n) := by rw [hac]
          _ = (c : ℕ → ℂ) n := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
/-- Finite restriction is a complex-linear equivalence between compatible obstruction data and
all complete formal solutions. -/
def formalSolutionEquivCompatibleHead (s : ℕ) (u : Fin s → ℕ → ℂ) (ρ : ℂ) (N : ℕ)
    (hden : ∀ n, N < n → (indicialPolynomial s u).eval (ρ + n) ≠ 0) :
    FormalSolution s u ρ ≃ₗ[ℂ] CompatibleHead s u ρ N where
  toFun := restrictionLinearMap s u ρ N
  invFun head := ⟨extensionLinearMap s u ρ N head,
    extendCoefficients_mem_FormalSolution hden head⟩
  left_inv c := by
    apply Subtype.ext
    funext n
    exact extend_restrict_eq hden c n
  right_inv head := by
    apply Subtype.ext
    funext n
    change extendCoefficients s u ρ N (head : Fin (N + 1) → ℂ) n =
      (head : Fin (N + 1) → ℂ) n
    exact extendCoefficients_of_lt head n.isLt
  map_add' c d := (restrictionLinearMap s u ρ N).map_add c d
  map_smul' a c := (restrictionLinearMap s u ρ N).map_smul a c
/-- The canonical formal equivalence at the final resonant index. -/
def resonantFormalEquiv {s : ℕ} (u : Fin s → ℕ → ℂ) (ρ : ℂ)
    (hρ : (indicialPolynomial s u).eval ρ = 0) :
    FormalSolution s u ρ ≃ₗ[ℂ]
      CompatibleHead s u ρ (resonanceCutoff s u ρ hρ) :=
  formalSolutionEquivCompatibleHead s u ρ (resonanceCutoff s u ρ hρ)
    (fun _ hn ↦ indicial_ne_zero_of_cutoff_lt hρ hn)
/-! ### Normalized obstruction data -/
/-- The leading-coefficient functional on compatible finite data. -/
def leadingCoefficient (s : ℕ) (u : Fin s → ℕ → ℂ) (ρ : ℂ) (N : ℕ) :
    CompatibleHead s u ρ N →ₗ[ℂ] ℂ where
  toFun c := (c : Fin (N + 1) → ℂ) 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Compatible finite data with normalized leading coefficient one. -/
def NormalizedHead (s : ℕ) (u : Fin s → ℕ → ℂ) (ρ : ℂ) (N : ℕ) :=
  {c : CompatibleHead s u ρ N // leadingCoefficient s u ρ N c = 1}
/-- The vector space directing the normalized affine solution space. -/
def HomogeneousHead (s : ℕ) (u : Fin s → ℕ → ℂ) (ρ : ℂ) (N : ℕ) :
    Submodule ℂ (CompatibleHead s u ρ N) :=
  LinearMap.ker (leadingCoefficient s u ρ N)
/-- The normalized problem is nonempty exactly when some compatible vector has nonzero leading
coefficient.  Such a vector is normalized by one scalar division. -/
theorem nonempty_normalizedHead_iff {s : ℕ} {u : Fin s → ℕ → ℂ} {ρ : ℂ} {N : ℕ} :
    Nonempty (NormalizedHead s u ρ N) ↔
      ∃ c : CompatibleHead s u ρ N, leadingCoefficient s u ρ N c ≠ 0 := by
  constructor
  · rintro ⟨c⟩
    exact ⟨c.val, by rw [c.property]; exact one_ne_zero⟩
  · rintro ⟨c, hc⟩
    let a := (leadingCoefficient s u ρ N c)⁻¹
    refine ⟨⟨a • c, ?_⟩⟩
    change a * leadingCoefficient s u ρ N c = 1
    exact inv_mul_cancel₀ hc
/-- After choosing one normalized vector, all normalized vectors form its translate by the kernel
of the leading-coefficient functional. -/
def normalizedHeadEquivHomogeneous {s : ℕ} {u : Fin s → ℕ → ℂ} {ρ : ℂ} {N : ℕ}
    (base : NormalizedHead s u ρ N) :
    NormalizedHead s u ρ N ≃ HomogeneousHead s u ρ N where
  toFun c := ⟨c.val - base.val, by
    rw [HomogeneousHead, LinearMap.mem_ker, map_sub, c.property, base.property, sub_self]⟩
  invFun d := ⟨base.val + d.val, by
    have hd : leadingCoefficient s u ρ N d = 0 := d.property
    rw [map_add, base.property, hd, add_zero]⟩
  left_inv c := by
    apply Subtype.ext
    change base.val + (c.val - base.val) = c.val
    abel
  right_inv d := by
    apply Subtype.ext
    change base.val + d.val - base.val = d.val
    abel
/-- The finite normalized conditions are precisely the matrix equations together with `c₀ = 1`. -/
theorem mem_normalizedHead_iff {s : ℕ} {u : Fin s → ℕ → ℂ} {ρ : ℂ} {N : ℕ}
    (c : Fin (N + 1) → ℂ) :
    (∃ x : NormalizedHead s u ρ N, (x.val : Fin (N + 1) → ℂ) = c) ↔
      obstructionMap s u ρ N c = 0 ∧ c 0 = 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val.property, x.property⟩
  · rintro ⟨hc, h0⟩
    have hmem : c ∈ CompatibleHead s u ρ N := by
      rw [CompatibleHead, LinearMap.mem_ker]
      exact hc
    exact ⟨⟨⟨c, hmem⟩, h0⟩, rfl⟩
/-! ### Dimension bound -/
/-- Restriction of a compatible head to the resonant coordinates. -/
def resonantCoordinateMap {s : ℕ} (u : Fin s → ℕ → ℂ) (ρ : ℂ)
    (hρ : (indicialPolynomial s u).eval ρ = 0) :
    CompatibleHead s u ρ (resonanceCutoff s u ρ hρ) →ₗ[ℂ]
      ({n // n ∈ resonantIndices s u ρ} → ℂ) where
  toFun c n := (c : Fin (resonanceCutoff s u ρ hρ + 1) → ℂ)
    ⟨n, Nat.lt_succ_iff.mpr (mem_resonantIndices_le_cutoff hρ n.property)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Resonant coordinates determine a compatible head: all other coordinates are recovered from
the lower-triangular equation with nonzero diagonal. -/
theorem resonantCoordinateMap_injective {s : ℕ} (u : Fin s → ℕ → ℂ) (ρ : ℂ)
    (hρ : (indicialPolynomial s u).eval ρ = 0) :
    Function.Injective (resonantCoordinateMap u ρ hρ) := by
  intro c d hcd
  apply Subtype.ext
  funext n
  have hall : ∀ m (hm : m < resonanceCutoff s u ρ hρ + 1),
      (c : Fin (resonanceCutoff s u ρ hρ + 1) → ℂ) ⟨m, hm⟩ =
        (d : Fin (resonanceCutoff s u ρ hρ + 1) → ℂ) ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro hm
        by_cases hres : m ∈ resonantIndices s u ρ
        · have heq := congrFun hcd ⟨m, hres⟩
          change (c : Fin (resonanceCutoff s u ρ hρ + 1) → ℂ)
              ⟨m, Nat.lt_succ_iff.mpr (mem_resonantIndices_le_cutoff hρ hres)⟩ =
            (d : Fin (resonanceCutoff s u ρ hρ + 1) → ℂ)
              ⟨m, Nat.lt_succ_iff.mpr (mem_resonantIndices_le_cutoff hρ hres)⟩ at heq
          exact heq
        · let i : Fin (resonanceCutoff s u ρ hρ + 1) := ⟨m, hm⟩
          let a := (indicialPolynomial s u).eval (ρ + m)
          have ha : a ≠ 0 := by
            intro ha0
            exact hres (mem_resonantIndices.mpr ha0)
          have hfr : finiteResidual s u ρ (resonanceCutoff s u ρ hρ) c i =
              finiteResidual s u ρ (resonanceCutoff s u ρ hρ) d i := by
            unfold finiteResidual
            apply sum_congr rfl
            intro k _hk
            apply sum_congr rfl
            intro j _hj
            rw [ih k k.isLt (k.isLt.trans i.isLt)]
          have hc := congrFun c.property i
          have hd := congrFun d.property i
          change a * (c : Fin (resonanceCutoff s u ρ hρ + 1) → ℂ) i +
              finiteResidual s u ρ (resonanceCutoff s u ρ hρ) c i = 0 at hc
          change a * (d : Fin (resonanceCutoff s u ρ hρ + 1) → ℂ) i +
              finiteResidual s u ρ (resonanceCutoff s u ρ hρ) d i = 0 at hd
          have hceq : a * (c : Fin (resonanceCutoff s u ρ hρ + 1) → ℂ) i =
              -finiteResidual s u ρ (resonanceCutoff s u ρ hρ) c i := by
            calc
              a * (c : Fin (resonanceCutoff s u ρ hρ + 1) → ℂ) i =
                  (a * (c : Fin (resonanceCutoff s u ρ hρ + 1) → ℂ) i +
                    finiteResidual s u ρ (resonanceCutoff s u ρ hρ) c i) -
                      finiteResidual s u ρ (resonanceCutoff s u ρ hρ) c i := by ring
              _ = _ := by rw [hc]; ring
          have hdeq : a * (d : Fin (resonanceCutoff s u ρ hρ + 1) → ℂ) i =
              -finiteResidual s u ρ (resonanceCutoff s u ρ hρ) d i := by
            calc
              a * (d : Fin (resonanceCutoff s u ρ hρ + 1) → ℂ) i =
                  (a * (d : Fin (resonanceCutoff s u ρ hρ + 1) → ℂ) i +
                    finiteResidual s u ρ (resonanceCutoff s u ρ hρ) d i) -
                      finiteResidual s u ρ (resonanceCutoff s u ρ hρ) d i := by ring
              _ = _ := by rw [hd]; ring
          have hprod : a * (c : Fin (resonanceCutoff s u ρ hρ + 1) → ℂ) i =
              a * (d : Fin (resonanceCutoff s u ρ hρ + 1) → ℂ) i := by
            calc
              _ = -finiteResidual s u ρ (resonanceCutoff s u ρ hρ) c i := hceq
              _ = -finiteResidual s u ρ (resonanceCutoff s u ρ hρ) d i := by rw [hfr]
              _ = _ := hdeq.symm
          change (c : Fin (resonanceCutoff s u ρ hρ + 1) → ℂ) i =
            (d : Fin (resonanceCutoff s u ρ hρ + 1) → ℂ) i
          calc
            (c : Fin (resonanceCutoff s u ρ hρ + 1) → ℂ) i =
                a⁻¹ * (a * (c : Fin (resonanceCutoff s u ρ hρ + 1) → ℂ) i) := by
                  rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
            _ = a⁻¹ * (a * (d : Fin (resonanceCutoff s u ρ hρ + 1) → ℂ) i) := by rw [hprod]
            _ = (d : Fin (resonanceCutoff s u ρ hρ + 1) → ℂ) i := by
                  rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  exact hall n n.isLt
/-- The dimension of the full finite obstruction kernel is at most the number of resonant
indices, with multiplicities of roots irrelevant to this count. -/
theorem finrank_compatibleHead_le_card_resonantIndices {s : ℕ} (u : Fin s → ℕ → ℂ)
    (ρ : ℂ) (hρ : (indicialPolynomial s u).eval ρ = 0) :
    Module.finrank ℂ (CompatibleHead s u ρ (resonanceCutoff s u ρ hρ)) ≤
      (resonantIndices s u ρ).card := by
  calc
    Module.finrank ℂ (CompatibleHead s u ρ (resonanceCutoff s u ρ hρ)) ≤
        Module.finrank ℂ ({n // n ∈ resonantIndices s u ρ} → ℂ) :=
      LinearMap.finrank_le_finrank_of_injective (resonantCoordinateMap_injective u ρ hρ)
    _ = Fintype.card {n // n ∈ resonantIndices s u ρ} := Module.finrank_pi ℂ
    _ = (resonantIndices s u ρ).card := Fintype.card_coe _
end ResonantLogFree
end TauCeti
