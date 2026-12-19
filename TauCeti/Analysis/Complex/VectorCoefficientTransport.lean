/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
/-!
# Exact finite matrix action on a fixed full vector expansion

A nonzero matrix entry must join compatible exponent lifts. The resulting full
sum is of the SAME matrix-transformed actual function. Integer and natural matrix
hypotheses are explicit and distinct; arbitrary complex gauges need not preserve
integrality or positivity. 
-/
@[expose] public section
open scoped BigOperators Matrix
namespace TauCeti

/-- Full expansion of one independently specified vector-valued function in a fixed wave
dictionary. -/
structure FixedVectorExpansion {X ι : Type*} (F : X → ι → ℂ) (wave : ℂ → X → ℂ) where
  /-- Chosen complex exponent lifts in the original component coordinates. -/
  exponent : ι → ℂ
  /-- Original coefficient dictionary at all integer indices. -/
  coeff : ι → ℤ → ℂ
  /-- Full sums identify the SAME specified function at every point and component. -/
  fullSum : ∀ x i, HasSum (fun n : ℤ ↦ coeff i n * wave (exponent i + (n : ℂ)) x) (F x i)


/-- Full coefficient matrix action at every integer index. -/
def matrixCoefficients {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (c : ι → ℤ → ℂ) : κ → ℤ → ℂ := fun j n ↦ (A *ᵥ (fun i ↦ c i n)) j

/-- Finite matrix action preserves a full expansion when all nonzero entries respect exponent
lifts. -/
def FixedVectorExpansion.matrixTransport {X ι κ : Type*} [Fintype ι]
    {F : X → ι → ℂ} {wave : ℂ → X → ℂ} (s : FixedVectorExpansion F wave)
    (A : Matrix κ ι ℂ) (beta : κ → ℂ)
    (hcompat : ∀ j i, A j i ≠ 0 → s.exponent i = beta j) :
    FixedVectorExpansion (fun x j ↦ ∑ i, A j i * F x i) wave where
  exponent := beta
  coeff := matrixCoefficients A s.coeff
  fullSum := by
    intro x j
    have hs := hasSum_sum (s := Finset.univ) (fun i _ ↦ (s.fullSum x i).mul_left (A j i))
    have he : (fun n : ℤ ↦ matrixCoefficients A s.coeff j n * wave (beta j + (n : ℂ)) x) =
        (fun n : ℤ ↦ ∑ i, A j i * (s.coeff i n * wave (s.exponent i + (n : ℂ)) x)) := by
      funext n
      rw [matrixCoefficients, Matrix.mulVec, dotProduct, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hz : A j i = 0
      · simp [hz]
      · rw [hcompat j i hz]
        exact mul_assoc _ _ _
    rw [he]
    exact hs

/-- The complete transformed dictionary is the literal finite matrix sum. -/
theorem FixedVectorExpansion.matrixTransport_coeff {X ι κ : Type*} [Fintype ι]
    {F : X → ι → ℂ} {wave : ℂ → X → ℂ} (s : FixedVectorExpansion F wave)
    (A : Matrix κ ι ℂ) (beta : κ → ℂ)
    (hcompat : ∀ j i, A j i ≠ 0 → s.exponent i = beta j) (j : κ) (n : ℤ) :
    (s.matrixTransport A beta hcompat).coeff j n = ∑ i, A j i * s.coeff i n := rfl

/-- Matrix action transports equality on ANY specified set of integer coefficients. -/
theorem matrixCoefficients_match {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (c d : ι → ℤ → ℂ) (S : Set ℤ)
    (he : ∀ i n, n ∈ S → c i n = d i n) :
    ∀ j n, n ∈ S → matrixCoefficients A c j n = matrixCoefficients A d j n := by
  intro j n hn
  apply Finset.sum_congr rfl
  intro i _
  change A j i * c i n = A j i * d i n
  rw [he i n hn]

/-- One lower support bound for all original components is preserved by every finite matrix. -/
theorem matrixCoefficients_below {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (c : ι → ℤ → ℂ) (L : ℤ) (hl : ∀ i n, n < L → c i n = 0) :
    ∀ j n, n < L → matrixCoefficients A c j n = 0 := by
  intro j n hn
  simp [matrixCoefficients, Matrix.mulVec, dotProduct, hl _ n hn]

/-- An explicitly supplied left inverse recovers EVERY original coefficient. -/
theorem matrixCoefficients_left_inverse {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) (hBA : B * A = 1)
    (c : ι → ℤ → ℂ) : matrixCoefficients B (matrixCoefficients A c) = c := by
  funext i n
  change (B *ᵥ (A *ᵥ fun k ↦ c k n)) i = c i n
  rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]

/-- With a supplied left inverse, finite matching is equivalent in BOTH directions. -/
theorem matrixCoefficients_match_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) (hBA : B * A = 1)
    (c d : ι → ℤ → ℂ) (S : Set ℤ) :
    (∀ j n, n ∈ S → matrixCoefficients A c j n = matrixCoefficients A d j n) ↔
      ∀ i n, n ∈ S → c i n = d i n := by
  constructor
  · intro he
    have h := matrixCoefficients_match B (matrixCoefficients A c) (matrixCoefficients A d) S he
    simpa only [matrixCoefficients_left_inverse A B hBA] using h
  · exact matrixCoefficients_match A c d S

/-- Explicit finite sums of integer-valued complex coefficients remain integer-valued. -/
private theorem finiteComplexSumIntegral {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, ∃ z : ℤ, f i = (z : ℂ)) : ∃ z : ℤ, ∑ i ∈ s, f i = (z : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a, ha⟩ := hf i (Finset.mem_insert_self i s)
    obtain ⟨b, hb⟩ := ih (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
    exact ⟨a + b, by simp [Finset.sum_insert hi, ha, hb]⟩

/-- Explicit finite sums of natural-valued complex coefficients remain natural-valued. -/
private theorem finiteComplexSumNatural {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, ∃ a : ℕ, f i = (a : ℂ)) : ∃ a : ℕ, ∑ i ∈ s, f i = (a : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a, ha⟩ := hf i (Finset.mem_insert_self i s)
    obtain ⟨b, hb⟩ := ih (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
    exact ⟨a + b, by simp [Finset.sum_insert hi, ha, hb]⟩

/-- ALL-index integrality transports through an explicitly integer-valued matrix. -/
theorem matrixCoefficients_all_integral {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (c : ι → ℤ → ℂ) (hA : ∀ j i, ∃ z : ℤ, A j i = (z : ℂ))
    (hc : ∀ i n, ∃ z : ℤ, c i n = (z : ℂ)) :
    ∀ j n, ∃ z : ℤ, matrixCoefficients A c j n = (z : ℂ) := by
  intro j n
  apply finiteComplexSumIntegral Finset.univ
  intro i _
  obtain ⟨a, ha⟩ := hA j i
  obtain ⟨b, hb⟩ := hc i n
  exact ⟨a * b, by simp [ha, hb]⟩

/-- ALL-index natural coefficients transport through an explicitly natural-valued matrix. -/
theorem matrixCoefficients_all_natural {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (c : ι → ℤ → ℂ) (hA : ∀ j i, ∃ a : ℕ, A j i = (a : ℂ))
    (hc : ∀ i n, ∃ a : ℕ, c i n = (a : ℂ)) :
    ∀ j n, ∃ a : ℕ, matrixCoefficients A c j n = (a : ℂ) := by
  intro j n
  apply finiteComplexSumNatural Finset.univ
  intro i _
  obtain ⟨a, ha⟩ := hA j i
  obtain ⟨b, hb⟩ := hc i n
  exact ⟨a * b, by simp [ha, hb]⟩

/-- Integer-valued A and its left inverse make ALL-index integrality equivalent in both
directions. -/
theorem matrixCoefficients_all_integral_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) (hBA : B * A = 1)
    (hA : ∀ j i, ∃ z : ℤ, A j i = (z : ℂ))
    (hB : ∀ i j, ∃ z : ℤ, B i j = (z : ℂ)) (c : ι → ℤ → ℂ) :
    (∀ j n, ∃ z : ℤ, matrixCoefficients A c j n = (z : ℂ)) ↔
      ∀ i n, ∃ z : ℤ, c i n = (z : ℂ) := by
  constructor
  · intro hc
    simpa only [matrixCoefficients_left_inverse A B hBA] using
      matrixCoefficients_all_integral B (matrixCoefficients A c) hB hc
  · exact matrixCoefficients_all_integral A c hA

/-- A real nonnegative matrix preserves real nonnegative coefficients at EVERY integer index. -/
theorem matrixCoefficients_all_nonnegative {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (c : ι → ℤ → ℂ) (hA : ∀ j i, 0 ≤ (A j i).re ∧ (A j i).im = 0)
    (hc : ∀ i n, 0 ≤ (c i n).re ∧ (c i n).im = 0) :
    ∀ j n, 0 ≤ (matrixCoefficients A c j n).re ∧ (matrixCoefficients A c j n).im = 0 := by
  intro j n
  constructor
  · simp only [matrixCoefficients, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re]
    apply Finset.sum_nonneg
    intro i _
    simpa only [(hA j i).2, zero_mul, sub_zero] using mul_nonneg (hA j i).1 (hc i n).1
  · simp [matrixCoefficients, Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im,
      fun i ↦ (hA j i).2,
      fun i ↦ (hc i n).2]

/-- A supplied left inverse also recovers the SAME original actual function, pointwise. -/
theorem matrix_actual_function_left_inverse {X ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) (hBA : B * A = 1)
    (F : X → ι → ℂ) :
    (fun x i ↦ ∑ j, B i j * (∑ k, A j k * F x k)) = F := by
  funext x i
  change (B *ᵥ (A *ᵥ F x)) i = F x i
  rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]

/-- Integer translation is a genuine bijection of the entire Laurent index carrier. -/
def integerTranslate (q : ℤ) : ℤ ≃ ℤ where
  toFun n := n + q
  invFun n := n - q
  left_inv n := by dsimp; omega
  right_inv n := by dsimp; omega

/-- Reordered components with exactly transported integer coefficient indices. -/
def liftedCoefficients {ι κ : Type*} (e : κ ≃ ι) (q : κ → ℤ)
    (c : ι → ℤ → ℂ) : κ → ℤ → ℂ := fun j n ↦ c (e j) (n + q j)

/-- An exponent shift and its coefficient-index shift leave every actual exponent unchanged. -/
theorem lifted_exponent_identity (alpha : ℂ) (q n : ℤ) :
    (alpha + (q : ℂ)) + (n : ℂ) = alpha + ((n + q : ℤ) : ℂ) := by
  push_cast
  ring

/-- Exact lift and component transport preserves the entire sum, without dropping any index. -/
def liftExpansion {X ι κ : Type*} {F : X → ι → ℂ}
    {wave : ℂ → X → ℂ} (s : FixedVectorExpansion F wave) (e : κ ≃ ι) (q : κ → ℤ) :
    FixedVectorExpansion (fun x j ↦ F x (e j)) wave where
  exponent j := s.exponent (e j) + (q j : ℂ)
  coeff := liftedCoefficients e q s.coeff
  fullSum := by
    intro x j
    have hf := (integerTranslate (q j)).hasSum_iff.mpr (s.fullSum x (e j))
    have he : (fun n : ℤ ↦ liftedCoefficients e q s.coeff j n *
        wave ((s.exponent (e j) + (q j : ℂ)) + (n : ℂ)) x) =
        (fun n : ℤ ↦ s.coeff (e j) n * wave (s.exponent (e j) + (n : ℂ)) x) ∘
          integerTranslate (q j) := by
      funext n
      simp only [liftedCoefficients, Function.comp_apply, integerTranslate,
        Equiv.coe_fn_mk, lifted_exponent_identity]
    rw [he]
    exact hf

/-- The transported dictionary is literally the original dictionary at the translated index. -/
theorem liftExpansion_coeff {X ι κ : Type*} {F : X → ι → ℂ}
    {wave : ℂ → X → ℂ} (s : FixedVectorExpansion F wave) (e : κ ≃ ι) (q : κ → ℤ)
    (j : κ) (n : ℤ) : (liftExpansion s e q).coeff j n = s.coeff (e j) (n + q j) := rfl

/-- Full natural-coefficient witnesses are preserved in BOTH directions. -/
theorem lifted_all_natural_iff {ι κ : Type*} (e : κ ≃ ι) (q : κ → ℤ)
    (c : ι → ℤ → ℂ) :
    (∀ j n, ∃ a : ℕ, liftedCoefficients e q c j n = (a : ℂ)) ↔
      ∀ i n, ∃ a : ℕ, c i n = (a : ℂ) := by
  constructor
  · intro h i n
    simpa [liftedCoefficients] using h (e.symm i) (n - q (e.symm i))
  · intro h j n
    exact h (e j) (n + q j)

/-- Full integral-coefficient witnesses are preserved in BOTH directions. -/
theorem lifted_all_integral_iff {ι κ : Type*} (e : κ ≃ ι) (q : κ → ℤ)
    (c : ι → ℤ → ℂ) :
    (∀ j n, ∃ z : ℤ, liftedCoefficients e q c j n = (z : ℂ)) ↔
      ∀ i n, ∃ z : ℤ, c i n = (z : ℂ) := by
  constructor
  · intro h i n
    simpa [liftedCoefficients] using h (e.symm i) (n - q (e.symm i))
  · intro h j n
    exact h (e j) (n + q j)

/-- The exact componentwise lower support bound changes by the integer lift, in BOTH directions. -/
theorem lifted_pole_bound_iff {ι κ : Type*} (e : κ ≃ ι) (q : κ → ℤ)
    (c : ι → ℤ → ℂ) (L : ι → ℤ) :
    (∀ j n, n < L (e j) - q j → liftedCoefficients e q c j n = 0) ↔
      ∀ i n, n < L i → c i n = 0 := by
  constructor
  · intro h i n hn
    have hx : n - q (e.symm i) < L (e (e.symm i)) - q (e.symm i) := by
      simpa only [Equiv.apply_symm_apply] using sub_lt_sub_right hn (q (e.symm i))
    simpa [liftedCoefficients] using h (e.symm i) (n - q (e.symm i)) hx
  · intro h j n hn
    exact h (e j) (n + q j) (by omega)

/-- Exact finite interval matching transports BOTH endpoints
without losing a boundary coefficient. -/
theorem lifted_finite_match_iff {ι κ : Type*} (e : κ ≃ ι) (q : κ → ℤ)
    (c d : ι → ℤ → ℂ) (L B : ι → ℤ) :
    (∀ j n, L (e j) - q j ≤ n → n ≤ B (e j) - q j →
      liftedCoefficients e q c j n = liftedCoefficients e q d j n) ↔
      ∀ i n, L i ≤ n → n ≤ B i → c i n = d i n := by
  constructor
  · intro h i n hl hb
    have hl' : L (e (e.symm i)) - q (e.symm i) ≤ n - q (e.symm i) := by
      simpa only [Equiv.apply_symm_apply] using sub_le_sub_right hl (q (e.symm i))
    have hb' : n - q (e.symm i) ≤ B (e (e.symm i)) - q (e.symm i) := by
      simpa only [Equiv.apply_symm_apply] using sub_le_sub_right hb (q (e.symm i))
    simpa [liftedCoefficients] using h (e.symm i) (n - q (e.symm i)) hl' hb'
  · intro h j n hl hb
    exact h (e j) (n + q j) (by omega) (by omega)

end TauCeti
