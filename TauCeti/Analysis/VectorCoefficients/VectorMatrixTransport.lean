/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import TauCeti.Analysis.VectorCoefficients.VectorLiftTransport
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
/-!
# Exact finite matrix action on a fixed full vector expansion

A nonzero matrix entry must join compatible exponent lifts. The resulting full
sum is of the SAME matrix-transformed actual function. Integer and natural matrix
hypotheses are explicit and distinct; arbitrary complex gauges need not preserve
integrality or positivity. Prepared by jcguu95@gmail.com, aided by Muse Spark and Codex.
-/
@[expose] public section
open scoped BigOperators Matrix
namespace TauCeti.VectorCoefficients

/-- Full coefficient matrix action at every integer index. -/
def matrixCoefficients {ι κ X : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (c : ι → X → ℂ) : κ → X → ℂ := fun j n ↦ (A *ᵥ fun i ↦ c i n) j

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
  apply congrArg (fun v ↦ (A *ᵥ v) j)
  funext i
  exact he i n hn

/-- One lower support bound for all original components is preserved by every finite matrix. -/
theorem matrixCoefficients_below {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (c : ι → ℤ → ℂ) (L : ℤ) (hl : ∀ i n, n < L → c i n = 0) :
    ∀ j n, n < L → matrixCoefficients A c j n = 0 := by
  intro j n hn
  have h : (fun i ↦ c i n) = 0 := funext (fun i ↦ hl i n hn)
  simp only [matrixCoefficients, h, Matrix.mulVec_zero, Pi.zero_apply]

/-- An explicitly supplied left inverse recovers EVERY original coefficient. -/
theorem matrixCoefficients_left_inverse {ι κ X : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) (hBA : B * A = 1)
    (c : ι → X → ℂ) : matrixCoefficients B (matrixCoefficients A c) = c := by
  funext i n
  simp only [matrixCoefficients]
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

/-- ALL-index membership in any complex nonunital subsemiring is preserved by its matrix entries. -/
theorem matrixCoefficients_all_mem {ι κ : Type*} [Fintype ι] (S : NonUnitalSubsemiring ℂ)
    (A : Matrix κ ι ℂ) (c : ι → ℤ → ℂ)
    (hA : ∀ j i, A j i ∈ S) (hc : ∀ i n, c i n ∈ S) :
    ∀ j n, matrixCoefficients A c j n ∈ S := by
  intro j n
  exact S.sum_mem (fun i _ ↦ S.mul_mem (hA j i) (hc i n))

/-- ALL-index witnesses in any semiring map range specialize the common closure theorem. -/
theorem matrixCoefficients_all_range {ι κ R : Type*} [Fintype ι] [Semiring R]
    (f : R →+* ℂ) (A : Matrix κ ι ℂ) (c : ι → ℤ → ℂ)
    (hA : ∀ j i, ∃ z : R, A j i = f z) (hc : ∀ i n, ∃ z : R, c i n = f z) :
    ∀ j n, ∃ z : R, matrixCoefficients A c j n = f z := by
  have h := matrixCoefficients_all_mem f.srange A c
    (fun j i ↦ (hA j i).imp fun _ hz ↦ hz.symm)
    (fun i n ↦ (hc i n).imp fun _ hz ↦ hz.symm)
  exact fun j n ↦ (h j n).imp fun _ hz ↦ hz.symm

/-- ALL-index integrality specializes subsemiring closure for the integer cast range. -/
theorem matrixCoefficients_all_integral {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (c : ι → ℤ → ℂ) (hA : ∀ j i, ∃ z : ℤ, A j i = (z : ℂ))
    (hc : ∀ i n, ∃ z : ℤ, c i n = (z : ℂ)) :
    ∀ j n, ∃ z : ℤ, matrixCoefficients A c j n = (z : ℂ) :=
  matrixCoefficients_all_range (Int.castRingHom ℂ) A c hA hc

/-- ALL-index natural coefficients specialize subsemiring closure for the natural cast range. -/
theorem matrixCoefficients_all_natural {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (c : ι → ℤ → ℂ) (hA : ∀ j i, ∃ a : ℕ, A j i = (a : ℂ))
    (hc : ∀ i n, ∃ a : ℕ, c i n = (a : ℂ)) :
    ∀ j n, ∃ a : ℕ, matrixCoefficients A c j n = (a : ℂ) :=
  matrixCoefficients_all_range (Nat.castRingHom ℂ) A c hA hc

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
      fun i ↦ (hA j i).2, fun i ↦ (hc i n).2]

/-- A supplied left inverse also recovers the SAME original actual function, pointwise. -/
theorem matrix_actual_function_left_inverse {X ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) (hBA : B * A = 1)
    (F : X → ι → ℂ) :
    (fun x i ↦ ∑ j, B i j * (∑ k, A j k * F x k)) = F := by
  funext x i
  exact congrFun (congrFun (matrixCoefficients_left_inverse A B hBA
    (fun k y ↦ F y k)) i) x

end TauCeti.VectorCoefficients
