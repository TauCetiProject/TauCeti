/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.Analysis.Polynomial.L1Norm
import Mathlib.Algebra.Field.GeomSum
import TauCeti.RingTheory.Polynomial.Cyclotomic.TraceDualBounds

/-!
# Tight frames from powers of a root of unity

The powers of a cyclotomic generator, read through the complex embeddings over a fixed
base field, form a tight frame. The inverse powers have the same coordinate orthogonality.
Repeating the powers repeats the frame bound. In particular,
repeating them `n` times and dividing by `n` gives a resolution of the identity. This is the
normalization used to pull back the Hermitian forms of theta functions along the frame.

`TauCeti.cyclotomic_corrected_frame_length_le` bounds the squared-coefficient sum with
its real-part correction using the pointwise estimate for scaled trace-dual coefficients.

The cyclotomic frame is the one in `New.Parameters.isTightFrame_pow` of lsernau/grh-lean
(`grh/src/New/Derivatives/Vacuum/TightFrames.lean`). The length estimate follows
`New.Data.le_b_of_eq_dualResolutionFactor` (`grh/src/New/Derivatives/Vacuum/ShortVectors.lean`).
Both references are to revision `72fead1`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

open Matrix
open scoped ComplexConjugate

public section

namespace PowerBasis

variable {K E : Type*} [CommRing K] [Algebra K ℂ] {n : ℕ}

open Classical in
/-- If a power basis generator is an `n`-th root of unity, its first `n` powers
satisfy coordinate orthogonality under the complex embeddings. -/
theorem sum_conj_mul_apply_gen_pow [CommRing E] [Algebra K E] (pb : PowerBasis K E)
    (hζ : pb.gen ^ n = 1) (σ τ : E →ₐ[K] ℂ) :
    ∑ i : Fin n, conj (σ (pb.gen ^ (i : ℕ))) * τ (pb.gen ^ (i : ℕ)) =
      if σ = τ then (n : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst n
    split_ifs <;> simp
  have hσ : (σ pb.gen) ^ n = 1 := by rw [← map_pow, hζ, map_one]
  have hσ₀ : σ pb.gen ≠ 0 := by
    intro h
    simp [h, zero_pow hn] at hσ
  have hc : conj (σ pb.gen) = (σ pb.gen)⁻¹ :=
    (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hσ hn)).symm
  simp only [map_pow, ← mul_pow, hc]
  by_cases h : σ = τ
  · subst τ
    simp [hσ₀]
  · have hratio : (σ pb.gen)⁻¹ * τ pb.gen ≠ 1 := by
      intro he
      apply h (pb.algHom_ext ?_)
      calc
        σ pb.gen = σ pb.gen * ((σ pb.gen)⁻¹ * τ pb.gen) := by rw [he, mul_one]
        _ = τ pb.gen := by rw [← mul_assoc, mul_inv_cancel₀ hσ₀, one_mul]
    rw [ite_eq_right h, Fin.sum_univ_eq_sum_range, geom_sum_eq hratio, mul_pow,
      inv_pow, hσ, ← map_pow, hζ, map_one]
    simp

/-- For a root of unity `ζ` generating a power basis, each complex embedding sends `ζ⁻ⁱ` to the
complex conjugate of the image of `ζⁱ`. -/
theorem apply_gen_inv_pow_eq_conj [Field E] [Algebra K E] (pb : PowerBasis K E) (hn : n ≠ 0)
    (hζ : pb.gen ^ n = 1) (σ : E →ₐ[K] ℂ) (i : ℕ) :
    σ (pb.gen⁻¹ ^ i) = conj (σ (pb.gen ^ i)) := by
  have hσ : (σ pb.gen) ^ n = 1 := by rw [← map_pow, hζ, map_one]
  simp only [map_pow, map_inv₀, Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hσ hn)]

open Classical in
/-- The inverse powers of a root generating a power basis satisfy the same orthogonality
relation as its powers. -/
theorem sum_conj_mul_apply_gen_inv_pow [Field E] [Algebra K E] (pb : PowerBasis K E)
    (hζ : pb.gen ^ n = 1) (σ τ : E →ₐ[K] ℂ) :
    ∑ i : Fin n, conj (σ (pb.gen⁻¹ ^ (i : ℕ))) * τ (pb.gen⁻¹ ^ (i : ℕ)) =
      if σ = τ then (n : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst n
    simp
  simp only [pb.apply_gen_inv_pow_eq_conj hn hζ, Complex.conj_conj]
  rw [eq_comm (a := σ)]
  exact (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _).trans
    (pb.sum_conj_mul_apply_gen_pow hζ τ σ)

open Classical in
/-- The frame operator of the first `n` powers of an `n`-th root of unity generating a
power basis, each repeated `r` times, is `rn` times the identity. -/
theorem conjTranspose_mul_self_embeddingsMatrix_repeat_pow [CommRing E] [Algebra K E]
    (pb : PowerBasis K E) (hζ : pb.gen ^ n = 1) (r : ℕ) :
    let A := Algebra.embeddingsMatrix K ℂ (fun i : Fin r × Fin n ↦ pb.gen ^ (i.2 : ℕ))
    Aᴴ * A = (r * n : ℂ) • (1 : Matrix (E →ₐ[K] ℂ) (E →ₐ[K] ℂ) ℂ) := by
  dsimp only
  ext σ τ
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Algebra.embeddingsMatrix_apply,
    Complex.star_def, Fintype.sum_prod_type, pb.sum_conj_mul_apply_gen_pow hζ,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp [nsmul_eq_mul]

open Classical in
/-- Taking `n` copies of each power divided by `n` gives the identity frame operator. -/
theorem conjTranspose_mul_self_embeddingsMatrix_repeat_pow_div [Field E] [Algebra K E]
    (pb : PowerBasis K E) [NeZero n] (hζ : pb.gen ^ n = 1) :
    let A := Algebra.embeddingsMatrix K ℂ (fun i : Fin n × Fin n ↦ pb.gen ^ (i.2 : ℕ) / (n : E))
    Aᴴ * A = 1 := by
  let B := Algebra.embeddingsMatrix K ℂ (fun i : Fin n × Fin n ↦ pb.gen ^ (i.2 : ℕ))
  have hA : Algebra.embeddingsMatrix K ℂ (fun i : Fin n × Fin n ↦ pb.gen ^ (i.2 : ℕ) / (n : E))
      = (n : ℂ)⁻¹ • B := by
    ext i σ
    simp [B, div_eq_inv_mul]
  have hB : Bᴴ * B = (n * n : ℂ) • (1 : Matrix (E →ₐ[K] ℂ) (E →ₐ[K] ℂ) ℂ) :=
    pb.conjTranspose_mul_self_embeddingsMatrix_repeat_pow hζ n
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  dsimp only
  rw [hA, Matrix.conjTranspose_smul, star_inv₀, star_natCast, Matrix.smul_mul, Matrix.mul_smul, hB,
    smul_smul, smul_smul]
  have hc : (n : ℂ)⁻¹ * (n : ℂ)⁻¹ * ((n : ℂ) * n) = 1 := by field_simp
  rw [hc, one_smul]

end PowerBasis

namespace TauCeti

open Polynomial

/-- Bound the sum of squared norms of the scaled cyclotomic quotient coefficients divided by
the derivative evaluations, with the real-part correction `2 * a.re`. The family `z` lies on
the unit circle. This bounds the corrected frame length when `z` gives the embedding images of
the primitive root and `a` is the common trace-dual scaling, as in
`New.Data.le_b_of_eq_dualResolutionFactor`. -/
theorem cyclotomic_corrected_frame_length_le {ι : Type*} [Fintype ι] {n m : ℕ}
    (h : m.primeFactors ⊆ n.primeFactors) (z : ι → ℂ) (hz : ∀ t, ‖z t‖ = 1) (a : ℂ) :
    (n * m : ℕ) * (1 + ∑ t, ∑ i : Fin (n * m).totient,
      ‖a * (cyclotomic (n * m) ℂ /ₘ (X - C (z t))).coeff i /
        (cyclotomic (n * m) ℂ).derivative.eval (z t)‖ ^ 2) + 2 * a.re ≤
      (n * m : ℕ) * (1 + (n * m).totient * ∑ t,
        (‖a‖ * (cyclotomic n ℂ).l1Norm / (m * ‖(cyclotomic n ℂ).derivative.eval (z t ^ m)‖)) ^ 2) +
      2 * ‖a‖ := by
  have hs :
      (∑ t, ∑ i : Fin (n * m).totient,
        ‖a * (cyclotomic (n * m) ℂ /ₘ (X - C (z t))).coeff i /
          (cyclotomic (n * m) ℂ).derivative.eval (z t)‖ ^ 2) ≤
      (n * m).totient * ∑ t,
        (‖a‖ * (cyclotomic n ℂ).l1Norm /
          (m * ‖(cyclotomic n ℂ).derivative.eval (z t ^ m)‖)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_card_nsmul Finset.univ _ _ fun (i : Fin (n * m).totient) _ ↦
        pow_le_pow_left₀ (norm_nonneg _)
          (norm_mul_coeff_cyclotomic_mul_divByMonic_X_sub_C_div_eval_derivative_le h (hz t) a i) 2)
  gcongr
  exact Complex.re_le_norm a

end TauCeti
