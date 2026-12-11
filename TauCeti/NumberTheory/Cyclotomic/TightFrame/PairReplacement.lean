/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.NumberTheory.Cyclotomic.TightFrame.Basic
public import TauCeti.RingTheory.Trace.EmbeddingsMatrix

/-!
# Pairing inverse powers of a root of unity with trace-dual vectors

Let `ζ` be a root of unity generating a power basis of a finite separable extension `E` of `K`,
and `dᵢ` the basis of `E` dual to the powers `ζⁱ` under the trace. Read through the complex
embeddings, the inverse powers `ζ⁻ⁱ` and the scaled dual vectors `a · dᵢ` (`a ∈ K`) are paired by
the scalar `a`: the matrix `Xᴴ Y` of the embeddings matrices `X` of the `ζ⁻ⁱ` and `Y` of the
`a · dᵢ` is `a • 1` (`PowerBasis.conjTranspose_embeddingsMatrix_inv_pow_mul_traceDual`). This
rests on the duality of embeddings `∑ i, σ (ζⁱ) * τ (dᵢ) = δ_{στ}`
(`Module.Basis.sum_apply_mul_apply_traceDual`) and on `conj (σ (ζ⁻ⁱ)) = σ (ζⁱ)`.

So the cross term `Xᴴ Y + Yᴴ X` is `(a + conj a) • 1`
(`PowerBasis.conjTranspose_embeddingsMatrix_inv_pow_mul_traceDual_add`), and replacing the pairs
`(ζ⁻ⁱ, a · dᵢ)` of a tight frame by their sums adds `a + conj a` to its length
(`Matrix.conjTranspose_mul_self_fromRows_add`, with `Algebra.embeddingsMatrix_sumElim` and
`Algebra.embeddingsMatrix_add`). With `a = conj(β)^j` this is the step of the cyclotomic tight
frames that adds `β^j + conj(β)^j` to the length.

The pairing uses the first `[E : K]` inverse powers. The orbit frame of
`PowerBasis.conjTranspose_mul_self_embeddingsMatrix_inv_pow_sumElim_galois_orbit_pow` lists the
inverse powers over all residues modulo the order of `ζ`, so applying the replacement to it first
splits off those of index less than `[E : K]`.

## Provenance

The pair replacement is `New.IsTightFrame.replace_pairs`, and its use with the scaled trace-dual
vectors is part of `New.Parameters.exists_isTightFrame_coprime`, in lsernau/grh-lean
(`72fead1`, `grh/src/New/Derivatives/Vacuum/ShortVectors.lean`; Apache 2.0, Copyright 2026
Anthropic, PBC).
-/

public section

open Matrix
open scoped ComplexConjugate

namespace PowerBasis

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra K ℂ]
  [FiniteDimensional K E] [Algebra.IsSeparable K E]

open Classical in
/-- For a root of unity `ζ` generating a power basis, the embeddings matrices `X` of the inverse
powers `ζ⁻ⁱ` (`i < [E : K]`) and `Y` of the trace-dual vectors scaled by `a ∈ K` satisfy
`Xᴴ Y = a • 1`. -/
theorem conjTranspose_embeddingsMatrix_inv_pow_mul_traceDual (pb : PowerBasis K E) {n : ℕ}
    (hn : n ≠ 0) (hζ : pb.gen ^ n = 1) (a : K) :
    (Algebra.embeddingsMatrix K ℂ fun i : Fin pb.dim ↦ pb.gen⁻¹ ^ (i : ℕ))ᴴ *
        Algebra.embeddingsMatrix K ℂ (fun i ↦ algebraMap K E a * pb.basis.traceDual i) =
      algebraMap K ℂ a • 1 := by
  ext σ τ
  have h := pb.basis.sum_apply_mul_apply_traceDual σ τ
  simp only [coe_basis] at h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Algebra.embeddingsMatrix_apply,
    RCLike.star_def, pb.apply_gen_inv_pow_eq_conj hn hζ, Complex.conj_conj, map_mul,
    AlgHom.commutes, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_left_comm _ (algebraMap K ℂ a), ← Finset.mul_sum, h]

open Classical in
/-- The cross term of the inverse powers of `ζ` with the scaled trace-dual vectors is the scalar
`a + conj a`: `Xᴴ Y + Yᴴ X = (a + conj a) • 1`. -/
theorem conjTranspose_embeddingsMatrix_inv_pow_mul_traceDual_add (pb : PowerBasis K E) {n : ℕ}
    (hn : n ≠ 0) (hζ : pb.gen ^ n = 1) (a : K) :
    (Algebra.embeddingsMatrix K ℂ fun i : Fin pb.dim ↦ pb.gen⁻¹ ^ (i : ℕ))ᴴ *
        Algebra.embeddingsMatrix K ℂ (fun i ↦ algebraMap K E a * pb.basis.traceDual i) +
      (Algebra.embeddingsMatrix K ℂ fun i ↦ algebraMap K E a * pb.basis.traceDual i)ᴴ *
        Algebra.embeddingsMatrix K ℂ (fun i : Fin pb.dim ↦ pb.gen⁻¹ ^ (i : ℕ)) =
      (algebraMap K ℂ a + conj (algebraMap K ℂ a)) • 1 := by
  have hX := pb.conjTranspose_embeddingsMatrix_inv_pow_mul_traceDual hn hζ a
  have hY := congrArg conjTranspose hX
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul, conjTranspose_one]
    at hY
  rw [hX, hY, add_smul, RCLike.star_def]

end PowerBasis
