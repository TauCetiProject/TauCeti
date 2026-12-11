/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.RingTheory.Trace.Basic

/-!
# Replacing pairs of frame vectors by their sums

A family `v` in an extension `E` of `K` is a tight frame, in embedding coordinates, when the
frame operator `Aᴴ A` of its embeddings matrix `A` (`Algebra.embeddingsMatrix K ℂ v`) is a scalar.
Replacing each pair `(u i, w i)` of members of a frame by the single vector `u i + w i` changes
the frame operator by the cross term `Aᴴ_u A_w + Aᴴ_w A_u`. When that cross term is a scalar `c`,
the new family is again a tight frame, of length increased by `c`
(`Algebra.conjTranspose_mul_self_embeddingsMatrix_sumElim_add`).

For the powers of a root of unity `ζ` that generates a power basis of `E` over `K`, paired with the
basis of `E` dual to those powers under the trace, scaled by `a ∈ K`, the cross term is the scalar
`a + conj a` (read in `ℂ`). This rests on the duality of embeddings for a basis and its trace dual,
`∑ i, σ (b i) * τ (b.traceDual i) = δ_{στ}`
(`Module.Basis.sum_apply_mul_apply_traceDual`). So pairing the inverse powers of `ζ` with the
scaled trace-dual vectors adds `a + conj a` to the length of a tight frame
(`PowerBasis.conjTranspose_mul_self_embeddingsMatrix_sumElim_inv_pow_add_traceDual`). With
`a = conj(β)^j` this is the step of the cyclotomic tight frames that adds `β^j + conj(β)^j` to the
length, the correction that makes the length prime to the order of `ζ`.

## Provenance

The pair replacement is `New.IsTightFrame.replace_pairs`, and its use with the scaled trace-dual
vectors is part of `New.Parameters.exists_isTightFrame_coprime`, in lsernau/grh-lean
(`72fead1`, `grh/src/New/Derivatives/Vacuum/ShortVectors.lean`; Apache 2.0, Copyright 2026
Anthropic, PBC).
-/

public section

open Matrix
open scoped ComplexConjugate

namespace Module.Basis

variable {K E ι : Type*} [Field K] [Field E] [Algebra K E] [Algebra K ℂ]
  [FiniteDimensional K E] [Algebra.IsSeparable K E] [Fintype ι] [DecidableEq ι]

open Classical in
/-- **Duality of embeddings** for a basis `b` of a finite separable extension and its trace dual:
`∑ i, σ (b i) * τ (b.traceDual i)` is `1` when `σ = τ` and `0` otherwise. -/
theorem sum_apply_mul_apply_traceDual (b : Basis ι K E) (σ τ : E →ₐ[K] ℂ) :
    ∑ i, σ (b i) * τ (b.traceDual i) = if σ = τ then 1 else 0 := by
  classical
  have hcard : Fintype.card ι = Fintype.card (E →ₐ[K] ℂ) := by
    rw [AlgHom.card, Module.finrank_eq_card_basis b]
  -- `M Nᵀ` is the trace matrix of `b` against its dual, which is the identity.
  have hMN : Algebra.embeddingsMatrix K ℂ b * (Algebra.embeddingsMatrix K ℂ b.traceDual)ᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [transpose_apply, Algebra.embeddingsMatrix_apply, ← map_mul,
      ← trace_eq_sum_embeddings, Basis.trace_mul_traceDual]
    split_ifs <;> simp
  have h := congrFun (congrFun
    ((mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).1 hMN) τ) σ
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simpa [mul_comm, eq_comm] using h

end Module.Basis

namespace Algebra

variable {K E ι κ : Type*} [CommRing K] [CommRing E] [Algebra K E] [Algebra K ℂ]

/-- The embeddings matrix of a sum of two families is the sum of their embeddings matrices. -/
theorem embeddingsMatrix_add (u w : ι → E) :
    embeddingsMatrix K ℂ (u + w) = embeddingsMatrix K ℂ u + embeddingsMatrix K ℂ w := by
  ext i σ
  simp

/-- The embeddings matrix of a family indexed by a sum stacks the two embeddings matrices. -/
theorem embeddingsMatrix_sumElim (u : ι → E) (v : κ → E) :
    embeddingsMatrix K ℂ (Sum.elim u v) =
      fromRows (embeddingsMatrix K ℂ u) (embeddingsMatrix K ℂ v) := by
  ext (i | i) σ <;> rfl

variable [Fintype ι] [Fintype κ]

open Classical in
/-- **Replacing pairs by their sums in a tight frame.** If the family made of the `u i`, the
`w i` and the `v k` has frame operator `M • 1`, and the cross term of `u` and `w` is `c • 1`, then
the family made of the sums `u i + w i` and the `v k` has frame operator `(M + c) • 1`. -/
theorem conjTranspose_mul_self_embeddingsMatrix_sumElim_add (u w : ι → E) (v : κ → E)
    {M c : ℂ}
    (hframe : (embeddingsMatrix K ℂ (Sum.elim (Sum.elim u w) v))ᴴ *
        embeddingsMatrix K ℂ (Sum.elim (Sum.elim u w) v) = M • 1)
    (hcross : (embeddingsMatrix K ℂ u)ᴴ * embeddingsMatrix K ℂ w +
        (embeddingsMatrix K ℂ w)ᴴ * embeddingsMatrix K ℂ u = c • 1) :
    (embeddingsMatrix K ℂ (Sum.elim (u + w) v))ᴴ *
        embeddingsMatrix K ℂ (Sum.elim (u + w) v) = (M + c) • 1 := by
  simp only [embeddingsMatrix_sumElim, embeddingsMatrix_add,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
    conjTranspose_add] at hframe ⊢
  rw [add_smul, ← hframe, ← hcross, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  abel

end Algebra

namespace PowerBasis

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra K ℂ]
  [FiniteDimensional K E] [Algebra.IsSeparable K E]

open Classical in
/-- The cross term of the inverse powers of a root of unity `ζ` generating a power basis with the
basis dual to the powers under the trace, scaled by `a ∈ K`, is the scalar `a + conj a`. -/
theorem cross_embeddingsMatrix_inv_pow_traceDual (pb : PowerBasis K E)
    {n : ℕ} (hn : n ≠ 0) (hζ : pb.gen ^ n = 1) (a : K) :
    (Algebra.embeddingsMatrix K ℂ fun i : Fin pb.dim ↦ pb.gen⁻¹ ^ (i : ℕ))ᴴ *
        Algebra.embeddingsMatrix K ℂ (fun i ↦ algebraMap K E a * pb.basis.traceDual i) +
      (Algebra.embeddingsMatrix K ℂ fun i ↦ algebraMap K E a * pb.basis.traceDual i)ᴴ *
        Algebra.embeddingsMatrix K ℂ (fun i : Fin pb.dim ↦ pb.gen⁻¹ ^ (i : ℕ)) =
      (algebraMap K ℂ a + conj (algebraMap K ℂ a)) • 1 := by
  classical
  set a' := algebraMap K ℂ a
  -- The conjugate of an embedded inverse power of `ζ` is the embedded power.
  have hconj (σ : E →ₐ[K] ℂ) (i : ℕ) : conj (σ (pb.gen⁻¹ ^ i)) = σ (pb.gen ^ i) := by
    have hnorm : ‖σ pb.gen‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ, map_one]) hn
    rw [map_pow, map_inv₀, map_pow, map_pow, map_inv₀, ← Complex.inv_eq_conj hnorm, inv_inv]
  have hX : (Algebra.embeddingsMatrix K ℂ fun i : Fin pb.dim ↦ pb.gen⁻¹ ^ (i : ℕ))ᴴ *
      Algebra.embeddingsMatrix K ℂ (fun i ↦ algebraMap K E a * pb.basis.traceDual i) =
      a' • 1 := by
    ext σ τ
    have h := pb.basis.sum_apply_mul_apply_traceDual σ τ
    simp only [coe_basis] at h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Algebra.embeddingsMatrix_apply,
      RCLike.star_def, hconj, map_mul, AlgHom.commutes, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_left_comm _ a', ← Finset.mul_sum, h, a']
  have hY := congrArg conjTranspose hX
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul, conjTranspose_one]
    at hY
  rw [hX, hY, add_smul, RCLike.star_def]

open Classical in
/-- **Pairing the inverse powers with the scaled trace-dual vectors.** If the inverse powers
`ζ⁻ⁱ` (`i < dim`), the vectors `a · dᵢ` (`dᵢ` the basis dual to the powers of `ζ` under the trace)
and a family `v` together form a tight frame of length `M`, then the sums `ζ⁻ⁱ + a · dᵢ` and `v`
form a tight frame of length `M + a + conj a`. -/
theorem conjTranspose_mul_self_embeddingsMatrix_sumElim_inv_pow_add_traceDual {κ : Type*}
    [Fintype κ] (pb : PowerBasis K E) {n : ℕ} (hn : n ≠ 0) (hζ : pb.gen ^ n = 1) (a : K)
    (v : κ → E) {M : ℂ}
    (hframe : (Algebra.embeddingsMatrix K ℂ (Sum.elim (Sum.elim
          (fun i : Fin pb.dim ↦ pb.gen⁻¹ ^ (i : ℕ))
          (fun i ↦ algebraMap K E a * pb.basis.traceDual i)) v))ᴴ *
        Algebra.embeddingsMatrix K ℂ (Sum.elim (Sum.elim
          (fun i : Fin pb.dim ↦ pb.gen⁻¹ ^ (i : ℕ))
          (fun i ↦ algebraMap K E a * pb.basis.traceDual i)) v) = M • 1) :
    (Algebra.embeddingsMatrix K ℂ (Sum.elim
          (fun i : Fin pb.dim ↦ pb.gen⁻¹ ^ (i : ℕ) + algebraMap K E a * pb.basis.traceDual i) v))ᴴ *
        Algebra.embeddingsMatrix K ℂ (Sum.elim
          (fun i : Fin pb.dim ↦ pb.gen⁻¹ ^ (i : ℕ) + algebraMap K E a * pb.basis.traceDual i) v) =
      (M + (algebraMap K ℂ a + conj (algebraMap K ℂ a))) • 1 :=
  Algebra.conjTranspose_mul_self_embeddingsMatrix_sumElim_add _ _ v hframe
    (pb.cross_embeddingsMatrix_inv_pow_traceDual hn hζ a)

end PowerBasis
