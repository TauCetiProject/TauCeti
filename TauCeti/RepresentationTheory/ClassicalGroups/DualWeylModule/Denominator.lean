/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic

/-!
# Denominator bounds and jet-pairing identities from a cleared Gram inverse

Given a cleared right inverse `gramMatrix R N μ * F = c • 1` of the Gram matrix of a Weyl module
over a commutative ring `R`, multiplication by `c` clears denominators in both directions:

* Every semi-invariant `f ∈ dualWeylModule R N (fun s : Fin n ↦ μ.rowLen s)` satisfies
  `c • f = ∑ T, (gramMatrix R N μ *ᵥ ζ) T • bideterminant R μ hμ (ssytFilling T)` for an integral
  coordinate vector `ζ`.
* Every tensor `v : ColumnStrictFilling N μ → R` has an integral pullback `η` with
  `gramMatrix R N μ *ᵥ η = c • ((tensorEmbedding R N μ)ᵀ *ᵥ v)` (and similarly for multi-place
  Kronecker products `kroneckerPi`).
* When `F` is the jet-pairing matrix of the standard bideterminant basis, the Gram polynomial
  pairing recovers `c * ξ U` on basis elements and `c * (ξ ⬝ᵥ (gramMatrix R N μ *ᵥ η))` on pairs
  of Gram polynomials.

## Main results

* `TauCeti.DualWeylModule.gramMatrix_mul_map_eq_smul`: base change of an integral cleared Gram
  inverse `gramMatrix ℤ N μ * F = c • 1` to any commutative ring `R`.
* `TauCeti.DualWeylModule.exists_sum_gramMatrix_mulVec_smul_bideterminant_eq_smul`: every element
  `f` of the dual Weyl module has `c • f` in the image of the Gram polynomial map.
* `TauCeti.DualWeylModule.exists_gramMatrix_mulVec_eq_smul_transpose_tensorEmbedding_mulVec`:
  cleared-denominator pullback of any tensor `v` along `tensorEmbedding`.
* `TauCeti.DualWeylModule.exists_kroneckerPi_gramMatrix_mulVec_eq_smul`: multi-place Kronecker
  version over any finite family of places `Φ`.
* `TauCeti.DualWeylModule.jetPairing_sum_gramMatrix_mulVec_bideterminant`: pairing a Gram
  polynomial with a standard bideterminant recovers `c * ξ U`.
* `TauCeti.DualWeylModule.jetPairing_sum_gramMatrix_mulVec_self`: pairing two Gram polynomials
  recovers `c * (ξ ⬝ᵥ (gramMatrix R N μ *ᵥ η))`.

## Provenance

Adapted and generalized from `New.GL.exists_toPoly_eq_smul_of_weylGram_mul`,
`New.exists_weylGram_mulVec_eq_hookNumber_smul`, `New.fockPairing_toPoly_nablaBasis`, and
`New.fockPairing_toPoly_toPoly` in `src/Lib/GLn/SchurModule/GramMatrix.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to
an arbitrary commutative ring `R` and arbitrary cleared inverse `gramMatrix R N μ * F = c • 1`.
-/

public section

open Matrix MvPolynomial

namespace TauCeti

namespace DualWeylModule

variable {R : Type*} [CommRing R] {N n : ℕ} {μ : YoungDiagram}

/-- Base change of an integral cleared Gram inverse `gramMatrix ℤ N μ * F = c • 1` to any
commutative ring `R`. -/
theorem gramMatrix_mul_map_eq_smul [DecidableEq (BoundedSSYT N μ)] {c : ℤ}
    {F : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) ℤ}
    (hGF : gramMatrix ℤ N μ * F = c • 1) :
    gramMatrix R N μ * F.map (Int.castRingHom R) = (c : R) • 1 := by
  rw [← gramMatrix_map (Int.castRingHom R), ← Matrix.map_mul, hGF]
  ext T U
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, Int.coe_castRingHom,
    smul_eq_mul]
  split_ifs <;> simp

/-- **Dual Weyl module denominator bound.** Given a cleared inverse `gramMatrix R N μ * F = c • 1`,
every `f ∈ dualWeylModule R N (fun s : Fin n ↦ μ.rowLen s)` satisfies
`c • f = ∑ T, (gramMatrix R N μ *ᵥ ζ) T • bideterminant R μ hμ (ssytFilling T)` for some `ζ`. -/
theorem exists_sum_gramMatrix_mulVec_smul_bideterminant_eq_smul [DecidableEq (BoundedSSYT N μ)]
    {c : R} {F : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R}
    (hGF : gramMatrix R N μ * F = c • 1) (hμ : μ.colLen 0 ≤ n)
    {f : MvPolynomial (Fin N × Fin n) R}
    (hf : f ∈ dualWeylModule R N (fun s : Fin n ↦ μ.rowLen s)) :
    ∃ ζ : BoundedSSYT N μ → R,
      ∑ T : BoundedSSYT N μ,
          (gramMatrix R N μ *ᵥ ζ) T • bideterminant R μ hμ (ssytFilling T) = c • f := by
  rw [← span_bideterminant_ssytFilling_eq R N hμ, Submodule.mem_span_range_iff_exists_fun] at hf
  obtain ⟨d, rfl⟩ := hf
  refine ⟨F *ᵥ d, ?_⟩
  rw [mulVec_mulVec, hGF, smul_mulVec, one_mulVec, Finset.smul_sum]
  exact Finset.sum_congr rfl fun T _ ↦ smul_assoc c (d T) _

/-- **Tensor projection denominator bound.** Given a cleared inverse `gramMatrix R N μ * F = c • 1`,
every tensor `v : ColumnStrictFilling N μ → R` has a pullback `η` with
`gramMatrix R N μ *ᵥ η = c • ((tensorEmbedding R N μ)ᵀ *ᵥ v)`. -/
theorem exists_gramMatrix_mulVec_eq_smul_transpose_tensorEmbedding_mulVec
    [DecidableEq (BoundedSSYT N μ)] {c : R} {F : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R}
    (hGF : gramMatrix R N μ * F = c • 1) (v : ColumnStrictFilling N μ → R) :
    ∃ η : BoundedSSYT N μ → R,
      gramMatrix R N μ *ᵥ η = c • ((tensorEmbedding R N μ)ᵀ *ᵥ v) := by
  refine ⟨F *ᵥ ((tensorEmbedding R N μ)ᵀ *ᵥ v), ?_⟩
  rw [mulVec_mulVec, hGF, smul_mulVec, one_mulVec]

/-- **Multi-place tensor projection denominator bound.** Over a finite family of places `Φ`, if
`gramMatrix R (N τ) (μ τ) * F τ = c τ • 1` at each `τ`, then every tensor `v` has a pullback `η`
with `kroneckerPi G *ᵥ η = (∏ τ, c τ) • ((kroneckerPi ι)ᵀ *ᵥ v)`. -/
theorem exists_kroneckerPi_gramMatrix_mulVec_eq_smul {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {N : Φ → ℕ} {μ : Φ → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
    {c : Φ → R} {F : ∀ τ, Matrix (BoundedSSYT (N τ) (μ τ)) (BoundedSSYT (N τ) (μ τ)) R}
    (hGF : ∀ τ, gramMatrix R (N τ) (μ τ) * F τ = c τ • 1)
    (v : (∀ τ, ColumnStrictFilling (N τ) (μ τ)) → R) :
    ∃ η : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R,
      kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) *ᵥ η =
        (∏ τ, c τ) • ((kroneckerPi fun τ ↦ tensorEmbedding R (N τ) (μ τ))ᵀ *ᵥ v) := by
  have hprod : kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) * kroneckerPi F =
      (∏ τ, c τ) • 1 := by
    rw [← kroneckerPi_mul]
    ext T U
    rw [kroneckerPi_apply, Matrix.smul_apply, smul_eq_mul, ← kroneckerPi_one, kroneckerPi_apply,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun τ _ ↦ by rw [hGF τ, Matrix.smul_apply, smul_eq_mul]
  refine ⟨kroneckerPi F *ᵥ ((kroneckerPi fun τ ↦ tensorEmbedding R (N τ) (μ τ))ᵀ *ᵥ v), ?_⟩
  rw [mulVec_mulVec, hprod, smul_mulVec, one_mulVec]

/-- **Jet pairing of a Gram polynomial with a standard bideterminant.** If the jet-pairing matrix
`F T U = jetPairing b_T b_U` satisfies `gramMatrix R N μ * F = c • 1`, then pairing
`∑ T, (gramMatrix R N μ *ᵥ ξ) T • b_T` with `b_U` equals `c * ξ U`. -/
theorem jetPairing_sum_gramMatrix_mulVec_bideterminant [DecidableEq (BoundedSSYT N μ)]
    (hμ : μ.colLen 0 ≤ n) {c : R}
    (hGF : gramMatrix R N μ * Matrix.of (fun T U : BoundedSSYT N μ ↦
        jetPairing (bideterminant R μ hμ (ssytFilling T))
          (bideterminant R μ hμ (ssytFilling U))) = c • 1)
    (ξ : BoundedSSYT N μ → R) (U : BoundedSSYT N μ) :
    jetPairing (∑ T : BoundedSSYT N μ,
          (gramMatrix R N μ *ᵥ ξ) T • bideterminant R μ hμ (ssytFilling T))
        (bideterminant R μ hμ (ssytFilling U)) = c * ξ U := by
  let F : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R :=
    Matrix.of fun T V ↦
      jetPairing (bideterminant R μ hμ (ssytFilling T)) (bideterminant R μ hμ (ssytFilling V))
  have hsymm : (gramMatrix R N μ)ᵀ = gramMatrix R N μ := by
    rw [gramMatrix_def]
    exact (Matrix.isSymm_transpose_mul_self _).eq
  have hFT : (Fᵀ * gramMatrix R N μ) *ᵥ ξ = c • ξ := by
    have hmul : Fᵀ * gramMatrix R N μ = c • 1 := by
      have h := congrArg Matrix.transpose hGF
      simpa only [transpose_mul, hsymm, transpose_smul, transpose_one] using h
    rw [hmul, smul_mulVec, one_mulVec]
  calc jetPairing (∑ T, (gramMatrix R N μ *ᵥ ξ) T • bideterminant R μ hμ (ssytFilling T))
        (bideterminant R μ hμ (ssytFilling U))
      = ∑ T, Fᵀ U T * (gramMatrix R N μ *ᵥ ξ) T := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, F,
          transpose_apply, Matrix.of_apply]
        exact Finset.sum_congr rfl fun T _ ↦ mul_comm _ _
    _ = ((Fᵀ * gramMatrix R N μ) *ᵥ ξ) U := by rw [← mulVec_mulVec, mulVec, dotProduct]
    _ = c * ξ U := by rw [hFT, Pi.smul_apply, smul_eq_mul]

/-- **Jet pairing of two Gram polynomials.** Under `gramMatrix R N μ * F = c • 1` for the
jet-pairing matrix `F`, pairing the Gram polynomials of `ξ` and `η` equals
`c * (ξ ⬝ᵥ (gramMatrix R N μ *ᵥ η))`. -/
theorem jetPairing_sum_gramMatrix_mulVec_self [DecidableEq (BoundedSSYT N μ)]
    (hμ : μ.colLen 0 ≤ n) {c : R}
    (hGF : gramMatrix R N μ * Matrix.of (fun T U : BoundedSSYT N μ ↦
        jetPairing (bideterminant R μ hμ (ssytFilling T))
          (bideterminant R μ hμ (ssytFilling U))) = c • 1)
    (ξ η : BoundedSSYT N μ → R) :
    jetPairing (∑ T : BoundedSSYT N μ,
          (gramMatrix R N μ *ᵥ ξ) T • bideterminant R μ hμ (ssytFilling T))
        (∑ U : BoundedSSYT N μ,
          (gramMatrix R N μ *ᵥ η) U • bideterminant R μ hμ (ssytFilling U) :
            MvPolynomial (Fin N × Fin n) R) =
      c * (ξ ⬝ᵥ (gramMatrix R N μ *ᵥ η)) := by
  have hsum :
      ((∑ U : BoundedSSYT N μ,
          (gramMatrix R N μ *ᵥ η) U • bideterminant R μ hμ (ssytFilling U) :
            MvPolynomial (Fin N × Fin n) R) : MvPowerSeries (Fin N × Fin n) R) =
      ∑ U : BoundedSSYT N μ,
        (gramMatrix R N μ *ᵥ η) U •
          (bideterminant R μ hμ (ssytFilling U) : MvPowerSeries (Fin N × Fin n) R) := by
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [smul_eq_C_mul, map_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C,
      ← MvPowerSeries.smul_eq_C_mul]
  rw [hsum, map_sum]
  simp only [map_smul, jetPairing_sum_gramMatrix_mulVec_bideterminant hμ hGF, smul_eq_mul,
    dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun U _ ↦ by ring

end DualWeylModule

end TauCeti
