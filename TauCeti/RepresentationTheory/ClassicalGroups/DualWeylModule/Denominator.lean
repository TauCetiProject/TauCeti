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

* Every `f ∈ dualWeylModule R N (fun s : Fin n ↦ μ.rowLen s)` satisfies
  `c • f = ∑ T, (gramMatrix R N μ *ᵥ ζ) T • bideterminant R μ hμ (ssytFilling T)` for a
  coordinate vector `ζ : BoundedSSYT N μ → R`.
* Every target vector `w : BoundedSSYT N μ → R` has a pullback `η : BoundedSSYT N μ → R` with
  `gramMatrix R N μ *ᵥ η = c • w` (and similarly for multi-place Kronecker products `kroneckerPi`
  over a finite family `Φ`).
* When `F` is the jet-pairing matrix of the standard bideterminant basis, the Gram polynomial
  pairing recovers `c * ξ U` on basis elements and `c * (ξ ⬝ᵥ (gramMatrix R N μ *ᵥ η))` on pairs
  of Gram polynomials.

## Main results

* `TauCeti.DualWeylModule.mulVec_mulVec_eq_smul_of_mul_eq_smul`: generic cleared-inverse pullback
  `A *ᵥ (F *ᵥ w) = c • w` from `A * F = c • 1`.
* `TauCeti.DualWeylModule.gramMatrix_mul_map_eq_smul`: base change of an integral cleared Gram
  inverse `gramMatrix ℤ N μ * F = c • 1` to any commutative ring `R`.
* `TauCeti.DualWeylModule.exists_sum_gramMatrix_mulVec_smul_bideterminant_eq_smul`: every
  `f ∈ dualWeylModule R N (fun s : Fin n ↦ μ.rowLen s)` has `c • f` in the image of the Gram
  polynomial map.
* `TauCeti.DualWeylModule.exists_gramMatrix_mulVec_eq_smul`: cleared-denominator pullback of any
  vector `w : BoundedSSYT N μ → R`.
* `TauCeti.DualWeylModule.exists_kroneckerPi_gramMatrix_mulVec_eq_smul`: multi-place Kronecker
  version over any finite family of places `Φ`.
* `TauCeti.DualWeylModule.jetPairing_sum_gramMatrix_mulVec_bideterminant`: pairing a Gram
  polynomial with a standard bideterminant recovers `c * ξ U`.
* `TauCeti.DualWeylModule.jetPairing_sum_gramMatrix_mulVec_sum`: pairing two Gram polynomials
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

/-- Generic cleared-inverse pullback: if `A * F = c • 1`, then `A *ᵥ (F *ᵥ w) = c • w`. -/
theorem mulVec_mulVec_eq_smul_of_mul_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {c : R}
    {A F : Matrix ι ι R} (hAF : A * F = c • 1) (w : ι → R) :
    A *ᵥ (F *ᵥ w) = c • w := by
  rw [mulVec_mulVec, hAF, smul_mulVec, one_mulVec]

/-- Base change of an integral cleared Gram inverse `gramMatrix ℤ N μ * F = c • 1` to any
commutative ring `R`. -/
theorem gramMatrix_mul_map_eq_smul [DecidableEq (BoundedSSYT N μ)] {c : ℤ}
    {F : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) ℤ}
    (hGF : gramMatrix ℤ N μ * F = c • 1) :
    gramMatrix R N μ * F.map (Int.castRingHom R) = (c : R) • 1 := by
  rw [← gramMatrix_map (Int.castRingHom R), ← Matrix.map_mul, hGF,
    Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
    Int.coe_castRingHom]

/-- **Dual Weyl module denominator bound.** Given a cleared inverse `gramMatrix R N μ * F = c • 1`,
every `f ∈ dualWeylModule R N (fun s : Fin n ↦ μ.rowLen s)` satisfies
`c • f = ∑ T, (gramMatrix R N μ *ᵥ ζ) T • bideterminant R μ hμ (ssytFilling T)` for some
`ζ : BoundedSSYT N μ → R`. -/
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
  rw [mulVec_mulVec_eq_smul_of_mul_eq_smul hGF d, Finset.smul_sum]
  exact Finset.sum_congr rfl fun T _ ↦ smul_assoc c (d T) _

/-- **Cleared-denominator pullback for the Gram matrix.** Given a cleared inverse
`gramMatrix R N μ * F = c • 1`, every vector `w : BoundedSSYT N μ → R` has a pullback
`η : BoundedSSYT N μ → R` with `gramMatrix R N μ *ᵥ η = c • w`. -/
theorem exists_gramMatrix_mulVec_eq_smul [DecidableEq (BoundedSSYT N μ)] {c : R}
    {F : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R}
    (hGF : gramMatrix R N μ * F = c • 1) (w : BoundedSSYT N μ → R) :
    ∃ η : BoundedSSYT N μ → R, gramMatrix R N μ *ᵥ η = c • w :=
  ⟨F *ᵥ w, mulVec_mulVec_eq_smul_of_mul_eq_smul hGF w⟩

/-- **Multi-place cleared-denominator pullback.** Over a finite family of places `Φ`, if
`gramMatrix R (N τ) (μ τ) * F τ = c τ • 1` at each `τ`, then every vector `w` has a pullback `η`
with `kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) *ᵥ η = (∏ τ, c τ) • w`. -/
theorem exists_kroneckerPi_gramMatrix_mulVec_eq_smul {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {N : Φ → ℕ} {μ : Φ → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
    {c : Φ → R} {F : ∀ τ, Matrix (BoundedSSYT (N τ) (μ τ)) (BoundedSSYT (N τ) (μ τ)) R}
    (hGF : ∀ τ, gramMatrix R (N τ) (μ τ) * F τ = c τ • 1)
    (w : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    ∃ η : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R,
      kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) *ᵥ η = (∏ τ, c τ) • w := by
  have hprod : kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) * kroneckerPi F =
      (∏ τ, c τ) • 1 := by
    rw [← kroneckerPi_mul]
    simp only [hGF, kroneckerPi_smul, kroneckerPi_one]
  exact ⟨kroneckerPi F *ᵥ w, mulVec_mulVec_eq_smul_of_mul_eq_smul hprod w⟩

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
  have hFT : (Fᵀ * gramMatrix R N μ) *ᵥ ξ = c • ξ := by
    have hmul : Fᵀ * gramMatrix R N μ = c • 1 := by
      have h := congrArg Matrix.transpose hGF
      simpa only [transpose_mul, transpose_gramMatrix, transpose_smul, transpose_one] using h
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
theorem jetPairing_sum_gramMatrix_mulVec_sum [DecidableEq (BoundedSSYT N μ)]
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
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    map_sum MvPolynomial.coeToMvPowerSeries.ringHom, map_sum (jetPairing _)]
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_smul, map_smul,
    jetPairing_sum_gramMatrix_mulVec_bideterminant hμ hGF, smul_eq_mul, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun U _ ↦ by ring

end DualWeylModule

end TauCeti
