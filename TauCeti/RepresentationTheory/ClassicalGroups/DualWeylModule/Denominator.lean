/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.JetPairing.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MultiPlace
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi

/-!
# Denominator bounds and jet-pairing identities from a cleared Gram inverse

Given a cleared right inverse `gramMatrix R N μ * F = c • 1` of the Gram matrix of a Weyl module
over a commutative ring `R`, multiplication by `c` clears denominators in both directions:

* Every `f ∈ dualWeylModule R N (fun s : Fin n ↦ μ.rowLen s)` satisfies
  `c • f = ∑ T, (gramMatrix R N μ *ᵥ ζ) T • bideterminant R μ hμ (ssytFilling T)` for a
  coordinate vector `ζ : BoundedSSYT N μ → R`.
* Every target vector `w : BoundedSSYT N μ → R` has a pullback `η : BoundedSSYT N μ → R` with
  `gramMatrix R N μ *ᵥ η = c • w` (and similarly for the multi-place Gram matrix `prodGramMatrix`
  over a finite family `Φ`).
* When `F` is the jet-pairing matrix of the standard bideterminant basis, the Gram polynomial
  pairing recovers `c * ξ U` on basis elements and `c * (ξ ⬝ᵥ (gramMatrix R N μ *ᵥ η))` on pairs
  of Gram polynomials.

## Main results

* `TauCeti.DualWeylModule.gramMatrix_mul_map_eq_smul`: base change of a cleared Gram inverse
  `gramMatrix R N μ * F = c • 1` along any ring homomorphism `φ : R →+* S`.
* `TauCeti.DualWeylModule.exists_sum_gramMatrix_mulVec_smul_bideterminant_eq_smul`: every
  `f ∈ dualWeylModule R N (fun s : Fin n ↦ μ.rowLen s)` has `c • f` in the image of the Gram
  polynomial map.
* `TauCeti.DualWeylModule.exists_gramMatrix_mulVec_eq_smul`: cleared-denominator pullback of any
  vector `w : BoundedSSYT N μ → R`.
* `TauCeti.DualWeylModule.exists_prodGramMatrix_mulVec_eq_smul`: multi-place version for
  `prodGramMatrix` over any finite family of places `Φ`.
* `TauCeti.DualWeylModule.exists_sum_prodGramMatrix_mulVec_smul_prod_bideterminant_eq_smul`: every
  `f` in the multi-place dual Weyl module has
  `(∏ τ, c τ) • f = ∑ T, (prodGramMatrix R N μ *ᵥ ζ) T • ∏ τ, rename (Sigma.mk τ) b_{T τ}` for some
  vector `ζ`, with `b_{T τ}` the standard bideterminant of `T τ`.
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

The multi-place bound for polynomials is adapted from `New.GL.exists_toPoly_eq_smul_of_weylGram_mul`
in `src/Lib/GLn/SchurModule/GramMatrix.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0).
-/

public section

open Matrix MvPolynomial

namespace TauCeti

namespace DualWeylModule

variable {R : Type*} [CommRing R] {N n : ℕ} {μ : YoungDiagram}

/-- Base change of a cleared Gram inverse `gramMatrix R N μ * F = c • 1` along any ring
homomorphism `φ : R →+* S`. -/
theorem gramMatrix_mul_map_eq_smul {S : Type*} [CommRing S] (φ : R →+* S)
    [DecidableEq (BoundedSSYT N μ)] {c : R}
    {F : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R}
    (hGF : gramMatrix R N μ * F = c • 1) :
    gramMatrix S N μ * F.map φ = φ c • 1 := by
  rw [← gramMatrix_map φ, ← Matrix.map_mul, hGF,
    Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _)]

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
with `prodGramMatrix R N μ *ᵥ η = (∏ τ, c τ) • w`. -/
theorem exists_prodGramMatrix_mulVec_eq_smul {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {N : Φ → ℕ} {μ : Φ → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
    {c : Φ → R} {F : ∀ τ, Matrix (BoundedSSYT (N τ) (μ τ)) (BoundedSSYT (N τ) (μ τ)) R}
    (hGF : ∀ τ, gramMatrix R (N τ) (μ τ) * F τ = c τ • 1)
    (w : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    ∃ η : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R,
      prodGramMatrix R N μ *ᵥ η = (∏ τ, c τ) • w := by
  have hprod : prodGramMatrix R N μ * kroneckerPi F = (∏ τ, c τ) • 1 := by
    rw [prodGramMatrix_def, ← kroneckerPi_mul]
    simp only [hGF, kroneckerPi_smul, kroneckerPi_one]
  exact ⟨kroneckerPi F *ᵥ w, mulVec_mulVec_eq_smul_of_mul_eq_smul hprod w⟩

/-- **Multi-place dual Weyl module denominator bound.** Over a finite family of places `Φ`, if
`gramMatrix R (N τ) (μ τ) * F τ = c τ • 1` at each `τ`, then every `f` in the multi-place dual Weyl
module satisfies `∑ T, (prodGramMatrix R N μ *ᵥ ζ) T • b_T = (∏ τ, c τ) • f` for some vector `ζ`,
where `b_T` is the product over `τ` of the standard bideterminants of the `T τ`. -/
theorem exists_sum_prodGramMatrix_mulVec_smul_prod_bideterminant_eq_smul {Φ : Type*} [Fintype Φ]
    [DecidableEq Φ] {N n : Φ → ℕ} {μ : Φ → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] {c : Φ → R}
    {F : ∀ τ, Matrix (BoundedSSYT (N τ) (μ τ)) (BoundedSSYT (N τ) (μ τ)) R}
    (hGF : ∀ τ, gramMatrix R (N τ) (μ τ) * F τ = c τ • 1) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    {f : MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) R}
    (hf : f ∈ multiDualWeylModule (n := n) R N fun τ s ↦ (μ τ).rowLen s) :
    ∃ ζ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R,
      ∑ T : ∀ τ, BoundedSSYT (N τ) (μ τ), (prodGramMatrix R N μ *ᵥ ζ) T •
        ∏ τ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ))) =
          (∏ τ, c τ) • f := by
  have hsum := congrArg Subtype.val ((multiStandardBasis R N hμ).sum_repr ⟨f, hf⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, coe_multiStandardBasis] at hsum
  obtain ⟨ζ, hζ⟩ := exists_prodGramMatrix_mulVec_eq_smul hGF
    ((multiStandardBasis R N hμ).repr ⟨f, hf⟩)
  refine ⟨ζ, ?_⟩
  simp only [hζ, Pi.smul_apply, smul_assoc, ← Finset.smul_sum, hsum]

/-- **Jet pairing of a Gram polynomial with a standard bideterminant.** If the jet-pairing matrix
`jetPairingMatrix R N μ hμ` satisfies `gramMatrix R N μ * jetPairingMatrix R N μ hμ = c • 1`, then
pairing `∑ T, (gramMatrix R N μ *ᵥ ξ) T • b_T` with `b_U` equals `c * ξ U`. -/
theorem jetPairing_sum_gramMatrix_mulVec_bideterminant [DecidableEq (BoundedSSYT N μ)]
    (hμ : μ.colLen 0 ≤ n) {c : R}
    (hGF : gramMatrix R N μ * jetPairingMatrix R N μ hμ = c • 1)
    (ξ : BoundedSSYT N μ → R) (U : BoundedSSYT N μ) :
    jetPairing (∑ T : BoundedSSYT N μ,
          (gramMatrix R N μ *ᵥ ξ) T • bideterminant R μ hμ (ssytFilling T))
        (bideterminant R μ hμ (ssytFilling U)) = c * ξ U := by
  have hFT : ((jetPairingMatrix R N μ hμ)ᵀ * gramMatrix R N μ) *ᵥ ξ = c • ξ := by
    have hmul : (jetPairingMatrix R N μ hμ)ᵀ * gramMatrix R N μ = c • 1 := by
      have h := congrArg Matrix.transpose hGF
      simpa only [transpose_mul, transpose_gramMatrix, transpose_smul, transpose_one] using h
    rw [hmul, smul_mulVec, one_mulVec]
  calc jetPairing (∑ T, (gramMatrix R N μ *ᵥ ξ) T • bideterminant R μ hμ (ssytFilling T))
        (bideterminant R μ hμ (ssytFilling U))
      = ∑ T, (jetPairingMatrix R N μ hμ)ᵀ U T * (gramMatrix R N μ *ᵥ ξ) T := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          transpose_apply, jetPairingMatrix_apply]
        exact Finset.sum_congr rfl fun T _ ↦ mul_comm _ _
    _ = (((jetPairingMatrix R N μ hμ)ᵀ * gramMatrix R N μ) *ᵥ ξ) U := by
        rw [← mulVec_mulVec, mulVec, dotProduct]
    _ = c * ξ U := by rw [hFT, Pi.smul_apply, smul_eq_mul]

/-- **Jet pairing of two Gram polynomials.** Under
`gramMatrix R N μ * jetPairingMatrix R N μ hμ = c • 1`, pairing the Gram polynomials of `ξ` and `η`
equals `c * (ξ ⬝ᵥ (gramMatrix R N μ *ᵥ η))`. -/
theorem jetPairing_sum_gramMatrix_mulVec_sum [DecidableEq (BoundedSSYT N μ)]
    (hμ : μ.colLen 0 ≤ n) {c : R}
    (hGF : gramMatrix R N μ * jetPairingMatrix R N μ hμ = c • 1)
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
