/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Poly
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Denominator
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.JetPairing
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UnitaryIrreducible

/-!
# The Fock (jet) pairing inverts the Weyl Gram matrix up to the hook number

For a Young diagram `μ` with `μ.colLen 0 ≤ N` and `μ.colLen 0 ≤ n`, let `F` be the matrix of
jet (Fock) pairings `F T U = MvPolynomial.jetPairing b_T b_U` of the standard bideterminant basis
`b_T = bideterminant R μ hμ (ssytFilling T)` of the dual Weyl module, and let
`H = jetPairing v_μ v_μ` be the hook number (the self-pairing of the highest-weight bideterminant
`v_μ = b_{T₀}`).

By `TauCeti.DualWeylModule.jetPairingMatrix_mul_schurMatrix_transpose` and
`TauCeti.DualWeylModule.gramMatrix_mul_schurMatrix`, the product `F * G` commutes with
`schurMatrix μ g` for every square matrix `g`. Over `ℂ`, Schur's lemma
(`TauCeti.DualWeylModule.exists_eq_smul_one_of_commute_schurMatrix`) forces `F * G = c • 1`.
Evaluating at the highest-weight basis vector `Pi.single T₀ 1` — which is the `T₀`-th column of
`G` (`TauCeti.DualWeylModule.col_gramMatrix_highestWeight`) — identifies `c = H`. Since `G`
is invertible over `ℂ` (`TauCeti.DualWeylModule.det_gramMatrix_ne_zero`), `G * F = H • 1` holds
over `ℂ`, descends to `ℤ`, base-changes to every commutative ring `R`, and extends to multi-place
Kronecker products.

## Main results

* `TauCeti.DualWeylModule.gramMatrix_mul_jetPairingMatrix` and
  `TauCeti.DualWeylModule.kroneckerPi_gramMatrix_mul_jetPairingMatrix`: single-place and
  multi-place Fock-inversion identities `G * F = H • 1` over every commutative ring `R`.
* `TauCeti.DualWeylModule.jetPairing_gramPoly_bideterminant` and
  `TauCeti.DualWeylModule.jetPairing_gramPoly_gramPoly`: pairing `gramPoly` with a standard
  bideterminant or another `gramPoly` recovers `H * ξ U` and `H * (ξ ⬝ᵥ (G *ᵥ η))`.

## References

* J. C. Jantzen, *Representations of algebraic groups*, 2nd ed., Math. Surveys Monogr. **107**,
  Amer. Math. Soc. (2003): duality of Weyl and dual Weyl lattices.

## Provenance

Adapted and generalized from `New.weylGram_mul_fockMatrix`, `New.fockPairing_toPoly_nablaBasis`,
and `New.fockPairing_toPoly_toPoly` in `src/Lib/GLn/SchurModule/GramMatrix.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), revision
`72fead1`, formulated here in the semistandard-tableau basis using `gramMatrix`,
`MvPolynomial.jetPairing`, and Schur's lemma from `DualWeylModule/UnitaryIrreducible.lean`.
-/

public section

open Matrix MvPolynomial

namespace TauCeti.DualWeylModule

section SinglePlace

variable {R : Type*} [CommRing R] {N n : ℕ} {μ : YoungDiagram}

/-- **Fock-pairing inversion of the Weyl Gram matrix (single place).** Over every commutative ring
`R`, the product of `gramMatrix R N μ` and the matrix of jet pairings of the standard bideterminant
basis equals the hook number `jetPairing v_μ v_μ` times the identity matrix. -/
theorem gramMatrix_mul_jetPairingMatrix [DecidableEq (BoundedSSYT N μ)]
    (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) :
    gramMatrix R N μ *
        Matrix.of (fun T U : BoundedSSYT N μ ↦
          jetPairing (bideterminant R μ hμ (ssytFilling T))
            (bideterminant R μ hμ (ssytFilling U))) =
      jetPairing (bideterminant R μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN)))
          (bideterminant R μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN))) • 1 := by
  let Fℤ : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) ℤ := Matrix.of fun T U ↦
    jetPairing (bideterminant ℤ μ hμ (ssytFilling T)) (bideterminant ℤ μ hμ (ssytFilling U))
  let Fℂ : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) ℂ := Matrix.of fun T U ↦
    jetPairing (bideterminant ℂ μ hμ (ssytFilling T)) (bideterminant ℂ μ hμ (ssytFilling U))
  let Hℤ : ℤ := jetPairing (bideterminant ℤ μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN)))
    (bideterminant ℤ μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN)))
  let Hℂ : ℂ := jetPairing (bideterminant ℂ μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN)))
    (bideterminant ℂ μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN)))
  suffices hℤ : gramMatrix ℤ N μ * Fℤ = Hℤ • 1 by
    have hmap := gramMatrix_mul_map_eq_smul (Int.castRingHom R) hℤ
    have hF : Fℤ.map (Int.castRingHom R) = Matrix.of fun T U ↦
        jetPairing (bideterminant R μ hμ (ssytFilling T))
          (bideterminant R μ hμ (ssytFilling U)) :=
      Matrix.ext fun T U ↦ map_jetPairing_bideterminant (Int.castRingHom R) hμ _ _
    rw [hF, map_jetPairing_bideterminant (Int.castRingHom R) hμ] at hmap
    exact hmap
  have hℂ : gramMatrix ℂ N μ * Fℂ = Hℂ • 1 := by
    obtain ⟨c, hFG⟩ := exists_eq_smul_one_of_commute_schurMatrix (M := Fℂ * gramMatrix ℂ N μ)
      fun u ↦ by
        rw [Matrix.mul_assoc, gramMatrix_mul_schurMatrix, ← Matrix.mul_assoc]
        dsimp only [Fℂ]
        rw [jetPairingMatrix_mul_schurMatrix_transpose hμ u.valᵀ,
          Matrix.transpose_transpose, Matrix.mul_assoc]
    have hcH : c = Hℂ := by
      have hT₀ := congrFun (congrArg (· *ᵥ Pi.single (BoundedSSYT.highestWeight μ hN) (1 : ℂ)) hFG)
        (BoundedSSYT.highestWeight μ hN)
      rw [← Matrix.mulVec_mulVec] at hT₀
      simpa [Fℂ, Hℂ, Matrix.mulVec_single, Pi.single_apply] using hT₀.symm
    obtain ⟨Ginv, hGinv⟩ := (Matrix.isUnit_iff_isUnit_det (gramMatrix ℂ N μ)).mpr
      (det_gramMatrix_ne_zero (R := ℂ) (N := N) (μ := μ)).isUnit
    calc gramMatrix ℂ N μ * Fℂ
        = gramMatrix ℂ N μ * Fℂ * (Ginv.val * (Ginv⁻¹).val) := by simp
      _ = gramMatrix ℂ N μ * (Fℂ * gramMatrix ℂ N μ) * (Ginv⁻¹).val := by
          simp only [hGinv, Matrix.mul_assoc]
      _ = Hℂ • 1 := by
          rw [hFG, hcH, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← hGinv, Units.mul_inv]
  have hF_ℂ : Fℤ.map (Int.castRingHom ℂ) = Fℂ :=
    Matrix.ext fun T U ↦ map_jetPairing_bideterminant (Int.castRingHom ℂ) hμ _ _
  ext T U
  have hTU := congrFun (congrFun hℂ T) U
  dsimp only [Hℂ] at hTU
  rw [← hF_ℂ, ← map_jetPairing_bideterminant (Int.castRingHom ℂ) hμ,
    ← gramMatrix_map (Int.castRingHom ℂ), ← Matrix.map_mul] at hTU
  exact Int.cast_injective (by simpa [Matrix.one_apply] using hTU)

/-- Pairing `gramPoly R N μ hμ ξ` with a standard bideterminant `b_U` recovers the hook number
times `ξ U`, over every commutative ring `R`. -/
theorem jetPairing_gramPoly_bideterminant
    (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) (ξ : BoundedSSYT N μ → R) (U : BoundedSSYT N μ) :
    jetPairing (gramPoly R N μ hμ ξ)
        (bideterminant R μ hμ (ssytFilling U) : MvPowerSeries (Fin N × Fin n) R) =
      jetPairing (bideterminant R μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN)))
          (bideterminant R μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN))) * ξ U := by
  classical
  simpa [gramPoly_apply] using
    jetPairing_sum_gramMatrix_mulVec_bideterminant hμ (gramMatrix_mul_jetPairingMatrix hN hμ) ξ U

/-- Pairing two Gram polynomials `gramPoly R N μ hμ ξ` and `gramPoly R N μ hμ η` recovers the hook
number times `ξ ⬝ᵥ (gramMatrix R N μ *ᵥ η)`, over every commutative ring `R`. -/
theorem jetPairing_gramPoly_gramPoly
    (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) (ξ η : BoundedSSYT N μ → R) :
    jetPairing (gramPoly R N μ hμ ξ)
        (gramPoly R N μ hμ η : MvPowerSeries (Fin N × Fin n) R) =
      jetPairing (bideterminant R μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN)))
          (bideterminant R μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN))) *
        (ξ ⬝ᵥ (gramMatrix R N μ *ᵥ η)) := by
  classical
  simpa [gramPoly_apply] using
    jetPairing_sum_gramMatrix_mulVec_sum hμ (gramMatrix_mul_jetPairingMatrix hN hμ) ξ η

end SinglePlace

section MultiPlace

/-- **Multi-place Fock-pairing inversion of the Weyl Gram matrix.** Over every commutative ring `R`
and finite family of places `Φ`, the Kronecker product of the Gram matrices times the Kronecker
product of the jet-pairing matrices equals the product of the hook numbers times the identity. -/
theorem kroneckerPi_gramMatrix_mul_jetPairingMatrix {R : Type*} [CommRing R]
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N n : Φ → ℕ} {μ : Φ → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
    (hN : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) :
    kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) *
        kroneckerPi (fun τ ↦ Matrix.of fun T U : BoundedSSYT (N τ) (μ τ) ↦
          jetPairing (bideterminant R (μ τ) (hμ τ) (ssytFilling T))
            (bideterminant R (μ τ) (hμ τ) (ssytFilling U))) =
      (∏ τ, jetPairing
        (bideterminant R (μ τ) (hμ τ) (ssytFilling (BoundedSSYT.highestWeight (μ τ) (hN τ))))
        (bideterminant R (μ τ) (hμ τ) (ssytFilling (BoundedSSYT.highestWeight (μ τ) (hN τ))))) •
        1 := by
  rw [← Matrix.kroneckerPi_mul]
  simp_rw [gramMatrix_mul_jetPairingMatrix (hN _) (hμ _)]
  rw [Matrix.kroneckerPi_smul, Matrix.kroneckerPi_one]

end MultiPlace

end TauCeti.DualWeylModule
