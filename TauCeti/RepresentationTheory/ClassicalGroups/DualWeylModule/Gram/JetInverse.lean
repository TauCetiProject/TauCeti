/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Poly
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.JetPairing.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MultiPlace
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Denominator
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UnitaryIrreducible

/-!
# The Fock (jet) pairing inverts the Weyl Gram matrix up to the hook number

For a Young diagram `μ` with `μ.colLen 0 ≤ N` and `μ.colLen 0 ≤ n`, let `jetPairingMatrix R N μ hμ`
be the matrix of jet (Fock) pairings of the standard bideterminant basis, and let
`hookNumber R μ hN hμ` be the hook number (the self-pairing of the highest-weight bideterminant).

By `TauCeti.DualWeylModule.jetPairingMatrix_mul_schurMatrix_transpose` and
`TauCeti.DualWeylModule.gramMatrix_mul_schurMatrix`, the product `F * G` commutes with
`schurMatrix μ g` for every square matrix `g`. Over `ℂ`, Schur's lemma
(`TauCeti.DualWeylModule.exists_eq_smul_one_of_commute_schurMatrix`) forces `F * G = c • 1`.
Evaluating at the highest-weight basis vector `Pi.single T₀ 1` — which is the `T₀`-th column of
`G` (`TauCeti.DualWeylModule.col_gramMatrix_highestWeight`) — identifies `c = hookNumber ℂ μ hN hμ`.
Since `G` is invertible over `ℂ` (`TauCeti.DualWeylModule.det_gramMatrix_ne_zero`),
`G * F = hookNumber • 1` holds over `ℂ`, descends to `ℤ`, base-changes to every commutative ring
`R`, and extends to multi-place Kronecker products.

## Main results

* `TauCeti.DualWeylModule.gramMatrix_mul_jetPairingMatrix` and
  `TauCeti.DualWeylModule.prodGramMatrix_mul_kroneckerPi_jetPairingMatrix`: single-place and
  multi-place Fock-inversion identities `G * F = hookNumber • 1` over every commutative ring `R`.
* `TauCeti.DualWeylModule.jetPairing_gramPoly_bideterminant` and
  `TauCeti.DualWeylModule.jetPairing_gramPoly_gramPoly`: pairing `gramPoly` with a standard
  bideterminant or another `gramPoly` recovers `hookNumber * ξ U` and
  `hookNumber * (ξ ⬝ᵥ (G *ᵥ η))`.
* `TauCeti.DualWeylModule.exists_gramPoly_eq_hookNumber_smul`: at a single place, the hook number
  times any element of the dual Weyl module is `gramPoly R N μ hμ ζ` for some vector `ζ`.
* `exists_sum_prodGramMatrix_mulVec_smul_prod_bideterminant_eq_prod_hookNumber_smul`
  (in `TauCeti.DualWeylModule`): at several places, the product of the hook numbers times any
  element `f` of the multi-place dual Weyl module is `∑ T, (prodGramMatrix R N μ *ᵥ ζ) T • b_T` for
  some vector `ζ`, with `b_T` the product over the places of the standard bideterminants.

## References

* J. C. Jantzen, *Representations of algebraic groups*, 2nd ed., Math. Surveys Monogr. **107**,
  Amer. Math. Soc. (2003): duality of Weyl and dual Weyl lattices.

## Provenance

Adapted and generalized from `New.weylGram_mul_fockMatrix`, `New.fockPairing_toPoly_nablaBasis`,
and `New.fockPairing_toPoly_toPoly` in `src/Lib/GLn/SchurModule/GramMatrix.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), revision
`72fead1`, formulated here in the semistandard-tableau basis using `gramMatrix`,
`jetPairingMatrix`, `hookNumber`, and Schur's lemma from `DualWeylModule/UnitaryIrreducible.lean`.

The hook number as a denominator is adapted from `New.GL.exists_toPoly_eq_hookNumber_smul` in
`src/Lib/GLn/SchurModule/GramMatrix.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0).
-/

public section

open Matrix MvPolynomial

namespace TauCeti.DualWeylModule

section SinglePlace

variable {R : Type*} [CommRing R] {N n : ℕ} {μ : YoungDiagram}

/-- **Fock-pairing inversion of the Weyl Gram matrix (single place).** Over every commutative ring
`R`, `gramMatrix R N μ * jetPairingMatrix R N μ hμ = hookNumber R μ hN hμ • 1`. -/
theorem gramMatrix_mul_jetPairingMatrix [DecidableEq (BoundedSSYT N μ)]
    (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) :
    gramMatrix R N μ * jetPairingMatrix R N μ hμ = hookNumber R μ hN hμ • 1 := by
  suffices hℤ : gramMatrix ℤ N μ * jetPairingMatrix ℤ N μ hμ = hookNumber ℤ μ hN hμ • 1 by
    simpa only [jetPairingMatrix_map (Int.castRingHom R) hμ,
      hookNumber_map (Int.castRingHom R) hN hμ] using
      gramMatrix_mul_map_eq_smul (Int.castRingHom R) hℤ
  have hℂ : gramMatrix ℂ N μ * jetPairingMatrix ℂ N μ hμ = hookNumber ℂ μ hN hμ • 1 := by
    obtain ⟨c, hFG⟩ := exists_eq_smul_one_of_commute_schurMatrix
      (M := jetPairingMatrix ℂ N μ hμ * gramMatrix ℂ N μ) fun u ↦ by
        rw [Matrix.mul_assoc, gramMatrix_mul_schurMatrix, ← Matrix.mul_assoc,
          jetPairingMatrix_mul_schurMatrix_transpose hμ u.valᵀ,
          Matrix.transpose_transpose, Matrix.mul_assoc]
    have hcH : c = hookNumber ℂ μ hN hμ := by
      have hT₀ := congrFun (congrArg (· *ᵥ Pi.single (BoundedSSYT.highestWeight μ hN) (1 : ℂ)) hFG)
        (BoundedSSYT.highestWeight μ hN)
      rw [← Matrix.mulVec_mulVec] at hT₀
      simpa [hookNumber_def, Matrix.mulVec_single, Pi.single_apply] using hT₀.symm
    obtain ⟨Ginv, hGinv⟩ := (Matrix.isUnit_iff_isUnit_det (gramMatrix ℂ N μ)).mpr
      (det_gramMatrix_ne_zero (R := ℂ) (N := N) (μ := μ)).isUnit
    calc gramMatrix ℂ N μ * jetPairingMatrix ℂ N μ hμ
        = gramMatrix ℂ N μ * jetPairingMatrix ℂ N μ hμ * (Ginv.val * (Ginv⁻¹).val) := by simp
      _ = gramMatrix ℂ N μ * (jetPairingMatrix ℂ N μ hμ * gramMatrix ℂ N μ) * (Ginv⁻¹).val := by
          simp only [hGinv, Matrix.mul_assoc]
      _ = hookNumber ℂ μ hN hμ • 1 := by
          rw [hFG, hcH, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← hGinv, Units.mul_inv]
  ext T U
  have hTU := congrFun (congrFun hℂ T) U
  rw [← jetPairingMatrix_map (Int.castRingHom ℂ) hμ, ← hookNumber_map (Int.castRingHom ℂ) hN hμ,
    ← gramMatrix_map (Int.castRingHom ℂ), ← Matrix.map_mul] at hTU
  exact Int.cast_injective (by simpa [Matrix.one_apply] using hTU)

/-- Pairing `gramPoly R N μ hμ ξ` with a standard bideterminant `b_U` recovers `hookNumber * ξ U`,
over every commutative ring `R`. -/
theorem jetPairing_gramPoly_bideterminant
    (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) (ξ : BoundedSSYT N μ → R) (U : BoundedSSYT N μ) :
    jetPairing (gramPoly R N μ hμ ξ)
        (bideterminant R μ hμ (ssytFilling U) : MvPowerSeries (Fin N × Fin n) R) =
      hookNumber R μ hN hμ * ξ U := by
  classical
  simpa [gramPoly_apply] using
    jetPairing_sum_gramMatrix_mulVec_bideterminant hμ (gramMatrix_mul_jetPairingMatrix hN hμ) ξ U

/-- Pairing two Gram polynomials `gramPoly R N μ hμ ξ` and `gramPoly R N μ hμ η` recovers
`hookNumber * (ξ ⬝ᵥ (gramMatrix R N μ *ᵥ η))`, over every commutative ring `R`. -/
theorem jetPairing_gramPoly_gramPoly
    (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) (ξ η : BoundedSSYT N μ → R) :
    jetPairing (gramPoly R N μ hμ ξ)
        (gramPoly R N μ hμ η : MvPowerSeries (Fin N × Fin n) R) =
      hookNumber R μ hN hμ * (ξ ⬝ᵥ (gramMatrix R N μ *ᵥ η)) := by
  classical
  simpa [gramPoly_apply] using
    jetPairing_sum_gramMatrix_mulVec_sum hμ (gramMatrix_mul_jetPairingMatrix hN hμ) ξ η

/-- **The hook number clears the denominators of the dual Weyl module.** Over every commutative ring
`R`, the hook number of `μ` times any element of `dualWeylModule R N (fun s : Fin n ↦ μ.rowLen s)`
is the Gram polynomial of some vector. -/
theorem exists_gramPoly_eq_hookNumber_smul (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    {f : MvPolynomial (Fin N × Fin n) R}
    (hf : f ∈ dualWeylModule R N (fun s : Fin n ↦ μ.rowLen s)) :
    ∃ ζ : BoundedSSYT N μ → R, gramPoly R N μ hμ ζ = hookNumber R μ hN hμ • f := by
  classical
  simpa only [gramPoly_apply] using exists_sum_gramMatrix_mulVec_smul_bideterminant_eq_smul
    (gramMatrix_mul_jetPairingMatrix hN hμ) hμ hf

end SinglePlace

section MultiPlace

/-- **Multi-place Fock-pairing inversion of the Weyl Gram matrix.** Over every commutative ring `R`
and finite family of places `Φ`, the multi-place Gram matrix `prodGramMatrix R N μ` times the
Kronecker product of the jet-pairing matrices equals the product of the hook numbers times the
identity. -/
theorem prodGramMatrix_mul_kroneckerPi_jetPairingMatrix {R : Type*} [CommRing R]
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N n : Φ → ℕ} {μ : Φ → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
    (hN : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) :
    prodGramMatrix R N μ *
        kroneckerPi (fun τ ↦ jetPairingMatrix R (N τ) (μ τ) (hμ τ)) =
      (∏ τ, hookNumber R (μ τ) (hN τ) (hμ τ)) • 1 := by
  rw [prodGramMatrix_def, ← Matrix.kroneckerPi_mul]
  simp_rw [gramMatrix_mul_jetPairingMatrix (hN _) (hμ _)]
  rw [Matrix.kroneckerPi_smul, Matrix.kroneckerPi_one]

/-- **The product of the hook numbers clears the denominators of the multi-place dual Weyl module.**
Over every commutative ring `R`, for every `f` in the multi-place dual Weyl module the product of
the hook numbers times `f` is `∑ T, (prodGramMatrix R N μ *ᵥ ζ) T • b_T` for some vector `ζ`, where
`b_T` is the product over the places `τ` of the standard bideterminants of the `T τ`. -/
theorem exists_sum_prodGramMatrix_mulVec_smul_prod_bideterminant_eq_prod_hookNumber_smul
    {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N n : Φ → ℕ}
    {μ : Φ → YoungDiagram} (hN : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    {f : MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) R}
    (hf : f ∈ multiDualWeylModule (n := n) R N fun τ s ↦ (μ τ).rowLen s) :
    ∃ ζ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R,
      ∑ T : ∀ τ, BoundedSSYT (N τ) (μ τ), (prodGramMatrix R N μ *ᵥ ζ) T •
        ∏ τ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ))) =
          (∏ τ, hookNumber R (μ τ) (hN τ) (hμ τ)) • f := by
  classical
  exact exists_sum_prodGramMatrix_mulVec_smul_prod_bideterminant_eq_smul
    (fun τ ↦ gramMatrix_mul_jetPairingMatrix (hN τ) (hμ τ)) hμ hf

end MultiPlace

end TauCeti.DualWeylModule
