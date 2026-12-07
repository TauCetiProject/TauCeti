/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Poly
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Denominator
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UnitaryIrreducible
import TauCeti.RingTheory.MvPolynomial.JetPairing.LinearSubstitution

/-!
# The Fock (jet) pairing inverts the Weyl Gram matrix up to the hook number

For a Young diagram `μ` with `μ.colLen 0 ≤ N` and `μ.colLen 0 ≤ n`, let `F` be the matrix of
jet (Fock) pairings `F T U = MvPolynomial.jetPairing b_T b_U` of the standard bideterminant basis
`b_T = bideterminant R μ hμ (ssytFilling T)` of the dual Weyl module, and let
`H = jetPairing v_μ v_μ` be the hook number (the self-pairing of the highest-weight bideterminant
`v_μ = b_{T₀}`).

By adjointness of left multiplication in the jet pairing
(`MvPolynomial.jetPairing_mvPolynomialMulLeft`), `F` satisfies `F * (schurMatrix μ g)ᵀ =
schurMatrix μ gᵀ * F`. Combined with `TauCeti.DualWeylModule.gramMatrix_mul_schurMatrix`, the
product `F * G` commutes with `schurMatrix μ g` for every square matrix `g`. Over `ℂ`, Schur's
lemma (`TauCeti.DualWeylModule.exists_eq_smul_one_of_commute_kroneckerPi_schurMatrix`) forces
`F * G = c • 1`. Evaluating at the highest-weight basis vector `Pi.single T₀ 1` — which is fixed by
`G` (`TauCeti.DualWeylModule.gramMatrix_mulVec_single_highestWeight`) — identifies `c = H`. Since
`G` is invertible over `ℂ` (`TauCeti.DualWeylModule.det_gramMatrix_ne_zero`), `G * F = H • 1`
holds over `ℂ`, descends to `ℤ`, base-changes to every commutative ring `R`, and extends to
multi-place Kronecker products.

## Main results

* `TauCeti.DualWeylModule.gramMatrix_apply_highestWeight` and
  `TauCeti.DualWeylModule.gramMatrix_mulVec_single_highestWeight`: the Weyl Gram matrix fixes the
  highest-weight basis vector `Pi.single (BoundedSSYT.highestWeight μ hN) 1`.
* `TauCeti.DualWeylModule.map_jetPairing_bideterminant`: base change of the jet pairing of two
  bideterminants along any ring homomorphism.
* `TauCeti.DualWeylModule.jetPairingMatrix_mul_schurMatrix_transpose`: the jet-pairing matrix `F`
  of the standard bideterminant basis satisfies `F * (schurMatrix μ g)ᵀ = schurMatrix μ gᵀ * F`.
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

/-- The highest-weight column of `gramMatrix R N μ` is the standard basis vector at
`BoundedSSYT.highestWeight μ hN`, over every commutative ring `R`. -/
theorem gramMatrix_apply_highestWeight [DecidableEq (BoundedSSYT N μ)] (hN : μ.colLen 0 ≤ N)
    (U : BoundedSSYT N μ) :
    gramMatrix R N μ U (BoundedSSYT.highestWeight μ hN) =
      if U = BoundedSSYT.highestWeight μ hN then 1 else 0 := by
  suffices hℤ : gramMatrix ℤ N μ U (BoundedSSYT.highestWeight μ hN) =
      if U = BoundedSSYT.highestWeight μ hN then 1 else 0 by
    have hmap := congrArg (Int.castRingHom R) hℤ
    simpa only [← gramMatrix_map (Int.castRingHom R), Matrix.map_apply,
      apply_ite (Int.castRingHom R), map_one, map_zero] using hmap
  have hℂ : gramMatrix ℂ N μ U (BoundedSSYT.highestWeight μ hN) =
      if U = BoundedSSYT.highestWeight μ hN then 1 else 0 := by
    let T₀ := BoundedSSYT.highestWeight μ hN
    have hker (x : Matrix (Fin N) (Fin N) ℂ) :
        weylKernel μ hN x (1 : Matrix (Fin N) (Fin N) ℂ) = evalVector μ hN x T₀ := by
      rw [weylKernel_def, evalVector_apply, bideterminant_eq_prod_range ℂ (hK := le_rfl), map_prod,
        ← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Matrix.transpose_one, Matrix.one_mul, eval_columnMinor]
      congr 1; ext a b
      simp only [Matrix.submatrix_apply]
      congr 1
      exact Fin.ext (val_ssytFilling_highestWeight μ hN _).symm
    let d := gramMatrix ℂ N μ *ᵥ Pi.single T₀ 1 - Pi.single T₀ 1
    have horth (x : Matrix (Fin N) (Fin N) ℂ) : evalVector μ hN x ⬝ᵥ d = 0 := by
      simp only [d, dotProduct_sub, dotProduct_single, mul_one]
      rw [← evalVector_one_eq_single_highestWeight (R := ℂ) hN,
        ← weylKernel_eq_dotProduct_gramMatrix_mulVec, hker, sub_self]
    have hzero : ∀ v : BoundedSSYT N μ → ℂ, v ⬝ᵥ d = 0 := by
      intro v
      have hspan := span_range_evalVector_eq_top (K := ℂ) (N := N) μ hN
        (s := fun _ ↦ Set.univ) (fun _ ↦ Set.infinite_univ) (g := 1) one_ne_zero
      have hv : v ∈ (⊤ : Submodule ℂ _) := trivial
      rw [← hspan] at hv
      exact Submodule.span_induction (by rintro _ ⟨x, rfl⟩; exact horth _) (zero_dotProduct d)
        (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [add_dotProduct, h₁, h₂, add_zero])
        (fun a u _ hu ↦ by rw [smul_dotProduct, hu, smul_zero]) hv
    have hU := hzero (Pi.single U 1)
    rw [single_dotProduct, one_mul] at hU
    simpa [d, Matrix.mulVec_single, Pi.single_apply, sub_eq_zero] using hU
  rw [← gramMatrix_map (Int.castRingHom ℂ), Matrix.map_apply] at hℂ
  exact Int.cast_injective (by simpa [apply_ite (Int.castRingHom ℂ)] using hℂ)

/-- The Weyl Gram matrix fixes the highest-weight standard basis vector
`Pi.single (BoundedSSYT.highestWeight μ hN) 1` over every commutative ring `R`. -/
theorem gramMatrix_mulVec_single_highestWeight [DecidableEq (BoundedSSYT N μ)]
    (hN : μ.colLen 0 ≤ N) :
    gramMatrix R N μ *ᵥ Pi.single (BoundedSSYT.highestWeight μ hN) (1 : R) =
      Pi.single (BoundedSSYT.highestWeight μ hN) 1 := by
  ext U
  simpa [Matrix.mulVec_single, Pi.single_apply] using gramMatrix_apply_highestWeight (R := R) hN U

/-- The jet-pairing matrix `F T U = jetPairing b_T b_U` of the standard bideterminant basis
intertwines Schur matrices by transposition: `F * (schurMatrix μ g)ᵀ = schurMatrix μ gᵀ * F`. -/
theorem jetPairingMatrix_mul_schurMatrix_transpose (hμ : μ.colLen 0 ≤ n)
    (g : Matrix (Fin N) (Fin N) R) :
    Matrix.of (fun T U : BoundedSSYT N μ ↦
        jetPairing (bideterminant R μ hμ (ssytFilling T))
          (bideterminant R μ hμ (ssytFilling U))) * (schurMatrix μ g)ᵀ =
      schurMatrix μ gᵀ * Matrix.of (fun T U : BoundedSSYT N μ ↦
        jetPairing (bideterminant R μ hμ (ssytFilling T))
          (bideterminant R μ hμ (ssytFilling U))) := by
  ext T U
  have h := jetPairing_mvPolynomialMulLeft g (bideterminant R μ hμ (ssytFilling T))
    (bideterminant R μ hμ (ssytFilling U))
  rw [mvPolynomialMulLeft_bideterminant μ hμ g U,
    mvPolynomialMulLeft_bideterminant μ hμ gᵀ T] at h
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    map_sum MvPolynomial.coeToMvPowerSeries.ringHom, map_sum (jetPairing _)] at h
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_smul, map_smul,
    map_sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
  simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
    mul_comm (schurMatrix μ g U _)] using h

/-- Base change of the jet pairing of two bideterminants along any ring homomorphism
`φ : R →+* S`. -/
theorem map_jetPairing_bideterminant {S : Type*} [CommRing S] (φ : R →+* S)
    (hμ : μ.colLen 0 ≤ n) (T U : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) :
    φ (jetPairing (bideterminant R μ hμ T)
        (bideterminant R μ hμ U : MvPowerSeries (Fin N × Fin n) R)) =
      jetPairing (bideterminant S μ hμ T)
        (bideterminant S μ hμ U : MvPowerSeries (Fin N × Fin n) S) := by
  rw [map_jetPairing φ, map_bideterminant]
  congr 1
  ext d
  rw [MvPowerSeries.coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe,
    ← map_bideterminant R φ, MvPolynomial.coeff_map]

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
      rw [← Matrix.mulVec_mulVec, gramMatrix_mulVec_single_highestWeight hN] at hT₀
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
