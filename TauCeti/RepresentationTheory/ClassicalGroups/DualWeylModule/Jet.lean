/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.MvPolynomial.Evaluation.BlockValuation

/-!
# Testing Schur jets on products of bideterminants

A product of Schur entries, one for each variable block, can be tested by a
product of bideterminants in which the polynomial matrices are multiplied on the right by
integral matrices. Applying the jet pairing, each Schur entry has multiplicative valuation
at most that of the jet of one such test. Full-height columns can be kept in the tableaux;
their determinant factors are then part of the evaluation vector.

This is the Schur-to-bideterminant comparison of `New.exists_norm_schurJet_le_norm_jet_minorProd`
in [grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Divisibility/Count.lean),
using semistandard bideterminants and the multiplicative valuation directly.
-/

public section

open IsLocalRing MvPolynomial

namespace TauCeti.DualWeylModule

open Classical in
/-- The product of standard bideterminants at `Z s * Y s` expands in products of standard
bideterminants at `Y s`. Its coefficients are the corresponding products of Schur entries. -/
theorem prod_evalVector_mul_eq_sum {R S : Type*} [CommRing R] [Fintype S]
    {N N' n : ℕ} (μ : S → YoungDiagram) (hμ : ∀ s, (μ s).colLen 0 ≤ n)
    (Z : S → Matrix (Fin N') (Fin N) R) (Y : S → Matrix (Fin N) (Fin n) R)
    (T : ∀ s, BoundedSSYT N' (μ s)) :
    ∏ s, evalVector (μ s) (hμ s) (Z s * Y s) (T s) =
      ∑ U : ∀ s, BoundedSSYT N (μ s),
        (∏ s, schurMatrix (μ s) (Z s) (T s) (U s)) *
          ∏ s, evalVector (μ s) (hμ s) (Y s) (U s) := by
  simp only [← schurMatrix_mulVec_evalVector, Matrix.mulVec, dotProduct,
    Fintype.prod_sum, Finset.prod_mul_distrib]

open Classical in
/-- For any tuple of Schur entries and any formal series, the jet of their product has
multiplicative valuation bounded by the jet along a product of bideterminants in the same
rows. The test matrices are integral, and multiplying the polynomial matrices on the right
by these tests gives the directions of the bideterminants. -/
theorem exists_valuation_schur_jet_le_bideterminant_jet {K Γ S σ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] [Fintype S] (v : Valuation K Γ)
    [Infinite (ResidueField v.valuationSubring)] {N N' n : ℕ}
    (μ : S → YoungDiagram) (hμ : ∀ s, (μ s).colLen 0 ≤ n)
    (Z : S → Matrix (Fin N') (Fin N) (MvPolynomial σ K)) (F : MvPowerSeries σ K)
    (T : ∀ s, BoundedSSYT N' (μ s)) (U : ∀ s, BoundedSSYT N (μ s)) :
    ∃ Y : S → Matrix (Fin N) (Fin n) v.valuationSubring,
      v (jetPairing (∏ s, schurMatrix (μ s) (Z s) (T s) (U s)) F) ≤
        v (jetPairing (∏ s, evalVector (μ s) (hμ s)
          (Z s * (Y s).map (C.comp v.valuationSubring.subtype)) (T s)) F) := by
  let P (s : S) (j : BoundedSSYT N (μ s)) :=
    bideterminant v.valuationSubring (μ s) (hμ s) (ssytFilling j)
  have hP (s : S) : LinearIndependent (ResidueField v.valuationSubring)
      (fun j ↦ MvPolynomial.map (residue v.valuationSubring) (P s j)) := by
    simpa only [P, map_bideterminant] using
      linearIndependent_bideterminant_ssytFilling (ResidueField v.valuationSubring) N (μ s) (hμ s)
  let L : MvPolynomial σ K →ₗ[K] K := jetPairing.flip F
  obtain ⟨x, hx⟩ := v.exists_le_map_sum_mul_prod_eval P hP
    (fun j ↦ L (∏ s, schurMatrix (μ s) (Z s) (T s) (j s))) U
  let Y (s : S) := Matrix.of fun a b ↦ x s (a, b)
  refine ⟨Y, ?_⟩
  rw [prod_evalVector_mul_eq_sum μ hμ Z]
  have heval (s : S) (j : BoundedSSYT N (μ s)) :
      evalVector (μ s) (hμ s) ((Y s).map ((C (σ := σ)).comp v.valuationSubring.subtype)) j =
        C (eval (x s) (P s j) : K) := by
    rw [evalVector_map, Function.comp_apply, evalVector_apply]
    simp only [Y, Matrix.of_apply, Prod.mk.eta, RingHom.comp_apply,
      ValuationSubring.subtype_apply, P]
  simp only [heval, ← map_prod, mul_comm _ (C _), ← smul_eq_C_mul]
  refine hx.trans (le_of_eq (congrArg v ?_))
  refine Eq.trans ?_ (map_sum L (fun j : ∀ s, BoundedSSYT N (μ s) ↦
    (∏ s, (eval (x s) (P s (j s)) : K)) •
      ∏ s, schurMatrix (μ s) (Z s) (T s) (j s)) Finset.univ).symm
  simp only [map_smul, smul_eq_mul, mul_comm]

end TauCeti.DualWeylModule
