/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MultiPlace
import TauCeti.RingTheory.MvPolynomial.Evaluation.Valuation

/-!
# Testing Schur jets on products of bideterminants

A product of Schur entries, one for each variable block, can be tested by a
product of bideterminants in which the polynomial matrices are multiplied on the right by
integral matrices. For a fixed tuple of row tableaux and a formal series, a single test
bounds the multiplicative valuations of the jets of all products of Schur entries in those
rows. Full-height columns can be kept in the tableaux; their determinant factors are then
part of the evaluation vector.

This is the Schur-to-bideterminant comparison of `New.exists_norm_schurJet_le_norm_jet_minorProd`
in [grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Divisibility/Count.lean),
using semistandard bideterminants and the multiplicative valuation directly.
-/

public section

open IsLocalRing MvPolynomial

namespace TauCeti.DualWeylModule

open Classical in
/-- For a fixed tuple of row tableaux and a formal series, one tuple of integral test matrices
bounds the multiplicative valuations of the jets along all products of Schur entries in those
rows. The bounding jet is along the product of bideterminants obtained by multiplying the
polynomial matrices on the right by the test matrices. -/
theorem exists_valuation_jetPairing_prod_schurMatrix_le_valuation_jetPairing_prod_evalVector
    {K Γ S σ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] [Fintype S] (v : Valuation K Γ)
    [Infinite (ResidueField v.valuationSubring)] {N N' n : ℕ}
    (μ : S → YoungDiagram) (hμ : ∀ s, (μ s).colLen 0 ≤ n)
    (Z : S → Matrix (Fin N') (Fin N) (MvPolynomial σ K)) (F : MvPowerSeries σ K)
    (T : ∀ s, BoundedSSYT N' (μ s)) :
    ∃ Y : S → Matrix (Fin N) (Fin n) v.valuationSubring,
      ∀ U : ∀ s, BoundedSSYT N (μ s),
        v (jetPairing (∏ s, schurMatrix (μ s) (Z s) (T s) (U s)) F) ≤
          v (jetPairing (∏ s, evalVector (μ s) (hμ s)
            (Z s * (Y s).map (C.comp v.valuationSubring.subtype)) (T s)) F) := by
  let Q (j : ∀ s, BoundedSSYT N (μ s)) :=
    ∏ s, rename (Sigma.mk s) (bideterminant v.valuationSubring (μ s) (hμ s) (ssytFilling (j s)))
  have hQ : LinearIndependent (ResidueField v.valuationSubring)
      (fun j ↦ MvPolynomial.map (residue v.valuationSubring) (Q j)) := by
    simpa only [Q, map_prod, map_rename, map_bideterminant] using
      linearIndependent_prod_rename_bideterminant_ssytFilling (R := ResidueField v.valuationSubring)
        (fun _ ↦ N) (fun _ ↦ n) μ hμ
  let c (j : ∀ s, BoundedSSYT N (μ s)) :=
    jetPairing (∏ s, schurMatrix (μ s) (Z s) (T s) (j s)) F
  obtain ⟨x, _, hx⟩ := v.exists_isUnit_eval_and_map_sum_mul_eval_eq_sup Q hQ 1 (by simp) c
  simp only [Q, map_prod, eval_rename] at hx
  push_cast at hx
  let Y (s : S) := Matrix.of fun a b ↦ x ⟨s, (a, b)⟩
  refine ⟨Y, fun U ↦ ?_⟩
  rw [← congrFun (kroneckerPi_schurMatrix_mulVec_prod_evalVector hμ Z
    (fun s ↦ (Y s).map (C.comp v.valuationSubring.subtype))) T]
  have heval (s : S) (j : BoundedSSYT N (μ s)) :
      evalVector (μ s) (hμ s) ((Y s).map ((C (σ := σ)).comp v.valuationSubring.subtype)) j =
        C (eval (x ∘ Sigma.mk s)
          (bideterminant v.valuationSubring (μ s) (hμ s) (ssytFilling j)) : K) := by
    rw [evalVector_map, Function.comp_apply, evalVector_apply]
    simp only [Y, Matrix.of_apply, Prod.mk.eta, RingHom.comp_apply,
      ValuationSubring.subtype_apply, Function.comp_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerPi_apply, heval, ← map_prod,
    mul_comm _ (C _), ← smul_eq_C_mul]
  have hU := Finset.le_sup (f := fun j ↦ v (c j)) (Finset.mem_univ U)
  rw [← hx] at hU
  refine hU.trans (le_of_eq (congrArg v ?_))
  conv_rhs => rw [← LinearMap.flip_apply, map_sum]
  simp only [map_smul, smul_eq_mul, LinearMap.flip_apply, c, mul_comm]

end TauCeti.DualWeylModule
