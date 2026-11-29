/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.MvPolynomial.Evaluation.Products
import TauCeti.RingTheory.MvPolynomial.Evaluation.Valuation

/-!
# Detecting Schur-matrix jets by bideterminant jets

A product of substituted bideterminants expands in products of Schur-matrix entries, with
coefficients obtained by evaluating the bideterminants of the direction matrices. These
coefficient polynomials use disjoint blocks of variables at different places. With infinite
residue field, one integral family of directions attains the largest multiplicative valuation
among the entries of a fixed row of the resulting Schur-matrix jet.

The comparison is `New.exists_norm_schurJet_le_norm_jet_minorProd` in
`grh/src/New/Derivatives/Divisibility/Count.lean` of [lsernau/grh-lean][short-proof]. Here the
semistandard bideterminant basis includes full-height columns, so the determinant factors for
those columns are already included in the evaluations.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Divisibility/Count.lean
-/

public section

open Matrix MvPolynomial IsLocalRing

namespace TauCeti.DualWeylModule

open Classical in
/-- Expand a product of evaluations at `Z i * Y i` in the Schur-matrix entries of `Z i`.
The indices of the sum are families of semistandard tableaux, one at each factor. -/
theorem prod_evalVector_mul_eq_sum {R I : Type*} [CommRing R] [Fintype I] {N N' n : ℕ}
    (μ : I → YoungDiagram) (hμ : ∀ i, (μ i).colLen 0 ≤ n)
    (Z : I → Matrix (Fin N') (Fin N) R) (Y : I → Matrix (Fin N) (Fin n) R)
    (T : ∀ i, BoundedSSYT N' (μ i)) :
    (∏ i, evalVector (μ i) (hμ i) (Z i * Y i) (T i)) =
      ∑ U : ∀ i, BoundedSSYT N (μ i),
        (∏ i, evalVector (μ i) (hμ i) (Y i) (U i)) *
          ∏ i, schurMatrix (μ i) (Z i) (T i) (U i) := by
  classical
  simp only [← schurMatrix_mulVec_evalVector, mulVec, dotProduct, Fintype.prod_sum,
    Finset.prod_mul_distrib, mul_comm]

open Classical in
/-- Given a fixed row of the product of Schur matrices of polynomial matrices, some integral
family of directions `Y` gives a product of substituted bideterminants whose jet has
multiplicative valuation equal to the maximum valuation in that row. The same `Y` therefore
bounds every entry of the row. There is no condition on the formal series `F`. -/
theorem exists_valuation_jetPairing_eq_sup {K Γ I σ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] [Fintype I] (v : Valuation K Γ)
    [Infinite (ResidueField v.valuationSubring)] {N N' n : ℕ}
    (μ : I → YoungDiagram) (hμ : ∀ i, (μ i).colLen 0 ≤ n)
    (Z : I → Matrix (Fin N') (Fin N) (MvPolynomial σ K))
    (T : ∀ i, BoundedSSYT N' (μ i)) (F : MvPowerSeries σ K) :
    ∃ Y : I → Matrix (Fin N) (Fin n) v.valuationSubring,
      v (jetPairing (∏ i, evalVector (μ i) (hμ i)
          (Z i * (Y i).map (MvPolynomial.C.comp v.valuationSubring.subtype)) (T i)) F) =
        Finset.univ.sup (fun (U : ∀ i, BoundedSSYT N (μ i)) ↦
          v (jetPairing (∏ i, schurMatrix (μ i) (Z i) (T i) (U i)) F)) := by
  classical
  let O := v.valuationSubring
  let k := ResidueField O
  let : Infinite k := ‹Infinite (ResidueField v.valuationSubring)›
  let b (i : I) (U : BoundedSSYT N (μ i)) := bideterminant O (μ i) (hμ i) (ssytFilling U)
  let P (U : ∀ i, BoundedSSYT N (μ i)) := ∏ i, rename (Sigma.mk i) (b i (U i))
  have hb (i : I) : LinearIndependent k (fun U ↦ MvPolynomial.map (residue O) (b i U)) := by
    simp only [b, map_bideterminant]
    exact linearIndependent_bideterminant_ssytFilling k N (μ i) (hμ i)
  have hP : LinearIndependent k (fun U ↦ MvPolynomial.map (residue O) (P U)) := by
    let E : MvPolynomial (Σ _ : I, Fin N × Fin n) k →ₗ[k]
        (((Σ _ : I, Fin N × Fin n) → k) → k) := LinearMap.pi fun x ↦ (aeval x).toLinearMap
    apply LinearIndependent.of_comp E
    have hE : (E ∘ fun U ↦ MvPolynomial.map (residue O) (P U)) =
        fun U x ↦ eval x (∏ i, rename (Sigma.mk i) (MvPolynomial.map (residue O) (b i (U i)))) := by
      funext U x
      simp only [E, P, Function.comp_apply, LinearMap.pi_apply, AlgHom.toLinearMap_apply,
        aeval_eq_eval, map_prod, map_rename]
    rw [hE]
    exact linearIndependent_eval_prod_rename (K := k) (σ := fun _ ↦ Fin N × Fin n)
      (J := fun i ↦ BoundedSSYT N (μ i)) (fun i U ↦ MvPolynomial.map (residue O) (b i U)) hb
  let c (U : ∀ i, BoundedSSYT N (μ i)) :=
    jetPairing (∏ i, schurMatrix (μ i) (Z i) (T i) (U i)) F
  have hone : MvPolynomial.map (residue O) (1 : MvPolynomial (Σ _ : I, Fin N × Fin n) O) ≠ 0 :=
    by rw [map_one]; exact one_ne_zero
  obtain ⟨x, _, hx⟩ := v.exists_isUnit_eval_and_map_sum_mul_eval_eq_sup
    (σ := Σ _ : I, Fin N × Fin n) (ι := ∀ i, BoundedSSYT N (μ i)) P hP 1 hone c
  let Y (i : I) : Matrix (Fin N) (Fin n) O := Matrix.of fun a b ↦ x ⟨i, (a, b)⟩
  refine ⟨Y, ?_⟩
  have hY (U : ∀ i, BoundedSSYT N (μ i)) :
      (∏ i, evalVector (μ i) (hμ i)
        ((Y i).map (MvPolynomial.C.comp O.subtype)) (U i)) =
        (MvPolynomial.C (eval x (P U) : K) : MvPolynomial σ K) := by
    simp only [evalVector_map, Function.comp_apply]
    rw [← map_prod (MvPolynomial.C.comp O.subtype), RingHom.comp_apply]
    apply congrArg (fun a : O ↦ (MvPolynomial.C (O.subtype a) : MvPolynomial σ K))
    simp only [P, map_prod, eval_rename, evalVector_apply, Y, Matrix.of_apply,
      Function.comp_def, b]
  have hexpand := prod_evalVector_mul_eq_sum μ hμ Z
    (fun i ↦ (Y i).map (MvPolynomial.C.comp O.subtype)) T
  simp only [hY, ← smul_eq_C_mul] at hexpand
  rw [hexpand, map_sum]
  simpa only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, c, mul_comm]
    using hx

end TauCeti.DualWeylModule
