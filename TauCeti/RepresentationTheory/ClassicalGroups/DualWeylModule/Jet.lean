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
residue field, one integral family of directions attains the supremum of the multiplicative
valuations in a fixed row of the Schur-matrix jet. This is the maximum for a nonempty row
and zero for an empty row.

The comparison is `New.exists_norm_schurJet_le_norm_jet_minorProd` in
`grh/src/New/Derivatives/Divisibility/Count.lean` of [lsernau/grh-lean][short-proof]. Here the
semistandard bideterminant basis includes full-height columns, so the determinant factors for
those columns are already included in the evaluations.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Divisibility/Count.lean
-/

public section

open Matrix MvPolynomial IsLocalRing TauCeti TauCeti.DualWeylModule

namespace Valuation

open Classical in
/-- Given a fixed row of Schur jets for polynomial matrices, some integral family of directions
`Y` gives a product of substituted bideterminants whose jet has multiplicative valuation equal
to the supremum in that row (the maximum if nonempty, zero otherwise). The same `Y` therefore
bounds every entry of the row. There is no condition on the formal series `F`. -/
theorem exists_jetPairing_prod_evalVector_eq_sup {K Γ I σ : Type*} [Field K]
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
    simpa only [P, map_prod, map_rename] using linearIndependent_prod_rename
      (fun i U ↦ MvPolynomial.map (residue O) (b i U)) hb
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

end Valuation
