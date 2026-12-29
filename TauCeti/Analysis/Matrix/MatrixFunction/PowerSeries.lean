/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.Analytic.SeriesJet
public import TauCeti.LinearAlgebra.Matrix.PrimaryFunction.Basic
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.LinearAlgebra.Matrix.Block.Polynomial
import TauCeti.LinearAlgebra.Matrix.JordanBlock.JordanForm
import TauCeti.LinearAlgebra.Matrix.PrimaryFunction.Block
import TauCeti.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Power series of matrices

For a series with coefficients `a` and centre `α`, the normalized terms of its differentiated
series at `μ` are `seriesHasseDerivTerm a α μ j k`. A matrix series is summable exactly when these
scalar series are summable at each eigenvalue for each derivative order below its Jordan index.
Its sum is the primary function of the jet of the scalar sums. For complex matrices, all the
differentiated series are summable strictly inside the scalar radius. On the boundary only the
highest required derivative at each eigenvalue needs to be tested.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, Thm. 4.7.
* [lean-NASC](https://github.com/bjbraams/lean-NASC/blob/92a6dba/NASC/MatrixFunctions.lean)
  formalizes the Jordan-block summability criterion as `NASC.summable_smul_pow_jordanBlock_iff`.
  The independent proof here uses polynomial evaluation and the existing Jordan-block
  Hasse derivative formula.
-/

public section

open scoped ENNReal Topology
open Filter Matrix Polynomial SummationFilter

namespace TauCeti

private theorem aeval_seriesMonomial_jordanBlock_apply {𝕜 : Type*} [CommRing 𝕜]
    (a : ℕ → 𝕜) (α μ : 𝕜) (k : ℕ)
    {m : ℕ} (i j : Fin m) :
    aeval (jordanBlock m μ) (C (a k) * (X - C α) ^ k) i j =
      if i ≤ j then seriesHasseDerivTerm a α μ ((j : ℕ) - i) k else 0 := by
  have hshift : taylor μ (C (a k) * (X - C α) ^ k) =
      C (a k) * taylor (μ - α) (X ^ k) := by
    rw [taylor_X_pow]
    simp only [taylor_mul, taylor_C, taylor_pow, LinearMap.map_sub, taylor_X, add_sub_assoc, C_sub]
  rw [aeval_jordanBlock_apply_hasseDeriv, ← taylor_coeff, hshift]
  simp only [coeff_C_mul, taylor_coeff, ← monomial_one_right_eq_X_pow, hasseDeriv_monomial,
    eval_monomial, mul_one, seriesHasseDerivTerm_def, mul_assoc]

private theorem summable_aeval_seriesMonomial_jordanBlock_iff {𝕜 : Type*} [CommRing 𝕜]
    [TopologicalSpace 𝕜] (a : ℕ → 𝕜) (α μ : 𝕜) (m : ℕ)
    (L : SummationFilter ℕ) :
    Summable (fun k ↦ aeval (jordanBlock m μ) (C (a k) * (X - C α) ^ k)) L ↔
      ∀ j < m, Summable (seriesHasseDerivTerm a α μ j) L := by
  rw [Matrix.summable_iff]
  simp only [aeval_seriesMonomial_jordanBlock_apply]
  refine ⟨fun h j hj ↦ ?_, fun h i j ↦ ?_⟩
  · have hm : 0 < m := by omega
    simpa using h ⟨0, hm⟩ ⟨j, hj⟩
  · split_ifs with hij
    · exact h _ (by omega)
    · exact summable_zero

private theorem hasSum_aeval_seriesMonomial_jordanBlock {𝕜 : Type*}
    [Field 𝕜] [TopologicalSpace 𝕜] [CharZero 𝕜] (a : ℕ → 𝕜) (α μ : 𝕜) (m : ℕ)
    {L : SummationFilter ℕ} (h : ∀ j < m, Summable (seriesHasseDerivTerm a α μ j) L) :
    HasSum (fun k ↦ aeval (jordanBlock m μ) (C (a k) * (X - C α) ^ k))
      (jetToeplitz m (seriesJet a α L μ)) L := by
  rw [Matrix.hasSum_iff]
  intro i j
  simp only [aeval_seriesMonomial_jordanBlock_apply, jetToeplitz_apply]
  split_ifs
  · exact (h _ (by omega)).hasSum_seriesJet
  · exact hasSum_zero

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem exists_jordanForm_series {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜]
    [DecidableEq 𝕜] (a : ℕ → 𝕜) (α : 𝕜) (A : Matrix n n 𝕜) :
    ∃ (p : ℕ) (m : Fin p → ℕ) (μ : Fin p → 𝕜)
      (e : Matrix (Σ i, Fin (m i)) (Σ i, Fin (m i)) 𝕜 ≃ₐ[𝕜] Matrix n n 𝕜),
      (∀ i, 0 < m i) ∧ A = e (blockDiagonal' fun i ↦ jordanBlock (m i) (μ i)) ∧
        (∀ ν, jordanIndex A ν = (Finset.univ.filter fun i ↦ μ i = ν).sup m) ∧
        ∀ k, a k • (A - α • 1) ^ k =
          e (blockDiagonal' fun i ↦
            aeval (jordanBlock (m i) (μ i)) (C (a k) * (X - C α) ^ k)) := by
  obtain ⟨p, m, μ, reindexing, Z, ⟨u, rfl⟩, hm, hA, hi⟩ := Matrix.exists_jordanForm A
  let c := MulSemiringAction.toAlgEquiv 𝕜 (Matrix n n 𝕜) (ConjAct.toConjAct u)
  let e := (reindexAlgEquiv 𝕜 𝕜 reindexing).trans c
  have hform : A = e (blockDiagonal' fun i ↦ jordanBlock (m i) (μ i)) := by
    simpa only [e, AlgEquiv.trans_apply, coe_reindexAlgEquiv, c, MulSemiringAction.toAlgEquiv_apply,
      ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, coe_units_inv] using hA
  refine ⟨p, m, μ, e, hm, hform, hi, fun k ↦ ?_⟩
  rw [← aeval_blockDiagonal', ← aeval_algHom_apply, ← hform]
  simp only [map_mul, map_pow, map_sub, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    Algebra.smul_mul_assoc, one_mul]

/-- The matrix series is summable with respect to `L` exactly when the corresponding scalar
derivative series are summable at each eigenvalue for every order below its Jordan index. -/
theorem summable_smul_sub_pow_iff_forall_lt_jordanIndex {𝕜 : Type*}
    [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [IsAlgClosed 𝕜] (a : ℕ → 𝕜) (α : 𝕜)
    (A : Matrix n n 𝕜) (L : SummationFilter ℕ) :
    Summable (fun k ↦ a k • (A - α • 1) ^ k) L ↔
      ∀ μ ∈ spectrum 𝕜 A, ∀ j < jordanIndex A μ, Summable (seriesHasseDerivTerm a α μ j) L := by
  classical
  obtain ⟨p, m, μ, e, hm, _, hindex, hterm⟩ := exists_jordanForm_series a α A
  let E := e.toLinearEquiv.toContinuousLinearEquivOfIsModuleTopology
  have he (B) : e B = E B := by
    simp only [E, LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology,
      AlgEquiv.coe_toLinearEquiv]
  simp only [hterm, he, E.summable, summable_matrix_blockDiagonal', Pi.summable,
    summable_aeval_seriesMonomial_jordanBlock_iff]
  have hle (i : Fin p) : m i ≤ jordanIndex A (μ i) := by
    rw [hindex]
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  refine ⟨fun h ν _ j hj ↦ ?_, fun h i j hj ↦ ?_⟩
  · obtain ⟨i, hi, hji⟩ := Finset.lt_sup_iff.mp (by simpa only [hindex] using hj)
    rw [← (Finset.mem_filter.mp hi).2]
    exact h i j hji
  · have hi := (hm i).trans_le (hle i)
    exact h _ ((jordanIndex_pos_iff A (μ i)).mp hi) j (hj.trans_le (hle i))

/-- If the matrix series is `L`-summable, its sum is the primary function of the corresponding
scalar jet. This applies both to unconditional summation and to ordinary partial sums. -/
theorem hasSum_smul_sub_pow {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    [IsAlgClosed 𝕜] [CharZero 𝕜] (a : ℕ → 𝕜) (α : 𝕜) (A : Matrix n n 𝕜)
    {L : SummationFilter ℕ} (h : Summable (fun k ↦ a k • (A - α • 1) ^ k) L) :
    HasSum (fun k ↦ a k • (A - α • 1) ^ k) (primaryFunction A (seriesJet a α L)) L := by
  classical
  obtain ⟨p, m, μ, e, _, hA, _, hterm⟩ := exists_jordanForm_series a α A
  simp only [hterm] at h ⊢
  let E := e.toLinearEquiv.toContinuousLinearEquivOfIsModuleTopology
  have he (B) : e B = E B := by
    simp only [E, LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology,
      AlgEquiv.coe_toLinearEquiv]
  rw [hA, primaryFunction_algEquiv, primaryFunction_blockDiagonal']
  simp only [he, E.summable, summable_matrix_blockDiagonal', Pi.summable] at h
  simp only [he, E.hasSum', primaryFunction_jordanBlock]
  apply HasSum.matrix_blockDiagonal'
  refine Pi.hasSum.mpr fun i ↦ hasSum_aeval_seriesMonomial_jordanBlock a α (μ i) (m i) ?_
  exact (summable_aeval_seriesMonomial_jordanBlock_iff a α (μ i) (m i) L).mp (h i)

/-- If the ordinary partial sums of the matrix series converge, they tend to the primary
function of the jet formed from the ordinary scalar derivative sums. -/
theorem tendsto_sum_smul_sub_pow {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    [IsAlgClosed 𝕜] [CharZero 𝕜] (a : ℕ → 𝕜) (α : 𝕜) (A : Matrix n n 𝕜)
    (h : ∃ S, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k • (A - α • 1) ^ k) atTop (𝓝 S)) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k • (A - α • 1) ^ k) atTop
      (𝓝 (primaryFunction A (seriesJet a α (conditional ℕ)))) :=
  hasSum_conditional_nat_iff.mp
    (hasSum_smul_sub_pow a α A (summable_conditional_nat_iff.mpr h))

private theorem summable_smul_sub_pow_iff_radius (a : ℕ → ℂ) (α : ℂ) (A : Matrix n n ℂ)
    {L : SummationFilter ℕ} [L.LeAtTop]
    (hzero : ∀ μ, Summable (seriesHasseDerivTerm a α μ 0) L →
      Tendsto (seriesHasseDerivTerm a α μ 0) atTop (𝓝 0))
    (hdown : ∀ μ j, Summable (seriesHasseDerivTerm a α μ (j + 1)) L →
      Summable (seriesHasseDerivTerm a α μ j) L) :
    Summable (fun k ↦ a k • (A - α • 1) ^ k) L ↔
      ∀ μ ∈ spectrum ℂ A,
        ‖μ - α‖ₑ < (FormalMultilinearSeries.ofScalars ℂ a).radius ∨
          (‖μ - α‖ₑ = (FormalMultilinearSeries.ofScalars ℂ a).radius ∧
            Summable (seriesHasseDerivTerm a α μ (jordanIndex A μ - 1)) L) := by
  rw [summable_smul_sub_pow_iff_forall_lt_jordanIndex]
  refine forall_congr' fun μ ↦ imp_congr_right fun hμ ↦ ?_
  have hpos := (jordanIndex_pos_iff A μ).mpr hμ
  refine ⟨fun h ↦ ?_, fun h j hj ↦ ?_⟩
  · have ht := (hzero μ (h 0 hpos)).congr (seriesHasseDerivTerm_zero_order a α μ)
    have hle := ht.le_radius_ofScalars
    exact hle.lt_or_eq.imp_right fun heq ↦ ⟨heq, h _ (by omega)⟩
  · rcases h with hr | ⟨_, hs⟩
    · exact (summable_seriesHasseDerivTerm_of_lt_radius a hr j).mono_filter L.le_atTop
    · exact Nat.decreasingInduction' (motive := fun k ↦ Summable (seriesHasseDerivTerm a α μ k) L)
        (fun k _ _ ↦ hdown μ k) (by omega) hs

/-- The matrix power series is summable exactly when every eigenvalue is either strictly inside
the scalar radius or on its boundary with a summable derivative series of order one less than
the eigenvalue's Jordan index. The derivative terms are normalized by a constant factorial,
which does not affect summability. -/
theorem summable_smul_sub_pow_iff (a : ℕ → ℂ) (α : ℂ) (A : Matrix n n ℂ) :
    Summable (fun k ↦ a k • (A - α • 1) ^ k) ↔
      ∀ μ ∈ spectrum ℂ A,
        ‖μ - α‖ₑ < (FormalMultilinearSeries.ofScalars ℂ a).radius ∨
          (‖μ - α‖ₑ = (FormalMultilinearSeries.ofScalars ℂ a).radius ∧
            Summable (seriesHasseDerivTerm a α μ (jordanIndex A μ - 1))) :=
  summable_smul_sub_pow_iff_radius a α A
    (fun _ h ↦ h.tendsto_atTop_zero) (fun _ _ h ↦ h.seriesHasseDerivTerm_of_succ)

/-- Ordinary partial sums converge exactly when each eigenvalue is either strictly inside the
scalar radius or on its boundary with convergent scalar partial sums for the derivative of
order one less than its Jordan index. In the boundary condition the scalar partial sums are
expressed using `SummationFilter.conditional`. -/
theorem tendsto_sum_smul_sub_pow_iff (a : ℕ → ℂ) (α : ℂ) (A : Matrix n n ℂ) :
    (∃ S, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k • (A - α • 1) ^ k) atTop (𝓝 S)) ↔
      ∀ μ ∈ spectrum ℂ A,
        ‖μ - α‖ₑ < (FormalMultilinearSeries.ofScalars ℂ a).radius ∨
          (‖μ - α‖ₑ = (FormalMultilinearSeries.ofScalars ℂ a).radius ∧
            Summable (seriesHasseDerivTerm a α μ (jordanIndex A μ - 1)) (conditional ℕ)) := by
  exact summable_conditional_nat_iff.symm.trans (summable_smul_sub_pow_iff_radius a α A
    (fun _ h ↦ h.tendsto_atTop_zero_of_conditional)
    (fun _ _ h ↦ h.conditional_seriesHasseDerivTerm_of_succ))

end TauCeti
