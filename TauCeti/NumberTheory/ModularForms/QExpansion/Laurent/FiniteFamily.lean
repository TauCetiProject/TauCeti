/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent

/-! # Common Laurent cutoffs for finite families and pole-cleared convergence -/

public noncomputable section
open Asymptotics Filter Function UpperHalfPlane
open scoped Manifold Topology
namespace TauCeti.UpperHalfPlane

/-- A finite family of scalar cusp expansions has a common finite lower cutoff. -/
theorem exists_laurentQExpansion_cutoff {ι : Type*} [Finite ι] (w : ℝ) (f : ι → ℍ → ℂ) :
    ∃ K : ℕ, ∀ i n, n < -(K : ℤ) → (laurentQExpansion w (f i)).coeff n = 0 := by
  classical
  let := Fintype.ofFinite ι
  choose k hk using fun i ↦ exists_neg_le_meromorphicOrderAt_cuspFunction w (f i)
  let K := Finset.univ.sup k
  refine ⟨K, fun i n hn ↦ laurentQExpansion_coeff_eq_zero_of_lt_neg (k := K) ?_ hn⟩
  refine le_trans ?_ (hk i)
  exact WithTop.coe_le_coe.mpr (by
    have hki : k i ≤ K := Finset.le_sup (Finset.mem_univ i)
    omega)

/-- After clearing the finite cusp pole, the shifted Laurent partial sums converge locally
uniformly on a disk to the pole-cleared scalar cusp function. -/
theorem exists_tendstoLocallyUniformlyOn_poleCleared_laurentQExpansion
    (w : ℝ) (f : ℍ → ℂ) (hw : 0 < w)
    (hmer : MeromorphicAt (cuspFunction w f) 0) :
    ∃ (k : ℕ) (R : ENNReal), 0 < R ∧
      TendstoLocallyUniformlyOn
        (fun n ↦ (FormalMultilinearSeries.ofScalars ℂ fun m ↦
          (laurentQExpansion w f).coeff ((m : ℤ) - k)).partialSum n)
        (cuspFunction w fun z ↦ Function.Periodic.qParam w z ^ k *
          f z) atTop (Metric.eball 0 R) := by
  obtain ⟨k, hk⟩ := UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction w f
  have han : AnalyticAt ℂ (cuspFunction w fun z ↦
      Function.Periodic.qParam w z ^ k * f z) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hmer hk
  have hp := UpperHalfPlane.hasFPowerSeriesAt_cuspFunction han
  have hseries : (FormalMultilinearSeries.ofScalars ℂ fun m ↦
      (qExpansion w fun z ↦ Function.Periodic.qParam w z ^ k * f z).coeff m) =
      FormalMultilinearSeries.ofScalars ℂ (fun m ↦
        (laurentQExpansion w f).coeff ((m : ℤ) - k)) := by
    congr 1
    funext m
    exact (UpperHalfPlane.laurentQExpansion_coeff_natCast_sub hw hmer hk m).symm
  rw [hseries] at hp
  obtain ⟨R, hR⟩ := hp
  refine ⟨k, R, hR.r_pos, ?_⟩
  simpa using hR.tendstoLocallyUniformlyOn

end TauCeti.UpperHalfPlane
