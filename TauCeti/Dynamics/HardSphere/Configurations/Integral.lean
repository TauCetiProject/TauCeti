/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Dynamics.HardSphere.Configurations
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Integrals of product densities over the hard-core set

Let `f : X × V → [0, ∞]` be a one-particle density. The integral of `∏ᵢ f (zᵢ)` over the closed
hard-core set of `N` spheres of diameter `ε` is

* `1` for `N = 0` and `∫ f` for `N = 1` (`HardSphere.setLIntegral_hardCoreSet_zero`,
  `HardSphere.setLIntegral_hardCoreSet_one`), for every `f`;
* at most `(∫ f) ^ N` (`HardSphere.setLIntegral_hardCoreSet_prod_le`), with equality for `ε ≤ 0`
  (`HardSphere.setLIntegral_hardCoreSet_prod_of_nonpos`), for an almost everywhere measurable `f`
  and σ-finite volumes.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace HardSphere

variable {X V : Type*} [PseudoMetricSpace X] [MeasureSpace X] [MeasureSpace V] {ε : ℝ}
  {f : X × V → ℝ≥0∞}

/-- The integral of the empty product over the configurations without particles. -/
theorem setLIntegral_hardCoreSet_zero (ε : ℝ) (f : X × V → ℝ≥0∞) :
    ∫⁻ Z in hardCoreSet ε 0, ∏ i, f (Z i) = 1 := by
  simp [hardCoreSet_eq_univ_of_le_one, Measure.volume_pi_eq_dirac Fin.elim0]

/-- The integral of the density over the configurations of one particle. -/
theorem setLIntegral_hardCoreSet_one (ε : ℝ) (f : X × V → ℝ≥0∞) :
    ∫⁻ Z in hardCoreSet ε 1, ∏ i, f (Z i) = ∫⁻ z, f z := by
  rw [hardCoreSet_eq_univ_of_le_one le_rfl, Measure.restrict_univ]
  have h := (volume_preserving_funUnique (Fin 1) (X × V)).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) f
  rw [Subsingleton.elim Unique.fintype (Fin.fintype 1)] at h
  simpa [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero] using h

variable [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure V)]

/-- For `ε ≤ 0` the integral of the product density `∏ᵢ f (zᵢ)` over the hard-core set is
`(∫ f) ^ N`. -/
theorem setLIntegral_hardCoreSet_prod_of_nonpos (hf : AEMeasurable f) (hε : ε ≤ 0) (N : ℕ) :
    ∫⁻ Z in hardCoreSet ε N, ∏ i, f (Z i) = (∫⁻ z, f z) ^ N := by
  rw [hardCoreSet_eq_univ_of_nonpos hε, Measure.restrict_univ, volume_pi,
    TauCeti.lintegral_fintype_prod_eq_prod₀ _ fun _ ↦ hf]
  simp

/-- The integral of the product density `∏ᵢ f (zᵢ)` over the hard-core set is at most
`(∫ f) ^ N`. -/
theorem setLIntegral_hardCoreSet_prod_le (hf : AEMeasurable f) (ε : ℝ) (N : ℕ) :
    ∫⁻ Z in hardCoreSet ε N, ∏ i, f (Z i) ≤ (∫⁻ z, f z) ^ N := by
  rw [← setLIntegral_hardCoreSet_prod_of_nonpos hf le_rfl N,
    hardCoreSet_eq_univ_of_nonpos le_rfl, Measure.restrict_univ]
  exact setLIntegral_le_lintegral _ _

end HardSphere
