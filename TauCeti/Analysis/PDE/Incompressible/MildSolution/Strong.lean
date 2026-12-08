/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.PDE.Incompressible.MildSolution.LerayHopf
public import TauCeti.Analysis.PDE.Incompressible.StrongSolution
public import TauCeti.Analysis.Sobolev.Homogeneous.Basic
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
import TauCeti.Analysis.PDE.Incompressible.MildSolution.FujitaKato
import TauCeti.Analysis.PDE.Incompressible.ProdiSerrinRegularity

/-!
# Fujita–Kato solutions with initial values in `H¹` are strong

Let `E` have dimension three, let `ν > 0` and let `u₀ ∈ H¹_σ(E)`. The Fujita–Kato solution with
initial value `u₀` is a strong solution of the Navier–Stokes equations
(`TauCeti.IsNavierStokesStrongSolution`): its gradient lies in `L^∞(0, T; L²)` and its Laplacian in
`L²(0, T; L²)`. It exists, and is strong, on `(0, T)` whenever `T ‖∇u₀‖₂⁴ ≤ c ν³` for an absolute
constant `c > 0`, and on `(0, T)` for every `T` when `‖u₀‖₂ ‖∇u₀‖₂ ≤ c ν²`. The two existence
statements and their smallness conditions are the Fujita–Kato existence theorems
`TauCeti.exists_memLp_four_isNavierStokesMildSolutionAE_of_mul_pow_four_le` and
`TauCeti.exists_memLp_four_isNavierStokesMildSolutionAE_of_enorm_mul_le`; this file shows that
their solutions are strong.

A Fujita–Kato solution agrees with a weak solution
(`TauCeti.IsNavierStokesMildSolutionAE.exists_isNavierStokesWeakSolution`) in the Prodi–Serrin
class `L⁴(0, T; L⁶)`, so it is strong by the regularity theorem
`TauCeti.IsNavierStokesWeakSolution.isNavierStokesStrongSolution_of_memLp`, which compares the
solution with its translates.

## Main declarations

* `TauCeti.IsNavierStokesMildSolutionAE.exists_isNavierStokesStrongSolution`: a Fujita–Kato
  solution with initial value in `H¹_σ` agrees at almost every time with a strong solution.
* `TauCeti.exists_isNavierStokesStrongSolution_of_mul_pow_four_le`: strong solutions on `(0, T)`
  whenever `T ‖∇u₀‖₂⁴ ≤ c ν³`.
* `TauCeti.exists_isNavierStokesStrongSolution_of_enorm_mul_le`: strong solutions on `(0, T)` for
  every `T` when `‖u₀‖₂ ‖∇u₀‖₂ ≤ c ν²`.

## References

* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of Sur le mouvement d'un liquide visqueux emplissant l'espace*, arXiv:1708.09787,
  Section 3 (Leray's strong solutions).
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Module Set TopologicalSpace SolenoidalW1p
open scoped ENNReal NNReal
open WeakDerivStep (sobolevEmbeddingTopL memLp_four_sobolevEmbeddingTopL)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
  [ENNReal.HolderTriple r r p] {ν T : ℝ}
  {u : ℝ → WeakDerivStep volume ⊤ 2
    (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))}

namespace IsNavierStokesMildSolutionAE

variable {hr : r ≠ ∞} {hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹}

/-- **Fujita–Kato solutions with initial values in `H¹_σ` are strong.** Let `E` have dimension
three, so that `r = 6` and `p = 3`, and let `ν > 0` and `T > 0`. A path `u ∈ L⁴(0, T; H¹)` whose
image in `Lʳ` is a mild solution on `(0, T)` with initial datum `u₀ ∈ H¹_σ(E)` agrees at almost
every time with a strong solution `v` with no force and initial value `u₀`. -/
theorem exists_isNavierStokesStrongSolution (hE : finrank ℝ E = 3) (hν : 0 < ν) (hT : 0 < T)
    {u₀ : SolenoidalW1p E 2 (volume : Measure E)}
    (hu : IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T
      (toLpL E 2 volume u₀ : Lp E 2 (volume : Measure E))
      (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)))
    (hu' : MemLp u 4 (volume.restrict (Ioo 0 T))) :
    ∃ v : ℝ → SolenoidalW1p E 2 (volume : Measure E),
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), subtypeₗᵢ E 2 volume (v t) = u t) ∧
      IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume u₀) 0 T v := by
  have hd := finrank_mem_Icc_of_finrank_eq_three hE
  obtain ⟨v, hvu, hv⟩ := hu.exists_isNavierStokesWeakSolution hE hν hT hu'
  exact ⟨v, hvu, hv.isNavierStokesStrongSolution_of_memLp hd
    (finrank_lt_of_finrank_eq_three hE hr hexp) (two_div_four_add_finrank_div_eq_one hE hr hexp)
    hν hT (memLp_four_sobolevEmbeddingTopL hu')
    (ae_coeFn_toLpL_ae_eq_sobolevEmbeddingTopL (hr := hr) (hexp := hexp) hvu)⟩

end IsNavierStokesMildSolutionAE

variable (E p r) in
/-- **Strong solutions for initial values in `H¹_σ`.** Let `E` have dimension three, so that
`r = 6` and `p = 3`. There is a constant `c > 0`, independent of `ν`, `u₀` and `T`, with the
following property. Let `ν > 0`, `T > 0` and `u₀ ∈ H¹_σ(E)` with `T |u₀|⁴_{\dot H^1} ≤ c ν³`.
Then there is a Fujita–Kato solution `u ∈ L⁴(0, T; H¹)` with initial datum `u₀`, given by
`TauCeti.exists_memLp_four_isNavierStokesMildSolutionAE_of_mul_pow_four_le`, and it agrees at almost
every time with a strong solution on `(0, T)` with no force and initial value `u₀`. -/
theorem exists_isNavierStokesStrongSolution_of_mul_pow_four_le (hE : finrank ℝ E = 3)
    (hr : r ≠ ∞) (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    ∃ c, 0 < c ∧ ∀ ⦃ν : ℝ⦄, 0 < ν → ∀ (u₀ : SolenoidalW1p E 2 (volume : Measure E)) (T : ℝ),
      0 < T → ENNReal.ofReal T * Lp.eHomogeneousSobolevNorm
        ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume
          (toLpL E 2 volume u₀ : Lp E 2 (volume : Measure E))) 1 ^ 4 ≤
          ENNReal.ofReal (c * ν ^ 3) →
      ∃ u : ℝ → WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))),
        MemLp u 4 (volume.restrict (Ioo 0 T)) ∧
        IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T
          (toLpL E 2 volume u₀ : Lp E 2 (volume : Measure E))
          (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)) ∧
        ∃ v : ℝ → SolenoidalW1p E 2 (volume : Measure E),
          (∀ᵐ t ∂volume.restrict (Ioo 0 T), subtypeₗᵢ E 2 volume (v t) = u t) ∧
          IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume u₀) 0 T v := by
  obtain ⟨c, hc, h⟩ :=
    exists_memLp_four_isNavierStokesMildSolutionAE_of_mul_pow_four_le E p r hE hr hexp
  refine ⟨c, hc, fun ν hν u₀ T hT hsmall ↦ ?_⟩
  obtain ⟨u, hu', hu, -⟩ := h hν _ T hsmall
  exact ⟨u, hu', hu, hu.exists_isNavierStokesStrongSolution hE hν hT hu'⟩

variable (E p r) in
/-- **Global strong solutions for initial values in `H¹_σ`.** Let `E` have dimension three, so that
`r = 6` and `p = 3`. There is a constant `c > 0`, independent of `ν`, `u₀` and `T`, such that for
every `ν > 0`, every `u₀ ∈ H¹_σ(E)` with `‖u₀‖₂ |u₀|_{\dot H^1} ≤ c ν²` and every `T > 0` there is a
Fujita–Kato solution `u ∈ L⁴(0, T; H¹)` with initial datum `u₀`, given by
`TauCeti.exists_memLp_four_isNavierStokesMildSolutionAE_of_enorm_mul_le`, and it agrees at almost
every time with a strong solution on `(0, T)` with no force and initial value `u₀`. -/
theorem exists_isNavierStokesStrongSolution_of_enorm_mul_le (hE : finrank ℝ E = 3)
    (hr : r ≠ ∞) (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    ∃ c, 0 < c ∧ ∀ ⦃ν : ℝ⦄, 0 < ν → ∀ u₀ : SolenoidalW1p E 2 (volume : Measure E),
      ‖(toLpL E 2 volume u₀ : Lp E 2 (volume : Measure E))‖ₑ * Lp.eHomogeneousSobolevNorm
        ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume
          (toLpL E 2 volume u₀ : Lp E 2 (volume : Measure E))) 1 ≤
          ENNReal.ofReal (c * ν ^ 2) →
      ∀ T : ℝ, 0 < T → ∃ u : ℝ → WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))),
        MemLp u 4 (volume.restrict (Ioo 0 T)) ∧
        IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T
          (toLpL E 2 volume u₀ : Lp E 2 (volume : Measure E))
          (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)) ∧
        ∃ v : ℝ → SolenoidalW1p E 2 (volume : Measure E),
          (∀ᵐ t ∂volume.restrict (Ioo 0 T), subtypeₗᵢ E 2 volume (v t) = u t) ∧
          IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume u₀) 0 T v := by
  obtain ⟨c, hc, h⟩ :=
    exists_memLp_four_isNavierStokesMildSolutionAE_of_enorm_mul_le E p r hE hr hexp
  refine ⟨c, hc, fun ν hν u₀ hsmall T hT ↦ ?_⟩
  obtain ⟨u, hu', hu, -⟩ := h hν _ hsmall T
  exact ⟨u, hu', hu, hu.exists_isNavierStokesStrongSolution hE hν hT hu'⟩

end TauCeti
