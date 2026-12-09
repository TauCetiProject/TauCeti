/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Graph.Patch
public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.GlobalEstimate
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
import TauCeti.Analysis.InnerProductSpace.ReifenbergFlat
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.Analysis.PDE.Ellipticity.Integral
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.ZeroOrderShift.Basic
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Global `W^{1,p}` regularity on a `C¹` domain for coefficients of vanishing mean oscillation

Let `2 < p < ∞`, let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary
(`Set.HasC1GraphBoundary`), and let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, uniformly
elliptic with constants `λ, Λ`, neither symmetric nor continuous. This file proves that every weak
solution `u ∈ H¹₀(Ω)` of

`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` in `Ω`, `u = 0` on `∂Ω`,

with `G ∈ Lᵖ(Ω)` has its gradient in `Lᵖ(Ω)`, with an estimate that depends on the coefficients only
through `λ`, `Λ` and their VMO modulus. There are constants `C` and `δ > 0`, depending only on `n`,
`p`, `λ` and `Λ`, and a radius `R > 0`, depending moreover on `Ω`, such that if the VMO modulus of
the operators `a(x)` at the scale `r₀` is at most `δ`, then

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, min r₀ R)|)^(1/2)) ‖G‖_{Lᵖ(Ω)}`

(`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph`). So one
constant serves every coefficient field whose VMO modulus at a common scale `r₀` is below the
threshold. Nothing is assumed about the integrability of `∇u` beyond `L²`: the membership
`∇u ∈ Lᵖ(Ω)` is part of the conclusion. A coefficient field of vanishing mean oscillation has such a
scale, so for each such field there is a constant `C` with `‖∇u‖_{Lᵖ(Ω)} ≤ C ‖G‖_{Lᵖ(Ω)}`
(`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_memVMO_of_contDiff_graph`).

This is the counterpart for coefficients of vanishing mean oscillation of the theorem for
coefficients continuous up to the boundary,
`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph`, and the
global counterpart of the interior regularity theorem
`TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le`. It is the regularity
statement that the duality argument for the exponents `1 < p < 2` needs: there the adjoint problem,
whose coefficient `aᵀ` has the same VMO modulus, is solved in `H¹₀(Ω)` and its solution must be
shown to have a gradient in the dual exponent.

## The argument

The theorem of Byun and Wang on Reifenberg-flat domains
(`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat`) gives the estimate with
`C` and a flatness threshold `δ'`, both depending only on `n`, `p`, `λ` and `Λ`, for coefficients
whose mean oscillation relative to `Ω` is at most `δ' λ` on every ball of radius at most the
flatness scale. Put `δ = δ' λ`.

* **Flatness.** A domain with `C¹` graph boundary and compact frontier is `(δ', R)`-Reifenberg flat
  for some `R > 0` (`Set.HasC1GraphBoundary.exists_isReifenbergFlat`), hence `(δ', min r₀ R)`-flat.
* **Oscillation.** On a ball of radius at most `r₀`, the average of `a` is a constant matrix,
  elliptic with the constants of `a`, from which `a` deviates in mean by at most the VMO modulus of
  `a` at the scale `r₀`
  (`TauCeti.PDE.exists_uniformlyEllipticOn_const_and_setAverage_le_of_vmoModulus_le`).
  Restricting the deviation to `Ω` only decreases its average
  (`TauCeti.PDE.forall_exists_uniformlyEllipticOn_and_setAverage_le_of_vmoModulus_le`).
* **The weak equation.** Tested against test functions, it holds against all of `H¹₀(Ω)` by density
  (`TauCeti.PDE.forall_energyFormH1_restrictL_eq_inner`), which is the form the theorem of Byun and
  Wang takes.

## References

* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm.
  Pure Appl. Math. **57** (2004), 1283–1310, Theorem 1.5.
* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475.
* G. Di Fazio, *Lᵖ estimates for divergence form elliptic equations with discontinuous
  coefficients*, Boll. Un. Mat. Ital. A (7) **10** (1996), 409–420.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace Matrix
open scoped ENNReal NNReal Distributions Gradient InnerProductSpace

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **The VMO modulus controls the mean oscillation relative to a set.** Let `a` be measurable
and uniformly elliptic with constants `λ, Λ` on `ℝ^{n+1}`, and let the VMO modulus of its operators
at the scale `r₀` be at most `δ ≥ 0`. Then for every set `S` and every ball `B` of radius at most
`r₀`, some constant matrix `A_B`, uniformly elliptic on `S` with the constants of `a`, has
`⨍_B 1_S ‖a - A_B‖ ≤ δ`. This is the oscillation hypothesis of the estimates on Reifenberg-flat
domains, such as `TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat`. -/
theorem forall_exists_uniformlyEllipticOn_and_setAverage_le_of_vmoModulus_le {lam Lam : ℝ}
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (ham : AEStronglyMeasurable a volume)
    (hell : UniformlyEllipticOn univ a lam Lam) {r₀ δ : ℝ} (hδ : 0 ≤ δ)
    (hη : vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ)
    (S : Set E) :
    ∀ (z : E) (ρ : ℝ), 0 < ρ → ρ ≤ r₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      UniformlyEllipticOn S (fun _ => A) lam Lam ∧
        ⨍ w in ball z ρ, S.indicator
          (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ := by
  intro z ρ hρ hρr
  obtain ⟨A, hA, havg⟩ :=
    exists_uniformlyEllipticOn_const_and_setAverage_le_of_vmoModulus_le ham hell hδ hη z ρ hρ hρr
  refine ⟨A, hA.const_of_mem (mem_ball_self hρ) S, le_trans ?_ havg⟩
  -- The deviation `‖a - A‖` is integrable on the ball, and its restriction to `S` is smaller.
  set f : E → ℝ := fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖
  have hint : IntegrableOn f (ball z ρ) := by
    have hop : IntegrableOn (fun w => toEuclideanCLM (𝕜 := ℝ) (a w)) (ball z ρ) :=
      ((hell.locallyIntegrable_toEuclideanCLM ham).integrableOn_isCompact
        (isCompact_closedBall z ρ)).mono_set ball_subset_closedBall
    refine Integrable.congr
      (hop.sub (integrableOn_const (C := toEuclideanCLM (𝕜 := ℝ) A) measure_ball_lt_top.ne)).norm
      (ae_of_all _ fun w => ?_)
    simp only [f, Pi.sub_apply, norm_matrixBilinearForm_sub_eq_norm_toEuclideanCLM_sub]
  have hf0 (w : E) : 0 ≤ f w := norm_nonneg (matrixBilinearForm (a w) - matrixBilinearForm A)
  rw [setAverage_eq, setAverage_eq]
  exact smul_le_smul_of_nonneg_left (integral_mono_of_nonneg
    (ae_of_all _ fun w => indicator_nonneg (s := S) (fun x _ => hf0 x) w) hint
    (ae_of_all _ fun w => indicator_le_self' (s := S) (fun x _ => hf0 x) w))
    (inv_nonneg.2 ENNReal.toReal_nonneg)

/-- **Global `W^{1,p}` regularity on a bounded `C¹` domain, uniformly in the VMO modulus of the
coefficients.** Let `2 < p < ∞`. There are constants `C` and `δ > 0`, depending only on `n`, `p`,
`λ` and `Λ`, with the following property. Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph
boundary (`Set.HasC1GraphBoundary`). Then there is a radius `R > 0` such that for every scale
`r₀ > 0` and every measurable coefficient matrix `a` on `ℝ^{n+1}`, uniformly elliptic with constants
`λ, Λ`, neither symmetric nor continuous, whose operators `a(x)` have VMO modulus at most `δ` at the
scale `r₀`, every `u ∈ H¹₀(Ω)` solving `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, that is
`∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩` for every test function `φ`, with `G ∈ Lᵖ(Ω)`, has `∇u ∈ Lᵖ(Ω)` and

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, min r₀ R)|)^(1/2)) ‖G‖_{Lᵖ(Ω)}`.

Nothing is assumed about the integrability of `∇u` beyond `L²`. The coefficients enter only
through `λ`, `Λ` and the scale `r₀`, and `Ω` only through `R` and its measure. -/
theorem exists_memLp_gradient_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph {p : ℝ≥0∞}
    (hp : 2 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Opens E}, Bornology.IsBounded (Ω : Set E) →
      (Ω : Set E).HasC1GraphBoundary → ∃ R : ℝ, 0 < R ∧
        ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ}, 0 < r₀ →
          AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
          vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ →
          ∀ (u : W1p volume Ω 2) (G : E → E), u ∈ w1p0Submodule volume Ω 2 →
            (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
              ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
            MemLp G p (volume.restrict Ω) →
            MemLp (W1p.gradient u) p (volume.restrict Ω) ∧
              eLpNorm (W1p.gradient u) p (volume.restrict Ω) ≤
                C * (1 + (volume (Ω : Set E) / volume (ball (0 : E) (min r₀ R))) ^ (2⁻¹ : ℝ)) *
                  eLpNorm G p (volume.restrict Ω) := by
  -- Without `0 < λ` no coefficient field is uniformly elliptic.
  rcases le_or_gt lam 0 with hlam | hlam
  · exact ⟨0, 1, one_pos, fun _ _ => ⟨1, one_pos, fun _ _ hell => absurd hell.pos hlam.not_gt⟩⟩
  obtain ⟨C, δ, hδ, hRF⟩ :=
    exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat (n := n) hp hp_top (Lam := Lam)
      hlam
  refine ⟨C, δ * lam, mul_pos hδ hlam, fun {Ω} hΩ hbdry => ?_⟩
  obtain ⟨R, hR, hflat⟩ := hbdry.exists_isReifenbergFlat hΩ.isCompact_frontier hδ
  refine ⟨R, hR, fun {a r₀} hr₀ ham hell hη u G hu0 hu hGp => ?_⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  -- The weak equation holds against all of `H¹₀(Ω)`.
  have hG2 : MemLp (fun x => G x - 0) 2 (volume.restrict Ω) := by
    simpa only [sub_zero] using hGp.mono_exponent hp.le
  have huΩ := forall_energyFormH1_restrictL_eq_inner le_rfl
    (memLp_energyIntegrand_zero_zero_of_norm_le hell.upper_nonneg ham.restrict
      fun x _ => hell.opNorm_matrixBilinearForm_le (mem_univ x)) hu hG2
  rw [W1p.restrictL_self] at huΩ
  have hu' (v : W1p0 volume Ω 2) : energyFormH1 a 0 0 u (v : W1p volume Ω 2) =
      ∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ := by
    rw [huΩ v, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hG2.coeFn_toLp] with x hx
    rw [hx, sub_zero]
  -- The theorem of Byun and Wang at the scale `min r₀ R`.
  exact hRF (u := ⟨u, hu0⟩) (hell.mono_set (subset_univ _)) ham.restrict hΩ.measure_lt_top.ne hu'
    (lt_min hr₀ hR) (hflat.mono le_rfl (min_le_right _ _))
    (fun z ρ hρ hρR => forall_exists_uniformlyEllipticOn_and_setAverage_le_of_vmoModulus_le ham
      hell (mul_pos hδ hlam).le hη _ z ρ hρ (hρR.trans (min_le_left _ _))) hGp

/-- **Global `W^{1,p}` regularity on a bounded domain with `C¹` boundary for coefficients of
vanishing mean oscillation.** Let `2 < p < ∞` and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with
`C¹` graph boundary (`Set.HasC1GraphBoundary`). Let `a` be a coefficient matrix on `ℝ^{n+1}`,
uniformly elliptic with constants `λ, Λ`, neither symmetric nor continuous, whose operators `a(x)`
have vanishing mean oscillation. There is a constant `C` such that every `u ∈ H¹₀(Ω)` solving
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, that is `∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩` for every test
function `φ`, with `G ∈ Lᵖ(Ω)`, has `∇u ∈ Lᵖ(Ω)` and

`‖∇u‖_{Lᵖ(Ω)} ≤ C ‖G‖_{Lᵖ(Ω)}`.

Nothing is assumed about the integrability of `∇u` beyond `L²`: the membership `∇u ∈ Lᵖ(Ω)` is
part of the conclusion. The constant depends on `a` only through `λ`, `Λ` and a scale at which its
VMO modulus is small, as made explicit in
`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph`. For
coefficients continuous up to the boundary this is
`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph`. -/
theorem exists_memLp_gradient_and_eLpNorm_le_of_memVMO_of_contDiff_graph {p : ℝ≥0∞}
    (hp : 2 < p) (hp_top : p ≠ ⊤) {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (hbdry : (Ω : Set E).HasC1GraphBoundary) {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {lam Lam : ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ C : ℝ≥0, ∀ (u : W1p volume Ω 2) (G : E → E), u ∈ w1p0Submodule volume Ω 2 →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
      MemLp G p (volume.restrict Ω) →
      MemLp (W1p.gradient u) p (volume.restrict Ω) ∧
        eLpNorm (W1p.gradient u) p (volume.restrict Ω) ≤ C * eLpNorm G p (volume.restrict Ω) := by
  obtain ⟨C, δ, hδ, hunif⟩ :=
    exists_memLp_gradient_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph (n := n) hp hp_top
      lam Lam
  obtain ⟨R, hR, hest⟩ := hunif hΩ hbdry
  -- The VMO modulus of `a` falls below `δ` at some scale `r₀`.
  obtain ⟨r₀, hr₀, hη⟩ := (memVMO_iff.1 hvmo).2 (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)
  have ham : AEStronglyMeasurable a volume := aestronglyMeasurable_toEuclideanCLM_iff.1
    hvmo.memBMO.locallyIntegrable.aestronglyMeasurable
  set K := (1 + (volume (Ω : Set E) / volume (ball (0 : E) (min r₀ R))) ^ (2⁻¹ : ℝ))
  have hK : K ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.div_ne_top hΩ.measure_lt_top.ne
      (measure_ball_pos volume _ (lt_min hr₀ hR)).ne')⟩
  refine ⟨C * K.toNNReal, fun u G hu0 hu hGp => ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hK]
  exact hest hr₀ ham hell hη u G hu0 hu hGp

end PDE

end TauCeti
