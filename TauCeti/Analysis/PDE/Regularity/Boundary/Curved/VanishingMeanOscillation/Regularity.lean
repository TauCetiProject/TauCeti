/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Boundary.Curved.VanishingMeanOscillation
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.Analysis.PDE.DirichletProblem.Approximation
import TauCeti.Analysis.PDE.Ellipticity.Mollification
import TauCeti.Analysis.PDE.Ellipticity.Mollification.VanishingMeanOscillation
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ehrling
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch

/-!
# Global `W^{1,p}` regularity on a `C¹` domain for coefficients of vanishing mean oscillation

Let `2 < p < ∞`, let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary
(`Set.HasC1GraphBoundary`), and let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic
with constants `λ, Λ`, neither symmetric nor continuous, whose operators `a(x)` have vanishing mean
oscillation. This file proves that every weak solution `u ∈ H¹₀(Ω)` of

`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` in `Ω`, `u = 0` on `∂Ω`,

with `G ∈ Lᵖ(Ω)` has its gradient in `Lᵖ(Ω)`, with

`‖∇u‖_{Lᵖ(Ω)} ≤ C ‖G‖_{Lᵖ(Ω)}`

for a constant `C` depending on `Ω`, `p`, `λ`, `Λ` and the coefficients, but not on `u` or `G`
(`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_memVMO_of_contDiff_graph`). Nothing is
assumed about the integrability of `∇u` beyond `L²`. The a priori estimate
`TauCeti.PDE.exists_eLpNorm_gradient_le_eLpNorm_value_of_memVMO_of_contDiff_graph` assumes
`∇u ∈ Lᵖ(Ω)` and keeps `‖u‖_{Lᵖ(Ω)}` on its right side; here both are removed. This is the
counterpart for coefficients of vanishing mean oscillation of the theorem for coefficients
continuous up to the boundary,
`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph`, and
the global counterpart of the interior regularity theorem
`TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_memVMO`. It is the regularity statement
that a duality argument for the exponents `1 < p < 2` needs: there the adjoint problem, whose
coefficient `aᵀ` again has vanishing mean oscillation, is solved in `H¹₀(Ω)` and its solution must
be shown to have a gradient in the dual exponent.

## The argument

* **Removing `‖u‖_{Lᵖ}`.** A function `u ∈ H¹₀(Ω)` with `∇u ∈ Lᵖ(Ω)` is an element of
  `W^{1,p}_0(Ω)`, since `Ω` is a bounded Lipschitz domain
  (`TauCeti.W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_isLipschitzDomain`). The value
  map `W^{1,p}_0(Ω) → Lᵖ(Ω)` is compact (Rellich–Kondrachov,
  `TauCeti.W1p0.isCompactOperator_valueL`) and `Lᵖ(Ω) → L²(Ω)` is injective, so Ehrling's inequality
  (`IsCompactOperator.exists_norm_le_mul_norm_add_mul_norm`) bounds `‖u‖_{Lᵖ}` by
  `ε ‖∇u‖_{Lᵖ} + C_ε ‖u‖_{L²}`, and the Poincaré inequality bounds `‖u‖_{L²}` by `‖∇u‖_{L²}`
  (`TauCeti.W1p.exists_eLpNorm_value_le_mul_eLpNorm_gradient_add_mul_of_isLipschitzDomain`).
  The energy estimate bounds `‖∇u‖_{L²}` by `‖G‖_{Lᵖ}`. With `ε` small against the constant of
  the a priori estimate, which does not depend on the coefficients beyond `λ`, `Λ` and a radius
  `r₀` below which their mean oscillation is small
  (`TauCeti.PDE.exists_eLpNorm_gradient_le_eLpNorm_value_of_setAverage_le_of_contDiff_graph`),
  the term `‖∇u‖_{Lᵖ}` is absorbed, leaving `‖∇u‖_{Lᵖ} ≤ C ‖G‖_{Lᵖ}` with the same uniformity.
* **Mollified coefficients.** The mollifications `aₖ = ψₖ ⋆ a` at scales `r₀ / (k + 1)`
  (`TauCeti.PDE.mollifiedCoeff`) are continuous and uniformly elliptic with the constants of `a`,
  and by Sarason's estimate their mean oscillation is small below `r₀` once that of `a` is
  (`TauCeti.PDE.exists_setAverage_norm_mollifiedCoeff_sub_le`). They converge to `a` almost
  everywhere.
* **Approximate solutions.** Let `uₖ ∈ H¹₀(Ω)` solve `-∂ᵢ(aₖⁱʲ ∂ⱼuₖ) = -div G`. By continuous
  dependence on the coefficients `uₖ → u` in `H¹(Ω)`
  (`TauCeti.PDE.exists_sub_mem_w1p0Submodule_forall_energyFormH1_eq_and_tendsto`). Since `aₖ` is
  continuous up to the boundary, `∇uₖ ∈ Lᵖ(Ω)`, so the estimate of the first step applies to `uₖ`
  with a constant independent of `k`.
* **Passing to the limit.** Along a subsequence `∇uₖ → ∇u` almost everywhere, and Fatou's lemma
  carries the uniform bound to `u`.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475.
* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm.
  Pure Appl. Math. **57** (2004), 1283–1310.
* G. Di Fazio, *Lᵖ estimates for divergence form elliptic equations with discontinuous
  coefficients*, Boll. Un. Mat. Ital. A (7) **10** (1996), 409–420.
* G. Ehrling, *On a type of eigenvalue problem for certain elliptic differential operators*,
  Math. Scand. **2** (1954), 267–285.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace Matrix
open scoped ENNReal NNReal Distributions Gradient InnerProductSpace Topology

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **The global `W^{1,p}` estimate on a bounded domain with `C¹` boundary, without the
lower-order term and uniformly in the coefficients.** Let `2 < p < ∞` and let `Ω ⊆ ℝ^{n+1}` be a
bounded open set with `C¹` graph boundary. There is a threshold `δ > 0`, depending on `Ω`, `p`, `λ`
and `Λ`, such that for every radius `r₀ > 0` there is a constant `C` with the following property.
For every measurable coefficient matrix `a` on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`
and within `δ` in mean of an elliptic constant matrix on every ball of radius at most `r₀`, every
`u ∈ H¹₀(Ω)` solving `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, with `G` and `∇u` in `Lᵖ(Ω)`,
satisfies `‖∇u‖_{Lᵖ(Ω)} ≤ C ‖G‖_{Lᵖ(Ω)}`.

Unlike `TauCeti.PDE.exists_eLpNorm_gradient_le_eLpNorm_value_of_setAverage_le_of_contDiff_graph`,
the right side does not contain `‖u‖_{Lᵖ(Ω)}`. The membership `∇u ∈ Lᵖ(Ω)` is an a priori
assumption. -/
theorem exists_eLpNorm_gradient_le_of_setAverage_le_of_contDiff_graph {p : ℝ≥0∞}
    (hp : 2 < p) (hp_top : p ≠ ⊤) {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (hbdry : (Ω : Set E).HasC1GraphBoundary) (lam Lam : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∃ C : ℝ≥0,
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}, AEStronglyMeasurable a volume →
        UniformlyEllipticOn univ a lam Lam →
        (∀ (c : E) (r : ℝ), 0 < r → r ≤ r₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
          UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
            ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
        ∀ (u : W1p volume Ω 2) (G : E → E), u ∈ w1p0Submodule volume Ω 2 →
        (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
          ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
        MemLp G p (volume.restrict Ω) → MemLp (W1p.gradient u) p (volume.restrict Ω) →
        eLpNorm (W1p.gradient u) p (volume.restrict Ω) ≤ C * eLpNorm G p (volume.restrict Ω) := by
  obtain ⟨δ, hδ, h⟩ := exists_eLpNorm_gradient_le_eLpNorm_value_of_setAverage_le_of_contDiff_graph
    hp hp_top hΩ hbdry lam Lam
  refine ⟨δ, hδ, fun {r₀} hr₀ => ?_⟩
  obtain ⟨C₀, hC₀⟩ := h hr₀
  -- Ehrling's inequality with `ε = 1 / (2 (C₀ + 1))`, small against `C₀`.
  set ε : ℝ := (2 * ((C₀ : ℝ) + 1))⁻¹
  obtain ⟨C₁, hC₁⟩ := W1p.exists_eLpNorm_value_le_mul_eLpNorm_gradient_add_mul_of_isLipschitzDomain
    hp.le hp_top hΩ (hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin)
    (ε := ε) (by positivity)
  have hCε : (C₀ : ℝ≥0∞) * ENNReal.ofReal ε ≤ 2⁻¹ :=
    calc (C₀ : ℝ≥0∞) * ENNReal.ofReal ε = ENNReal.ofReal (C₀ * ε) := by
          rw [ENNReal.ofReal_mul C₀.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal 2⁻¹ := ENNReal.ofReal_le_ofReal (by
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          nlinarith [C₀.coe_nonneg])
      _ = 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  -- The factor `|Ω|^(1/2 - 1/p) / λ` of the energy estimate.
  set V : ℝ≥0 := (volume (Ω : Set E) ^ (2⁻¹ - p.toReal⁻¹) * (ENNReal.ofReal lam)⁻¹).toNNReal
  refine ⟨2 * (C₀ * (1 + C₁ * V)), fun {a} ham hell hosc u G hu0 hu hGp hgp => ?_⟩
  set X := eLpNorm (W1p.gradient u) p (volume.restrict Ω)
  set Z := eLpNorm G p (volume.restrict Ω)
  have hX : X ≠ ⊤ := hgp.eLpNorm_ne_top
  -- The energy estimate `‖∇u‖_{L²(Ω)} ≤ V ‖G‖_{Lᵖ(Ω)}`.
  have hw : eLpNorm (W1p.gradient u) 2 (volume.restrict Ω) ≤ V * Z :=
    UniformlyEllipticOn.eLpNorm_gradient_two_le_toNNReal_mul_eLpNorm_of_mem_w1p0Submodule
      (hell.mono_set (subset_univ _)) ham.restrict hΩ.measure_lt_top.ne hu0 hu hp.le hGp
  -- `X ≤ C₀ (Z + ‖u‖_{Lᵖ})`, `‖u‖_{Lᵖ} ≤ ε X + C₁ V Z`, and `C₀ ε ≤ 1 / 2`.
  have key : X ≤ C₀ * (1 + C₁ * V) * Z + 2⁻¹ * X :=
    calc X ≤ C₀ * (Z + (ENNReal.ofReal ε * X + C₁ * (V * Z))) :=
          (hC₀ ham hell hosc u G hu0 hu hgp).trans (mul_le_mul_right (add_le_add le_rfl
            ((hC₁ u hu0 hgp).trans (add_le_add le_rfl (mul_le_mul_right hw _)))) _)
      _ = C₀ * (1 + C₁ * V) * Z + C₀ * ENNReal.ofReal ε * X := by ring
      _ ≤ C₀ * (1 + C₁ * V) * Z + 2⁻¹ * X := add_le_add le_rfl (mul_le_mul_left hCε _)
  have hhalf : X / 2 ≤ C₀ * (1 + C₁ * V) * Z := by
    rw [← ENNReal.sub_half hX, tsub_le_iff_right, ENNReal.div_eq_inv_mul]
    exact key
  calc X = 2 * (X / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ 2 * (C₀ * (1 + C₁ * V) * Z) := mul_le_mul_right hhalf _
    _ = ↑(2 * (C₀ * (1 + C₁ * V))) * Z := by
        push_cast
        ring

/-- **Mollified coefficients with a common radius of small mean oscillation.** Let `a` be
uniformly elliptic with constants `λ, Λ` on `ℝ^{n+1}`, with operators of vanishing mean oscillation.
For every `δ > 0` there are a radius `r₀ > 0` and continuous coefficient fields `aₖ`, uniformly
elliptic with the constants of `a` and converging to `a` almost everywhere, each within `δ` in mean
of an elliptic constant matrix on every ball of radius at most `r₀`: the mollifications of `a` at
the scales `r₀ / (k + 1)`, by Sarason's estimate. -/
private theorem exists_pos_forall_setAverage_le_and_ae_tendsto_of_memVMO
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {lam Lam : ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ ak : ℕ → E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      (∀ k, AEStronglyMeasurable (ak k) volume) ∧ (∀ k, Continuous (ak k)) ∧
      (∀ k, UniformlyEllipticOn univ (ak k) lam Lam) ∧
      (∀ k (c : E) (r : ℝ), 0 < r → r ≤ r₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
          ⨍ x in ball c r, ‖matrixBilinearForm (ak k x) - matrixBilinearForm A‖ ≤ δ) ∧
      ∀ᵐ x, Tendsto (fun k => ak k x) atTop (𝓝 (a x)) := by
  have ham : AEStronglyMeasurable a volume := Matrix.aestronglyMeasurable_toEuclideanCLM_iff.1
    hvmo.memBMO.locallyIntegrable.aestronglyMeasurable
  -- The VMO modulus of `a` is at most `δ / K` below `r₀`, with `K` the factor of Sarason's
  -- estimate for mollifications.
  set K : ℝ := 4 + 4 ^ (finrank ℝ E + 1) * 2 ^ finrank ℝ E
  have hK : 0 < K := by positivity
  obtain ⟨r₀, hr₀, hη⟩ :=
    (memVMO_iff.1 hvmo).2 (ENNReal.ofReal (δ / K)) (ENNReal.ofReal_pos.2 (div_pos hδ hK))
  set φ : ℕ → ContDiffBump (0 : E) := fun k => ContDiffBump.shrinking hr₀ k
  have hφ2 (k : ℕ) : (φ k).rOut ≤ 2 * (φ k).rIn :=
    (ContDiffBump.rOut_shrinking_eq_two_mul_rIn hr₀ k).le
  refine ⟨r₀, hr₀, fun k => mollifiedCoeff (φ k) a,
    fun k => aestronglyMeasurable_mollifiedCoeff ham hell (φ k),
    fun k => continuous_mollifiedCoeff ham hell (φ k),
    fun k => uniformlyEllipticOn_mollifiedCoeff ham hell (φ k), fun k c r hr hrr₀ => ?_,
    ae_tendsto_mollifiedCoeff ham hell (ContDiffBump.tendsto_rOut_shrinking hr₀) hφ2⟩
  exact (exists_setAverage_norm_mollifiedCoeff_sub_le ham hell (div_pos hδ hK).le hη (φ k) (hφ2 k)
    (ContDiffBump.rOut_shrinking_le hr₀ k) c hr hrr₀).imp fun _ hA =>
      ⟨hA.1, hA.2.trans_eq (mul_div_cancel₀ δ hK.ne')⟩

/-- **Global `W^{1,p}` regularity on a bounded domain with `C¹` boundary for coefficients of
vanishing mean oscillation.** Let `2 < p < ∞` and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with
`C¹` graph boundary (`Set.HasC1GraphBoundary`). Let `a` be a coefficient matrix on `ℝ^{n+1}`,
uniformly elliptic with constants `λ, Λ`, neither symmetric nor continuous, whose operators `a(x)`
have vanishing mean oscillation. There is a constant `C` such that every `u ∈ H¹₀(Ω)` solving
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, that is `∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩` for every test
function `φ`, with `G ∈ Lᵖ(Ω)`, has `∇u ∈ Lᵖ(Ω)` and

`‖∇u‖_{Lᵖ(Ω)} ≤ C ‖G‖_{Lᵖ(Ω)}`.

Nothing is assumed about the integrability of `∇u` beyond `L²`: the membership `∇u ∈ Lᵖ(Ω)` is
part of the conclusion. The constant depends on `Ω`, `p`, `λ`, `Λ` and the coefficients, but not on
`u` or `G`. For coefficients continuous up to the boundary this is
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
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have ham : AEStronglyMeasurable a volume := Matrix.aestronglyMeasurable_toEuclideanCLM_iff.1
    hvmo.memBMO.locallyIntegrable.aestronglyMeasurable
  obtain ⟨δ, hδ, hunif⟩ :=
    exists_eLpNorm_gradient_le_of_setAverage_le_of_contDiff_graph hp hp_top hΩ hbdry lam Lam
  -- Mollified coefficients `aₖ → a`, of small mean oscillation below a common radius `r₀`.
  obtain ⟨r₀, hr₀, ak, hakm, hakc, hellk, hosck, hlim⟩ :=
    exists_pos_forall_setAverage_le_and_ae_tendsto_of_memVMO hvmo hell hδ
  obtain ⟨C, hC⟩ := hunif hr₀
  refine ⟨C, fun u G hu0 hu hGp => ?_⟩
  -- The approximate solutions `uₖ ∈ H¹₀(Ω)`, with `uₖ → u` in `H¹(Ω)`.
  have hG0 : MemLp (fun x => G x - 0) 2 (volume.restrict Ω) := by
    simpa only [sub_zero] using hGp.mono_exponent hp.le
  have huΩ := forall_energyFormH1_restrictL_eq_inner le_rfl
    (memLp_energyIntegrand_zero_zero_of_norm_le hell.upper_nonneg ham.restrict
      fun x _ => hell.opNorm_matrixBilinearForm_le (mem_univ x)) hu hG0
  rw [W1p.restrictL_self] at huΩ
  obtain ⟨ρ, hρ⟩ := (isBounded_iff_subset_ball (0 : E)).1 hΩ
  obtain ⟨uk, hukb, hukeq, hconv⟩ := exists_sub_mem_w1p0Submodule_forall_energyFormH1_eq_and_tendsto
    ham hell hellk hakm hlim hρ tendsto_const_nhds huΩ
  have hukw (k : ℕ) : uk k ∈ w1p0Submodule volume Ω 2 := by
    simpa using add_mem (hukb k) hu0
  have hukφ (k : ℕ) (ψ : 𝓓(Ω, ℝ)) : energyFormH1 (ak k) 0 0 (uk k)
      (W1p.ofTestFunctionₗ volume Ω 2 ψ) = ∫ x in Ω, ⟪G x, ∇ (ψ : E → ℝ) x⟫_ℝ :=
    (hukeq k ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩).trans
      (inner_toLp_gradient_ofTestFunctionₗ hG0 ψ)
  -- The coefficients `aₖ` are continuous, so `∇uₖ ∈ Lᵖ(Ω)`, and the uniform estimate applies.
  have hbound (k : ℕ) : eLpNorm (W1p.gradient (uk k)) p (volume.restrict Ω) ≤
      C * eLpNorm G p (volume.restrict Ω) := by
    obtain ⟨_, hk⟩ := exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph
      hp hp_top hΩ hbdry (hakm k).restrict (fun x _ => (hakc k).continuousWithinAt)
      ((hellk k).mono_set (subset_univ _))
    exact hC (hakm k) (hellk k) (hosck k) (uk k) G (hukw k) (hukφ k) hGp
      (hk (uk k) G (hukw k) (hukφ k) hGp).1
  -- Along a subsequence `∇uₖ → ∇u` almost everywhere; Fatou's lemma concludes.
  have hgrad : Tendsto (fun k => W1p.gradient (uk k)) atTop (𝓝 (W1p.gradient u)) := by
    simpa only [Function.comp_def, W1p.gradientL_apply] using
      (W1p.gradientL.continuous.tendsto _).comp hconv
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hgrad).exists_seq_tendsto_ae
  have hle : eLpNorm (W1p.gradient u) p (volume.restrict Ω) ≤
      C * eLpNorm G p (volume.restrict Ω) :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun j => Lp.aestronglyMeasurable _) _
      (Lp.aestronglyMeasurable _) hae).trans
      ((liminf_le_liminf (Eventually.of_forall fun j => hbound (ns j))).trans_eq (liminf_const _))
  exact ⟨hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hGp.eLpNorm_lt_top), hle⟩

end PDE

end TauCeti
