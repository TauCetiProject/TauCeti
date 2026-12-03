/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Boundary.Curved.VanishingMeanOscillation
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.Analysis.Normed.Operator.Compact.Ehrling
import TauCeti.Analysis.PDE.DirichletProblem.Approximation
import TauCeti.Analysis.PDE.Ellipticity.Mollification
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Regularity
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Exponent
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Lp.Exponent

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
  `ε ‖∇u‖_{Lᵖ} + C_ε ‖u‖_{L²}`, and the Poincaré inequality bounds `‖u‖_{L²}` by `‖∇u‖_{L²}`.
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

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
  instSeminormedAddCommGroupW1p instNormedSpaceW1p

/-- The real form of `exists_eLpNorm_value_le_mul_eLpNorm_gradient_add_mul`. -/
private theorem exists_toReal_eLpNorm_value_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 ≤ p) (hp_top : p ≠ ⊤) {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (hL : (Ω : Set E).IsLipschitzDomain (EuclideanSpace ℝ (Fin n))) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p volume Ω 2, u ∈ w1p0Submodule volume Ω 2 →
      MemLp (W1p.gradient u) p (volume.restrict Ω) →
      (eLpNorm (W1p.value u) p (volume.restrict Ω)).toReal ≤
        ε * (eLpNorm (W1p.gradient u) p (volume.restrict Ω)).toReal +
          C * (eLpNorm (W1p.gradient u) 2 (volume.restrict Ω)).toReal := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  set μ := volume.restrict (Ω : Set E)
  -- Ehrling's inequality for `W^{1,p}_0(Ω) → Lᵖ(Ω) → L²(Ω)`, with `ε' = min ε 1 / 2 ≤ 1 / 2`.
  set ε' := min ε 1 / 2
  have hε' : 0 < ε' := half_pos (lt_min hε one_pos)
  obtain ⟨C₁, hC₁, hE⟩ := IsCompactOperator.exists_norm_le_mul_norm_add_mul_norm
    (i := (W1p0.valueL (mu := volume) (Omega := Ω) (p := p)).toLinearMap)
    (W1p0.isCompactOperator_valueL hp_top hΩ) (Lp.ofExponentLEL_injective (𝕜 := ℝ) hp) hε'
  -- The Poincaré inequality `‖u‖_{L²(Ω)} ≤ 2R ‖∇u‖_{L²(Ω)}` for `Ω ⊆ B(0, R)`.
  obtain ⟨R₀, hR₀⟩ := (isBounded_iff_subset_ball (0 : E)).1 hΩ
  set R := max R₀ 0
  have hR : (Ω : Set E) ⊆ ball 0 R := hR₀.trans (ball_subset_ball (le_max_left _ _))
  refine ⟨2 * C₁ * (2 * R),
    mul_nonneg (mul_nonneg zero_le_two hC₁) (mul_nonneg zero_le_two (le_max_right _ _)),
    fun u hu0 hgp => ?_⟩
  obtain ⟨w, hw0, hwv, hwg⟩ :=
    W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_isLipschitzDomain hp_top hL hΩ hu0 hgp
  set X := eLpNorm (W1p.gradient u) p μ
  set Y := eLpNorm (W1p.value u) p μ
  set W := eLpNorm (W1p.gradient u) 2 μ
  -- Ehrling's inequality at `w`, read in `eLpNorm`: `Y ≤ ε' (Y + X) + C₁ ‖u‖_{L²(Ω)}`.
  have hEw := hE ⟨w, hw0⟩
  simp only [ContinuousLinearMap.coe_coe, W1p0.valueL_apply] at hEw
  have h1 : ‖W1p.value w‖ = Y.toReal := by rw [Lp.norm_def, eLpNorm_congr_ae hwv]
  have h2 : ‖Lp.ofExponentLEL ℝ ℝ hp (W1p.value w)‖ = ‖W1p.value u‖ := by
    rw [Lp.norm_def, Lp.coeFn_ofExponentLEL, eLpNorm_congr_ae hwv, Lp.norm_def]
  have hnormw : ‖(w : W1p volume Ω p)‖ ≤ Y.toReal + X.toReal := by
    refine (W1p.norm_le_norm_value_add_norm_gradient w).trans_eq ?_
    rw [h1, Lp.norm_def, eLpNorm_congr_ae hwg]
  have hEreal : Y.toReal ≤ ε' * (Y.toReal + X.toReal) + C₁ * ‖W1p.value u‖ := by
    rw [← h1, ← h2]
    exact hEw.trans (add_le_add_left (mul_le_mul_of_nonneg_left (h1 ▸ hnormw) hε'.le) _)
  have hP : ‖W1p.value u‖ ≤ 2 * R * W.toReal := by
    rw [← Lp.norm_def]
    exact W1p.norm_value_le_mul_norm_gradient_of_subset_ball hR hu0
  -- Absorb `ε' Y`: `Y ≤ ε X + 2 C₁ (2R) W`.
  have hε'1 : ε' ≤ 1 / 2 := by
    simp only [ε']
    linarith [min_le_right ε 1]
  have hε'ε : ε' ≤ ε / 2 := by
    simp only [ε']
    linarith [min_le_left ε 1]
  nlinarith [mul_nonneg (sub_nonneg.2 hε'1) (ENNReal.toReal_nonneg (a := Y)),
    mul_nonneg (sub_nonneg.2 hε'ε) (ENNReal.toReal_nonneg (a := X)),
    mul_le_mul_of_nonneg_left hP hC₁]

/-- **Ehrling's inequality on `W^{1,p}_0(Ω)`, with the Poincaré inequality.** Let `Ω ⊆ ℝ^{n+1}` be
a bounded Lipschitz domain and `2 ≤ p < ∞`. For every `ε > 0` there is `C` such that every
`u ∈ H¹₀(Ω)` with `∇u ∈ Lᵖ(Ω)` satisfies `‖u‖_{Lᵖ(Ω)} ≤ ε ‖∇u‖_{Lᵖ(Ω)} + C ‖∇u‖_{L²(Ω)}`. -/
private theorem exists_eLpNorm_value_le_mul_eLpNorm_gradient_add_mul {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 ≤ p) (hp_top : p ≠ ⊤) {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (hL : (Ω : Set E).IsLipschitzDomain (EuclideanSpace ℝ (Fin n))) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ u : W1p volume Ω 2, u ∈ w1p0Submodule volume Ω 2 →
      MemLp (W1p.gradient u) p (volume.restrict Ω) →
      eLpNorm (W1p.value u) p (volume.restrict Ω) ≤
        ENNReal.ofReal ε * eLpNorm (W1p.gradient u) p (volume.restrict Ω) +
          C * eLpNorm (W1p.gradient u) 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨C, hC, h⟩ := exists_toReal_eLpNorm_value_le hp hp_top hΩ hL hε
  refine ⟨C.toNNReal, fun u hu0 hgp => ?_⟩
  -- All three norms are finite: `∇u ∈ Lᵖ(Ω)`, hence `u ∈ Lᵖ(Ω)` on the Lipschitz domain `Ω`.
  have hX := hgp.eLpNorm_ne_top
  have hY :=
    (W1p.memLp_value_of_memLp_gradient_of_isLipschitzDomain hp_top hL hΩ hgp).eLpNorm_ne_top
  have hW := Lp.eLpNorm_ne_top (W1p.gradient u)
  calc eLpNorm (W1p.value u) p (volume.restrict Ω)
      = ENNReal.ofReal (eLpNorm (W1p.value u) p (volume.restrict Ω)).toReal :=
        (ENNReal.ofReal_toReal hY).symm
    _ ≤ ENNReal.ofReal (ε * (eLpNorm (W1p.gradient u) p (volume.restrict Ω)).toReal +
          C * (eLpNorm (W1p.gradient u) 2 (volume.restrict Ω)).toReal) :=
        ENNReal.ofReal_le_ofReal (h u hu0 hgp)
    _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg hε.le ENNReal.toReal_nonneg)
          (mul_nonneg hC ENNReal.toReal_nonneg), ENNReal.ofReal_mul hε.le,
          ENNReal.ofReal_toReal hX, ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hW]
        -- `ENNReal.ofReal C` is `C.toNNReal` by definition.
        rfl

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
  have : Fact (1 ≤ p) := ⟨one_le_two.trans hp.le⟩
  obtain ⟨δ, hδ, h⟩ := exists_eLpNorm_gradient_le_eLpNorm_value_of_setAverage_le_of_contDiff_graph
    hp hp_top hΩ hbdry lam Lam
  refine ⟨δ, hδ, fun {r₀} hr₀ => ?_⟩
  obtain ⟨C₀, hC₀⟩ := h hr₀
  -- Ehrling's inequality with `ε = 1 / (2 (C₀ + 1))`, small against `C₀`.
  set ε : ℝ := (2 * ((C₀ : ℝ) + 1))⁻¹
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_value_le_mul_eLpNorm_gradient_add_mul hp.le hp_top hΩ
    (hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin)
    (ε := ε) (by positivity)
  have hCε : (C₀ : ℝ≥0∞) * ENNReal.ofReal ε ≤ 2⁻¹ :=
    calc (C₀ : ℝ≥0∞) * ENNReal.ofReal ε = ENNReal.ofReal (C₀ * ε) := by
          rw [ENNReal.ofReal_mul C₀.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal 2⁻¹ := ENNReal.ofReal_le_ofReal (by
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          nlinarith [C₀.coe_nonneg])
      _ = 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  -- The factor `|Ω|^(1/2 - 1/p) / λ` of the energy estimate.
  set V : ℝ≥0∞ := volume (Ω : Set E) ^ (2⁻¹ - p.toReal⁻¹) * (ENNReal.ofReal lam)⁻¹
  refine ⟨2 * (C₀ * (1 + C₁ * V.toNNReal)), fun {a} ham hell hosc u G hu0 hu hGp hgp => ?_⟩
  have hV : V ≠ ⊤ := ENNReal.mul_ne_top
    (by simpa using ENNReal.rpow_inv_sub_inv_ne_top hΩ.measure_lt_top.ne two_ne_zero hp.le)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hell.pos).ne')
  set X := eLpNorm (W1p.gradient u) p (volume.restrict Ω)
  set Z := eLpNorm G p (volume.restrict Ω)
  have hX : X ≠ ⊤ := hgp.eLpNorm_ne_top
  -- The energy estimate `‖∇u‖_{L²(Ω)} ≤ V ‖G‖_{Lᵖ(Ω)}`.
  have hw : eLpNorm (W1p.gradient u) 2 (volume.restrict Ω) ≤ V * Z :=
    (hell.mono_set (subset_univ _)).eLpNorm_gradient_two_le_mul_eLpNorm_of_mem_w1p0Submodule
      ham.restrict hΩ.measure_lt_top.ne hu0 hu hp.le hGp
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
    _ = ↑(2 * (C₀ * (1 + C₁ * V.toNNReal))) * Z := by
        push_cast
        rw [ENNReal.coe_toNNReal hV]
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
  have : Fact (1 ≤ p) := ⟨one_le_two.trans hp.le⟩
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
