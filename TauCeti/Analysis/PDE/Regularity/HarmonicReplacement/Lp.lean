/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement

/-!
# The energy estimate for a divergence datum in `Lᵖ`

Let `a` be measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, and let `u ∈ H¹₀(Ω)`
solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`. The energy estimate
`TauCeti.PDE.UniformlyEllipticOn.eLpNorm_gradient_two_le_of_mem_w1p0Submodule` bounds
`‖∇u‖_{L²(Ω)}` by `‖G‖_{L²(Ω)} / λ`. On a set `Ω` of finite measure, Hölder's inequality bounds
`‖G‖_{L²(Ω)}` by `|Ω|^(1/2 - 1/p) ‖G‖_{Lᵖ(Ω)}` for `2 ≤ p`, so

`‖∇u‖_{L²(Ω)} ≤ |Ω|^(1/2 - 1/p) λ⁻¹ ‖G‖_{Lᵖ(Ω)}`

(`TauCeti.PDE.UniformlyEllipticOn.eLpNorm_gradient_two_le_mul_eLpNorm_of_mem_w1p0Submodule`). This
is the step of the global `W^{1,p}` estimates on a bounded domain that removes the `L²` norm of the
gradient from the bound assembled from local estimates.
-/

public section

open InnerProductSpace MeasureTheory TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}

/-- **The energy estimate for a divergence datum in `Lᵖ`.** Let `a` be measurable and uniformly
elliptic on `Ω` with constants `λ, Λ`, let `Ω` have finite measure, and let `2 ≤ p` and
`G ∈ Lᵖ(Ω; ℝⁿ)`. Every `u ∈ H¹₀(Ω)` solving `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, that is
`∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩` for every test function `φ`, satisfies
`‖∇u‖_{L²(Ω)} ≤ |Ω|^(1/2 - 1/p) λ⁻¹ ‖G‖_{Lᵖ(Ω)}`. -/
theorem UniformlyEllipticOn.eLpNorm_gradient_two_le_mul_eLpNorm_of_mem_w1p0Submodule
    [DecidableEq ι] {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) (hOmega : mu Omega ≠ ∞) {p : ℝ≥0∞}
    (hp : 2 ≤ p) {u : W1p mu Omega 2} {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu0 : u ∈ w1p0Submodule mu Omega 2)
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu)
    (hG : MemLp G p (mu.restrict Omega)) :
    eLpNorm (W1p.gradient u) 2 (mu.restrict Omega) ≤
      mu Omega ^ (2⁻¹ - p.toReal⁻¹) * (ENNReal.ofReal lam)⁻¹ * eLpNorm G p (mu.restrict Omega) := by
  have : IsFiniteMeasure (mu.restrict Omega) := isFiniteMeasure_restrict.2 hOmega
  calc eLpNorm (W1p.gradient u) 2 (mu.restrict Omega)
      ≤ eLpNorm G 2 (mu.restrict Omega) / ENNReal.ofReal lam :=
        h.eLpNorm_gradient_two_le_of_mem_w1p0Submodule ha hu0 hu (hG.mono_exponent hp)
    _ ≤ eLpNorm G p (mu.restrict Omega) * mu Omega ^ (2⁻¹ - p.toReal⁻¹) / ENNReal.ofReal lam := by
        gcongr
        simpa [Measure.restrict_apply_univ, one_div] using
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := mu.restrict Omega) hp
            hG.aestronglyMeasurable
    _ = _ := by rw [div_eq_mul_inv]; ring

end PDE

end TauCeti
