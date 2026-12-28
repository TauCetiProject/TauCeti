/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Boundary.Curved.VanishingMeanOscillation.Regularity
import TauCeti.Analysis.Matrix.EuclideanLin.BoundedMeanOscillation

/-!
# Global `W^{1,p}` regularity on a `C¹` domain for VMO coefficients, normalized by `λ`

Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary (`Set.HasC1GraphBoundary`), and
let `a` be a coefficient matrix on `ℝ^{n+1}`, measurable and uniformly elliptic on `Ω` with
constants `λ, Λ`, neither symmetric nor continuous. Global `W^{1,p}` regularity of `H¹₀` solutions
of the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` in `Ω`, `u = 0` on `∂Ω`,

for `2 < p < ∞`, uniformly in the VMO modulus of `a`, is proved in
`TauCeti.Analysis.PDE.Regularity.Boundary.Curved.VanishingMeanOscillation.Regularity`, with a
constant and a smallness threshold that depend on `λ` and `Λ` separately. This file states it in
normalized form: the constant `C` and the threshold `δ > 0` depend only on `n`, `p` and a bound
`ratio` for the ellipticity ratio `Λ / λ`, the smallness condition on the VMO modulus of `a` at the
scale `r₀` reads `η_a(r₀) ≤ λ δ`, and the datum is measured relative to `λ`:

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, min r₀ R)|)^(1/2)) ‖G‖_{Lᵖ(Ω)} / λ`,

where the radius `R > 0` depends moreover on `Ω`. The factor `1 / λ` cannot be dropped:
for `a = λ I` the solution of `-λ Δu = -div G` is `λ⁻¹` times that of `-Δu = -div G`.

The equation is invariant under dividing `a` and `G` by `λ`. The coefficient field `a / λ` is
uniformly elliptic with constants `1` and `ratio`
(`TauCeti.PDE.UniformlyEllipticOn.inv_smul_of_le_mul`), and its VMO modulus is `η_a / λ`, at most
`δ` where `η_a ≤ λ δ` (`Matrix.vmoModulus_toEuclideanCLM_inv_smul_le`), so the statement is the
uniform estimate at the ellipticity constants `1, ratio`, applied to `a / λ` and `G / λ`.

## Main declarations

* `TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph_of_le_mul`:
  global `W^{1,p}` regularity of `H¹₀` solutions for `2 < p < ∞`.

For weak solutions in `W^{1,p}_0(Ω)` at every exponent `1 < p < ∞`, well-posedness and regularity in
the same normalized form are
`TauCeti.PDE.existsUnique_forall_testFunction_eq_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph`
and
`TauCeti.PDE.exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_vmoModulus_le_of_contDiff_graph`.

## References

* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm. Pure
  Appl. Math. **57** (2004), 1283–1310, Theorem 1.5.
* P. Auscher, M. Qafsaoui, *Observations on `W^{1,p}` estimates for divergence elliptic equations
  with VMO coefficients*, Boll. Unione Mat. Ital. Sez. B (8) **5** (2002), 487–509.
-/

public section

open MeasureTheory Metric Set TopologicalSpace Matrix
open scoped ENNReal NNReal InnerProductSpace Distributions Gradient

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **Global `W^{1,p}` regularity on a bounded `C¹` domain for coefficients of small VMO modulus,
normalized by the ellipticity constant.** Let `2 < p < ∞`. There are constants `C` and `δ > 0`,
depending only on `n`, `p` and a bound `ratio` for the ellipticity ratio `Λ / λ`, with the following
property. Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary
(`Set.HasC1GraphBoundary`). Then there is a radius `R > 0` such that for every scale `r₀ > 0` and
every coefficient matrix `a` on `ℝ^{n+1}`, measurable and uniformly elliptic on `Ω` with constants
`λ ≤ Λ ≤ ratio · λ`, neither symmetric nor continuous, whose operators `a(x)` have VMO modulus at
most `λ δ` at the scale `r₀`, every `u ∈ H¹₀(Ω)` solving `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, that
is `∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩` for every test function `φ`, with `G ∈ Lᵖ(Ω)`, has
`∇u ∈ Lᵖ(Ω)` and

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, min r₀ R)|)^(1/2)) ‖G‖_{Lᵖ(Ω)} / λ`.

Compare `TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph`,
whose constants depend on `λ` and `Λ` separately. -/
theorem exists_memLp_gradient_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph_of_le_mul
    {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Opens E}, Bornology.IsBounded (Ω : Set E) →
      (Ω : Set E).HasC1GraphBoundary → ∃ R : ℝ, 0 < R ∧
        ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ lam Lam : ℝ}, 0 < r₀ →
          AEStronglyMeasurable a (volume.restrict Ω) →
          UniformlyEllipticOn (Ω : Set E) a lam Lam →
          Lam ≤ ratio * lam →
          vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤
            ENNReal.ofReal (lam * δ) →
          ∀ (u : W1p volume Ω 2) (G : E → E), u ∈ w1p0Submodule volume Ω 2 →
            (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
              ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
            MemLp G p (volume.restrict Ω) →
            MemLp (W1p.gradient u) p (volume.restrict Ω) ∧
              eLpNorm (W1p.gradient u) p (volume.restrict Ω) ≤
                C * (1 + (volume (Ω : Set E) / volume (ball (0 : E) (min r₀ R))) ^ (2⁻¹ : ℝ)) *
                  (ENNReal.ofReal lam⁻¹ * eLpNorm G p (volume.restrict Ω)) := by
  obtain ⟨C, δ, hδ, hunif⟩ :=
    exists_memLp_gradient_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph (n := n) hp hp_top
      1 ratio
  refine ⟨C, δ, hδ, fun {Ω} hΩ hbdry => ?_⟩
  obtain ⟨R, hR, hest⟩ := hunif hΩ hbdry
  refine ⟨R, hR, fun {a r₀ lam Lam} hr₀ ham hell hratio hη u G hu0 hu hG => ?_⟩
  have hlam := hell.pos
  -- The estimate at the ellipticity constants `1, ratio`, for `a / λ` and `G / λ`.
  have key := hest hr₀ (ham.const_smul lam⁻¹) (hell.inv_smul_of_le_mul hratio)
    (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) u
    (lam⁻¹ • G) hu0
    (fun φ => by
      simpa only [smul_zero] using
        energyFormH1_smul_coefficients_eq_integral_inner_of_eq lam⁻¹ (hu φ))
    (hG.const_smul lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_pos.2 hlam).le] at key

end PDE

end TauCeti
