/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Graph.Patch
public import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.Calculus.GraphFlattening.Volume
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.PDE.Ellipticity.Perturbation
import TauCeti.Analysis.PDE.Regularity.Boundary.GradientLp
import TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp.Coefficients
import TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp.Flattening
import TauCeti.Analysis.PDE.Regularity.Boundary.SmallMeanOscillation
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Regularity
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Data.ENNReal.Mul
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Measure.Haar.HalfSpace

/-!
# The `W^{1,p}` estimate and regularity up to a differentiable graph

Let `ν` be a unit vector of `ℝ^{n+1}` and let `γ : ℝ^{n+1} → ℝ` be differentiable, invariant under
translation along `ν`, with `‖Dγ‖ ≤ K`. Then `Ω = {x | γ x < ⟪x, ν⟫}` is the region above the graph
of a differentiable Lipschitz function over the hyperplane `ν^⊥`, a `C¹` graph when `Dγ` is
continuous. Let `u ∈ H¹(ℝ^{n+1})` vanish off `Ω` and solve

`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`,

that is `∫_Ω ⟨a ∇u, ∇v⟩ = ∫_Ω ⟨G, ∇v⟩` for every `v ∈ H¹₀(Ω)`, with `G ∈ Lᵖ(Ω)`. This file
proves the `W^{1,p}` estimate up to the curved boundary,

`‖∇u‖_{Lᵖ} ≤ C ‖G‖_{Lᵖ(Ω)}`, `2 < p < ∞`,

for every such `u` whose gradient lies in `Lᵖ` and vanishes off a set `s` on which the
coefficients are close to a constant elliptic matrix `A` and `Dγ` is close to a constant
(`TauCeti.PDE.exists_eLpNorm_gradient_le_of_norm_sub_le_of_graph`). The constant `C` and the
tolerance `δ` depend only on `n`, `p`, the ellipticity constants `λ, Λ` of `A` and the bound `K`.
For `Dγ` continuous at a point `x₀` of the graph (for instance a `C¹` graph) and coefficients
continuous up to the boundary at `x₀`, `s` can be a small ball centred at `x₀` and `A = a(x₀)`:
this is the estimate for solutions supported near a boundary point, the local piece that a
partition of unity can assemble into a global `W^{1,p}` estimate on a domain with `C¹` boundary.
Only the oscillation of `Dγ` on `s` enters, not a modulus of continuity of `Dγ`, so beyond this
continuity no Hölder or Dini condition on the boundary is needed. It is the curved
counterpart of the flat-boundary estimate
`TauCeti.PDE.exists_eLpNorm_gradient_le_of_norm_sub_le_of_ae_gradient_eq_zero`. The same estimate
holds for coefficients of small mean oscillation on the parts in `Ω` of the balls centred in
`closure Ω`, with frozen matrices that may change from ball to ball, neither continuity nor symmetry
of `a` being assumed (`TauCeti.PDE.exists_eLpNorm_gradient_le_of_setAverage_inter_le_of_graph`).

For local solutions near a curved boundary portion the integrability of the gradient is a
conclusion rather than an assumption
(`TauCeti.PDE.exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le_of_graph`): if an
open set `Ω` agrees with the region above the graph inside a ball `B(x₀, ρ)` centred on the graph,
`u ∈ H¹(Ω)` solves the equation in `Ω` and vanishes on `∂Ω ∩ B(x₀, ρ)`, and `G ∈ Lᵖ`, then
`∇u ∈ Lᵖ(Ω ∩ B(x₀, θρ))` and

`‖∇u‖_{Lᵖ(Ω ∩ B(x₀, θρ))} ≤`
`  C (‖G‖_{Lᵖ(Ω ∩ B(x₀, ρ))} + |B(x₀, ρ)|^(1/p - 1/2) ‖∇u‖_{L²(Ω ∩ B(x₀, ρ))})`,

with `C`, `θ` and the tolerance `δ` depending only on `n`, `p`, `λ, Λ` and `K`. Nothing is assumed
about `Ω` or `a` away from `B(x₀, ρ)`.

These three estimates also hold with constants depending on `λ` and `Λ` only through a bound
`ratio` for `Λ / λ`: dividing `a`, the frozen matrices and `G` by `λ` does not change the solutions,
turns the ellipticity constants of the frozen matrices into `1, Λ / λ` and a deviation `δ λ` of `a`
from them into `δ`. In these forms the deviation of the coefficients is measured as `δ λ`, the
oscillation of `Dγ` still as `δ`, and the datum enters as `‖G‖_{Lᵖ} / λ` (in the `TauCeti.PDE`
namespace, `exists_eLpNorm_gradient_le_of_norm_sub_le_of_graph_of_le_mul`,
`exists_eLpNorm_gradient_le_of_setAverage_inter_le_of_graph_of_le_mul` and
`exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le_of_graph_of_le_mul`).

A covering of `closure Ω` by such balls assembles these local statements into global regularity
on a bounded domain with `C¹` boundary
(`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph`): if
near each frontier point `Ω` is the region above the graph of a `C¹` function with bounded
derivative (`Set.HasC1GraphBoundary`), and `a` is uniformly elliptic on `closure Ω` and continuous
within `Ω` at its points, then every `u ∈ H¹₀(Ω)` solving the equation with `G ∈ Lᵖ(Ω)` has
`∇u ∈ Lᵖ(Ω)` and

`‖∇u‖_{Lᵖ(Ω)} ≤ C ‖G‖_{Lᵖ(Ω)}`,

with `C` depending on `Ω`, `p` and `a`. This is the global `W^{1,p}` regularity of the Dirichlet
problem for `2 < p < ∞` on a `C¹` domain with coefficients continuous up to the boundary.

## The argument

The coefficient-pullback and Sobolev-flattening transfer lemmas for the shear
`Φ = TauCeti.shearAlong γ ν` live in
`TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp.Coefficients` and
`TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp.Flattening`.

The shear `Φ = TauCeti.shearAlong γ ν`, `Φ y = y + γ y ν`, maps the half-space
`H = {0 < ⟪y, ν⟫}` onto `Ω`, with inverse the shear `Ψ` by `-γ`. Its derivative is a transvection,
of Jacobian determinant one (`TauCeti.det_fderiv_shearAlong`), so `Φ` preserves volume
(`TauCeti.measurePreserving_shearAlong`), and `DΨ(Φ y)` is the inverse of `DΦ(y)`, of norm at most
`1 + K`. The flattened function `v = u ∘ Φ` vanishes off `H`, and solves
`-∂ᵢ(a'ⁱʲ ∂ⱼv) = -div G'` weakly in `H`
(`TauCeti.PDE.energyFormH1_compL_eq_setIntegral_add_setIntegral_inner`), with
`a'(y) = DΨ(Φ y) a(Φ y) DΨ(Φ y)ᵀ` and `G'(y) = DΨ(Φ y) G(Φ y)`. Where `∇v` does not vanish, `a'`
is close to the constant matrix `A' = DΨ(x₀) A DΨ(x₀)ᵀ`, which is uniformly elliptic with constants
depending on `λ, Λ, K`, so the flat estimate bounds `‖∇v‖_{Lᵖ}` by `‖G'‖_{Lᵖ(H)}`
(`TauCeti.PDE.eLpNorm_gradient_le_of_shearAlong`). Since `Φ` preserves volume and `DΦ`, `DΨ` are
bounded by `1 + K`, the norms of `∇u` and `∇v`, and of `G` and `G'`, agree up to factors `1 + K`.
For coefficients of small mean oscillation, `a'` is replaced off `Φ⁻¹(s)`, where `∇v` vanishes, by
`a ∘ Φ` transformed with `DΨ` frozen at `x₀`
(`TauCeti.PDE.exists_eqOn_pullbackPrincipal_and_norm_sub_le`). On a half-ball `B(c, r) ∩ H` this
deviates in mean from `DΨ(x₀) A DΨ(x₀)ᵀ`, for the matrix `A` frozen on `B(Φ c, (1 + K) r) ∩ Ω`, by
a multiple of the tolerance
(`TauCeti.PDE.uniformlyEllipticOn_pullbackPrincipal_and_setAverage_le_of_shearAlong`): `Φ` maps the
half-ball into that set and preserves volume, and the half-ball has at least half the measure of
the ball.

For the local estimate the shear carries `Ω ∩ B(x₀, ρ)` to an open set `U'` that agrees with `H`
inside the ball of radius `2R`, `R = ρ / (4 (1 + K))`, about the point `Ψ x₀` of the hyperplane,
since `Φ` and `Ψ` are `(1 + K)`-Lipschitz
(`TauCeti.preimage_shearAlong_inter_ball_inter_ball_eq`). The restriction of `u` to
`Ω ∩ B(x₀, ρ)` solves the equation tested against `H¹₀`, so the flattened function `v = u ∘ Φ`
solves the transformed equation in `U'`
(`TauCeti.PDE.exists_w1p_value_gradient_and_energyFormH1_eq_of_shearAlong`), and it vanishes on the
flat boundary portion (`TauCeti.PDE.exists_w1p0_value_ae_eq_mul_of_shearAlong`): for a cutoff `ψ`
equal to one on `B(x₀, ρ / 2)`, `ψ u ∈ H¹₀(Ω)` restricts to `H¹₀(Ω ∩ B(x₀, ρ))` and is carried to
`H¹₀(U')`. The local statement near a flat boundary portion
`TauCeti.PDE.exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le` then applies to `v`
on the ball of radius `R`, and the norms are carried back by the shear
(`TauCeti.PDE.eLpNorm_gradient_inter_ball_le_of_shearAlong`).

For the global estimate, around each point `x` of `closure Ω` the coefficient `a` is within the
tolerance `δ` of the elliptic matrix `a(x)` on `Ω ∩ B(x, ρ)` for small `ρ`. At a frontier point the
local statement near a curved boundary portion applies, with `Dγ` within `δ` of `Dγ(x)`; at an
interior point interior regularity for coefficients close to a constant elliptic matrix
(`TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_norm_sub_le`) applies. Finitely many
of these balls cover the compact set `closure Ω`, and the `Lᵖ` norm on `Ω` is at most the sum of
those on the pieces. This bounds `‖∇u‖_{Lᵖ(Ω)}` by `C (‖G‖_{Lᵖ(Ω)} + ‖∇u‖_{L²(Ω)})`, and the
energy estimate `λ ‖∇u‖_{L²(Ω)} ≤ ‖G‖_{L²(Ω)} ≤ |Ω|^(1/2 - 1/p) ‖G‖_{Lᵖ(Ω)}` removes the last
term. The resulting bound is finite, so `∇u ∈ Lᵖ(Ω)`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 6.2 (flattening the boundary) and Section 9.5 (the `W^{2,p}` estimate near the boundary,
  by flattening and freezing the coefficients).
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate Studies
  in Mathematics 96, American Mathematical Society, 2008 (`Lᵖ` estimates for divergence-form
  equations near the boundary).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### The a priori estimate up to a differentiable graph -/

/-- **The `W^{1,p}` estimate up to a differentiable graph, near an elliptic matrix.** Let
`2 < p < ∞`, `0 < λ ≤ Λ` and `K ≥ 0`. There are constants `C` and `δ > 0`, depending only on `n`,
`p`, `λ`, `Λ` and `K`, with the following property. Let `ν` be a unit vector, let `γ` be
differentiable, invariant under translation along `ν`, with `‖Dγ‖ ≤ K`, and let
`Ω = {x | γ x < ⟪x, ν⟫}` be the region above its graph. Let `A` be a constant matrix, uniformly
elliptic with constants `λ, Λ` and not necessarily symmetric, and let `s` be a measurable set on
which `Dγ` is within `δ` of `Dγ(x₀)` and on whose part in `Ω` the bilinear form of `a`, measurable
on `Ω`, is within `δ` of that of `A`, in operator norm. Let `u ∈ H¹(ℝ^{n+1})` vanish off `Ω`, let
`∇u` vanish off `s`, and let `u` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, that is
`∫_Ω ⟨a ∇u, ∇v⟩ = ∫_Ω ⟨G, ∇v⟩` for every `v ∈ H¹₀(Ω)`, with `G ∈ Lᵖ(Ω)`. If `∇u` lies in `Lᵖ`,
then

`‖∇u‖_{Lᵖ} ≤ C ‖G‖_{Lᵖ(Ω)}`.

No continuity of `a` or of `Dγ`, and no bound on `a` off `s`, are assumed. For `γ = 0` the region
`Ω` is a half-space and this is the flat estimate
`TauCeti.PDE.exists_eLpNorm_gradient_le_of_norm_sub_le_of_ae_gradient_eq_zero`. -/
theorem exists_eLpNorm_gradient_le_of_norm_sub_le_of_graph {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ∞) (lam Lam : ℝ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Ω : Opens E} {ν : E} {γ : E → ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {s : Set E} {x₀ : E},
        ‖ν‖ = 1 → Differentiable ℝ γ → (∀ x (t : ℝ), γ (x + t • ν) = γ x) →
        (∀ x, ‖fderiv ℝ γ x‖ ≤ K) → (∀ x, x ∈ Ω ↔ γ x < ⟪x, ν⟫_ℝ) → MeasurableSet s →
        AEStronglyMeasurable a (volume.restrict Ω) →
        UniformlyEllipticOn univ (fun _ : E => A) lam Lam →
        (∀ x ∈ s, ‖fderiv ℝ γ x - fderiv ℝ γ x₀‖ ≤ δ) →
        (∀ x ∈ s, x ∈ Ω → ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
        ∀ (u : W1p volume (⊤ : Opens E) 2) (G : E → E),
          (∀ᵐ x, x ∉ Ω → W1p.value u x = 0) → (∀ᵐ x, x ∉ s → W1p.gradient u x = 0) →
          (∀ v : W1p0 volume Ω 2,
            energyFormH1 a 0 0 (W1p.restrictL (le_top : Ω ≤ ⊤) u) (v : W1p volume Ω 2) =
              ∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) →
          MemLp (W1p.gradient u : E → E) p volume → MemLp G p (volume.restrict Ω) →
          eLpNorm (W1p.gradient u : E → E) p volume ≤ C * eLpNorm G p (volume.restrict Ω) := by
  obtain ⟨C₀, δ₀, hδ₀, hflat⟩ := exists_eLpNorm_gradient_le_of_norm_sub_le_of_ae_gradient_eq_zero
    (n := n) hp hp_top (1 * lam / (1 + K) ^ 2)
    ((1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam)
  set D : ℝ := (1 + K) ^ 2 + 2 * |Lam| * (1 + K)
  have hD : 0 < D := by positivity
  refine ⟨(1 + K) ^ 2 * C₀, δ₀ / D, div_pos hδ₀ hD, ?_⟩
  intro Ω ν γ a A s x₀ hν hγd hγν hK hΩ hs ha hA hγs has u G hu0 hus hu hgp hGp
  -- The half-space `H = {0 < ⟪y, ν⟫}`, carried onto `Ω` by the shear `Φ = shearAlong γ ν`.
  let H : Opens E := ⟨{y | 0 < ⟪y, ν⟫_ℝ}, isOpen_lt continuous_const (by fun_prop)⟩
  have hΩ' : (Ω : Set E) = {x | γ x < ⟪x, ν⟫_ℝ} := Set.ext hΩ
  have hpre : shearAlong γ ν ⁻¹' (Ω : Set E) = H := hΩ' ▸ preimage_shearAlong_setOf_lt_inner hν hγν
  have hmpH : MeasurePreserving (shearAlong γ ν) (volume.restrict H) (volume.restrict Ω) :=
    hΩ' ▸ measurePreserving_shearAlong_restrict volume hν hγd.continuous.measurable hγν
  -- The flat estimate for the transformed coefficient, with the constant matrix
  -- `A' = DΨ(x₀) A DΨ(x₀)ᵀ`.
  exact eLpNorm_gradient_le_of_shearAlong hν hγd hγν hK hΩ (H := H) (fun _ => Iff.rfl)
    (fun _ _ => rfl) (fun v G' hv0 hvs hvb hvp hG'p => hflat (H := H) (ν := ν) (c₀ := 0)
      (A := pullbackPrincipal (shearAlong γ ν) (fun _ => A) (shearAlong (-γ) ν x₀))
      (s := shearAlong γ ν ⁻¹' s) (fun h => by simp [h] at hν) (fun _ => Iff.rfl)
      (hs.preimage (differentiable_shearAlong hγd).continuous.measurable)
      (aestronglyMeasurable_pullbackPrincipal_shearAlong hγd hγν hmpH ha)
      (uniformlyEllipticOn_pullbackPrincipal_shearAlong_const hν.le hγd hγν hK hA _)
      (fun y hys hyH => (norm_matrixBilinearForm_pullbackPrincipal_sub_le hν.le hγd hγν hK
        ((hA.opNorm_matrixBilinearForm_le (mem_univ x₀)).trans (le_abs_self Lam))
        (has _ hys (by rw [← SetLike.mem_coe, ← hpre] at hyH; exact hyH)) (hγs _ hys)).trans
        (div_mul_cancel₀ δ₀ hD.ne').le)
      v G' hv0 hvs hvb hvp hG'p) hu0 hus hu hgp hGp

/-- **The `W^{1,p}` estimate up to a differentiable graph, near an elliptic matrix, normalized by
the ellipticity constant.** Let `2 < p < ∞`, fix `ratio` and `K ≥ 0`. There are constants `C` and
`δ > 0`, depending only on `n`, `p`, `ratio` and `K`, with the following property. Let `ν` be a
unit vector, let `γ` be differentiable, invariant under translation along `ν`, with `‖Dγ‖ ≤ K`, and
let `Ω = {x | γ x < ⟪x, ν⟫}`. Let `A` be a constant matrix, uniformly elliptic with constants
`λ ≤ Λ ≤ ratio · λ`, and let `s` be a measurable set on which `Dγ` is within `δ` of `Dγ(x₀)` and
the bilinear form of `a` is within `δ λ` of that of `A` on `s ∩ Ω`. Let `u ∈ H¹(ℝ^{n+1})` vanish
off `Ω`, let `∇u` vanish off `s`, and let `u` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, with
`G ∈ Lᵖ(Ω)`. If `∇u` lies in `Lᵖ`, then

`‖∇u‖_{Lᵖ} ≤ C ‖G‖_{Lᵖ(Ω)} / λ`.

Compare `TauCeti.PDE.exists_eLpNorm_gradient_le_of_norm_sub_le_of_graph`, whose constant and
tolerance depend on `λ` and `Λ` separately. -/
theorem exists_eLpNorm_gradient_le_of_norm_sub_le_of_graph_of_le_mul {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ∞) (ratio : ℝ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Ω : Opens E} {ν : E} {γ : E → ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {s : Set E} {x₀ : E} {lam Lam : ℝ},
        ‖ν‖ = 1 → Differentiable ℝ γ → (∀ x (t : ℝ), γ (x + t • ν) = γ x) →
        (∀ x, ‖fderiv ℝ γ x‖ ≤ K) → (∀ x, x ∈ Ω ↔ γ x < ⟪x, ν⟫_ℝ) → MeasurableSet s →
        AEStronglyMeasurable a (volume.restrict Ω) →
        UniformlyEllipticOn univ (fun _ : E => A) lam Lam → Lam ≤ ratio * lam →
        (∀ x ∈ s, ‖fderiv ℝ γ x - fderiv ℝ γ x₀‖ ≤ δ) →
        (∀ x ∈ s, x ∈ Ω → ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ * lam) →
        ∀ (u : W1p volume (⊤ : Opens E) 2) (G : E → E),
          (∀ᵐ x, x ∉ Ω → W1p.value u x = 0) → (∀ᵐ x, x ∉ s → W1p.gradient u x = 0) →
          (∀ v : W1p0 volume Ω 2,
            energyFormH1 a 0 0 (W1p.restrictL (le_top : Ω ≤ ⊤) u) (v : W1p volume Ω 2) =
              ∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) →
          MemLp (W1p.gradient u : E → E) p volume → MemLp G p (volume.restrict Ω) →
          eLpNorm (W1p.gradient u : E → E) p volume ≤
            C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p (volume.restrict Ω)) := by
  obtain ⟨C, δ, hδ, h⟩ :=
    exists_eLpNorm_gradient_le_of_norm_sub_le_of_graph (n := n) hp hp_top 1 ratio K
  refine ⟨C, δ, hδ, fun {Ω ν γ a A s x₀ lam Lam} hν hγd hγν hK hΩ hs ham hA hratio hγs has u G hu0
    hus hu hgp hGp => ?_⟩
  have hlam := hA.pos
  -- The estimate at the constants `1, ratio`, applied to `λ⁻¹ a`, `λ⁻¹ A` and `λ⁻¹ G`.
  have key := h (A := lam⁻¹ • A) hν hγd hγν hK hΩ hs (ham.const_smul lam⁻¹)
    (hA.inv_smul_of_le_mul hratio) hγs
    (fun x hxs hxΩ => norm_matrixBilinearForm_inv_smul_sub_inv_smul_le hlam (has x hxs hxΩ))
    u (lam⁻¹ • G) hu0 hus
    (fun v => by
      simpa [integral_neg] using
        energyFormH1_smul_coefficients_eq_sub_of_eq (f := 0) (F := -G) lam⁻¹
          ((hu v).trans (by simp [integral_neg])))
    hgp (hGp.const_smul lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at key

open Metric in
/-- **The `W^{1,p}` estimate up to a differentiable graph, for coefficients of small mean
oscillation.** Let `2 < p < ∞`, `0 < λ ≤ Λ` and `K ≥ 0`. There are constants `C` and `δ > 0`,
depending only on `n`, `p`, `λ`, `Λ` and `K`, with the following property. Let `ν` be a unit
vector, let `γ` be differentiable, invariant under translation along `ν`, with `‖Dγ‖ ≤ K`, and
let `Ω = {x | γ x < ⟪x, ν⟫}` be the region above its graph. Let `a` be a coefficient matrix,
measurable on `Ω` and bounded by `Λ` there, of small mean oscillation on the parts in `Ω` of the
balls centred in `{x | γ x ≤ ⟪x, ν⟫}`: for every such ball `B` some constant matrix `A`,
uniformly elliptic with constants `λ, Λ`, has `⨍_{B ∩ Ω} ‖a - A‖ ≤ δ`, in the operator norm of
the attached bilinear forms. Let `s` be a measurable set on which `Dγ` is within `δ` of `Dγ(x₀)`.
Let `u ∈ H¹(ℝ^{n+1})` vanish off `Ω`, let `∇u` vanish off `s`, and let `u` solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, that is `∫_Ω ⟨a ∇u, ∇v⟩ = ∫_Ω ⟨G, ∇v⟩` for every
`v ∈ H¹₀(Ω)`, with `G ∈ Lᵖ(Ω)`. If `∇u` lies in `Lᵖ`, then

`‖∇u‖_{Lᵖ} ≤ C ‖G‖_{Lᵖ(Ω)}`.

Neither continuity nor symmetry of `a` is assumed, and the frozen matrices `A` may change from
ball to ball. For `γ = 0` this is the flat estimate
`TauCeti.PDE.exists_eLpNorm_gradient_le_of_setAverage_inter_le`; for coefficients close to a
single matrix on `s` see `TauCeti.PDE.exists_eLpNorm_gradient_le_of_norm_sub_le_of_graph`. -/
theorem exists_eLpNorm_gradient_le_of_setAverage_inter_le_of_graph {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ∞) (lam Lam : ℝ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Ω : Opens E} {ν : E} {γ : E → ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {s : Set E} {x₀ : E},
        ‖ν‖ = 1 → Differentiable ℝ γ → (∀ x (t : ℝ), γ (x + t • ν) = γ x) →
        (∀ x, ‖fderiv ℝ γ x‖ ≤ K) → (∀ x, x ∈ Ω ↔ γ x < ⟪x, ν⟫_ℝ) → MeasurableSet s →
        AEStronglyMeasurable a (volume.restrict Ω) →
        (∀ x ∈ Ω, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        (∀ x ∈ s, ‖fderiv ℝ γ x - fderiv ℝ γ x₀‖ ≤ δ) →
        (∀ (c : E) (r : ℝ), γ c ≤ ⟪c, ν⟫_ℝ → 0 < r →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r ∩ Ω, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
        ∀ (u : W1p volume (⊤ : Opens E) 2) (G : E → E),
          (∀ᵐ x, x ∉ Ω → W1p.value u x = 0) → (∀ᵐ x, x ∉ s → W1p.gradient u x = 0) →
          (∀ v : W1p0 volume Ω 2,
            energyFormH1 a 0 0 (W1p.restrictL (le_top : Ω ≤ ⊤) u) (v : W1p volume Ω 2) =
              ∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) →
          MemLp (W1p.gradient u : E → E) p volume → MemLp G p (volume.restrict Ω) →
          eLpNorm (W1p.gradient u : E → E) p volume ≤ C * eLpNorm G p (volume.restrict Ω) := by
  obtain ⟨C₀, δ₀, hδ₀, hflat⟩ := exists_eLpNorm_gradient_le_of_setAverage_inter_le (n := n) hp
    hp_top (1 * lam / (1 + K) ^ 2) ((1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam)
  set D : ℝ := 2 * (1 + K) ^ 2 * (1 + K) ^ (n + 1) + 2 * |Lam| * (1 + K)
  have hD : 0 < D := by positivity
  refine ⟨(1 + K) ^ 2 * C₀, δ₀ / D, div_pos hδ₀ hD, ?_⟩
  intro Ω ν γ a s x₀ hν hγd hγν hK hΩ hs ha hbd hγs hosc u G hu0 hus hu hgp hGp
  -- The half-space `H = {0 < ⟪y, ν⟫}`, carried onto `Ω` by the shear `Φ = shearAlong γ ν`.
  let H : Opens E := ⟨{y | 0 < ⟪y, ν⟫_ℝ}, isOpen_lt continuous_const (by fun_prop)⟩
  have hΩ' : (Ω : Set E) = {x | γ x < ⟪x, ν⟫_ℝ} := Set.ext hΩ
  have hpre : shearAlong γ ν ⁻¹' (Ω : Set E) = H := hΩ' ▸ preimage_shearAlong_setOf_lt_inner hν hγν
  have hmpH : MeasurePreserving (shearAlong γ ν) (volume.restrict H) (volume.restrict Ω) :=
    hΩ' ▸ measurePreserving_shearAlong_restrict volume hν hγd.continuous.measurable hγν
  -- The flattened coefficient, with the derivative of the chart frozen at `x₀` off `Φ⁻¹(s)`,
  -- has small mean oscillation on the half-balls.
  obtain ⟨b, hbeq, hbm, hbbd, hbA⟩ := exists_eqOn_pullbackPrincipal_and_norm_sub_le hν.le hγd hγν hK
    hpre.symm.le hmpH ha hbd hs (div_pos hδ₀ hD).le hγs
  have hbosc (c : E) (r : ℝ) (hc : (0 : ℝ) ≤ ⟪c, ν⟫_ℝ) (hr : 0 < r) :
      ∃ A' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (ball c r) (fun _ => A') (1 * lam / (1 + K) ^ 2)
          ((1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam) ∧
        ⨍ y in ball c r ∩ (H : Set E), ‖matrixBilinearForm (b y) - matrixBilinearForm A'‖ ≤
          δ₀ := by
    -- Freeze `a` on the ball about the image of the centre, which lies in `{γ ≤ ⟪·, ν⟫}`.
    obtain ⟨A, hA, havgA⟩ := hosc (shearAlong γ ν c) ((1 + K) * r)
      (by linarith [real_inner_shearAlong_sub hν hγν c]) (by positivity)
    obtain ⟨hA', havg⟩ := uniformlyEllipticOn_pullbackPrincipal_and_setAverage_le_of_shearAlong
      hν.le hγd hγν hK (H := (H : Set E)) hpre.symm.le Ω.isOpen.measurableSet ha hbd hbA hr
      (volume.addHaar_real_ball_le_two_mul_addHaar_real_ball_inter_setOf_lt_inner
        (fun h => by simp [h] at hν) hc) hA havgA
    refine ⟨_, hA', havg.trans_eq ?_⟩
    rw [← add_mul]
    exact mul_div_cancel₀ δ₀ hD.ne'
  -- The flat estimate for small mean oscillation, applied to `b`.
  exact eLpNorm_gradient_le_of_shearAlong hν hγd hγν hK hΩ (H := H) (fun _ => Iff.rfl) hbeq
    (fun v G' hv0 _ hvb hvp hG'p => hflat (H := H) (ν := ν) (c₀ := 0) (a := b)
      (fun h => by simp [h] at hν) (fun _ => Iff.rfl) hbm hbbd hbosc v G' hv0
      (energyFormH1_ofTestFunctionₗ_eq_setIntegral_inner_of_forall_w1p0 hvb) hvp hG'p)
    hu0 hus hu hgp hGp

open Metric in
/-- **The `W^{1,p}` estimate up to a differentiable graph, for coefficients of small mean
oscillation, normalized by the ellipticity constant.** Let `2 < p < ∞`, fix `ratio` and `K ≥ 0`.
There are constants `C` and `δ > 0`, depending only on `n`, `p`, `ratio` and `K`, with the
following property. Let `ν` be a unit vector, let `γ` be differentiable, invariant under translation
along `ν`, with `‖Dγ‖ ≤ K`, and let `Ω = {x | γ x < ⟪x, ν⟫}`. Let `a` be a coefficient matrix,
measurable on `Ω` and bounded by `Λ ≤ ratio · λ` there, such that for every ball `B` centred in
`{x | γ x ≤ ⟪x, ν⟫}` some constant matrix `A`, uniformly elliptic with constants `λ, Λ`, has
`⨍_{B ∩ Ω} ‖a - A‖ ≤ δ λ`. Let `s` be a measurable set on which `Dγ` is within `δ` of `Dγ(x₀)`.
Let `u ∈ H¹(ℝ^{n+1})` vanish off `Ω`, let `∇u` vanish off `s`, and let `u` solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, with `G ∈ Lᵖ(Ω)`. If `∇u` lies in `Lᵖ`, then

`‖∇u‖_{Lᵖ} ≤ C ‖G‖_{Lᵖ(Ω)} / λ`.

Compare `TauCeti.PDE.exists_eLpNorm_gradient_le_of_setAverage_inter_le_of_graph`, whose constant
and threshold depend on `λ` and `Λ` separately. -/
theorem exists_eLpNorm_gradient_le_of_setAverage_inter_le_of_graph_of_le_mul {p : ℝ≥0∞}
    (hp : 2 < p) (hp_top : p ≠ ∞) (ratio : ℝ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Ω : Opens E} {ν : E} {γ : E → ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {s : Set E} {x₀ : E} {lam Lam : ℝ},
        ‖ν‖ = 1 → Differentiable ℝ γ → (∀ x (t : ℝ), γ (x + t • ν) = γ x) →
        (∀ x, ‖fderiv ℝ γ x‖ ≤ K) → (∀ x, x ∈ Ω ↔ γ x < ⟪x, ν⟫_ℝ) → MeasurableSet s →
        AEStronglyMeasurable a (volume.restrict Ω) →
        (∀ x ∈ Ω, ‖matrixBilinearForm (a x)‖ ≤ Lam) → Lam ≤ ratio * lam →
        (∀ x ∈ s, ‖fderiv ℝ γ x - fderiv ℝ γ x₀‖ ≤ δ) →
        (∀ (c : E) (r : ℝ), γ c ≤ ⟪c, ν⟫_ℝ → 0 < r →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r ∩ Ω, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤
                δ * lam) →
        ∀ (u : W1p volume (⊤ : Opens E) 2) (G : E → E),
          (∀ᵐ x, x ∉ Ω → W1p.value u x = 0) → (∀ᵐ x, x ∉ s → W1p.gradient u x = 0) →
          (∀ v : W1p0 volume Ω 2,
            energyFormH1 a 0 0 (W1p.restrictL (le_top : Ω ≤ ⊤) u) (v : W1p volume Ω 2) =
              ∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) →
          MemLp (W1p.gradient u : E → E) p volume → MemLp G p (volume.restrict Ω) →
          eLpNorm (W1p.gradient u : E → E) p volume ≤
            C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p (volume.restrict Ω)) := by
  obtain ⟨C, δ, hδ, h⟩ :=
    exists_eLpNorm_gradient_le_of_setAverage_inter_le_of_graph (n := n) hp hp_top 1 ratio K
  refine ⟨C, δ, hδ, fun {Ω ν γ a s x₀ lam Lam} hν hγd hγν hK hΩ hs ham hbd hratio hγs hosc u G
    hu0 hus hu hgp hGp => ?_⟩
  -- `λ > 0`: a frozen matrix exists on a ball centred at the point `γ(0) ν` of the graph.
  have hc : γ (γ 0 • ν) ≤ ⟪γ 0 • ν, ν⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one,
      ← zero_add (γ 0 • ν), hγν]
  obtain ⟨A, hA, -⟩ := hosc _ 1 hc one_pos
  have hlam := hA.pos
  -- The estimate at the constants `1, ratio`, applied to `λ⁻¹ a` and `λ⁻¹ G`.
  have key := h hν hγd hγν hK hΩ hs (ham.const_smul lam⁻¹)
    (fun x hx => norm_matrixBilinearForm_inv_smul_le_of_le_mul hlam (hbd x hx) hratio) hγs
    (fun c r hc hr => (hosc c r hc hr).imp' (lam⁻¹ • ·) fun A hA =>
      ⟨hA.1.inv_smul_of_le_mul hratio,
        setAverage_norm_matrixBilinearForm_inv_smul_sub_inv_smul_le hlam hA.2⟩)
    u (lam⁻¹ • G) hu0 hus
    (fun v => by
      simpa [integral_neg] using
        energyFormH1_smul_coefficients_eq_sub_of_eq (f := 0) (F := -G) lam⁻¹
          ((hu v).trans (by simp [integral_neg])))
    hgp (hGp.const_smul lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at key

/-! ### The local estimate near a curved boundary portion -/

section Local

open Metric InnerProductSpace
open scoped Distributions Gradient

/-- **Local `W^{1,p}` regularity near a curved boundary portion.** Let `2 < p < ∞`,
`0 < λ ≤ Λ` and `K ≥ 0`. There are constants `C`, `δ > 0` and `θ > 0`, depending only on `n`, `p`,
`λ`, `Λ` and `K`, with the following property. Let `ν` be a unit vector, let `γ` be
differentiable, invariant under translation along `ν`, with `‖Dγ‖ ≤ K`, and let `x₀` lie on its
graph, `γ x₀ = ⟪x₀, ν⟫`. Let `Ω` be open and agree inside `B(x₀, ρ)` with the region
`{γ x < ⟪x, ν⟫}` above the graph, so that inside `B(x₀, ρ)` the boundary of `Ω` is the graph of
`γ`, and let `Dγ` be within `δ` of `Dγ(x₀)` on `B(x₀, ρ)`. Let `A` be a constant matrix, uniformly
elliptic with constants `λ, Λ` and not necessarily symmetric, and let `a` be measurable on
`Ω ∩ B(x₀, ρ)` with bilinear form within `δ` of that of `A`, in operator norm, there. Let
`u ∈ H¹(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, tested against test functions, and
vanish on the curved boundary portion: `χ u ∈ H¹₀(Ω)` for every smooth `χ` compactly supported in
`B(x₀, ρ)`. If `G ∈ Lᵖ(Ω ∩ B(x₀, ρ))`, then `∇u ∈ Lᵖ(Ω ∩ B(x₀, θρ))` and

`‖∇u‖_{Lᵖ(Ω ∩ B(x₀, θρ))} ≤`
`  C (‖G‖_{Lᵖ(Ω ∩ B(x₀, ρ))} + |B(x₀, ρ)|^(1/p - 1/2) ‖∇u‖_{L²(Ω ∩ B(x₀, ρ))})`.

Nothing is assumed about the integrability of `u` or `∇u` beyond `u ∈ H¹(Ω)`, about the rest of
`∂Ω`, nor about `a` away from `Ω ∩ B(x₀, ρ)`. For a `C¹` graph and coefficients continuous up to
the boundary at `x₀`, `A` can be `a(x₀)` and `ρ` small. This is the curved counterpart of the
statement near a flat boundary portion
`TauCeti.PDE.exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le`, and the local
counterpart of the a priori estimate up to a graph
`TauCeti.PDE.exists_eLpNorm_gradient_le_of_norm_sub_le_of_graph`. -/
theorem exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le_of_graph {p : ℝ≥0∞}
    (hp : 2 < p) (hp_top : p ≠ ∞) (lam Lam : ℝ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∃ δ θ : ℝ, 0 < δ ∧ 0 < θ ∧
      ∀ {Ω : Opens E} {ν x₀ : E} {γ : E → ℝ} {ρ : ℝ}
        {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        ‖ν‖ = 1 → Differentiable ℝ γ → (∀ x (t : ℝ), γ (x + t • ν) = γ x) →
        (∀ x, ‖fderiv ℝ γ x‖ ≤ K) → γ x₀ = ⟪x₀, ν⟫_ℝ → 0 < ρ →
        (∀ x ∈ ball x₀ ρ, x ∈ Ω ↔ γ x < ⟪x, ν⟫_ℝ) →
        AEStronglyMeasurable a (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) →
        UniformlyEllipticOn univ (fun _ : E => A) lam Lam →
        (∀ x ∈ ball x₀ ρ, ‖fderiv ℝ γ x - fderiv ℝ γ x₀‖ ≤ δ) →
        (∀ x ∈ ball x₀ ρ, x ∈ Ω → ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
        ∀ (u : W1p volume Ω 2) (G : E → E),
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
          (∀ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
            tsupport χ ⊆ ball x₀ ρ → ∃ v : W1p0 volume Ω 2,
              W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω]
                fun x => χ x * W1p.value u x) →
          MemLp G p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) →
          MemLp (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ (θ * ρ))) ∧
            eLpNorm (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ (θ * ρ))) ≤
              C * (eLpNorm G p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) +
                volume (ball x₀ ρ) ^ (p.toReal⁻¹ - 2⁻¹) *
                  eLpNorm (W1p.gradient u) 2 (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ))) := by
  obtain ⟨C₀, δ₀, θ₀, hδ₀, hθ₀, -, hflat⟩ :=
    exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le (n := n) hp hp_top
      (1 * lam / (1 + K) ^ 2) ((1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam)
  set D : ℝ := (1 + K) ^ 2 + 2 * |Lam| * (1 + K)
  have hD : 0 < D := by positivity
  refine ⟨(1 + K) ^ 2 * C₀ * (4 * (1 + K)) ^ (n + 1), δ₀ / D, min θ₀ 1 / (4 * (1 + K) ^ 2),
    div_pos hδ₀ hD, by positivity, ?_⟩
  intro Ω ν x₀ γ ρ a A hν hγd hγν hK hx₀ hρ hΩ ha hA hγs has u G hu hu0 hGp
  -- The flat side: `y₀ = Ψ x₀` on the hyperplane `{⟪y, ν⟫ = 0}`, the radius `R = ρ / (4 (1 + K))`,
  -- and `U' = Φ⁻¹(Ω ∩ B(x₀, ρ))`, which is the half-space `H` inside `B(y₀, 2R)`.
  set y₀ := shearAlong (-γ) ν x₀
  set c₄ : ℝ≥0 := 4 * (1 + K)
  set R : ℝ := ρ / c₄
  have hc₄ : (c₄ : ℝ) = 4 * (1 + K) := by simp [c₄]
  have hR : 0 < R := by positivity
  obtain ⟨h2R, hθ1, hθρ⟩ := Internal.one_add_mul_two_mul_div_eq_and_min_div_sq_mul_le K θ₀ hρ
  rw [← hc₄] at h2R hθρ
  set U' : Opens E := ⟨shearAlong γ ν ⁻¹' ((Ω : Set E) ∩ ball x₀ ρ),
    (Ω.isOpen.inter isOpen_ball).preimage (differentiable_shearAlong hγd).continuous⟩
  let H : Opens E := ⟨{y | 0 < ⟪y, ν⟫_ℝ}, isOpen_lt continuous_const (by fun_prop)⟩
  have hU'H : (U' : Set E) ∩ ball y₀ (2 * R) = (H : Set E) ∩ ball y₀ (2 * R) :=
    preimage_shearAlong_inter_ball_inter_ball_eq hν
      (lipschitzWith_of_norm_hasFDerivAt_le (fun x ↦ (hγd x).hasFDerivAt) hK) hγν hΩ (by linarith)
  -- The flattened solution `v`, with value `u ∘ Φ` and gradient `DΦ* (∇u ∘ Φ)` on `U'`.
  obtain ⟨v, hv_val, hv_grad, hv_eq, ha', hG'p, hG', hgv₂⟩ :=
    exists_w1p_value_gradient_and_energyFormH1_eq_of_shearAlong hν.le hγd hγν hK (U' := U') rfl
      (t := (U' : Set E) ∩ ball y₀ R) inter_subset_left hp.le
      (by linarith [hA.upper_nonneg, div_pos hδ₀ hD]) ha
      (fun x hx => hA.opNorm_matrixBilinearForm_le_add (mem_univ 0) (has x hx.2 hx.1)) hu hGp
  -- The flat estimate on `B(y₀, R)`, with the constant matrix `A' = DΨ(x₀) A DΨ(x₀)ᵀ`.
  obtain ⟨hmem, hmain⟩ := hflat (Ω := U') (H := H) (y₀ := y₀) (R := R)
    (A := pullbackPrincipal (shearAlong γ ν) (fun _ => A) (shearAlong (-γ) ν x₀))
    (fun _ => Iff.rfl) (by simp [y₀, real_inner_shearAlong hν, hx₀]) hU'H ha'
    (uniformlyEllipticOn_pullbackPrincipal_shearAlong_const hν.le hγd hγν hK hA _)
    (fun y hy hyH => by
      have hy' : y ∈ (U' : Set E) ∩ ball y₀ (2 * R) := by
        rw [hU'H]
        exact ⟨hyH, ball_subset_ball (by linarith) hy⟩
      exact (norm_matrixBilinearForm_pullbackPrincipal_sub_le hν.le hγd hγν hK
        ((hA.opNorm_matrixBilinearForm_le (mem_univ x₀)).trans (le_abs_self Lam))
        (has _ hy'.1.2 hy'.1.1) (hγs _ hy'.1.2)).trans (div_mul_cancel₀ δ₀ hD.ne').le)
    v (pullbackDrift (shearAlong γ ν) G) hv_eq
    (fun χ hχ hχc hχs => exists_w1p0_value_ae_eq_mul_of_shearAlong hν.le hγd hγν hK hρ rfl hu0
      hv_val h2R.le hχ hχc hχs) hG'p
  -- Back to `Ω`, on `B(x₀, θρ)` with `(1 + K) θρ ≤ θ₀R`.
  have hX := eLpNorm_gradient_inter_ball_le_of_shearAlong hν.le hγd hγν hK (U' := U') rfl hθ1 hθρ
    hv_grad p
  -- `∇u ∈ Lᵖ` since `∇v ∈ Lᵖ` on the flat side; the norms carried back through the shear.
  have hc₄1 : 1 ≤ c₄ := one_le_mul_of_one_le_of_one_le (by norm_num) le_self_add
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (zero_lt_two.trans hp).ne').2
      (hX.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmem.eLpNorm_lt_top)),
    Internal.le_mul_add_mul_of_le_ball_div hc₄1 hρ x₀ y₀ hX hmain hG' hgv₂⟩

/-- **Local `W^{1,p}` regularity near a curved boundary portion, normalized by the ellipticity
constant.** Let `2 < p < ∞`, fix `ratio` and `K ≥ 0`. There are constants `C`, `δ > 0` and `θ > 0`,
depending only on `n`, `p`, `ratio` and `K`, with the following property. Let `ν` be a unit vector,
let `γ` be differentiable, invariant under translation along `ν`, with `‖Dγ‖ ≤ K`, and let `x₀` lie
on its graph. Let `Ω` be open and agree inside `B(x₀, ρ)` with the region `{γ x < ⟪x, ν⟫}`, and let
`Dγ` be within `δ` of `Dγ(x₀)` on `B(x₀, ρ)`. Let `A` be a constant matrix, uniformly elliptic with
constants `λ ≤ Λ ≤ ratio · λ`, and let `a` be measurable on `Ω ∩ B(x₀, ρ)` with bilinear form
within `δ λ` of that of `A`, in operator norm, there. Let `u ∈ H¹(Ω)` solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, tested against test functions, and vanish on the curved
boundary portion: `χ u ∈ H¹₀(Ω)` for every smooth `χ` compactly supported in `B(x₀, ρ)`. If
`G ∈ Lᵖ(Ω ∩ B(x₀, ρ))`, then `∇u ∈ Lᵖ(Ω ∩ B(x₀, θρ))` and

`‖∇u‖_{Lᵖ(Ω ∩ B(x₀, θρ))} ≤`
`  C (‖G‖_{Lᵖ(Ω ∩ B(x₀, ρ))} / λ + |B(x₀, ρ)|^(1/p - 1/2) ‖∇u‖_{L²(Ω ∩ B(x₀, ρ))})`.

Compare `TauCeti.PDE.exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le_of_graph`,
whose constants depend on `λ` and `Λ` separately. -/
theorem exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le_of_graph_of_le_mul
    {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ∞) (ratio : ℝ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∃ δ θ : ℝ, 0 < δ ∧ 0 < θ ∧
      ∀ {Ω : Opens E} {ν x₀ : E} {γ : E → ℝ} {ρ : ℝ}
        {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {lam Lam : ℝ},
        ‖ν‖ = 1 → Differentiable ℝ γ → (∀ x (t : ℝ), γ (x + t • ν) = γ x) →
        (∀ x, ‖fderiv ℝ γ x‖ ≤ K) → γ x₀ = ⟪x₀, ν⟫_ℝ → 0 < ρ →
        (∀ x ∈ ball x₀ ρ, x ∈ Ω ↔ γ x < ⟪x, ν⟫_ℝ) →
        AEStronglyMeasurable a (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) →
        UniformlyEllipticOn univ (fun _ : E => A) lam Lam → Lam ≤ ratio * lam →
        (∀ x ∈ ball x₀ ρ, ‖fderiv ℝ γ x - fderiv ℝ γ x₀‖ ≤ δ) →
        (∀ x ∈ ball x₀ ρ, x ∈ Ω →
          ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ * lam) →
        ∀ (u : W1p volume Ω 2) (G : E → E),
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
          (∀ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
            tsupport χ ⊆ ball x₀ ρ → ∃ v : W1p0 volume Ω 2,
              W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω]
                fun x => χ x * W1p.value u x) →
          MemLp G p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) →
          MemLp (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ (θ * ρ))) ∧
            eLpNorm (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ (θ * ρ))) ≤
              C * (ENNReal.ofReal lam⁻¹ *
                  eLpNorm G p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) +
                volume (ball x₀ ρ) ^ (p.toReal⁻¹ - 2⁻¹) *
                  eLpNorm (W1p.gradient u) 2 (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ))) := by
  obtain ⟨C, δ, θ, hδ, hθ, h⟩ :=
    exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le_of_graph (n := n) hp hp_top 1
      ratio K
  refine ⟨C, δ, θ, hδ, hθ, fun {Ω ν x₀ γ ρ a A lam Lam} hν hγd hγν hK hx₀ hρ hΩ ham hA hratio hγs
    has u G hu hu0 hGp => ?_⟩
  have hlam := hA.pos
  -- The estimate at the constants `1, ratio`, applied to `λ⁻¹ a`, `λ⁻¹ A` and `λ⁻¹ G`.
  have key := h (A := lam⁻¹ • A) hν hγd hγν hK hx₀ hρ hΩ (ham.const_smul lam⁻¹)
    (hA.inv_smul_of_le_mul hratio) hγs
    (fun x hx hxΩ => norm_matrixBilinearForm_inv_smul_sub_inv_smul_le hlam (has x hx hxΩ))
    u (lam⁻¹ • G)
    (fun φ => by
      simpa using energyFormH1_smul_coefficients_eq_of_eq (f := 0) lam⁻¹ ((hu φ).trans (by simp)))
    hu0 (hGp.const_smul lam⁻¹)
  rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at key
  exact key

end Local

/-! ### The global estimate on a bounded domain with `C¹` boundary -/

section Global

open Metric InnerProductSpace
open scoped Distributions Gradient Topology

/-- The local form of the global estimate at a point `x`, with radius `r` and constant `C`: for
every `u ∈ H¹₀(Ω)` solving `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, with `G ∈ Lᵖ(Ω)`,
`‖∇u‖_{Lᵖ(Ω ∩ B(x, r))} ≤ C (‖G‖_{Lᵖ(Ω)} + ‖∇u‖_{L²(Ω)})`. -/
private def HasLocalGradientLpEstimate (p : ℝ≥0∞) (Ω : Opens E)
    (a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (x : E) (r : ℝ) (C : ℝ≥0) : Prop :=
  ∀ (u : W1p volume Ω 2) (G : E → E), u ∈ w1p0Submodule volume Ω 2 →
    (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
    MemLp G p (volume.restrict Ω) →
    eLpNorm (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball x r)) ≤
      C * (eLpNorm G p (volume.restrict Ω) + eLpNorm (W1p.gradient u) 2 (volume.restrict Ω))

/-- **The local estimate at an interior point**, where the coefficients are continuous. -/
private theorem exists_hasLocalGradientLpEstimate_of_mem {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ⊤) {Ω : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict Ω)) {x : E}
    (hcont : ContinuousWithinAt a Ω x) {lam Lam : ℝ}
    (hA : UniformlyEllipticOn univ (fun _ : E => a x) lam Lam) (hx : x ∈ (Ω : Set E)) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0, HasLocalGradientLpEstimate p Ω a x r C := by
  obtain ⟨C₀, δ, hδ, h⟩ :=
    exists_memLp_gradient_ball_and_eLpNorm_le_of_norm_sub_le (n := n) hp hp_top lam Lam
  -- The codomain is given explicitly, so that the distance is that of the operator norm.
  obtain ⟨ε₁, hε₁, hε₁a⟩ := (Metric.continuousWithinAt_iff (β := E →L[ℝ] E →L[ℝ] ℝ)).1
    hcont.matrixBilinearForm δ hδ
  obtain ⟨ε₂, hε₂, hε₂Ω⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  set ρ := min ε₁ ε₂
  have hρ : 0 < ρ := lt_min hε₁ hε₂
  have hball : ball x ρ ⊆ Ω := (ball_subset_ball (min_le_right _ _)).trans hε₂Ω
  set W := volume (ball x ρ) ^ (p.toReal⁻¹ - 2⁻¹)
  have hW : W ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (measure_ball_pos volume x hρ).ne' measure_ball_lt_top.ne
  refine ⟨ρ / 2, half_pos hρ, C₀ * (max 1 W).toNNReal, fun u G _ hu hGp => ?_⟩
  have hle : volume.restrict (ball x ρ) ≤ volume.restrict (Ω : Set E) :=
    Measure.restrict_mono hball le_rfl
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl)).trans
    (ENNReal.le_coe_mul_add_of_le_mul_add_mul hW
      (h hρ hball (ha.mono_measure hle) hA (fun y hy => ?_) u G hu (hGp.mono_measure hle)).2
      (eLpNorm_mono_measure _ hle) (eLpNorm_mono_measure _ hle))
  -- `«E»` names the lemma's type argument, since `E` is a local notation token in this file.
  exact (dist_eq_norm («E» := E →L[ℝ] E →L[ℝ] ℝ) _ _).ge.trans
    (hε₁a (hball hy) (ball_subset_ball (min_le_left _ _) hy)).le

/-- **The local estimate at a frontier point**, where `Ω` is the region above a `C¹` graph and
the coefficients are continuous up to the boundary. -/
private theorem exists_hasLocalGradientLpEstimate_of_graph {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ⊤) {Ω : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict Ω)) {x : E}
    (hcont : ContinuousWithinAt a Ω x) {lam Lam : ℝ}
    (hA : UniformlyEllipticOn univ (fun _ : E => a x) lam Lam) (hx : x ∈ frontier (Ω : Set E))
    {ν : E} {γ : E → ℝ} {K : ℝ≥0} {r : ℝ} (hν : ‖ν‖ = 1) (hγ : ContDiff ℝ 1 γ)
    (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z) (hK : ∀ z, ‖fderiv ℝ γ z‖ ≤ K) (hr : 0 < r)
    (hpatch : ball x r ∩ Ω = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ}) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0, HasLocalGradientLpEstimate p Ω a x r C := by
  obtain ⟨C₀, δ, θ, hδ, hθ, h⟩ :=
    exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le_of_graph (n := n) hp hp_top
      lam Lam K
  have hxγ : γ x = ⟪x, ν⟫_ℝ := apply_eq_inner_of_mem_frontier isOpen_ball
    (norm_ne_zero_iff.1 (by rw [hν]; exact one_ne_zero)) hγ.continuous.continuousOn hγν hpatch
    (mem_ball_self hr) hx
  have hε₁ : ∃ ε > 0, ∀ y : E, dist y x < ε → dist (fderiv ℝ γ y) (fderiv ℝ γ x) < δ :=
    Metric.continuous_iff.1 (hγ.continuous_fderiv one_ne_zero) x δ hδ
  obtain ⟨ε₁, hε₁, hε₁γ⟩ := hε₁
  obtain ⟨ε₂, hε₂, hε₂a⟩ := (Metric.continuousWithinAt_iff (β := E →L[ℝ] E →L[ℝ] ℝ)).1
    hcont.matrixBilinearForm δ hδ
  set ρ := min r (min ε₁ ε₂)
  have hρ : 0 < ρ := lt_min hr (lt_min hε₁ hε₂)
  have hρr : ρ ≤ r := min_le_left _ _
  have hρ₁ : ρ ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₂ : ρ ≤ ε₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hΩ (y : E) (hy : y ∈ ball x ρ) : y ∈ Ω ↔ γ y < ⟪y, ν⟫_ℝ :=
    mem_iff_lt_inner_of_inter_eq hpatch (ball_subset_ball hρr hy)
  set W := volume (ball x ρ) ^ (p.toReal⁻¹ - 2⁻¹)
  have hW : W ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (measure_ball_pos volume x hρ).ne' measure_ball_lt_top.ne
  refine ⟨θ * ρ, mul_pos hθ hρ, C₀ * (max 1 W).toNNReal, fun u G hu0 hu hGp => ?_⟩
  have hle : volume.restrict ((Ω : Set E) ∩ ball x ρ) ≤ volume.restrict (Ω : Set E) :=
    Measure.restrict_mono inter_subset_left le_rfl
  refine ENNReal.le_coe_mul_add_of_le_mul_add_mul hW
    (h hν (hγ.differentiable one_ne_zero) hγν hK hxγ hρ hΩ
      (ha.mono_measure hle) hA (fun y hy => ?_) (fun y hy hyΩ => ?_) u G hu
      (fun χ hχ hχc _ => W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hχ hχc hu0)
      (hGp.mono_measure hle)).2
    (eLpNorm_mono_measure _ hle) (eLpNorm_mono_measure _ hle)
  · have hy' := hε₁γ y (lt_of_lt_of_le (mem_ball.1 hy) hρ₁)
    rw [dist_eq_norm] at hy'
    exact hy'.le
  · exact (dist_eq_norm («E» := E →L[ℝ] E →L[ℝ] ℝ) _ _).ge.trans
      (hε₂a hyΩ (ball_subset_ball hρ₂ hy)).le

/-- **The local estimate at every point of the closure.** -/
private theorem exists_hasLocalGradientLpEstimate_of_mem_closure {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ⊤) {Ω : Opens E}
    (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hcont : ∀ x ∈ closure (Ω : Set E), ContinuousWithinAt a Ω x)
    {lam Lam : ℝ} (hell : UniformlyEllipticOn (closure (Ω : Set E)) a lam Lam) {x : E}
    (hx : x ∈ closure (Ω : Set E)) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0, HasLocalGradientLpEstimate p Ω a x r C := by
  have hA : UniformlyEllipticOn univ (fun _ : E => a x) lam Lam :=
    uniformlyEllipticOn_iff.2
      ⟨hell.pos, hell.le, fun _ _ => (uniformlyEllipticOn_iff.1 hell).2.2 hx⟩
  by_cases hxΩ : x ∈ (Ω : Set E)
  · exact exists_hasLocalGradientLpEstimate_of_mem hp hp_top ha (hcont x hx) hA hxΩ
  · have hxf : x ∈ frontier (Ω : Set E) := ⟨hx, by rwa [Ω.isOpen.interior_eq]⟩
    obtain ⟨ν, γ, K, r, hν, hγ, hγν, hK, hr, hpatch⟩ := hasC1GraphBoundary_iff.1 hbdry x hxf
    exact exists_hasLocalGradientLpEstimate_of_graph hp hp_top ha (hcont x hx) hA hxf hν hγ hγν
      hK hr hpatch

/-- **The covering argument.** Finitely many of the local estimates cover the compact closure of
`Ω`, which bounds `‖∇u‖_{Lᵖ(Ω)}` by `C (‖G‖_{Lᵖ(Ω)} + ‖∇u‖_{L²(Ω)})`. -/
private theorem exists_eLpNorm_gradient_le_eLpNorm_two_of_contDiff_graph {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ⊤) {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hcont : ∀ x ∈ closure (Ω : Set E), ContinuousWithinAt a Ω x)
    {lam Lam : ℝ} (hell : UniformlyEllipticOn (closure (Ω : Set E)) a lam Lam) :
    ∃ C : ℝ≥0, ∀ (u : W1p volume Ω 2) (G : E → E), u ∈ w1p0Submodule volume Ω 2 →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
      MemLp G p (volume.restrict Ω) →
      eLpNorm (W1p.gradient u) p (volume.restrict Ω) ≤
        C * (eLpNorm G p (volume.restrict Ω) + eLpNorm (W1p.gradient u) 2 (volume.restrict Ω)) := by
  obtain ⟨C, hC⟩ := hΩ.isCompact_closure.exists_forall_eLpNorm_restrict_le_mul subset_closure
    (one_le_two.trans hp.le) (f := fun i : W1p volume Ω 2 × (E → E) => W1p.gradient i.1)
    (P := fun i => i.1 ∈ w1p0Submodule volume Ω 2 ∧
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 i.1 (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in Ω, ⟪i.2 x, ∇ (φ : E → ℝ) x⟫_ℝ) ∧ MemLp i.2 p (volume.restrict Ω))
    (N := fun i => eLpNorm i.2 p (volume.restrict Ω) +
      eLpNorm (W1p.gradient i.1) 2 (volume.restrict Ω)) fun x hx => by
    obtain ⟨r, hr, C, hC⟩ :=
      exists_hasLocalGradientLpEstimate_of_mem_closure hp hp_top hbdry ha hcont hell hx
    exact ⟨ball x r, ball_mem_nhds x hr, C, fun i ⟨hu0, hu, hGp⟩ => hC i.1 i.2 hu0 hu hGp⟩
  exact ⟨C, fun u G hu0 hu hGp => hC (u, G) ⟨hu0, hu, hGp⟩⟩

/-- **Global `W^{1,p}` regularity on a bounded domain with `C¹` boundary.** Let `2 < p < ∞` and
let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary (`Set.HasC1GraphBoundary`):
near each frontier point `x`, inside a ball `B(x, r)`, `Ω` is the region `{z | γ z < ⟪z, ν⟫}`
above the graph of a `C¹` function `γ` with bounded derivative, invariant under translation along
a unit vector `ν`. Let `a` be measurable on
`Ω`, uniformly elliptic with constants `λ, Λ` on `closure Ω`, not necessarily symmetric, and
continuous within `Ω` at every point of `closure Ω`. There is a constant `C` such that every
`u ∈ H¹₀(Ω)` solving `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, that is
`∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩` for every test function `φ`, with `G ∈ Lᵖ(Ω)`, has `∇u ∈ Lᵖ(Ω)`
and

`‖∇u‖_{Lᵖ(Ω)} ≤ C ‖G‖_{Lᵖ(Ω)}`.

The constant depends on `Ω`, its boundary charts, `p`, `λ`, `Λ` and `a`, but not on `u` or `G`.
Nothing is assumed about the integrability of `u` or `∇u` beyond `u ∈ H¹₀(Ω)`: the membership
`∇u ∈ Lᵖ(Ω)` is part of the conclusion. -/
theorem exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph {p : ℝ≥0∞}
    (hp : 2 < p) (hp_top : p ≠ ⊤) {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hcont : ∀ x ∈ closure (Ω : Set E), ContinuousWithinAt a Ω x)
    {lam Lam : ℝ} (hell : UniformlyEllipticOn (closure (Ω : Set E)) a lam Lam) :
    ∃ C : ℝ≥0, ∀ (u : W1p volume Ω 2) (G : E → E), u ∈ w1p0Submodule volume Ω 2 →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
      MemLp G p (volume.restrict Ω) →
      MemLp (W1p.gradient u) p (volume.restrict Ω) ∧
        eLpNorm (W1p.gradient u) p (volume.restrict Ω) ≤ C * eLpNorm G p (volume.restrict Ω) := by
  obtain ⟨C₀, h⟩ :=
    exists_eLpNorm_gradient_le_eLpNorm_two_of_contDiff_graph hp hp_top hΩ hbdry ha hcont hell
  -- The factor `|Ω|^(1/2 - 1/p) / λ` of the energy estimate.
  set V : ℝ≥0 := (volume (Ω : Set E) ^ (2⁻¹ - p.toReal⁻¹) * (ENNReal.ofReal lam)⁻¹).toNNReal
  refine ⟨C₀ * (1 + V), fun u G hu0 hu hGp => ?_⟩
  -- The energy estimate `‖∇u‖_{L²(Ω)} ≤ ‖G‖_{L²(Ω)} / λ`, and Hölder's inequality on `Ω`.
  have hw : eLpNorm (W1p.gradient u) 2 (volume.restrict Ω) ≤ V * eLpNorm G p (volume.restrict Ω) :=
    UniformlyEllipticOn.eLpNorm_gradient_two_le_toNNReal_mul_eLpNorm_of_mem_w1p0Submodule
      (hell.mono_set subset_closure) ha hΩ.measure_lt_top.ne hu0 hu hp.le hGp
  -- The bound implies `∇u ∈ Lᵖ(Ω)`, since `G ∈ Lᵖ(Ω)`.
  have hp0 : p ≠ 0 := (zero_lt_two.trans hp).ne'
  refine (and_iff_right_of_imp fun hle => (memLp_iff_eLpNorm_of_ne_zero hp0).2
    (hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hGp.eLpNorm_lt_top))).2 ?_
  calc eLpNorm (W1p.gradient u) p (volume.restrict Ω)
      ≤ C₀ * (eLpNorm G p (volume.restrict Ω) + eLpNorm (W1p.gradient u) 2 (volume.restrict Ω)) :=
        h u G hu0 hu hGp
    _ ≤ C₀ * (eLpNorm G p (volume.restrict Ω) + V * eLpNorm G p (volume.restrict Ω)) := by gcongr
    _ = ((C₀ * (1 + V) : ℝ≥0) : ℝ≥0∞) * eLpNorm G p (volume.restrict Ω) := by
        rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one]
        ring

end Global

end PDE

end TauCeti
