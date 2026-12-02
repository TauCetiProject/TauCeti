/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp
public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Regularity
import TauCeti.Analysis.Calculus.GraphFlattening.Volume
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.Analysis.PDE.Regularity.Boundary.VanishingMeanOscillation
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement.Lp
import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.ZeroOrderShift.Basic
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Data.ENNReal.Mul
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# `W^{1,p}` estimates up to a curved boundary for coefficients of small mean oscillation

Let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, bounded by `Λ`, neither symmetric nor
continuous in general, and of small mean oscillation below a radius `r₀`: on every ball `B` of
radius at most `r₀` some constant matrix `A`, uniformly elliptic with constants `0 < λ ≤ Λ`, has
mean deviation `⨍_B ‖a - A‖ ≤ δ` from `a`. Uniformly elliptic coefficients of vanishing mean
oscillation satisfy this for every `δ > 0` once `r₀` is small. Let `ν` be a unit vector and let
`γ : ℝ^{n+1} → ℝ` be differentiable, invariant under translation along `ν`, with `‖Dγ‖ ≤ K`, and let
`x₀` lie on its graph. Let `Ω` be open and agree inside `B(x₀, ρ)`, `ρ ≤ r₀`, with the region
`{γ x < ⟪x, ν⟫}` above the graph, and let `Dγ` be within `δ` of `Dγ(x₀)` on `B(x₀, ρ)`, as it is
for small `ρ` when `γ` is `C¹`. Let `u ∈ H¹(Ω)` solve

`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` in `Ω`

and vanish on the curved boundary portion, in the sense that `χ u ∈ H¹₀(Ω)` for every smooth `χ`
compactly supported in `B(x₀, ρ)`. This file proves the `W^{1,p}` estimate up to the curved boundary
portion, `2 < p < ∞`: if `u`, `∇u`, `G ∈ Lᵖ(Ω ∩ B(x₀, ρ))`, then

`‖∇u‖_{Lᵖ(Ω ∩ B(x₀, θρ))} ≤ C (‖G‖_{Lᵖ(Ω ∩ B(x₀, ρ))} + ρ⁻¹ ‖u‖_{Lᵖ(Ω ∩ B(x₀, ρ))}`
`  + |B(x₀, ρ)|^(1/p - 1/2) ‖∇u‖_{L²(Ω ∩ B(x₀, ρ))})`

(`TauCeti.PDE.exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le_of_graph`), with `C`, `θ` and
the threshold `δ` depending only on `n`, `p`, `λ`, `Λ` and `K`. It is the curved counterpart of the
estimate near a flat boundary portion
`TauCeti.PDE.exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le`, and the local estimate at the
boundary of a domain with `C¹` boundary from which, together with interior regularity for
coefficients of vanishing mean oscillation
`TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_memVMO`, the global `W^{1,p}` estimate
below is assembled by covering the closure. The membership `∇u ∈ Lᵖ(Ω ∩ B(x₀, ρ))` is an
a priori assumption.

**The global estimate.** Let `Ω` be a bounded open set with `C¹` graph boundary
(`Set.HasC1GraphBoundary`), and let `a` be uniformly elliptic with constants `λ, Λ` on `ℝ^{n+1}`
and of vanishing mean oscillation. Then there is a constant `C` such that every `u ∈ H¹₀(Ω)` solving
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, with `∇u ∈ Lᵖ(Ω)`, satisfies

`‖∇u‖_{Lᵖ(Ω)} ≤ C (‖G‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`, `2 < p < ∞`

(`TauCeti.PDE.exists_eLpNorm_gradient_le_of_memVMO_of_contDiff_graph`). This is the global
`W^{1,p}` estimate of the Dirichlet problem on a `C¹` domain for coefficients of vanishing mean
oscillation, with `‖u‖_{Lᵖ(Ω)}` on the right as in the global `W^{2,p}` estimate for such
coefficients (`TauCeti.PDE.exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph`), and with
`∇u ∈ Lᵖ(Ω)` an a priori assumption. For coefficients continuous up to
the boundary the integrability is a conclusion and `‖u‖_{Lᵖ(Ω)}` is absent
(`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph`).

## The argument

The shear `Φ = TauCeti.shearAlong γ ν`, `Φ y = y + γ y ν`, preserves volume, is `(1 + K)`-Lipschitz
together with its inverse `Ψ`, and carries the half-space `H = {0 < ⟪y, ν⟫}` onto the region above
the graph. As in the estimate for coefficients close to a constant matrix,
`TauCeti.PDE.exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le_of_graph`, the function
`v = u ∘ Φ` solves the transformed equation `-∂ᵢ(a'ⁱʲ ∂ⱼv) = -div G'` in `U' = Φ⁻¹(Ω ∩ B(x₀, ρ))`,
which agrees with `H` inside the ball of radius `2R`, `R = ρ / (4 (1 + K))`, about `Ψ x₀`, and it
vanishes on the flat boundary portion there. Here `a'(y) = DΨ(Φ y) a(Φ y) DΨ(Φ y)ᵀ`.

The estimate near a flat boundary portion needs a coefficient of small mean oscillation on every
ball of the whole space, while `a'` is controlled only where `Dγ` is close to `Dγ(x₀)`. So `a'` is
kept on `Φ⁻¹(B(x₀, ρ))`, which contains `U'`, and replaced elsewhere by `a ∘ Φ` transformed with
`DΨ` frozen at `x₀` (`TauCeti.PDE.exists_eqOn_pullbackPrincipal_and_norm_sub_le`). On a ball
`B(c, r)` this field deviates in mean from `DΨ(x₀) A DΨ(x₀)ᵀ`, for the matrix `A` frozen on
`B(Φ c, (1 + K) r)`, by a multiple of the tolerance
(`TauCeti.PDE.uniformlyEllipticOn_pullbackPrincipal_and_setAverage_le_of_shearAlong`), since
`Φ` maps `B(c, r)` into `B(Φ c, (1 + K) r)` and preserves volume. Its mean oscillation is therefore
small below the radius `r₀ / (1 + K)`, which is at least `4R`. The flat estimate on `B(Ψ x₀, R)`
then applies to `v`, and the norms are carried back by the shear, with `B(x₀, θρ)` mapped into
`B(Ψ x₀, R / 2)`.

For the global estimate, the vanishing mean oscillation of `a` makes it, below some radius, within
any prescribed tolerance in mean of an elliptic matrix, its average over the ball
(`TauCeti.PDE.exists_uniformlyEllipticOn_const_and_setAverage_le_of_vmoModulus_le`). At a point of
`Ω` interior regularity for coefficients of vanishing mean oscillation
(`TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_memVMO`) bounds `∇u` on a small ball;
at a frontier point the estimate above applies on a small ball inside a boundary chart, on which
`Dγ` is within the tolerance of its value at the point. Finitely many of these balls cover the
compact closure of `Ω`, and the `Lᵖ` norm on `Ω` is at most the sum of those on the pieces
(`IsCompact.exists_forall_lpNorm_restrict_le_mul`). This bounds `‖∇u‖_{Lᵖ(Ω)}` by
`C (‖G‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)} + ‖∇u‖_{L²(Ω)})`, and the energy estimate
`λ ‖∇u‖_{L²(Ω)} ≤ ‖G‖_{L²(Ω)} ≤ |Ω|^(1/2 - 1/p) ‖G‖_{Lᵖ(Ω)}`
(`TauCeti.PDE.UniformlyEllipticOn.eLpNorm_gradient_two_le_mul_eLpNorm_of_mem_w1p0Submodule`)
removes the last term.

## Main declarations

* `TauCeti.PDE.exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le_of_graph`: the `W^{1,p}`
  estimate near a curved boundary portion for coefficients of small mean oscillation.
* `TauCeti.PDE.exists_eLpNorm_gradient_le_of_memVMO_of_contDiff_graph`: the global `W^{1,p}`
  estimate on a bounded domain with `C¹` boundary for coefficients of vanishing mean oscillation.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475.
* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm.
  Pure Appl. Math. **57** (2004), 1283–1310.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 6.2 (flattening the boundary).
-/

public section

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Distributions Gradient InnerProductSpace

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

section Shear

variable {γ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {ν : EuclideanSpace ℝ (Fin (n + 1))} {K : ℝ≥0}

/-- **A flattened coefficient of small mean oscillation.** Let `a` be bounded by `Λ` and have mean
deviation at most `δ` from a constant matrix, uniformly elliptic with constants `λ, Λ`, on every
ball of radius at most `r₀`, and let `Dγ` be within `δ` of `Dγ(x₀)` on `B(x₀, ρ)`. Then some
measurable `b`, equal on `Φ⁻¹(B(x₀, ρ))` to the coefficient `a'` transformed by the shear
`Φ = shearAlong γ ν`, is bounded by `(1 + K)^(n+3) Λ` and has mean deviation at most
`(2 (1 + K)^(n+3) + 2 |Λ| (1 + K)) δ` from a constant matrix, uniformly elliptic with constants
`λ / (1 + K)²` and `(1 + K)^(n+3) Λ`, on every ball of radius at most `r₀ / (1 + K)`. Off
`Φ⁻¹(B(x₀, ρ))`, `b` is `a ∘ Φ` transformed with the derivative of the chart frozen at `x₀`. -/
private theorem exists_eqOn_pullbackPrincipal_and_forall_setAverage_le (hν : ‖ν‖ = 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : AEStronglyMeasurable a volume) {lam Lam : ℝ}
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) {r₀ δ : ℝ} (hδ : 0 ≤ δ)
    (hosc : ∀ (c : E) (r : ℝ), 0 < r → r ≤ r₀ →
      ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
          ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ)
    {x₀ : E} {ρ : ℝ} (hγs : ∀ x ∈ ball x₀ ρ, ‖fderiv ℝ γ x - fderiv ℝ γ x₀‖ ≤ δ) :
    ∃ b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      EqOn b (pullbackPrincipal (shearAlong γ ν) a) (shearAlong γ ν ⁻¹' ball x₀ ρ) ∧
      AEStronglyMeasurable b volume ∧
      (∀ y, ‖matrixBilinearForm (b y)‖ ≤
        (1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam) ∧
      ∀ (c : E) (r : ℝ), 0 < r → r ≤ r₀ / (1 + K) →
        ∃ A' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
          UniformlyEllipticOn (ball c r) (fun _ => A') (1 * lam / (1 + K) ^ 2)
            ((1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam) ∧
          ⨍ y in ball c r, ‖matrixBilinearForm (b y) - matrixBilinearForm A'‖ ≤
            (2 * (1 + K) ^ 2 * (1 + K) ^ (n + 1) + 2 * |Lam| * (1 + K)) * δ := by
  have hK1 : (0 : ℝ) < 1 + K := by positivity
  have hmp := measurePreserving_shearAlong (ν := ν) volume hγ.continuous.measurable hγν
  obtain ⟨b, hbeq, hbm, hbbd, hbA⟩ := exists_eqOn_pullbackPrincipal_and_norm_sub_le hν hγ hγν hK
    (Ω := ⊤) (H := ⊤) (by simp) (by simpa using hmp) ha.restrict (fun x _ => hbd x)
    measurableSet_ball hδ hγs
  refine ⟨b, hbeq, by simpa using hbm, fun y => hbbd y (by simp), fun c r hr hrr₀ => ?_⟩
  -- Freeze `a` on the ball about `Φ c` of radius `(1 + K) r ≤ r₀`, which contains `Φ(B(c, r))`.
  obtain ⟨A, hA, havg⟩ := hosc (shearAlong γ ν c) ((1 + K) * r) (by positivity)
    (by rwa [le_div_iff₀ hK1, mul_comm] at hrr₀)
  obtain ⟨hA', havg'⟩ := uniformlyEllipticOn_pullbackPrincipal_and_setAverage_le_of_shearAlong hν
    hγ hγν hK (Ω := univ) (H := univ) (δ := δ) preimage_univ MeasurableSet.univ ha.restrict
    (fun x _ => hbd x) hbA hr
    (by rw [inter_univ]; linarith [measureReal_nonneg (μ := volume) (s := ball c r)]) hA
    (by rw [inter_univ]; exact havg)
  rw [inter_univ] at havg'
  exact ⟨_, hA', havg'.trans_eq (by ring)⟩

/-- **The flattened local data in `Lᵖ`.** If `v` has value `u ∘ Φ` and gradient `DΦ* (∇u ∘ Φ)` on
`U' = Φ⁻¹(S)`, for the shear `Φ = shearAlong γ ν` with `‖Dγ‖ ≤ K`, and `u, ∇u ∈ Lᵖ(S)`, then
`v, ∇v ∈ Lᵖ(t)` for every `t ⊆ U'`, and `‖v‖_{Lᵖ(t)} ≤ ‖u‖_{Lᵖ(S)}`. -/
private theorem memLp_value_gradient_and_eLpNorm_le_of_shearAlong (hν : ‖ν‖ = 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {Ω U' : Opens E} {S t : Set E} (hS : MeasurableSet S)
    (hU' : (U' : Set E) = shearAlong γ ν ⁻¹' S) (ht : t ⊆ U') {p : ℝ≥0∞} {u : W1p volume Ω 2}
    {v : W1p volume U' 2}
    (hv_val : ∀ᵐ y ∂volume.restrict U', W1p.value v y = W1p.value u (shearAlong γ ν y))
    (hv_grad : ∀ᵐ y ∂volume.restrict U', W1p.gradient v y =
      (fderiv ℝ (shearAlong γ ν) y).adjoint (W1p.gradient u (shearAlong γ ν y)))
    (hvp : MemLp (W1p.value u) p (volume.restrict S))
    (hgp : MemLp (W1p.gradient u) p (volume.restrict S)) :
    MemLp (W1p.value v) p (volume.restrict t) ∧ MemLp (W1p.gradient v) p (volume.restrict t) ∧
      eLpNorm (W1p.value v) p (volume.restrict t) ≤
        eLpNorm (W1p.value u) p (volume.restrict S) := by
  have htS : t ⊆ shearAlong γ ν ⁻¹' S := hU' ▸ ht
  have htU' : volume.restrict t ≤ volume.restrict U' := Measure.restrict_mono ht le_rfl
  obtain ⟨hvp', hvn⟩ := memLp_and_eLpNorm_restrict_le_of_ae_norm_le_comp_shearAlong
    hγ.continuous.measurable hγν hS htS hvp
    ((Lp.aestronglyMeasurable (W1p.value v)).mono_measure htU') (c := 1)
    (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset ht hv_val] with y hy
      rw [hy, one_mul])
  obtain ⟨hgp', -⟩ := memLp_gradient_and_eLpNorm_le_of_shearAlong hν.le hγ hγν hK hS ht htS hv_grad
    hgp
  exact ⟨hvp', hgp', by simpa using hvn⟩

end Shear

/-- **The `W^{1,p}` estimate near a curved boundary portion for coefficients of small mean
oscillation below a radius.** Let `2 < p < ∞`, `0 < λ ≤ Λ` and `K ≥ 0`. There are constants `C`,
`δ > 0` and `θ > 0`, depending only on `n`, `p`, `λ`, `Λ` and `K`, with the following property. Let
`a` be a measurable coefficient matrix on `ℝ^{n+1}`, bounded by `Λ`, such that on every ball `B` of
radius at most `r₀` some constant matrix `A`, uniformly elliptic with constants `λ, Λ`, has mean
deviation `⨍_B ‖a - A‖ ≤ δ` from `a`. Let `ν` be a unit vector, let `γ` be differentiable, invariant
under translation along `ν`, with `‖Dγ‖ ≤ K`, and let `x₀` lie on its graph, `γ x₀ = ⟪x₀, ν⟫`. Let
`Ω` be open and agree inside `B(x₀, ρ)`, `ρ ≤ r₀`, with the region `{γ x < ⟪x, ν⟫}` above the graph,
and let `Dγ` be within `δ` of `Dγ(x₀)` on `B(x₀, ρ)`. Let `u ∈ H¹(Ω)` solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, tested against test functions, and vanish on the curved
boundary portion: `χ u ∈ H¹₀(Ω)` for every smooth `χ` compactly supported in `B(x₀, ρ)`. If `u`,
`∇u` and `G` lie in `Lᵖ(Ω ∩ B(x₀, ρ))`, then

`‖∇u‖_{Lᵖ(Ω ∩ B(x₀, θρ))} ≤ C (‖G‖_{Lᵖ(Ω ∩ B(x₀, ρ))} + ρ⁻¹ ‖u‖_{Lᵖ(Ω ∩ B(x₀, ρ))}`
`  + |B(x₀, ρ)|^(1/p - 1/2) ‖∇u‖_{L²(Ω ∩ B(x₀, ρ))})`.

The coefficients need be neither symmetric nor continuous. Nothing is assumed about the rest of
`∂Ω`. This is the curved counterpart of the estimate near a flat boundary portion
`TauCeti.PDE.exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le`. -/
theorem exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le_of_graph {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ⊤) (lam Lam : ℝ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∃ δ θ : ℝ, 0 < δ ∧ 0 < θ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        (∀ (c : E) (r : ℝ), 0 < r → r ≤ r₀ →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
        ∀ {Ω : Opens E} {ν x₀ : E} {γ : E → ℝ} {ρ : ℝ},
          ‖ν‖ = 1 → Differentiable ℝ γ → (∀ x (t : ℝ), γ (x + t • ν) = γ x) →
          (∀ x, ‖fderiv ℝ γ x‖ ≤ K) → γ x₀ = ⟪x₀, ν⟫_ℝ → 0 < ρ → ρ ≤ r₀ →
          (∀ x ∈ ball x₀ ρ, x ∈ Ω ↔ γ x < ⟪x, ν⟫_ℝ) →
          (∀ x ∈ ball x₀ ρ, ‖fderiv ℝ γ x - fderiv ℝ γ x₀‖ ≤ δ) →
        ∀ (u : W1p volume Ω 2) (G : E → E),
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
          (∀ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
            tsupport χ ⊆ ball x₀ ρ → ∃ v : W1p0 volume Ω 2,
              W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω]
                fun x => χ x * W1p.value u x) →
          MemLp (W1p.value u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) →
          MemLp (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) →
          MemLp G p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) →
          eLpNorm (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ (θ * ρ))) ≤
            C * (eLpNorm G p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) +
              ENNReal.ofReal ρ⁻¹ *
                eLpNorm (W1p.value u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) +
              volume (ball x₀ ρ) ^ (p.toReal⁻¹ - 2⁻¹) *
                eLpNorm (W1p.gradient u) 2 (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ))) := by
  obtain ⟨C₀, δ₀, hδ₀, hflat⟩ := exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le (n := n)
    hp hp_top (1 * lam / (1 + K) ^ 2) ((1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam)
  set D : ℝ := 2 * (1 + K) ^ 2 * (1 + K) ^ (n + 1) + 2 * |Lam| * (1 + K)
  have hD : 0 < D := by positivity
  set c₄ : ℝ≥0 := 4 * (1 + K)
  have hc₄ : (c₄ : ℝ) = 4 * (1 + K) := by simp [c₄]
  have hc₄1 : 1 ≤ c₄ := one_le_mul_of_one_le_of_one_le (by norm_num) le_self_add
  refine ⟨(1 + K) ^ 2 * C₀ * c₄ ^ (n + 1), δ₀ / D, min (1 / 2) 1 / (4 * (1 + K) ^ 2),
    div_pos hδ₀ hD, by positivity, ?_⟩
  intro a r₀ ha hbd hosc Ω ν x₀ γ ρ hν hγd hγν hK hx₀ hρ hρr₀ hΩ hγs u G hu hu0 hvp hgp hGp
  have hK1 : (0 : ℝ) < 1 + K := by positivity
  -- The flat side: `y₀ = Ψ x₀` on the hyperplane `{⟪y, ν⟫ = 0}`, the radius `R = ρ / (4 (1 + K))`,
  -- and `U' = Φ⁻¹(Ω ∩ B(x₀, ρ))`, which is the half-space `H` inside `B(y₀, 2R)`.
  set y₀ := shearAlong (-γ) ν x₀
  set R : ℝ := ρ / c₄
  have hR : 0 < R := by positivity
  have h4R : 4 * R * (1 + K) = ρ := by
    simp only [R, hc₄]
    field_simp
  obtain ⟨h2R, hθ1, hθR⟩ := Internal.one_add_mul_two_mul_div_eq_and_min_div_sq_mul_le K (1 / 2) hρ
  rw [← hc₄] at h2R hθR
  set U' : Opens E := ⟨shearAlong γ ν ⁻¹' ((Ω : Set E) ∩ ball x₀ ρ),
    (Ω.isOpen.inter isOpen_ball).preimage (differentiable_shearAlong hγd).continuous⟩
  let H : Opens E := ⟨{y | 0 < ⟪y, ν⟫_ℝ}, isOpen_lt continuous_const (by fun_prop)⟩
  have hU'H : (U' : Set E) ∩ ball y₀ (2 * R) = (H : Set E) ∩ ball y₀ (2 * R) :=
    preimage_shearAlong_inter_ball_inter_ball_eq hν hγd hγν hK hΩ (by linarith)
  -- The coefficient `b`: the transformed coefficient on `Φ⁻¹(B(x₀, ρ)) ⊇ U'`, of small mean
  -- oscillation below the radius `r₀ / (1 + K)`.
  obtain ⟨b, hbeq, hbm, hbbd, hbosc⟩ := exists_eqOn_pullbackPrincipal_and_forall_setAverage_le hν
    hγd hγν hK ha hbd (div_pos hδ₀ hD).le hosc hγs
  -- The flattened solution `v`, with value `u ∘ Φ` and gradient `DΦ* (∇u ∘ Φ)` on `U'`, and its
  -- norms on `t = U' ∩ B(y₀, R)`.
  set t : Set E := (U' : Set E) ∩ ball y₀ R
  obtain ⟨v, hv_val, hv_grad, hv_eq, -, hG'p, hG', hgv₂⟩ :=
    exists_w1p_value_gradient_and_energyFormH1_eq_of_shearAlong hν hγd hγν hK (U' := U') rfl
      (t := t) inter_subset_left hp.le (abs_nonneg Lam) ha.restrict
      (fun x _ => (hbd x).trans (le_abs_self Lam)) hu hGp
  obtain ⟨hvp', hgp', hvn⟩ := memLp_value_gradient_and_eLpNorm_le_of_shearAlong hν hγd hγν hK
    (Ω.isOpen.measurableSet.inter measurableSet_ball) rfl inter_subset_left hv_val hv_grad hvp hgp
  -- `v` solves the flattened equation with `b`, which is the transformed coefficient on `U'`.
  have hvb (φ : 𝓓(U', ℝ)) : energyFormH1 b 0 0 v (W1p.ofTestFunctionₗ volume U' 2 φ) =
      ∫ y in U', ⟪pullbackDrift (shearAlong γ ν) G y, ∇ (φ : E → ℝ) y⟫_ℝ := by
    rw [← hv_eq φ]
    exact energyFormH1_congr_ae ((ae_restrict_mem U'.isOpen.measurableSet).mono
      fun y hy => hbeq hy.2) Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl _ _
  -- The flat estimate on `B(y₀, R)`, below the radius `4R = ρ / (1 + K) ≤ r₀ / (1 + K)`.
  have hmain := hflat (a := b) (r₀ := r₀ / (1 + K)) hbm hbbd
    (fun c r hr hrr₀ => (hbosc c r hr hrr₀).imp fun _ h => ⟨h.1, h.2.trans_eq
      (mul_div_cancel₀ δ₀ hD.ne')⟩) (Ω := U') (H := H) (ν := ν) (y₀ := y₀) (c₀ := 0) (R := R)
    (fun h => by simp [h] at hν) (fun _ => Iff.rfl) (by simp [y₀, real_inner_shearAlong hν, hx₀])
    hR ((le_div_iff₀ hK1).2 (h4R.trans_le hρr₀))
    hU'H v (pullbackDrift (shearAlong γ ν) G) hvb
    (fun χ hχ hχc hχs => exists_w1p0_value_ae_eq_mul_of_shearAlong hν hγd hγν hK hρ rfl hu0 hv_val
      h2R.le hχ hχc hχs) hvp' hgp' hG'p
  -- Back to `Ω`, on `B(x₀, θρ)` with `(1 + K) θρ = R / 2`.
  have hX := eLpNorm_gradient_inter_ball_le_of_shearAlong hν hγd hγν hK (U' := U') rfl
    (s := R / 2) hθ1 (hθR.trans_eq (by rw [one_div, inv_mul_eq_div])) hv_grad p
  -- The norms carried back, with the volume factor of `B(y₀, R)`.
  exact Internal.le_mul_add_add_mul_of_le_ball_div hc₄1 hρ x₀ y₀ hX hmain hG' hvn hgv₂

/-! ### The global estimate on a bounded domain with `C¹` boundary -/

section Global

open scoped Topology

/-- The solutions the global estimate is about: `u ∈ H¹₀(Ω)` solving `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly
in `Ω`, with `u`, `∇u` and `G` in `Lᵖ(Ω)`. -/
private def IsLpWeakSolution (p : ℝ≥0∞) (Ω : Opens E) (a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (u : W1p volume Ω 2) (G : E → E) : Prop :=
  u ∈ w1p0Submodule volume Ω 2 ∧
    (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) ∧
    MemLp (W1p.value u) p (volume.restrict Ω) ∧ MemLp (W1p.gradient u) p (volume.restrict Ω) ∧
    MemLp G p (volume.restrict Ω)

/-- The local form of the global estimate on a set `V` with constant `C`: every solution `u` with
datum `G` of `IsLpWeakSolution` satisfies
`‖∇u‖_{Lᵖ(Ω ∩ V)} ≤ C (‖G‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)} + ‖∇u‖_{L²(Ω)})`. -/
private def HasLocalGradientLpEstimate (p : ℝ≥0∞) (Ω : Opens E)
    (a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (V : Set E) (C : ℝ≥0) : Prop :=
  ∀ (u : W1p volume Ω 2) (G : E → E), IsLpWeakSolution p Ω a u G →
    eLpNorm (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ V)) ≤
      C * (eLpNorm G p (volume.restrict Ω) + eLpNorm (W1p.value u) p (volume.restrict Ω) +
        eLpNorm (W1p.gradient u) 2 (volume.restrict Ω))

/-- **The local estimate at a point of `Ω`**, by interior regularity for coefficients of vanishing
mean oscillation. -/
private theorem exists_hasLocalGradientLpEstimate_of_mem {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ⊤) {Ω : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {lam Lam : ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) {x : E} (hx : x ∈ (Ω : Set E)) :
    ∃ V ∈ 𝓝 x, ∃ C : ℝ≥0, HasLocalGradientLpEstimate p Ω a V C := by
  obtain ⟨C₀, h⟩ := exists_memLp_gradient_ball_and_eLpNorm_le_of_memVMO (n := n) hp hp_top lam Lam
  obtain ⟨r₀, hr₀, hr⟩ := h hvmo hell
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  set ρ := min r₀ ε
  have hρ : 0 < ρ := lt_min hr₀ hε
  have hball : ball x ρ ⊆ Ω := (ball_subset_ball (min_le_right _ _)).trans hεΩ
  set W := volume (ball x ρ) ^ (p.toReal⁻¹ - 2⁻¹)
  have hW : W ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (measure_ball_pos volume x hρ).ne' measure_ball_lt_top.ne
  refine ⟨ball x (ρ / 2), ball_mem_nhds x (half_pos hρ), C₀ * (max 1 W).toNNReal,
    fun u G ⟨_, hu, _, _, hGp⟩ => ?_⟩
  have hle : volume.restrict (ball x ρ) ≤ volume.restrict (Ω : Set E) :=
    Measure.restrict_mono hball le_rfl
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl)).trans
    ((ENNReal.le_coe_mul_add_of_le_mul_add_mul hW
      (hr hρ (min_le_left _ _) hball u G hu (hGp.mono_measure hle)).2
      (eLpNorm_mono_measure _ hle) (eLpNorm_mono_measure _ hle)).trans ?_)
  gcongr
  exact le_self_add

/-- **The local estimate at a frontier point**, where `Ω` is the region above a `C¹` graph, by the
estimate near a curved boundary portion. -/
private theorem exists_hasLocalGradientLpEstimate_of_mem_frontier {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ⊤) {Ω : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ham : AEStronglyMeasurable a volume)
    (hvmo : MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {lam Lam : ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) {x : E} (hx : x ∈ frontier (Ω : Set E))
    {ν : E} {γ : E → ℝ} {K : ℝ≥0} {r : ℝ} (hν : ‖ν‖ = 1) (hγ : ContDiff ℝ 1 γ)
    (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z) (hK : ∀ z, ‖fderiv ℝ γ z‖ ≤ K) (hr : 0 < r)
    (hpatch : ball x r ∩ Ω = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ}) :
    ∃ V ∈ 𝓝 x, ∃ C : ℝ≥0, HasLocalGradientLpEstimate p Ω a V C := by
  obtain ⟨C₀, δ, θ, hδ, hθ, h⟩ :=
    exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le_of_graph (n := n) hp hp_top lam Lam K
  -- Below some scale `r₀` the coefficients are within `δ` in mean of an elliptic matrix.
  obtain ⟨r₀, hr₀, hη⟩ := (memVMO_iff.1 hvmo).2 (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)
  have hosc := exists_uniformlyEllipticOn_const_and_setAverage_le_of_vmoModulus_le ham hell
    hδ.le hη
  have hxγ : γ x = ⟪x, ν⟫_ℝ :=
    ((Set.ext_iff.1 (inter_frontier_eq_inter_setOf_inner_eq isOpen_ball
      (norm_ne_zero_iff.1 (by rw [hν]; exact one_ne_zero)) hγ.continuous.continuousOn hγν hpatch)
        x).1 ⟨mem_ball_self hr, hx⟩).2.symm
  -- `Dγ` is within `δ` of `Dγ(x)` on `B(x, ε)`.
  obtain ⟨ε, hε, hεγ⟩ := Metric.continuous_iff.1 (hγ.continuous_fderiv one_ne_zero) x δ hδ
  set ρ := min r (min ε r₀)
  have hρ : 0 < ρ := lt_min hr (lt_min hε hr₀)
  have hΩ (y : E) (hy : y ∈ ball x ρ) : y ∈ Ω ↔ γ y < ⟪y, ν⟫_ℝ := by
    have h' := congrArg (y ∈ ·) hpatch
    simp only [mem_inter_iff, eq_iff_iff, and_iff_right (ball_subset_ball (min_le_left _ _) hy)]
      at h'
    exact h'
  have hDγ (y : E) (hy : y ∈ ball x ρ) : ‖fderiv ℝ γ y - fderiv ℝ γ x‖ ≤ δ := by
    rw [← dist_eq_norm]
    exact (hεγ y ((mem_ball.1 hy).trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le
  -- The weights `ρ⁻¹` and `|B(x, ρ)|^(1/p - 1/2)` of the curved estimate are finite.
  set W := volume (ball x ρ) ^ (p.toReal⁻¹ - 2⁻¹)
  set M := max 1 (max (ENNReal.ofReal ρ⁻¹) W)
  have hM : M ≠ ⊤ := max_ne_top ENNReal.one_ne_top (max_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_ne_zero (measure_ball_pos volume x hρ).ne' measure_ball_lt_top.ne))
  refine ⟨ball x (θ * ρ), ball_mem_nhds x (mul_pos hθ hρ), C₀ * M.toNNReal,
    fun u G ⟨hu0, hu, hvp, hgp, hGp⟩ => ?_⟩
  have hle : volume.restrict ((Ω : Set E) ∩ ball x ρ) ≤ volume.restrict (Ω : Set E) :=
    Measure.restrict_mono inter_subset_left le_rfl
  have hmain := h ham (fun y => hell.opNorm_matrixBilinearForm_le (mem_univ y)) hosc hν
    (hγ.differentiable one_ne_zero) hγν hK hxγ hρ ((min_le_right _ _).trans (min_le_right _ _))
    hΩ hDγ u G hu
    (fun χ hχ hχc _ => W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hχ hχc hu0)
    (hvp.mono_measure hle) (hgp.mono_measure hle) (hGp.mono_measure hle)
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hM]
  calc _ ≤ _ := hmain
    _ ≤ C₀ * (M * eLpNorm G p (volume.restrict Ω) +
          M * eLpNorm (W1p.value u) p (volume.restrict Ω) +
          M * eLpNorm (W1p.gradient u) 2 (volume.restrict Ω)) := by
        gcongr <;> first
          | exact (eLpNorm_mono_measure _ hle).trans (le_mul_of_one_le_left' (le_max_left _ _))
          | exact (le_max_left _ _).trans (le_max_right _ _)
          | exact (le_max_right _ _).trans (le_max_right _ _)
    _ = C₀ * M * (eLpNorm G p (volume.restrict Ω) +
          eLpNorm (W1p.value u) p (volume.restrict Ω) +
          eLpNorm (W1p.gradient u) 2 (volume.restrict Ω)) := by ring

/-- **The local estimate at a point of `closure Ω`**: at a point of `Ω` by interior regularity, at
a frontier point by the estimate near a curved boundary portion in a boundary chart. -/
private theorem exists_hasLocalGradientLpEstimate_of_mem_closure {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ⊤) {Ω : Opens E} (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (ham : AEStronglyMeasurable a volume)
    (hvmo : MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {lam Lam : ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) {x : E} (hx : x ∈ closure (Ω : Set E)) :
    ∃ V ∈ 𝓝 x, ∃ C : ℝ≥0, HasLocalGradientLpEstimate p Ω a V C := by
  by_cases hxΩ : x ∈ (Ω : Set E)
  · exact exists_hasLocalGradientLpEstimate_of_mem hp hp_top hvmo hell hxΩ
  · have hxf : x ∈ frontier (Ω : Set E) := ⟨hx, by rwa [Ω.isOpen.interior_eq]⟩
    obtain ⟨ν, γ, K, r, hν, hγ, hγν, hK, hr, hpatch⟩ := hasC1GraphBoundary_iff.1 hbdry x hxf
    exact exists_hasLocalGradientLpEstimate_of_mem_frontier hp hp_top ham hvmo hell hxf hν hγ hγν
      hK hr hpatch

/-- **The covering argument.** Finitely many of the local estimates cover the compact closure of
`Ω`, which bounds `‖∇u‖_{Lᵖ(Ω)}` by `C (‖G‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)} + ‖∇u‖_{L²(Ω)})`: this is the
gluing of local `Lᵖ` estimates `IsCompact.exists_forall_lpNorm_restrict_le_mul`, whose norms are
finite since `u`, `∇u` and `G` lie in `Lᵖ(Ω)`. -/
private theorem exists_hasLocalGradientLpEstimate_univ {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ⊤) {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (hbdry : (Ω : Set E).HasC1GraphBoundary) {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ham : AEStronglyMeasurable a volume)
    (hvmo : MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {lam Lam : ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ C : ℝ≥0, HasLocalGradientLpEstimate p Ω a univ C := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  set N : W1p volume Ω 2 × (E → E) → ℝ≥0∞ := fun i => eLpNorm i.2 p (volume.restrict Ω) +
    eLpNorm (W1p.value i.1) p (volume.restrict Ω) + eLpNorm (W1p.gradient i.1) 2 (volume.restrict Ω)
  have hN (i : W1p volume Ω 2 × (E → E)) (hi : IsLpWeakSolution p Ω a i.1 i.2) :
      (C : ℝ≥0) → (C : ℝ≥0∞) * N i ≠ ⊤ := fun C =>
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨hi.2.2.2.2.eLpNorm_ne_top, hi.2.2.1.eLpNorm_ne_top⟩,
        (hi.2.2.2.1.mono_exponent hp.le).eLpNorm_ne_top⟩)
  obtain ⟨C, hC⟩ := hΩ.isCompact_closure.exists_forall_lpNorm_restrict_le_mul subset_closure
    (one_le_two.trans hp.le) (P := fun i => IsLpWeakSolution p Ω a i.1 i.2)
    (f := fun i => W1p.gradient i.1) (N := fun i => (N i).toReal) (fun i hi => hi.2.2.2.1)
    fun x hx => by
      obtain ⟨V, hV, C, hC⟩ :=
        exists_hasLocalGradientLpEstimate_of_mem_closure hp hp_top hbdry ham hvmo hell hx
      refine ⟨V, hV, C, fun i hi => ?_⟩
      have h := ENNReal.toReal_mono (hN i hi C) (hC i.1 i.2 hi)
      rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at h
  refine ⟨C.toNNReal, fun u G hi => ?_⟩
  rw [inter_univ, ← ENNReal.toReal_le_toReal hi.2.2.2.1.eLpNorm_ne_top (hN (u, G) hi _),
    ENNReal.toReal_mul, ENNReal.coe_toReal]
  exact (hC (u, G) hi).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C)
    ENNReal.toReal_nonneg)

/-- **The global `W^{1,p}` estimate on a bounded domain with `C¹` boundary for coefficients of
vanishing mean oscillation.** Let `2 < p < ∞` and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with
`C¹` graph boundary (`Set.HasC1GraphBoundary`): near each frontier point `x`, inside a ball
`B(x, r)`, `Ω` is the region `{z | γ z < ⟪z, ν⟫}` above the graph of a `C¹` function `γ` with
bounded derivative, invariant under translation along a unit vector `ν`. Let `a` be a coefficient
matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ` and of vanishing mean oscillation,
neither symmetric nor continuous in general. There is a constant `C` such that every `u ∈ H¹₀(Ω)`
solving `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, that is `∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩` for every
test function `φ`, with `∇u ∈ Lᵖ(Ω)`, satisfies

`‖∇u‖_{Lᵖ(Ω)} ≤ C (‖G‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`.

The constant depends on `Ω`, `p` and `a` (with its ellipticity constants `λ, Λ`), but not on `u`
or `G`. The membership `∇u ∈ Lᵖ(Ω)` is an a priori assumption: the estimate bounds the
norm, it does not prove that it is finite. This is the counterpart for coefficients of vanishing
mean oscillation of the estimate for coefficients continuous up to the boundary,
`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph`. -/
theorem exists_eLpNorm_gradient_le_of_memVMO_of_contDiff_graph {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ⊤) {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (hbdry : (Ω : Set E).HasC1GraphBoundary) {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {lam Lam : ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ C : ℝ≥0, ∀ (u : W1p volume Ω 2) (G : E → E), u ∈ w1p0Submodule volume Ω 2 →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
      MemLp (W1p.gradient u) p (volume.restrict Ω) →
      eLpNorm (W1p.gradient u) p (volume.restrict Ω) ≤
        C * (eLpNorm G p (volume.restrict Ω) + eLpNorm (W1p.value u) p (volume.restrict Ω)) := by
  have ham : AEStronglyMeasurable a volume := Matrix.aestronglyMeasurable_toEuclideanCLM_iff.1
    hvmo.memBMO.locallyIntegrable.aestronglyMeasurable
  obtain ⟨C₀, h⟩ := exists_hasLocalGradientLpEstimate_univ hp hp_top hΩ hbdry ham hvmo hell
  -- The factor `|Ω|^(1/2 - 1/p) / λ` of the energy estimate is finite.
  set V : ℝ≥0∞ := volume (Ω : Set E) ^ (2⁻¹ - p.toReal⁻¹) * (ENNReal.ofReal lam)⁻¹
  have hpR : 2 < p.toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal zero_le_two hp_top).1 (by rwa [ENNReal.ofReal_ofNat])
  have hV : V ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (sub_nonneg.2 (inv_strictAnti₀ two_pos hpR).le) hΩ.measure_lt_top.ne)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hell.pos).ne')
  refine ⟨C₀ * (1 + V.toNNReal) + 1, fun u G hu0 hu hgp => ?_⟩
  -- Unless `G` and `u` lie in `Lᵖ(Ω)` the right side is infinite.
  by_cases hfin : MemLp G p (volume.restrict Ω) ∧ MemLp (W1p.value u) p (volume.restrict Ω)
  swap
  · rw [not_and_or, memLp_iff, memLp_iff, not_lt_top_iff, not_lt_top_iff] at hfin
    rcases hfin with h' | h' <;> simp [h', ENNReal.mul_top]
  obtain ⟨hGp, hvp⟩ := hfin
  set X := eLpNorm G p (volume.restrict Ω)
  set Y := eLpNorm (W1p.value u) p (volume.restrict Ω)
  -- The energy estimate `‖∇u‖_{L²(Ω)} ≤ |Ω|^(1/2 - 1/p) ‖G‖_{Lᵖ(Ω)} / λ`.
  have hw : eLpNorm (W1p.gradient u) 2 (volume.restrict Ω) ≤ V * X :=
    (hell.mono_set (subset_univ _)).eLpNorm_gradient_two_le_mul_eLpNorm_of_mem_w1p0Submodule
      ham.restrict hΩ.measure_lt_top.ne hp.le hu0 hu hGp
  calc eLpNorm (W1p.gradient u) p (volume.restrict Ω)
      ≤ C₀ * (X + Y + eLpNorm (W1p.gradient u) 2 (volume.restrict Ω)) := by
        simpa using h u G ⟨hu0, hu, hvp, hgp, hGp⟩
    _ ≤ C₀ * ((1 + V) * (X + Y)) := by
        gcongr
        calc X + Y + eLpNorm (W1p.gradient u) 2 (volume.restrict Ω)
            ≤ X + Y + V * X := by gcongr
          _ ≤ (1 + V) * X + (1 + V) * Y := by
              rw [add_mul, one_mul, add_right_comm]
              gcongr
              exact le_mul_of_one_le_left' le_self_add
          _ = (1 + V) * (X + Y) := by ring
    _ = ((C₀ * (1 + V.toNNReal) : ℝ≥0) : ℝ≥0∞) * (X + Y) := by
        rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_toNNReal hV, mul_assoc]
    _ ≤ _ := by gcongr; exact le_self_add

end Global

end PDE

end TauCeti
