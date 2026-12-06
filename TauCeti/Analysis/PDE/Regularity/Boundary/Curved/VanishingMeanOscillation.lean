/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Graph.Patch
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.Calculus.GraphFlattening.Volume
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp.Coefficients
import TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp.Flattening
import TauCeti.Analysis.PDE.Regularity.Boundary.VanishingMeanOscillation
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ehrling
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Shear
import TauCeti.Data.ENNReal.Mul
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# The `W^{1,p}` estimate up to a `C¹` boundary for coefficients of small mean oscillation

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

`‖∇u‖_{Lᵖ(Ω ∩ B(x₀, θρ))} ≤`
`  C (‖G‖_{Lᵖ(Ω ∩ B(x₀, ρ))} + |B(x₀, ρ)|^(1/p - 1/2) ‖∇u‖_{L²(Ω ∩ B(x₀, ρ))})`

(`TauCeti.PDE.exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le_of_graph`), with `C`, `θ` and
the threshold `δ` depending only on `n`, `p`, `λ`, `Λ` and `K`. It is the curved counterpart of the
estimate near a flat boundary portion
`TauCeti.PDE.exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le`, and the local estimate at the
boundary of a domain with `C¹` boundary from which, together with the interior estimate
`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_eLpNorm_value_of_setAverage_le`, the global `W^{1,p}`
estimate for coefficients of vanishing mean oscillation is assembled by covering the closure.
The memberships `u`, `∇u ∈ Lᵖ(Ω ∩ B(x₀, ρ))` are a priori assumptions; no norm of `u` itself
enters the right-hand side.

**The global estimate.** Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary
(`Set.HasC1GraphBoundary`). There is a threshold `δ`, depending only on `Ω`, `p`, `λ` and `Λ`, such
that for every radius `r₀ > 0` there is a constant `C` with the following property: for every
uniformly elliptic coefficient field `a` on `ℝ^{n+1}` that is within `δ` in mean of elliptic
constant matrices on all balls of radius at most `r₀`, every `u ∈ H¹₀(Ω)` solving
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, with `G`, `∇u ∈ Lᵖ(Ω)`, satisfies

`‖∇u‖_{Lᵖ(Ω)} ≤ C ‖G‖_{Lᵖ(Ω)}`

(`TauCeti.PDE.exists_eLpNorm_gradient_le_of_setAverage_le_of_contDiff_graph`). The membership
`∇u ∈ Lᵖ(Ω)` is again an a priori assumption. Since the constant depends on `a` only through `λ`,
`Λ` and `r₀`, one constant serves every coefficient field of such a family, for instance the
mollifications of one field of vanishing mean oscillation. This uniformity is how the a priori
assumption is removed in the regularity theorem
`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_memVMO_of_contDiff_graph`, the counterpart
for coefficients of vanishing mean oscillation of the theorem for coefficients continuous up to the
boundary,
`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph`.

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

**The global estimate.** Finitely many boundary charts cover the compact frontier, which bounds
the derivatives of all the height functions by one constant and so fixes one threshold `δ` for the
whole closure. At an interior point the interior estimate applies on a ball inside `Ω`; at a
frontier point the estimate above applies in a boundary chart of `Ω`, on a ball of radius at most
`r₀` small enough that `Dγ` stays within the threshold of its value at the point. These radii do
not depend on the coefficient field, and finitely many of the balls cover the compact closure of
`Ω`. This gives `‖∇u‖_{Lᵖ(Ω)} ≤ C (‖G‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)} + ‖∇u‖_{L²(Ω)})`. The energy
estimate `‖∇u‖_{L²(Ω)} ≤ ‖G‖_{L²(Ω)} / λ` and Hölder's inequality on `Ω` bound the `L²` term by
`‖G‖_{Lᵖ(Ω)}`. Since `Ω` is a bounded Lipschitz domain, Ehrling's inequality for the compact value
map of `W^{1,p}_0(Ω)` and the Poincaré inequality give
`‖u‖_{Lᵖ(Ω)} ≤ ε ‖∇u‖_{Lᵖ(Ω)} + C_ε ‖∇u‖_{L²(Ω)}`
(`TauCeti.W1p.exists_eLpNorm_value_le_mul_eLpNorm_gradient_add_mul_of_isLipschitzDomain`); with `ε`
small against the constant, the term `‖∇u‖_{Lᵖ(Ω)}` is absorbed.

## Main declarations

* `TauCeti.PDE.exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le_of_graph`: the `W^{1,p}`
  estimate near a curved boundary portion for coefficients of small mean oscillation.
* `TauCeti.PDE.exists_eLpNorm_gradient_le_of_setAverage_le_of_contDiff_graph`: the global
  `W^{1,p}` estimate on a bounded domain with `C¹` boundary, with one constant for all
  coefficient fields of small mean oscillation below a radius `r₀`.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475.
* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm.
  Pure Appl. Math. **57** (2004), 1283–1310.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 6.2 (flattening the boundary).
* G. Ehrling, *On a type of eigenvalue problem for certain elliptic differential operators*,
  Math. Scand. **2** (1954), 267–285.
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
  obtain ⟨b, hbeq, hbm, hbbd, hbA⟩ := exists_eqOn_pullbackPrincipal_and_norm_sub_le hν.le hγ hγν hK
    (Ω := univ) (H := univ) (subset_univ _) (by simpa using hmp) ha.restrict (fun x _ => hbd x)
    measurableSet_ball hδ hγs
  refine ⟨b, hbeq, by simpa using hbm, fun y => hbbd y (by simp), fun c r hr hrr₀ => ?_⟩
  -- Freeze `a` on the ball about `Φ c` of radius `(1 + K) r ≤ r₀`, which contains `Φ(B(c, r))`.
  obtain ⟨A, hA, havg⟩ := hosc (shearAlong γ ν c) ((1 + K) * r) (by positivity)
    (by rwa [le_div_iff₀ hK1, mul_comm] at hrr₀)
  obtain ⟨hA', havg'⟩ := uniformlyEllipticOn_pullbackPrincipal_and_setAverage_le_of_shearAlong hν.le
    hγ hγν hK (Ω := univ) (H := univ) (δ := δ) preimage_univ.ge MeasurableSet.univ ha.restrict
    (fun x _ => hbd x) hbA hr
    (by rw [inter_univ]; linarith [measureReal_nonneg (μ := volume) (s := ball c r)]) hA
    (by rw [inter_univ]; exact havg)
  rw [inter_univ] at havg'
  exact ⟨_, hA', havg'.trans_eq (by ring)⟩

/-- **The flattened local data in `Lᵖ`.** If `v` has value `u ∘ Φ` and gradient `DΦ* (∇u ∘ Φ)` on
`U' = Φ⁻¹(S)`, for the shear `Φ = shearAlong γ ν` with `‖Dγ‖ ≤ K`, and `u, ∇u ∈ Lᵖ(S)`, then
`v, ∇v ∈ Lᵖ(t)` for every `t ⊆ U'`. -/
private theorem memLp_value_and_memLp_gradient_of_shearAlong (hν : ‖ν‖ = 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {Ω U' : Opens E} {S t : Set E} (hS : MeasurableSet S)
    (hU' : (U' : Set E) = shearAlong γ ν ⁻¹' S) (ht : t ⊆ U') {p : ℝ≥0∞} {u : W1p volume Ω 2}
    {v : W1p volume U' 2}
    (hv_val : ∀ᵐ y ∂volume.restrict U', W1p.value v y = W1p.value u (shearAlong γ ν y))
    (hv_grad : ∀ᵐ y ∂volume.restrict U', W1p.gradient v y =
      (fderiv ℝ (shearAlong γ ν) y).adjoint (W1p.gradient u (shearAlong γ ν y)))
    (hvp : MemLp (W1p.value u) p (volume.restrict S))
    (hgp : MemLp (W1p.gradient u) p (volume.restrict S)) :
    MemLp (W1p.value v) p (volume.restrict t) ∧
      MemLp (W1p.gradient v) p (volume.restrict t) := by
  have htS : t ⊆ shearAlong γ ν ⁻¹' S := hU' ▸ ht
  have htU' : volume.restrict t ≤ volume.restrict U' := Measure.restrict_mono ht le_rfl
  obtain ⟨hvp', -⟩ := memLp_and_eLpNorm_restrict_le_of_ae_norm_le_comp_shearAlong
    hγ.continuous.measurable hγν hS htS hvp
    ((Lp.aestronglyMeasurable (W1p.value v)).mono_measure htU') (c := 1)
    (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset ht hv_val] with y hy
      rw [hy, one_mul])
  obtain ⟨hgp', -⟩ := W1p.memLp_gradient_and_eLpNorm_le_of_shearAlong hν.le hγ hγν hK hS ht htS
    hv_grad hgp
  exact ⟨hvp', hgp'⟩

/-- **The flattened local problem.** Let `u ∈ H¹(Ω)` solve `-div(a ∇u) = -div G` weakly in `Ω`,
with `a` bounded by `Λ`, and let `b` agree on `Φ⁻¹(B(x₀, ρ))` with the coefficient `a'` transformed
by the shear `Φ = shearAlong γ ν`, `‖Dγ‖ ≤ K`. Some `v ∈ H¹(U')`, `U' = Φ⁻¹(Ω ∩ B(x₀, ρ))`, has
value `u ∘ Φ` and gradient `DΦ* (∇u ∘ Φ)` and solves `-div(b ∇v) = -div G'` weakly in `U'`, for the
transformed drift `G'`. If `u`, `∇u`, `G ∈ Lᵖ(Ω ∩ B(x₀, ρ))`, `2 ≤ p`, then `v`, `∇v`, `G' ∈ Lᵖ(t)`
for every `t ⊆ U'`, with `‖G'‖_{Lᵖ(t)} ≤ (1 + K) ‖G‖_{Lᵖ(Ω ∩ B(x₀, ρ))}` and
`‖∇v‖_{L²(t)} ≤ (1 + K) ‖∇u‖_{L²(Ω ∩ B(x₀, ρ))}`. -/
private theorem exists_w1p_energyFormH1_eq_and_memLp_of_shearAlong (hν : ‖ν‖ = 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {Ω U' : Opens E} {x₀ : E} {ρ : ℝ}
    (hU' : (U' : Set E) = shearAlong γ ν ⁻¹' ((Ω : Set E) ∩ ball x₀ ρ)) {t : Set E} (ht : t ⊆ U')
    {p : ℝ≥0∞} (hp : 2 ≤ p) {a b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : AEStronglyMeasurable a volume) {Lam : ℝ} (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam)
    (hbeq : EqOn b (pullbackPrincipal (shearAlong γ ν) a) (shearAlong γ ν ⁻¹' ball x₀ ρ))
    {u : W1p volume Ω 2} {G : E → E}
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ)
    (hvp : MemLp (W1p.value u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)))
    (hgp : MemLp (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)))
    (hGp : MemLp G p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ))) :
    ∃ v : W1p volume U' 2,
      (∀ᵐ y ∂volume.restrict U', W1p.value v y = W1p.value u (shearAlong γ ν y)) ∧
      (∀ᵐ y ∂volume.restrict U', W1p.gradient v y =
        (fderiv ℝ (shearAlong γ ν) y).adjoint (W1p.gradient u (shearAlong γ ν y))) ∧
      (∀ φ : 𝓓(U', ℝ), energyFormH1 b 0 0 v (W1p.ofTestFunctionₗ volume U' 2 φ) =
        ∫ y in U', ⟪pullbackDrift (shearAlong γ ν) G y, ∇ (φ : E → ℝ) y⟫_ℝ) ∧
      MemLp (W1p.value v) p (volume.restrict t) ∧ MemLp (W1p.gradient v) p (volume.restrict t) ∧
      MemLp (pullbackDrift (shearAlong γ ν) G) p (volume.restrict t) ∧
      eLpNorm (pullbackDrift (shearAlong γ ν) G) p (volume.restrict t) ≤
        ENNReal.ofReal (1 + K) * eLpNorm G p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) ∧
      eLpNorm (W1p.gradient v) 2 (volume.restrict t) ≤ ENNReal.ofReal (1 + K) *
        eLpNorm (W1p.gradient u) 2 (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) := by
  obtain ⟨v, hv_val, hv_grad, hv_eq, -, hG'p, hG', hgv₂⟩ :=
    exists_w1p_value_gradient_and_energyFormH1_eq_of_shearAlong hν.le hγ hγν hK hU' ht hp
      (abs_nonneg Lam) ha.restrict (fun x _ => (hbd x).trans (le_abs_self Lam)) hu hGp
  obtain ⟨hvp', hgp'⟩ := memLp_value_and_memLp_gradient_of_shearAlong hν hγ hγν hK
    (Ω.isOpen.measurableSet.inter measurableSet_ball) hU' ht hv_val hv_grad hvp hgp
  refine ⟨v, hv_val, hv_grad, fun φ => ?_, hvp', hgp', hG'p, hG', hgv₂⟩
  -- `b` is the transformed coefficient on `U'`.
  rw [← hv_eq φ]
  refine energyFormH1_congr_ae ((ae_restrict_mem U'.isOpen.measurableSet).mono fun y hy => ?_)
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl _ _
  rw [hU'] at hy
  exact hbeq hy.2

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

`‖∇u‖_{Lᵖ(Ω ∩ B(x₀, θρ))} ≤`
`  C (‖G‖_{Lᵖ(Ω ∩ B(x₀, ρ))} + |B(x₀, ρ)|^(1/p - 1/2) ‖∇u‖_{L²(Ω ∩ B(x₀, ρ))})`.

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
    preimage_shearAlong_inter_ball_inter_ball_eq hν
      (lipschitzWith_of_norm_hasFDerivAt_le (fun x ↦ (hγd x).hasFDerivAt) hK) hγν hΩ (by linarith)
  -- The coefficient `b`: the transformed coefficient on `Φ⁻¹(B(x₀, ρ)) ⊇ U'`, of small mean
  -- oscillation below the radius `r₀ / (1 + K)`.
  obtain ⟨b, hbeq, hbm, hbbd, hbosc⟩ := exists_eqOn_pullbackPrincipal_and_forall_setAverage_le hν
    hγd hγν hK ha hbd (div_pos hδ₀ hD).le hosc hγs
  -- The flattened solution `v`, with value `u ∘ Φ` and gradient `DΦ* (∇u ∘ Φ)` on `U'`, solves the
  -- flattened equation with `b`; its norms on `U' ∩ B(y₀, R)`.
  obtain ⟨v, hv_val, hv_grad, hvb, hvp', hgp', hG'p, hG', hgv₂⟩ :=
    exists_w1p_energyFormH1_eq_and_memLp_of_shearAlong hν hγd hγν hK (U' := U') rfl
      (t := (U' : Set E) ∩ ball y₀ R) inter_subset_left hp.le ha hbd hbeq hu hvp hgp hGp
  -- The flat estimate on `B(y₀, R)`, below the radius `4R = ρ / (1 + K) ≤ r₀ / (1 + K)`.
  have hmain := hflat (a := b) (r₀ := r₀ / (1 + K)) hbm hbbd
    (fun c r hr hrr₀ => (hbosc c r hr hrr₀).imp fun _ h => ⟨h.1, h.2.trans_eq
      (mul_div_cancel₀ δ₀ hD.ne')⟩) (Ω := U') (H := H) (ν := ν) (y₀ := y₀) (c₀ := 0) (R := R)
    (fun h => by simp [h] at hν) (fun _ => Iff.rfl) (by simp [y₀, real_inner_shearAlong hν, hx₀])
    hR ((le_div_iff₀ (by positivity)).2 (h4R.trans_le hρr₀))
    hU'H v (pullbackDrift (shearAlong γ ν) G) hvb
    (fun χ hχ hχc hχs => exists_w1p0_value_ae_eq_mul_of_shearAlong hν.le hγd hγν hK hρ rfl hu0
      hv_val h2R.le hχ hχc hχs) hvp' hgp' hG'p
  -- Back to `Ω`, on `B(x₀, θρ)` with `(1 + K) θρ = R / 2`.
  have hX := eLpNorm_gradient_inter_ball_le_of_shearAlong hν.le hγd hγν hK (U' := U') rfl
    (s := R / 2) hθ1 (hθR.trans_eq (by rw [one_div, inv_mul_eq_div])) hv_grad p
  -- The norms carried back, with the volume factor of `B(y₀, R)`.
  exact Internal.le_mul_add_mul_of_le_ball_div hc₄1 hρ x₀ y₀ hX hmain hG' hgv₂

/-! ### The global estimate on a bounded domain with `C¹` boundary -/

section Global

open InnerProductSpace Matrix
open scoped Topology

/-- The coefficient fields of the global estimate: measurable, uniformly elliptic with constants
`λ, Λ` on `ℝ^{n+1}`, and on every ball of radius at most `r₀` within `δ` in mean of a constant
matrix, uniformly elliptic with the same constants. -/
private def SmallOscillationCoeffs (lam Lam δ r₀ : ℝ) :
    Set (E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  {a | AEStronglyMeasurable a volume ∧ UniformlyEllipticOn univ a lam Lam ∧
    ∀ (c : E) (r : ℝ), 0 < r → r ≤ r₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
        ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ}

private theorem smallOscillationCoeffs_mono {lam Lam δ δ' r₀ : ℝ} (h : δ ≤ δ') :
    SmallOscillationCoeffs (n := n) lam Lam δ r₀ ⊆ SmallOscillationCoeffs lam Lam δ' r₀ :=
  fun _ ha => ⟨ha.1, ha.2.1, fun c r hr hrr₀ =>
    (ha.2.2 c r hr hrr₀).imp fun _ hA => ⟨hA.1, hA.2.trans h⟩⟩

/-- The local form of the global estimate at a point `x`, with radius `r` and constant `C`, for
every coefficient field in `S`: for every `a ∈ S` and every `u ∈ H¹₀(Ω)` solving
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, with `G`, `u` and `∇u` in `Lᵖ(Ω)`,
`‖∇u‖_{Lᵖ(Ω ∩ B(x, r))} ≤ C (‖G‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)} + ‖∇u‖_{L²(Ω)})`. -/
private def HasLocalGradientLpBound (p : ℝ≥0∞) (Ω : Opens E)
    (S : Set (E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) (x : E) (r : ℝ) (C : ℝ≥0) : Prop :=
  ∀ a ∈ S, ∀ (u : W1p volume Ω 2) (G : E → E), u ∈ w1p0Submodule volume Ω 2 →
    (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
    MemLp G p (volume.restrict Ω) → MemLp (W1p.value u) p (volume.restrict Ω) →
    MemLp (W1p.gradient u) p (volume.restrict Ω) →
    eLpNorm (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball x r)) ≤
      C * (eLpNorm G p (volume.restrict Ω) + eLpNorm (W1p.value u) p (volume.restrict Ω) +
        eLpNorm (W1p.gradient u) 2 (volume.restrict Ω))

/-- **The local bound at an interior point**, from the interior estimate for coefficients of small
mean oscillation. The threshold depends only on `n`, `p`, `λ` and `Λ`; the radius and the constant
also on `r₀` and on `x`, but not on the coefficient field. -/
private theorem exists_hasLocalGradientLpBound_of_mem {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ⊤)
    (lam Lam : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∀ {Ω : Opens E} {x : E}, x ∈ (Ω : Set E) →
      ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0,
        HasLocalGradientLpBound p Ω (SmallOscillationCoeffs lam Lam δ r₀) x r C := by
  obtain ⟨C₀, δ, hδ, h⟩ :=
    exists_eLpNorm_gradient_ball_le_eLpNorm_value_of_setAverage_le (n := n) hp hp_top lam Lam
  refine ⟨δ, hδ, fun {r₀} hr₀ {Ω x} hx => ?_⟩
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  -- The radius `R`, with `B(x, 2R) ⊆ Ω` and `4R ≤ r₀`.
  set R := min (ε / 2) (r₀ / 4)
  have hR : 0 < R := lt_min (half_pos hε) (by positivity)
  have hball : ball x (2 * R) ⊆ Ω :=
    (ball_subset_ball (by linarith [min_le_left (ε / 2) (r₀ / 4)])).trans hεΩ
  refine ⟨R / 2, half_pos hR, C₀ * (max 1 (ENNReal.ofReal R⁻¹)).toNNReal,
    fun a ⟨ham, hell, hosc⟩ u G _ hu _ _ hgp => ?_⟩
  have hle : volume.restrict (ball x (2 * R)) ≤ volume.restrict (Ω : Set E) :=
    Measure.restrict_mono hball le_rfl
  have hest := h ham (fun y => hell.opNorm_matrixBilinearForm_le (mem_univ y)) hosc
    (hell.mono_set (subset_univ _)) (by linarith [min_le_right (ε / 2) (r₀ / 4)]) hball u G hu
    (hgp.mono_measure (Measure.restrict_mono ((ball_subset_ball (by linarith)).trans hball) le_rfl))
  calc eLpNorm (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball x (R / 2)))
      ≤ eLpNorm (W1p.gradient u) p (volume.restrict (ball x (R / 2))) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl)
    _ ≤ ↑(C₀ * (max 1 (ENNReal.ofReal R⁻¹)).toNNReal) *
          (eLpNorm G p (volume.restrict Ω) + eLpNorm (W1p.value u) p (volume.restrict Ω)) :=
        ENNReal.le_coe_mul_add_of_le_mul_add_mul ENNReal.ofReal_ne_top hest
          (eLpNorm_mono_measure _ hle) (eLpNorm_mono_measure _ hle)
    _ ≤ _ := mul_le_mul_right le_self_add _

/-- **The local bound at a frontier point**, where `Ω` is the region above a `C¹` graph, from the
estimate near a curved boundary portion for coefficients of small mean oscillation. The threshold
depends only on `n`, `p`, `λ`, `Λ` and the bound `K` on `Dγ`; the radius and the constant also on
`r₀` and on the chart, but not on the coefficient field. -/
private theorem exists_hasLocalGradientLpBound_of_graph {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ⊤)
    (lam Lam : ℝ) (K : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∀ {Ω : Opens E} {x : E}, x ∈ frontier (Ω : Set E) →
      ∀ {ν : E} {γ : E → ℝ} {r : ℝ}, ‖ν‖ = 1 → ContDiff ℝ 1 γ →
      (∀ z (t : ℝ), γ (z + t • ν) = γ z) → (∀ z, ‖fderiv ℝ γ z‖ ≤ K) → 0 < r →
      ball x r ∩ Ω = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ} →
      ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0,
        HasLocalGradientLpBound p Ω (SmallOscillationCoeffs lam Lam δ r₀) x r C := by
  obtain ⟨C₀, δ, θ, hδ, hθ, h⟩ :=
    exists_eLpNorm_gradient_inter_ball_le_of_setAverage_le_of_graph (n := n) hp hp_top lam Lam K
  refine ⟨δ, hδ, fun {r₀} hr₀ {Ω x} hx {ν γ r} hν hγ hγν hK hr hpatch => ?_⟩
  have hxγ : γ x = ⟪x, ν⟫_ℝ := apply_eq_inner_of_mem_frontier isOpen_ball
    (norm_ne_zero_iff.1 (by rw [hν]; exact one_ne_zero)) hγ.continuous.continuousOn hγν hpatch
    (mem_ball_self hr) hx
  obtain ⟨ε, hε, hεγ⟩ := Metric.continuous_iff.1 (hγ.continuous_fderiv one_ne_zero) x δ hδ
  -- The radius `ρ`: inside the patch, below `r₀`, and where `Dγ` is within `δ` of `Dγ(x)`.
  set ρ := min r (min r₀ ε)
  have hρ : 0 < ρ := lt_min hr (lt_min hr₀ hε)
  have hρr : ρ ≤ r := min_le_left _ _
  have hρr₀ : ρ ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hρε : ρ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  have hΩ (y : E) (hy : y ∈ ball x ρ) : y ∈ Ω ↔ γ y < ⟪y, ν⟫_ℝ :=
    mem_iff_lt_inner_of_inter_eq hpatch (ball_subset_ball hρr hy)
  set W := volume (ball x ρ) ^ (p.toReal⁻¹ - 2⁻¹)
  have hW : W ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (measure_ball_pos volume x hρ).ne' measure_ball_lt_top.ne
  refine ⟨θ * ρ, mul_pos hθ hρ, C₀ * (max 1 W).toNNReal,
    fun a ⟨ham, hell, hosc⟩ u G hu0 hu hGp hvp hgp => ?_⟩
  have hle : volume.restrict ((Ω : Set E) ∩ ball x ρ) ≤ volume.restrict (Ω : Set E) :=
    Measure.restrict_mono inter_subset_left le_rfl
  refine (ENNReal.le_coe_mul_add_of_le_mul_add_mul hW
    (h ham (fun y => hell.opNorm_matrixBilinearForm_le (mem_univ y)) hosc hν
      (hγ.differentiable one_ne_zero) hγν hK hxγ hρ hρr₀ hΩ (fun y hy => ?_) u G hu
      (fun χ hχ hχc _ => W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hχ hχc hu0)
      (hvp.mono_measure hle) (hgp.mono_measure hle) (hGp.mono_measure hle))
    (eLpNorm_mono_measure _ hle) (eLpNorm_mono_measure _ hle)).trans
    (mul_le_mul_right (add_le_add le_self_add le_rfl) _)
  have hy' := hεγ y (lt_of_lt_of_le (mem_ball.1 hy) hρε)
  rw [dist_eq_norm] at hy'
  exact hy'.le

/-- **The local bound at every point of the closure**, with one threshold for the whole closure. -/
private theorem exists_hasLocalGradientLpBound_of_mem_closure {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ⊤) {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (hbdry : (Ω : Set E).HasC1GraphBoundary) (lam Lam : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∀ x ∈ closure (Ω : Set E), ∃ r : ℝ, 0 < r ∧
      ∃ C : ℝ≥0, HasLocalGradientLpBound p Ω (SmallOscillationCoeffs lam Lam δ r₀) x r C := by
  obtain ⟨K, hK⟩ := hbdry.exists_forall_mem_frontier_norm_fderiv_le hΩ
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_hasLocalGradientLpBound_of_mem (n := n) hp hp_top lam Lam
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_hasLocalGradientLpBound_of_graph (n := n) hp hp_top lam Lam K
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {r₀} hr₀ x hx => ?_⟩
  by_cases hxΩ : x ∈ (Ω : Set E)
  · obtain ⟨r, hr, C, hC⟩ := h₁ hr₀ hxΩ
    exact ⟨r, hr, C, fun a ha => hC a (smallOscillationCoeffs_mono (min_le_left _ _) ha)⟩
  · have hxf : x ∈ frontier (Ω : Set E) := ⟨hx, by rwa [Ω.isOpen.interior_eq]⟩
    obtain ⟨ν, γ, r, hν, hγ, hγν, hKγ, hr, hpatch⟩ := hK x hxf
    obtain ⟨r', hr', C, hC⟩ := h₂ hr₀ hxf hν hγ hγν hKγ hr hpatch
    exact ⟨r', hr', C, fun a ha => hC a (smallOscillationCoeffs_mono (min_le_right _ _) ha)⟩

/-- **The covering argument.** Finitely many of the local bounds cover the compact closure of `Ω`,
which bounds `‖∇u‖_{Lᵖ(Ω)}` by `C (‖G‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)} + ‖∇u‖_{L²(Ω)})`, with one constant
for all coefficient fields of small mean oscillation below `r₀`. -/
private theorem exists_eLpNorm_gradient_le_eLpNorm_value_add_eLpNorm_two_of_setAverage_le
    {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ⊤) {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary) (lam Lam : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∃ C : ℝ≥0,
      ∀ a ∈ SmallOscillationCoeffs lam Lam δ r₀, ∀ (u : W1p volume Ω 2) (G : E → E),
      u ∈ w1p0Submodule volume Ω 2 →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
      MemLp G p (volume.restrict Ω) → MemLp (W1p.value u) p (volume.restrict Ω) →
      MemLp (W1p.gradient u) p (volume.restrict Ω) →
      eLpNorm (W1p.gradient u) p (volume.restrict Ω) ≤
        C * (eLpNorm G p (volume.restrict Ω) + eLpNorm (W1p.value u) p (volume.restrict Ω) +
          eLpNorm (W1p.gradient u) 2 (volume.restrict Ω)) := by
  obtain ⟨δ, hδ, hloc⟩ := exists_hasLocalGradientLpBound_of_mem_closure hp hp_top hΩ hbdry lam Lam
  refine ⟨δ, hδ, fun {r₀} hr₀ => ?_⟩
  obtain ⟨C, hC⟩ := hΩ.isCompact_closure.exists_forall_eLpNorm_restrict_le_mul subset_closure
    (one_le_two.trans hp.le)
    (f := fun i : (E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) × W1p volume Ω 2 × (E → E) =>
      W1p.gradient i.2.1)
    (P := fun i => i.1 ∈ SmallOscillationCoeffs lam Lam δ r₀ ∧ i.2.1 ∈ w1p0Submodule volume Ω 2 ∧
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 i.1 0 0 i.2.1 (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in Ω, ⟪i.2.2 x, ∇ (φ : E → ℝ) x⟫_ℝ) ∧ MemLp i.2.2 p (volume.restrict Ω) ∧
      MemLp (W1p.value i.2.1) p (volume.restrict Ω) ∧
        MemLp (W1p.gradient i.2.1) p (volume.restrict Ω))
    (N := fun i => eLpNorm i.2.2 p (volume.restrict Ω) +
      eLpNorm (W1p.value i.2.1) p (volume.restrict Ω) +
        eLpNorm (W1p.gradient i.2.1) 2 (volume.restrict Ω)) fun x hx => by
    obtain ⟨r, hr, C, hC⟩ := hloc hr₀ x hx
    exact ⟨ball x r, ball_mem_nhds x hr, C,
      fun i hi => by
        obtain ⟨ha, hu0, hu, hGp, hvp, hgp⟩ := hi
        exact hC i.1 ha i.2.1 i.2.2 hu0 hu hGp hvp hgp⟩
  exact ⟨C, fun a ha u G hu0 hu hGp hvp hgp => hC (a, u, G) ⟨ha, hu0, hu, hGp, hvp, hgp⟩⟩

/-- **The global `W^{1,p}` estimate with the lower-order term, uniformly in the coefficients.**
Let `2 < p < ∞` and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph
boundary (`Set.HasC1GraphBoundary`). There is a threshold `δ > 0`, depending on `Ω`, `p`, `λ` and
`Λ`, with the following property. For every radius `r₀ > 0` there is a constant `C` such that for
every measurable coefficient matrix `a` on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`,
neither symmetric nor continuous, which on every ball of radius at most `r₀` is within `δ` in mean
of a constant matrix uniformly elliptic with the same constants, every `u ∈ H¹₀(Ω)` solving
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, with `∇u ∈ Lᵖ(Ω)`, satisfies

`‖∇u‖_{Lᵖ(Ω)} ≤ C (‖G‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`.

The constant depends on `a` only through `λ`, `Λ` and `r₀`, so one constant serves a family of
coefficient fields with a common radius below which their mean oscillation is small, such as the
mollifications of one field of vanishing mean oscillation. The membership `∇u ∈ Lᵖ(Ω)` is an a
priori assumption. The term `‖u‖_{Lᵖ(Ω)}` is absorbed in
`TauCeti.PDE.exists_eLpNorm_gradient_le_of_setAverage_le_of_contDiff_graph`. -/
private theorem exists_eLpNorm_gradient_le_eLpNorm_value_of_setAverage_le_of_contDiff_graph
    {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ⊤) {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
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
        MemLp (W1p.gradient u) p (volume.restrict Ω) →
        eLpNorm (W1p.gradient u) p (volume.restrict Ω) ≤
          C * (eLpNorm G p (volume.restrict Ω) + eLpNorm (W1p.value u) p (volume.restrict Ω)) := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_eLpNorm_gradient_le_eLpNorm_value_add_eLpNorm_two_of_setAverage_le hp hp_top hΩ hbdry
      lam Lam
  refine ⟨δ, hδ, fun {r₀} hr₀ => ?_⟩
  obtain ⟨C₀, hC₀⟩ := h hr₀
  -- The factor `|Ω|^(1/2 - 1/p) / λ` of the energy estimate.
  set V : ℝ≥0 := (volume (Ω : Set E) ^ (2⁻¹ - p.toReal⁻¹) * (ENNReal.ofReal lam)⁻¹).toNNReal
  refine ⟨C₀ * (1 + V) + 1, fun {a} ham hell hosc u G hu0 hu hgp => ?_⟩
  set Z := eLpNorm G p (volume.restrict Ω)
  set Y := eLpNorm (W1p.value u) p (volume.restrict Ω)
  -- Data outside `Lᵖ(Ω)` make the right side infinite.
  have hc : ((C₀ * (1 + V) + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by positivity
  by_cases hfin : Z ≠ ⊤ ∧ Y ≠ ⊤
  swap
  · rcases not_and_or.1 hfin with hZ | hY
    · rw [not_ne_iff.1 hZ, top_add, ENNReal.mul_top hc]
      exact le_top
    · rw [not_ne_iff.1 hY, add_top, ENNReal.mul_top hc]
      exact le_top
  have hp0 : p ≠ 0 := (zero_lt_two.trans hp).ne'
  have hGp : MemLp G p (volume.restrict Ω) :=
    (memLp_iff_eLpNorm_of_ne_zero hp0).2 (lt_top_iff_ne_top.2 hfin.1)
  -- The energy estimate bounds `‖∇u‖_{L²(Ω)}` by `V ‖G‖_{Lᵖ(Ω)}`.
  have hw : eLpNorm (W1p.gradient u) 2 (volume.restrict Ω) ≤ V * Z :=
    UniformlyEllipticOn.eLpNorm_gradient_two_le_toNNReal_mul_eLpNorm_of_mem_w1p0Submodule
      (hell.mono_set (subset_univ _)) ham.restrict hΩ.measure_lt_top.ne hu0 hu hp.le hGp
  have hZY : Z + Y + V * Z ≤ (1 + V) * (Z + Y) :=
    calc Z + Y + V * Z = (1 + V) * Z + Y := by ring
      _ ≤ (1 + V) * Z + (1 + V) * Y := add_le_add le_rfl (le_mul_of_one_le_left' le_self_add)
      _ = (1 + V) * (Z + Y) := (mul_add _ _ _).symm
  calc eLpNorm (W1p.gradient u) p (volume.restrict Ω)
      ≤ C₀ * (Z + Y + eLpNorm (W1p.gradient u) 2 (volume.restrict Ω)) :=
        hC₀ a ⟨ham, hell, hosc⟩ u G hu0 hu hGp
          ((memLp_iff_eLpNorm_of_ne_zero hp0).2 (lt_top_iff_ne_top.2 hfin.2)) hgp
    _ ≤ C₀ * ((1 + V) * (Z + Y)) := mul_le_mul_right ((add_le_add le_rfl hw).trans hZY) _
    _ = ((C₀ * (1 + V) : ℝ≥0) : ℝ≥0∞) * (Z + Y) := by
        rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one, mul_assoc (C₀ : ℝ≥0∞)]
    _ ≤ _ := mul_le_mul_left (by exact_mod_cast le_self_add) _

/-- **The global `W^{1,p}` estimate on a bounded domain with `C¹` boundary, without the
lower-order term and uniformly in the coefficients.** Let `2 < p < ∞` and let `Ω ⊆ ℝ^{n+1}` be a
bounded open set with `C¹` graph boundary. There is a threshold `δ > 0`, depending on `Ω`, `p`, `λ`
and `Λ`, such that for every radius `r₀ > 0` there is a constant `C` with the following property.
For every measurable coefficient matrix `a` on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`
and within `δ` in mean of an elliptic constant matrix on every ball of radius at most `r₀`, every
`u ∈ H¹₀(Ω)` solving `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, with `G` and `∇u` in `Lᵖ(Ω)`,
satisfies `‖∇u‖_{Lᵖ(Ω)} ≤ C ‖G‖_{Lᵖ(Ω)}`.

The constant depends on `a` only through `λ`, `Λ` and `r₀`, so one constant serves a family of
coefficient fields with a common radius below which their mean oscillation is small, such as the
mollifications of one field of vanishing mean oscillation. The membership `∇u ∈ Lᵖ(Ω)` is an a
priori assumption; it is removed for coefficients of vanishing mean oscillation in the regularity
theorem `TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_memVMO_of_contDiff_graph`. -/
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

end Global

end PDE

end TauCeti
