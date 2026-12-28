/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive
public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Bootstrap
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable

/-!
# Interior `W^{1,r}` regularity for VMO coefficients under inverse-coercive ellipticity

Let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, not necessarily symmetric, and let
`u ∈ W^{1,p}(Ω)`, `1 < p < ∞`, be a local weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` in `Ω`,

that is `∫_Ω ⟨∇φ, a ∇u⟩ = ∫_Ω f φ + ∫_Ω ⟪G, ∇φ⟫` for every test function `φ` on `Ω`. This file
proves the interior `W^{1,r}` estimates for every `r < ∞` when `a` has small or vanishing mean
oscillation and is uniformly elliptic in the almost-everywhere inverse-coercive sense
(`TauCeti.PDE.IsUniformlyEllipticAE`), the ellipticity hypothesis of the divergence-form theory:
for almost every `x` and every `ξ`, `ξ · a(x)ξ ≥ λ‖ξ‖²` and `ξ · a(x)⁻¹ξ ≥ Λ⁻¹‖ξ‖²`. Ellipticity is
asked only where the equation is used, on the ball of the estimate or on `Ω`. Off that set `a` may
degenerate and need not be bounded; only its mean oscillation is controlled there.

If the VMO modulus of `a` at a radius `r₀` is at most `λ δ`, then on every ball
`B = B(x₀, R) ⊆ Ω` with `R ≤ r₀`, for every `0 < θ < 1`,

`‖∇u‖_{Lʳ(B(x₀, θ R))} ≤ C ((‖G‖_{Lʳ(B)} + R ‖f‖_{Lʳ(B)}) / λ + |B|^(1/r - 1/p) ‖∇u‖_{Lᵖ(B)})`,

where `C` and `δ` depend only on `n`, `p`, `r`, `θ` and a bound for the ratio `Λ / λ` of the
inverse-coercive constants.

The theorems reduce to those for the pointwise operator-bound predicate
(`TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le_of_w1p_of_le_mul` and
`TauCeti.PDE.memLpLoc_value_and_memLpLoc_gradient_of_memVMO`): changing `a` on a null set, which
affects neither its mean oscillation nor the weak equation, makes the operator bound with the same
constants hold at every point of the ball, or of `Ω`.

## Main declarations

* `TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le_of_isUniformlyEllipticAE`:
  the estimate for coefficients of small mean oscillation below a radius.
* `TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_memVMO_of_isUniformlyEllipticAE`: the
  same for coefficients of vanishing mean oscillation, below a radius depending on the coefficients.
* `TauCeti.PDE.memLpLoc_value_and_memLpLoc_gradient_of_memVMO_of_isUniformlyEllipticAE`: the local
  statement on `Ω`.

## References

* G. Di Fazio, *Lᵖ estimates for divergence form elliptic equations with discontinuous
  coefficients*, Boll. Un. Mat. Ital. A (7) **10** (1996), 409–420, Theorem 2.1.
* P. Auscher, M. Qafsaoui, *Observations on `W^{1,p}` estimates for divergence elliptic equations
  with VMO coefficients*, Boll. Un. Mat. Ital. B (8) **5** (2002), 487–509, Theorem 1.1.
* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, Theorem 2.8.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace Matrix
open scoped ENNReal NNReal Distributions Gradient InnerProductSpace

namespace TauCeti.PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- A field which is inverse-coercive on a measurable set `s` agrees almost everywhere on the whole
space with a field satisfying the operator bound at every point of `s`, with the same constants. -/
private theorem IsUniformlyEllipticAE.exists_ae_eq_and_uniformlyEllipticOn_self {s : Set E}
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (h : IsUniformlyEllipticAE volume s a lam Lam) (hs : MeasurableSet s) :
    ∃ b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      a =ᵐ[volume] b ∧ UniformlyEllipticOn s b lam Lam := by
  classical
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  refine ⟨s.piecewise b a, ?_, (hb.mono_set (subset_univ s)).congr (piecewise_eqOn s b a)⟩
  filter_upwards [(ae_restrict_iff' hs).1 hab] with x hx
  by_cases hxs : x ∈ s
  · rw [piecewise_eq_of_mem _ _ _ hxs, hx hxs]
  · rw [piecewise_eq_of_notMem _ _ _ hxs]

/-- The weak equation does not see a change of the coefficients on a null set. -/
private theorem setIntegral_matrixBilinearForm_eq_of_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Opens E}
    {a b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hab : a =ᵐ[volume] b) {u : W1p volume Ω p}
    {T : 𝓓(Ω, ℝ) → ℝ}
    (hu : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) = T φ) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in Ω, matrixBilinearForm (b x) (∇ φ x) (W1p.gradient u x) = T φ := by
  rw [← hu φ]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hab] with x hx
  rw [hx]

/-- **Interior `W^{1,r}` regularity for inverse-coercive coefficients of small mean oscillation.**
Let `1 < p`, `r < ∞` and `0 < θ < 1`. There are constants `C` and `δ > 0`, depending only on `n`,
`p`, `r`, `θ` and a bound `ratio` for the ellipticity ratio `Λ / λ`, with the following property.
Let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, not necessarily symmetric, whose VMO
modulus at the radius `r₀` is at most `λ δ`. Let `u ∈ W^{1,p}(Ω)` solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω`, and let `B = B(x₀, R) ⊆ Ω` with `R ≤ r₀` and
`f, G ∈ Lʳ(B)`, where `a` is uniformly elliptic on `B` in the almost-everywhere inverse-coercive
sense, with constants `λ ≤ Λ ≤ ratio · λ`. Then `u` and `∇u` lie in `Lʳ(B(x₀, θ R))`, and

`‖∇u‖_{Lʳ(B(x₀, θ R))} ≤ C ((‖G‖_{Lʳ(B)} + R ‖f‖_{Lʳ(B)}) / λ + |B|^(1/r - 1/p) ‖∇u‖_{Lᵖ(B)})`. -/
theorem exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le_of_isUniformlyEllipticAE
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hr_top : r ≠ ⊤) (ratio : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ < 1) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ lam Lam : ℝ},
        AEStronglyMeasurable a volume → Lam ≤ ratio * lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤
          ENNReal.ofReal (lam * δ) →
        ∀ {Ω : Opens E} {x₀ : E} {R : ℝ}, R ≤ r₀ →
        IsUniformlyEllipticAE volume (ball x₀ R) a lam Lam → ball x₀ R ⊆ (Ω : Set E) →
        ∀ (u : W1p volume Ω p) (G : E → E) (f : E → ℝ),
          MemLp G r (volume.restrict (ball x₀ R)) → MemLp f r (volume.restrict (ball x₀ R)) →
          (∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
            (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) →
          MemLp (W1p.value u) r (volume.restrict (ball x₀ (θ * R))) ∧
          MemLp (W1p.gradient u) r (volume.restrict (ball x₀ (θ * R))) ∧
          eLpNorm (W1p.gradient u) r (volume.restrict (ball x₀ (θ * R))) ≤
            C * (ENNReal.ofReal lam⁻¹ * (eLpNorm G r (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R * eLpNorm f r (volume.restrict (ball x₀ R))) +
              volume (ball x₀ R) ^ (r.toReal⁻¹ - p.toReal⁻¹) *
                eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, h⟩ :=
    exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le_of_w1p_of_le_mul (n := n) hp hr_top
      ratio hθ hθ1
  refine ⟨C, δ, hδ,
    fun {a r₀ lam Lam} ham hratio hη {Ω x₀ R} hRr hell hball u G f hG hf hu => ?_⟩
  obtain ⟨b, hab, hb⟩ := hell.exists_ae_eq_and_uniformlyEllipticOn_self measurableSet_ball
  exact h (ham.congr hab) hratio
    ((vmoModulus_congr_ae (hab.fun_comp (toEuclideanCLM (𝕜 := ℝ))) r₀).symm.trans_le hη) hRr hb
    hball u G f hG hf (setIntegral_matrixBilinearForm_eq_of_ae_eq hab hu)

/-- **Interior `W^{1,r}` regularity for inverse-coercive coefficients of vanishing mean
oscillation.** Let `1 < p`, `r < ∞` and `0 < θ < 1`. There is a constant `C`, depending only on `n`,
`p`, `r`, `θ` and a bound `ratio` for the ellipticity ratio `Λ / λ`, with the following property.
Let `Λ ≤ ratio · λ`, and let `a` be a coefficient matrix on `ℝ^{n+1}`, not necessarily
symmetric, whose operators `a(x)` have vanishing mean oscillation. Then there is a radius `r₀ > 0`
such that, whenever `u ∈ W^{1,p}(Ω)` solves `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω`,
`B = B(x₀, R) ⊆ Ω` with `R ≤ r₀`, `a` is uniformly elliptic on `B` in the almost-everywhere
inverse-coercive sense with constants `λ, Λ`, and `f, G ∈ Lʳ(B)`, both `u` and `∇u` lie in
`Lʳ(B(x₀, θ R))`, and

`‖∇u‖_{Lʳ(B(x₀, θ R))} ≤ C ((‖G‖_{Lʳ(B)} + R ‖f‖_{Lʳ(B)}) / λ + |B|^(1/r - 1/p) ‖∇u‖_{Lᵖ(B)})`.

The radius depends on `a` only through `λ` and its VMO modulus; see
`TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le_of_isUniformlyEllipticAE`.
-/
theorem exists_memLp_gradient_ball_and_eLpNorm_le_of_memVMO_of_isUniformlyEllipticAE
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hr_top : r ≠ ⊤) (ratio : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ < 1) :
    ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ},
      MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume → Lam ≤ ratio * lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ {Ω : Opens E} {x₀ : E} {R : ℝ}, R ≤ r₀ →
        IsUniformlyEllipticAE volume (ball x₀ R) a lam Lam → ball x₀ R ⊆ (Ω : Set E) →
        ∀ (u : W1p volume Ω p) (G : E → E) (f : E → ℝ),
          MemLp G r (volume.restrict (ball x₀ R)) → MemLp f r (volume.restrict (ball x₀ R)) →
          (∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
            (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) →
          MemLp (W1p.value u) r (volume.restrict (ball x₀ (θ * R))) ∧
          MemLp (W1p.gradient u) r (volume.restrict (ball x₀ (θ * R))) ∧
          eLpNorm (W1p.gradient u) r (volume.restrict (ball x₀ (θ * R))) ≤
            C * (ENNReal.ofReal lam⁻¹ * (eLpNorm G r (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R * eLpNorm f r (volume.restrict (ball x₀ R))) +
              volume (ball x₀ R) ^ (r.toReal⁻¹ - p.toReal⁻¹) *
                eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, hmain⟩ :=
    exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le_of_isUniformlyEllipticAE (n := n)
      hp hr_top ratio hθ hθ1
  refine ⟨C, fun {a lam Lam} hvmo hratio => ?_⟩
  rcases le_or_gt lam 0 with hlam | hlam
  · exact ⟨1, one_pos, fun _ hell => absurd hell.pos hlam.not_gt⟩
  obtain ⟨hbmo, hη⟩ := memVMO_iff.1 hvmo
  obtain ⟨r₀, hr₀, hηr⟩ := hη _ (ENNReal.ofReal_pos.2 (mul_pos hlam hδ))
  exact ⟨r₀, hr₀, hmain
    (Matrix.aestronglyMeasurable_toEuclideanCLM_iff.1 hbmo.locallyIntegrable.aestronglyMeasurable)
    hratio hηr⟩

/-- **Local regularity in the full range of exponents, for inverse-coercive coefficients of
vanishing mean oscillation.** Let `a` be a coefficient matrix on `ℝ^{n+1}`, not necessarily
symmetric, whose operators `a(x)` have vanishing mean oscillation, uniformly elliptic on `Ω` in the
almost-everywhere inverse-coercive sense. Let `u ∈ W^{1,p}(Ω)`, `p > 1`, solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω`. If `f, G ∈ Lʳ_loc(Ω)` with `r < ∞`, then
`u, ∇u ∈ Lʳ_loc(Ω)`. -/
theorem memLpLoc_value_and_memLpLoc_gradient_of_memVMO_of_isUniformlyEllipticAE {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hr_top : r ≠ ⊤) {lam Lam : ℝ}
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {Ω : Opens E}
    (hell : IsUniformlyEllipticAE volume (Ω : Set E) a lam Lam) {u : W1p volume Ω p} {G : E → E}
    {f : E → ℝ} (hG : MemLpLoc r Ω G volume) (hf : MemLpLoc r Ω f volume)
    (hu : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
      (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) :
    MemLpLoc r Ω (W1p.value u) volume ∧ MemLpLoc r Ω (W1p.gradient u) volume := by
  obtain ⟨b, hab, hb⟩ :=
    hell.exists_ae_eq_and_uniformlyEllipticOn_self Ω.isOpen.measurableSet
  exact memLpLoc_value_and_memLpLoc_gradient_of_memVMO hp hr_top
    (hvmo.congr_ae (hab.fun_comp (toEuclideanCLM (𝕜 := ℝ)))) hb hG hf
    (setIntegral_matrixBilinearForm_eq_of_ae_eq hab hu)

end TauCeti.PDE
