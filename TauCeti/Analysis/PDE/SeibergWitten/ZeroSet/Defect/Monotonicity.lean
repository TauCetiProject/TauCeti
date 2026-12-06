/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.Energy
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Monotonicity
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Hermitian
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Curvature

/-!
# Taubes's monotonicity inequality from the projected curvature equation

In the large-parameter analysis of the Seiberg–Witten equations on a symplectic four-manifold, a
solution at parameter `r` has normalized spinor `χ = α u₀ + β` and real curvature form `F = i F_a`,
and its defect energy on a set `B` is `E_r(B) = (r / 4) ∫_B |1 - |α|² - |β|²|`
(`TauCeti.SeibergWitten.defectMeasure`). Taubes's monotonicity formula says that the defect energy
`E(σ) = E_r(B_σ)` of the balls about any centre satisfies the differential inequality

`E(σ) ≤ (σ / 2) (1 + C₁ r^(-1/2)) E'(σ) + K σ⁴`,

with constants independent of `r`, of the solution and of the centre. In a flat chart, a Hermitian
four-space with Kähler form `ω`, this file derives it for every closed `C¹` two-form `F` and
continuous fields `α`, `β` (with values in any normed groups) satisfying, on a ball `B_R`, only the
following inputs of Taubes's argument:

* the `ω`-component of the curvature equation, `⟪ω, F⟫ / 2 = (r / 8) (1 - |α|² + |β|²)` up to an
  error at most `P`, which is the forcing and background term;
* `|α|² + |β|² ≤ 1 + C / r` and `r |β|² ≤ B`;
* the coarse anti-self-dual bound `|F⁻| ≤ (r / (4 √2)) (1 + C₁ r^(-1/2)) w₊ + K₀`, where
  `w₊ = max (1 - |α|²) 0`.

The conclusion holds at every radius `σ ∈ (0, R)`, with
`K = max (C / 2 + 2 P) K₁ (|S| / 2 + |B₁|)`, `K₁ = (1 + C₁) B / 4 + B / 8 + P + K₀ / √2`
(`TauCeti.SeibergWitten.toReal_defectMeasure_closedBall_le_mul_deriv_add`). Unlike
`TauCeti.SeibergWitten.measure_closedBall_le_mul_deriv_add_of_add_hodgeStar_eq`, which is derived
from it, the statement involves no spinor module: the rest of the self-dual part of the curvature
equation is not used.

The proof feeds two pointwise comparisons into the monotonicity inequality for a density
(`TauCeti.SeibergWitten.measure_closedBall_le_mul_deriv_add`). With
`d = (r / 4) |1 - |α|² - |β|²|` the defect density and `ε = C₁ r^(-1/2) ≤ C₁`, the projected
curvature equation and the bound on `|χ|²` give `⟪ω, F⟫ ≥ d - C / 2 - 2 P`. The largest value
of the Hermitian part `F(v, J v)` on unit vectors is `⟪ω, F⟫ / 2 + |F⁻| / √2`
(`TauCeti.AlmostComplexStructure.abs_hermitianForm_apply_self_sub_le`), which the anti-self-dual
bound and `r |β|² ≤ B` bound by `(1 + ε) d + K₁`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Propositions 3.1–3.2.
-/

public section

noncomputable section

open Metric MeasureTheory Module ContinuousAlternatingMap Set
open scoped RealInnerProductSpace

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fact (finrank ℝ V = 4)]
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V} {o : Orientation ℝ V (Fin 4)}
  (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) (hkl : 2 + 2 = finrank ℝ V)
  (he : e.toBasis.orientation = o)
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {G H : Type*} [NormedAddCommGroup G] [NormedAddCommGroup H]

/-- The upper comparison: if `k / 2` is `(r / 8) (1 - a + b)` up to `P`, `r b ≤ B` and
`n ≤ (r / (4 √2)) (1 + ε) max (1 - a) 0 + K₀` with `0 ≤ ε ≤ C₁`, then `k / 2 + n / √2` is at most
`1 + ε` times the defect density `(r / 4) |1 - a - b|` plus `(1 + C₁) B / 4 + B / 8 + P + K₀ / √2`.
-/
private theorem div_two_add_div_sqrt_two_le {k n a b r ε C₁ B P K₀ : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (hε : 0 ≤ ε) (hεC : ε ≤ C₁) (hk : |k / 2 - r / 8 * (1 - a + b)| ≤ P) (hrb : r * b ≤ B)
    (hn : n ≤ r / (4 * √2) * (1 + ε) * max (1 - a) 0 + K₀) :
    k / 2 + n / √2 ≤
      (1 + ε) * (r / 4 * |1 - a - b|) + ((1 + C₁) * B / 4 + B / 8 + P + K₀ / √2) := by
  have h₁ := (abs_le.1 hk).2
  have h₀ : 0 ≤ (1 + C₁) * B := mul_nonneg (by linarith) ((mul_nonneg hr.le hb).trans hrb)
  have h₃ : n / √2 ≤ r / 8 * (1 + ε) * max (1 - a) 0 + K₀ / √2 := by
    refine (div_le_div_of_nonneg_right hn (Real.sqrt_nonneg 2)).trans_eq ?_
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs : r / (4 * √2) / √2 = r / 8 := by rw [div_div, mul_assoc, h2]; norm_num
    rw [add_div, ← hs]
    ring
  have h₄ : (1 + ε) * (r * b) ≤ (1 + C₁) * B :=
    mul_le_mul (by linarith) hrb (by positivity) (by linarith)
  have h₅ : (1 + ε) * (r / 4 * (1 - a - b)) ≤ (1 + ε) * (r / 4 * |1 - a - b|) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
      (by positivity)
  have h₆ : 0 ≤ (1 + ε) * (r / 4 * |1 - a - b|) := by positivity
  rcases le_total a 1 with ha | ha
  · rw [max_eq_left (by linarith)] at h₃
    have h₇ : 0 ≤ r * ε * (1 - a) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  · rw [max_eq_right (by linarith)] at h₃
    have h₇ : r * (1 - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith)
    nlinarith

include h₀ h₂ hkl he in
/-- **Taubes's monotonicity inequality for the defect energy.** Let `F` be a closed `C¹` two-form
field on the ball `B_R = ball x₀ R` of a Hermitian four-space, with Kähler form `ω` and
anti-self-dual part `F⁻ = (F - ⋆F) / 2`, and let `α`, `β` be continuous on `B_R`. Suppose that on
`B_R`, for some `r ≥ 1`:

* `|⟪ω, F⟫ / 2 - (r / 8) (1 - |α|² + |β|²)| ≤ P`,
* `|α|² + |β|² ≤ 1 + C / r` and `r |β|² ≤ B`,
* `|F⁻| ≤ (r / (4 √2)) (1 + C₁ / √r) max (1 - |α|²) 0 + K₀`,

with `C, C₁ ≥ 0`. Then the defect energy `E(ρ) = E_r(B_ρ)` satisfies, at every `σ ∈ (0, R)`,

`E(σ) ≤ (σ / 2) (1 + C₁ / √r) E'(σ) + K σ⁴`,

with `K = max (C / 2 + 2 P) ((1 + C₁) B / 4 + B / 8 + P + K₀ / √2) (|S| / 2 + |B₁|)`, which does
not depend on `r`, on the fields or on `x₀`. -/
theorem toReal_defectMeasure_closedBall_le_mul_deriv_add {F : V → V [⋀^Fin 2]→L[ℝ] ℝ}
    {α : V → G} {β : V → H} {x₀ : V} {r R C B P C₁ K₀ σ : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C)
    (hC₁ : 0 ≤ C₁) (hF : ∀ x ∈ ball x₀ R, ContDiffAt ℝ 1 F x)
    (hdF : ∀ x ∈ ball x₀ R, extDeriv F x = 0)
    (hα : ContinuousOn α (ball x₀ R)) (hβ : ContinuousOn β (ball x₀ R))
    (hcurv : ∀ x ∈ ball x₀ R, |⟪J.kahlerForm, (alternatingFormEquiv V 2).symm (F x)⟫ / 2 -
      r / 8 * (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2)| ≤ P)
    (hχ : ∀ x ∈ ball x₀ R, ‖α x‖ ^ 2 + ‖β x‖ ^ 2 ≤ 1 + C / r)
    (hβB : ∀ x ∈ ball x₀ R, r * ‖β x‖ ^ 2 ≤ B)
    (hasd : ∀ x ∈ ball x₀ R, ‖(2⁻¹ : ℝ) • ((alternatingFormEquiv V 2).symm (F x) -
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (F x)))‖ ≤
      r / (4 * √2) * (1 + C₁ / √r) * max (1 - ‖α x‖ ^ 2) 0 + K₀)
    (hσ : σ ∈ Ioo 0 R) :
    (defectMeasure μ r α β (closedBall x₀ σ)).toReal ≤
      σ / 2 * (1 + C₁ / √r) *
          deriv (fun ρ ↦ (defectMeasure μ r α β (closedBall x₀ ρ)).toReal) σ +
        max (C / 2 + 2 * P) ((1 + C₁) * B / 4 + B / 8 + P + K₀ / √2) *
          (μ.toSphere.real univ / 2 + μ.real (ball (0 : V) 1)) * σ ^ 4 := by
  set K := max (C / 2 + 2 * P) ((1 + C₁) * B / 4 + B / 8 + P + K₀ / √2)
  have hr0 : 0 < r := by linarith
  have hε : 0 ≤ C₁ / √r := by positivity
  have hεC : C₁ / √r ≤ C₁ := div_le_self hC₁ (Real.one_le_sqrt.2 hr)
  -- The Kähler component of `F x` is `⟪ω, F x⟫`.
  have hkahler (x : V) : F x ![e 0, e 1] + F x ![e 2, e 3] =
      ⟪J.kahlerForm, (alternatingFormEquiv V 2).symm (F x)⟫ := by
    rw [real_inner_comm, AlmostComplexStructure.kahlerForm_eq_ιMulti_add_ιMulti h₀ h₂,
      inner_add_right, inner_alternatingFormEquiv_symm_ιMulti,
      inner_alternatingFormEquiv_symm_ιMulti]
  -- The curvature equation and the bound on `|χ|²` bound `⟪ω, F⟫` below by the defect density.
  have hω (x : V) (hx : x ∈ ball x₀ R) :
      r / 4 * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ≤ F x ![e 0, e 1] + F x ![e 2, e 3] + K := by
    rw [hkahler]
    linarith [mul_abs_one_sub_sub_le hr0 hC (sq_nonneg ‖β x‖) (hχ x hx), (abs_le.1 (hcurv x hx)).1,
      le_max_left (C / 2 + 2 * P) ((1 + C₁) * B / 4 + B / 8 + P + K₀ / √2)]
  -- The largest Hermitian value `⟪ω, F⟫ / 2 + ‖F⁻‖ / √2` is bounded by the defect density.
  have hB (x : V) (hx : x ∈ ball x₀ R) (v : V) : F x ![v, J v] ≤
      ((1 + C₁ / √r) * (r / 4 * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2|) + K) * ‖v‖ ^ 2 := by
    have h := (abs_le.1 (AlmostComplexStructure.abs_hermitianForm_apply_self_sub_le h₀ h₂ hkl he
      ((alternatingFormEquiv V 2).symm (F x)) v)).2
    rw [AlmostComplexStructure.hermitianForm_apply_self, inner_alternatingFormEquiv_symm_ιMulti]
      at h
    have hg := div_two_add_div_sqrt_two_le hr0 (by positivity) hε hεC (hcurv x hx) (hβB x hx)
      (hasd x hx)
    have hK := le_max_right (C / 2 + 2 * P) ((1 + C₁) * B / 4 + B / 8 + P + K₀ / √2)
    nlinarith [sq_nonneg ‖v‖]
  have hd : ContinuousOn (fun x ↦ r / 4 * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2|) (ball x₀ R) :=
    continuousOn_const.mul ((continuousOn_const.sub (hα.norm.pow 2)).sub (hβ.norm.pow 2)).abs
  rw [defectMeasure_def]
  exact measure_closedBall_le_mul_deriv_add (μ := μ) h₀ h₂ hF hdF hd (fun x _ ↦ by positivity) hω
    (fun x hx ↦ hB x (sphere_subset_closedBall.trans (closedBall_subset_ball hσ.2) hx)) hσ

end TauCeti.SeibergWitten
