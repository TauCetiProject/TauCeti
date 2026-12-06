/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Monotonicity
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.Energy
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Monotone

/-!
# Taubes's monotonicity inequality for the defect energy

In the large-parameter analysis of the Seiberg–Witten equations on a symplectic four-manifold, a
solution at parameter `r` has normalized spinor `χ = α u₀ + β` and real curvature form `F = i F_a`,
and its defect energy on a set `B` is `E_r(B) = (r / 4) ∫_B |1 - |α|² - |β|²|`
(`TauCeti.SeibergWitten.defectMeasure`). Taubes's monotonicity formula says that the defect energy
`E(σ) = E_r(B_σ)` of the balls about any centre satisfies the differential inequality

`E(σ) ≤ (σ / 2) (1 + C₁ r^(-1/2)) E'(σ) + K σ⁴`,

with constants independent of `r`, of the solution and of the centre. This file proves it in a
flat chart, a Hermitian four-space with Kähler form `ω`, for every closed `C¹` two-form `F` and
fields `α`, `β` satisfying, on a ball `B_R`, the inputs of Taubes's argument:

* the projected curvature equation `⟪ω, F⟫ / 2 = (r / 8) (1 - |α|² + |β|²)` up to an error at
  most `P`, which is the forcing and background term;
* `|α|² + |β|² ≤ 1 + C / r` and `r |β|² ≤ B`;
* the coarse anti-self-dual bound `|F⁻| ≤ (r / (4 √2)) (1 + C₁ r^(-1/2)) w₊ + K₀`, where
  `w₊ = max (1 - |α|²) 0`.

The conclusion holds at every radius `σ ∈ (0, R)` where `E` is differentiable
(`TauCeti.SeibergWitten.toReal_defectMeasure_closedBall_le_mul_deriv_add`), hence at almost
every such radius (`TauCeti.SeibergWitten.ae_toReal_defectMeasure_closedBall_le_mul_deriv_add`),
with `K = (2 K₁ + C / 2 + 2 P) |B₁|`, `K₁ = (1 + C₁) B / 4 + B / 8 + P + K₀ / √2` and `|B₁|` the
volume of the unit ball. This is the form of the hypothesis of the quadratic density bounds
`TauCeti.exists_forall_measure_closedBall_le_of_ae_le` and
`TauCeti.exists_forall_ofReal_mul_sq_le_measure_closedBall_of_ae_le`, and of the limit theorem
`TauCeti.SeibergWitten.exists_strictMono_tendsto_integral_defectMeasure_and_le_measure_closedBall`,
with no curvature correction `1 + C σ` in the flat chart.

The proof feeds two pointwise comparisons into the monotonicity inequality on balls
(`TauCeti.setIntegral_closedBall_le_mul_of_hasDerivWithinAt`). With `d = (r / 4) |1 - |α|² - |β|²|`
the defect density and `ε = C₁ r^(-1/2) ≤ C₁`, the curvature equation and the bound on `|χ|²` give
`⟪ω, F⟫ ≥ d - C / 2 - 2 P`, and together with the anti-self-dual bound and `r |β|² ≤ B` they give
`⟪ω, F⟫ / 2 + |F⁻| / √2 ≤ (1 + ε) d + K₁`. The ball inequality then bounds
`E(σ) - (C / 2 + 2 P) |B_σ|` by `σ / 2` times the derivative of `(1 + ε) E(ρ) + K₁ |B_ρ|`.

The inputs are hypotheses here: on a closed manifold they are Taubes's coarse a priori estimates
for solutions, read in a chart.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Propositions 3.1–3.2.
-/

public section

noncomputable section

open Metric MeasureTheory Module ContinuousAlternatingMap Filter
open scoped RealInnerProductSpace

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fact (finrank ℝ V = 4)]
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V} {o : Orientation ℝ V (Fin 4)}
  (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) (hkl : 2 + 2 = finrank ℝ V)
  (he : e.toBasis.orientation = o)
  [MeasurableSpace V] [BorelSpace V] {G H : Type*} [NormedAddCommGroup G] [NormedAddCommGroup H]

omit [Fact (finrank ℝ V = 4)] in
/-- The defect energy of a closed ball is the integral of the defect density over it, when `α`
and `β` are continuous and `r ≥ 0`. -/
private theorem defectMeasure_closedBall_eq_ofReal {α : V → G} {β : V → H} (hα : Continuous α)
    (hβ : Continuous β) {r : ℝ} (hr : 0 ≤ r) (x₀ : V) (ρ : ℝ) :
    defectMeasure volume r α β (closedBall x₀ ρ) =
      ENNReal.ofReal (∫ x in closedBall x₀ ρ, r / 4 * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2|) := by
  have hd : Continuous fun x ↦ r / 4 * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| := by fun_prop
  rw [defectMeasure_apply, ofReal_integral_eq_lintegral_ofReal
    (hd.continuousOn.integrableOn_compact (isCompact_closedBall x₀ ρ))
    (Eventually.of_forall fun x ↦ by positivity)]

/-- The lower comparison: if `k / 2` is `(r / 8) (1 - a + b)` up to `P` and `a + b ≤ 1 + C / r`,
then `k` is at least the defect density `(r / 4) |1 - a - b|` minus `C / 2 + 2 P`. -/
private theorem mul_abs_sub_le_of_abs_sub_le {k a b r C P : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (hC : 0 ≤ C) (hk : |k / 2 - r / 8 * (1 - a + b)| ≤ P) (hab : a + b ≤ 1 + C / r) :
    r / 4 * |1 - a - b| - (C / 2 + 2 * P) ≤ k := by
  have h₁ := (abs_le.1 hk).1
  have h₀ : 0 ≤ r * b := mul_nonneg hr.le hb
  have h₂ : r * (a + b - 1) ≤ C := by
    have h := mul_le_mul_of_nonneg_left hab hr.le
    have hrC : r * (C / r) = C := mul_div_cancel₀ C hr.ne'
    nlinarith
  rcases le_total 0 (1 - a - b) with h | h
  · rw [abs_of_nonneg h]
    nlinarith
  · rw [abs_of_nonpos h]
    nlinarith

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
    field_simp
    linear_combination (-4 * r * (1 + ε) * max (1 - a) 0) * h2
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

/-- In dimension four, if `E(ρ) = ∫_{B_ρ} d` has derivative `E'` at `σ > 0`, then
`ρ ↦ ∫_{B_ρ} (a d + K₁) = a E(ρ) + K₁ ρ⁴ |B₁|` has derivative `a E' + 4 K₁ σ³ |B₁|` there. -/
private theorem hasDerivAt_setIntegral_closedBall_mul_add {d : V → ℝ} (hdc : Continuous d)
    {x₀ : V} {σ a K₁ e : ℝ} (hσ : 0 < σ)
    (hd : HasDerivAt (fun ρ ↦ ∫ x in closedBall x₀ ρ, d x) e σ) :
    HasDerivAt (fun ρ ↦ ∫ x in closedBall x₀ ρ, (a * d x + K₁))
      (a * e + K₁ * (4 * σ ^ 3 * volume.real (ball (0 : V) 1))) σ := by
  set v := volume.real (ball (0 : V) 1)
  have hG (ρ : ℝ) (hρ : 0 ≤ ρ) : ∫ x in closedBall x₀ ρ, (a * d x + K₁) =
      a * (∫ x in closedBall x₀ ρ, d x) + K₁ * (ρ ^ 4 * v) := by
    rw [integral_add ((hdc.continuousOn.integrableOn_compact (isCompact_closedBall x₀ ρ)).const_mul
      _) (integrableOn_const measure_closedBall_lt_top.ne), integral_const_mul, setIntegral_const,
      Measure.addHaar_real_closedBall _ _ hρ, (Fact.out : finrank ℝ V = 4), smul_eq_mul,
      mul_comm (ρ ^ 4 * v)]
  have hp : HasDerivAt (fun ρ : ℝ ↦ ρ ^ 4 * v) (4 * σ ^ 3 * v) σ := by
    simpa using (hasDerivAt_pow 4 σ).mul_const v
  exact ((hd.const_mul a).add (hp.const_mul K₁)).congr_of_eventuallyEq
    ((lt_mem_nhds hσ).mono fun ρ hρ ↦ by simp only [Pi.add_apply]; exact hG ρ hρ.le)

include h₀ h₂ hkl he in
/-- **Taubes's monotonicity inequality for the defect energy.** Let `F` be a closed `C¹` two-form
on a Hermitian four-space, with Kähler form `ω` and anti-self-dual part `F⁻`, and let `α`, `β` be
continuous. Suppose that, on the ball `B_R` about `x₀`, for some `r ≥ 1`:

* `|⟪ω, F⟫ / 2 - (r / 8) (1 - |α|² + |β|²)| ≤ P`,
* `|α|² + |β|² ≤ 1 + C / r` and `r |β|² ≤ B`,
* `|F⁻| ≤ (r / (4 √2)) (1 + C₁ / √r) max (1 - |α|²) 0 + K₀`,

with `C, C₁, K₀ ≥ 0`. Then the defect energy `E(ρ) = E_r(B_ρ)` satisfies

`E(σ) ≤ (σ / 2) (1 + C₁ / √r) E'(σ) + K σ⁴`

at every `σ ∈ (0, R)` where `E` is differentiable, with
`K = (2 ((1 + C₁) B / 4 + B / 8 + P + K₀ / √2) + C / 2 + 2 P) |B₁|`, which does not depend on `r`,
on the fields or on `x₀`. -/
theorem toReal_defectMeasure_closedBall_le_mul_deriv_add {F : V → V [⋀^Fin 2]→L[ℝ] ℝ}
    (hF : ContDiff ℝ 1 F) (hdF : ∀ x, extDeriv F x = 0) {α : V → G} {β : V → H}
    (hα : Continuous α) (hβ : Continuous β) {x₀ : V} {r R C B P C₁ K₀ : ℝ} (hr : 1 ≤ r)
    (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hK₀ : 0 ≤ K₀)
    (hcurv : ∀ x ∈ closedBall x₀ R, |⟪J.kahlerForm, (alternatingFormEquiv V 2).symm (F x)⟫ / 2 -
      r / 8 * (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2)| ≤ P)
    (hχ : ∀ x ∈ closedBall x₀ R, ‖α x‖ ^ 2 + ‖β x‖ ^ 2 ≤ 1 + C / r)
    (hβB : ∀ x ∈ closedBall x₀ R, r * ‖β x‖ ^ 2 ≤ B)
    (hasd : ∀ x ∈ closedBall x₀ R, ‖(2⁻¹ : ℝ) • ((alternatingFormEquiv V 2).symm (F x) -
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (F x)))‖ ≤
      r / (4 * √2) * (1 + C₁ / √r) * max (1 - ‖α x‖ ^ 2) 0 + K₀)
    {σ : ℝ} (hσ : 0 < σ) (hσR : σ < R)
    (hd : DifferentiableAt ℝ (fun ρ ↦ (defectMeasure volume r α β (closedBall x₀ ρ)).toReal) σ) :
    (defectMeasure volume r α β (closedBall x₀ σ)).toReal ≤
      σ / 2 * (1 + C₁ / √r) *
          deriv (fun ρ ↦ (defectMeasure volume r α β (closedBall x₀ ρ)).toReal) σ +
        (2 * ((1 + C₁) * B / 4 + B / 8 + P + K₀ / √2) + C / 2 + 2 * P) *
          volume.real (ball (0 : V) 1) * σ ^ 4 := by
  set d : V → ℝ := fun x ↦ r / 4 * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2|
  set E := fun ρ ↦ (defectMeasure volume r α β (closedBall x₀ ρ)).toReal with hE_def
  set ε := C₁ / √r
  set K₁ := (1 + C₁) * B / 4 + B / 8 + P + K₀ / √2
  set c := C / 2 + 2 * P with hc_def
  set v := volume.real (ball (0 : V) 1)
  have hr0 : 0 < r := by linarith
  have hεC : ε ≤ C₁ := div_le_self hC₁ (Real.one_le_sqrt.2 hr)
  have hx₀ : x₀ ∈ closedBall x₀ R := mem_closedBall_self (hσ.trans hσR).le
  have hB : 0 ≤ B := (by positivity : 0 ≤ r * ‖β x₀‖ ^ 2).trans (hβB x₀ hx₀)
  have hP : 0 ≤ P := (abs_nonneg _).trans (hcurv x₀ hx₀)
  have hdc : Continuous d := by fun_prop
  have hd0 (x : V) : 0 ≤ d x := by positivity
  have hE (ρ : ℝ) : E ρ = ∫ x in closedBall x₀ ρ, d x := by
    simp only [hE_def, defectMeasure_closedBall_eq_ofReal hα hβ hr0.le]
    exact ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_closedBall fun x _ ↦ hd0 x)
  have hvol (ρ : ℝ) (hρ : 0 ≤ ρ) : volume.real (closedBall x₀ ρ) = ρ ^ 4 * v := by
    rw [Measure.addHaar_real_closedBall _ _ hρ, (Fact.out : finrank ℝ V = 4)]
  -- The curvature equation and the bound on `|χ|²` bound `⟪ω, F⟫` below by `d - c`, and the
  -- anti-self-dual bound and `r |β|² ≤ B` bound the largest Hermitian value by `(1 + ε) d + K₁`.
  have hf (x : V) (hx : x ∈ closedBall x₀ R) :
      d x - c ≤ ⟪J.kahlerForm, (alternatingFormEquiv V 2).symm (F x)⟫ :=
    mul_abs_sub_le_of_abs_sub_le hr0 (by positivity) hC (hcurv x hx) (hχ x hx)
  have hg (x : V) (hx : x ∈ closedBall x₀ R) :
      ⟪J.kahlerForm, (alternatingFormEquiv V 2).symm (F x)⟫ / 2 +
        ‖(2⁻¹ : ℝ) • ((alternatingFormEquiv V 2).symm (F x) -
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (F x)))‖ / √2 ≤ (1 + ε) * d x + K₁ :=
    div_two_add_div_sqrt_two_le hr0 (by positivity) (by positivity) hεC (hcurv x hx) (hβB x hx)
      (hasd x hx)
  have hK₁ : 0 ≤ K₁ := by positivity
  -- `G(ρ) = ∫_{B_ρ} ((1 + ε) d + K₁) = (1 + ε) E(ρ) + K₁ ρ⁴ |B₁|` near `σ`.
  have hint (ρ : ℝ) : IntegrableOn d (closedBall x₀ ρ) :=
    hdc.continuousOn.integrableOn_compact (isCompact_closedBall x₀ ρ)
  have hconst (ρ a : ℝ) : IntegrableOn (fun _ : V ↦ a) (closedBall x₀ ρ) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hderiv := hasDerivAt_setIntegral_closedBall_mul_add hdc (a := 1 + ε) (K₁ := K₁) hσ
    (e := deriv E σ) (by rw [← funext hE]; exact hd.hasDerivAt)
  have key := setIntegral_closedBall_le_mul_of_hasDerivWithinAt h₀ h₂ hkl he hF hdF
    (f := fun x ↦ d x - c) (g := fun x ↦ (1 + ε) * d x + K₁) hσ hσR (by positivity : 0 ≤ c)
    ((hint R).sub (hconst R c)) ((hint R).const_mul _ |>.add (hconst R K₁))
    hf (fun x _ ↦ by linarith [hd0 x]) hg
    (fun x _ ↦ add_nonneg (mul_nonneg (by positivity) (hd0 x)) hK₁) hderiv.hasDerivWithinAt
  rw [integral_sub (hint σ) (hconst σ c), setIntegral_const, hvol σ hσ.le, ← hE,
    smul_eq_mul] at key
  have hσ4 : σ / 2 * ((1 + ε) * deriv E σ + K₁ * (4 * σ ^ 3 * v)) =
      σ / 2 * (1 + ε) * deriv E σ + 2 * K₁ * v * σ ^ 4 := by ring
  rw [hσ4, hc_def] at key
  linarith

include h₀ h₂ hkl he in
/-- **Taubes's monotonicity inequality for the defect energy, almost everywhere.** Under the
hypotheses of `TauCeti.SeibergWitten.toReal_defectMeasure_closedBall_le_mul_deriv_add`, the
defect energy `E(ρ) = E_r(B_ρ)` is nondecreasing, so differentiable at almost every radius, and

`E(σ) ≤ (σ / 2) (1 + C₁ / √r) E'(σ) + K σ⁴`

for almost every `σ ∈ (0, R)`. -/
theorem ae_toReal_defectMeasure_closedBall_le_mul_deriv_add {F : V → V [⋀^Fin 2]→L[ℝ] ℝ}
    (hF : ContDiff ℝ 1 F) (hdF : ∀ x, extDeriv F x = 0) {α : V → G} {β : V → H}
    (hα : Continuous α) (hβ : Continuous β) {x₀ : V} {r R C B P C₁ K₀ : ℝ} (hr : 1 ≤ r)
    (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hK₀ : 0 ≤ K₀)
    (hcurv : ∀ x ∈ closedBall x₀ R, |⟪J.kahlerForm, (alternatingFormEquiv V 2).symm (F x)⟫ / 2 -
      r / 8 * (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2)| ≤ P)
    (hχ : ∀ x ∈ closedBall x₀ R, ‖α x‖ ^ 2 + ‖β x‖ ^ 2 ≤ 1 + C / r)
    (hβB : ∀ x ∈ closedBall x₀ R, r * ‖β x‖ ^ 2 ≤ B)
    (hasd : ∀ x ∈ closedBall x₀ R, ‖(2⁻¹ : ℝ) • ((alternatingFormEquiv V 2).symm (F x) -
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (F x)))‖ ≤
      r / (4 * √2) * (1 + C₁ / √r) * max (1 - ‖α x‖ ^ 2) 0 + K₀) :
    ∀ᵐ σ, σ ∈ Set.Ioo 0 R →
      (defectMeasure volume r α β (closedBall x₀ σ)).toReal ≤
        σ / 2 * (1 + C₁ / √r) *
            deriv (fun ρ ↦ (defectMeasure volume r α β (closedBall x₀ ρ)).toReal) σ +
          (2 * ((1 + C₁) * B / 4 + B / 8 + P + K₀ / √2) + C / 2 + 2 * P) *
            volume.real (ball (0 : V) 1) * σ ^ 4 := by
  have hmono : Monotone fun ρ ↦ (defectMeasure volume r α β (closedBall x₀ ρ)).toReal :=
    fun ρ ρ' h ↦ ENNReal.toReal_mono
      (by rw [defectMeasure_closedBall_eq_ofReal hα hβ (by linarith)]; exact ENNReal.ofReal_ne_top)
      (measure_mono (closedBall_subset_closedBall h))
  filter_upwards [hmono.ae_differentiableAt] with σ hσd hσ
  exact toReal_defectMeasure_closedBall_le_mul_deriv_add h₀ h₂ hkl he hF hdF hα hβ hr hC hC₁ hK₀
    hcurv hχ hβB hasd hσ.1 hσ.2 hσd

end TauCeti.SeibergWitten
