/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.ZeroOrderShift.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.Analysis.PDE.DirichletProblem.WholeSpace
import TauCeti.Analysis.PDE.Regularity.SmallMeanOscillation
import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.ZeroOrderShift.W1p
import TauCeti.Analysis.SpecificLimits.Absorption
import TauCeti.MeasureTheory.Function.Lp.Exhaustion

/-!
# Interior `W^{1,p}` estimates below `p = 2` for coefficients of vanishing mean oscillation

Let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants
`0 < λ ≤ Λ`, neither symmetric nor continuous in general, whose VMO modulus at a scale `r₀` is at
most a threshold `δ`. Let `u ∈ H¹(Ω)` be a local weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` in `Ω`,

let `B(x₀, R) ⊆ Ω` with `R ≤ r₀`, and let `f` and `G` be square integrable on `B(x₀, R)`. This
file proves the interior estimate for `1 < p ≤ 2`,

`‖∇u‖_{Lᵖ(B(x₀, R/2))} ≤ C (‖G‖_{Lᵖ(B(x₀, R))} + R ‖f‖_{Lᵖ(B(x₀, R))} +
  R⁻¹ ‖u - m‖_{Lᵖ(B(x₀, R))})`

for every constant `m`, with `C` and `δ` depending only on `n`, `p`, `λ` and `Λ`
(`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_le_two`). For coefficients of
vanishing mean oscillation the threshold is reached below some radius `r₀`
(`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_memVMO_of_le_two`). Every norm in the estimate is
an `Lᵖ` norm: although `∇u ∈ L²` makes `∇u ∈ Lᵖ(B(x₀, R/2))` automatic for `p ≤ 2`, the constant
does not see the `L²` norms. Together with the estimate for `2 < p < ∞`
(`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_scalar_forcing_of_setAverage_le`, with the
regularity theorem `TauCeti.PDE.exists_memLp_gradient_ball_of_scalar_forcing_of_vmoModulus_le`),
interior `W^{1,p}` estimates for coefficients of vanishing mean oscillation are available for every
`1 < p < ∞`, as in Di Fazio and in Auscher and Qafsaoui.

## The argument

The estimate is obtained by localizing Krylov's whole-space estimate with a zero-order shift,
`TauCeti.PDE.exists_memLp_and_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_vmoModulus_le`,
which holds for every `1 < p < ∞` and data in `L² ∩ Lᵖ`.

* **The scalar datum.** On `B(x₀, R)` the datum `f` is `-div H` for a field `H` with
  `‖H‖_{Lᵖ(B(x₀, R))} ≤ 2 (n + 1) R ‖f‖_{Lᵖ(B(x₀, R))}`
  (`TauCeti.PDE.exists_field_forall_energyFormH1_restrictL_eq`), so it suffices to treat the
  equation `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G`.
* **The cutoff.** For radii `R/2 ≤ s < t ≤ R`, let `ζ` be a smooth cutoff equal to one on
  `B(x₀, s)`, supported in `B(x₀, t)`, with `‖∇ζ‖ ≤ c / (t - s)`. Extended by zero, `v = ζ (u - m)`
  lies in `H¹(ℝ^{n+1})` and solves the shifted equation `-∂ᵢ(aⁱʲ ∂ⱼv) + κ v = f' - div G'` on the
  whole space, with `G' = ζ G + (u - m) a ∇ζ` and `f' = ⟪G, ∇ζ⟫ - ⟪∇ζ, a ∇u⟫ + κ v`
  (`TauCeti.PDE.energyFormH1_extendByZero_cutoff_eq`). The data are supported in `B(x₀, t)` and
  square integrable there, so they lie in `L² ∩ Lᵖ` because `p ≤ 2`; this is where the restriction
  on `p` enters.
* **The shift.** Krylov's estimate bounds `‖∇v‖_{Lᵖ}` by `‖G'‖_{Lᵖ} + κ^{-1/2} ‖f'‖_{Lᵖ}`. With
  `κ^{1/2} = M / (t - s)` for a large constant `M`, the term `⟪∇ζ, a ∇u⟫` of `f'` contributes only
  `Λ c / M` times `‖∇u‖_{Lᵖ(B(x₀, t))}`, and the term `κ v` contributes `M / (t - s)` times
  `‖u - m‖_{Lᵖ(B(x₀, t))}`. The shift is admissible, `κ ≥ 16 / r₀²`, because
  `t - s ≤ R / 2 ≤ r₀ / 2`.
* **Absorption.** On `B(x₀, s)` the gradient of `v` is `∇u`, so
  `‖∇u‖_{Lᵖ(B(x₀, s))} ≤ ½ ‖∇u‖_{Lᵖ(B(x₀, t))} + A / (t - s) + B` for `M` large, with `A` a multiple
  of `‖u - m‖_{Lᵖ(B(x₀, R))}` and `B` one of `‖G‖_{Lᵖ(B(x₀, R))}`. The absorption lemma
  `TauCeti.exists_le_mul_mul_rpow_add_of_le_mul_add` removes the first term.

## References

* G. Di Fazio, *Lᵖ estimates for divergence form elliptic equations with discontinuous
  coefficients*, Boll. Un. Mat. Ital. A (7) **10** (1996), 409–420.
* P. Auscher, M. Qafsaoui, *Observations on `W^{1,p}` estimates for divergence elliptic equations
  with VMO coefficients*, Boll. Un. Mat. Ital. B (8) **5** (2002), 487–509.
* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, Theorem 2.8.
* M. Giaquinta, *Multiple Integrals in the Calculus of Variations and Nonlinear Elliptic
  Systems*, Chapter V, Lemma 3.1.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Matrix
open scoped ENNReal NNReal ContDiff Distributions Gradient InnerProductSpace Topology

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### Real-number bookkeeping -/

/-- An estimate `X ≤ K (A + α B + β (γ A + α D + κ B))` between finite extended reals, with
nonnegative real coefficients, holds for the real parts. -/
private theorem toReal_le_of_le_ofReal_mul {X A B D : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hD : D ≠ ⊤) {K α β γ κ : ℝ} (hK : 0 ≤ K) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hκ : 0 ≤ κ)
    (h : X ≤ ENNReal.ofReal K * (A + ENNReal.ofReal α * B + ENNReal.ofReal β *
      (ENNReal.ofReal γ * A + ENNReal.ofReal α * D + ENNReal.ofReal κ * B))) :
    X.toReal ≤
      K * (A.toReal + α * B.toReal + β * (γ * A.toReal + α * D.toReal + κ * B.toReal)) := by
  lift A to ℝ≥0 using hA
  lift B to ℝ≥0 using hB
  lift D to ℝ≥0 using hD
  lift K to ℝ≥0 using hK
  lift α to ℝ≥0 using hα
  lift β to ℝ≥0 using hβ
  lift γ to ℝ≥0 using hγ
  lift κ to ℝ≥0 using hκ
  simp only [ENNReal.ofReal_coe_nnreal] at h
  have h' : X ≤ ((K * (A + α * B + β * (γ * A + α * D + κ * B)) : ℝ≥0) : ℝ≥0∞) := by
    push_cast
    exact h
  have := ENNReal.toReal_le_coe_of_le_coe h'
  push_cast at this
  simpa only [ENNReal.coe_toReal] using this

/-- **The step inequality in real numbers.** With the cutoff gradient bounded by `c / (t - s)`
and the shift `κ = M² / (t - s)²`, the estimate of one step,
`F s ≤ C (G + Λ c/(t - s) U + (t - s)/M (c/(t - s) G + Λ c/(t - s) F t + κ U))`, has the form of
the absorption lemma once `C Λ c / M ≤ 1/2` and `1 ≤ M`. -/
private theorem le_half_mul_add_of_le {C Λ c M d Fs Ft Gt Ut G U : ℝ} (hC : 0 ≤ C) (hΛ : 0 ≤ Λ)
    (hc : 0 ≤ c) (hM1 : 1 ≤ M) (hCM : 2 * (C * Λ * c) ≤ M) (hd : 0 < d) (hFt : 0 ≤ Ft)
    (hGt0 : 0 ≤ Gt) (hGt : Gt ≤ G) (hUt : Ut ≤ U)
    (h : Fs ≤ C * (Gt + Λ * (c / d) * Ut + (M / d)⁻¹ *
      (c / d * Gt + Λ * (c / d) * Ft + M ^ 2 / d ^ 2 * Ut))) :
    Fs ≤ 1 / 2 * Ft + C * (Λ * c + M) * U * d ^ (-(1 : ℝ)) + C * (1 + c) * G := by
  have hM0 : 0 < M := by linarith
  have e : C * (Gt + Λ * (c / d) * Ut + (M / d)⁻¹ *
      (c / d * Gt + Λ * (c / d) * Ft + M ^ 2 / d ^ 2 * Ut)) =
      C * (1 + c / M) * Gt + C * (Λ * c + M) * Ut * d⁻¹ + C * Λ * c / M * Ft := by
    field_simp
    ring
  have h1 : C * Λ * c / M * Ft ≤ 1 / 2 * Ft := by
    refine mul_le_mul_of_nonneg_right ?_ hFt
    rw [div_le_iff₀ hM0]
    linarith
  have h2 : C * (1 + c / M) * Gt ≤ C * (1 + c) * G := by
    gcongr
    exact div_le_self hc hM1
  have h3 : C * (Λ * c + M) * Ut * d⁻¹ ≤ C * (Λ * c + M) * U * d⁻¹ := by
    gcongr
  rw [Real.rpow_neg_one]
  linarith

/-- The conclusion `X ≤ C₀ (A U (R/2)⁻¹ + B G)` of the absorption lemma, for the real parts of
finite extended reals, gives `X ≤ C₀ (2 A + B) (G + R⁻¹ U)`. -/
private theorem le_ofReal_mul_add_of_toReal_le {X Gn Un : ℝ≥0∞} (hX : X ≠ ⊤) (hG : Gn ≠ ⊤)
    (hU : Un ≠ ⊤) {C₀ A B R : ℝ} (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 < R)
    (h : X.toReal ≤ C₀ * (A * Un.toReal * (R / 2)⁻¹ + B * Gn.toReal)) :
    X ≤ ENNReal.ofReal (C₀ * (2 * A + B)) * (Gn + ENNReal.ofReal R⁻¹ * Un) := by
  have hG0 : 0 ≤ Gn.toReal := ENNReal.toReal_nonneg
  have hreal : X.toReal ≤ C₀ * (2 * A + B) * (Gn.toReal + R⁻¹ * Un.toReal) := by
    calc X.toReal ≤ C₀ * (A * Un.toReal * (R / 2)⁻¹ + B * Gn.toReal) := h
      _ = C₀ * (2 * A * (R⁻¹ * Un.toReal) + B * Gn.toReal) := by field_simp
      _ ≤ C₀ * ((2 * A + B) * (R⁻¹ * Un.toReal) + (2 * A + B) * Gn.toReal) := by
          gcongr <;> linarith
      _ = C₀ * (2 * A + B) * (Gn.toReal + R⁻¹ * Un.toReal) := by ring
  rw [← ENNReal.ofReal_toReal hX, ← ENNReal.ofReal_toReal hG, ← ENNReal.ofReal_toReal hU,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hG0 (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

/-! ### `Lᵖ` bookkeeping -/

/-- A function vanishing off `V` has the same `Lᵖ` norm as its indicator of `V`. -/
private theorem eLpNorm_eq_eLpNorm_indicator_of_forall_notMem {α F : Type*}
    [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α} {g : α → F} {V : Set α}
    (h : ∀ x ∉ V, g x = 0) (q : ℝ≥0∞) :
    eLpNorm g q μ = eLpNorm (V.indicator g) q μ := by
  rw [Set.indicator_eq_self.2 (Function.support_subset_iff'.2 h)]

/-- On a ball `B ⊆ Ω`, the value `u - m` and the gradient `∇u` of `u ∈ H¹(Ω)` lie in `Lᵖ(B)` for
every `p ≤ 2`. -/
private theorem memLp_value_sub_const_and_gradient_ball {Ω : Opens E} (u : W1p volume Ω 2)
    {x₀ : E} {R : ℝ} (hball : ball x₀ R ⊆ Ω) (m : ℝ) {p : ℝ≥0∞} (hp2 : p ≤ 2) :
    MemLp (fun x => W1p.value u x - m) p (volume.restrict (ball x₀ R)) ∧
      MemLp (W1p.gradient u : E → E) p (volume.restrict (ball x₀ R)) := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hres := Measure.restrict_mono hball (le_refl (volume : Measure E))
  exact ⟨(((Lp.memLp (W1p.value u)).mono_measure hres).sub (memLp_const m)).mono_exponent hp2,
    ((Lp.memLp (W1p.gradient u)).mono_measure hres).mono_exponent hp2⟩

/-- If `‖H‖_{Lᵖ} ≤ 2 (n + 1) R ‖f‖_{Lᵖ}`, then the field `H` of a scalar datum `f` is absorbed into
the constant: `C (‖G + H‖ + R⁻¹ U) ≤ 2 (n + 1) C (‖G‖ + R ‖f‖ + R⁻¹ U)`. -/
private theorem mul_eLpNorm_add_le_of_eLpNorm_le {μ : Measure E} {p : ℝ≥0∞} (hp1 : 1 ≤ p) {R : ℝ}
    (C₁ : ℝ≥0) {G H : E → E} {f : E → ℝ} {U : ℝ≥0∞}
    (hH : eLpNorm H p μ ≤ ENNReal.ofReal (4 * (n + 1) * (R / 2)) * eLpNorm f p μ) :
    (C₁ : ℝ≥0∞) * (eLpNorm (fun x => G x + H x) p μ + ENNReal.ofReal R⁻¹ * U) ≤
      ((C₁ * (2 * (n + 1)) : ℝ≥0) : ℝ≥0∞) *
        (eLpNorm G p μ + ENNReal.ofReal R * eLpNorm f p μ + ENNReal.ofReal R⁻¹ * U) := by
  set c : ℝ≥0∞ := ((2 * (n + 1) : ℝ≥0) : ℝ≥0∞)
  have hc1 : 1 ≤ c := by
    simp only [c, ENNReal.one_le_coe_iff]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) le_add_self
  have hcR : ENNReal.ofReal (4 * (n + 1) * (R / 2)) = c * ENNReal.ofReal R := by
    rw [show 4 * ((n : ℝ) + 1) * (R / 2) = ((2 * (n + 1) : ℝ≥0) : ℝ) * R by push_cast; ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
  calc (C₁ : ℝ≥0∞) * (eLpNorm (fun x => G x + H x) p μ + ENNReal.ofReal R⁻¹ * U)
      ≤ C₁ * (c * eLpNorm G p μ + c * (ENNReal.ofReal R * eLpNorm f p μ) +
          c * (ENNReal.ofReal R⁻¹ * U)) := by
        refine mul_le_mul_right (add_le_add ?_ (le_mul_of_one_le_left' hc1)) _
        refine (eLpNorm_add_le (f := G) (g := H) hp1).trans ?_
        rw [← mul_assoc, ← hcR]
        exact add_le_add (le_mul_of_one_le_left' hc1) hH
    _ = ((C₁ * (2 * (n + 1)) : ℝ≥0) : ℝ≥0∞) *
          (eLpNorm G p μ + ENNReal.ofReal R * eLpNorm f p μ + ENNReal.ofReal R⁻¹ * U) := by
        rw [ENNReal.coe_mul]
        ring

/-! ### The localized estimate -/

section Cutoff

variable {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {Lam : ℝ}
  {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  {ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}

/-- **The shifted equation of a cutoff solution.** Let `u ∈ H¹(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G`
weakly in `Ω`, with `G` square integrable on an open set `U ⊆ Ω` of finite measure, let `ζ` be a
smooth cutoff with compact support in `U`, and let `v ∈ H¹(ℝ^{n+1})` have weak gradient
`ζ ∇u + (u - m) ∇ζ`. If the data `G' = ζ G + (u - m) a ∇ζ` and `⟪G, ∇ζ⟫ - ⟪∇ζ, a ∇u⟫` are square
integrable, then for every `κ` the function `v` solves `-∂ᵢ(aⁱʲ ∂ⱼv) + κ v = f' - div G'` on the
whole space, with `f' = ⟪G, ∇ζ⟫ - ⟪∇ζ, a ∇u⟫ + κ v`. -/
private theorem energyFormH1_shift_cutoff_eq (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) (hLam : 0 ≤ Lam) (u : W1p volume Ω 2)
    {U : Opens E} (hUΩ : U ≤ Ω) [IsFiniteMeasure (volume.restrict (U : Set E))]
    (hG : MemLp G 2 (volume.restrict (U : Set E)))
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ)
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ U) (m : ℝ)
    {v : W1p volume (⊤ : Opens E) 2}
    (hv2 : ∀ᵐ x, W1p.gradient v x = ζ x • W1p.gradient u x + (W1p.value u x - m) • ∇ ζ x)
    (hG' : MemLp (fun x => ζ x • G x +
      (W1p.value u x - m) • toEuclideanCLM (𝕜 := ℝ) (a x) (∇ ζ x)) 2 volume)
    (hf : MemLp (fun x => ⟪G x, ∇ ζ x⟫_ℝ -
      matrixBilinearForm (a x) (∇ ζ x) (W1p.gradient u x)) 2 volume)
    (κ : ℝ) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    energyFormH1 a 0 (fun _ => κ) v (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
      ∫ x, (⟪G x, ∇ ζ x⟫_ℝ - matrixBilinearForm (a x) (∇ ζ x) (W1p.gradient u x) +
          κ * W1p.value v x) * φ x ∂volume +
        ∫ x, ⟪ζ x • G x + (W1p.value u x - m) • toEuclideanCLM (𝕜 := ℝ) (a x) (∇ ζ x),
          ∇ (φ : E → ℝ) x⟫_ℝ ∂volume := by
  have hoff : ∀ x ∉ (U : Set E), ζ x = 0 ∧ ∇ ζ x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport fun h => hx (hζU h),
      gradient_of_notMem_tsupport fun h => hx (hζU h)⟩
  -- The gradient of `v` vanishes off `U`, so `v` is the extension by zero of `ζ (u - m)`.
  have hw : ∀ᵐ x, W1p.gradient v x = (U : Set E).indicator
      (fun y => ζ y • W1p.gradient u y + (W1p.value u y - m) • ∇ ζ y) x := hv2.mono fun x hx => by
    by_cases hxU : x ∈ (U : Set E)
    · rw [hx, indicator_of_mem hxU]
    · rw [hx, indicator_of_notMem hxU, (hoff x hxU).1, (hoff x hxU).2, zero_smul, smul_zero,
        add_zero]
  have heq := energyFormH1_extendByZero_cutoff_eq ha hbd hUΩ hG hu hζ hζc hζU m hw φ
  rw [show (0 : E → ℝ) = fun _ => 0 from rfl] at heq
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    simp [(hoff x hx).1, (hoff x hx).2]] at heq
  have h0 := energyFormH1_ofTestFunctionₗ_eq_integral a 0 v φ
  simp only [zero_mul, add_zero] at h0
  -- The integrands are integrable: `φ` and `∇φ` are bounded with compact support.
  obtain ⟨P, -, -, hgφP⟩ :=
    (φ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le φ.hasCompactSupport
  have hφ2 : MemLp (φ : E → ℝ) 2 volume :=
    φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hgv := W1p.memLp_gradient v
  have iA : Integrable (fun x => matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
      (W1p.gradient v x)) volume :=
    MemLp.integrable_of_norm_le_mul_of_isCompact hgv one_le_two φ.hasCompactSupport
      (aestronglyMeasurable_matrixBilinearForm_apply
        (continuous_matrixBilinearForm.comp_aestronglyMeasurable ha)
        (ContDiff.continuous_gradient φ.contDiff (by simp)).aestronglyMeasurable
        hgv.aestronglyMeasurable) (M := Lam * P)
      (fun x _ => ((matrixBilinearForm (a x)).le_opNorm₂ _ _).trans (by
        gcongr
        · exact hbd x
        · exact hgφP x))
      (fun x hx => by simp [gradient_of_notMem_tsupport hx])
  have iB : Integrable (fun x => κ * W1p.value v x * φ x) volume :=
    ((W1p.memLp_value v).const_mul κ).integrable_mul hφ2
  have iC : Integrable (fun x => (⟪G x, ∇ ζ x⟫_ℝ -
      matrixBilinearForm (a x) (∇ ζ x) (W1p.gradient u x)) * φ x) volume :=
    hf.integrable_mul hφ2
  have e2 : ∫ x, (⟪G x, ∇ ζ x⟫_ℝ - matrixBilinearForm (a x) (∇ ζ x) (W1p.gradient u x) +
      κ * W1p.value v x) * φ x =
      (∫ x, (⟪G x, ∇ ζ x⟫_ℝ - matrixBilinearForm (a x) (∇ ζ x) (W1p.gradient u x)) * φ x) +
        ∫ x, κ * W1p.value v x * φ x := by
    rw [← integral_add iC iB]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [energyFormH1_ofTestFunctionₗ_eq_integral, integral_add iA iB, ← h0, heq,
    integral_add (integrable_inner_gradient_testFunction hG' φ) iC, e2]
  ring

/-- The data of the equation of a cutoff `ζ (u - m)` supported in a ball `V ⊆ Ω` are bounded in
every `L^q`, `1 ≤ q`, by the norms of `G`, `u - m` and `∇u` on `V`: for `|ζ| ≤ 1` and
`‖∇ζ‖ ≤ L`, `‖ζ G + (u - m) a ∇ζ‖_{L^q} ≤ ‖G‖_{L^q(V)} + Λ L ‖u - m‖_{L^q(V)}` and
`‖⟪G, ∇ζ⟫ - ⟪∇ζ, a ∇u⟫‖_{L^q} ≤ L ‖G‖_{L^q(V)} + Λ L ‖∇u‖_{L^q(V)}`. -/
private theorem eLpNorm_cutoffData_le (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) {V : Set E} (hV : MeasurableSet V)
    (hΩ : V ⊆ Ω) (u : W1p volume Ω 2) (hG : AEStronglyMeasurable G (volume.restrict V)) (m : ℝ)
    (hζ : ContDiff ℝ ∞ ζ) (hζ1 : ∀ x, |ζ x| ≤ 1) (hζV : tsupport ζ ⊆ V) {L : ℝ}
    (hL : ∀ x, ‖∇ ζ x‖ ≤ L) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    eLpNorm (fun x => ζ x • G x + (W1p.value u x - m) • toEuclideanCLM (𝕜 := ℝ) (a x) (∇ ζ x)) q
        volume ≤ eLpNorm G q (volume.restrict V) +
        ENNReal.ofReal (Lam * L) * eLpNorm (fun x => W1p.value u x - m) q (volume.restrict V) ∧
      eLpNorm (fun x => ⟪G x, ∇ ζ x⟫_ℝ - matrixBilinearForm (a x) (∇ ζ x) (W1p.gradient u x)) q
        volume ≤ ENNReal.ofReal L * eLpNorm G q (volume.restrict V) +
        ENNReal.ofReal (Lam * L) * eLpNorm (W1p.gradient u : E → E) q (volume.restrict V) := by
  have hres : volume.restrict V ≤ volume.restrict (Ω : Set E) := Measure.restrict_mono hΩ le_rfl
  have hgζ : Continuous (∇ ζ) := ContDiff.continuous_gradient hζ (by simp)
  have hζ0 : ∀ x ∉ V, ζ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hζV h)
  have hgζ0 : ∀ x ∉ V, ∇ ζ x = 0 := fun x hx => gradient_of_notMem_tsupport fun h => hx (hζV h)
  -- Both data vanish off `V`, so they are their own indicators of `V`.
  constructor
  · refine (eLpNorm_eq_eLpNorm_indicator_of_forall_notMem (V := V) (fun x hx => ?_) q).trans_le
      (eLpNorm_indicator_smul_add_smul_toEuclideanCLM_le ha hbd hV hζ.continuous hζ1 hgζ hL hG
        (((Lp.aestronglyMeasurable (W1p.value u)).mono_measure hres).sub
          aestronglyMeasurable_const))
    simp only [hζ0 x hx, hgζ0 x hx, zero_smul, map_zero, smul_zero, add_zero]
  · refine (eLpNorm_eq_eLpNorm_indicator_of_forall_notMem (V := V) (fun x hx => ?_) q).trans_le
      (eLpNorm_indicator_inner_sub_matrixBilinearForm_le ha hbd hV hgζ hL hG
        ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure hres))
    simp only [hgζ0 x hx, inner_zero_right, map_zero, zero_apply, sub_zero]

/-- A function `v` with value `ζ (u - m)`, for a cutoff `|ζ| ≤ 1` supported in `V ⊆ Ω`, is bounded
in `Lᵖ` by `u - m` on `V`. -/
private theorem eLpNorm_value_le_of_cutoff {V : Set E} (hV : MeasurableSet V) (hΩ : V ⊆ Ω)
    (u : W1p volume Ω 2) (m : ℝ) (hζ : Continuous ζ) (hζ1 : ∀ x, |ζ x| ≤ 1)
    (hζV : tsupport ζ ⊆ V) {v : W1p volume (⊤ : Opens E) 2}
    (hv1 : ∀ᵐ x, W1p.value v x = ζ x * (W1p.value u x - m)) (p : ℝ≥0∞) :
    eLpNorm (W1p.value v : E → ℝ) p volume ≤
      eLpNorm (fun x => W1p.value u x - m) p (volume.restrict V) := by
  rw [eLpNorm_congr_ae hv1]
  refine (eLpNorm_eq_eLpNorm_indicator_of_forall_notMem (V := V) (fun x hx => ?_) p).trans_le ?_
  · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hζV h), zero_mul]
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hV.nullMeasurableSet]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 1) (f := fun x => ζ x * (W1p.value u x - m))
    (hζ.aestronglyMeasurable.mul (((Lp.aestronglyMeasurable (W1p.value u)).mono_measure
      (Measure.restrict_mono hΩ le_rfl)).sub aestronglyMeasurable_const))
    (ae_of_all _ fun x => ?_) p).trans (by rw [ENNReal.ofReal_one, one_mul])
  rw [norm_mul, one_mul, Real.norm_eq_abs (ζ x)]
  exact mul_le_of_le_one_left (norm_nonneg _) (hζ1 x)

/-- **One step of the interior estimate.** Let `1 ≤ p ≤ 2`, let `u ∈ H¹(Ω)` solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, with `G` square integrable on `B(x₀, t) ⊆ Ω`, and let `ζ`
be a smooth cutoff with values in `[0, 1]`, equal to one on `B(x₀, s)`, supported in `B(x₀, t)`,
with `‖∇ζ‖ ≤ L`. Suppose that the whole-space estimate
`‖∇w‖_{Lᵖ} ≤ C (‖G'‖_{Lᵖ} + κ^{-1/2} ‖f'‖_{Lᵖ})` holds for the solutions `w ∈ H¹` of the shifted
equation with data `f', G' ∈ L² ∩ Lᵖ`. Applied to `w = ζ (u - m)`, it bounds `‖∇u‖_{Lᵖ(B(x₀, s))}`
by the norms of `G`, `u - m` and `∇u` on `B(x₀, t)`. -/
private theorem eLpNorm_gradient_ball_le_of_cutoff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2)
    (ha : AEStronglyMeasurable a volume) (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam)
    (hLam : 0 ≤ Lam) {C : ℝ≥0} {κ : ℝ} (hκ : 0 ≤ κ)
    (hest : ∀ (w : W1p volume (⊤ : Opens E) 2) (G' : E → E) (f' : E → ℝ),
      MemLp G' 2 volume → MemLp f' 2 volume → MemLp G' p volume → MemLp f' p volume →
      (∀ φ : 𝓓((⊤ : Opens E), ℝ),
        energyFormH1 a 0 (fun _ => κ) w (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
          ∫ x, f' x * φ x ∂volume + ∫ x, ⟪G' x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) →
      eLpNorm (W1p.gradient w : E → E) p volume ≤
        C * (eLpNorm G' p volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f' p volume))
    {x₀ : E} {s t : ℝ} (hΩ : ball x₀ t ⊆ Ω) (u : W1p volume Ω 2)
    (hG : MemLp G 2 (volume.restrict (ball x₀ t)))
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) (m : ℝ)
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (hζ01 : range ζ ⊆ Icc 0 1)
    (hζ1 : EqOn ζ 1 (closedBall x₀ s)) (hζt : tsupport ζ ⊆ ball x₀ t) {L : ℝ}
    (hL : ∀ x, ‖∇ ζ x‖ ≤ L) :
    eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ s)) ≤
      C * (eLpNorm G p (volume.restrict (ball x₀ t)) +
        ENNReal.ofReal (Lam * L) *
          eLpNorm (fun x => W1p.value u x - m) p (volume.restrict (ball x₀ t)) +
        ENNReal.ofReal (√κ)⁻¹ * (ENNReal.ofReal L * eLpNorm G p (volume.restrict (ball x₀ t)) +
          ENNReal.ofReal (Lam * L) * eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ t)) +
          ENNReal.ofReal κ *
            eLpNorm (fun x => W1p.value u x - m) p (volume.restrict (ball x₀ t)))) := by
  set V := ball x₀ t
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hζabs : ∀ x, |ζ x| ≤ 1 := fun x =>
    abs_le.2 ⟨by linarith [(hζ01 ⟨x, rfl⟩).1], (hζ01 ⟨x, rfl⟩).2⟩
  obtain ⟨hu2, hgu2⟩ := memLp_value_sub_const_and_gradient_ball u hΩ m le_rfl
  -- The cutoff `v = ζ (u - m)` on the whole space, and the `L² ∩ Lᵖ` bounds for its data.
  obtain ⟨v, hv1, hv2⟩ :=
    W1p.exists_top_value_gradient_ae_eq_mul_sub_const (by simp) u hζ hζc (hζt.trans hΩ) m
  obtain ⟨hG'2, hf₁2⟩ := eLpNorm_cutoffData_le ha hbd measurableSet_ball hΩ u
    hG.aestronglyMeasurable m hζ hζabs hζt hL 2
  obtain ⟨hG'p, hf₁p⟩ := eLpNorm_cutoffData_le ha hbd measurableSet_ball hΩ u
    hG.aestronglyMeasurable m hζ hζabs hζt hL p
  have hfin : ∀ {F : Type _} [NormedAddCommGroup F] {g : E → F} {q : ℝ≥0∞} (k : ℝ), q ≤ 2 →
      MemLp g 2 (volume.restrict V) → ENNReal.ofReal k * eLpNorm g q (volume.restrict V) < ⊤ :=
    fun _ hq hg => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hg.mono_exponent hq).eLpNorm_lt_top
  have hvle := eLpNorm_value_le_of_cutoff measurableSet_ball hΩ u m hζ.continuous hζabs hζt hv1 p
  have hvp : MemLp (W1p.value v : E → ℝ) p volume :=
    memLp_iff.2 (hvle.trans_lt (hu2.mono_exponent hp2).eLpNorm_lt_top)
  have hf₁2' := memLp_iff.2 (hf₁2.trans_lt (ENNReal.add_lt_top.2 ⟨hfin _ le_rfl hG,
    hfin _ le_rfl hgu2⟩))
  have hG'2' := memLp_iff.2 (hG'2.trans_lt (ENNReal.add_lt_top.2 ⟨hG.eLpNorm_lt_top,
    hfin _ le_rfl hu2⟩))
  -- The whole-space estimate for `v`.
  have hw := hest v _ (fun x => ⟪G x, ∇ ζ x⟫_ℝ -
      matrixBilinearForm (a x) (∇ ζ x) (W1p.gradient u x) + κ * W1p.value v x) hG'2'
    (hf₁2'.add ((W1p.memLp_value v).const_mul κ))
    (memLp_iff.2 (hG'p.trans_lt (ENNReal.add_lt_top.2
      ⟨(hG.mono_exponent hp2).eLpNorm_lt_top, hfin _ hp2 hu2⟩)))
    ((memLp_iff.2 (hf₁p.trans_lt (ENNReal.add_lt_top.2 ⟨hfin _ hp2 hG, hfin _ hp2 hgu2⟩))).add
      (hvp.const_mul κ))
    (energyFormH1_shift_cutoff_eq ha hbd hLam u (U := ⟨V, isOpen_ball⟩) hΩ hG hu hζ hζc hζt m
      hv2 hG'2' hf₁2' κ)
  -- The scalar datum gains the zero-order term `κ v`.
  have hf'le := (eLpNorm_add_le (g := fun x => κ * W1p.value v x) (Fact.out : 1 ≤ p)).trans
    (add_le_add hf₁p ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := κ) (g := (W1p.value v : E → ℝ))
      (hvp.aestronglyMeasurable.const_mul κ) (ae_of_all _ fun x => by
        rw [norm_mul, Real.norm_eq_abs κ, abs_of_nonneg hκ]) p).trans (mul_le_mul_right hvle _)))
  -- On `B(x₀, s)` the cutoff is one, with vanishing gradient, so the gradient of `v` is `∇u`.
  have hζ1' : ∀ x ∈ ball x₀ s, ζ x = 1 ∧ ∇ ζ x = 0 := fun x hx => by
    have hev : ζ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := Filter.mem_of_superset
      (isOpen_ball.mem_nhds hx) fun y hy => hζ1 (ball_subset_closedBall hy)
    exact ⟨hev.eq_of_nhds, hev.gradient_eq.trans (gradient_fun_const _ _)⟩
  calc eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ s))
      ≤ eLpNorm (W1p.gradient v : E → E) p volume :=
        eLpNorm_gradient_le_of_ae_eq_cutoff u measurableSet_ball hv2 hζ1' p
    _ ≤ _ := hw
    _ ≤ _ := mul_le_mul_right (add_le_add hG'p (mul_le_mul_right hf'le _)) _

/-- **One step of the interior estimate, in absorbable form.** Let `1 ≤ p ≤ 2`, and suppose that
Krylov's whole-space estimate with constant `C` holds for every shift `κ ≥ 16 / r₀²`. For radii
`R/2 ≤ s < t ≤ R ≤ r₀`, a cutoff `ζ` between `B(x₀, s)` and `B(x₀, t)` with
`‖∇ζ‖ ≤ c / (t - s)`, and `M ≥ 2` with `2 C Λ c ≤ M`, the shift `κ = M² / (t - s)²` gives
`‖∇u‖_{Lᵖ(B(x₀, s))} ≤ ½ ‖∇u‖_{Lᵖ(B(x₀, t))} + C (Λ c + M) (t - s)⁻¹ ‖u - m‖_{Lᵖ(B(x₀, R))} +
C (1 + c) ‖G‖_{Lᵖ(B(x₀, R))}`. -/
private theorem toReal_eLpNorm_gradient_ball_le_half_add {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : p ≤ 2) (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) (hLam : 0 ≤ Lam) {C : ℝ≥0} {r₀ : ℝ}
    (hest : ∀ κ : ℝ, 16 / r₀ ^ 2 ≤ κ → ∀ (w : W1p volume (⊤ : Opens E) 2) (G' : E → E)
      (f' : E → ℝ), MemLp G' 2 volume → MemLp f' 2 volume → MemLp G' p volume →
      MemLp f' p volume →
      (∀ φ : 𝓓((⊤ : Opens E), ℝ),
        energyFormH1 a 0 (fun _ => κ) w (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
          ∫ x, f' x * φ x ∂volume + ∫ x, ⟪G' x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) →
      eLpNorm (W1p.gradient w : E → E) p volume ≤
        C * (eLpNorm G' p volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f' p volume))
    {c M : ℝ} (hc : 0 ≤ c) (hM2 : 2 ≤ M) (hCM : 2 * (C * Lam * c) ≤ M)
    {x₀ : E} {R : ℝ} (hRr : R ≤ r₀) (hball : ball x₀ R ⊆ Ω) (u : W1p volume Ω 2)
    (hG : MemLp G 2 (volume.restrict (ball x₀ R)))
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) (m : ℝ)
    {s t : ℝ} (hs : R / 2 ≤ s) (hst : s < t) (ht : t ≤ R)
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (hζ01 : range ζ ⊆ Icc 0 1)
    (hζ1 : EqOn ζ 1 (closedBall x₀ s)) (hζt : tsupport ζ ⊆ ball x₀ t)
    (hL : ∀ x, ‖∇ ζ x‖ ≤ c / (t - s)) :
    (eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ s))).toReal ≤
      1 / 2 * (eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ t))).toReal +
        C * (Lam * c + M) *
          (eLpNorm (fun x => W1p.value u x - m) p (volume.restrict (ball x₀ R))).toReal *
          (t - s) ^ (-(1 : ℝ)) +
        C * (1 + c) * (eLpNorm G p (volume.restrict (ball x₀ R))).toReal := by
  have hts : 0 < t - s := sub_pos.2 hst
  have hres : volume.restrict (ball x₀ t) ≤ volume.restrict (ball x₀ R) :=
    Measure.restrict_mono (ball_subset_ball ht) le_rfl
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hGR := (hG.mono_exponent hp2).eLpNorm_lt_top.ne
  obtain ⟨hUR, hgR⟩ := memLp_value_sub_const_and_gradient_ball u hball m hp2
  replace hUR := hUR.eLpNorm_lt_top.ne
  replace hgR := hgR.eLpNorm_lt_top.ne
  -- The shift `κ = M² / (t - s)²` is admissible, since `4 (t - s) ≤ 2 R ≤ M r₀`.
  set κ : ℝ := M ^ 2 / (t - s) ^ 2
  have hsqrt : √κ = M / (t - s) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_sq hts.le]
  have hκ : 16 / r₀ ^ 2 ≤ κ := by
    have hr₀ : 0 < r₀ := by linarith
    have h4 : 4 * (t - s) ≤ M * r₀ := by nlinarith [mul_le_mul_of_nonneg_right hM2 hr₀.le]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hstepE := eLpNorm_gradient_ball_le_of_cutoff hp2 ha hbd hLam (by positivity)
    (hest κ hκ) ((ball_subset_ball ht).trans hball) u (hG.mono_measure hres) hu m hζ hζc hζ01
    hζ1 hζt hL
  rw [← ENNReal.ofReal_coe_nnreal, hsqrt] at hstepE
  exact le_half_mul_add_of_le C.coe_nonneg hLam hc (by linarith) hCM hts ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg (ENNReal.toReal_mono hGR (eLpNorm_mono_measure _ hres))
    (ENNReal.toReal_mono hUR (eLpNorm_mono_measure _ hres))
    (toReal_le_of_le_ofReal_mul (ne_top_of_le_ne_top hGR (eLpNorm_mono_measure _ hres))
      (ne_top_of_le_ne_top hUR (eLpNorm_mono_measure _ hres))
      (ne_top_of_le_ne_top hgR (eLpNorm_mono_measure _ hres)) C.coe_nonneg
      (by positivity) (by positivity) (by positivity) (by positivity) hstepE)

end Cutoff

/-- The interior estimate of `exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_le_two` for an
equation `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` in divergence form: localization of Krylov's whole-space estimate
with a cutoff, followed by absorption of the gradient term. -/
private theorem exists_eLpNorm_gradient_ball_le_of_divergence_of_vmoModulus_le_of_le_two
    {p : ℝ≥0∞} (hp : 1 < p) (hp2 : p ≤ 2) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ →
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
          {R : ℝ}, R ≤ r₀ → ball x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
        ∀ (u : W1p volume Ω 2)
          (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) (m : ℝ),
          MemLp G 2 (volume.restrict (ball x₀ R)) →
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
          eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ (R / 2))) ≤
            C * (eLpNorm G p (volume.restrict (ball x₀ R)) + ENNReal.ofReal R⁻¹ *
              eLpNorm (fun x => W1p.value u x - m) p (volume.restrict (ball x₀ R))) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top (by simp) hp2
  obtain ⟨CK, δ, hδ, hK⟩ :=
    exists_memLp_and_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_vmoModulus_le (n := n) hp
      hp_top lam Lam
  obtain ⟨c, hc, hcut⟩ :=
    exists_forall_contDiff_cutoff_ball («E» := EuclideanSpace ℝ (Fin (n + 1)))
  -- The shift is `κ = M² / (t - s)²`, with `M` so large that `C_K |Λ| c / M ≤ 1/2`.
  set M : ℝ := 2 * (1 + CK * |Lam| * c) with hMdef
  have hM : 0 ≤ CK * |Lam| * c := by positivity
  obtain ⟨Cab, hCab, habs⟩ :=
    exists_le_mul_mul_rpow_add_of_le_mul_add (θ := 1 / 2) (by norm_num) (by norm_num) 1
  refine ⟨(Cab * (2 * (CK * (|Lam| * c + M)) + CK * (1 + c))).toNNReal, δ, hδ,
    fun {a r₀} ham hell hη {Ω x₀ R} hRr hball u G m hG hu => ?_⟩
  rcases le_or_gt R 0 with hR | hR
  · rw [ball_eq_empty.2 (by linarith : R / 2 ≤ 0), Measure.restrict_empty, eLpNorm_measure_zero]
    exact zero_le
  have hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ |Lam| := fun x =>
    (hell.opNorm_matrixBilinearForm_le (mem_univ x)).trans (le_abs_self Lam)
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hres : ∀ {r : ℝ}, r ≤ R → volume.restrict (ball x₀ r) ≤ volume.restrict (ball x₀ R) :=
    fun hr => Measure.restrict_mono (ball_subset_ball hr) le_rfl
  obtain ⟨hUR, hgR⟩ := memLp_value_sub_const_and_gradient_ball u hball m hp2
  replace hUR := hUR.eLpNorm_lt_top.ne
  replace hgR := hgR.eLpNorm_lt_top.ne
  -- Absorb the gradient term between the radii `R / 2` and `R`.
  have hmain := habs
    (f := fun r => (eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ r))).toReal)
    (A := CK * (|Lam| * c + M) *
      (eLpNorm (fun x => W1p.value u x - m) p (volume.restrict (ball x₀ R))).toReal)
    (B := CK * (1 + c) * (eLpNorm G p (volume.restrict (ball x₀ R))).toReal)
    (by linarith : R / 2 < R) (by positivity) (by positivity)
    ⟨_, by
      rintro _ ⟨r, hr, rfl⟩
      exact ENNReal.toReal_mono hgR (eLpNorm_mono_measure _ (hres hr.2))⟩
    fun s t hs hst ht => by
      obtain ⟨ζ, hζ, hζc, hζ01, hζ1, hζt, hgζ⟩ := hcut x₀ (by linarith : 0 ≤ s) hst
      exact toReal_eLpNorm_gradient_ball_le_half_add hp2 ham hbd (abs_nonneg Lam)
        (fun κ hκ w G' f' hG'2 hf'2 hG'p hf'p heq => le_self_add.trans
          (hK (hR.trans_le hRr) hκ ham hell hη w G' f' hG'2 hf'2 hG'p hf'p heq).2.2)
        hc (by rw [hMdef]; linarith) (by rw [hMdef]; linarith) hRr hball u hG hu m hs hst ht hζ
        hζc hζ01 hζ1 hζt hgζ
  rw [show R - R / 2 = R / 2 by ring, Real.rpow_neg_one] at hmain
  exact le_ofReal_mul_add_of_toReal_le (A := CK * (|Lam| * c + M)) (B := CK * (1 + c))
    (ne_top_of_le_ne_top hgR (eLpNorm_mono_measure _ (hres (by linarith))))
    (hG.mono_exponent hp2).eLpNorm_lt_top.ne hUR hCab.le (by positivity) (by positivity) hR hmain

/-- **The interior `W^{1,p}` estimate below `p = 2`, for coefficients of small mean
oscillation.** Let `1 < p ≤ 2` and `0 < λ ≤ Λ`. There are constants `C` and `δ > 0`, depending only
on `n`, `p`, `λ` and `Λ`, with the following property. Let `a` be a measurable coefficient matrix
on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, not necessarily symmetric, whose VMO
modulus at the scale `r₀` is at most `δ`. Let `u ∈ H¹(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly
in `Ω`, let `B(x₀, R) ⊆ Ω` with `R ≤ r₀`, and let `f` and `G` be square integrable on `B(x₀, R)`.
Then for every constant `m`

`‖∇u‖_{Lᵖ(B(x₀, R/2))} ≤ C (‖G‖_{Lᵖ(B(x₀, R))} + R ‖f‖_{Lᵖ(B(x₀, R))} +
  R⁻¹ ‖u - m‖_{Lᵖ(B(x₀, R))})`.

The right side involves only `Lᵖ` norms. Both sides scale in the same way under dilations. For
`2 < p < ∞` the corresponding estimate is
`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_scalar_forcing_of_setAverage_le`. -/
theorem exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_le_two {p : ℝ≥0∞} (hp : 1 < p)
    (hp2 : p ≤ 2) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ →
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
          {R : ℝ}, R ≤ r₀ → ball x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
        ∀ (u : W1p volume Ω 2)
          (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
          (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (m : ℝ),
          MemLp G 2 (volume.restrict (ball x₀ R)) → MemLp f 2 (volume.restrict (ball x₀ R)) →
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ ∂volume +
              ∫ x in Ω, f x * φ x ∂volume) →
          eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ (R / 2))) ≤
            C * (eLpNorm G p (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R * eLpNorm f p (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R⁻¹ *
                eLpNorm (fun x => W1p.value u x - m) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C₁, δ, hδ, h₁⟩ :=
    exists_eLpNorm_gradient_ball_le_of_divergence_of_vmoModulus_le_of_le_two (n := n) hp hp2 lam
      Lam
  refine ⟨C₁ * (2 * (n + 1)), δ, hδ,
    fun {a r₀} ham hell hη {Ω x₀ R} hRr hball u G f m hG hf hu => ?_⟩
  rcases le_or_gt R 0 with hR | hR
  · rw [ball_eq_empty.2 (by linarith : R / 2 ≤ 0), Measure.restrict_empty, eLpNorm_measure_zero]
    exact zero_le
  -- On `B(x₀, R)` the scalar datum `f` is `-div H` for a field `H` with `‖H‖ ≤ 2 (n + 1) R ‖f‖`.
  have h2R : 2 * (R / 2) = R := by ring
  have hΩ : (⟨ball x₀ (2 * (R / 2)), isOpen_ball⟩ : Opens E) ≤ Ω :=
    SetLike.coe_subset_coe.1 ((ball_subset_ball h2R.le).trans hball)
  have ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (ball x₀ (2 * (R / 2)))) :=
    memLp_energyIntegrand_zero_zero_of_norm_le (Omega := ⟨ball x₀ (2 * (R / 2)), isOpen_ball⟩)
      (abs_nonneg Lam) ham.restrict fun x _ =>
        (hell.opNorm_matrixBilinearForm_le (mem_univ x)).trans (le_abs_self Lam)
  obtain ⟨H, hHle, hHeq⟩ := exists_field_forall_energyFormH1_restrictL_eq (half_pos hR) hΩ ha
    (by rwa [h2R]) (by rwa [h2R]) hu
  simp only [h2R] at hHle
  have hH2 : MemLp H 2 (volume.restrict (ball x₀ R)) := (hHle one_le_two).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
  -- The divergence-form estimate for the restriction of `u` to the ball.
  have hsub : ∀ {ρ : ℝ}, ρ ≤ R → ∀ {F : Type _} [NormedAddCommGroup F] {g g' : E → F},
      g =ᵐ[volume.restrict (ball x₀ (2 * (R / 2)))] g' → g =ᵐ[volume.restrict (ball x₀ ρ)] g' :=
    fun hρ _ _ _ _ h => ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (hρ.trans h2R.ge)) h
  have key := h₁ ham hell hη (Ω := ⟨ball x₀ (2 * (R / 2)), isOpen_ball⟩) hRr
    (ball_subset_ball h2R.ge) (W1p.restrictL hΩ u) (fun x => G x + H x) m (hG.add hH2) hHeq
  have hval : (fun x => W1p.value (W1p.restrictL hΩ u) x - m) =ᵐ[volume.restrict (ball x₀ R)]
      fun x => W1p.value u x - m :=
    (hsub le_rfl (W1p.value_restrictL_ae hΩ u)).mono fun x hx => by simp only [hx]
  rw [eLpNorm_congr_ae (hsub (by linarith) (W1p.gradient_restrictL_ae hΩ u)),
    eLpNorm_congr_ae hval] at key
  exact key.trans (mul_eLpNorm_add_le_of_eLpNorm_le hp.le C₁ (hHle hp.le))

/-- **The interior `W^{1,p}` estimate below `p = 2`, for coefficients of vanishing mean
oscillation.** Let `1 < p ≤ 2` and `0 < λ ≤ Λ`. There is a constant `C`, depending only on `n`, `p`,
`λ` and `Λ`, with the following property. Let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly
elliptic with constants `λ, Λ`, not necessarily symmetric, whose operators `a(x)` have vanishing
mean oscillation. Then there is a radius `r₀ > 0` such that, whenever `u ∈ H¹(Ω)` solves
`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω`, `B(x₀, R) ⊆ Ω` with `R ≤ r₀` and `f` and `G` are square
integrable on `B(x₀, R)`, for every constant `m`

`‖∇u‖_{Lᵖ(B(x₀, R/2))} ≤ C (‖G‖_{Lᵖ(B(x₀, R))} + R ‖f‖_{Lᵖ(B(x₀, R))} +
  R⁻¹ ‖u - m‖_{Lᵖ(B(x₀, R))})`.

The radius `r₀` depends on `a` only through its VMO modulus; see
`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_le_two`. -/
theorem exists_eLpNorm_gradient_ball_le_of_memVMO_of_le_two {p : ℝ≥0∞} (hp : 1 < p) (hp2 : p ≤ 2)
    (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
          {R : ℝ}, R ≤ r₀ → ball x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
        ∀ (u : W1p volume Ω 2)
          (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
          (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (m : ℝ),
          MemLp G 2 (volume.restrict (ball x₀ R)) → MemLp f 2 (volume.restrict (ball x₀ R)) →
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ ∂volume +
              ∫ x in Ω, f x * φ x ∂volume) →
          eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ (R / 2))) ≤
            C * (eLpNorm G p (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R * eLpNorm f p (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R⁻¹ *
                eLpNorm (fun x => W1p.value u x - m) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, hmain⟩ :=
    exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_le_two (n := n) hp hp2 lam Lam
  refine ⟨C, fun {a} hvmo hell => ?_⟩
  obtain ⟨hbmo, hlim⟩ := memVMO_iff_tendsto.1 hvmo
  -- The VMO modulus is below `δ` on `(0, r₁)`.
  obtain ⟨r₁, hr₁, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
    (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ)))
  have hr₁' : 0 < r₁ := hr₁
  exact ⟨r₁ / 2, by positivity, hmain (Matrix.aestronglyMeasurable_toEuclideanCLM_iff.1
    hbmo.locallyIntegrable.aestronglyMeasurable) hell (hsub ⟨by positivity, by linarith⟩).le⟩

end PDE

end TauCeti
