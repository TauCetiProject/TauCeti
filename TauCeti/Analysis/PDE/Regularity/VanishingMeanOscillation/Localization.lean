/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.ZeroOrderShift.W1p
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Basic
import TauCeti.Analysis.SpecificLimits.Absorption
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Exponent

/-!
# Interior `W^{1,p}` estimates for coefficients of vanishing mean oscillation, `1 < p < ∞`

Let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants
`0 < λ ≤ Λ`, neither symmetric nor continuous in general, whose VMO modulus `η_a(r₀)`
(`TauCeti.vmoModulus`) at a radius `r₀` is at most a threshold `δ`. Let `1 < p < ∞` and let
`u ∈ W^{1,p}(Ω)` be a local weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` in `Ω`,

that is `∫_Ω ⟨∇φ, a ∇u⟩ = ∫_Ω f φ + ∫_Ω ⟪G, ∇φ⟫` for every test function `φ` on `Ω`. This file
proves the interior estimate: if `B(x₀, R) ⊆ Ω` with `R ≤ r₀` and `f, G ∈ Lᵖ(B(x₀, R))`, then for
every constant `m`

`‖∇u‖_{Lᵖ(B(x₀, R/2))} ≤ C (‖G‖_{Lᵖ(B(x₀, R))} + R ‖f‖_{Lᵖ(B(x₀, R))} +
  R⁻¹ ‖u - m‖_{Lᵖ(B(x₀, R))})`,

with `C` and `δ` depending only on `n`, `p`, `λ` and `Λ`
(`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_w1p`). For coefficients of
vanishing mean oscillation the threshold is reached below some radius depending on `a`
(`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_memVMO_of_w1p`). Only `u ∈ W^{1,p}(Ω)` is
assumed, so for `1 < p < 2` the solution need not have locally finite energy.

For `1 < p ≤ 2`, a solution `u ∈ H¹(Ω)` with `f` and `G` square integrable on `B(x₀, R)` restricts
to a `W^{1,p}` solution on the ball, which gives the same estimate
(`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_le_two` and
`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_memVMO_of_le_two`). Every norm in it is an `Lᵖ`
norm: the constant does not see the `L²` norms. For `H¹` solutions and `2 < p < ∞` the
corresponding estimate is
`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_scalar_forcing_of_setAverage_le`.

Dividing `a`, `f` and `G` by `λ` does not change the solutions, so each estimate also holds with `C`
and `δ` depending on `λ` and `Λ` only through a bound for `Λ / λ`, for VMO modulus at most `λ δ`
and with `‖G‖_{Lᵖ}` and `‖f‖_{Lᵖ}` divided by `λ`
(`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_w1p_of_le_mul` and its three
companions with the suffix `_of_le_mul`).

The localization step, with data in `Lʳ` for an exponent `r ≥ p`, is stated separately for use
with other exponents (`TauCeti.PDE.exists_shifted_wholeSpace_cutoff`).

## The argument

The interior estimate is Krylov's whole-space theorem with a zero-order shift
(`TauCeti.PDE.existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le`), localized.

* **Cutoff.** For `R/2 ≤ s < t ≤ R`, a cutoff `ζ`, equal to one on `B(x₀, s)` and supported in
  `B(x₀, t)` with `‖∇ζ‖ ≤ c / (t - s)`, gives `w = ζ (u - m)`, extended by zero, in
  `W^{1,p}(ℝ^{n+1})` (`TauCeti.W1p.exists_top_value_gradient_ae_eq_mul_sub_const`). Testing the
  equation of `u` with `ζ φ` shows that for every `κ` it solves on the whole space
  `-∂ᵢ(aⁱʲ ∂ⱼw) + κ w = F - div H`, with the data, both supported in `B(x₀, t)`,

  `F = ζ f + κ ζ (u - m) + ⟪G, ∇ζ⟫ - ⟨∇ζ, a ∇u⟩` and `H = ζ G + (u - m) a ∇ζ`

  (`TauCeti.PDE.integral_matrixBilinearForm_add_mul_cutoff_eq`).
* **The shift.** Krylov's estimate bounds `‖∇w‖_{Lᵖ}` by `‖H‖_{Lᵖ} + κ^{-1/2} ‖F‖_{Lᵖ}`. The
  datum `F` contains `∇u` with the factor `‖∇ζ‖ ≲ (t - s)⁻¹`, and the choice
  `√κ = M / (t - s)` for a large constant `M` makes it at most half of `‖∇u‖_{Lᵖ(B(x₀, t))}`,
  while `κ ζ (u - m)` costs `κ^{1/2} ‖u - m‖_{Lᵖ} = M (t - s)⁻¹ ‖u - m‖_{Lᵖ}`. Since
  `t - s ≤ r₀`, this `κ` is above Krylov's threshold `16 / r₀²`.
* **Absorption.** So `X(s) ≤ X(t) / 2 + A (t - s)⁻¹ + B` for `X(σ) = ‖∇u‖_{Lᵖ(B(x₀, σ))}`, which
  is finite since `u ∈ W^{1,p}(Ω)`, and the absorption lemma
  `TauCeti.exists_le_mul_mul_rpow_add_of_le_mul_add` bounds `X(R/2)`.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, Theorem 2.8.
* G. Di Fazio, *Lᵖ estimates for divergence form elliptic equations with discontinuous
  coefficients*, Boll. Un. Mat. Ital. A (7) **10** (1996), 409–420.
* P. Auscher, M. Qafsaoui, *Observations on `W^{1,p}` estimates for divergence elliptic equations
  with VMO coefficients*, Boll. Un. Mat. Ital. B (8) **5** (2002), 487–509.
* M. Giaquinta, *Multiple Integrals in the Calculus of Variations and Nonlinear Elliptic Systems*,
  Princeton University Press, 1983, Chapter V, Lemma 3.1 (the absorption lemma).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Matrix
open scoped ENNReal NNReal ContDiff Distributions Gradient InnerProductSpace Topology

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **The localized problem, with a zero-order shift.** Let `p ≤ r` with `p < ∞`, let `a` be
measurable, its bilinear form of norm at most `Λ`, let `u ∈ W^{1,p}(Ω)` solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω`, and let `f`, `G` and `u - m` lie in `Lʳ(V)`,
`V = B(x₀, R) ⊆ Ω`. Let `ζ` be a smooth cutoff supported in `V`, with `|ζ| ≤ 1`, `‖∇ζ‖ ≤ L`
and `ζ = 1` on `B(x₀, s)`, and let `κ ≥ 0`. Then there are
`w ∈ W^{1,p}(ℝ^{n+1})` and data `H`, `f₁`, `f₂ ∈ Lᵖ`, with `f₂ = 0` off `V`, such that `w` solves
`-∂ᵢ(aⁱʲ ∂ⱼw) + κ w = f₁ + f₂ - div H` weakly on the whole space and

* `‖∇u‖_{Lʳ(B(x₀, s))} ≤ ‖∇w‖_{Lʳ}`;
* `‖H‖_{Lʳ} ≤ ‖G‖_{Lʳ(V)} + Λ L ‖u - m‖_{Lʳ(V)}`;
* `‖f₁‖_{Lʳ} ≤ ‖f‖_{Lʳ(V)} + κ ‖u - m‖_{Lʳ(V)} + L ‖G‖_{Lʳ(V)}`;
* `‖f₂‖_{Lᵖ} ≤ Λ L ‖∇u‖_{Lᵖ(V)}`.

So `f₁` and `H` are bounded in `Lʳ`, and only `f₂` is merely bounded in `Lᵖ`. In the construction,
`w = ζ (u - m)` extended by zero, `f₁ = ζ f + κ ζ (u - m) + ⟪G, ∇ζ⟫`, `f₂ = -⟨∇ζ, a ∇u⟩` and
`H = ζ G + (u - m) a ∇ζ` on `V`, all three vanishing off `V`. -/
theorem exists_shifted_wholeSpace_cutoff {p r : ℝ≥0∞} [Fact (1 ≤ p)] (hpr : p ≤ r)
    (hp_top : p ≠ ⊤) {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ham : AEStronglyMeasurable a volume) {Λ : ℝ} (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Λ)
    {Ω : Opens E} {x₀ : E} {R s : ℝ} (hsR : s ≤ R) (hball : ball x₀ R ⊆ (Ω : Set E))
    {u : W1p volume Ω p} {G : E → E} {f : E → ℝ} (hG : MemLp G r (volume.restrict (ball x₀ R)))
    (hf : MemLp f r (volume.restrict (ball x₀ R))) {m : ℝ}
    (hv : MemLp (fun x => W1p.value u x - m) r (volume.restrict (ball x₀ R)))
    (hu : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
      (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ)
    {ζ : E → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (hts : tsupport ζ ⊆ ball x₀ R)
    (hζabs : ∀ x, |ζ x| ≤ 1) (hζ1 : EqOn ζ 1 (closedBall x₀ s)) {L : ℝ} (hL : ∀ x, ‖∇ ζ x‖ ≤ L)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ (w : W1p volume (⊤ : Opens E) p) (H : E → E) (f₁ f₂ : E → ℝ),
      MemLp H p volume ∧ MemLp f₁ p volume ∧ MemLp f₂ p volume ∧ (∀ x ∉ ball x₀ R, f₂ x = 0) ∧
      (∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, (matrixBilinearForm (a x) (∇ φ x) (W1p.gradient w x) +
          κ * W1p.value w x * φ x) =
        (∫ x, (f₁ x + f₂ x) * φ x) + ∫ x, ⟪H x, ∇ φ x⟫_ℝ) ∧
      eLpNorm (W1p.gradient u) r (volume.restrict (ball x₀ s)) ≤
        eLpNorm (W1p.gradient w : E → E) r volume ∧
      eLpNorm H r volume ≤ eLpNorm G r (volume.restrict (ball x₀ R)) + ENNReal.ofReal (Λ * L) *
        eLpNorm (fun x => W1p.value u x - m) r (volume.restrict (ball x₀ R)) ∧
      eLpNorm f₁ r volume ≤ (eLpNorm f r (volume.restrict (ball x₀ R)) + ENNReal.ofReal κ *
          eLpNorm (fun x => W1p.value u x - m) r (volume.restrict (ball x₀ R))) +
        ENNReal.ofReal L * eLpNorm G r (volume.restrict (ball x₀ R)) ∧
      eLpNorm f₂ p volume ≤ ENNReal.ofReal (Λ * L) *
        eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ R)) := by
  set V := ball x₀ R
  have hVm : MeasurableSet V := measurableSet_ball
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have : Fact (1 ≤ r) := ⟨hp1.trans hpr⟩
  have hgu : MemLp (W1p.gradient u : E → E) p (volume.restrict V) :=
    (Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hball le_rfl)
  have hgζ := ContDiff.continuous_gradient hζ (by simp)
  have hGp := hG.mono_exponent hpr
  have hfp := hf.mono_exponent hpr
  have hvp := hv.mono_exponent hpr
  obtain ⟨w, hwv, hwg⟩ :=
    W1p.exists_top_value_gradient_ae_eq_indicator_mul_sub_const hp_top u hball hζ hζc hts m
  -- The scalar datum of the cutoff equation, without and with only its term in `∇u`.
  set f₁ : E → ℝ := V.indicator fun y => ζ y * f y + κ * (ζ y * (W1p.value u y - m)) +
    (⟪G y, ∇ ζ y⟫_ℝ - matrixBilinearForm (a y) (∇ ζ y) 0)
  set f₂ : E → ℝ := V.indicator fun y =>
    ⟪(0 : E), ∇ ζ y⟫_ℝ - matrixBilinearForm (a y) (∇ ζ y) (W1p.gradient u y)
  have hf₁le {q : ℝ≥0∞} [Fact (1 ≤ q)] (hfq : MemLp f q (volume.restrict V))
      (hvq : MemLp (fun x => W1p.value u x - m) q (volume.restrict V))
      (hGq : MemLp G q (volume.restrict V)) :=
    eLpNorm_indicator_cutoff_scalar_datum_le (p := q) (g := fun _ => 0) ham hbd hVm hζ hζabs hL hκ
      hfq.aestronglyMeasurable hvq.aestronglyMeasurable hGq.aestronglyMeasurable
      aestronglyMeasurable_const
  have hf₂le := eLpNorm_indicator_inner_sub_matrixBilinearForm_le (q := p) (G := fun _ => 0) ham
    hbd hVm hgζ hL aestronglyMeasurable_const hgu.aestronglyMeasurable
  simp only [eLpNorm_fun_zero, mul_zero, add_zero, zero_add] at hf₁le hf₂le
  have hf₁p : MemLp f₁ p volume := (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp1).ne').2
    ((hf₁le hfp hvp hGp).trans_lt (by finiteness))
  have hf₂p : MemLp f₂ p volume :=
    memLp_indicator_inner_sub_matrixBilinearForm ham hbd hVm hgζ hL (memLp_const 0) hgu
  have hHp := memLp_indicator_smul_add_smul_toEuclideanCLM ham hbd hVm hζ.continuous hζabs hgζ hL
    hGp hvp
  have hadd : (V.indicator fun y => ζ y * f y + κ * (ζ y * (W1p.value u y - m)) +
      (⟪G y, ∇ ζ y⟫_ℝ - matrixBilinearForm (a y) (∇ ζ y) (W1p.gradient u y))) =
      fun x => f₁ x + f₂ x := by
    ext x
    by_cases hx : x ∈ V
    · simp only [f₁, f₂, indicator_of_mem hx, map_zero, inner_zero_left]
      ring
    · simp only [f₁, f₂, indicator_of_notMem hx, add_zero]
  have heq := integral_matrixBilinearForm_add_mul_cutoff_eq ham hbd hVm hball hGp hfp hu hζ hζc hts
    m κ (hadd ▸ hf₁p.add hf₂p) hHp hwv hwg
  rw [hadd] at heq
  have hlow := eLpNorm_indicator_le_of_ae_eq_indicator_cutoff (p := r) (S := univ) (V := V)
    (by rw [univ_inter, inter_eq_right.2 (ball_subset_ball hsR)]) u hζ1 m hwg
  rw [indicator_univ] at hlow
  exact ⟨w, _, f₁, f₂, hHp, hf₁p, hf₂p, fun x hx => indicator_of_notMem hx _, heq, hlow,
    eLpNorm_indicator_smul_add_smul_toEuclideanCLM_le ham hbd hVm hζ.continuous hζabs hgζ hL
      hG.aestronglyMeasurable hv.aestronglyMeasurable, hf₁le hf hv hG, hf₂le⟩

section Estimate

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {Lam : ℝ}
  {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
  {u : W1p volume Ω p}
  {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}

/-- **The step between concentric balls.** Let `u ∈ W^{1,p}(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G`
weakly in `Ω ⊇ B(x₀, R)`, let `0 ≤ s < t ≤ R`, and let `C` bound Krylov's whole-space estimate for
the shift `κ = (M / (t - s))²`. Then, with `L = c / (t - s)` the gradient bound of the cutoffs
`hcut`, `‖∇u‖_{Lᵖ(B(x₀, s))}` is at most `C` times

`‖G‖ + Λ L ‖u - m‖ + ((t - s) / M) (‖f‖ + κ ‖u - m‖ + L ‖G‖ + Λ L ‖∇u‖_{Lᵖ(B(x₀, t))})`,

the norms of `G`, `f` and `u - m` being taken on `B(x₀, R)`. -/
private theorem eLpNorm_gradient_ball_le_step (hp_top : p ≠ ⊤) (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam)
    (hball : ball x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hG : MemLp G p (volume.restrict (ball x₀ R))) (hf : MemLp f p (volume.restrict (ball x₀ R)))
    (hu : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
      (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) (m : ℝ)
    {c : ℝ} (hcut : ∀ (y : EuclideanSpace ℝ (Fin (n + 1))) {r r' : ℝ}, 0 ≤ r → r < r' →
      ∃ ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
        range ψ ⊆ Icc 0 1 ∧ EqOn ψ 1 (closedBall y r) ∧ tsupport ψ ⊆ ball y r' ∧
          ∀ x, ‖∇ ψ x‖ ≤ c / (r' - r))
    {s t M : ℝ} (hs : 0 ≤ s) (hst : s < t) (htR : t ≤ R) {C : ℝ≥0}
    (hest : ∀ (w : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) p)
      (H : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
      (F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ), MemLp H p volume → MemLp F p volume →
      (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ),
        ∫ x, (matrixBilinearForm (a x) (∇ φ x) (W1p.gradient w x) +
          (M / (t - s)) ^ 2 * W1p.value w x * φ x) =
          (∫ x, F x * φ x) + ∫ x, ⟪H x, ∇ φ x⟫_ℝ) →
      eLpNorm (W1p.gradient w : EuclideanSpace ℝ (Fin (n + 1)) → _) p volume ≤
        C * (eLpNorm H p volume + ENNReal.ofReal ((t - s) / M) * eLpNorm F p volume)) :
    eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ s)) ≤
      C * ((eLpNorm G p (volume.restrict (ball x₀ R)) + ENNReal.ofReal (Lam * (c / (t - s))) *
          eLpNorm (fun x => W1p.value u x - m) p (volume.restrict (ball x₀ R))) +
        ENNReal.ofReal ((t - s) / M) *
          ((eLpNorm f p (volume.restrict (ball x₀ R)) + ENNReal.ofReal ((M / (t - s)) ^ 2) *
              eLpNorm (fun x => W1p.value u x - m) p (volume.restrict (ball x₀ R))) +
            (ENNReal.ofReal (c / (t - s)) * eLpNorm G p (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal (Lam * (c / (t - s))) *
                eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ t))))) := by
  set V := ball x₀ t
  have hVR : volume.restrict V ≤ volume.restrict (ball x₀ R) :=
    Measure.restrict_mono (ball_subset_ball htR) le_rfl
  have hVΩ : V ⊆ Ω := (ball_subset_ball htR).trans hball
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hΩV : volume.restrict V ≤ volume.restrict (Ω : Set E) := Measure.restrict_mono hVΩ le_rfl
  have hvu : MemLp (fun x => W1p.value u x - m) p (volume.restrict V) :=
    ((Lp.memLp (W1p.value u)).mono_measure hΩV).sub (memLp_const m)
  -- The cutoff between `B(x₀, s)` and `B(x₀, t)`, and the localized problem for `ζ (u - m)`.
  obtain ⟨ζ, hζ, hζc, hζr, hζ1, hts, hgrad⟩ := hcut x₀ hs hst
  have hζabs (x : E) : |ζ x| ≤ 1 := abs_le.2 ⟨by linarith [(hζr ⟨x, rfl⟩).1], (hζr ⟨x, rfl⟩).2⟩
  obtain ⟨w, H, f₁, f₂, hHp, hf₁p, hf₂p, -, heq, hlow, hH, hf₁, hf₂⟩ :=
    exists_shifted_wholeSpace_cutoff le_rfl hp_top ha hbd hst.le hVΩ (hG.mono_measure hVR)
      (hf.mono_measure hVR) hvu hu hζ hζc hts hζabs hζ1 hgrad (sq_nonneg (M / (t - s)))
  -- Krylov's estimate for `w`, and the norms on `V` are at most those on `B(x₀, R)`.
  refine hlow.trans ((hest w H (fun x => f₁ x + f₂ x) hHp (hf₁p.add hf₂p) heq).trans ?_)
  have hF := (eLpNorm_add_le (Fact.out : 1 ≤ p)).trans (add_le_add hf₁ hf₂)
  rw [add_assoc] at hF
  gcongr
  · exact hH.trans (by gcongr)
  · exact hF.trans (by gcongr)

/-- The arithmetic of the step between concentric balls: with `e = t - s ≤ R` and
`M = 4 + 2 C Λ c`, the bound of `TauCeti.PDE.eLpNorm_gradient_ball_le_step` is at most
`X / 2 + C (Λ c + M) U e⁻¹ + C ((1 + c) G + R F)`, where `X` is the norm of `∇u` on the larger
ball. -/
private theorem mul_add_le_half_add {C Lam c M e R Gn Fn Un X : ℝ} (hC : 0 ≤ C) (hLam : 0 ≤ Lam)
    (hc : 0 ≤ c) (hM : M = 4 + 2 * C * Lam * c) (he : 0 < e) (heR : e ≤ R) (hGn : 0 ≤ Gn)
    (hFn : 0 ≤ Fn) (hX : 0 ≤ X) :
    C * ((Gn + Lam * (c / e) * Un) + e / M * ((Fn + (M / e) ^ 2 * Un) +
      (c / e * Gn + Lam * (c / e) * X))) ≤
      1 / 2 * X + C * (Lam * c + M) * Un * e ^ (-(1 : ℝ)) + C * ((1 + c) * Gn + R * Fn) := by
  have hM0 : 0 < M := by rw [hM]; positivity
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith [mul_nonneg (mul_nonneg hC hLam) hc]
  have h1 : C * (Lam * c / M) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hM0, hM]
    nlinarith [mul_nonneg (mul_nonneg hC hLam) hc]
  have h2 : e / M ≤ R := (div_le_self he.le hM1).trans heR
  have h3 : c / M ≤ c := div_le_self hc hM1
  have hexp : C * ((Gn + Lam * (c / e) * Un) + e / M * ((Fn + (M / e) ^ 2 * Un) +
      (c / e * Gn + Lam * (c / e) * X))) =
      C * (Lam * c / M) * X + C * (Lam * c + M) * Un * e ^ (-(1 : ℝ)) +
        C * ((1 + c / M) * Gn + e / M * Fn) := by
    rw [Real.rpow_neg_one]
    field_simp
    ring
  rw [hexp]
  have h4 : C * (Lam * c / M) * X ≤ 1 / 2 * X := mul_le_mul_of_nonneg_right h1 hX
  have h5 : C * ((1 + c / M) * Gn + e / M * Fn) ≤ C * ((1 + c) * Gn + R * Fn) := by
    gcongr
  linarith

/-- **The step between concentric balls, for the real norms.** Let `C` bound Krylov's whole-space
estimate for every shift `κ ≥ 16 / r₀²`, and let `0 < s < t ≤ R ≤ r₀`. With the shift
`κ = (M / (t - s))²` for `M = 4 + 2 C Λ c`, `X(σ) = ‖∇u‖_{Lᵖ(B(x₀, σ))}` satisfies

`X(s) ≤ X(t) / 2 + C (Λ c + M) ‖u - m‖ (t - s)⁻¹ + C ((1 + c) ‖G‖ + R ‖f‖)`,

the norms of `G`, `f` and `u - m` being taken on `B(x₀, R)`. -/
private theorem toReal_eLpNorm_gradient_ball_le_step (hp_top : p ≠ ⊤)
    (ha : AEStronglyMeasurable a volume) (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam)
    (hLam : 0 ≤ Lam) (hball : ball x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hG : MemLp G p (volume.restrict (ball x₀ R))) (hf : MemLp f p (volume.restrict (ball x₀ R)))
    (hu : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
      (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) (m : ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hcut : ∀ (y : EuclideanSpace ℝ (Fin (n + 1))) {r r' : ℝ}, 0 ≤ r → r < r' →
      ∃ ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
        range ψ ⊆ Icc 0 1 ∧ EqOn ψ 1 (closedBall y r) ∧ tsupport ψ ⊆ ball y r' ∧
          ∀ x, ‖∇ ψ x‖ ≤ c / (r' - r))
    {C : ℝ≥0} {r₀ : ℝ} (hRr : R ≤ r₀)
    (hK : ∀ {κ : ℝ}, 16 / r₀ ^ 2 ≤ κ →
      ∀ (w : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) p)
        (H : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
        (F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ), MemLp H p volume → MemLp F p volume →
        (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ),
          ∫ x, (matrixBilinearForm (a x) (∇ φ x) (W1p.gradient w x) +
            κ * W1p.value w x * φ x) = (∫ x, F x * φ x) + ∫ x, ⟪H x, ∇ φ x⟫_ℝ) →
        eLpNorm (W1p.gradient w : EuclideanSpace ℝ (Fin (n + 1)) → _) p volume +
            ENNReal.ofReal √κ * eLpNorm (W1p.value w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) p
              volume ≤
          C * (eLpNorm H p volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm F p volume))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (htR : t ≤ R) :
    (eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ s))).toReal ≤
      1 / 2 * (eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ t))).toReal +
        C * (Lam * c + (4 + 2 * C * Lam * c)) *
          (eLpNorm (fun x => W1p.value u x - m) p (volume.restrict (ball x₀ R))).toReal *
            (t - s) ^ (-(1 : ℝ)) +
        C * ((1 + c) * (eLpNorm G p (volume.restrict (ball x₀ R))).toReal +
          R * (eLpNorm f p (volume.restrict (ball x₀ R))).toReal) := by
  set M : ℝ := 4 + 2 * C * Lam * c
  have hM4 : 4 ≤ M := le_add_of_nonneg_right (by positivity)
  have he : 0 < t - s := sub_pos.2 hst
  have hr₀ : 0 < r₀ := by linarith
  have hκ : 16 / r₀ ^ 2 ≤ (M / (t - s)) ^ 2 := by
    rw [show (16 : ℝ) / r₀ ^ 2 = (4 / r₀) ^ 2 by ring]
    gcongr
    linarith
  have h := eLpNorm_gradient_ball_le_step hp_top ha hbd hball hG hf hu m hcut hs hst htR
    (M := M) fun w H F hH hF heq => by
      have h := hK hκ w H F hH hF heq
      rw [Real.sqrt_sq (by positivity), inv_div] at h
      exact le_self_add.trans h
  have hΩR : volume.restrict (ball x₀ R) ≤ volume.restrict (Ω : Set _) :=
    Measure.restrict_mono hball le_rfl
  have hGf := hG.eLpNorm_ne_top
  have hff := hf.eLpNorm_ne_top
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hUf := (((Lp.memLp (W1p.value u)).mono_measure hΩR).sub (memLp_const m)).eLpNorm_ne_top
  have hXt := ((Lp.memLp (W1p.gradient u)).mono_measure
    ((Measure.restrict_mono (ball_subset_ball htR) le_rfl).trans hΩR)).eLpNorm_ne_top
  have hL : 0 ≤ c / (t - s) := by positivity
  have hΛL : 0 ≤ Lam * (c / (t - s)) := by positivity
  have hdM : 0 ≤ (t - s) / M := by positivity
  have h' := ENNReal.toReal_mono (by finiteness) h
  simp (disch := first | assumption | positivity | finiteness) only [ENNReal.toReal_mul,
    ENNReal.toReal_add, ENNReal.toReal_ofReal, ENNReal.coe_toReal] at h'
  exact h'.trans (mul_add_le_half_add C.coe_nonneg hLam hc rfl he (by linarith)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- The arithmetic of the conclusion: `Ca (C α U (2 / R) + C (β G + R F))` is at most
`Ca C (2 α + β + 1) (G + R F + R⁻¹ U)` for nonnegative quantities. -/
private theorem mul_add_le_mul_add_add {Ca C α β R Gn Fn Un : ℝ} (hCa : 0 ≤ Ca) (hC : 0 ≤ C)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hR : 0 < R) (hGn : 0 ≤ Gn) (hFn : 0 ≤ Fn) (hUn : 0 ≤ Un) :
    Ca * (C * α * Un * (2 / R) + C * (β * Gn + R * Fn)) ≤
      Ca * C * (2 * α + β + 1) * (Gn + R * Fn + R⁻¹ * Un) := by
  have hU : 0 ≤ R⁻¹ * Un := mul_nonneg (inv_nonneg.2 hR.le) hUn
  have hF : 0 ≤ R * Fn := mul_nonneg hR.le hFn
  calc Ca * (C * α * Un * (2 / R) + C * (β * Gn + R * Fn))
      = Ca * C * (2 * α * (R⁻¹ * Un) + β * Gn + R * Fn) := by
        field_simp
        ring
    _ ≤ Ca * C * (2 * α + β + 1) * (Gn + R * Fn + R⁻¹ * Un) := by
        rw [mul_assoc (Ca * C)]
        gcongr
        nlinarith [mul_nonneg hα hGn, mul_nonneg hα hF, mul_nonneg hβ hU, mul_nonneg hβ hF]

end Estimate

/-- **The interior `W^{1,p}` estimate for coefficients of small mean oscillation, `1 < p < ∞`.**
Let `1 < p < ∞` and `0 < λ ≤ Λ`. There are constants `C` and `δ > 0`, depending only on `n`, `p`,
`λ` and `Λ`, with the following property. Let `a` be a measurable coefficient matrix on
`ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, not necessarily symmetric, whose VMO modulus
at the radius `r₀` is at most `δ`. Let `u ∈ W^{1,p}(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly
in `Ω`, and let `B(x₀, R) ⊆ Ω` with `R ≤ r₀`, and `f, G ∈ Lᵖ(B(x₀, R))`. Then for every constant
`m`

`‖∇u‖_{Lᵖ(B(x₀, R/2))} ≤ C (‖G‖_{Lᵖ(B(x₀, R))} + R ‖f‖_{Lᵖ(B(x₀, R))} +
  R⁻¹ ‖u - m‖_{Lᵖ(B(x₀, R))})`.

Only `u ∈ W^{1,p}(Ω)` is assumed, so for `1 < p < 2` the solution need not have locally finite
energy. -/
theorem exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_w1p {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ →
        ∀ {Ω : Opens E} {x₀ : E} {R : ℝ}, R ≤ r₀ → ball x₀ R ⊆ (Ω : Set E) →
        ∀ (u : W1p volume Ω p) (G : E → E) (f : E → ℝ) (m : ℝ),
          MemLp G p (volume.restrict (ball x₀ R)) → MemLp f p (volume.restrict (ball x₀ R)) →
          (∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
            (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) →
          eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ (R / 2))) ≤
            C * (eLpNorm G p (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R * eLpNorm f p (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R⁻¹ *
                eLpNorm (fun x => W1p.value u x - m) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨CK, δ, hδ, hK⟩ :=
    existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le (n := n) hp hp_top lam Lam
  obtain ⟨c, hc, hcut⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ (y : E) {r r' : ℝ}, 0 ≤ r → r < r' →
      ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ range ψ ⊆ Icc 0 1 ∧
        EqOn ψ 1 (closedBall y r) ∧ tsupport ψ ⊆ ball y r' ∧ ∀ x, ‖∇ ψ x‖ ≤ c / (r' - r) :=
    exists_forall_contDiff_cutoff_ball
  obtain ⟨Ca, hCa, habs⟩ :=
    exists_le_mul_mul_rpow_add_of_le_mul_add (θ := 1 / 2) (by norm_num) (by norm_num) 1
  set Λ := max Lam 0
  set α : ℝ := Λ * c + (4 + 2 * CK * Λ * c)
  refine ⟨(Ca * CK * (2 * α + (1 + c) + 1)).toNNReal, δ, hδ,
    fun {a r₀} ham hell hη {Ω x₀ R} hRr hball u G f m hG hf hu => ?_⟩
  rcases le_or_gt R 0 with hR | hR
  · rw [ball_eq_empty.2 (by linarith), Measure.restrict_empty, eLpNorm_measure_zero]
    exact zero_le
  have hr₀ : 0 < r₀ := hR.trans_le hRr
  have hbd (x : E) : ‖matrixBilinearForm (a x)‖ ≤ Λ :=
    (hell.opNorm_matrixBilinearForm_le (mem_univ x)).trans (le_max_left _ _)
  -- The step between concentric balls, and absorption.
  have hstep (s t : ℝ) (hs : R / 2 ≤ s) (hst : s < t) (htR : t ≤ R) :=
    toReal_eLpNorm_gradient_ball_le_step hp_top ham hbd (le_max_right _ _) hball hG hf hu m hc
      hcut hRr (fun hκ w H F hH hF heq => (hK hr₀ hκ ham hell hη H F hH hF).2 w heq)
      (by linarith) hst htR
  have hΩR : volume.restrict (ball x₀ R) ≤ volume.restrict (Ω : Set E) :=
    Measure.restrict_mono hball le_rfl
  have hXf (σ : ℝ) (hσ : σ ≤ R) :
      eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ σ)) ≠ ⊤ :=
    ((Lp.memLp (W1p.gradient u)).mono_measure
      ((Measure.restrict_mono (ball_subset_ball hσ) le_rfl).trans hΩR)).eLpNorm_ne_top
  have hbdd : BddAbove ((fun σ => (eLpNorm (W1p.gradient u) p
      (volume.restrict (ball x₀ σ))).toReal) '' Icc (R / 2) R) := by
    refine ⟨(eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ R))).toReal, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩
    exact ENNReal.toReal_mono (hXf R le_rfl)
      (eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_ball hσ.2) le_rfl))
  have hX := habs (by linarith) (by positivity) (by positivity) hbdd hstep
  rw [show R - R / 2 = R / 2 by ring, Real.rpow_neg_one, inv_div] at hX
  -- Back to `ℝ≥0∞`.
  have hK0 : 0 ≤ Ca * CK * (2 * α + (1 + c) + 1) := by positivity
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hGf := hG.eLpNorm_ne_top
  have hff := hf.eLpNorm_ne_top
  have hUf := (((Lp.memLp (W1p.value u)).mono_measure hΩR).sub (memLp_const m)).eLpNorm_ne_top
  refine (ENNReal.toReal_le_toReal (hXf _ (by linarith)) (by finiteness)).1 ?_
  simp (disch := first | assumption | positivity | finiteness) only [ENNReal.toReal_mul,
    ENNReal.toReal_add, ENNReal.toReal_ofReal, ENNReal.coe_toReal, Real.coe_toNNReal _ hK0]
  exact hX.trans (mul_add_le_mul_add_add hCa.le CK.coe_nonneg (by positivity) (by positivity) hR
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- **The interior `W^{1,p}` estimate for coefficients of vanishing mean oscillation,
`1 < p < ∞`.** Let `1 < p < ∞` and `0 < λ ≤ Λ`. There is a constant `C`, depending only on `n`,
`p`, `λ` and `Λ`, with the following property. Let `a` be a coefficient matrix on `ℝ^{n+1}`,
uniformly elliptic with constants `λ, Λ`, not necessarily symmetric, whose operators `a(x)` have
vanishing mean oscillation. Then there is a radius `r₀ > 0` such that every `u ∈ W^{1,p}(Ω)` solving
`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω` satisfies, on every ball `B(x₀, R) ⊆ Ω` with `R ≤ r₀`
and `f, G ∈ Lᵖ(B(x₀, R))`, and for every constant `m`,

`‖∇u‖_{Lᵖ(B(x₀, R/2))} ≤ C (‖G‖_{Lᵖ(B(x₀, R))} + R ‖f‖_{Lᵖ(B(x₀, R))} +
  R⁻¹ ‖u - m‖_{Lᵖ(B(x₀, R))})`.

The radius depends on `a` only through its VMO modulus; see
`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_w1p`. -/
theorem exists_eLpNorm_gradient_ball_le_of_memVMO_of_w1p {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ {Ω : Opens E} {x₀ : E} {R : ℝ}, R ≤ r₀ → ball x₀ R ⊆ (Ω : Set E) →
        ∀ (u : W1p volume Ω p) (G : E → E) (f : E → ℝ) (m : ℝ),
          MemLp G p (volume.restrict (ball x₀ R)) → MemLp f p (volume.restrict (ball x₀ R)) →
          (∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
            (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) →
          eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ (R / 2))) ≤
            C * (eLpNorm G p (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R * eLpNorm f p (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R⁻¹ *
                eLpNorm (fun x => W1p.value u x - m) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, hmain⟩ :=
    exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_w1p (n := n) hp hp_top lam Lam
  refine ⟨C, fun {a} hvmo hell => ?_⟩
  obtain ⟨hbmo, hlim⟩ := memVMO_iff_tendsto.1 hvmo
  -- The VMO modulus is below `δ` on `(0, r₁)`.
  obtain ⟨r₁, hr₁, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
    (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ)))
  have hr₁' : 0 < r₁ := hr₁
  exact ⟨r₁ / 2, by positivity, hmain
    (Matrix.aestronglyMeasurable_toEuclideanCLM_iff.1 hbmo.locallyIntegrable.aestronglyMeasurable)
    hell (hsub ⟨by positivity, by linarith⟩).le⟩

/-- **From `W^{1,p}` solutions on a ball to `H¹` solutions.** Let `p ≤ 2`, let `u ∈ H¹(Ω)` solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω`, through the energy form, and let `B = B(x₀, R) ⊆ Ω`. The
restriction of `u` to `B` is represented in `W^{1,p}(B)`, where it solves the same equation, with
`f, G ∈ Lᵖ(B)` when they are square integrable on `B`. So a bound for the gradients of the weak
solutions in `W^{1,p}(B)` by the norms of `G`, `f` and `v - m` is one for `u`. -/
private theorem eLpNorm_gradient_le_of_forall_w1p_ball {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {Ω : Opens E} {x₀ : E} {R : ℝ}
    (hball : ball x₀ R ⊆ (Ω : Set E)) (u : W1p volume Ω 2) {G : E → E} {f : E → ℝ} (m : ℝ)
    (hG : MemLp G 2 (volume.restrict (ball x₀ R))) (hf : MemLp f 2 (volume.restrict (ball x₀ R)))
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume + ∫ x in Ω, f x * φ x ∂volume)
    {S : Set E} (hS : S ⊆ ball x₀ R) {K : ℝ≥0∞ → ℝ≥0∞}
    (h : ∀ v : W1p volume (⟨ball x₀ R, isOpen_ball⟩ : Opens E) p,
      MemLp G p (volume.restrict (ball x₀ R)) → MemLp f p (volume.restrict (ball x₀ R)) →
      (∀ φ : 𝓓((⟨ball x₀ R, isOpen_ball⟩ : Opens E), ℝ),
        ∫ x in ball x₀ R, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient v x) =
          (∫ x in ball x₀ R, f x * φ x) + ∫ x in ball x₀ R, ⟪G x, ∇ φ x⟫_ℝ) →
      eLpNorm (W1p.gradient v) p (volume.restrict S) ≤
        K (eLpNorm (fun x => W1p.value v x - m) p (volume.restrict (ball x₀ R)))) :
    eLpNorm (W1p.gradient u) p (volume.restrict S) ≤
      K (eLpNorm (fun x => W1p.value u x - m) p (volume.restrict (ball x₀ R))) := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hΩ : volume.restrict (ball x₀ R) ≤ volume.restrict (Ω : Set E) :=
    Measure.restrict_mono hball le_rfl
  obtain ⟨v, hval, hgrad, heq⟩ := exists_w1p_forall_setIntegral_eq hball isOpen_ball u
    (((Lp.memLp _).mono_measure hΩ).mono_exponent hp2)
    (((Lp.memLp _).mono_measure hΩ).mono_exponent hp2)
    (fun φ => setIntegral_matrixBilinearForm_eq_of_energyFormH1_eq (hu φ))
  have key := h v (hG.mono_exponent hp2) (hf.mono_exponent hp2) heq
  have hval' : (fun x => W1p.value v x - m) =ᵐ[volume.restrict (ball x₀ R)]
      fun x => W1p.value u x - m := hval.mono fun x hx => by simp only [hx]
  rwa [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hS hgrad),
    eLpNorm_congr_ae hval'] at key

/-- **The interior `W^{1,p}` estimate below `p = 2` for `H¹` solutions, for coefficients of small
mean oscillation.** Let `1 < p ≤ 2` and `0 < λ ≤ Λ`. There are constants `C` and `δ > 0`, depending
only on `n`, `p`, `λ` and `Λ`, with the following property. Let `a` be a measurable coefficient
matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, not necessarily symmetric, whose VMO
modulus at the scale `r₀` is at most `δ`. Let `u ∈ H¹(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly
in `Ω`, let `B(x₀, R) ⊆ Ω` with `R ≤ r₀`, and let `f` and `G` be square integrable on `B(x₀, R)`.
Then for every constant `m`

`‖∇u‖_{Lᵖ(B(x₀, R/2))} ≤ C (‖G‖_{Lᵖ(B(x₀, R))} + R ‖f‖_{Lᵖ(B(x₀, R))} +
  R⁻¹ ‖u - m‖_{Lᵖ(B(x₀, R))})`.

This is `TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_w1p` for the restriction
of `u` to the ball, which lies in `W^{1,p}`. For `2 < p < ∞` the corresponding estimate is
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
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨C, δ, hδ, hmain⟩ := exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_w1p (n := n) hp
    (ne_top_of_le_ne_top (by simp) hp2) lam Lam
  refine ⟨C, δ, hδ, fun {a r₀} ham hell hη {Ω x₀ R} hRr hball u G f m hG hf hu => ?_⟩
  rcases le_or_gt R 0 with hR | hR
  · rw [ball_eq_empty.2 (by linarith), Measure.restrict_empty, eLpNorm_measure_zero]
    exact zero_le
  exact eLpNorm_gradient_le_of_forall_w1p_ball hp2 hball u m hG hf hu
    (ball_subset_ball (by linarith)) (K := fun X => C * (eLpNorm G p (volume.restrict (ball x₀ R)) +
      ENNReal.ofReal R * eLpNorm f p (volume.restrict (ball x₀ R)) + ENNReal.ofReal R⁻¹ * X))
    fun v hGp hfp hv => hmain ham hell hη hRr subset_rfl v G f m hGp hfp hv

/-- **The interior `W^{1,p}` estimate below `p = 2` for `H¹` solutions, for coefficients of
vanishing mean oscillation.** Let `1 < p ≤ 2` and `0 < λ ≤ Λ`. There is a constant `C`, depending
only on `n`, `p`, `λ` and `Λ`, with the following property. Let `a` be a coefficient matrix on
`ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, not necessarily symmetric, whose operators
`a(x)` have vanishing mean oscillation. Then there is a radius `r₀ > 0` such that, whenever
`u ∈ H¹(Ω)` solves `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω`, `B(x₀, R) ⊆ Ω` with `R ≤ r₀` and `f`
and `G` are square integrable on `B(x₀, R)`, for every constant `m`

`‖∇u‖_{Lᵖ(B(x₀, R/2))} ≤ C (‖G‖_{Lᵖ(B(x₀, R))} + R ‖f‖_{Lᵖ(B(x₀, R))} +
  R⁻¹ ‖u - m‖_{Lᵖ(B(x₀, R))})`.

This is `TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_memVMO_of_w1p` for the restriction of `u`
to the ball, which lies in `W^{1,p}`. -/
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
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨C, hmain⟩ := exists_eLpNorm_gradient_ball_le_of_memVMO_of_w1p (n := n) hp
    (ne_top_of_le_ne_top (by simp) hp2) lam Lam
  refine ⟨C, fun {a} hvmo hell => ?_⟩
  obtain ⟨r₀, hr₀, h⟩ := hmain hvmo hell
  refine ⟨r₀, hr₀, fun {Ω x₀ R} hRr hball u G f m hG hf hu => ?_⟩
  rcases le_or_gt R 0 with hR | hR
  · rw [ball_eq_empty.2 (by linarith), Measure.restrict_empty, eLpNorm_measure_zero]
    exact zero_le
  exact eLpNorm_gradient_le_of_forall_w1p_ball hp2 hball u m hG hf hu
    (ball_subset_ball (by linarith)) (K := fun X => C * (eLpNorm G p (volume.restrict (ball x₀ R)) +
      ENNReal.ofReal R * eLpNorm f p (volume.restrict (ball x₀ R)) + ENNReal.ofReal R⁻¹ * X))
    fun v hGp hfp hv => h hRr subset_rfl v G f m hGp hfp hv

/-! ### Normalizing the ellipticity constants

Dividing the coefficients `a` and the data `f`, `G` of `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` by `λ > 0` does
not change the weak solutions. It turns the ellipticity constants `λ`, `Λ` into `1`, `Λ / λ` and
the VMO modulus `η_a` into `η_a / λ`. So the interior estimates hold with constants and oscillation
thresholds depending on `λ` and `Λ` only through a bound for `Λ / λ`, once the data and the VMO
modulus are measured relative to `λ`. -/

/-- **The interior `W^{1,p}` estimate for coefficients of small mean oscillation, `1 < p < ∞`,
normalized by the ellipticity constant.** Let `1 < p < ∞`. There are constants `C` and `δ > 0`,
depending only on `n`, `p` and a bound `ratio` for the ellipticity ratio `Λ / λ`, with the
following property. Let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, uniformly elliptic
with constants `λ ≤ Λ ≤ ratio · λ`, not necessarily symmetric, whose VMO modulus at the radius
`r₀` is at most `λ δ`. Let `u ∈ W^{1,p}(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω`, and
let `B(x₀, R) ⊆ Ω` with `R ≤ r₀`, and `f, G ∈ Lᵖ(B(x₀, R))`. Then for every constant `m`

`‖∇u‖_{Lᵖ(B(x₀, R/2))} ≤ C ((‖G‖_{Lᵖ(B(x₀, R))} + R ‖f‖_{Lᵖ(B(x₀, R))}) / λ +
  R⁻¹ ‖u - m‖_{Lᵖ(B(x₀, R))})`.

Dividing `a`, `f` and `G` by `λ` changes neither the weak solutions nor the two sides of the
estimate, and normalizes the ellipticity constants to `1` and `Λ / λ`; compare
`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_w1p`, whose constants depend on
`λ` and `Λ` separately. -/
theorem exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_w1p_of_le_mul {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ lam Lam : ℝ},
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam → Lam ≤ ratio * lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤
          ENNReal.ofReal (lam * δ) →
        ∀ {Ω : Opens E} {x₀ : E} {R : ℝ}, R ≤ r₀ → ball x₀ R ⊆ (Ω : Set E) →
        ∀ (u : W1p volume Ω p) (G : E → E) (f : E → ℝ) (m : ℝ),
          MemLp G p (volume.restrict (ball x₀ R)) → MemLp f p (volume.restrict (ball x₀ R)) →
          (∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
            (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) →
          eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ (R / 2))) ≤
            C * (ENNReal.ofReal lam⁻¹ * (eLpNorm G p (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R * eLpNorm f p (volume.restrict (ball x₀ R))) +
              ENNReal.ofReal R⁻¹ *
                eLpNorm (fun x => W1p.value u x - m) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, h⟩ :=
    exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_w1p (n := n) hp hp_top 1 ratio
  refine ⟨C, δ, hδ,
    fun {a r₀ lam Lam} ham hell hratio hη {Ω x₀ R} hRr hball u G f m hG hf hu => ?_⟩
  have hlam := hell.pos
  have key := h (ham.const_smul lam⁻¹) (hell.inv_smul_of_le_mul hratio)
    (by
      simp only [Pi.smul_apply, map_smul]
      exact vmoModulus_inv_smul_le hlam (hη.trans_eq (ENNReal.ofReal_mul hlam.le)))
    hRr hball u (lam⁻¹ • G) (lam⁻¹ • f) m (hG.const_smul lam⁻¹) (hf.const_smul lam⁻¹)
    (forall_integral_smul_eq hu lam⁻¹)
  rwa [eLpNorm_const_smul, eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_pos.2 hlam).le,
    mul_left_comm (ENNReal.ofReal R), ← mul_add] at key

/-- **The interior `W^{1,p}` estimate for coefficients of vanishing mean oscillation,
`1 < p < ∞`, normalized by the ellipticity constant.** Let `1 < p < ∞`. There is a constant `C`,
depending only on `n`, `p` and a bound `ratio` for the ellipticity ratio `Λ / λ`, with the
following property. Let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants
`λ ≤ Λ ≤ ratio · λ`, not necessarily symmetric, whose operators `a(x)` have vanishing mean
oscillation. Then there is a radius `r₀ > 0` such that every `u ∈ W^{1,p}(Ω)` solving
`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω` satisfies, on every ball `B(x₀, R) ⊆ Ω` with `R ≤ r₀`
and `f, G ∈ Lᵖ(B(x₀, R))`, and for every constant `m`,

`‖∇u‖_{Lᵖ(B(x₀, R/2))} ≤ C ((‖G‖_{Lᵖ(B(x₀, R))} + R ‖f‖_{Lᵖ(B(x₀, R))}) / λ +
  R⁻¹ ‖u - m‖_{Lᵖ(B(x₀, R))})`.

The radius depends on `a` only through `λ` and its VMO modulus; see
`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_w1p_of_le_mul`. -/
theorem exists_eLpNorm_gradient_ball_le_of_memVMO_of_w1p_of_le_mul {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ},
      MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam → Lam ≤ ratio * lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ {Ω : Opens E} {x₀ : E} {R : ℝ}, R ≤ r₀ → ball x₀ R ⊆ (Ω : Set E) →
        ∀ (u : W1p volume Ω p) (G : E → E) (f : E → ℝ) (m : ℝ),
          MemLp G p (volume.restrict (ball x₀ R)) → MemLp f p (volume.restrict (ball x₀ R)) →
          (∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
            (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) →
          eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ (R / 2))) ≤
            C * (ENNReal.ofReal lam⁻¹ * (eLpNorm G p (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R * eLpNorm f p (volume.restrict (ball x₀ R))) +
              ENNReal.ofReal R⁻¹ *
                eLpNorm (fun x => W1p.value u x - m) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, hmain⟩ :=
    exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_w1p_of_le_mul (n := n) hp hp_top ratio
  refine ⟨C, fun {a lam Lam} hvmo hell hratio => ?_⟩
  obtain ⟨hbmo, hη⟩ := memVMO_iff.1 hvmo
  obtain ⟨r, hr, hηr⟩ := hη _ (ENNReal.ofReal_pos.2 (mul_pos hell.pos hδ))
  exact ⟨r, hr, hmain
    (Matrix.aestronglyMeasurable_toEuclideanCLM_iff.1 hbmo.locallyIntegrable.aestronglyMeasurable)
    hell hratio hηr⟩

/-- **The interior `W^{1,p}` estimate below `p = 2` for `H¹` solutions, for coefficients of small
mean oscillation, normalized by the ellipticity constant.** Let `1 < p ≤ 2`. There are constants
`C` and `δ > 0`, depending only on `n`, `p` and a bound `ratio` for the ellipticity ratio `Λ / λ`,
with the following property. Let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, uniformly
elliptic with constants `λ ≤ Λ ≤ ratio · λ`, not necessarily symmetric, whose VMO modulus at the
scale `r₀` is at most `λ δ`. Let `u ∈ H¹(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω`, let
`B(x₀, R) ⊆ Ω` with `R ≤ r₀`, and let `f` and `G` be square integrable on `B(x₀, R)`. Then for
every constant `m`

`‖∇u‖_{Lᵖ(B(x₀, R/2))} ≤ C ((‖G‖_{Lᵖ(B(x₀, R))} + R ‖f‖_{Lᵖ(B(x₀, R))}) / λ +
  R⁻¹ ‖u - m‖_{Lᵖ(B(x₀, R))})`.

This is `TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_w1p_of_le_mul` for the
restriction of `u` to the ball, which lies in `W^{1,p}`. -/
theorem exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_le_two_of_le_mul {p : ℝ≥0∞}
    (hp : 1 < p) (hp2 : p ≤ 2) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ lam Lam : ℝ},
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam → Lam ≤ ratio * lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤
          ENNReal.ofReal (lam * δ) →
        ∀ {Ω : Opens E} {x₀ : E} {R : ℝ}, R ≤ r₀ → ball x₀ R ⊆ (Ω : Set E) →
        ∀ (u : W1p volume Ω 2) (G : E → E) (f : E → ℝ) (m : ℝ),
          MemLp G 2 (volume.restrict (ball x₀ R)) → MemLp f 2 (volume.restrict (ball x₀ R)) →
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume + ∫ x in Ω, f x * φ x ∂volume) →
          eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ (R / 2))) ≤
            C * (ENNReal.ofReal lam⁻¹ * (eLpNorm G p (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R * eLpNorm f p (volume.restrict (ball x₀ R))) +
              ENNReal.ofReal R⁻¹ *
                eLpNorm (fun x => W1p.value u x - m) p (volume.restrict (ball x₀ R))) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨C, δ, hδ, hmain⟩ := exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_w1p_of_le_mul
    (n := n) hp (ne_top_of_le_ne_top (by simp) hp2) ratio
  refine ⟨C, δ, hδ, fun {a r₀ lam Lam} ham hell hratio hη {Ω x₀ R} hRr hball u G f m hG hf hu =>
    ?_⟩
  rcases le_or_gt R 0 with hR | hR
  · rw [ball_eq_empty.2 (by linarith), Measure.restrict_empty, eLpNorm_measure_zero]
    exact zero_le
  exact eLpNorm_gradient_le_of_forall_w1p_ball hp2 hball u m hG hf hu
    (ball_subset_ball (by linarith)) (K := fun X => C * (ENNReal.ofReal lam⁻¹ *
      (eLpNorm G p (volume.restrict (ball x₀ R)) +
        ENNReal.ofReal R * eLpNorm f p (volume.restrict (ball x₀ R))) + ENNReal.ofReal R⁻¹ * X))
    fun v hGp hfp hv => hmain ham hell hratio hη hRr subset_rfl v G f m hGp hfp hv

/-- **The interior `W^{1,p}` estimate below `p = 2` for `H¹` solutions, for coefficients of
vanishing mean oscillation, normalized by the ellipticity constant.** Let `1 < p ≤ 2`. There is a
constant `C`, depending only on `n`, `p` and a bound `ratio` for the ellipticity ratio `Λ / λ`,
with the following property. Let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with
constants `λ ≤ Λ ≤ ratio · λ`, not necessarily symmetric, whose operators `a(x)` have vanishing
mean oscillation. Then there is a radius `r₀ > 0` such that, whenever `u ∈ H¹(Ω)` solves
`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω`, `B(x₀, R) ⊆ Ω` with `R ≤ r₀` and `f` and `G` are square
integrable on `B(x₀, R)`, for every constant `m`

`‖∇u‖_{Lᵖ(B(x₀, R/2))} ≤ C ((‖G‖_{Lᵖ(B(x₀, R))} + R ‖f‖_{Lᵖ(B(x₀, R))}) / λ +
  R⁻¹ ‖u - m‖_{Lᵖ(B(x₀, R))})`.

This is `TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_memVMO_of_w1p_of_le_mul` for the
restriction of `u` to the ball, which lies in `W^{1,p}`. -/
theorem exists_eLpNorm_gradient_ball_le_of_memVMO_of_le_two_of_le_mul {p : ℝ≥0∞} (hp : 1 < p)
    (hp2 : p ≤ 2) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ},
      MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam → Lam ≤ ratio * lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ {Ω : Opens E} {x₀ : E} {R : ℝ}, R ≤ r₀ → ball x₀ R ⊆ (Ω : Set E) →
        ∀ (u : W1p volume Ω 2) (G : E → E) (f : E → ℝ) (m : ℝ),
          MemLp G 2 (volume.restrict (ball x₀ R)) → MemLp f 2 (volume.restrict (ball x₀ R)) →
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume + ∫ x in Ω, f x * φ x ∂volume) →
          eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ (R / 2))) ≤
            C * (ENNReal.ofReal lam⁻¹ * (eLpNorm G p (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R * eLpNorm f p (volume.restrict (ball x₀ R))) +
              ENNReal.ofReal R⁻¹ *
                eLpNorm (fun x => W1p.value u x - m) p (volume.restrict (ball x₀ R))) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨C, hmain⟩ := exists_eLpNorm_gradient_ball_le_of_memVMO_of_w1p_of_le_mul (n := n) hp
    (ne_top_of_le_ne_top (by simp) hp2) ratio
  refine ⟨C, fun {a lam Lam} hvmo hell hratio => ?_⟩
  obtain ⟨r₀, hr₀, h⟩ := hmain hvmo hell hratio
  refine ⟨r₀, hr₀, fun {Ω x₀ R} hRr hball u G f m hG hf hu => ?_⟩
  rcases le_or_gt R 0 with hR | hR
  · rw [ball_eq_empty.2 (by linarith), Measure.restrict_empty, eLpNorm_measure_zero]
    exact zero_le
  exact eLpNorm_gradient_le_of_forall_w1p_ball hp2 hball u m hG hf hu
    (ball_subset_ball (by linarith)) (K := fun X => C * (ENNReal.ofReal lam⁻¹ *
      (eLpNorm G p (volume.restrict (ball x₀ R)) +
        ENNReal.ofReal R * eLpNorm f p (volume.restrict (ball x₀ R))) + ENNReal.ofReal R⁻¹ * X))
    fun v hGp hfp hv => h hRr subset_rfl v G f m hGp hfp hv

end PDE

end TauCeti
