/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.UpperDensity
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple.DensityBarrier

/-!
# Uniform bounds through the zeros of the spinor at large parameter

Let `M` be a compact Riemannian four-manifold, and let `α` be the component along the canonical line
of a solution of the Seiberg–Witten equations with parameter `r`, rescaled so that `|α| ≤ 1` up to
small errors. Quantities `q` built from the curvature of the connection, such as the excess of
`|F⁻|` over its expected size, satisfy differential inequalities of the form

`-Δ q + κ r |α|² q ≤ K r`,

where `Δ = div grad`. Where `|α| ≥ s` the maximum principle gives `q ≤ K / (κ s²)`. Near the zeros
of `α` the potential degenerates, and a source of size `r` could make `q` of size `r`. Taubes's
argument uses that the region `|α| < s` looks two-dimensional at all scales larger than `r^(-1/2)`:
if `μ` is the defect energy `r |1 - |α|² - |β|²| / 4`, then

* a ball of radius `c₀ r^(-1/2)` about a point with `|α| < s` has energy at least `a / r`;
* every ball of radius `σ` between `c₀ r^(-1/2)` and `σ₀` has energy at most `b σ²`.

Two is less than four, so the barrier of
`TauCeti.Manifold.exists_forall_contMDiff_barrier_of_card_le` applies at the scale `r^(-1/2)`, and
`q` is bounded on all of `M`, independently of `r`. The upper bound on the energy follows from
Taubes's differential inequality for the energy of balls and a bound on the total energy
(`TauCeti.exists_forall_measure_closedBall_le_of_ae_le`), which gives a second form of the
statement.

The norm of the full curvature also enters these inequalities through the Riemann curvature of `M`,
and is only known to be of size `r` until `q` is bounded. This gives a term `c q` on the right side
with `c` independent of `r`. Dividing `q` by `K + c sup q / r` reduces to the case `c = 0`, and for
large `r` the resulting bound can be solved for `sup q`, which is finite because `M` is compact.

The measure `μ` is arbitrary, and the differential inequality for `q`, the energy bounds and the
differential inequality for the energy of balls are hypotheses.

## Main results

* `TauCeti.SeibergWitten.exists_forall_le_of_neg_laplaceBeltrami_add_norm_sq_mul_le`: the uniform
  bound from the energy bounds on balls.
* `TauCeti.SeibergWitten.exists_forall_le_of_neg_laplaceBeltrami_add_norm_sq_mul_le_add_mul`: the
  same bound when the right side of the differential inequality is `K r + c q`.
* `TauCeti.SeibergWitten.exists_forall_le_of_neg_laplaceBeltrami_add_norm_sq_mul_le_of_ae_le`: the
  uniform bound with the upper bound for the energy supplied by Taubes's differential inequality.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 3 (Lemmas 3.5–3.6 and Proposition 3.4).
-/

public section

open Bundle MeasureTheory Metric Module Set
open scoped ContDiff Manifold

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M]
  {V : M → Type*} [∀ x, SeminormedAddCommGroup (V x)]

/-- **A bound through the zeros of `α`, uniform in the parameter.** On a compact Riemannian
four-manifold, suppose that `-Δ q + κ r |α|² q ≤ K r` wherever `q > 0`, and that a measure `μ` gives
mass at least `a / r` to the balls of radius `c₀ / √r` about the points where `|α| < s`, and mass at
most `b σ ^ 2` to every ball of radius `σ` with `c₀ / √r ≤ σ ≤ σ₀`. Then `q ≤ C` everywhere for
`r ≥ r₀`, where `C` and `r₀` do not depend on `r`, `μ`, `α` and `q`. -/
theorem exists_forall_le_of_neg_laplaceBeltrami_add_norm_sq_mul_le [OpensMeasurableSpace M]
    (hE : finrank ℝ E = 4) {a b c₀ σ₀ s κ K : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc₀ : 0 < c₀)
    (hσ₀ : 0 < σ₀) (hs : 0 < s) (hκ : 0 < κ) (hK : 0 ≤ K) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r, r₀ ≤ r → ∀ (μ : Measure M) (α : ∀ x, V x) (q : M → ℝ),
      (∀ x, ‖α x‖ < s → ENNReal.ofReal (a / r) ≤ μ (closedBall x (c₀ / √r))) →
      (∀ x σ, c₀ / √r ≤ σ → σ ≤ σ₀ → μ (closedBall x σ) ≤ ENNReal.ofReal (b * σ ^ 2)) →
      Continuous q → (∀ x, 0 < q x → ContMDiffAt I 𝓘(ℝ) 2 q x) →
      (∀ x, 0 < q x → -Manifold.laplaceBeltrami I q x + κ * r * ‖α x‖ ^ 2 * q x ≤ K * r) →
      ∀ x, q x ≤ C := by
  obtain ⟨C, hC, h₀, hh₀, hbound⟩ :=
    Manifold.exists_forall_le_of_neg_laplaceBeltrami_add_mul_le_of_density (I := I) (M := M)
      (k := 2) (by omega) (by omega) (a := a / c₀ ^ 2) (lam := κ * s ^ 2 * c₀ ^ 2)
      (K := K * c₀ ^ 2) (by positivity) hb hσ₀ (by positivity) (by positivity)
  refine ⟨C, hC, (c₀ / h₀) ^ 2, by positivity, fun r hr μ α q hlower hupper hq hq2 hqle ↦ ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hsqrt : 0 < √r := Real.sqrt_pos.2 hr0
  have hle : c₀ / √r ≤ h₀ := by
    rw [div_le_iff₀ hsqrt, ← div_le_iff₀' hh₀]
    exact Real.le_sqrt_of_sq_le hr
  have hh2 : (c₀ / √r) ^ 2 = c₀ ^ 2 / r := by rw [div_pow, Real.sq_sqrt hr0.le]
  have hscale (t : ℝ) : t * c₀ ^ 2 / (c₀ / √r) ^ 2 = t * r := by rw [hh2]; field_simp
  refine hbound (c₀ / √r) (by positivity) hle μ {x | ‖α x‖ < s} (fun x hx ↦ ?_) hupper
    (fun x ↦ κ * r * ‖α x‖ ^ 2) q (fun x ↦ by positivity) (fun x hx ↦ ?_) hq hq2
    (by simpa only [hscale] using hqle)
  · rw [hh2, div_mul_div_cancel₀ (by positivity)]
    exact hlower x hx
  · have hx' : s ≤ ‖α x‖ := not_lt.1 hx
    rw [hscale, mul_right_comm]
    gcongr

/-- **A bound through the zeros of `α`, with a linear term.** The bound of
`TauCeti.SeibergWitten.exists_forall_le_of_neg_laplaceBeltrami_add_norm_sq_mul_le` persists when the
right side of the differential inequality contains a multiple of `q` independent of `r`: if
`-Δ q + κ r |α|² q ≤ K r + c q` wherever `q > 0`, then `q ≤ C` everywhere for `r ≥ r₀`, where `C`
and `r₀` do not depend on `r`, `μ`, `α` and `q`. No bound on `q` is assumed. -/
theorem exists_forall_le_of_neg_laplaceBeltrami_add_norm_sq_mul_le_add_mul
    [OpensMeasurableSpace M] (hE : finrank ℝ E = 4) {a b c₀ σ₀ s κ K c : ℝ} (ha : 0 < a)
    (hb : 0 ≤ b) (hc₀ : 0 < c₀) (hσ₀ : 0 < σ₀) (hs : 0 < s) (hκ : 0 < κ) (hK : 0 < K)
    (hc : 0 ≤ c) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r, r₀ ≤ r → ∀ (μ : Measure M) (α : ∀ x, V x) (q : M → ℝ),
      (∀ x, ‖α x‖ < s → ENNReal.ofReal (a / r) ≤ μ (closedBall x (c₀ / √r))) →
      (∀ x σ, c₀ / √r ≤ σ → σ ≤ σ₀ → μ (closedBall x σ) ≤ ENNReal.ofReal (b * σ ^ 2)) →
      Continuous q → (∀ x, 0 < q x → ContMDiffAt I 𝓘(ℝ) 2 q x) →
      (∀ x, 0 < q x →
        -Manifold.laplaceBeltrami I q x + κ * r * ‖α x‖ ^ 2 * q x ≤ K * r + c * q x) →
      ∀ x, q x ≤ C := by
  obtain ⟨C, hC, r₀, hr₀, hbound⟩ :=
    exists_forall_le_of_neg_laplaceBeltrami_add_norm_sq_mul_le (I := I) (V := V) hE ha hb hc₀
      hσ₀ hs hκ zero_le_one
  refine ⟨2 * C * K, by positivity, max r₀ (2 * c * C), by positivity,
    fun r hr μ α q hlower hupper hq hq2 hqle x ↦ ?_⟩
  have hr0 : 0 < r := hr₀.trans_le ((le_max_left _ _).trans hr)
  -- Normalize `q` by `K + c S / r`, where `S` is its maximum.
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn ⟨x, Set.mem_univ x⟩ hq.continuousOn
  have hmax (y : M) : q y ≤ q x₀ := hx₀ (Set.mem_univ y)
  rcases le_or_gt (q x₀) 0 with h0 | hpos
  · exact (hmax x).trans (h0.trans (by positivity))
  set t := K + c * q x₀ / r with ht_def
  have ht : 0 < t := by positivity
  have hqt : q x₀ ≤ C * t := by
    rw [← inv_mul_le_iff₀' ht]
    refine hbound r ((le_max_left _ _).trans hr) μ α (t⁻¹ • q) hlower hupper (hq.const_smul _)
      (fun y hy ↦ ?_) (fun y hy ↦ ?_) x₀
    all_goals
      have hy' : 0 < q y := pos_of_mul_pos_right hy (inv_pos.2 ht).le
    · simpa only [Pi.smul_def, smul_eq_mul, Pi.mul_def] using
        (contMDiffAt_const (I := I) (I' := 𝓘(ℝ)) (c := t⁻¹)).mul (hq2 y hy')
    · rw [Manifold.laplaceBeltrami_smul_of_contMDiffAt I _ (hq2 y hy'), Pi.smul_apply, smul_eq_mul,
        one_mul]
      have h := hqle y hy'
      have hle : K * r + c * q y ≤ t * r := by
        rw [ht_def, add_mul, div_mul_cancel₀ _ hr0.ne']
        gcongr
        exact hmax y
      calc _ = t⁻¹ * (-Manifold.laplaceBeltrami I q y + κ * r * ‖α y‖ ^ 2 * q y) := by ring
        _ ≤ t⁻¹ * (t * r) := by gcongr; exact h.trans hle
        _ = r := by rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  -- For `r ≥ 2 c C` the term with `S` is absorbed.
  have habs : C * (c * q x₀ / r) ≤ q x₀ / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hr0]
    have := (le_max_right r₀ (2 * c * C)).trans hr
    nlinarith
  rw [ht_def, mul_add] at hqt
  linarith [hmax x]

/-- **A bound through the zeros of `α`, from Taubes's differential inequality.** On a compact
Riemannian four-manifold, suppose that `-Δ q + κ r |α|² q ≤ K r` wherever `q > 0`, and that a
measure `μ` gives mass at least `a / r` to the balls of radius `c₀ / √r` about the points where
`|α| < s`. Suppose that the balls of radius `σ₀` have mass at most `m`, and that at every point `x`
the function `E(σ) = μ (closedBall x σ)` satisfies
`E(σ) ≤ (σ / 2) (1 + A σ) (1 + A₁ r^(-1/2)) E'(σ) + A₂ σ⁴` at almost every
`σ ∈ (c₀ r^(-1/2), σ₀)`. Then `q ≤ C` everywhere for `r ≥ r₀`, where `C` and `r₀` do not depend on
`r`, `μ`, `α` and `q`. -/
theorem exists_forall_le_of_neg_laplaceBeltrami_add_norm_sq_mul_le_of_ae_le
    [OpensMeasurableSpace M]
    (hE : finrank ℝ E = 4) {a A A₁ A₂ m c₀ σ₀ s κ K : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hA₁ : 0 ≤ A₁)
    (hA₂ : 0 ≤ A₂) (hm : 0 ≤ m) (hc₀ : 0 < c₀) (hσ₀ : 0 < σ₀) (hs : 0 < s) (hκ : 0 < κ)
    (hK : 0 ≤ K) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r, r₀ ≤ r → ∀ (μ : Measure M) (α : ∀ x, V x) (q : M → ℝ),
      (∀ x, ‖α x‖ < s → ENNReal.ofReal (a / r) ≤ μ (closedBall x (c₀ / √r))) →
      (∀ x, μ (closedBall x σ₀) ≤ ENNReal.ofReal m) →
      (∀ x, ∀ᵐ σ, σ ∈ Ioo (c₀ / √r) σ₀ →
        (μ (closedBall x σ)).toReal ≤ σ / 2 * (1 + A * σ) * (1 + A₁ / √r) *
          deriv (fun σ ↦ (μ (closedBall x σ)).toReal) σ + A₂ * σ ^ 4) →
      Continuous q → (∀ x, 0 < q x → ContMDiffAt I 𝓘(ℝ) 2 q x) →
      (∀ x, 0 < q x → -Manifold.laplaceBeltrami I q x + κ * r * ‖α x‖ ^ 2 * q x ≤ K * r) →
      ∀ x, q x ≤ C := by
  obtain ⟨b, hb, hupper⟩ :=
    exists_forall_measure_closedBall_le_of_ae_le (X := M) hA hA₁ hA₂ hm hc₀ hσ₀
  obtain ⟨C, hC, r₀, hr₀, hbound⟩ :=
    exists_forall_le_of_neg_laplaceBeltrami_add_norm_sq_mul_le (I := I) (V := V) hE ha hb.le hc₀
      hσ₀ hs hκ hK
  exact ⟨C, hC, max r₀ 1, by positivity, fun r hr μ α q hlower hmass hineq ↦
    hbound r ((le_max_left _ _).trans hr) μ α q hlower fun x ↦
      hupper r ((le_max_right _ _).trans hr) μ x (hmass x) (hineq x)⟩

end TauCeti.SeibergWitten
