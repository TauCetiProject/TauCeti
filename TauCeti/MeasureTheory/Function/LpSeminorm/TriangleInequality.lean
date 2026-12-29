/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Basic.ENNReal.Real
import TauCeti.MeasureTheory.Function.Lp.FiniteFamily
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pi

/-!
# `Lᵖ` bounds from a pointwise bound by two functions

If `‖f‖ ≤ A ‖g‖ + B ‖h‖` almost everywhere, then for `1 ≤ p` the Minkowski inequality gives
`‖f‖_{Lᵖ} ≤ A ‖g‖_{Lᵖ} + B ‖h‖_{Lᵖ}` (`TauCeti.eLpNorm_le_mul_add_mul_of_ae_norm_le`). This is the
`Lᵖ` step of a product rule estimate such as `‖ψ Du + Dψ ⊗ u‖_{Lᵖ}`, where only the pointwise
bound depends on the product. For `0 ≤ c`, scaling the norm of `f` by `c` scales its `Lᵖ` norm:
`‖c |f|‖_{Lᵖ} = c ‖f‖_{Lᵖ}` (`TauCeti.eLpNorm_const_mul_norm`), so for `0 ≤ R, c` the Minkowski
inequality gives `‖R |f| + c |g|‖_{Lᵖ} ≤ R ‖f‖_{Lᵖ} + c ‖g‖_{Lᵖ}`
(`TauCeti.eLpNorm_mul_norm_add_mul_norm_le`).

If `f` differs from `g` by at most `M` on a measurable set `s` and `‖g‖_{Lᵖ(s)} ≤ B`, the same
inequality gives `‖f‖_{Lᵖ(s)} ≤ μ(s)^(1/p) M + B` (`TauCeti.eLpNorm_restrict_le_of_norm_sub_le`).
This bounds a function in `Lᵖ` when it equals an `Lᵖ`-bounded function up to bounded
zeroth-order terms.

Finally, for `1 ≤ c`, a perturbation `h` with `‖h‖_{Lᵖ} ≤ c R ‖f‖_{Lᵖ}` is absorbed into the
constant of a bound `C (‖g + h‖_{Lᵖ} + R⁻¹ U)`, which becomes at most
`c C (‖g‖_{Lᵖ} + R ‖f‖_{Lᵖ} + R⁻¹ U)` (`TauCeti.mul_eLpNorm_add_le_of_eLpNorm_le`).

For every exponent `p`, including the quasi-normed range `0 < p < 1`, the `Lᵖ` seminorm is a
`ρ`-norm with `ρ = min 1 p`: `‖f + g‖_{Lᵖ} ^ ρ ≤ ‖f‖_{Lᵖ} ^ ρ + ‖g‖_{Lᵖ} ^ ρ`
(`TauCeti.eLpNorm_add_rpow_min_le`), and the same holds for finite sums when `p ≠ 0`
(`TauCeti.eLpNorm_sum_rpow_min_le`). Unlike the quasi-triangle inequality with the constant
`ENNReal.LpAddConst p`, this bound does not deteriorate when it is iterated over many summands.
That constant is at least `1` (`ENNReal.one_le_LpAddConst`). For the `Lᵖ` distance the
quasi-triangle inequality is `TauCeti.eLpNorm_sub_le_LpAddConst_mul_add`.

For every exponent `p`, the `Lᵖ` distance to a fixed function is continuous along `Lᵖ`
convergence: if `‖U - Xᵢ‖_{Lᵖ} → 0`, then `‖Xᵢ - Y‖_{Lᵖ} → ‖U - Y‖_{Lᵖ}` in `[0, ∞]`, for every
`Y` (`TauCeti.tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub`); for `p < 1` the squeeze runs on the
`ρ`-th powers. Neither side needs to be finite and no
measurability is assumed, so this applies to functions that lie in no common `Lᵖ` space.
An `Lᵖ` limit of a.e. strongly measurable functions is a.e. strongly measurable
(`TauCeti.aestronglyMeasurable_of_tendsto_eLpNorm_sub`). If two sequences tend to `0` in `Lᵖ`, so
does their sum (`TauCeti.tendsto_eLpNorm_add_of_tendsto`), by the quasi-triangle inequality.

Distances measured by the sum of an `Lᵖ` and an `L^q` seminorm, for `1 ≤ p` and `1 ≤ q`, satisfy
the triangle inequality: `‖a - c‖_{Lᵖ} + ‖f - h‖_{L^q}` is at most the sum of the corresponding
distances through `(b, g)` (`TauCeti.eLpNorm_sub_add_eLpNorm_sub_le`).

Equal summands add up without loss: `‖n • f‖_{Lᵖ} ≤ n ‖f‖_{Lᵖ}` for every normed group of values
(`TauCeti.eLpNorm_nsmul_le`).

For `1 ≤ p`, convex combinations preserve bounds on the `Lᵖ` seminorm
(`Convexity.StdSimplex.eLpNorm_sum_weights_smul_le`).

For every exponent `p`, adding a function in `Lᵖ` does not change membership in `Lᵖ`: if `g` is in
`Lᵖ`, then `f + g` and `f - g` are in `Lᵖ` exactly when `f` is
(`MeasureTheory.memLp_add_iff_memLp_left`, `MeasureTheory.memLp_sub_iff_memLp_left`), and
symmetrically `g + f` is in `Lᵖ` exactly when `f` is (`MeasureTheory.memLp_add_iff_memLp_right`).
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

/-- A convex combination of functions whose `Lᵖ` seminorm is at most `C`, for `1 ≤ p`, has `Lᵖ`
seminorm at most `C`. -/
theorem Convexity.StdSimplex.eLpNorm_sum_weights_smul_le {α E ι : Type*}
    {_ : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Convexity.StdSimplex ℝ ι) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ι → α → E} {C : ℝ≥0∞}
    (hf : ∀ i, w.weights i ≠ 0 → eLpNorm (f i) p μ ≤ C) :
    eLpNorm (w.weights.sum fun i c ↦ c • f i) p μ ≤ C := by
  calc eLpNorm (w.weights.sum fun i c ↦ c • f i) p μ
      ≤ ∑ i ∈ w.weights.support, eLpNorm (w.weights i • f i) p μ := eLpNorm_sum_le hp
    _ ≤ ∑ i ∈ w.weights.support, ENNReal.ofReal (w.weights i) * C := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (w.weights_nonneg i)]
        gcongr
        exact hf i (Finsupp.mem_support_iff.1 hi)
    _ = C := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ w.weights_nonneg i]
        have := w.total
        rw [Finsupp.sum] at this
        simp [this]

namespace ENNReal

/-- The constant `LpAddConst p` of the quasi-triangle inequality in `Lᵖ` is at least `1`. -/
theorem one_le_LpAddConst (p : ℝ≥0∞) : 1 ≤ LpAddConst p := by
  rw [LpAddConst]
  split_ifs with h
  · have h₁ : 1 < 1 / p.toReal := by
      rw [one_div, ← ENNReal.toReal_inv, ← ENNReal.toReal_one]
      exact ENNReal.toReal_strict_mono (by simpa using h.1.ne') (ENNReal.one_lt_inv.2 h.2)
    exact ENNReal.one_le_rpow one_le_two (sub_pos.2 h₁)
  · exact le_rfl

end ENNReal

namespace TauCeti

variable {α E F G : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [NormedAddCommGroup F] [NormedAddCommGroup G] {p : ℝ≥0∞}

/-- A pointwise bound by a finite sum of coordinate norms gives a bound by the sum of
spatial `Lᵖ` seminorms, for `1 ≤ p`. The two sides may take values in different spaces. -/
theorem eLpNorm_le_sum_of_ae_norm_le {ι : Type*} (hp : 1 ≤ p) (s : Finset ι)
    {f : α → F} {g : ι → α → E} (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ ∑ i ∈ s, ‖g i ω‖) :
    eLpNorm f p μ ≤ ∑ i ∈ s, eLpNorm (g i) p μ := by
  by_cases htop : ∑ i ∈ s, eLpNorm (g i) p μ = ∞
  · exact htop.symm ▸ le_top
  have : Fact (1 ≤ p) := ⟨hp⟩
  exact (eLpNorm_mono_ae_real hf h).trans (eLpNorm_sum_norm_le s fun i hi ↦
    aestronglyMeasurable_of_eLpNorm_ne_top (ENNReal.sum_ne_top.mp htop i hi))

/-- For `1 ≤ p`, if a continuous map changes by at most the sum of the coordinate errors
along two measurable families almost everywhere, its spatial `Lᵖ` error is bounded by the
sum of their `Lᵖ` errors. -/
theorem eLpNorm_comp_sub_comp_le_sum {ι : Type*} [Fintype ι] (hp : 1 ≤ p)
    {Φ : (ι → E) → F} (hΦ : Continuous Φ) (d e : ι → α → E)
    (hd : ∀ i, AEStronglyMeasurable (d i) μ) (he : ∀ i, AEStronglyMeasurable (e i) μ)
    (h : ∀ᵐ ω ∂μ, ‖Φ (fun i ↦ d i ω) - Φ (fun i ↦ e i ω)‖ ≤ ∑ i, ‖d i ω - e i ω‖) :
    eLpNorm (fun ω ↦ Φ (fun i ↦ d i ω) - Φ (fun i ↦ e i ω)) p μ ≤
      ∑ i, eLpNorm (d i - e i) p μ := by
  exact eLpNorm_le_sum_of_ae_norm_le hp Finset.univ (g := fun i ↦ d i - e i)
    ((hΦ.comp_aestronglyMeasurable (.of_eval hd)).sub
      (hΦ.comp_aestronglyMeasurable (.of_eval he))) h

/-- The `Lᵖ` error between two differences is bounded by the sum of their endpoint
errors, for `1 ≤ p`. No measurability assumptions are needed. -/
theorem eLpNorm_sub_sub_le (hp : 1 ≤ p) (f g u v : α → E) :
    eLpNorm ((f - u) - (g - v)) p μ ≤
      eLpNorm (f - g) p μ + eLpNorm (u - v) p μ := by
  rw [sub_sub_sub_comm]
  exact eLpNorm_sub_le hp

/-- The `Lᵖ` seminorm of a difference changes by at most the sum of the endpoint errors,
for `1 ≤ p`. -/
theorem eLpNorm_sub_le_add_endpoint_errors (hp : 1 ≤ p) (f g u v : α → E) :
    eLpNorm (f - u) p μ ≤ eLpNorm (g - v) p μ +
      (eLpNorm (f - g) p μ + eLpNorm (u - v) p μ) := by
  have he : f - u = (g - v) + ((f - u) - (g - v)) := (add_sub_cancel _ _).symm
  calc
    _ ≤ eLpNorm (g - v) p μ + eLpNorm ((f - u) - (g - v)) p μ := by
      conv_lhs => rw [he]
      exact eLpNorm_add_le hp
    _ ≤ _ := add_le_add le_rfl (eLpNorm_sub_sub_le hp f g u v)

/-- Transfer a seminorm estimate between two pairs of approximating functions. Errors `δ`
in the input and `η` in the output enlarge the bound by `C * δ + η`, for `1 ≤ p`. -/
theorem eLpNorm_le_mul_add_of_approx (hp : 1 ≤ p) {f g : α → E} {u v : α → F}
    {C δ η : ℝ≥0∞} (huv : eLpNorm (u - v) p μ ≤ δ)
    (hfg : eLpNorm (f - g) p μ ≤ η) (hg : eLpNorm g p μ ≤ C * eLpNorm v p μ) :
    eLpNorm f p μ ≤ C * eLpNorm u p μ + C * δ + η := by
  have hv := eLpNorm_sub_le (f := u) (g := u - v) (μ := μ) hp
  rw [sub_sub_cancel] at hv
  have hf := eLpNorm_add_le (f := f - g) (g := g) (μ := μ) hp
  rw [sub_add_cancel] at hf
  calc
    _ ≤ η + C * eLpNorm v p μ := hf.trans (add_le_add hfg hg)
    _ ≤ η + C * (eLpNorm u p μ + δ) :=
      add_le_add le_rfl (mul_le_mul' le_rfl (hv.trans (add_le_add le_rfl huv)))
    _ = _ := by ring

/-- If `‖f‖ ≤ A ‖g‖ + B ‖h‖` almost everywhere, then for `1 ≤ p`,
`‖f‖_{Lᵖ} ≤ A ‖g‖_{Lᵖ} + B ‖h‖_{Lᵖ}`. -/
theorem eLpNorm_le_mul_add_mul_of_ae_norm_le (hp : 1 ≤ p) {f : α → E} {g : α → F} {h : α → G}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hh : AEStronglyMeasurable h μ) {A B : ℝ≥0}
    (hfgh : ∀ᵐ x ∂μ, ‖f x‖ ≤ A * ‖g x‖ + B * ‖h x‖) :
    eLpNorm f p μ ≤ A * eLpNorm g p μ + B * eLpNorm h p μ := by
  calc eLpNorm f p μ ≤ eLpNorm ((A : ℝ) • (fun x ↦ ‖g x‖) + (B : ℝ) • fun x ↦ ‖h x‖) p μ :=
        eLpNorm_mono_ae_real hf hfgh
    _ ≤ eLpNorm ((A : ℝ) • fun x ↦ ‖g x‖) p μ + eLpNorm ((B : ℝ) • fun x ↦ ‖h x‖) p μ :=
        eLpNorm_add_le hp
    _ = A * eLpNorm g p μ + B * eLpNorm h p μ := by
        rw [eLpNorm_const_smul, eLpNorm_const_smul, eLpNorm_norm _ hg, eLpNorm_norm _ hh]
        simp

/-- **Scaling the norm of a function.** For `0 ≤ c`, the `Lᵖ` norm of `x ↦ c ‖f x‖` is
`c ‖f‖_{Lᵖ}`. -/
theorem eLpNorm_const_mul_norm {c : ℝ} (hc : 0 ≤ c) {f : α → E}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x ↦ c * ‖f x‖) p μ = ENNReal.ofReal c * eLpNorm f p μ := by
  have hcf : (fun x ↦ c * ‖f x‖) = c • fun x ↦ ‖f x‖ := funext fun _ ↦ (smul_eq_mul _ _).symm
  rw [hcf, eLpNorm_const_smul, eLpNorm_norm f hf, Real.eNorm_of_nonneg hc]

/-- For `1 ≤ p` and `0 ≤ R, c`, the `Lᵖ` norm of `x ↦ R ‖f x‖ + c ‖g x‖` is at most
`R ‖f‖_{Lᵖ} + c ‖g‖_{Lᵖ}`. -/
theorem eLpNorm_mul_norm_add_mul_norm_le (hp : 1 ≤ p) {R c : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c)
    {f : α → E} {g : α → F} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x ↦ R * ‖f x‖ + c * ‖g x‖) p μ ≤
      ENNReal.ofReal R * eLpNorm f p μ + ENNReal.ofReal c * eLpNorm g p μ := by
  refine (eLpNorm_add_le hp).trans_eq ?_
  rw [eLpNorm_const_mul_norm hR hf, eLpNorm_const_mul_norm hc hg]

/-- **`Lᵖ` bounds up to a bounded error.** Let `1 ≤ p` and let `s` be measurable. If
`‖f - g‖ ≤ M` on `s` and `‖g‖_{Lᵖ(s)} ≤ B`, then `‖f‖_{Lᵖ(s)} ≤ μ(s)^(1/p) M + B`. -/
theorem eLpNorm_restrict_le_of_norm_sub_le (hp : 1 ≤ p) {s : Set α} (hs : MeasurableSet s)
    {f g : α → E} (hf : AEStronglyMeasurable f (μ.restrict s)) {M : ℝ} {B : ℝ≥0}
    (hM : ∀ x ∈ s, ‖f x - g x‖ ≤ M) (hB : eLpNorm g p (μ.restrict s) ≤ B) :
    eLpNorm f p (μ.restrict s) ≤ μ s ^ p.toReal⁻¹ * ENNReal.ofReal M + B := by
  have hg : AEStronglyMeasurable g (μ.restrict s) :=
    aestronglyMeasurable_of_eLpNorm_ne_top (hB.trans_lt ENNReal.coe_lt_top).ne
  -- Split `f` as the bounded `f - g` plus `g`.
  calc eLpNorm f p (μ.restrict s) = eLpNorm ((f - g) + g) p (μ.restrict s) := by
        rw [sub_add_cancel]
    _ ≤ eLpNorm (f - g) p (μ.restrict s) + eLpNorm g p (μ.restrict s) := eLpNorm_add_le hp
    _ ≤ μ s ^ p.toReal⁻¹ * ENNReal.ofReal M + B := by
      refine add_le_add ((eLpNorm_le_of_ae_bound (hf.sub hg) ((ae_restrict_iff' hs).2
        (Eventually.of_forall hM))).trans_eq ?_) hB
      rw [Measure.restrict_apply_univ]

/-- **Absorbing a bounded perturbation into the constant.** Let `1 ≤ p` and `1 ≤ c`. If
`‖h‖_{Lᵖ} ≤ c R ‖f‖_{Lᵖ}`, then `C (‖g + h‖_{Lᵖ} + R⁻¹ U) ≤ c C (‖g‖_{Lᵖ} + R ‖f‖_{Lᵖ} + R⁻¹ U)`. -/
theorem mul_eLpNorm_add_le_of_eLpNorm_le (hp1 : 1 ≤ p) {R : ℝ} (C c : ℝ≥0) (hc1 : 1 ≤ c)
    {g h : α → E} {f : α → F} {U : ℝ≥0∞}
    (hh : eLpNorm h p μ ≤ ENNReal.ofReal (c * R) * eLpNorm f p μ) :
    (C : ℝ≥0∞) * (eLpNorm (fun x => g x + h x) p μ + ENNReal.ofReal R⁻¹ * U) ≤
      ((C * c : ℝ≥0) : ℝ≥0∞) *
        (eLpNorm g p μ + ENNReal.ofReal R * eLpNorm f p μ + ENNReal.ofReal R⁻¹ * U) := by
  have hc1' : (1 : ℝ≥0∞) ≤ c := ENNReal.one_le_coe_iff.2 hc1
  rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal] at hh
  calc (C : ℝ≥0∞) * (eLpNorm (fun x => g x + h x) p μ + ENNReal.ofReal R⁻¹ * U)
      ≤ C * (c * eLpNorm g p μ + c * (ENNReal.ofReal R * eLpNorm f p μ) +
          c * (ENNReal.ofReal R⁻¹ * U)) := by
        refine mul_le_mul_right (add_le_add ?_ (le_mul_of_one_le_left' hc1')) _
        refine (eLpNorm_add_le (f := g) (g := h) hp1).trans ?_
        rw [← mul_assoc]
        exact add_le_add (le_mul_of_one_le_left' hc1') hh
    _ = ((C * c : ℝ≥0) : ℝ≥0∞) *
          (eLpNorm g p μ + ENNReal.ofReal R * eLpNorm f p μ + ENNReal.ofReal R⁻¹ * U) := by
        rw [ENNReal.coe_mul]
        ring

/-- **The `ρ`-triangle inequality** for the `Lᵖ` seminorm, `ρ = min 1 p`: for every exponent `p`,
`‖f + g‖_{Lᵖ} ^ ρ ≤ ‖f‖_{Lᵖ} ^ ρ + ‖g‖_{Lᵖ} ^ ρ`. For `1 ≤ p` this is Minkowski's inequality, and
for `p < 1`, where the `Lᵖ` seminorm is only a quasi-seminorm, it is the integrated form of
`(a + b) ^ p ≤ a ^ p + b ^ p`. -/
theorem eLpNorm_add_rpow_min_le (f g : α → E) :
    eLpNorm (f + g) p μ ^ (min 1 p).toReal ≤
      eLpNorm f p μ ^ (min 1 p).toReal + eLpNorm g p μ ^ (min 1 p).toReal := by
  rcases le_or_gt 1 p with hp1 | hp1
  · simpa [min_eq_left hp1] using eLpNorm_add_le hp1
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  have hpt : p ≠ ∞ := hp1.ne_top
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [min_eq_right hp1.le]
  by_cases hf : AEStronglyMeasurable f μ
  · by_cases hg : AEStronglyMeasurable g μ
    · -- Raised to the power `p`, the three seminorms are the integrals of `‖·‖ₑ ^ p`.
      have hpow {k : α → E} (hk : AEStronglyMeasurable k μ) :
          eLpNorm k p μ ^ p.toReal = ∫⁻ x, ‖k x‖ₑ ^ p.toReal ∂μ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hk, ← ENNReal.rpow_mul,
          one_div_mul_cancel hr.ne', ENNReal.rpow_one]
      rw [hpow hf, hpow hg, hpow (hf.add hg), ← lintegral_add_left' (hf.eNorm.pow_const _)]
      refine lintegral_mono fun x ↦ ?_
      calc ‖(f + g) x‖ₑ ^ p.toReal ≤ (‖f x‖ₑ + ‖g x‖ₑ) ^ p.toReal := by
            gcongr
            exact eNorm_add_le _ _
        _ ≤ ‖f x‖ₑ ^ p.toReal + ‖g x‖ₑ ^ p.toReal :=
            ENNReal.rpow_add_le_add_rpow _ _ hr.le (ENNReal.toReal_le_of_le_ofReal zero_le_one
              (by simpa using hp1.le))
    · simp [eLpNorm_of_not_aestronglyMeasurable hg, ENNReal.top_rpow_of_pos hr]
  · simp [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.top_rpow_of_pos hr]

/-- **The `ρ`-triangle inequality for finite sums**, `ρ = min 1 p`: for `p ≠ 0`,
`‖∑ i ∈ s, f i‖_{Lᵖ} ^ ρ ≤ ∑ i ∈ s, ‖f i‖_{Lᵖ} ^ ρ`. -/
theorem eLpNorm_sum_rpow_min_le (hp : p ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → α → E) :
    eLpNorm (∑ i ∈ s, f i) p μ ^ (min 1 p).toReal ≤
      ∑ i ∈ s, eLpNorm (f i) p μ ^ (min 1 p).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos (ENNReal.toReal_min_one_pos hp)]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (eLpNorm_add_rpow_min_le _ _).trans (add_le_add_right ih _)

/-- **The quasi-triangle inequality for the `Lᵖ` distance**, through an intermediate function `g`:
`‖f - h‖_{Lᵖ} ≤ K (‖f - g‖_{Lᵖ} + ‖g - h‖_{Lᵖ})` with `K = ENNReal.LpAddConst p`, for every exponent
`p`. -/
theorem eLpNorm_sub_le_LpAddConst_mul_add (p : ℝ≥0∞) (f g h : α → E) :
    eLpNorm (f - h) p μ ≤
      ENNReal.LpAddConst p * (eLpNorm (f - g) p μ + eLpNorm (g - h) p μ) := by
  simpa only [sub_add_sub_cancel] using eLpNorm_add_le' (f := f - g) (g := g - h) (μ := μ) p

/-- A limit in `Lᵖ` of a.e. strongly measurable functions is a.e. strongly measurable,
for every exponent `p`, along any nontrivial filter. -/
theorem aestronglyMeasurable_of_tendsto_eLpNorm_sub {ι : Type*} {l : Filter ι} [l.NeBot]
    {X : ι → α → E} {u : α → E} (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (h : Tendsto (fun i ↦ eLpNorm (X i - u) p μ) l (𝓝 0)) :
    AEStronglyMeasurable u μ := by
  obtain ⟨i, hi⟩ := (h.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  simpa only [sub_sub_cancel] using
    (hX i).sub (aestronglyMeasurable_of_eLpNorm_lt_top hi)

/-- **Continuity of the `Lᵖ` distance.** If `‖U - Xᵢ‖_{Lᵖ} → 0`, then
`‖Xᵢ - Y‖_{Lᵖ} → ‖U - Y‖_{Lᵖ}` in `[0, ∞]`, for every exponent `p`. -/
theorem tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub {ι : Type*} {l : Filter ι}
    {X : ι → α → E} {U Y : α → E} (h : Tendsto (fun i ↦ eLpNorm (U - X i) p μ) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (X i - Y) p μ) l (𝓝 (eLpNorm (U - Y) p μ)) := by
  rcases eq_or_ne p 0 with rfl | hp
  · -- For `p = 0` the seminorm is `0` or `∞` according to measurability, and `U - Xᵢ` is
    -- eventually measurable, so `Xᵢ - Y` is measurable exactly when `U - Y` is.
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with i hi
    have hm : AEStronglyMeasurable (U - X i) μ := by
      by_contra hm
      simp [eLpNorm_of_not_aestronglyMeasurable hm] at hi
    by_cases hY : AEStronglyMeasurable (U - Y) μ
    · rw [eLpNorm_exponent_zero hY, eLpNorm_exponent_zero (by simpa using hm.neg.add hY)]
    · have hXY : ¬AEStronglyMeasurable (X i - Y) μ := fun hXY ↦
        hY (by simpa only [sub_add_sub_cancel] using hm.add hXY)
      rw [eLpNorm_of_not_aestronglyMeasurable hY, eLpNorm_of_not_aestronglyMeasurable hXY]
  -- Squeeze the `ρ`-th powers, `ρ = min 1 p`, which satisfy the triangle inequality.
  set ρ := (min 1 p).toReal
  have hρ : 0 < ρ := ENNReal.toReal_min_one_pos hp
  have h' : Tendsto (fun i ↦ eLpNorm (U - X i) p μ ^ ρ) l (𝓝 0) := by
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hρ] using
      ((ENNReal.continuous_rpow_const (y := ρ)).tendsto 0).comp h
  have key : Tendsto (fun i ↦ eLpNorm (X i - Y) p μ ^ ρ) l (𝓝 (eLpNorm (U - Y) p μ ^ ρ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun i ↦ eLpNorm (U - Y) p μ ^ ρ - eLpNorm (U - X i) p μ ^ ρ)
      (h := fun i ↦ eLpNorm (U - X i) p μ ^ ρ + eLpNorm (U - Y) p μ ^ ρ) ?_ ?_ (fun i ↦ ?_)
      (fun i ↦ ?_)
    · simpa using ENNReal.Tendsto.sub tendsto_const_nhds h' (Or.inr ENNReal.zero_ne_top)
    · simpa using h'.add (tendsto_const_nhds (x := eLpNorm (U - Y) p μ ^ ρ))
    · rw [tsub_le_iff_left]
      calc eLpNorm (U - Y) p μ ^ ρ = eLpNorm ((U - X i) + (X i - Y)) p μ ^ ρ := by
            rw [sub_add_sub_cancel]
        _ ≤ _ := eLpNorm_add_rpow_min_le _ _
    · calc eLpNorm (X i - Y) p μ ^ ρ = eLpNorm (-(U - X i) + (U - Y)) p μ ^ ρ := by
            congr 2; abel
        _ ≤ eLpNorm (-(U - X i)) p μ ^ ρ + eLpNorm (U - Y) p μ ^ ρ := eLpNorm_add_rpow_min_le _ _
        _ = _ := by rw [eLpNorm_neg]
  simpa [Function.comp_def, ENNReal.rpow_rpow_inv hρ.ne'] using
    ((ENNReal.continuous_rpow_const (y := ρ⁻¹)).tendsto _).comp key

/-- **Sums of `Lᵖ`-null sequences are `Lᵖ`-null.** If `‖f j‖_{Lᵖ} → 0` and `‖g j‖_{Lᵖ} → 0`, then
`‖f j + g j‖_{Lᵖ} → 0`, for every exponent `p`, by the quasi-triangle inequality. -/
theorem tendsto_eLpNorm_add_of_tendsto {ι : Type*} {l : Filter ι} {f g : ι → α → E}
    (hf : Tendsto (fun j ↦ eLpNorm (f j) p μ) l (𝓝 0))
    (hg : Tendsto (fun j ↦ eLpNorm (g j) p μ) l (𝓝 0)) :
    Tendsto (fun j ↦ eLpNorm (f j + g j) p μ) l (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul (hf.add hg) (Or.inr (ENNReal.LpAddConst_lt_top p).ne)
  rw [add_zero, mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun _ ↦ eLpNorm_add_le' p

/-- **The triangle inequality for a sum of two seminorm distances.** For `1 ≤ p` and `1 ≤ q`,
the distance `‖a - c‖_{Lᵖ} + ‖f - h‖_{L^q}` between the pairs `(a, f)` and `(c, h)` is at most the
sum of the distances from `(a, f)` to `(b, g)` and from `(b, g)` to `(c, h)`. -/
theorem eLpNorm_sub_add_eLpNorm_sub_le {q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (a b c : α → E)
    (f g h : α → F) :
    eLpNorm (a - c) p μ + eLpNorm (f - h) q μ ≤
      (eLpNorm (a - b) p μ + eLpNorm (f - g) q μ) +
        (eLpNorm (b - c) p μ + eLpNorm (g - h) q μ) := by
  rw [add_add_add_comm, ← sub_add_sub_cancel a b c, ← sub_add_sub_cancel f g h]
  exact add_le_add (eLpNorm_add_le hp) (eLpNorm_add_le hq)

/-- A multiple `n • f` has `Lᵖ` seminorm at most `n ‖f‖_{Lᵖ}`, for every exponent `p` and every
normed group of values. -/
theorem eLpNorm_nsmul_le (n : ℕ) (f : α → E) : eLpNorm (n • f) p μ ≤ n * eLpNorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := n) (hf.const_smul n)
      (Filter.Eventually.of_forall fun x ↦ nnNorm_nsmul_le) p).trans_eq ?_
    rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_natCast]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top (by simpa)]
    exact le_top

end TauCeti

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] {p : ℝ≥0∞}
  {f g : α → E}

/-- If `g` is in `Lᵖ`, then `f + g` is in `Lᵖ` exactly when `f` is, for every exponent `p`.
See `memLp_add_iff_memLp_left'` for the pointwise form `fun x ↦ f x + g x`. -/
theorem memLp_add_iff_memLp_left (hg : MemLp g p μ) : MemLp (f + g) p μ ↔ MemLp f p μ :=
  ⟨fun h ↦ by simpa using h.sub hg, fun hf ↦ hf.add hg⟩

/-- If `g` is in `Lᵖ`, then `fun x ↦ f x + g x` is in `Lᵖ` exactly when `f` is.
See `memLp_add_iff_memLp_left` for the form `f + g`. -/
theorem memLp_add_iff_memLp_left' (hg : MemLp g p μ) :
    MemLp (fun x ↦ f x + g x) p μ ↔ MemLp f p μ :=
  memLp_add_iff_memLp_left hg

/-- If `g` is in `Lᵖ`, then `g + f` is in `Lᵖ` exactly when `f` is, for every exponent `p`.
See `memLp_add_iff_memLp_right'` for the pointwise form `fun x ↦ g x + f x`. -/
theorem memLp_add_iff_memLp_right (hg : MemLp g p μ) : MemLp (g + f) p μ ↔ MemLp f p μ := by
  rw [add_comm, memLp_add_iff_memLp_left hg]

/-- If `g` is in `Lᵖ`, then `fun x ↦ g x + f x` is in `Lᵖ` exactly when `f` is.
See `memLp_add_iff_memLp_right` for the form `g + f`. -/
theorem memLp_add_iff_memLp_right' (hg : MemLp g p μ) :
    MemLp (fun x ↦ g x + f x) p μ ↔ MemLp f p μ :=
  memLp_add_iff_memLp_right hg

/-- If `g` is in `Lᵖ`, then `f - g` is in `Lᵖ` exactly when `f` is, for every exponent `p`.
See `memLp_sub_iff_memLp_left'` for the pointwise form `fun x ↦ f x - g x`. -/
theorem memLp_sub_iff_memLp_left (hg : MemLp g p μ) : MemLp (f - g) p μ ↔ MemLp f p μ := by
  rw [sub_eq_add_neg, memLp_add_iff_memLp_left hg.neg]

/-- If `g` is in `Lᵖ`, then `fun x ↦ f x - g x` is in `Lᵖ` exactly when `f` is.
See `memLp_sub_iff_memLp_left` for the form `f - g`. -/
theorem memLp_sub_iff_memLp_left' (hg : MemLp g p μ) :
    MemLp (fun x ↦ f x - g x) p μ ↔ MemLp f p μ :=
  memLp_sub_iff_memLp_left hg

/-- If `g` is in `Lᵖ`, then `g - f` is in `Lᵖ` exactly when `f` is, for every exponent `p`.
See `memLp_sub_iff_memLp_right'` for the pointwise form `fun x ↦ g x - f x`. -/
theorem memLp_sub_iff_memLp_right (hg : MemLp g p μ) : MemLp (g - f) p μ ↔ MemLp f p μ := by
  rw [sub_eq_add_neg, memLp_add_iff_memLp_right hg, memLp_neg_iff]

/-- If `g` is in `Lᵖ`, then `fun x ↦ g x - f x` is in `Lᵖ` exactly when `f` is.
See `memLp_sub_iff_memLp_right` for the form `g - f`. -/
theorem memLp_sub_iff_memLp_right' (hg : MemLp g p μ) :
    MemLp (fun x ↦ g x - f x) p μ ↔ MemLp f p μ :=
  memLp_sub_iff_memLp_right hg

end MeasureTheory
