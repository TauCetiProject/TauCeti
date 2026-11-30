/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Boundary.GradientLp
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.PDE.Ellipticity.Perturbation
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.Boundary.VariableCoefficientDecay
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.FlatBoundary
import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Regularity
import TauCeti.Analysis.Sobolev.W1p.Convex
import TauCeti.Analysis.Sobolev.W1p.HyperplaneReflection
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.Topology.MetricSpace.Holder

/-!
# `W^{1,p}` regularity up to a flat boundary portion

Let `H = {x | c₀ < ⟪x, ν⟫}` be an open half-space of `ℝ^{n+1}`, let `y₀` lie on its boundary
hyperplane, and let `Ω` be open with `Ω ∩ B(y₀, 2R) = H ∩ B(y₀, 2R)`, so that inside `B(y₀, 2R)`
the boundary of `Ω` is flat. Let `u ∈ H¹(Ω)` solve

`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`

and vanish on the flat boundary portion, for coefficients `a` within a small `δ` of a constant
elliptic matrix `A` on `Ω ∩ B(y₀, R)`. This file proves that `G ∈ Lᵖ(Ω ∩ B(y₀, R))`, `2 < p < ∞`,
implies `∇u ∈ Lᵖ(Ω ∩ B(y₀, θR))`, with

`‖∇u‖_{Lᵖ(Ω ∩ B(y₀, θR))} ≤`
`  C (‖G‖_{Lᵖ(Ω ∩ B(y₀, R))} + |B(y₀, R)|^(1/p - 1/2) ‖∇u‖_{L²(Ω ∩ B(y₀, R))})`

(`TauCeti.PDE.exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le`), where `C`, `δ` and
`θ` depend only on `n`, `p` and the ellipticity constants of `A`. The local estimate near a flat
boundary portion, `TauCeti.PDE.exists_eLpNorm_gradient_inter_ball_le_eLpNorm_two_of_norm_sub_le`,
is an a priori estimate: it assumes `u, ∇u ∈ Lᵖ(Ω ∩ B(y₀, R))` and bounds the norm. Here only
`u ∈ H¹(Ω)` is assumed, and the integrability of `∇u` is a conclusion. For coefficients continuous
up to the boundary, `A` can be their value at `y₀` and `R` small. This is the boundary counterpart
of the interior regularity theorem
`TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le`, and the step that a
covering argument needs to turn the a priori `W^{1,p}` estimate of the Dirichlet problem on a
domain with `C¹` boundary into a regularity theorem.

## The argument

The argument is that of the interior theorem, with the Schauder estimate up to a flat boundary in
place of the interior one.

* **Extension.** A cutoff extends `u` by zero to `w ∈ H¹(B(y₀, R))` vanishing off `H` and solving
  the equation in the half-ball `D = B(y₀, R) ∩ H`
  (`TauCeti.PDE.exists_w1p_ball_forall_energyFormH1_eq`).
* **Mollified coefficients and data.** Replace `a` by `A` off `D`; the resulting field `a'` is
  within `δ` of `A` everywhere, hence uniformly elliptic. Its mollifications `aₖ` are smooth, stay
  within `δ` of `A` (`TauCeti.PDE.norm_matrixBilinearForm_mollifiedCoeff_sub_le`) and converge to
  `a'` almost everywhere. The data `Gₖ` are mollifications of `G` cut off outside `D`.
* **Approximate solutions.** Let `uₖ` solve `-∂ᵢ(aₖⁱʲ ∂ⱼuₖ) = -div Gₖ` in `D` with the boundary
  values of `w`, so `uₖ - w ∈ H¹₀(D)` and `uₖ → w` in `H¹(D)`
  (`TauCeti.PDE.exists_sub_mem_w1p0Submodule_forall_energyFormH1_eq_and_tendsto`). Then `wₖ`,
  `w` minus the zero extension of `w - uₖ`, lies in `H¹(B(y₀, R))`, vanishes off `H` and agrees
  with `uₖ` on `D` (`TauCeti.PDE.exists_restrictL_eq_of_sub_mem_w1p0Submodule`).
* **A priori integrability.** The coefficients and data of the approximate problems are Hölder, so
  the Schauder estimate up to a flat boundary (in the `TauCeti.PDE` namespace,
  `exists_holderOnWith_preciseRepresentative_restrict_gradient_of_holderOnWith_matrixBilinearForm`)
  bounds `∇wₖ` on `B(y₀, R/2) ∩ H`; off `H` it vanishes, so `wₖ` is Lipschitz there. Hence the
  a priori estimate on the half-ball (`TauCeti.PDE.exists_eLpNorm_gradient_ball_inter_le`) applies
  to `wₖ` on `B(y₀, R/2)`, with constants independent of `k`.
* **Passing to the limit.** Along a subsequence `∇uₖ → ∇w` almost everywhere on `D`, and Fatou's
  lemma carries the estimates to `w`, hence to `u`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate Studies
  in Mathematics 96, American Mathematical Society, 2008 (`Lᵖ` theory of divergence-form equations
  in half-spaces).
* G. Di Fazio, *Lᵖ estimates for divergence form elliptic equations with discontinuous
  coefficients*, Boll. Un. Mat. Ital. A (7) **10** (1996), 409–420.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace InnerProductSpace
open scoped Distributions ENNReal Gradient NNReal Topology

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- The pairing of an `L²` field with a weak gradient is the integral of the pointwise inner
product. -/
private theorem inner_toLp_gradient_eq_setIntegral {U : Opens E} {G : E → E}
    (hG : MemLp (fun x => G x - 0) 2 (volume.restrict (U : Set E))) (v : W1p volume U 2) :
    ⟪hG.toLp, W1p.gradient v⟫_ℝ = ∫ x in U, ⟪G x, W1p.gradient v x⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hG.coeFn_toLp] with x hx
  rw [hx, sub_zero]

/-- **Hölder coefficients and data give a bounded gradient up to a flat boundary.** Let
`w ∈ H¹(B(y₀, R))` vanish off `H = {x | c₀ < ⟪x, ν⟫}` and solve `-∂ᵢ(bⁱʲ ∂ⱼw) = -div K` weakly in
`B(y₀, R) ∩ H`, with `b` uniformly elliptic and `b`, `K` Hölder on the ball. Then `∇w` is
essentially bounded on every smaller concentric ball: on `H` by the Schauder estimate up to the
flat boundary, and off `H` it vanishes. -/
private theorem exists_ae_norm_gradient_le_of_holderOnWith_of_halfSpace {H : Opens E}
    {ν y₀ : E} {c₀ R r lam Lam : ℝ} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hr : 0 < r)
    (hrR : r < R) {b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hell : UniformlyEllipticOn univ b lam Lam)
    (hb : ∃ K, HolderOnWith K 2⁻¹ (fun x => matrixBilinearForm (b x)) (ball y₀ R))
    {K : E → E} (hK : ∃ C, HolderOnWith C 2⁻¹ K (ball y₀ R))
    {w : W1p volume (⟨ball y₀ R, isOpen_ball⟩ : Opens E) 2}
    (hw0 : ∀ᵐ x ∂volume.restrict (ball y₀ R), x ∉ H → W1p.value w x = 0)
    (hw : ∀ φ : 𝓓((⟨ball y₀ R, isOpen_ball⟩ : Opens E) ⊓ H, ℝ),
      energyFormH1 b 0 0 (W1p.restrictL inf_le_left w) (W1p.ofTestFunctionₗ volume _ 2 φ) =
        ∫ x in (⟨ball y₀ R, isOpen_ball⟩ : Opens E) ⊓ H, ⟪K x, ∇ (φ : E → ℝ) x⟫_ℝ) :
    ∃ M : ℝ≥0, ∀ᵐ x ∂volume.restrict (ball y₀ r), ‖W1p.gradient w x‖ ≤ M := by
  set S := closedBall y₀ r ∩ {x : E | c₀ ≤ ⟪x, ν⟫_ℝ}
  have hthick : thickening (R - r) S ⊆ ball y₀ R :=
    (thickening_subset_of_subset _ inter_subset_left).trans (by
      rw [thickening_closedBall (by linarith) hr.le, sub_add_cancel])
  obtain ⟨Kb, hKb⟩ := hb
  obtain ⟨KK, hKK⟩ := hK
  obtain ⟨C, -, hC⟩ :=
    exists_holderOnWith_preciseRepresentative_restrict_gradient_of_holderOnWith_matrixBilinearForm
      (n := n) (α := 2⁻¹) (by norm_num) (by norm_num) (lam := lam) (Lam := Lam)
      (M := Kb * (R - r) ^ ((2⁻¹ : ℝ≥0) : ℝ))
  -- The precise representative of `∇w` on `H` is Hölder, hence bounded, on `S`.
  have hP := hC (U := ⟨ball y₀ R, isOpen_ball⟩) (u := w) (S := S) (R := R - r) hν hH
    (fun x hx => hx.2) (hell.mono_set (subset_univ _)) (hKb.mono hthick) (hKK.mono hthick) le_rfl
    hw0 hw (by linarith) hthick
  obtain ⟨M, hM⟩ :=
    (hP.isBounded_image (isBounded_closedBall.subset inter_subset_left)).exists_norm_le
  have hsubR : ball y₀ r ⊆ ball y₀ R := ball_subset_ball hrR.le
  have hgH : ∀ᵐ x ∂volume.restrict (ball y₀ r), x ∈ (H : Set E) → ‖W1p.gradient w x‖ ≤ M := by
    rw [← ae_restrict_iff' H.isOpen.measurableSet,
      Measure.restrict_restrict H.isOpen.measurableSet, inter_comm]
    filter_upwards [W1p.gradient_ae_eq_preciseRepresentative_restrict w isOpen_ball
      (inter_subset_left.trans hsubR), ae_restrict_mem (measurableSet_ball.inter
        H.isOpen.measurableSet)] with x hx hxm
    rw [hx]
    exact hM _ (mem_image_of_mem _ ⟨ball_subset_closedBall hxm.1, ((hH x).1 hxm.2).le⟩)
  -- Off `H` the gradient vanishes: below the hyperplane, and the hyperplane is null.
  have hg0 : ∀ᵐ x ∂volume.restrict (ball y₀ R), x ∉ H → W1p.gradient w x = 0 := by
    filter_upwards [W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_inner_lt hH hw0,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1
        (Measure.addHaar_setOf_inner_eq volume hν c₀))] with x h1 h2 hx
    exact h1 (lt_of_le_of_ne (not_lt.1 fun h => hx ((hH x).2 h)) h2)
  refine ⟨M.toNNReal, ?_⟩
  filter_upwards [hgH, ae_restrict_of_ae_restrict_of_subset hsubR hg0] with x h1 h2
  by_cases hxH : x ∈ H
  · exact (h1 hxH).trans (Real.le_coe_toNNReal M)
  · rw [h2 hxH, norm_zero]
    exact NNReal.coe_nonneg _

/-- **Hölder coefficients and data give bounded solutions up to a flat boundary.** In the
setting of `exists_ae_norm_gradient_le_of_holderOnWith_of_halfSpace`, the value and the gradient
of `w` lie in every `L^q` on `B(y₀, R/2)`: with a bounded gradient, `w` is Lipschitz there. -/
private theorem memLp_value_and_memLp_gradient_ball_half_of_holderOnWith_of_halfSpace
    {H : Opens E} {ν y₀ : E} {c₀ R lam Lam : ℝ} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (hR : 0 < R) {b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hell : UniformlyEllipticOn univ b lam Lam)
    (hb : ∃ K, HolderOnWith K 2⁻¹ (fun x => matrixBilinearForm (b x)) (ball y₀ R))
    {K : E → E} (hK : ∃ C, HolderOnWith C 2⁻¹ K (ball y₀ R))
    {w : W1p volume (⟨ball y₀ R, isOpen_ball⟩ : Opens E) 2}
    (hw0 : ∀ᵐ x ∂volume.restrict (ball y₀ R), x ∉ H → W1p.value w x = 0)
    (hw : ∀ φ : 𝓓((⟨ball y₀ R, isOpen_ball⟩ : Opens E) ⊓ H, ℝ),
      energyFormH1 b 0 0 (W1p.restrictL inf_le_left w) (W1p.ofTestFunctionₗ volume _ 2 φ) =
        ∫ x in (⟨ball y₀ R, isOpen_ball⟩ : Opens E) ⊓ H, ⟪K x, ∇ (φ : E → ℝ) x⟫_ℝ)
    (q : ℝ≥0∞) :
    MemLp (W1p.value w) q (volume.restrict (ball y₀ (R / 2))) ∧
      MemLp (W1p.gradient w) q (volume.restrict (ball y₀ (R / 2))) := by
  obtain ⟨M, hM⟩ := exists_ae_norm_gradient_le_of_holderOnWith_of_halfSpace hν hH
    (by linarith : 0 < 3 * R / 4) (by linarith) hell hb hK hw0 hw
  have hthick : thickening (R / 4) (ball y₀ (R / 2)) = ball y₀ (3 * R / 4) := by
    rw [_root_.thickening_ball (by linarith) (half_pos hR)]
    congr 1
    ring
  exact W1p.memLp_value_and_memLp_gradient_of_ae_norm_gradient_le w measurableSet_ball
    isBounded_ball (by linarith : 0 < R / 4)
    (by rw [hthick]; exact ball_subset_ball (by linarith)) (by rwa [hthick]) q

/-- **Restricting a half-ball solution.** If `w ∈ H¹(B(y₀, R))` solves `-∂ᵢ(bⁱʲ ∂ⱼw) = -div K` in
`B(y₀, R) ∩ H`, tested against test functions, with `b` bounded and `K ∈ L²(B(y₀, r) ∩ H)`, then
its restriction to a smaller ball `B(y₀, r)` solves the equation in `B(y₀, r) ∩ H`, tested
against `H¹₀(B(y₀, r) ∩ H)`. -/
private theorem forall_energyFormH1_restrictL_restrictL_eq_setIntegral {H : Opens E} {y₀ : E}
    {r R l L : ℝ} (hrR : (⟨ball y₀ r, isOpen_ball⟩ : Opens E) ≤ ⟨ball y₀ R, isOpen_ball⟩)
    {b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hbm : AEStronglyMeasurable b volume)
    (hellb : UniformlyEllipticOn univ b l L) {K : E → E}
    (hK : MemLp K 2 (volume.restrict (ball y₀ r ∩ H)))
    {w : W1p volume (⟨ball y₀ R, isOpen_ball⟩ : Opens E) 2}
    (hw : ∀ φ : 𝓓((⟨ball y₀ R, isOpen_ball⟩ : Opens E) ⊓ H, ℝ),
      energyFormH1 b 0 0 (W1p.restrictL inf_le_left w) (W1p.ofTestFunctionₗ volume _ 2 φ) =
        ∫ x in (⟨ball y₀ R, isOpen_ball⟩ : Opens E) ⊓ H, ⟪K x, ∇ (φ : E → ℝ) x⟫_ℝ)
    (v : W1p0 volume ((⟨ball y₀ r, isOpen_ball⟩ : Opens E) ⊓ H) 2) :
    energyFormH1 b 0 0 (W1p.restrictL inf_le_left (W1p.restrictL hrR w))
      (v : W1p volume ((⟨ball y₀ r, isOpen_ball⟩ : Opens E) ⊓ H) 2) =
      ∫ x in (⟨ball y₀ r, isOpen_ball⟩ : Opens E) ⊓ H, ⟪K x, W1p.gradient
        (v : W1p volume ((⟨ball y₀ r, isOpen_ball⟩ : Opens E) ⊓ H) 2) x⟫_ℝ := by
  have hKc : MemLp (fun x => K x - 0) 2 (volume.restrict
      (((⟨ball y₀ r, isOpen_ball⟩ : Opens E) ⊓ H : Opens E) : Set E)) := by
    rw [Opens.coe_inf, Opens.coe_mk]
    simpa only [sub_zero] using hK
  rw [W1p.restrictL_restrictL, ← W1p.restrictL_restrictL inf_le_left
    (inf_le_inf_right H hrR), forall_energyFormH1_restrictL_eq_inner (inf_le_inf_right H hrR)
    (memLp_energyIntegrand_zero_zero_of_norm_le hellb.upper_nonneg hbm.restrict
      fun x _ => hellb.opNorm_matrixBilinearForm_le (mem_univ x)) hw hKc v,
    inner_toLp_gradient_eq_setIntegral]
  rfl

/-- **Halving the radius in the estimate.** The right-hand side of the half-ball estimate on
`B(y₀, R/2)` is at most `2^d` times that on `B(y₀, R)`, `d` the dimension, for `2 ≤ p`. -/
private theorem mul_add_mul_ball_half_inter_le {p : ℝ≥0∞} (hp2 : 2 ≤ p.toReal) {H : Set E}
    {y₀ : E} {R : ℝ} (hR : 0 < R) (C₀ : ℝ≥0) (f g : E → E) :
    C₀ * (eLpNorm f p (volume.restrict (ball y₀ (R / 2) ∩ H)) +
      volume (ball y₀ (R / 2)) ^ (p.toReal⁻¹ - 2⁻¹) *
        eLpNorm g 2 (volume.restrict (ball y₀ (R / 2) ∩ H))) ≤
      (C₀ * 2 ^ finrank ℝ E : ℝ≥0) * (eLpNorm f p (volume.restrict (ball y₀ R ∩ H)) +
        volume (ball y₀ R) ^ (p.toReal⁻¹ - 2⁻¹) *
          eLpNorm g 2 (volume.restrict (ball y₀ R ∩ H))) := by
  have hhalf : volume.restrict (ball y₀ (R / 2) ∩ H) ≤ volume.restrict (ball y₀ R ∩ H) :=
    Measure.restrict_mono (inter_subset_inter_left _ (ball_subset_ball (half_le_self hR.le)))
      le_rfl
  calc _ ≤ C₀ * (2 ^ finrank ℝ E * eLpNorm f p (volume.restrict (ball y₀ R ∩ H)) +
          2 ^ finrank ℝ E * volume (ball y₀ R) ^ (p.toReal⁻¹ - 2⁻¹) *
            eLpNorm g 2 (volume.restrict (ball y₀ R ∩ H))) := by
        gcongr _ * (?_ + ?_ * ?_)
        · exact (eLpNorm_mono_measure _ hhalf).trans
            (le_mul_of_one_le_left zero_le (one_le_pow₀ one_le_two))
        · exact Measure.addHaar_ball_rpow_le_of_half_le volume y₀ hR le_rfl
            (by linarith [inv_nonneg.2 (zero_le_two.trans hp2)])
            (by linarith [inv_anti₀ two_pos hp2])
        · exact eLpNorm_mono_measure _ hhalf
    _ = _ := by
        push_cast
        ring

/-- **The coefficient frozen off a set.** A coefficient field within `δ < λ` of an elliptic matrix
`A` on a measurable set `s`, replaced by `A` off `s`, is measurable, within `δ` of `A` everywhere,
and uniformly elliptic with the constants `λ - δ` and `Λ + δ`. -/
private theorem exists_eqOn_and_uniformlyEllipticOn_of_norm_sub_le {s : Set E}
    (hs : MeasurableSet s) {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ham : AEStronglyMeasurable a (volume.restrict s)) {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam δ : ℝ} (hA : UniformlyEllipticOn univ (fun _ : E => A) lam Lam) (hδ : 0 ≤ δ)
    (hδlam : δ < lam) (ha : ∀ x ∈ s, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) :
    ∃ a' : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, AEStronglyMeasurable a' volume ∧
      UniformlyEllipticOn univ a' (lam - δ) (Lam + δ) ∧
      (∀ x, ‖matrixBilinearForm (a' x) - matrixBilinearForm A‖ ≤ δ) ∧ EqOn a' a s := by
  classical
  have ha'A (x : E) : ‖matrixBilinearForm (s.piecewise a (fun _ => A) x) -
      matrixBilinearForm A‖ ≤ δ := by
    by_cases hx : x ∈ s
    · rw [piecewise_eq_of_mem _ _ _ hx]
      exact ha x hx
    · rw [piecewise_eq_of_notMem _ _ _ hx]
      refine ContinuousLinearMap.opNorm_le_bound₂ _ hδ fun η ξ => ?_
      simp only [FunLike.coe_sub, Pi.sub_apply, sub_self, zero_apply, norm_zero]
      positivity
  exact ⟨_, ham.piecewise hs.nullMeasurableSet aestronglyMeasurable_const,
    hA.of_norm_matrixBilinearForm_sub_le hδ hδlam fun x _ => ha'A x, ha'A,
    fun x hx => piecewise_eq_of_mem _ _ _ hx⟩

/-- **Mollified data on a subset of a ball.** A field `G ∈ Lᵖ(D)`, `2 ≤ p < ∞`, on an open set `D`
inside a ball, cut off outside `D` and mollified, gives fields `Gₖ`, Hölder on the ball, with
`‖Gₖ‖_{Lᵖ(D)} ≤ ‖G‖_{Lᵖ(D)}` and `Gₖ → G` in `L²(D)`. -/
private theorem exists_holderOnWith_eLpNorm_le_tendsto_toLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 ≤ p) (hp_top : p ≠ ⊤) {D : Opens E} {y₀ : E} {R : ℝ}
    (hD : (D : Set E) ⊆ ball y₀ R) {G : E → E} (hG : MemLp G p (volume.restrict (D : Set E)))
    (hG0 : MemLp (fun x => G x - 0) 2 (volume.restrict (D : Set E))) :
    ∃ Gk : ℕ → E → E, (∀ k, ∃ K, HolderOnWith K 2⁻¹ (Gk k) (ball y₀ R)) ∧
      (∀ k, eLpNorm (Gk k) p (volume.restrict (D : Set E)) ≤
        eLpNorm G p (volume.restrict (D : Set E))) ∧
      ∃ hGk0 : ∀ k, MemLp (fun x => Gk k x - 0) 2 (volume.restrict (D : Set E)),
        Tendsto (fun k => (hGk0 k).toLp) atTop (𝓝 hG0.toLp) := by
  have hDm := D.isOpen.measurableSet
  have hrestr : (volume.restrict (ball y₀ R)).restrict (D : Set E) =
      volume.restrict (D : Set E) := by
    rw [Measure.restrict_restrict hDm, inter_eq_left.2 hD]
  have hG' : MemLp ((D : Set E).indicator G) p (volume.restrict (ball y₀ R)) := by
    rwa [memLp_indicator_iff_restrict hDm.nullMeasurableSet, hrestr]
  have hG'norm : eLpNorm ((D : Set E).indicator G) p (volume.restrict (ball y₀ R)) =
      eLpNorm G p (volume.restrict (D : Set E)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hDm.nullMeasurableSet, hrestr]
  obtain ⟨Gk, hGkc, hGkp, hGk2, hGlim⟩ :=
    exists_holderOnWith_eLpNorm_le_tendsto_eLpNorm_sub hp hp_top hG'
  have hGk0 (k : ℕ) : MemLp (fun x => Gk k x - 0) 2 (volume.restrict (D : Set E)) := by
    simpa only [sub_zero] using (hGk2 k).restrict (D : Set E)
  refine ⟨Gk, hGkc, fun k => (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    ((hGkp k).trans_eq hG'norm), hGk0, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGlim (fun _ => zero_le)
    fun k => (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _
      (Measure.restrict_mono hD le_rfl))
  filter_upwards [(hGk0 k).coeFn_toLp, hG0.coeFn_toLp, ae_restrict_mem hDm] with x h₁ h₂ hx
  rw [Pi.sub_apply, Pi.sub_apply, h₁, h₂, sub_zero, sub_zero, indicator_of_mem hx]

/-- **The half-ball estimate for Hölder coefficients and data.** For coefficients `b` and data `K`
that are Hölder on `B(y₀, R)`, the half-ball estimate
`TauCeti.PDE.exists_eLpNorm_gradient_ball_inter_le` holds with no a priori integrability of `w` or
`∇w`, on a half-ball of a fixed fraction of the radius: the Schauder estimate up to the flat
boundary supplies the integrability on `B(y₀, R/2) ∩ H`. -/
private theorem exists_eLpNorm_gradient_ball_inter_le_of_holderOnWith {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ∞) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ θ : ℝ, 0 < δ ∧ 0 < θ ∧ θ ≤ 2⁻¹ ∧
      ∀ {H : Opens E} {ν y₀ : E} {c₀ R l L : ℝ} {b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {K : E → E},
        ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → ⟪y₀, ν⟫_ℝ = c₀ → 0 < R →
        AEStronglyMeasurable b volume → UniformlyEllipticOn univ b l L →
        (∃ C, HolderOnWith C 2⁻¹ (fun x => matrixBilinearForm (b x)) (ball y₀ R)) →
        UniformlyEllipticOn univ (fun _ : E => A) lam Lam →
        (∀ x, ‖matrixBilinearForm (b x) - matrixBilinearForm A‖ ≤ δ) →
        (∃ C, HolderOnWith C 2⁻¹ K (ball y₀ R)) → MemLp K p (volume.restrict (ball y₀ R ∩ H)) →
        ∀ w : W1p volume (⟨ball y₀ R, isOpen_ball⟩ : Opens E) 2,
          (∀ᵐ x ∂volume.restrict (ball y₀ R), x ∉ H → W1p.value w x = 0) →
          (∀ φ : 𝓓((⟨ball y₀ R, isOpen_ball⟩ : Opens E) ⊓ H, ℝ),
            energyFormH1 b 0 0 (W1p.restrictL inf_le_left w) (W1p.ofTestFunctionₗ volume _ 2 φ) =
              ∫ x in (⟨ball y₀ R, isOpen_ball⟩ : Opens E) ⊓ H, ⟪K x, ∇ (φ : E → ℝ) x⟫_ℝ) →
          eLpNorm (W1p.gradient w) p (volume.restrict (ball y₀ (θ * R) ∩ H)) ≤
            C * (eLpNorm K p (volume.restrict (ball y₀ R ∩ H)) +
              volume (ball y₀ R) ^ (p.toReal⁻¹ - 2⁻¹) *
                eLpNorm (W1p.gradient w) 2 (volume.restrict (ball y₀ R ∩ H))) := by
  have hp2 : 2 ≤ p.toReal := (ENNReal.ofReal_le_iff_le_toReal hp_top).1 (by simpa using hp.le)
  obtain ⟨C₀, δ₀, θ₀, hδ₀, hθ₀, hap⟩ :=
    exists_eLpNorm_gradient_ball_inter_le (n := n) hp hp_top lam Lam
  refine ⟨C₀ * 2 ^ finrank ℝ E, δ₀, min θ₀ 1 / 2, hδ₀, by positivity,
    by linarith [min_le_right θ₀ 1], ?_⟩
  intro H ν y₀ c₀ R l L b A K hν hH hy₀ hR hbm hellb hb hA hbA hK hKp w hw0 hw
  have := isFiniteMeasure_restrict_ball_inter volume y₀ R H
  have hB'B : (⟨ball y₀ (R / 2), isOpen_ball⟩ : Opens E) ≤ ⟨ball y₀ R, isOpen_ball⟩ :=
    fun x hx => ball_subset_ball (half_le_self hR.le) hx
  have hhalf : ball y₀ (R / 2) ∩ (H : Set E) ⊆ ball y₀ R ∩ H :=
    inter_subset_inter_left _ (ball_subset_ball (half_le_self hR.le))
  have hreg := memLp_value_and_memLp_gradient_ball_half_of_holderOnWith_of_halfSpace hν hH hR
    hellb hb hK hw0 hw p
  have hvw' := W1p.value_restrictL_ae hB'B w
  have hgw' := W1p.gradient_restrictL_ae hB'B w
  -- The a priori estimate for the restriction of `w` to `B(y₀, R/2)`.
  have hmain := hap (R := R / 2) hν hH hy₀ (half_pos hR) hbm.restrict hA (fun x _ _ => hbA x)
    (W1p.restrictL hB'B w) K
    (by
      filter_upwards [hvw', ae_restrict_of_ae_restrict_of_subset
        (ball_subset_ball (half_le_self hR.le)) hw0] with x h1 h2 hxH
      rw [h1, h2 hxH])
    (forall_energyFormH1_restrictL_restrictL_eq_setIntegral hB'B hbm hellb
      ((hKp.mono_exponent hp.le).mono_measure (Measure.restrict_mono hhalf le_rfl)) hw)
    ((hreg.1.ae_eq hvw'.symm).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
    ((hreg.2.ae_eq hgw'.symm).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
    (hKp.mono_measure (Measure.restrict_mono hhalf le_rfl))
  rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (s := ball y₀ (R / 2) ∩ (H : Set E)) inter_subset_left hgw')] at hmain
  have hθR : ball y₀ (min θ₀ 1 / 2 * R) ⊆ ball y₀ (R / 2) :=
    ball_subset_ball (by nlinarith [min_le_right θ₀ 1])
  calc eLpNorm (W1p.gradient w) p (volume.restrict (ball y₀ (min θ₀ 1 / 2 * R) ∩ H))
      = eLpNorm (W1p.gradient (W1p.restrictL hB'B w)) p
          (volume.restrict (ball y₀ (min θ₀ 1 / 2 * R) ∩ H)) :=
        (eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset
          (inter_subset_left.trans hθR) hgw')).symm
    _ ≤ eLpNorm (W1p.gradient (W1p.restrictL hB'B w)) p
          (volume.restrict (ball y₀ (θ₀ * (R / 2)) ∩ H)) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono
          (inter_subset_inter_left _ (ball_subset_ball (by nlinarith [min_le_left θ₀ 1]))) le_rfl)
    _ ≤ _ := hmain.trans (mul_add_mul_ball_half_inter_le hp2 hR C₀ _ _)

/-- **Passing to the limit.** If `uₖ → u` in `H¹(D)` and the `Lᵖ` norms of `∇uₖ` on a set
`S ⊆ D` are bounded by `C (Γ + V ‖∇uₖ‖_{L²(D)})` with `Γ` and `V` finite, then `∇u ∈ Lᵖ(S)` and
`‖∇u‖_{Lᵖ(S)} ≤ C (Γ + V ‖∇u‖_{L²(D)})`, by Fatou's lemma along a subsequence converging almost
everywhere. -/
private theorem memLp_gradient_and_eLpNorm_le_of_tendsto {p : ℝ≥0∞} {D : Opens E} {S : Set E}
    (hS : S ⊆ D) {u : W1p volume D 2} {uk : ℕ → W1p volume D 2}
    (hconv : Tendsto uk atTop (𝓝 u)) (C : ℝ≥0) {Γ V : ℝ≥0∞} (hΓ : Γ ≠ ⊤) (hV : V ≠ ⊤)
    (hbound : ∀ k, eLpNorm (W1p.gradient (uk k)) p (volume.restrict S) ≤
      C * (Γ + V * eLpNorm (W1p.gradient (uk k)) 2 (volume.restrict (D : Set E)))) :
    MemLp (W1p.gradient u) p (volume.restrict S) ∧
      eLpNorm (W1p.gradient u) p (volume.restrict S) ≤
        C * (Γ + V * eLpNorm (W1p.gradient u) 2 (volume.restrict (D : Set E))) := by
  have hgrad : Tendsto (fun k => W1p.gradient (uk k)) atTop (𝓝 (W1p.gradient u)) := by
    simpa only [Function.comp_def, W1p.gradientL_apply] using
      (W1p.gradientL.continuous.tendsto _).comp hconv
  set X := eLpNorm (W1p.gradient u) 2 (volume.restrict (D : Set E))
  have hX : Tendsto (fun k => eLpNorm (W1p.gradient (uk k)) 2 (volume.restrict (D : Set E)))
      atTop (𝓝 X) := by
    simpa only [Function.comp_def, Lp.eNorm_def] using (continuous_eNorm.tendsto _).comp hgrad
  have hXfin : X ≠ ⊤ := (Lp.memLp (W1p.gradient u)).ne
  have hmono : volume.restrict S ≤ volume.restrict (D : Set E) := Measure.restrict_mono hS le_rfl
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hgrad).exists_seq_tendsto_ae
  have hle := (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := p)
    (fun j => (Lp.aestronglyMeasurable (W1p.gradient (uk (ns j)))).mono_measure hmono) _
    ((Lp.aestronglyMeasurable _).mono_measure hmono)
    (ae_restrict_of_ae_restrict_of_subset hS hae)).trans
      ((liminf_le_liminf (Eventually.of_forall fun j => hbound (ns j))).trans_eq
        (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add (ENNReal.Tendsto.const_mul
          (hX.comp hns.tendsto_atTop) (Or.inr hV))) (Or.inr ENNReal.coe_ne_top)).liminf_eq)
  exact ⟨hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2
    ⟨hΓ.lt_top, ENNReal.mul_lt_top hV.lt_top hXfin.lt_top⟩)), hle⟩

/-- **The limit on a half-ball.** Let `uₖ → w` in `H¹(B(y₀, R) ∩ H)`, and let `wₖ ∈ H¹(B(y₀, R))`
extend `uₖ`, with `‖∇wₖ‖_{Lᵖ(B(y₀, θR) ∩ H)} ≤ C (Γ + V ‖∇wₖ‖_{L²(B(y₀, R) ∩ H)})` for the norm `Γ`
of `G ∈ Lᵖ(B(y₀, R) ∩ H)` and `V = |B(y₀, R)|^(1/p - 1/2)`. Then `∇w` satisfies the same
estimate, and lies in `Lᵖ(B(y₀, θR) ∩ H)`. -/
private theorem memLp_gradient_ball_inter_and_eLpNorm_le_of_tendsto {p : ℝ≥0∞} {H : Opens E}
    {y₀ : E} {R θ : ℝ} (hR : 0 < R) (hθ : θ ≤ 1) (C : ℝ≥0) {G : E → E}
    (hG : MemLp G p (volume.restrict (ball y₀ R ∩ H)))
    {w : W1p volume (⟨ball y₀ R, isOpen_ball⟩ : Opens E) 2}
    {uk : ℕ → W1p volume ((⟨ball y₀ R, isOpen_ball⟩ : Opens E) ⊓ H) 2}
    (hconv : Tendsto uk atTop (𝓝 (W1p.restrictL inf_le_left w)))
    {W : ℕ → W1p volume (⟨ball y₀ R, isOpen_ball⟩ : Opens E) 2}
    (hWu : ∀ k, W1p.restrictL inf_le_left (W k) = uk k)
    (hbound : ∀ k, eLpNorm (W1p.gradient (W k)) p (volume.restrict (ball y₀ (θ * R) ∩ H)) ≤
      C * (eLpNorm G p (volume.restrict (ball y₀ R ∩ H)) +
        volume (ball y₀ R) ^ (p.toReal⁻¹ - 2⁻¹) *
          eLpNorm (W1p.gradient (W k)) 2 (volume.restrict (ball y₀ R ∩ H)))) :
    MemLp (W1p.gradient w) p (volume.restrict (ball y₀ (θ * R) ∩ H)) ∧
      eLpNorm (W1p.gradient w) p (volume.restrict (ball y₀ (θ * R) ∩ H)) ≤
        C * (eLpNorm G p (volume.restrict (ball y₀ R ∩ H)) +
          volume (ball y₀ R) ^ (p.toReal⁻¹ - 2⁻¹) *
            eLpNorm (W1p.gradient w) 2 (volume.restrict (ball y₀ R ∩ H))) := by
  have hDc : (((⟨ball y₀ R, isOpen_ball⟩ : Opens E) ⊓ H : Opens E) : Set E) = ball y₀ R ∩ H := by
    rw [Opens.coe_inf, Opens.coe_mk]
  have hS : ball y₀ (θ * R) ∩ (H : Set E) ⊆
      (((⟨ball y₀ R, isOpen_ball⟩ : Opens E) ⊓ H : Opens E) : Set E) :=
    hDc ▸ inter_subset_inter_left _ (ball_subset_ball (by nlinarith))
  have hDB : (⟨ball y₀ R, isOpen_ball⟩ : Opens E) ⊓ H ≤ ⟨ball y₀ R, isOpen_ball⟩ := inf_le_left
  have hgk (k : ℕ) : W1p.gradient (W k) =ᵐ[volume.restrict
      (((⟨ball y₀ R, isOpen_ball⟩ : Opens E) ⊓ H : Opens E) : Set E)] W1p.gradient (uk k) := by
    have h := W1p.gradient_restrictL_ae hDB (W k)
    rw [hWu k] at h
    exact h.symm
  have hgw := W1p.gradient_restrictL_ae hDB w
  obtain ⟨hmem, hle⟩ := memLp_gradient_and_eLpNorm_le_of_tendsto hS hconv C hG.eLpNorm_lt_top.ne
    (ENNReal.rpow_ne_top_of_ne_zero (measure_ball_pos volume y₀ hR).ne' measure_ball_lt_top.ne)
    fun k => by
      rw [← eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hS (hgk k)),
        ← eLpNorm_congr_ae (hgk k), hDc]
      exact hbound k
  rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hS hgw), eLpNorm_congr_ae hgw,
    hDc] at hle
  exact ⟨hmem.ae_eq (ae_restrict_of_ae_restrict_of_subset hS hgw), hle⟩

/-- **`W^{1,p}` regularity on a half-ball.** The half-ball form of
`TauCeti.PDE.exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le`: for
`w ∈ H¹(B(y₀, R))` vanishing off `H` and solving the equation in `B(y₀, R) ∩ H`, tested against
`H¹₀(B(y₀, R) ∩ H)`. -/
private theorem exists_memLp_gradient_ball_inter_and_eLpNorm_le {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ∞) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ θ : ℝ, 0 < δ ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∀ {H : Opens E} {ν y₀ : E} {c₀ R : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → ⟪y₀, ν⟫_ℝ = c₀ → 0 < R →
        AEStronglyMeasurable a (volume.restrict (ball y₀ R ∩ H)) →
        UniformlyEllipticOn univ (fun _ : E => A) lam Lam →
        (∀ x ∈ ball y₀ R, x ∈ H → ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
        ∀ (w : W1p volume (⟨ball y₀ R, isOpen_ball⟩ : Opens E) 2) (G : E → E),
          (∀ᵐ x ∂volume.restrict (ball y₀ R), x ∉ H → W1p.value w x = 0) →
          (∀ v : W1p0 volume ((⟨ball y₀ R, isOpen_ball⟩ : Opens E) ⊓ H) 2,
            energyFormH1 a 0 0 (W1p.restrictL inf_le_left w)
              (v : W1p volume ((⟨ball y₀ R, isOpen_ball⟩ : Opens E) ⊓ H) 2) =
                ∫ x in (⟨ball y₀ R, isOpen_ball⟩ : Opens E) ⊓ H, ⟪G x, W1p.gradient
                  (v : W1p volume ((⟨ball y₀ R, isOpen_ball⟩ : Opens E) ⊓ H) 2) x⟫_ℝ) →
          MemLp G p (volume.restrict (ball y₀ R ∩ H)) →
          MemLp (W1p.gradient w) p (volume.restrict (ball y₀ (θ * R) ∩ H)) ∧
            eLpNorm (W1p.gradient w) p (volume.restrict (ball y₀ (θ * R) ∩ H)) ≤
              C * (eLpNorm G p (volume.restrict (ball y₀ R ∩ H)) +
                volume (ball y₀ R) ^ (p.toReal⁻¹ - 2⁻¹) *
                  eLpNorm (W1p.gradient w) 2 (volume.restrict (ball y₀ R ∩ H))) := by
  have : Fact (1 ≤ p) := ⟨one_le_two.trans hp.le⟩
  obtain ⟨C, δ₀, θ, hδ₀, hθ, hθ2, hap⟩ :=
    exists_eLpNorm_gradient_ball_inter_le_of_holderOnWith (n := n) hp hp_top lam Lam
  rcases le_or_gt lam 0 with hlam | hlam
  · exact ⟨0, 1, 1, one_pos, one_pos, le_rfl,
      fun _ _ _ _ _ hA _ _ _ _ _ _ => absurd hA.pos (not_lt.2 hlam)⟩
  refine ⟨C, min δ₀ (lam / 2), θ, lt_min hδ₀ (half_pos hlam), hθ, hθ2.trans (by norm_num), ?_⟩
  intro H ν y₀ c₀ R a A hν hH hy₀ hR ham hA ha w G hw0 hweq hG
  have := isFiniteMeasure_restrict_ball_inter volume y₀ R H
  have hDc : (((⟨ball y₀ R, isOpen_ball⟩ : Opens E) ⊓ H : Opens E) : Set E) = ball y₀ R ∩ H := by
    rw [Opens.coe_inf, Opens.coe_mk]
  -- Freeze `a` at `A` off the half-ball and mollify it; mollify the datum.
  obtain ⟨a', ha'm, hell', ha'A, ha'a⟩ := exists_eqOn_and_uniformlyEllipticOn_of_norm_sub_le
    (measurableSet_ball.inter H.isOpen.measurableSet) ham hA (lt_min hδ₀ (half_pos hlam)).le
    ((min_le_right _ _).trans_lt (half_lt_self hlam)) fun x hx => ha x hx.1 hx.2
  have ha'D : a' =ᵐ[volume.restrict
      (((⟨ball y₀ R, isOpen_ball⟩ : Opens E) ⊓ H : Opens E) : Set E)] a := by
    rw [hDc]
    exact (ae_restrict_mem (measurableSet_ball.inter H.isOpen.measurableSet)).mono
      fun x hx => ha'a hx
  set φ : ℕ → ContDiffBump (0 : E) := fun k => ContDiffBump.shrinking one_pos k
  have hellk (k : ℕ) := uniformlyEllipticOn_mollifiedCoeff ha'm hell' (φ k)
  have hakm (k : ℕ) := aestronglyMeasurable_mollifiedCoeff ha'm hell' (φ k)
  have hG0 : MemLp (fun x => G x - 0) 2 (volume.restrict (((⟨ball y₀ R, isOpen_ball⟩ : Opens E) ⊓
      H : Opens E) : Set E)) := by
    simpa only [sub_zero, hDc] using hG.mono_exponent hp.le
  obtain ⟨Gk, hGkc, hGkp, hGk0, hF⟩ := exists_holderOnWith_eLpNorm_le_tendsto_toLp hp.le hp_top
    (hDc ▸ inter_subset_left) (hDc ▸ hG) hG0
  -- The approximate solutions with the boundary values of `w`, and their extensions to the ball.
  obtain ⟨uk, hsub, hukeq, hconv⟩ :=
    exists_sub_mem_w1p0Submodule_forall_energyFormH1_eq_and_tendsto ha'm hell' hellk hakm
      (ae_tendsto_mollifiedCoeff ha'm hell' (ContDiffBump.tendsto_rOut_shrinking one_pos)
        fun k => (ContDiffBump.rOut_shrinking_eq_two_mul_rIn one_pos k).le)
      (hDc ▸ inter_subset_left) hF fun v => by
        rw [energyFormH1_congr_ae ha'D .rfl .rfl, hweq v, inner_toLp_gradient_eq_setIntegral]
        rfl
  choose W hW0 hWu using fun k => exists_restrictL_eq_of_sub_mem_w1p0Submodule hw0 subset_rfl
    inf_le_left ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 (sub_mem_comm_iff.1
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 (hsub k))))
  -- The estimate for the extensions, uniformly in `k`, and the limit.
  refine memLp_gradient_ball_inter_and_eLpNorm_le_of_tendsto hR (hθ2.trans (by norm_num)) C hG
    hconv hWu fun k => (hap hν hH hy₀ hR (hakm k) (hellk k)
      (exists_holderOnWith_mollifiedCoeff ha'm hell' (φ k) (by norm_num) isBounded_ball) hA
      (fun x => (norm_matrixBilinearForm_mollifiedCoeff_sub_le ha'm hell' ha'A (φ k) x).trans
        (min_le_left _ _)) (hGkc k) ((hGkp k).trans_lt (hDc ▸ hG)) (W k) (hW0 k) fun ψ => ?_).trans
      (by gcongr; exact (hGkp k).trans_eq (by rw [hDc]))
  rw [hWu k]
  exact (hukeq k ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩).trans
    (inner_toLp_gradient_ofTestFunctionₗ (hGk0 k) ψ)

/-- `TauCeti.PDE.exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le` for `ν ≠ 0`
and `0 < R`. -/
private theorem exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le_of_pos {p : ℝ≥0∞}
    (hp : 2 < p) (hp_top : p ≠ ∞) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ θ : ℝ, 0 < δ ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∀ {Ω H : Opens E} {ν y₀ : E} {c₀ R : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → ⟪y₀, ν⟫_ℝ = c₀ → 0 < R →
        (Ω : Set E) ∩ ball y₀ (2 * R) = (H : Set E) ∩ ball y₀ (2 * R) →
        AEStronglyMeasurable a (volume.restrict ((Ω : Set E) ∩ ball y₀ R)) →
        UniformlyEllipticOn univ (fun _ : E => A) lam Lam →
        (∀ x ∈ ball y₀ R, x ∈ H → ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
        ∀ (u : W1p volume Ω 2) (G : E → E),
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
          (∀ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
            tsupport χ ⊆ ball y₀ (2 * R) → ∃ v : W1p0 volume Ω 2,
              W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω]
                fun x => χ x * W1p.value u x) →
          MemLp G p (volume.restrict ((Ω : Set E) ∩ ball y₀ R)) →
          MemLp (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball y₀ (θ * R))) ∧
            eLpNorm (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball y₀ (θ * R))) ≤
              C * (eLpNorm G p (volume.restrict ((Ω : Set E) ∩ ball y₀ R)) +
                volume (ball y₀ R) ^ (p.toReal⁻¹ - 2⁻¹) *
                  eLpNorm (W1p.gradient u) 2 (volume.restrict ((Ω : Set E) ∩ ball y₀ R))) := by
  obtain ⟨C, δ, θ, hδ, hθ, hθ1, h⟩ :=
    exists_memLp_gradient_ball_inter_and_eLpNorm_le (n := n) hp hp_top lam Lam
  refine ⟨C, δ, θ, hδ, hθ, hθ1, ?_⟩
  intro Ω H ν y₀ c₀ R a A hν hH hy₀ hR hΩ ham hA ha u G hu hu0 hGp
  -- Inside `B(y₀, 2R)`, `Ω` is the half-space.
  have hinter {r : ℝ} (hr : r ≤ 2 * R) : (Ω : Set E) ∩ ball y₀ r = ball y₀ r ∩ H := by
    have hsub := ball_subset_ball (x := y₀) hr
    calc (Ω : Set E) ∩ ball y₀ r = (Ω : Set E) ∩ ball y₀ (2 * R) ∩ ball y₀ r := by
          rw [inter_assoc, inter_eq_right.2 hsub]
      _ = (H : Set E) ∩ ball y₀ (2 * R) ∩ ball y₀ r := by rw [hΩ]
      _ = ball y₀ r ∩ H := by rw [inter_assoc, inter_eq_right.2 hsub, inter_comm]
  rw [hinter (r := R) (by linarith)] at ham hGp ⊢
  rw [hinter (r := θ * R) (by nlinarith)]
  have := isFiniteMeasure_restrict_ball_inter volume y₀ R H
  obtain ⟨w, hw0, hweq, -, hwg⟩ := exists_w1p_ball_forall_energyFormH1_eq hR hΩ
    (by linarith [hA.upper_nonneg] : (0 : ℝ) ≤ Lam + δ) ham
    (fun x hx hxH => hA.opNorm_matrixBilinearForm_le_add (mem_univ 0) (ha x hx hxH))
    u hu hu0 (hGp.mono_exponent hp.le)
  have hθR : ball y₀ (θ * R) ∩ (H : Set E) ⊆ ball y₀ R ∩ H :=
    inter_subset_inter_left _ (ball_subset_ball (by nlinarith))
  obtain ⟨hmem, hle⟩ := h hν hH hy₀ hR ham hA ha w G hw0 hweq hGp
  rw [eLpNorm_congr_ae hwg, eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hθR hwg)] at hle
  exact ⟨hmem.ae_eq (ae_restrict_of_ae_restrict_of_subset hθR hwg), hle⟩


/-- **`W^{1,p}` regularity near a flat boundary portion.** Let `2 < p < ∞` and `0 < λ ≤ Λ`. There
are constants `C`, `δ > 0` and `0 < θ ≤ 1`, depending only on `n`, `p`, `λ` and `Λ`, with the
following property. Let `H = {x | c₀ < ⟪x, ν⟫}`, let `y₀` lie on its boundary hyperplane
`⟪y₀, ν⟫ = c₀`, and let `Ω` be open with `Ω ∩ B(y₀, 2R) = H ∩ B(y₀, 2R)`. Let `A` be a constant
matrix, uniformly elliptic with constants `λ, Λ` and not necessarily symmetric, and let `a` be
measurable on `Ω ∩ B(y₀, R)` with bilinear form within `δ` of that of `A`, in operator norm,
there. Let `u ∈ H¹(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, tested against test
functions, and vanish on the flat boundary portion: `χ u ∈ H¹₀(Ω)` for every smooth `χ` compactly
supported in `B(y₀, 2R)`. If `G ∈ Lᵖ(Ω ∩ B(y₀, R))`, then `∇u ∈ Lᵖ(Ω ∩ B(y₀, θR))` and

`‖∇u‖_{Lᵖ(Ω ∩ B(y₀, θR))} ≤`
`  C (‖G‖_{Lᵖ(Ω ∩ B(y₀, R))} + |B(y₀, R)|^(1/p - 1/2) ‖∇u‖_{L²(Ω ∩ B(y₀, R))})`.

Unlike the a priori estimate
`TauCeti.PDE.exists_eLpNorm_gradient_inter_ball_le_eLpNorm_two_of_norm_sub_le`, nothing is assumed
about the integrability of `u` or `∇u` beyond `u ∈ H¹(Ω)`. Nothing is assumed about the rest of
`∂Ω`, nor about `a` away from `B(y₀, R) ∩ H`. For `ν = 0` or `R ≤ 0` the set `Ω ∩ B(y₀, θR)` is
empty. -/
theorem exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ∞) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ θ : ℝ, 0 < δ ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∀ {Ω H : Opens E} {ν y₀ : E} {c₀ R : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → ⟪y₀, ν⟫_ℝ = c₀ →
        (Ω : Set E) ∩ ball y₀ (2 * R) = (H : Set E) ∩ ball y₀ (2 * R) →
        AEStronglyMeasurable a (volume.restrict ((Ω : Set E) ∩ ball y₀ R)) →
        UniformlyEllipticOn univ (fun _ : E => A) lam Lam →
        (∀ x ∈ ball y₀ R, x ∈ H → ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
        ∀ (u : W1p volume Ω 2) (G : E → E),
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
          (∀ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
            tsupport χ ⊆ ball y₀ (2 * R) → ∃ v : W1p0 volume Ω 2,
              W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω]
                fun x => χ x * W1p.value u x) →
          MemLp G p (volume.restrict ((Ω : Set E) ∩ ball y₀ R)) →
          MemLp (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball y₀ (θ * R))) ∧
            eLpNorm (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball y₀ (θ * R))) ≤
              C * (eLpNorm G p (volume.restrict ((Ω : Set E) ∩ ball y₀ R)) +
                volume (ball y₀ R) ^ (p.toReal⁻¹ - 2⁻¹) *
                  eLpNorm (W1p.gradient u) 2 (volume.restrict ((Ω : Set E) ∩ ball y₀ R))) := by
  obtain ⟨C, δ, θ, hδ, hθ, hθ1, h⟩ :=
    exists_memLp_gradient_inter_ball_and_eLpNorm_le_of_norm_sub_le_of_pos (n := n) hp hp_top lam
      Lam
  refine ⟨C, δ, θ, hδ, hθ, hθ1, ?_⟩
  intro Ω H ν y₀ c₀ R a A hH hy₀ hΩ ham hA ha u G hu hu0 hGp
  by_cases hpos : ν ≠ 0 ∧ 0 < R
  · exact h hpos.1 hH hy₀ hpos.2 hΩ ham hA ha u G hu hu0 hGp
  -- Otherwise `Ω ∩ B(y₀, θR)` is empty: the ball is empty for `R ≤ 0`, and `H` is for `ν = 0`.
  have hempty : (Ω : Set E) ∩ ball y₀ (θ * R) = ∅ := by
    rcases le_or_gt R 0 with hR | hR
    · rw [ball_eq_empty.2 (mul_nonpos_of_nonneg_of_nonpos hθ.le hR), inter_empty]
    have hν : ν = 0 := by_contra fun hν => hpos ⟨hν, hR⟩
    have hH0 : (H : Set E) = ∅ := eq_empty_of_forall_notMem fun x hx => by
      have h := (hH x).1 hx
      rw [hν, inner_zero_right] at h
      rw [hν, inner_zero_right] at hy₀
      exact h.ne hy₀.symm
    refine subset_empty_iff.1 fun x hx => ?_
    have hx' : x ∈ (Ω : Set E) ∩ ball y₀ (2 * R) :=
      ⟨hx.1, ball_subset_ball (by nlinarith) hx.2⟩
    rw [hΩ, hH0, empty_inter] at hx'
    exact hx'
  rw [hempty, Measure.restrict_empty, eLpNorm_measure_zero]
  exact ⟨by simp [memLp_iff], zero_le⟩

end PDE

end TauCeti
