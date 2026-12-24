/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.CenterEquation.LpSection
public import TauCeti.Analysis.ODE.CenterEquation.SobolevSection

import TauCeti.Analysis.Calculus.MeanValue.Quadratic

/-!
# The quadratic remainder at a degenerate end

Let `u` be a trajectory with a degenerate end, `σ` the weight of that end and `P` the family of
longitudinal projections, and let `W_u` and `L_u` be the weighted spaces of that end, the
completions of the test functions `ξ : ℝ → E` in the norms

`‖ξ‖_{W_u} = ‖σ^{1/2} ξ‖_{W^{1,q}} + ‖σ ∇_s (P ξ)‖_{L^q}`,
`‖η‖_{L_u} = ‖σ^{1/2} η‖_{L^q} + ‖σ P η‖_{L^q}`

(`TauCeti.DegenerateEndWeight.weightedSobolev`, `TauCeti.DegenerateEndWeight.weightedLp`). In an
affine chart `u_ref + x` around a reference germ, the gradient-flow section
`n(u_ref + x) = n(u_ref) + dn(u_ref) x + N(x)` splits into its value at the reference germ, its
linearization and a nonlinear remainder `N`. This file constructs the remainder as a map from a ball
of `W_u` to `L_u` and proves that it is quadratic:

`‖N(x₁) - N(x₂)‖_{L_u} ≤ (L' / 2) (‖x₁‖_{W_u} + ‖x₂‖_{W_u}) ‖x₁ - x₂‖_{W_u}`,

the hypothesis on the nonlinear term of the quadratic correction argument
(`TauCeti.Analysis.Normed.Operator.QuadraticCorrection.Basic`). Here `E` is complete, and an element
`x` of `W_u` is read as its continuous section `s ↦ x(s)`
(`TauCeti.DegenerateEndWeight.evalCLM`), so `N(x)` is the section `s ↦ N s (x(s))`.

The weights make this a genuine estimate. The weight of `L_u` on the longitudinal component is `σ`,
which grows like `s²` along a degenerate tail, while `W_u` only controls `σ^{1/2} x`. A quadratic
term supplies the missing factor `σ^{1/2}`: `W_u` controls `σ^{1/2} x` uniformly, not only in
`L^q` (`TauCeti.DegenerateEndWeight.sqrt_weight_mul_norm_evalCLM_le`).

* **The product estimate.** If `‖g(s)‖ ≤ K (‖x₁(s)‖ + ‖x₂(s)‖) ‖y(s)‖` pointwise, `σ ≥ σ₀ > 0`
  and `‖P‖ ≤ M`, then `‖σ^{1/2} g‖_{L^q} + ‖σ P g‖_{L^q}` is at most
  `K (σ₀^{-1/2} + M) (‖x₁‖_{W_u} + ‖x₂‖_{W_u}) ‖y‖_{W_u}`
  (`TauCeti.DegenerateEndWeight.eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_le`). The term
  `σ P g` is bounded by `M K (σ^{1/2} ‖x₁‖ + σ^{1/2} ‖x₂‖) σ^{1/2} ‖y‖`, and the term `σ^{1/2} g` by
  `K (‖x₁‖ + ‖x₂‖) σ^{1/2} ‖y‖`; in both the first factors are bounded uniformly by the supremum
  bound.
* **The nonlinear pointwise operator.** A family of maps `N s : E → E` acts on `W_u` by
  `x ↦ (s ↦ N s (x(s)))`, when this section lies in `L_u`
  (`TauCeti.DegenerateEndWeight.pointwiseMap`). If `N` is jointly continuous, `N s 0 = 0` and
  `‖N s x - N s y‖ ≤ (L / 2) (‖x‖ + ‖y‖) ‖x - y‖` for `‖x‖, ‖y‖ ≤ r`, this is the case on the ball
  of radius `σ₀^{1/2} r` of `W_u` (`TauCeti.DegenerateEndWeight.memLp_sqrt_weight_smul_apply`,
  `TauCeti.DegenerateEndWeight.memLp_weight_smul_proj_apply`), and the quadratic estimate holds
  there with `L' = L (σ₀^{-1/2} + M)` (`TauCeti.DegenerateEndWeight.norm_pointwiseMap_sub_le`).
* **The remainder of a map along a curve.** This applies to the nonlinear part
  `N s x = n(u s + x) - n(u s) - dn(u s) x` (`TauCeti.nonlinearRemainder`) of a map `n` along a
  continuous curve `u` whose derivative is `L`-Lipschitz at the points of `u` on balls of radius `r`
  (`TauCeti.DegenerateEndWeight.norm_pointwiseMap_nonlinearRemainder_sub_le`), by the quadratic mean
  value inequality (`Convex.norm_image_sub_sub_le_of_norm_fderiv_sub_le`).

The model is that of `TauCeti.Analysis.ODE.CenterEquation.WeightedSpace`: sections are maps from
the line into a fixed space `E`, and the remainder acts on values.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6 (the weighted spaces at a degenerate end).
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti

/-! ### The nonlinear part of a map along a curve -/

section Remainder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : E → F} {u : ℝ → E} {L r : ℝ}

/-- **The nonlinear part of a map `n` along a curve `u`**: the family of maps
`N s x = n(u s + x) - n(u s) - dn(u s) x`, so that `n(u s + x) = n(u s) + dn(u s) x + N s x`. -/
def nonlinearRemainder (n : E → F) (u : ℝ → E) (s : ℝ) (x : E) : F :=
  n (u s + x) - n (u s) - fderiv ℝ n (u s) x

/-- The value of the nonlinear part of a map along a curve. -/
theorem nonlinearRemainder_apply (n : E → F) (u : ℝ → E) (s : ℝ) (x : E) :
    nonlinearRemainder n u s x = n (u s + x) - n (u s) - fderiv ℝ n (u s) x :=
  (rfl)

/-- The nonlinear part of a map along a curve vanishes at `0`. -/
@[simp]
theorem nonlinearRemainder_zero (n : E → F) (u : ℝ → E) (s : ℝ) :
    nonlinearRemainder n u s 0 = 0 := by
  simp [nonlinearRemainder_apply]

/-- If `n` is differentiable on the closed balls of radius `r` about the points of a continuous
curve `u`, with `‖dn(z) - dn(u s)‖ ≤ L ‖z - u s‖` there, its nonlinear part along `u` is jointly
continuous on `ℝ × closedBall 0 r`. -/
theorem continuousOn_nonlinearRemainder (hu : Continuous u)
    (hn : ∀ s, ∀ z ∈ closedBall (u s) r, DifferentiableAt ℝ n z)
    (hn' : ∀ s, ∀ z ∈ closedBall (u s) r, ‖fderiv ℝ n z - fderiv ℝ n (u s)‖ ≤ L * ‖z - u s‖) :
    ContinuousOn (Function.uncurry (nonlinearRemainder n u)) (univ ×ˢ closedBall 0 r) := by
  rcases le_or_gt r 0 with hr | hr
  · -- For `r ≤ 0` the ball is at most the origin, where the nonlinear part vanishes.
    refine (continuousOn_const (c := (0 : F))).congr ?_
    rintro ⟨s, x⟩ ⟨-, hx⟩
    obtain rfl : x = 0 := norm_le_zero_iff.1 ((mem_closedBall_zero_iff.1 hx).trans hr)
    simp
  -- The derivative of `n` is continuous along `u`.
  have hfu : Continuous fun s ↦ fderiv ℝ n (u s) :=
    continuous_iff_continuousAt.2 fun s ↦ ContinuousAt.comp
      (continuousAt_of_locally_lipschitz hr L fun z hz ↦ by
        simpa only [dist_eq_norm] using hn' s z (mem_closedBall.2 hz.le)) hu.continuousAt
  rintro ⟨s, x⟩ ⟨-, hx⟩
  have hx' : u s + x ∈ closedBall (u s) r := by
    simpa [dist_eq_norm] using hx
  refine ContinuousAt.continuousWithinAt ?_
  have h₁ : ContinuousAt (fun p : ℝ × E ↦ n (u p.1 + p.2)) (s, x) :=
    (hn s _ hx').continuousAt.comp (f := fun p : ℝ × E ↦ u p.1 + p.2) (by fun_prop)
  have h₂ : ContinuousAt (fun p : ℝ × E ↦ n (u p.1)) (s, x) :=
    (hn s _ (mem_closedBall_self hr.le)).continuousAt.comp (f := fun p : ℝ × E ↦ u p.1)
      (by fun_prop)
  exact (h₁.sub h₂).sub ((hfu.comp continuous_fst).clm_apply continuous_snd).continuousAt

/-- **The nonlinear part is quadratic.** If `n` is differentiable on the closed ball of radius `r`
about `u s`, with `‖dn(z) - dn(u s)‖ ≤ L ‖z - u s‖` there, then
`‖N s x - N s y‖ ≤ (L / 2) (‖x‖ + ‖y‖) ‖x - y‖` for `‖x‖, ‖y‖ ≤ r`. -/
theorem norm_nonlinearRemainder_sub_le {s : ℝ}
    (hn : ∀ z ∈ closedBall (u s) r, DifferentiableAt ℝ n z)
    (hn' : ∀ z ∈ closedBall (u s) r, ‖fderiv ℝ n z - fderiv ℝ n (u s)‖ ≤ L * ‖z - u s‖) {x y : E}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖nonlinearRemainder n u s x - nonlinearRemainder n u s y‖ ≤
      L / 2 * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have hmem {v : E} (hv : ‖v‖ ≤ r) : u s + v ∈ closedBall (u s) r := by
    simpa [dist_eq_norm] using hv
  have key := (convex_closedBall (u s) r).norm_image_sub_sub_le_of_norm_fderiv_sub_le
    hn hn' (hmem hy) (hmem hx)
  simp only [add_sub_cancel_left, add_sub_add_left_eq_sub] at key
  calc ‖nonlinearRemainder n u s x - nonlinearRemainder n u s y‖ =
        ‖n (u s + x) - n (u s + y) - fderiv ℝ n (u s) (x - y)‖ := by
        rw [nonlinearRemainder_apply, nonlinearRemainder_apply, map_sub]; congr 1; abel
    _ ≤ L / 2 * (‖y‖ + ‖x‖) * ‖x - y‖ := key
    _ = L / 2 * (‖x‖ + ‖y‖) * ‖x - y‖ := by rw [add_comm ‖y‖]

end Remainder

namespace DegenerateEndWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (w : DegenerateEndWeight E) (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-! ### The product estimate -/

/-- The pointwise bound behind the first norm of `L_u` in the product estimate: if
`‖e‖ ≤ K (‖x₁(s)‖ + ‖x₂(s)‖) ‖y(s)‖`, then
`σ(s)^{1/2} ‖e‖ ≤ K σ₀^{-1/2} (‖x₁‖_{W_u} + ‖x₂‖_{W_u}) σ(s)^{1/2} ‖y(s)‖`. -/
private theorem norm_sqrt_weight_smul_le {σ₀ K : ℝ} (hσ₀ : 0 < σ₀) (hσ : ∀ s, σ₀ ≤ w.weight s)
    (hK : 0 ≤ K) {x₁ x₂ y : w.weightedSobolev q} {s : ℝ} {e : E}
    (he : ‖e‖ ≤ K * (‖w.evalCLM q s x₁‖ + ‖w.evalCLM q s x₂‖) * ‖w.evalCLM q s y‖) :
    ‖√(w.weight s) • e‖ ≤
      K * (√σ₀)⁻¹ * (‖x₁‖ + ‖x₂‖) * ‖√(w.weight s) • w.evalCLM q s y‖ := by
  have hu := w.norm_evalCLM_le_inv_sqrt_mul q hσ₀ hσ s
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc √(w.weight s) * ‖e‖ ≤ √(w.weight s) *
        (K * (‖w.evalCLM q s x₁‖ + ‖w.evalCLM q s x₂‖) * ‖w.evalCLM q s y‖) := by gcongr
    _ = K * (‖w.evalCLM q s x₁‖ + ‖w.evalCLM q s x₂‖) *
          (√(w.weight s) * ‖w.evalCLM q s y‖) := by ring
    _ ≤ K * ((√σ₀)⁻¹ * ‖x₁‖ + (√σ₀)⁻¹ * ‖x₂‖) * (√(w.weight s) * ‖w.evalCLM q s y‖) := by
        gcongr
        exacts [hu x₁, hu x₂]
    _ = _ := by ring

/-- The pointwise bound behind the second norm of `L_u` in the product estimate: if
`‖P s‖ ≤ M` and `‖e‖ ≤ K (‖x₁(s)‖ + ‖x₂(s)‖) ‖y(s)‖`, then
`σ(s) ‖P s e‖ ≤ K M (‖x₁‖_{W_u} + ‖x₂‖_{W_u}) σ(s)^{1/2} ‖y(s)‖`, since
`σ(s) ‖xᵢ(s)‖ ‖y(s)‖ = σ(s)^{1/2} ‖xᵢ(s)‖ σ(s)^{1/2} ‖y(s)‖`. -/
private theorem norm_weight_smul_proj_le {M K : ℝ} (hP : ∀ s, ‖w.proj s‖ ≤ M) (hK : 0 ≤ K)
    {x₁ x₂ y : w.weightedSobolev q} {s : ℝ} {e : E}
    (he : ‖e‖ ≤ K * (‖w.evalCLM q s x₁‖ + ‖w.evalCLM q s x₂‖) * ‖w.evalCLM q s y‖) :
    ‖w.weight s • w.proj s e‖ ≤
      K * M * (‖x₁‖ + ‖x₂‖) * ‖√(w.weight s) • w.evalCLM q s y‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hP 0)
  have hW := w.sqrt_weight_mul_norm_evalCLM_le q s
  have hσs : w.weight s = √(w.weight s) * √(w.weight s) :=
    (Real.mul_self_sqrt (w.weight_pos s).le).symm
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (w.weight_pos s).le]
  set X₁ := ‖w.evalCLM q s x₁‖
  set X₂ := ‖w.evalCLM q s x₂‖
  set Y := ‖w.evalCLM q s y‖
  calc w.weight s * ‖w.proj s e‖ ≤ w.weight s * (M * (K * (X₁ + X₂) * Y)) :=
        mul_le_mul_of_nonneg_left (((w.proj s).le_opNorm _).trans
          (mul_le_mul (hP s) he (norm_nonneg _) hM)) (w.weight_pos s).le
    _ = K * M * (√(w.weight s) * X₁ + √(w.weight s) * X₂) * (√(w.weight s) * Y) := by
        linear_combination (M * (K * (X₁ + X₂) * Y)) * hσs
    _ ≤ K * M * (‖x₁‖ + ‖x₂‖) * (√(w.weight s) * Y) := by
        gcongr
        exacts [hW x₁, hW x₂]

/-- **The product estimate in `L_u`.** If the weight is at least `σ₀ > 0`, the operators `P s` have
norm at most `M`, and `‖g(s)‖ ≤ K (‖x₁(s)‖ + ‖x₂(s)‖) ‖y(s)‖` for elements `x₁, x₂, y` of `W_u`,
then the weighted `L^q` expression `‖σ^{1/2} g‖_{L^q} + ‖σ P g‖_{L^q}`, which is the norm of `L_u`,
is at most `K (σ₀^{-1/2} + M) (‖x₁‖_{W_u} + ‖x₂‖_{W_u}) ‖y‖_{W_u}`. -/
theorem eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_le {σ₀ M K : ℝ} (hσ₀ : 0 < σ₀)
    (hσ : ∀ s, σ₀ ≤ w.weight s) (hP : ∀ s, ‖w.proj s‖ ≤ M) {g : ℝ → E}
    (hg : AEStronglyMeasurable g volume) {x₁ x₂ y : w.weightedSobolev q}
    (hgle : ∀ s, ‖g s‖ ≤
      K * (‖w.evalCLM q s x₁‖ + ‖w.evalCLM q s x₂‖) * ‖w.evalCLM q s y‖) :
    eLpNorm (fun s ↦ √(w.weight s) • g s) q volume +
        eLpNorm (fun s ↦ w.weight s • w.proj s (g s)) q volume ≤
      ENNReal.ofReal (K * ((√σ₀)⁻¹ + M) * (‖x₁‖ + ‖x₂‖) * ‖y‖) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hP 0)
  rcases lt_or_ge K 0 with hK | hK
  · -- A negative constant forces `g = 0`.
    have hg0 : g = 0 := funext fun s ↦ norm_le_zero_iff.1 <| (hgle s).trans <|
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hK.le (by positivity))
        (norm_nonneg _)
    simp [hg0]
  have h₁ (s : ℝ) := w.norm_sqrt_weight_smul_le q hσ₀ hσ hK (hgle s)
  have h₂ (s : ℝ) := w.norm_weight_smul_proj_le q hP hK (hgle s)
  have hsq : AEStronglyMeasurable (fun s ↦ √(w.weight s)) volume :=
    w.contDiff_sqrt_weight.continuous.aestronglyMeasurable
  have hm₁ : AEStronglyMeasurable (fun s ↦ √(w.weight s) • g s) volume := hsq.smul hg
  have hm₂ : AEStronglyMeasurable (fun s ↦ w.weight s • w.proj s (g s)) volume :=
    w.aestronglyMeasurable_weight_smul_proj hg
  have hy := w.eLpNorm_sqrt_weight_smul_evalCLM_le q y
  have hc₁ : 0 ≤ K * (√σ₀)⁻¹ * (‖x₁‖ + ‖x₂‖) := by positivity
  have hc₂ : 0 ≤ K * M * (‖x₁‖ + ‖x₂‖) := by positivity
  calc _ ≤ ENNReal.ofReal (K * (√σ₀)⁻¹ * (‖x₁‖ + ‖x₂‖)) *
          eLpNorm (fun s ↦ √(w.weight s) • w.evalCLM q s y) q volume +
        ENNReal.ofReal (K * M * (‖x₁‖ + ‖x₂‖)) *
          eLpNorm (fun s ↦ √(w.weight s) • w.evalCLM q s y) q volume :=
        add_le_add (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm₁ (ae_of_all _ h₁) q)
          (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm₂ (ae_of_all _ h₂) q)
    _ ≤ ENNReal.ofReal (K * (√σ₀)⁻¹ * (‖x₁‖ + ‖x₂‖)) * ENNReal.ofReal ‖y‖ +
        ENNReal.ofReal (K * M * (‖x₁‖ + ‖x₂‖)) * ENNReal.ofReal ‖y‖ := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hc₁, ← ENNReal.ofReal_mul hc₂,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-! ### The nonlinear pointwise operator -/

/-- An element of the ball of radius `σ₀^{1/2} r` of `W_u` takes values in the ball of
radius `r`. -/
theorem norm_evalCLM_le_of_norm_le {σ₀ r : ℝ} (hσ₀ : 0 < σ₀) (hσ : ∀ s, σ₀ ≤ w.weight s)
    {x : w.weightedSobolev q} (hx : ‖x‖ ≤ √σ₀ * r) (s : ℝ) : ‖w.evalCLM q s x‖ ≤ r :=
  (w.norm_evalCLM_le_inv_sqrt_mul q hσ₀ hσ s x).trans <| by
    rwa [inv_mul_le_iff₀ (Real.sqrt_pos.2 hσ₀)]

/-- For `N` jointly continuous on `ℝ × closedBall 0 r` and `x` in the ball of radius `σ₀^{1/2} r` of
`W_u`, the section `s ↦ N s (x(s))` is continuous. -/
private theorem continuous_apply_evalCLM {σ₀ r : ℝ} (hσ₀ : 0 < σ₀) (hσ : ∀ s, σ₀ ≤ w.weight s)
    {N : ℝ → E → E} (hNc : ContinuousOn (Function.uncurry N) (univ ×ˢ closedBall 0 r))
    {x : w.weightedSobolev q} (hx : ‖x‖ ≤ √σ₀ * r) : Continuous fun s ↦ N s (w.evalCLM q s x) :=
  hNc.comp_continuous (continuous_id.prodMk (w.continuous_evalCLM_apply q x)) fun s ↦
    ⟨mem_univ _, mem_closedBall_zero_iff.2 (w.norm_evalCLM_le_of_norm_le q hσ₀ hσ hx s)⟩

open scoped Classical in
/-- **The nonlinear pointwise operator `N : W_u → L_u`** of a family of maps `N s : E → E`: it sends
`x` to the section `s ↦ N s (x(s))` when this section lies in `L_u`
(`TauCeti.DegenerateEndWeight.pointwiseMap_eq_ofMemLp`), and to the junk value `0` otherwise. For
the remainder of a map along a curve the first case holds on a ball of `W_u`
(`TauCeti.DegenerateEndWeight.memLp_sqrt_weight_smul_apply`,
`TauCeti.DegenerateEndWeight.memLp_weight_smul_proj_apply`). It is the nonlinear counterpart of
`TauCeti.DegenerateEndWeight.pointwiseCLM`. -/
def pointwiseMap (hq : q ≠ ⊤) (N : ℝ → E → E) (x : w.weightedSobolev q) : w.weightedLp q :=
  if h : MemLp (fun s ↦ √(w.weight s) • N s (w.evalCLM q s x)) q volume ∧
      MemLp (fun s ↦ w.weight s • w.proj s (N s (w.evalCLM q s x))) q volume then
    w.ofMemLp q hq h.1 h.2
  else 0

/-- If the section `s ↦ N s (x(s))` lies in `L_u`, it is the value of the nonlinear pointwise
operator at `x`. -/
theorem pointwiseMap_eq_ofMemLp (hq : q ≠ ⊤) {N : ℝ → E → E} {x : w.weightedSobolev q}
    (h₀ : MemLp (fun s ↦ √(w.weight s) • N s (w.evalCLM q s x)) q volume)
    (h₁ : MemLp (fun s ↦ w.weight s • w.proj s (N s (w.evalCLM q s x))) q volume) :
    w.pointwiseMap q hq N x = w.ofMemLp q hq h₀ h₁ :=
  dite_eq_left ⟨h₀, h₁⟩

/-- If `N s 0 = 0` for every `s`, the nonlinear pointwise operator vanishes at `0`. -/
theorem pointwiseMap_zero (hq : q ≠ ⊤) {N : ℝ → E → E} (hN0 : ∀ s, N s 0 = 0) :
    w.pointwiseMap q hq N 0 = 0 := by
  have h : (fun s ↦ N s (w.evalCLM q s 0)) = 0 := funext fun s ↦ by simp [hN0]
  rw [w.pointwiseMap_eq_ofMemLp q hq (by simp [hN0]) (by simp [hN0])]
  exact (w.ofMemLp_congr_ae hq _ _ (by simp) (by simp) (.of_eq h)).trans
    (w.ofMemLp_zero hq (by simp) (by simp))

section Quadratic

variable {σ₀ M L r : ℝ} (hσ₀ : 0 < σ₀) (hσ : ∀ s, σ₀ ≤ w.weight s) (hP : ∀ s, ‖w.proj s‖ ≤ M)
  {N : ℝ → E → E} (hNc : ContinuousOn (Function.uncurry N) (univ ×ˢ closedBall 0 r))
  (hN : ∀ s x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖N s x - N s y‖ ≤ L / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
include hσ₀ hσ hP hNc hN

/-- **The quadratic remainder estimate in the weighted norms of `L_u`.** Let the weight be at least
`σ₀ > 0` and the operators `P s` have norm at most `M`, and let `N s` be a family of maps, jointly
continuous on `ℝ × closedBall 0 r`, with `‖N s x - N s y‖ ≤ (L / 2) (‖x‖ + ‖y‖) ‖x - y‖` for
`‖x‖, ‖y‖ ≤ r`. Then for `x₁, x₂` in the ball of radius `σ₀^{1/2} r` of `W_u`, the weighted `L^q`
expression `‖σ^{1/2} g‖_{L^q} + ‖σ P g‖_{L^q}` of `g s = N s (x₁ s) - N s (x₂ s)` is at most
`(L (σ₀^{-1/2} + M) / 2) (‖x₁‖_{W_u} + ‖x₂‖_{W_u}) ‖x₁ - x₂‖_{W_u}`. -/
theorem eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_sub_le {x₁ x₂ : w.weightedSobolev q}
    (hx₁ : ‖x₁‖ ≤ √σ₀ * r) (hx₂ : ‖x₂‖ ≤ √σ₀ * r) :
    eLpNorm (fun s ↦ √(w.weight s) •
          (N s (w.evalCLM q s x₁) - N s (w.evalCLM q s x₂))) q volume +
        eLpNorm (fun s ↦ w.weight s • w.proj s
          (N s (w.evalCLM q s x₁) - N s (w.evalCLM q s x₂))) q volume ≤
      ENNReal.ofReal (L * ((√σ₀)⁻¹ + M) / 2 * (‖x₁‖ + ‖x₂‖) * ‖x₁ - x₂‖) := by
  have h := w.eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_le q hσ₀ hσ hP
    ((w.continuous_apply_evalCLM q hσ₀ hσ hNc hx₁).sub
      (w.continuous_apply_evalCLM q hσ₀ hσ hNc hx₂)).aestronglyMeasurable (x₁ := x₁) (x₂ := x₂)
    (y := x₁ - x₂) (K := L / 2) fun s ↦ by
      simpa using hN s _ _ (w.norm_evalCLM_le_of_norm_le q hσ₀ hσ hx₁ s)
        (w.norm_evalCLM_le_of_norm_le q hσ₀ hσ hx₂ s)
  refine h.trans_eq (congrArg ENNReal.ofReal ?_)
  ring

variable (hN0 : ∀ s, N s 0 = 0)
include hN0

/-- The weighted `L^q` expression of the norm of `L_u` is finite on the section `N s (x s)` for `x`
in the ball of radius `σ₀^{1/2} r` of `W_u`, when `N s 0 = 0`: this is the quadratic estimate
against `0`. -/
private theorem eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_apply_ne_top
    {x : w.weightedSobolev q} (hx : ‖x‖ ≤ √σ₀ * r) :
    eLpNorm (fun s ↦ √(w.weight s) • N s (w.evalCLM q s x)) q volume +
      eLpNorm (fun s ↦ w.weight s • w.proj s (N s (w.evalCLM q s x))) q volume ≠ ⊤ := by
  have h := w.eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_sub_le q hσ₀ hσ hP hNc hN hx
    (x₂ := 0) (by simpa using (norm_nonneg _).trans hx)
  simp only [map_zero, hN0, sub_zero] at h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

/-- **The remainder weighted by `σ^{1/2}` lies in `L^q`.** Under the hypotheses of
`TauCeti.DegenerateEndWeight.eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_sub_le`, if
moreover `N s 0 = 0`, then `σ^{1/2} N(x)` lies in `L^q` for every `x` in the ball of radius
`σ₀^{1/2} r` of `W_u`. -/
theorem memLp_sqrt_weight_smul_apply {x : w.weightedSobolev q} (hx : ‖x‖ ≤ √σ₀ * r) :
    MemLp (fun s ↦ √(w.weight s) • N s (w.evalCLM q s x)) q volume :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2 <| lt_top_iff_ne_top.2
    (ENNReal.add_ne_top.1 (w.eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_apply_ne_top q
      hσ₀ hσ hP hNc hN hN0 hx)).1

/-- **The longitudinal component of the remainder lies in `L^q`.** Under the hypotheses of
`TauCeti.DegenerateEndWeight.eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_sub_le`, if
moreover `N s 0 = 0`, then `σ P N(x)` lies in `L^q` for every `x` in the ball of radius
`σ₀^{1/2} r` of `W_u`. -/
theorem memLp_weight_smul_proj_apply {x : w.weightedSobolev q} (hx : ‖x‖ ≤ √σ₀ * r) :
    MemLp (fun s ↦ w.weight s • w.proj s (N s (w.evalCLM q s x))) q volume :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2 <| lt_top_iff_ne_top.2
    (ENNReal.add_ne_top.1 (w.eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_apply_ne_top q
      hσ₀ hσ hP hNc hN hN0 hx)).2

/-- **The nonlinear pointwise operator is quadratic on a ball of `W_u`.** Let the weight be at least
`σ₀ > 0` and the operators `P s` have norm at most `M`, and let `q < ∞`. Let `N s` be a family of
maps, jointly continuous on `ℝ × closedBall 0 r`, with `N s 0 = 0` and
`‖N s x - N s y‖ ≤ (L / 2) (‖x‖ + ‖y‖) ‖x - y‖` for `‖x‖, ‖y‖ ≤ r`. Then
`‖N(x₁) - N(x₂)‖_{L_u} ≤ (L (σ₀^{-1/2} + M) / 2) (‖x₁‖_{W_u} + ‖x₂‖_{W_u}) ‖x₁ - x₂‖_{W_u}`
for `x₁, x₂` in the ball of radius `σ₀^{1/2} r` of `W_u`. -/
theorem norm_pointwiseMap_sub_le (hq : q ≠ ⊤) {x₁ x₂ : w.weightedSobolev q}
    (hx₁ : ‖x₁‖ ≤ √σ₀ * r) (hx₂ : ‖x₂‖ ≤ √σ₀ * r) :
    ‖w.pointwiseMap q hq N x₁ - w.pointwiseMap q hq N x₂‖ ≤
      L * ((√σ₀)⁻¹ + M) / 2 * (‖x₁‖ + ‖x₂‖) * ‖x₁ - x₂‖ := by
  have h := w.eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_sub_le q hσ₀ hσ hP hNc hN hx₁
    hx₂
  have h₀ {x : w.weightedSobolev q} (hx : ‖x‖ ≤ √σ₀ * r) :=
    w.memLp_sqrt_weight_smul_apply q hσ₀ hσ hP hNc hN hN0 hx
  have h₁ {x : w.weightedSobolev q} (hx : ‖x‖ ≤ √σ₀ * r) :=
    w.memLp_weight_smul_proj_apply q hσ₀ hσ hP hNc hN hN0 hx
  rw [w.pointwiseMap_eq_ofMemLp q hq (h₀ hx₁) (h₁ hx₁),
    w.pointwiseMap_eq_ofMemLp q hq (h₀ hx₂) (h₁ hx₂), norm_ofMemLp_sub,
    ← ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (le_add_right le_rfl |>.trans h)) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (le_add_left le_rfl |>.trans h))]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal ?_)
  -- The bound is nonnegative: it vanishes if `x₁ = x₂`, and otherwise `L ≥ 0`.
  have hM : 0 ≤ M := (norm_nonneg _).trans (hP 0)
  by_cases h₁₂ : x₁ = x₂
  · simp [h₁₂]
  obtain ⟨s, hs⟩ : ∃ s, w.evalCLM q s x₁ ≠ w.evalCLM q s x₂ := by
    by_contra! h'
    exact h₁₂ (w.ext_evalCLM q h')
  have hpos : 0 < (‖w.evalCLM q s x₁‖ + ‖w.evalCLM q s x₂‖) *
      ‖w.evalCLM q s x₁ - w.evalCLM q s x₂‖ := by
    have h₁ := norm_pos_iff.2 (sub_ne_zero.2 hs)
    exact mul_pos (h₁.trans_le (norm_sub_le _ _)) h₁
  have hL : 0 ≤ L := by
    have h' := (norm_nonneg _).trans (hN s _ _ (w.norm_evalCLM_le_of_norm_le q hσ₀ hσ hx₁ s)
      (w.norm_evalCLM_le_of_norm_le q hσ₀ hσ hx₂ s))
    rw [mul_assoc] at h'
    have := nonneg_of_mul_nonneg_left h' hpos
    linarith
  positivity

end Quadratic

/-- **The quadratic remainder of a map along a curve, from `W_u` to `L_u`.** Let `u` be a continuous
curve in `E` and `n : E → E` a map that is differentiable on the closed balls of radius `r` about
the points of `u`, with `‖dn(z) - dn(u s)‖ ≤ L ‖z - u s‖` there. Let the weight be at least
`σ₀ > 0`, the operators `P s` have norm at most `M`, and `q < ∞`. Then the nonlinear part
`N s x = n(u s + x) - n(u s) - dn(u s) x` of `n` along `u` satisfies
`‖N(x₁) - N(x₂)‖_{L_u} ≤ (L (σ₀^{-1/2} + M) / 2) (‖x₁‖_{W_u} + ‖x₂‖_{W_u}) ‖x₁ - x₂‖_{W_u}`
for `x₁, x₂` in the ball of radius `σ₀^{1/2} r` of `W_u`. -/
theorem norm_pointwiseMap_nonlinearRemainder_sub_le {σ₀ M L r : ℝ} (hσ₀ : 0 < σ₀)
    (hσ : ∀ s, σ₀ ≤ w.weight s) (hP : ∀ s, ‖w.proj s‖ ≤ M) {n : E → E} {u : ℝ → E}
    (hu : Continuous u) (hn : ∀ s, ∀ z ∈ closedBall (u s) r, DifferentiableAt ℝ n z)
    (hn' : ∀ s, ∀ z ∈ closedBall (u s) r, ‖fderiv ℝ n z - fderiv ℝ n (u s)‖ ≤ L * ‖z - u s‖)
    (hq : q ≠ ⊤) {x₁ x₂ : w.weightedSobolev q} (hx₁ : ‖x₁‖ ≤ √σ₀ * r) (hx₂ : ‖x₂‖ ≤ √σ₀ * r) :
    ‖w.pointwiseMap q hq (nonlinearRemainder n u) x₁ -
        w.pointwiseMap q hq (nonlinearRemainder n u) x₂‖ ≤
      L * ((√σ₀)⁻¹ + M) / 2 * (‖x₁‖ + ‖x₂‖) * ‖x₁ - x₂‖ :=
  w.norm_pointwiseMap_sub_le q hσ₀ hσ hP (continuousOn_nonlinearRemainder hu hn hn')
    (fun s _ _ ↦ norm_nonlinearRemainder_sub_le (hn s) (hn' s)) (nonlinearRemainder_zero n u) hq
    hx₁ hx₂

end DegenerateEndWeight

end TauCeti
