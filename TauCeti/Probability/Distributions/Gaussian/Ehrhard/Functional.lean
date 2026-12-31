/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Quantile
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential.StdGaussian
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Gaussian.ShiftInequality
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# The functional form of Ehrhard's inequality

Let `γ` be the standard Gaussian law on a finite-dimensional real inner product space `E`, and let
`Φ` be the distribution function of the standard Gaussian law on the line. If `f`, `g` and `h` are
real Lipschitz functions on `E` with

`θ f(x) + (1 - θ) g(y) ≤ h(θ x + (1 - θ) y)` for all `x` and `y`, where `0 ≤ θ ≤ 1`,

then the same inequality holds between their Gaussian averages on the probit scale:

`θ Φ⁻¹(∫ Φ(f) dγ) + (1 - θ) Φ⁻¹(∫ Φ(g) dγ) ≤ Φ⁻¹(∫ Φ(h) dγ)`.

This is Borell's functional form of Ehrhard's inequality. Applied to steep Lipschitz functions of
the distance to a set, it gives Ehrhard's inequality for the Gaussian measure of the Minkowski
combination `θ A + (1 - θ) B`; see `TauCeti.Probability.ehrhard_inequality_convex`.

## The proof

Let `u_f(s, ·) = Φ⁻¹(P_s Φ(f))`, where `P_s` is the heat semigroup. At `s = 0` this is `f`, and at
`s = 1/2` its value at the origin is the Gaussian average above. The heat equation for `Φ(u_f)`
becomes

`∂ₛu = Δu - u ‖∇u‖²`,

and `u_f(s, ·)` keeps the Lipschitz constant of `f`, by the Gaussian shift inequality. The claim
is that the assumption persists in time:
`θ u_f(s, x) + (1 - θ) u_g(s, y) ≤ u_h(s, θ x + (1 - θ) y)`. This is a maximum principle for the
difference of the two sides as a function of `(x, y)`, with a small multiple of
`e^{κ s} (1 + ‖x‖² + ‖y‖²)` subtracted to confine its maxima to a ball. At an interior spatial
maximum of the difference:

* the three gradients agree up to the small term, by the first-order conditions in `x` and `y`;
* `θ Δu_f + (1 - θ) Δu_g ≤ Δu_h` up to the small term, by the second-order condition along the
  diagonal directions `(v, v)`, along which `θ x + (1 - θ) y` moves by `v`;
* so the reaction terms combine to `-(θ u_f + (1 - θ) u_g - u_h) ‖∇u_h‖²` up to the small term,
  which is nonpositive where the difference is nonnegative.

For large `κ` the growth of the subtracted term beats all the errors, and the time derivative is
nonpositive there, as the parabolic maximum principle requires.

## Main results

* `TauCeti.Probability.ehrhard_inequality_lipschitz`: the functional inequality for Lipschitz
  functions.

## References

* A. Ehrhard, *Symétrisation dans l'espace de Gauss*, Math. Scand. 53 (1983), 281–301.
* C. Borell, *The Ehrhard inequality*, C. R. Math. Acad. Sci. Paris 337 (2003), 663–666.
-/

public section

open InnerProductSpace Laplacian MeasureTheory ProbabilityTheory Set
open scoped Gradient NNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Spatial maxima of the doubled difference

For `C²` functions `a`, `b`, `c` on `E`, this section studies a local maximum of
`(x, y) ↦ l a(x) + (1 - l) b(y) - c(l x + (1 - l) y) - P (1 + ‖x‖² + ‖y‖²)`. -/

section Doubling

/-- If `l (p - q) = 2 P x`, with `p` and `q` of norm at most `K` and `|t| ≤ C + K ‖x‖`, then
`l t ‖q‖²` exceeds `l t ‖p‖²` by at most `4 K (C + K) P (1 + ‖x‖²)`. -/
private theorem mul_norm_sq_sub_le {p q x : E} {l P t C K : ℝ} (hP : 0 ≤ P)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hp : ‖p‖ ≤ K) (hq : ‖q‖ ≤ K) (ht : |t| ≤ C + K * ‖x‖)
    (h : l • (p - q) = (2 * P) • x) :
    l * (t * ‖q‖ ^ 2) - l * (t * ‖p‖ ^ 2) ≤ 4 * K * (C + K) * P * (1 + ‖x‖ ^ 2) := by
  have h1 : l * (‖q‖ ^ 2 - ‖p‖ ^ 2) = -(2 * P * ⟪x, p + q⟫) := by
    rw [← real_inner_smul_left, ← h, real_inner_smul_left, inner_sub_left, inner_add_right,
      inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm q p]
    ring
  have h2 : |⟪x, p + q⟫| ≤ ‖x‖ * (2 * K) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (by linarith [norm_add_le p q]) (norm_nonneg x))
  have h3 : |t| * |⟪x, p + q⟫| ≤ (C + K * ‖x‖) * (‖x‖ * (2 * K)) :=
    mul_le_mul ht h2 (abs_nonneg _) ((abs_nonneg t).trans ht)
  have h4 : (C + K * ‖x‖) * ‖x‖ ≤ (C + K) * (1 + ‖x‖ ^ 2) := by
    have h5 : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
    nlinarith [mul_le_mul_of_nonneg_left h5 hC]
  calc l * (t * ‖q‖ ^ 2) - l * (t * ‖p‖ ^ 2) = t * (l * (‖q‖ ^ 2 - ‖p‖ ^ 2)) := by ring
    _ = 2 * P * -(t * ⟪x, p + q⟫) := by rw [h1]; ring
    _ ≤ 2 * P * (|t| * |⟪x, p + q⟫|) := by
        rw [← abs_mul]
        exact mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)
    _ ≤ 2 * P * ((C + K * ‖x‖) * (‖x‖ * (2 * K))) := by gcongr
    _ = 4 * K * P * ((C + K * ‖x‖) * ‖x‖) := by ring
    _ ≤ 4 * K * P * ((C + K) * (1 + ‖x‖ ^ 2)) := by gcongr
    _ = _ := by ring

variable [FiniteDimensional ℝ E]

/-- The first-order conditions at a local maximum of the doubled difference. -/
private theorem smul_gradient_sub_eq_of_isLocalMax {a b c : E → ℝ} (ha : ContDiff ℝ 2 a)
    (hb : ContDiff ℝ 2 b) (hc : ContDiff ℝ 2 c) {l P : ℝ} {x y : E}
    (hmax : IsLocalMax (fun z : E × E ↦ l * a z.1 + (1 - l) * b z.2 - c (l • z.1 + (1 - l) • z.2) -
      P * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) (x, y)) :
    l • (∇ a x - ∇ c (l • x + (1 - l) • y)) = (2 * P) • x ∧
      (1 - l) • (∇ b y - ∇ c (l • x + (1 - l) • y)) = (2 * P) • y := by
  have hgrad {f : E → ℝ} (hf : ContDiff ℝ 2 f) (w : E) : HasFDerivAt f (innerSL ℝ (∇ f w)) w :=
    ((hf.differentiable two_ne_zero) w).hasGradientAt.hasFDerivAt
  have hsq (w : E) : HasFDerivAt (fun v : E ↦ ‖v‖ ^ 2) (2 • innerSL ℝ w) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  refine ⟨?_, ?_⟩
  · have h1 : IsLocalMax (fun v ↦ l * a v + (1 - l) * b y - c (l • v + (1 - l) • y) -
        P * (1 + ‖v‖ ^ 2 + ‖y‖ ^ 2)) x :=
      IsMaxFilter.comp_of_tendsto (g := fun v ↦ (v, y)) hmax
        (Continuous.tendsto' (by fun_prop) _ _ rfl)
    have h2 := h1.hasFDerivAt_eq_zero (((((hgrad ha x).const_mul l).add_const _).sub
      ((hgrad hc _).comp x (((hasFDerivAt_id x).const_smul l).add_const ((1 - l) • y)))).sub
      ((((hsq x).const_add 1).add_const (‖y‖ ^ 2)).const_mul P))
    refine ext_inner_right ℝ fun v ↦ ?_
    have h3 := DFunLike.congr_fun h2 v
    simp [inner_smul_left, inner_sub_left] at h3 ⊢
    linarith
  · have h1 : IsLocalMax (fun v ↦ l * a x + (1 - l) * b v - c (l • x + (1 - l) • v) -
        P * (1 + ‖x‖ ^ 2 + ‖v‖ ^ 2)) y :=
      IsMaxFilter.comp_of_tendsto (g := fun v ↦ (x, v)) hmax
        (Continuous.tendsto' (by fun_prop) _ _ rfl)
    have h2 := h1.hasFDerivAt_eq_zero ((((hgrad hb y).const_mul (1 - l)).const_add _ |>.sub
      ((hgrad hc _).comp y (((hasFDerivAt_id y).const_smul (1 - l)).const_add (l • x)))).sub
      (((hsq y).const_add (1 + ‖x‖ ^ 2)).const_mul P))
    refine ext_inner_right ℝ fun v ↦ ?_
    have h3 := DFunLike.congr_fun h2 v
    simp [inner_smul_left, inner_sub_left] at h3 ⊢
    linarith

/-- The Laplacian of the combination of functions that occurs in the second-order condition. -/
private theorem laplacian_combination {a b c p q : E → ℝ} {z : E} (ha : ContDiffAt ℝ 2 a z)
    (hb : ContDiffAt ℝ 2 b z) (hc : ContDiffAt ℝ 2 c z) (hp : ContDiffAt ℝ 2 p z)
    (hq : ContDiffAt ℝ 2 q z) (l l' P : ℝ) :
    ContDiffAt ℝ 2 (l • a + l' • b - c - P • ((fun _ ↦ 1) + p + q)) z ∧
      Δ (l • a + l' • b - c - P • ((fun _ ↦ 1) + p + q) : E → ℝ) z =
        l * Δ a z + l' * Δ b z - Δ c z - P * (Δ p z + Δ q z) := by
  have hla : ContDiffAt ℝ 2 (l • a) z := ha.const_smul l
  have hlb : ContDiffAt ℝ 2 (l' • b) z := hb.const_smul l'
  have hab : ContDiffAt ℝ 2 (l • a + l' • b) z := hla.add hlb
  have habc : ContDiffAt ℝ 2 (l • a + l' • b - c) z := hab.sub hc
  have h1 : ContDiffAt ℝ 2 (fun _ : E ↦ (1 : ℝ)) z := contDiffAt_const
  have h1p : ContDiffAt ℝ 2 ((fun _ ↦ 1) + p) z := h1.add hp
  have hpq : ContDiffAt ℝ 2 ((fun _ ↦ 1) + p + q) z := h1p.add hq
  have hP : ContDiffAt ℝ 2 (P • ((fun _ ↦ 1) + p + q)) z := hpq.const_smul P
  refine ⟨habc.sub hP, ?_⟩
  rw [habc.laplacian_sub hP, hab.laplacian_sub hc, hla.laplacian_add hlb, laplacian_smul _ ha,
    laplacian_smul _ hb, laplacian_smul _ hpq, h1p.laplacian_add hq, h1.laplacian_add hp,
    laplacian_const]
  simp only [smul_eq_mul, Pi.zero_apply, zero_add]

/-- The second-order condition at a local maximum of the doubled difference, along the diagonal
directions `(v, v)`. -/
private theorem laplacian_combination_le_of_isLocalMax {a b c : E → ℝ} (ha : ContDiff ℝ 2 a)
    (hb : ContDiff ℝ 2 b) (hc : ContDiff ℝ 2 c) {l P : ℝ} {x y : E}
    (hmax : IsLocalMax (fun z : E × E ↦ l * a z.1 + (1 - l) * b z.2 - c (l • z.1 + (1 - l) • z.2) -
      P * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) (x, y)) :
    l * Δ a x + (1 - l) * Δ b y - Δ c (l • x + (1 - l) • y) ≤ 4 * Module.finrank ℝ E * P := by
  rw [← zero_add x, ← zero_add y] at hmax
  have h1 : IsLocalMax (fun v ↦ l * a (v + x) + (1 - l) * b (v + y) -
      c (l • (v + x) + (1 - l) • (v + y)) - P * (1 + ‖v + x‖ ^ 2 + ‖v + y‖ ^ 2)) 0 :=
    IsMaxFilter.comp_of_tendsto (g := fun v ↦ (v + x, v + y)) (b := (0 : E)) hmax
      (Continuous.tendsto' (by fun_prop) _ _ rfl)
  have h2 : (fun v ↦ l * a (v + x) + (1 - l) * b (v + y) -
      c (l • (v + x) + (1 - l) • (v + y)) - P * (1 + ‖v + x‖ ^ 2 + ‖v + y‖ ^ 2)) =
      l • (fun v ↦ a (v + x)) + (1 - l) • (fun v ↦ b (v + y)) -
        (fun v ↦ c (v + (l • x + (1 - l) • y))) -
          P • ((fun _ ↦ 1) + (fun v ↦ ‖v + x‖ ^ 2) + (fun v ↦ ‖v + y‖ ^ 2)) := by
    ext v
    have : l • (v + x) + (1 - l) • (v + y) = v + (l • x + (1 - l) • y) := by module
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, this]
  have hs {f : E → ℝ} (hf : ContDiff ℝ 2 f) (w : E) : ContDiffAt ℝ 2 (fun v ↦ f (v + w)) 0 := by
    fun_prop
  have hΔ (f : E → ℝ) (w : E) : Δ (fun v ↦ f (v + w)) 0 = Δ f w := by
    rw [laplacian_comp_add_right]
    exact congrArg (Δ f) (zero_add w)
  have hX : ContDiffAt ℝ 2 (fun v : E ↦ ‖v + x‖ ^ 2) 0 := hs (contDiff_norm_sq ℝ) x
  have hY : ContDiffAt ℝ 2 (fun v : E ↦ ‖v + y‖ ^ 2) 0 := hs (contDiff_norm_sq ℝ) y
  have hΔX : Δ (fun v : E ↦ ‖v + x‖ ^ 2) 0 = 2 * Module.finrank ℝ E :=
    (hΔ (fun v ↦ ‖v‖ ^ 2) x).trans (laplacian_norm_sq x)
  have hΔY : Δ (fun v : E ↦ ‖v + y‖ ^ 2) 0 = 2 * Module.finrank ℝ E :=
    (hΔ (fun v ↦ ‖v‖ ^ 2) y).trans (laplacian_norm_sq y)
  obtain ⟨hcd, h3⟩ := laplacian_combination (hs ha x) (hs hb y) (hs hc (l • x + (1 - l) • y))
    hX hY l (1 - l) P
  rw [h2] at h1
  have h4 := laplacian_nonpos_of_isLocalMax hcd h1
  rw [h3, hΔ a x, hΔ b y, hΔ c (l • x + (1 - l) • y), hΔX, hΔY] at h4
  linarith

/-- At a local maximum of the doubled difference where `c` lies below the combination of `a` and
`b`, the combination of the operators `u ↦ Δu - u ‖∇u‖²` is bounded by a multiple of the
subtracted term `P (1 + ‖x‖² + ‖y‖²)`. The multiple depends only on the dimension and on the bounds
for the functions and their gradients. -/
private theorem reaction_le {a b c : E → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (hc : ContDiff ℝ 2 c) {l P C K : ℝ} {x y : E} (hP : 0 ≤ P) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (haK : ‖∇ a x‖ ≤ K) (hbK : ‖∇ b y‖ ≤ K) (hcK : ‖∇ c (l • x + (1 - l) • y)‖ ≤ K)
    (haC : |a x| ≤ C + K * ‖x‖) (hbC : |b y| ≤ C + K * ‖y‖)
    (hpos : c (l • x + (1 - l) • y) ≤ l * a x + (1 - l) * b y)
    (hmax : IsLocalMax (fun z : E × E ↦ l * a z.1 + (1 - l) * b z.2 - c (l • z.1 + (1 - l) • z.2) -
      P * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) (x, y)) :
    l * (Δ a x - a x * ‖∇ a x‖ ^ 2) + (1 - l) * (Δ b y - b y * ‖∇ b y‖ ^ 2) -
        (Δ c (l • x + (1 - l) • y) - c (l • x + (1 - l) • y) * ‖∇ c (l • x + (1 - l) • y)‖ ^ 2) ≤
      (4 * Module.finrank ℝ E + 8 * K * (C + K)) * (P * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)) := by
  obtain ⟨hx, hy⟩ := smul_gradient_sub_eq_of_isLocalMax ha hb hc hmax
  have hΔ := laplacian_combination_le_of_isLocalMax ha hb hc hmax
  set m := l • x + (1 - l) • y
  have h1 := mul_norm_sq_sub_le hP hK hC haK hcK haC hx
  have h2 := mul_norm_sq_sub_le hP hK hC hbK hcK hbC hy
  have h3 : 0 ≤ (l * a x + (1 - l) * b y - c m) * ‖∇ c m‖ ^ 2 :=
    mul_nonneg (sub_nonneg.2 hpos) (sq_nonneg _)
  have h4 : 4 * Module.finrank ℝ E * P ≤
      4 * Module.finrank ℝ E * (P * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)) := by
    gcongr
    exact le_mul_of_one_le_right hP (by nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖])
  have h5 : 4 * K * (C + K) * P * (1 + ‖x‖ ^ 2) + 4 * K * (C + K) * P * (1 + ‖y‖ ^ 2) ≤
      8 * K * (C + K) * (P * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)) := by
    have : 0 ≤ 4 * K * (C + K) * P * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by positivity
    linarith
  linarith

end Doubling

/-! ### The heat flow on the probit scale -/

section HeatFlow

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The heat flow of `Φ ∘ f`, read on the probit scale: `Φ⁻¹(P_s Φ(f))`. -/
private noncomputable def probitHeat (f : E → ℝ) (s : ℝ) (x : E) : ℝ :=
  (gaussianReal 0 1).quantile (heatCauchyPotential (fun y ↦ cdf (gaussianReal 0 1) (f y)) s x)

variable {f : E → ℝ} {K : ℝ≥0} {s : ℝ}

private theorem norm_cdf_le_one (y : ℝ) : ‖cdf (gaussianReal 0 1) y‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
  exact cdf_le_one _ _

/-- The heat flow of `Φ ∘ f` is an average of translates of `Φ ∘ f`. -/
private theorem heatCauchyPotential_cdf_eq (f : E → ℝ) (s : ℝ) (x : E) :
    heatCauchyPotential (fun y ↦ cdf (gaussianReal 0 1) (f y)) s x =
      ∫ z, cdf (gaussianReal 0 1) (f (x + z)) ∂(stdGaussian E).map (√(2 * s) • ·) := by
  have h := integral_comp_add_map_sqrt_smul_stdGaussian
    (fun y ↦ cdf (gaussianReal 0 1) (f y)) (2 * s) x
  rw [mul_div_cancel_left₀ s two_ne_zero] at h
  exact h.symm

/-- The heat flow of `Φ ∘ f` takes values in the open unit interval, where `Φ⁻¹` is smooth. -/
private theorem heatCauchyPotential_cdf_mem_Ioo (hf : Continuous f) (s : ℝ) (x : E) :
    heatCauchyPotential (fun y ↦ cdf (gaussianReal 0 1) (f y)) s x ∈ Ioo 0 1 := by
  rw [heatCauchyPotential_cdf_eq]
  exact integral_cdf_gaussianReal_mem_Ioo (by fun_prop) 0 one_ne_zero

private theorem cdf_probitHeat (hf : Continuous f) (s : ℝ) (x : E) :
    cdf (gaussianReal 0 1) (probitHeat f s x) =
      heatCauchyPotential (fun y ↦ cdf (gaussianReal 0 1) (f y)) s x :=
  cdf_quantile_gaussianReal 0 one_ne_zero (heatCauchyPotential_cdf_mem_Ioo hf s x)

private theorem continuous_probitHeat (hf : Continuous f) :
    Continuous fun q : ℝ × E ↦ probitHeat f q.1 q.2 :=
  (contDiffOn_quantile_gaussianReal 0 1 (n := 0)).continuousOn.comp_continuous
    (continuous_heatCauchyPotential
      ((contDiff_cdf_gaussianReal 0 one_ne_zero (n := 0)).continuous.comp hf)
      fun _ ↦ norm_cdf_le_one _)
    fun q ↦ heatCauchyPotential_cdf_mem_Ioo hf q.1 q.2

/-- The initial value of the heat flow on the probit scale. -/
private theorem probitHeat_zero (f : E → ℝ) : probitHeat f 0 = f := by
  ext x
  rw [probitHeat, heatCauchyPotential_zero, quantile_cdf_gaussianReal 0 one_ne_zero]

/-- On the probit scale the heat flow keeps the Lipschitz constant of the initial value. -/
private theorem lipschitzWith_probitHeat (hf : LipschitzWith K f) (s : ℝ) :
    LipschitzWith K (probitHeat f s) := by
  refine LipschitzWith.of_le_add_mul K fun x y ↦ ?_
  have hc := hf.continuous
  rw [probitHeat, probitHeat, heatCauchyPotential_cdf_eq, heatCauchyPotential_cdf_eq]
  refine quantile_integral_cdf_gaussianReal_le_add (by fun_prop) (by fun_prop)
    (by positivity) (.of_forall fun z ↦ ?_)
  simpa using hf.le_add_mul (x + z) (y + z)

private theorem contDiff_probitHeat (hf : Continuous f) (hs : 0 < s) :
    ContDiff ℝ 2 (probitHeat f s) := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  have hx := heatCauchyPotential_cdf_mem_Ioo hf s x
  exact ((contDiffOn_quantile_gaussianReal 0 1 (n := 2)).contDiffAt (Ioo_mem_nhds hx.1 hx.2)).comp x
    ((contDiff_heatCauchyPotential (.of_forall fun _ ↦ norm_cdf_le_one _) hs).of_le
      (by exact_mod_cast le_top)).contDiffAt

/-- The heat equation on the probit scale: `∂ₛu = Δu - u ‖∇u‖²`. -/
private theorem hasDerivAt_probitHeat (hf : Continuous f) (hs : 0 < s) (x : E) :
    HasDerivAt (fun r ↦ probitHeat f r x)
      (Δ (probitHeat f s) x - probitHeat f s x * ‖∇ (probitHeat f s) x‖ ^ 2) s := by
  have hφ : gaussianPDFReal 0 1 (probitHeat f s x) ≠ 0 :=
    (gaussianPDFReal_pos _ _ _ one_ne_zero).ne'
  have hd : deriv (cdf (gaussianReal 0 1)) = gaussianPDFReal 0 1 :=
    funext fun y ↦ (hasDerivAt_cdf_gaussianReal 0 one_ne_zero y).deriv
  have hcomp : cdf (gaussianReal 0 1) ∘ probitHeat f s =
      heatCauchyPotential (fun y ↦ cdf (gaussianReal 0 1) (f y)) s :=
    funext fun y ↦ cdf_probitHeat hf s y
  have hΔ : Δ (heatCauchyPotential (fun y ↦ cdf (gaussianReal 0 1) (f y)) s) x =
      gaussianPDFReal 0 1 (probitHeat f s x) *
        (Δ (probitHeat f s) x - probitHeat f s x * ‖∇ (probitHeat f s) x‖ ^ 2) := by
    rw [← hcomp, ContDiffAt.laplacian_comp
      (contDiff_cdf_gaussianReal 0 one_ne_zero (n := 2)).contDiffAt
      (contDiff_probitHeat hf hs).contDiffAt, hd, (hasDerivAt_gaussianPDFReal 0 1 _).deriv]
    simp only [sub_zero, NNReal.coe_one, div_one]
    ring
  have h := (hasDerivAt_quantile_gaussianReal 0 1 (heatCauchyPotential_cdf_mem_Ioo hf s x)).comp s
    (hasDerivAt_heatCauchyPotential_of_ae_norm_le (.of_forall fun _ ↦ norm_cdf_le_one _) hs x)
  refine h.congr_deriv ?_
  rw [hΔ]
  exact inv_mul_cancel_left₀ hφ _

private theorem norm_gradient_probitHeat_le (hf : LipschitzWith K f) (s : ℝ) (x : E) :
    ‖∇ (probitHeat f s) x‖ ≤ K := by
  rw [norm_gradient_eq_norm_fderiv]
  exact norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_probitHeat hf s)

/-- On a bounded time interval the heat flow on the probit scale grows at most linearly in space,
uniformly in time. -/
private theorem exists_abs_probitHeat_le (hf : LipschitzWith K f) (T : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Icc 0 T, ∀ x, |probitHeat f s x| ≤ C + K * ‖x‖ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T)
    (f := fun s ↦ probitHeat f s (0 : E))
    ((continuous_probitHeat hf.continuous).comp (by fun_prop : Continuous fun s : ℝ ↦
      (s, (0 : E)))).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s hs x ↦ ?_⟩
  have h1 := (lipschitzWith_probitHeat hf s).dist_le_mul x 0
  rw [Real.dist_eq, dist_zero_right] at h1
  have h2 := hC s hs
  rw [Real.norm_eq_abs] at h2
  have h3 := abs_sub_abs_le_abs_sub (probitHeat f s x) (probitHeat f s 0)
  linarith [le_max_left C 0]

/-- For every `ε > 0`, the quadratic `ε (1 + ρ²)` exceeds the affine function `2 (C + K ρ)` at
arbitrarily large `ρ`. -/
private theorem exists_radius {C K ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (r : ℝ) :
    ∃ ρ, r ≤ ρ ∧ 2 * (C + K * ρ) ≤ ε * (1 + ρ ^ 2) := by
  refine ⟨max (max r 1) (2 * (C + K) / ε), (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  set ρ := max (max r 1) (2 * (C + K) / ε)
  have h1 : 1 ≤ ρ := (le_max_right _ _).trans (le_max_left _ _)
  have h2 : 2 * (C + K) ≤ ε * ρ := (div_le_iff₀' hε).1 (le_max_right _ _)
  nlinarith [mul_le_mul_of_nonneg_right h2 (zero_le_one.trans h1),
    mul_nonneg hC (sub_nonneg.2 h1)]

/-! ### The maximum principle for the doubled difference -/

variable {g h : E → ℝ} {l C ε κ T : ℝ}

/-- The doubled difference of the heat flows of `f`, `g` and `h` on the probit scale, with the
confining term `ε e^{κ s} (1 + ‖x‖² + ‖y‖²)` subtracted. -/
private noncomputable def doubledGap (f g h : E → ℝ) (l ε κ s : ℝ) (z : E × E) : ℝ :=
  l * probitHeat f s z.1 + (1 - l) * probitHeat g s z.2 - probitHeat h s (l • z.1 + (1 - l) • z.2) -
    ε * Real.exp (κ * s) * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)

private theorem continuous_doubledGap (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (l ε κ : ℝ) : Continuous (Function.uncurry (doubledGap f g h l ε κ)) := by
  have hcf : Continuous fun q : ℝ × E × E ↦ probitHeat f q.1 q.2.1 :=
    (continuous_probitHeat hf).comp (g := fun q : ℝ × E ↦ probitHeat f q.1 q.2)
      (f := fun q : ℝ × E × E ↦ (q.1, q.2.1)) (by fun_prop)
  have hcg : Continuous fun q : ℝ × E × E ↦ probitHeat g q.1 q.2.2 :=
    (continuous_probitHeat hg).comp (g := fun q : ℝ × E ↦ probitHeat g q.1 q.2)
      (f := fun q : ℝ × E × E ↦ (q.1, q.2.2)) (by fun_prop)
  have hch : Continuous fun q : ℝ × E × E ↦ probitHeat h q.1 (l • q.2.1 + (1 - l) • q.2.2) :=
    (continuous_probitHeat hh).comp (g := fun q : ℝ × E ↦ probitHeat h q.1 q.2)
      (f := fun q : ℝ × E × E ↦ (q.1, l • q.2.1 + (1 - l) • q.2.2)) (by fun_prop)
  exact ((((hcf.const_mul l).add (hcg.const_mul (1 - l))).sub hch).sub
    (by fun_prop : Continuous fun q : ℝ × E × E ↦
      ε * Real.exp (κ * q.1) * (1 + ‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2)))

/-- The time derivative of the doubled difference. -/
private theorem hasDerivAt_doubledGap (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hs : 0 < s) (l ε κ : ℝ) (z : E × E) : HasDerivAt (fun r ↦ doubledGap f g h l ε κ r z)
      (l * (Δ (probitHeat f s) z.1 - probitHeat f s z.1 * ‖∇ (probitHeat f s) z.1‖ ^ 2) +
        (1 - l) * (Δ (probitHeat g s) z.2 - probitHeat g s z.2 * ‖∇ (probitHeat g s) z.2‖ ^ 2) -
        (Δ (probitHeat h s) (l • z.1 + (1 - l) • z.2) - probitHeat h s (l • z.1 + (1 - l) • z.2) *
          ‖∇ (probitHeat h s) (l • z.1 + (1 - l) • z.2)‖ ^ 2) -
        κ * (ε * Real.exp (κ * s) * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))) s := by
  have hexp : HasDerivAt (fun r ↦ ε * Real.exp (κ * r) * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))
      (κ * (ε * Real.exp (κ * s) * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))) s := by
    refine ((((hasDerivAt_id s).const_mul κ).exp.const_mul ε).mul_const _).congr_deriv ?_
    simp only [id_eq]
    ring
  exact ((((hasDerivAt_probitHeat hf hs z.1).const_mul l).add
    ((hasDerivAt_probitHeat hg hs z.2).const_mul (1 - l))).sub
    (hasDerivAt_probitHeat hh hs _)).sub hexp

/-- At a positive spatial local maximum of the doubled difference its time derivative is
nonpositive, once the rate `κ` is large. -/
private theorem deriv_doubledGap_nonpos (hf : LipschitzWith K f) (hg : LipschitzWith K g)
    (hh : LipschitzWith K h) (hs : 0 < s) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hfC : ∀ x, |probitHeat f s x| ≤ C + K * ‖x‖) (hgC : ∀ x, |probitHeat g s x| ≤ C + K * ‖x‖)
    (hκ : κ = 4 * Module.finrank ℝ E + 8 * K * (C + K)) {z : E × E}
    (hmax : IsLocalMax (doubledGap f g h l ε κ s) z) (hpos : 0 < doubledGap f g h l ε κ s z) :
    deriv (fun r ↦ doubledGap f g h l ε κ r z) s ≤ 0 := by
  have hR : 0 ≤ ε * Real.exp (κ * s) * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by positivity
  have hle : probitHeat h s (l • z.1 + (1 - l) • z.2) ≤
      l * probitHeat f s z.1 + (1 - l) * probitHeat g s z.2 := by
    rw [doubledGap] at hpos
    linarith
  have h1 := reaction_le (contDiff_probitHeat hf.continuous hs)
    (contDiff_probitHeat hg.continuous hs) (contDiff_probitHeat hh.continuous hs)
    (P := ε * Real.exp (κ * s)) (by positivity) K.coe_nonneg hC
    (norm_gradient_probitHeat_le hf s z.1) (norm_gradient_probitHeat_le hg s z.2)
    (norm_gradient_probitHeat_le hh s _) (hfC z.1) (hgC z.2) hle hmax
  rw [(hasDerivAt_doubledGap hf.continuous hg.continuous hh.continuous hs l ε κ z).deriv]
  rw [← hκ] at h1
  linarith

/-- On a large sphere the confining term makes the doubled difference nonpositive. -/
private theorem doubledGap_nonpos_of_norm_eq (hl₀ : 0 ≤ l) (hl₁ : l ≤ 1) (hs : 0 ≤ s) (hε : 0 ≤ ε)
    (hκ : 0 ≤ κ) (hfC : ∀ x, |probitHeat f s x| ≤ C + K * ‖x‖)
    (hgC : ∀ x, |probitHeat g s x| ≤ C + K * ‖x‖) (hhC : ∀ x, |probitHeat h s x| ≤ C + K * ‖x‖)
    {ρ : ℝ} (hρ : 2 * (C + K * ρ) ≤ ε * (1 + ρ ^ 2)) {z : E × E} (hz : ‖z‖ = ρ) :
    doubledGap f g h l ε κ s z ≤ 0 := by
  have hbound {u : E → ℝ} (hu : ∀ x, |probitHeat u s x| ≤ C + K * ‖x‖) {x : E} (hx : ‖x‖ ≤ ρ) :
      |probitHeat u s x| ≤ C + K * ρ := (hu x).trans (by gcongr)
  have hz₁ : ‖z.1‖ ≤ ρ := (norm_fst_le z).trans_eq hz
  have hz₂ : ‖z.2‖ ≤ ρ := (norm_snd_le z).trans_eq hz
  have hz₃ : ‖l • z.1 + (1 - l) • z.2‖ ≤ ρ :=
    mem_closedBall_zero_iff.1 (convex_closedBall (0 : E) ρ (mem_closedBall_zero_iff.2 hz₁)
      (mem_closedBall_zero_iff.2 hz₂) hl₀ (sub_nonneg.2 hl₁) (add_sub_cancel l 1))
  have hf' := (le_abs_self _).trans (hbound hfC hz₁)
  have hg' := (le_abs_self _).trans (hbound hgC hz₂)
  have hh' := (neg_le_abs _).trans (hbound hhC hz₃)
  have hρz : ρ ^ 2 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
    rw [← hz, Prod.norm_def]
    rcases max_cases ‖z.1‖ ‖z.2‖ with h | h <;> rw [h.1] <;>
      linarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
  have hexp : ε ≤ ε * Real.exp (κ * s) :=
    le_mul_of_one_le_right hε (Real.one_le_exp (mul_nonneg hκ hs))
  have hR : ε * (1 + ρ ^ 2) ≤ ε * Real.exp (κ * s) * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) :=
    mul_le_mul hexp (by linarith) (by positivity) (by positivity)
  rw [doubledGap]
  linarith [mul_le_mul_of_nonneg_left hf' hl₀, mul_le_mul_of_nonneg_left hg' (sub_nonneg.2 hl₁)]

/-- The inequality `l f(x) + (1 - l) g(y) ≤ h(l x + (1 - l) y)` persists along the heat flow on the
probit scale. -/
private theorem mul_probitHeat_add_le (hf : LipschitzWith K f) (hg : LipschitzWith K g)
    (hh : LipschitzWith K h) (hl₀ : 0 ≤ l) (hl₁ : l ≤ 1)
    (hfgh : ∀ x y, l * f x + (1 - l) * g y ≤ h (l • x + (1 - l) • y)) (hT : 0 ≤ T) (x y : E) :
    l * probitHeat f T x + (1 - l) * probitHeat g T y ≤
      probitHeat h T (l • x + (1 - l) • y) := by
  obtain ⟨Cf, hCf₀, hCf⟩ := exists_abs_probitHeat_le hf T
  obtain ⟨Cg, hCg₀, hCg⟩ := exists_abs_probitHeat_le hg T
  obtain ⟨Ch, hCh₀, hCh⟩ := exists_abs_probitHeat_le hh T
  obtain ⟨C, hC⟩ : ∃ C, C = Cf + Cg + Ch := ⟨_, rfl⟩
  have hC₀ : 0 ≤ C := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 4 * Module.finrank ℝ E + 8 * K * (C + K) := ⟨_, rfl⟩
  have hκ₀ : 0 ≤ κ := by rw [hκ]; positivity
  -- It suffices to bound the difference by `ε e^{κ T} (1 + ‖x‖² + ‖y‖²)` for every `ε > 0`.
  refine le_of_forall_pos_mul_le (C := Real.exp (κ * T) * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)) fun ε hε ↦ ?_
  suffices hw : doubledGap f g h l ε κ T (x, y) ≤ 0 by
    rw [doubledGap] at hw
    linarith
  obtain ⟨ρ, hxy, hρ⟩ := exists_radius (K := K) hC₀ hε ‖(x, y)‖
  refine le_of_deriv_nonpos_of_isLocalMax_le_parabolicBoundary (u := doubledGap f g h l ε κ)
    (isCompact_closedBall (0 : E × E) ρ)
    (continuous_doubledGap hf.continuous hg.continuous hh.continuous l ε κ).continuousOn
    (fun s hs z _ ↦ (hasDerivAt_doubledGap hf.continuous hg.continuous hh.continuous hs.1 l ε κ
      z).differentiableAt)
    (fun s hs z _ hmax hpos ↦ ?_) (fun z _ ↦ ?_) (fun s hs z hz ↦ ?_)
    (right_mem_Icc.2 hT) (mem_closedBall_zero_iff.2 hxy)
  · have hs' := Ioo_subset_Icc_self hs
    exact deriv_doubledGap_nonpos hf hg hh hs.1 hC₀ hε.le
      (fun x ↦ (hCf s hs' x).trans (by linarith)) (fun x ↦ (hCg s hs' x).trans (by linarith))
      hκ hmax hpos
  · have : 0 ≤ ε * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by positivity
    simp only [doubledGap, probitHeat_zero, mul_zero, Real.exp_zero, mul_one]
    linarith [hfgh z.1 z.2]
  · exact doubledGap_nonpos_of_norm_eq hl₀ hl₁ hs.1 hε.le hκ₀
      (fun x ↦ (hCf s hs x).trans (by linarith)) (fun x ↦ (hCg s hs x).trans (by linarith))
      (fun x ↦ (hCh s hs x).trans (by linarith)) hρ
      (mem_sphere_zero_iff_norm.1 (Metric.frontier_closedBall_subset_sphere hz))

/-- **The functional form of Ehrhard's inequality** (Borell). Let `f`, `g` and `h` be Lipschitz
functions on a finite-dimensional real inner product space, let `0 ≤ θ ≤ 1`, and suppose that
`θ f(x) + (1 - θ) g(y) ≤ h(θ x + (1 - θ) y)` for all `x` and `y`. Then, with `γ` the standard
Gaussian law on the space and `Φ` the distribution function of the standard Gaussian law on the
line, `θ Φ⁻¹(∫ Φ(f) dγ) + (1 - θ) Φ⁻¹(∫ Φ(g) dγ) ≤ Φ⁻¹(∫ Φ(h) dγ)`. The Lipschitz constants may
differ, and do not enter the conclusion. -/
theorem ehrhard_inequality_lipschitz {f g h : E → ℝ} {Kf Kg Kh : ℝ≥0} (hf : LipschitzWith Kf f)
    (hg : LipschitzWith Kg g) (hh : LipschitzWith Kh h) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hfgh : ∀ x y, θ * f x + (1 - θ) * g y ≤ h (θ • x + (1 - θ) • y)) :
    θ * (gaussianReal 0 1).quantile (∫ x, cdf (gaussianReal 0 1) (f x) ∂stdGaussian E) +
        (1 - θ) * (gaussianReal 0 1).quantile (∫ x, cdf (gaussianReal 0 1) (g x) ∂stdGaussian E) ≤
      (gaussianReal 0 1).quantile (∫ x, cdf (gaussianReal 0 1) (h x) ∂stdGaussian E) := by
  have hhalf (u : E → ℝ) : probitHeat u (1 / 2) 0 =
      (gaussianReal 0 1).quantile (∫ x, cdf (gaussianReal 0 1) (u x) ∂stdGaussian E) := by
    have h := integral_comp_add_map_sqrt_smul_stdGaussian
      (fun y ↦ cdf (gaussianReal 0 1) (u y)) 1 0
    simp only [Real.sqrt_one, one_smul, Measure.map_id', zero_add] at h
    rw [probitHeat, ← h]
  have hle₁ : Kf ≤ max Kf (max Kg Kh) := le_max_left _ _
  have hle₂ : Kg ≤ max Kf (max Kg Kh) := (le_max_left _ _).trans (le_max_right _ _)
  have hle₃ : Kh ≤ max Kf (max Kg Kh) := (le_max_right _ _).trans (le_max_right _ _)
  have h := mul_probitHeat_add_le (hf.weaken hle₁) (hg.weaken hle₂) (hh.weaken hle₃) hθ₀ hθ₁ hfgh
    one_half_pos.le 0 0
  rwa [smul_zero, smul_zero, add_zero, hhalf, hhalf, hhalf] at h

end HeatFlow

end TauCeti.Probability
