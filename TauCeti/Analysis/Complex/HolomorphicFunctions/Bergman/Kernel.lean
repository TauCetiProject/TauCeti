/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Reproducing
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.Basic
import Mathlib.Analysis.Complex.Liouville

/-!
# The reproducing kernel of a weighted Bergman space

For a Bergman measure `μ` on an open set `U ⊆ ℂ`, point evaluations of the holomorphic
representatives are continuous on the scalar weighted Bergman space
`TauCeti.weightedBergmanSpace ℂ U μ` (`TauCeti.WeightedBergmanSpace.evalCLM`), and the space is a
Hilbert space. So it is a reproducing kernel Hilbert space of functions on `U`, in the sense of
Mathlib's `RKHS` (`TauCeti.WeightedBergmanSpace.instRKHS`), and Mathlib's `RKHS.kerFun` and
`RKHS.kernel` give its *Bergman kernel*: the kernel vector `K_w = RKHS.kerFun _ w 1` satisfies
`f(w) = ⟪K_w, f⟫` for every `f`, and `K(z, w) = RKHS.kernel _ z w 1 = K_w(z)`.

This file adds the facts specific to Bergman spaces:

* `TauCeti.WeightedBergmanSpace.differentiableOn_representative_kerFun`: `K_w` is holomorphic, and
  `TauCeti.WeightedBergmanSpace.kernel_apply_eq_conj` gives the conjugate symmetry
  `K(z, w) = conj K(w, z)` in the scalar form used here.
* `TauCeti.WeightedBergmanSpace.lipschitzOnWith_eval`: near each point of `U`, point evaluation
  is Lipschitz in the point for the operator norm, by the Cauchy estimates. Hence
  `TauCeti.WeightedBergmanSpace.continuous_kernel`: the Bergman kernel is jointly continuous on
  `U × U`.
* `TauCeti.WeightedBergmanSpace.representative_orthogonalProjectionOnto`: the orthogonal projection
  of `L²(μ)` onto the Bergman space, the *Bergman projection*, is the integral operator
  `(P f)(z) = ∫ conj (K_z(ζ)) f(ζ) dμ(ζ)`.
* `TauCeti.WeightedBergmanSpace.hasSum_kernel` (from the general
  `HilbertBasis.hasSum_apply_mul_conj_apply` of `TauCeti.Analysis.InnerProductSpace.Reproducing`):
  for every Hilbert basis `(eᵢ)`,
  `K(z, w) = ∑ᵢ eᵢ(z) conj (eᵢ(w))`.

These are the reproducing kernels of the holomorphic discrete series of `PSL₂(ℝ)`
(VonNeumannAlgebras Layer 9) on the weighted Bergman spaces of the upper half-plane.

## References

* Goodman–de la Harpe–Jones, *Coxeter Graphs and Towers of Algebras*, §3.3, pp. 142–148
  (square-integrable representations and the holomorphic discrete series of `PSL₂(ℝ)`).
-/

public noncomputable section

open MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate InnerProductSpace NNReal

namespace TauCeti.WeightedBergmanSpace

variable {U : Opens ℂ} {μ : Measure ℂ} [IsBergmanMeasure U μ]

/-- **Weighted Bergman spaces are reproducing kernel Hilbert spaces** of functions on `U`: an
element is the function `z ↦ representative u z` on `U`, and point evaluations are continuous
(`TauCeti.WeightedBergmanSpace.evalCLM`). -/
instance instRKHS : RKHS ℂ (weightedBergmanSpace ℂ U μ) U ℂ where
  coeCLM := ContinuousLinearMap.pi fun z : U ↦ evalCLM z.property
  coeCLM_injective u v h := ext fun x hx ↦ by
    simpa only [ContinuousLinearMap.pi_apply, evalCLM_apply] using congrFun h ⟨x, hx⟩

/-- The function coercion of the reproducing kernel Hilbert space structure is the family of
point evaluations `TauCeti.WeightedBergmanSpace.evalCLM`. -/
theorem coeCLM_eq :
    RKHS.coeCLM ℂ (H := weightedBergmanSpace ℂ U μ) =
      ContinuousLinearMap.pi fun z : U ↦ evalCLM z.property :=
  (rfl)

/-- The function on `U` of an element of the weighted Bergman space is its holomorphic
representative. -/
@[simp]
theorem coe_eq_representative (u : weightedBergmanSpace ℂ U μ) (z : U) :
    u z = representative u z := by
  rw [← RKHS.coeCLM_apply (𝕜 := ℂ), coeCLM_eq, ContinuousLinearMap.pi_apply, evalCLM_apply]

/-- Point evaluation of the reproducing kernel Hilbert space is `evalCLM`. -/
theorem eval_eq_evalCLM (z : U) :
    RKHS.eval (weightedBergmanSpace ℂ U μ) z = evalCLM z.property := by
  ext u
  rw [RKHS.eval_apply, coe_eq_representative, evalCLM_apply]

/-- **The reproducing property.** Pairing with the kernel vector `K_w = RKHS.kerFun _ w 1`
evaluates the holomorphic representative at `w`. -/
theorem inner_kerFun_one (w : U) (u : weightedBergmanSpace ℂ U μ) :
    ⟪RKHS.kerFun (weightedBergmanSpace ℂ U μ) w 1, u⟫_ℂ = representative u w := by
  rw [RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one, coe_eq_representative]

/-- The kernel vectors are holomorphic on `U`. -/
theorem differentiableOn_representative_kerFun (w : U) :
    DifferentiableOn ℂ (representative (RKHS.kerFun (weightedBergmanSpace ℂ U μ) w 1)) U :=
  differentiableOn_representative _

/-- The value of the kernel vector `K_w` at `z ∈ U` is the Bergman kernel `K(z, w)`. -/
theorem representative_kerFun (z w : U) :
    representative (RKHS.kerFun (weightedBergmanSpace ℂ U μ) w 1) z =
      RKHS.kernel (weightedBergmanSpace ℂ U μ) z w 1 := by
  rw [← coe_eq_representative, RKHS.kerFun_apply]

/-- **Conjugate symmetry of the Bergman kernel**: `K(z, w) = conj K(w, z)`. -/
theorem kernel_apply_eq_conj (z w : U) :
    RKHS.kernel (weightedBergmanSpace ℂ U μ) z w 1 =
      conj (RKHS.kernel (weightedBergmanSpace ℂ U μ) w z 1) := by
  rw [← representative_kerFun, ← inner_kerFun_one, ← inner_conj_symm, inner_kerFun_one,
    representative_kerFun]

/-- The Bergman kernel on the diagonal is the squared norm of the kernel vector. -/
theorem kernel_apply_self (z : U) :
    RKHS.kernel (weightedBergmanSpace ℂ U μ) z z 1 =
      (‖RKHS.kerFun (weightedBergmanSpace ℂ U μ) z 1‖ ^ 2 : ℝ) := by
  rw [← representative_kerFun, ← inner_kerFun_one, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- **The sharp point bound**: `|f(z)| ≤ ‖f‖ ‖K_z‖`. -/
theorem norm_representative_le_mul_norm_kerFun (u : weightedBergmanSpace ℂ U μ) (z : U) :
    ‖representative u z‖ ≤ ‖u‖ * ‖RKHS.kerFun (weightedBergmanSpace ℂ U μ) z 1‖ := by
  rw [← inner_kerFun_one, mul_comm]
  exact norm_inner_le_norm _ _

/-- **Bergman kernel expansion.** For every Hilbert basis `(eᵢ)` of the weighted Bergman space,
`K(z, w) = ∑ᵢ eᵢ(z) conj (eᵢ(w))`. -/
theorem hasSum_kernel {ι : Type*} (b : HilbertBasis ι ℂ (weightedBergmanSpace ℂ U μ)) (z w : U) :
    HasSum (fun i ↦ representative (b i) z * conj (representative (b i) w))
      (RKHS.kernel (weightedBergmanSpace ℂ U μ) z w 1) := by
  simpa only [coe_eq_representative] using b.hasSum_apply_mul_conj_apply z w

/-- Near each point of `U`, point evaluation on the weighted Bergman space is Lipschitz in the
point, for the operator norm. The proof bounds the representatives uniformly on a closed disc in
`U` by their norms (`TauCeti.WeightedBergmanSpace.exists_norm_representative_le`), and then
their derivatives on the half-size disc by the Cauchy estimates. -/
theorem lipschitzOnWith_eval {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∃ r > 0, ∃ L : ℝ≥0, ball z₀ r ⊆ U ∧
      ∀ z w : U, (z : ℂ) ∈ ball z₀ r → (w : ℂ) ∈ ball z₀ r →
        ‖RKHS.eval (weightedBergmanSpace ℂ U μ) z - RKHS.eval (weightedBergmanSpace ℂ U μ) w‖ ≤
          L * dist (z : ℂ) w := by
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 U.isOpen z₀ hz₀
  set r := R / 3 with hr
  have hr0 : 0 < r := by positivity
  have hcl : closedBall z₀ (2 * r) ⊆ U :=
    (closedBall_subset_ball (by linarith)).trans hRU
  obtain ⟨C, hC0, hC⟩ := exists_norm_representative_le (F := ℂ) (μ := μ)
    (isCompact_closedBall z₀ (2 * r)) hcl
  refine ⟨r, hr0, (C / r).toNNReal, (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith))).trans hcl, fun z w hz hw ↦ ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  rw [sub_apply, eval_eq_evalCLM, eval_eq_evalCLM, evalCLM_apply,
    evalCLM_apply, dist_eq_norm, mul_right_comm]
  have hdiff := differentiableOn_representative u
  refine Convex.norm_image_sub_le_of_norm_deriv_le (fun ζ hζ ↦ ?_) (fun ζ hζ ↦ ?_)
    (convex_ball z₀ r) hw hz
  · exact hdiff.differentiableAt (U.isOpen.mem_nhds
      (hcl (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hζ)))
  · have hsub : closedBall ζ r ⊆ closedBall z₀ (2 * r) := by
      refine closedBall_subset_closedBall' ?_
      have := mem_ball.1 hζ
      linarith
    have hd : DiffContOnCl ℂ (representative u) (ball ζ r) :=
      (hdiff.mono (hsub.trans hcl)).diffContOnCl_ball le_rfl
    rw [div_mul_eq_mul_div]
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0 hd
      fun ξ hξ ↦ hC u ξ (hsub (sphere_subset_closedBall hξ))

/-- Point evaluation on the weighted Bergman space depends continuously on the point, for the
operator norm. -/
theorem continuous_eval :
    Continuous fun z : U ↦ RKHS.eval (weightedBergmanSpace ℂ U μ) z := by
  refine continuous_iff_continuousAt.2 fun z₀ ↦ ?_
  obtain ⟨r, hr, L, -, hL⟩ := lipschitzOnWith_eval (μ := μ) z₀.property
  have hnhds : ∀ᶠ z : U in 𝓝 z₀, (z : ℂ) ∈ ball (z₀ : ℂ) r :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hnhds.mono fun z hz ↦ hL z z₀ hz (mem_ball_self hr)) ?_
  have : Filter.Tendsto (fun z : U ↦ (L : ℝ) * dist (z : ℂ) z₀) (𝓝 z₀) (𝓝 (L * dist (z₀ : ℂ) z₀)) :=
    (continuous_subtypeVal.dist continuous_const).continuousAt.const_mul _
  simpa using this

/-- **The Bergman kernel is jointly continuous** on `U × U`. -/
theorem continuous_kernel :
    Continuous fun p : U × U ↦ RKHS.kernel (weightedBergmanSpace ℂ U μ) p.1 p.2 :=
  (RKHS.continuous_kernel_iff_continuous_eval _).2 continuous_eval

/-- **The Bergman projection is an integral operator.** For `f ∈ L²(μ)` and `z ∈ U`, the
holomorphic representative of the orthogonal projection of `f` onto the weighted Bergman space
takes the value `∫ conj (K_z(ζ)) f(ζ) dμ(ζ)` at `z`, where `K_z` is the kernel vector; for
`ζ ∈ U`, `conj (K_z(ζ)) = K(z, ζ)` (`TauCeti.WeightedBergmanSpace.kernel_apply_eq_conj`). -/
theorem representative_orthogonalProjectionOnto (f : Lp ℂ 2 μ) (z : U) :
    representative ((weightedBergmanSpace ℂ U μ).orthogonalProjectionOnto f) z =
      ∫ ζ, conj (representative (RKHS.kerFun (weightedBergmanSpace ℂ U μ) z 1) ζ) * f ζ ∂μ := by
  rw [← inner_kerFun_one, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ae_eq_representative (RKHS.kerFun (weightedBergmanSpace ℂ U μ) z 1)]
    with ζ hζ
  rw [hζ, RCLike.inner_apply, mul_comm]

end TauCeti.WeightedBergmanSpace
