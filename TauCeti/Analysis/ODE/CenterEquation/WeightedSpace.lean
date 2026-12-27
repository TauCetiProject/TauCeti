/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
public import TauCeti.Analysis.ODE.CenterEquation.Longitudinal.Projection
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The weighted spaces of a degenerate end

Let `u` be a trajectory of a gradient-like flow on a Hilbert space `E` of loops with a degenerate
end at `+∞`, `σ` the weight of that end and `Π_L(s)` the longitudinal projection onto the line of
the velocity `u_s(s)`. The linearized operator along `u` acts between the spaces `W_u` and `L_u`
obtained by completing the compactly supported smooth sections `ξ : ℝ → E` in the norms

`‖ξ‖_{W_u} = ‖σ^{1/2} ξ‖_{W^{1,q}} + ‖σ ∇_s (Π_L ξ)‖_{L^q}`,
`‖η‖_{L_u} = ‖σ^{1/2} η‖_{L^q} + ‖σ Π_L η‖_{L^q}`,

where `‖f‖_{W^{1,q}} = ‖f‖_{L^q} + ‖f'‖_{L^q}`. The weight grows like `s²` along the tail, so these
norms are not those of a conjugated unweighted space: the longitudinal terms are weighted by `σ`,
the others by `σ^{1/2}`.

This file constructs these spaces for any smooth weight and operator family: a weight `σ > 0`
with smooth square root and a smooth family `P : ℝ → (E →L[ℝ] E)`, bundled as a
`TauCeti.DegenerateEndWeight`. A test function `ξ` determines the triple
`(σ^{1/2} ξ, (σ^{1/2} ξ)', σ (P ξ)')` of `L^q` functions
(`TauCeti.DegenerateEndWeight.weightedSobolevEmbedding`) and `η` the pair `(σ^{1/2} η, σ P η)`
(`TauCeti.DegenerateEndWeight.weightedLpEmbedding`); both are continuous linear maps for the
topology of test functions. In the `ℓ¹` sums of copies of `L^q(ℝ, E)` their norms are the two
norms above (`TauCeti.DegenerateEndWeight.norm_weightedSobolevEmbedding`,
`TauCeti.DegenerateEndWeight.norm_weightedLpEmbedding`), and both maps are injective, since `σ > 0`
(`TauCeti.DegenerateEndWeight.weightedSobolevEmbedding_injective`,
`TauCeti.DegenerateEndWeight.weightedLpEmbedding_injective`). So the completions are the closures
of their ranges, `TauCeti.DegenerateEndWeight.weightedSobolev` (`W_u`) and
`TauCeti.DegenerateEndWeight.weightedLp` (`L_u`), which are Banach spaces when `E` is complete.

The derivative `∂_s` is bounded from `W_u` to `L_u` as soon as the weight and the operator family
vary slowly: if `|(σ^{1/2})'| ≤ K σ^{1/2}` and `σ ‖P'‖ ≤ K σ^{1/2}`, then
`‖ξ'‖_{L_u} ≤ (1 + 2 K) ‖ξ‖_{W_u}`
(`TauCeti.DegenerateEndWeight.norm_weightedLpEmbedding_lineDerivOp_le`).
Indeed `σ^{1/2} ξ' = (σ^{1/2} ξ)' - (σ^{1/2})' ξ` and `σ P ξ' = σ (P ξ)' - σ P' ξ`, and both
correction terms are bounded pointwise by `K σ^{1/2} ‖ξ‖`. The derivative therefore extends to a
continuous operator `∂_s : W_u → L_u` (`TauCeti.DegenerateEndWeight.derivCLM`), of norm at most
`1 + 2 K`.

For a trajectory whose velocity `v = u_s` is smooth and never vanishes, the tail weight
`TauCeti.tailWeight v c a` and the longitudinal projections `(ℝ ∙ v s).starProjection` form such
weight data (`TauCeti.DegenerateEndWeight.ofVelocity`). Under the fold estimates `s⁻² = O(‖v s‖)`
and `v' = O(s⁻³)` at `+∞`, and `v' = O(v)` at the nondegenerate end `-∞`, they vary slowly on the
whole line (`TauCeti.exists_forall_abs_deriv_sqrt_tailWeight_le`,
`TauCeti.exists_forall_tailWeight_mul_norm_deriv_starProjection_le`), so the derivative of test
functions is bounded from `W_u` to `L_u`
(`TauCeti.DegenerateEndWeight.exists_norm_weightedLpEmbedding_lineDerivOp_le_ofVelocity`) and
`TauCeti.DegenerateEndWeight.derivCLM` extends it
(`TauCeti.DegenerateEndWeight.derivCLM_toWeightedSobolev_ofVelocity`).

The weight and the operator family are taken smooth, rather than `C¹`, so that the three
components of the embeddings are test functions, and the embeddings are composites of the
multiplication `TestFunction.smulLeftCLM`, Mathlib's `TestFunction.bilinLeftCLM` and
`lineDerivOpCLM`, and the class map `TestFunction.ambientToLp`. The tail weight of a smooth
trajectory is smooth.

The model is that of the tail lemmas: sections are maps from the line into a fixed space `E` of
loops, so `W^{1,q}` measures the derivative in `s` only.

## Main definitions

* `TauCeti.DegenerateEndWeight`: a positive weight with smooth square root and a smooth family of
  operators.
* `TauCeti.DegenerateEndWeight.weightedSobolevEmbedding`,
  `TauCeti.DegenerateEndWeight.weightedLpEmbedding`: the embeddings of the test functions, with the
  norms of `W_u` and `L_u`, into `ℓ¹` sums of `L^q(ℝ, E)`.
* `TauCeti.DegenerateEndWeight.weightedSobolev`, `TauCeti.DegenerateEndWeight.weightedLp`: the
  completions `W_u` and `L_u`, with the test functions
  `TauCeti.DegenerateEndWeight.toWeightedSobolev` and `TauCeti.DegenerateEndWeight.toWeightedLp`
  dense in them.
* `TauCeti.DegenerateEndWeight.weightedSobolevComponent`,
  `TauCeti.DegenerateEndWeight.weightedLpComponent`: the components of the elements of `W_u` and
  `L_u`, as continuous linear maps into `L^q(ℝ, E)`.
* `TauCeti.DegenerateEndWeight.derivCLM`: the derivative `∂_s : W_u → L_u`.
* `TauCeti.DegenerateEndWeight.ofVelocity`: the tail weight and the longitudinal projections of a
  trajectory.

## Main results

* `TauCeti.DegenerateEndWeight.norm_weightedSobolevEmbedding`,
  `TauCeti.DegenerateEndWeight.norm_weightedLpEmbedding`: the norms of the embeddings are the norms
  of `W_u` and `L_u`.
* `TauCeti.DegenerateEndWeight.weightedSobolevEmbedding_injective`,
  `TauCeti.DegenerateEndWeight.weightedLpEmbedding_injective`: these norms are norms.
* `TauCeti.DegenerateEndWeight.weightedSobolev_clm_ext`: a continuous linear map on `W_u` is
  determined by its values on the test functions.
* `TauCeti.DegenerateEndWeight.injective_weightedSobolev_apply_zero`: `W_u` embeds in `L^q(ℝ, E)`,
  since the other two components of an element are weak derivatives computed from the first.
* `TauCeti.DegenerateEndWeight.norm_weightedLpEmbedding_lineDerivOp_le`: the derivative is bounded
  from `W_u` to `L_u`; `TauCeti.DegenerateEndWeight.derivCLM_toWeightedSobolev` and
  `TauCeti.DegenerateEndWeight.opNorm_derivCLM_le` for its extension.
* `TauCeti.DegenerateEndWeight.exists_norm_weightedLpEmbedding_lineDerivOp_le_ofVelocity`,
  `TauCeti.DegenerateEndWeight.derivCLM_toWeightedSobolev_ofVelocity`: the same for the tail weight
  and the longitudinal projections under the fold estimates.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6 (the weighted spaces at a degenerate end).
-/

public section

noncomputable section

open Filter Asymptotics MeasureTheory TopologicalSpace Distributions LineDeriv
open scoped ENNReal ContDiff

namespace TauCeti

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The test functions on the line. -/
local notation:max "𝓓ℝ" => 𝓓((⊤ : Opens ℝ), E)

/-- The derivative `∂_s` of test functions on the line. -/
local notation:max "∂ₛ" => lineDerivOpCLM ℝ 𝓓ℝ (1 : ℝ)

/-- The class in `L^q(ℝ, E)` of a test function. -/
local notation:max "toLpℝ" q:max => TestFunction.ambientToLp ℝ q (volume : Measure ℝ)

/-- **The weight data of a degenerate end**: a positive weight `σ` whose square root `σ^{1/2}` is
smooth, and a smooth family `P` of operators on `E`, such as the longitudinal projections onto the
velocity of a trajectory. They define the weighted norms of the spaces `W_u` and `L_u`. -/
structure DegenerateEndWeight where
  /-- The weight `σ`. -/
  weight : ℝ → ℝ
  /-- The family of operators `P`, for instance the longitudinal projections. -/
  proj : ℝ → E →L[ℝ] E
  /-- The weight is positive. -/
  weight_pos : ∀ s, 0 < weight s
  /-- The square root of the weight is smooth. -/
  contDiff_sqrt_weight : ContDiff ℝ ∞ fun s ↦ √(weight s)
  /-- The family of operators is smooth. -/
  contDiff_proj : ContDiff ℝ ∞ proj

namespace DegenerateEndWeight

variable {E} (w : DegenerateEndWeight E)

/-- The square root of the weight is positive. -/
theorem sqrt_weight_pos (s : ℝ) : 0 < √(w.weight s) :=
  Real.sqrt_pos.2 (w.weight_pos s)

/-- The weight is the square of its square root. -/
theorem sq_sqrt_weight (s : ℝ) : √(w.weight s) ^ 2 = w.weight s :=
  Real.sq_sqrt (w.weight_pos s).le

/-- The weight is smooth, being the square of its smooth square root. -/
theorem contDiff_weight : ContDiff ℝ ∞ w.weight := by
  have h := w.contDiff_sqrt_weight.pow 2
  rwa [funext w.sq_sqrt_weight] at h

/-- The inverse square root `σ^{-1/2}` of the weight is smooth. -/
theorem contDiff_inv_sqrt_weight : ContDiff ℝ ∞ fun s ↦ (√(w.weight s))⁻¹ :=
  w.contDiff_sqrt_weight.inv fun s ↦ (w.sqrt_weight_pos s).ne'

/-! ### The embeddings of the test functions -/

/-- Multiplication of test functions by the square root `σ^{1/2}` of the weight. -/
def sqrtWeightSMul : 𝓓ℝ →L[ℝ] 𝓓ℝ :=
  TestFunction.smulLeftCLM _ _ _ fun s ↦ √(w.weight s)

/-- Multiplication of test functions by the weight `σ`. -/
def weightSMul : 𝓓ℝ →L[ℝ] 𝓓ℝ :=
  TestFunction.smulLeftCLM _ _ _ w.weight

/-- Pointwise application of the operator family, `ξ ↦ P ξ`. -/
def projApply : 𝓓ℝ →L[ℝ] 𝓓ℝ :=
  TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) w.contDiff_proj

/-- The value of `σ^{1/2} ξ`. -/
@[simp]
theorem sqrtWeightSMul_apply (ξ : 𝓓ℝ) (s : ℝ) : w.sqrtWeightSMul ξ s = √(w.weight s) • ξ s :=
  TestFunction.smulLeftCLM_apply_apply w.contDiff_sqrt_weight _ _

/-- Multiplication by `σ^{-1/2}` undoes multiplication by `σ^{1/2}`. -/
theorem inv_sqrt_weight_smul_sqrtWeightSMul_apply (ξ : 𝓓ℝ) (s : ℝ) :
    (√(w.weight s))⁻¹ • w.sqrtWeightSMul ξ s = ξ s := by
  rw [sqrtWeightSMul_apply, inv_smul_smul₀ (w.sqrt_weight_pos s).ne']

/-- The value of `σ ξ`. -/
@[simp]
theorem weightSMul_apply (ξ : 𝓓ℝ) (s : ℝ) : w.weightSMul ξ s = w.weight s • ξ s :=
  TestFunction.smulLeftCLM_apply_apply w.contDiff_weight _ _

/-- The value of `P ξ`. -/
@[simp]
theorem projApply_apply (ξ : 𝓓ℝ) (s : ℝ) : w.projApply ξ s = w.proj s (ξ s) := by
  simp only [projApply, TestFunction.bilinLeftCLM_apply, ContinuousLinearMap.apply_apply]

/-- The section `σ^{1/2} ξ`, as a function. -/
theorem coe_sqrtWeightSMul (ξ : 𝓓ℝ) : ⇑(w.sqrtWeightSMul ξ) = fun s ↦ √(w.weight s) • ξ s :=
  funext (w.sqrtWeightSMul_apply ξ)

/-- The section `P ξ`, as a function. -/
theorem coe_projApply (ξ : 𝓓ℝ) : ⇑(w.projApply ξ) = fun s ↦ w.proj s (ξ s) :=
  funext (w.projApply_apply ξ)

variable (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- **The embedding for the norm of `W_u`.** A test function `ξ` goes to the triple
`(σ^{1/2} ξ, (σ^{1/2} ξ)', σ (P ξ)')` in the `ℓ¹` sum of three copies of `L^q(ℝ, E)`, whose norm is
the norm `‖σ^{1/2} ξ‖_{W^{1,q}} + ‖σ ∇_s (P ξ)‖_{L^q}` of `W_u`
(`TauCeti.DegenerateEndWeight.norm_weightedSobolevEmbedding`). -/
def weightedSobolevEmbedding : 𝓓ℝ →L[ℝ] PiLp 1 (fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ)) :=
  (PiLp.continuousLinearEquiv 1 ℝ _).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi ![toLpℝ q ∘L w.sqrtWeightSMul, toLpℝ q ∘L ∂ₛ ∘L w.sqrtWeightSMul,
      toLpℝ q ∘L w.weightSMul ∘L ∂ₛ ∘L w.projApply]

/-- **The embedding for the norm of `L_u`.** A test function `η` goes to the pair
`(σ^{1/2} η, σ P η)` in the `ℓ¹` sum of two copies of `L^q(ℝ, E)`, whose norm is the norm
`‖σ^{1/2} η‖_{L^q} + ‖σ P η‖_{L^q}` of `L_u`
(`TauCeti.DegenerateEndWeight.norm_weightedLpEmbedding`). -/
def weightedLpEmbedding : 𝓓ℝ →L[ℝ] PiLp 1 (fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) :=
  (PiLp.continuousLinearEquiv 1 ℝ _).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi ![toLpℝ q ∘L w.sqrtWeightSMul, toLpℝ q ∘L w.weightSMul ∘L w.projApply]

/-- The first component of the embedding into `W_u` is the class of `σ^{1/2} ξ`. -/
@[simp]
theorem weightedSobolevEmbedding_apply_zero (ξ : 𝓓ℝ) :
    w.weightedSobolevEmbedding q ξ 0 = toLpℝ q (w.sqrtWeightSMul ξ) := by
  simp [weightedSobolevEmbedding]

/-- The second component of the embedding into `W_u` is the class of `(σ^{1/2} ξ)'`. -/
@[simp]
theorem weightedSobolevEmbedding_apply_one (ξ : 𝓓ℝ) :
    w.weightedSobolevEmbedding q ξ 1 = toLpℝ q (∂ₛ (w.sqrtWeightSMul ξ)) := by
  simp [weightedSobolevEmbedding]

/-- The third component of the embedding into `W_u` is the class of `σ (P ξ)'`. -/
@[simp]
theorem weightedSobolevEmbedding_apply_two (ξ : 𝓓ℝ) :
    w.weightedSobolevEmbedding q ξ 2 = toLpℝ q (w.weightSMul (∂ₛ (w.projApply ξ))) := by
  simp [weightedSobolevEmbedding]

/-- The first component of the embedding into `L_u` is the class of `σ^{1/2} η`. -/
@[simp]
theorem weightedLpEmbedding_apply_zero (η : 𝓓ℝ) :
    w.weightedLpEmbedding q η 0 = toLpℝ q (w.sqrtWeightSMul η) := by
  simp [weightedLpEmbedding]

/-- The second component of the embedding into `L_u` is the class of `σ P η`. -/
@[simp]
theorem weightedLpEmbedding_apply_one (η : 𝓓ℝ) :
    w.weightedLpEmbedding q η 1 = toLpℝ q (w.weightSMul (w.projApply η)) := by
  simp [weightedLpEmbedding]

/-- **The norm of `W_u`.** The norm of the embedding of `ξ` is
`‖σ^{1/2} ξ‖_{L^q} + ‖(σ^{1/2} ξ)'‖_{L^q} + ‖σ (P ξ)'‖_{L^q}`. -/
theorem norm_weightedSobolevEmbedding (ξ : 𝓓ℝ) :
    ‖w.weightedSobolevEmbedding q ξ‖ =
      (eLpNorm (fun s ↦ √(w.weight s) • ξ s) q volume).toReal +
        (eLpNorm (deriv fun s ↦ √(w.weight s) • ξ s) q volume).toReal +
        (eLpNorm (fun s ↦ w.weight s • deriv (fun s ↦ w.proj s (ξ s)) s) q volume).toReal := by
  have h₁ : ⇑(∂ₛ (w.sqrtWeightSMul ξ)) = deriv fun s ↦ √(w.weight s) • ξ s := by
    ext s
    rw [lineDerivOpCLM_apply, TestFunction.lineDerivOp_one_apply_eq_deriv, coe_sqrtWeightSMul]
  have h₂ : ⇑(w.weightSMul (∂ₛ (w.projApply ξ))) =
      fun s ↦ w.weight s • deriv (fun s ↦ w.proj s (ξ s)) s := by
    ext s
    rw [weightSMul_apply, lineDerivOpCLM_apply, TestFunction.lineDerivOp_one_apply_eq_deriv,
      coe_projApply]
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three, weightedSobolevEmbedding_apply_zero,
    weightedSobolevEmbedding_apply_one, weightedSobolevEmbedding_apply_two,
    TestFunction.norm_ambientToLp, TestFunction.norm_ambientToLp, TestFunction.norm_ambientToLp, h₁,
    h₂, coe_sqrtWeightSMul]

/-- **The norm of `L_u`.** The norm of the embedding of `η` is
`‖σ^{1/2} η‖_{L^q} + ‖σ P η‖_{L^q}`. -/
theorem norm_weightedLpEmbedding (η : 𝓓ℝ) :
    ‖w.weightedLpEmbedding q η‖ =
      (eLpNorm (fun s ↦ √(w.weight s) • η s) q volume).toReal +
        (eLpNorm (fun s ↦ w.weight s • w.proj s (η s)) q volume).toReal := by
  have h : ⇑(w.weightSMul (w.projApply η)) = fun s ↦ w.weight s • w.proj s (η s) := by
    ext s
    rw [weightSMul_apply, projApply_apply]
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, weightedLpEmbedding_apply_zero,
    weightedLpEmbedding_apply_one, TestFunction.norm_ambientToLp, TestFunction.norm_ambientToLp, h,
    coe_sqrtWeightSMul]

/-- A test function is determined by the class of `σ^{1/2} ξ`, since the weight is positive. -/
theorem ambientToLp_sqrtWeightSMul_injective :
    Function.Injective fun ξ : 𝓓ℝ ↦ toLpℝ q (w.sqrtWeightSMul ξ) := by
  have h : Function.Injective (toLpℝ q : 𝓓ℝ → Lp E q volume) := by
    convert TestFunction.ambientToLp_restrict_injective (𝕜 := ℝ) (p := q) (Ω := ⊤) (F := E)
      (μ := (volume : Measure ℝ)) <;> rw [Opens.coe_top, Measure.restrict_univ]
  refine h.comp fun ξ η hξη ↦ TestFunction.ext fun s ↦ ?_
  have hs := DFunLike.congr_fun hξη s
  rw [sqrtWeightSMul_apply, sqrtWeightSMul_apply] at hs
  exact smul_right_injective E (w.sqrt_weight_pos s).ne' hs

/-- The norm of `W_u` is a norm: its embedding is injective. -/
theorem weightedSobolevEmbedding_injective : Function.Injective (w.weightedSobolevEmbedding q) :=
  fun _ _ h ↦ w.ambientToLp_sqrtWeightSMul_injective q (congrArg (· 0) h)

/-- The norm of `L_u` is a norm: its embedding is injective. -/
theorem weightedLpEmbedding_injective : Function.Injective (w.weightedLpEmbedding q) :=
  fun _ _ h ↦ w.ambientToLp_sqrtWeightSMul_injective q (congrArg (· 0) h)

/-! ### The spaces `W_u` and `L_u` -/

/-- **The space `W_u`**: the completion of the test functions in the norm
`‖σ^{1/2} ξ‖_{W^{1,q}} + ‖σ ∇_s (P ξ)‖_{L^q}`, realized as the closure of the range of the
isometric embedding `TauCeti.DegenerateEndWeight.weightedSobolevEmbedding`. -/
def weightedSobolev : Submodule ℝ (PiLp 1 (fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ))) :=
  (LinearMap.range (w.weightedSobolevEmbedding q : 𝓓ℝ →ₗ[ℝ] _)).topologicalClosure

/-- **The space `L_u`**: the completion of the test functions in the norm
`‖σ^{1/2} η‖_{L^q} + ‖σ P η‖_{L^q}`, realized as the closure of the range of the isometric embedding
`TauCeti.DegenerateEndWeight.weightedLpEmbedding`. -/
def weightedLp : Submodule ℝ (PiLp 1 (fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ))) :=
  (LinearMap.range (w.weightedLpEmbedding q : 𝓓ℝ →ₗ[ℝ] _)).topologicalClosure

/-- `W_u` is the closure of the embedded test functions. -/
theorem mem_weightedSobolev_iff {x : PiLp 1 (fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ))} :
    x ∈ w.weightedSobolev q ↔ x ∈ closure (Set.range (w.weightedSobolevEmbedding q)) := by
  rw [weightedSobolev, ← SetLike.mem_coe, Submodule.topologicalClosure_coe, LinearMap.coe_range,
    ContinuousLinearMap.coe_coe]

/-- `L_u` is the closure of the embedded test functions. -/
theorem mem_weightedLp_iff {x : PiLp 1 (fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ))} :
    x ∈ w.weightedLp q ↔ x ∈ closure (Set.range (w.weightedLpEmbedding q)) := by
  rw [weightedLp, ← SetLike.mem_coe, Submodule.topologicalClosure_coe, LinearMap.coe_range,
    ContinuousLinearMap.coe_coe]

/-- `W_u` is closed in the `ℓ¹` sum of copies of `L^q(ℝ, E)`. -/
theorem isClosed_weightedSobolev :
    IsClosed (w.weightedSobolev q : Set (PiLp 1 (fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ)))) :=
  Submodule.isClosed_topologicalClosure _

/-- `L_u` is closed in the `ℓ¹` sum of copies of `L^q(ℝ, E)`. -/
theorem isClosed_weightedLp :
    IsClosed (w.weightedLp q : Set (PiLp 1 (fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)))) :=
  Submodule.isClosed_topologicalClosure _

/-- `W_u` is a Banach space. -/
instance [CompleteSpace E] : CompleteSpace (w.weightedSobolev q) :=
  (w.isClosed_weightedSobolev q).completeSpace_coe

/-- `L_u` is a Banach space. -/
instance [CompleteSpace E] : CompleteSpace (w.weightedLp q) :=
  (w.isClosed_weightedLp q).completeSpace_coe

/-- The embedding of a test function lies in `W_u`. -/
theorem weightedSobolevEmbedding_mem_weightedSobolev (ξ : 𝓓ℝ) :
    w.weightedSobolevEmbedding q ξ ∈ w.weightedSobolev q :=
  Submodule.le_topologicalClosure _ ⟨ξ, rfl⟩

/-- The embedding of a test function lies in `L_u`. -/
theorem weightedLpEmbedding_mem_weightedLp (η : 𝓓ℝ) : w.weightedLpEmbedding q η ∈ w.weightedLp q :=
  Submodule.le_topologicalClosure _ ⟨η, rfl⟩

/-- A test function as an element of `W_u`. -/
def toWeightedSobolev : 𝓓ℝ →ₗ[ℝ] w.weightedSobolev q :=
  (w.weightedSobolevEmbedding q : 𝓓ℝ →ₗ[ℝ] _).codRestrict (w.weightedSobolev q)
    (w.weightedSobolevEmbedding_mem_weightedSobolev q)

/-- A test function as an element of `L_u`. -/
def toWeightedLp : 𝓓ℝ →ₗ[ℝ] w.weightedLp q :=
  (w.weightedLpEmbedding q : 𝓓ℝ →ₗ[ℝ] _).codRestrict (w.weightedLp q)
    (w.weightedLpEmbedding_mem_weightedLp q)

/-- A test function in `W_u` is its embedding. -/
@[simp]
theorem coe_toWeightedSobolev (ξ : 𝓓ℝ) :
    (w.toWeightedSobolev q ξ : PiLp 1 _) = w.weightedSobolevEmbedding q ξ :=
  (rfl)

/-- A test function in `L_u` is its embedding. -/
@[simp]
theorem coe_toWeightedLp (η : 𝓓ℝ) : (w.toWeightedLp q η : PiLp 1 _) = w.weightedLpEmbedding q η :=
  (rfl)

/-- The norm in `W_u` of a test function is the norm of its embedding. -/
theorem norm_toWeightedSobolev (ξ : 𝓓ℝ) :
    ‖w.toWeightedSobolev q ξ‖ = ‖w.weightedSobolevEmbedding q ξ‖ :=
  (rfl)

/-- The norm in `L_u` of a test function is the norm of its embedding. -/
theorem norm_toWeightedLp (η : 𝓓ℝ) : ‖w.toWeightedLp q η‖ = ‖w.weightedLpEmbedding q η‖ :=
  (rfl)

/-- Distinct test functions are distinct in `W_u`. -/
theorem toWeightedSobolev_injective : Function.Injective (w.toWeightedSobolev q) :=
  fun _ _ h ↦ w.weightedSobolevEmbedding_injective q (congrArg Subtype.val h)

/-- Distinct test functions are distinct in `L_u`. -/
theorem toWeightedLp_injective : Function.Injective (w.toWeightedLp q) :=
  fun _ _ h ↦ w.weightedLpEmbedding_injective q (congrArg Subtype.val h)

/-- The test functions are dense in `W_u`. -/
theorem denseRange_toWeightedSobolev : DenseRange (w.toWeightedSobolev q) := by
  rw [DenseRange, Subtype.dense_iff]
  intro x hx
  rw [← Set.range_comp]
  exact (w.mem_weightedSobolev_iff q).1 hx

/-- Continuous linear maps on `W_u` that agree on the test functions are equal. -/
theorem weightedSobolev_clm_ext {F : Type*} [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    [T2Space F] {S T : w.weightedSobolev q →L[ℝ] F}
    (h : ∀ ξ : 𝓓ℝ, S (w.toWeightedSobolev q ξ) = T (w.toWeightedSobolev q ξ)) : S = T :=
  DFunLike.coe_injective <|
    (w.denseRange_toWeightedSobolev q).equalizer S.continuous T.continuous (funext h)

/-- The test functions are dense in `L_u`. -/
theorem denseRange_toWeightedLp : DenseRange (w.toWeightedLp q) := by
  rw [DenseRange, Subtype.dense_iff]
  intro x hx
  rw [← Set.range_comp]
  exact (w.mem_weightedLp_iff q).1 hx

/-- The components of the elements of `W_u`, as continuous linear maps into `L^q(ℝ, E)`. -/
def weightedSobolevComponent (i : Fin 3) :
    w.weightedSobolev q →L[ℝ] Lp E q (volume : Measure ℝ) :=
  PiLp.proj 1 (fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ)) i ∘L (w.weightedSobolev q).subtypeL

/-- The `i`-th component of an element of `W_u`. -/
@[simp]
theorem weightedSobolevComponent_apply (i : Fin 3) (x : w.weightedSobolev q) :
    w.weightedSobolevComponent q i x =
      (x : PiLp 1 fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ)) i :=
  (rfl)

/-- The first component of a test function in `W_u` is the class of `σ^{1/2} ξ`. -/
theorem weightedSobolevComponent_zero_toWeightedSobolev (ξ : 𝓓ℝ) :
    w.weightedSobolevComponent q 0 (w.toWeightedSobolev q ξ) = toLpℝ q (w.sqrtWeightSMul ξ) := by
  simp

/-- The second component of a test function in `W_u` is the class of `(σ^{1/2} ξ)'`. -/
theorem weightedSobolevComponent_one_toWeightedSobolev (ξ : 𝓓ℝ) :
    w.weightedSobolevComponent q 1 (w.toWeightedSobolev q ξ) =
      toLpℝ q (∂ₛ (w.sqrtWeightSMul ξ)) := by
  simp

/-- The third component of a test function in `W_u` is the class of `σ (P ξ)'`. -/
theorem weightedSobolevComponent_two_toWeightedSobolev (ξ : 𝓓ℝ) :
    w.weightedSobolevComponent q 2 (w.toWeightedSobolev q ξ) =
      toLpℝ q (w.weightSMul (∂ₛ (w.projApply ξ))) := by
  simp

/-- The components of the elements of `L_u`, as continuous linear maps into `L^q(ℝ, E)`. -/
def weightedLpComponent (i : Fin 2) : w.weightedLp q →L[ℝ] Lp E q (volume : Measure ℝ) :=
  PiLp.proj 1 (fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) i ∘L (w.weightedLp q).subtypeL

/-- The `i`-th component of an element of `L_u`. -/
@[simp]
theorem weightedLpComponent_apply (i : Fin 2) (y : w.weightedLp q) :
    w.weightedLpComponent q i y = (y : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) i :=
  (rfl)

/-- The first component of a test function in `L_u` is the class of `σ^{1/2} η`. -/
theorem weightedLpComponent_zero_toWeightedLp (η : 𝓓ℝ) :
    w.weightedLpComponent q 0 (w.toWeightedLp q η) = toLpℝ q (w.sqrtWeightSMul η) := by
  simp

/-- The second component of a test function in `L_u` is the class of `σ P η`. -/
theorem weightedLpComponent_one_toWeightedLp (η : 𝓓ℝ) :
    w.weightedLpComponent q 1 (w.toWeightedLp q η) = toLpℝ q (w.weightSMul (w.projApply η)) := by
  simp

/-! ### The embedding of `W_u` in `L^q` -/

/-- The spaces `L^q(ℝ, E)` that contain the components of elements of `W_u`. -/
local notation:max "Lqℝ" => Lp E q (volume : Measure ℝ)

section Complete

variable [CompleteSpace E]

/-- An identity between integrals of two components against compactly supported families of
operators holds on `W_u` when it holds for the test functions. -/
private theorem integral_apply_eq_of_forall_testFunction {A C : 𝓓((⊤ : Opens ℝ), E →L[ℝ] E)}
    {i j : Fin 3} (h : ∀ ξ : 𝓓ℝ, ∫ s, A s (w.weightedSobolevEmbedding q ξ i s) =
      ∫ s, C s (w.weightedSobolevEmbedding q ξ j s)) (x : w.weightedSobolev q) :
    ∫ s, A s ((x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) i s) =
      ∫ s, C s ((x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) j s) := by
  let pairing := TestFunction.lpPairingCLM (Ω := (⊤ : Opens ℝ)) (n := ⊤)
    (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) q volume
  let component (k : Fin 3) : w.weightedSobolev q →L[ℝ] Lqℝ :=
    PiLp.proj 1 (fun _ : Fin 3 ↦ Lqℝ) k ∘L (w.weightedSobolev q).subtypeL
  have key := DFunLike.congr_fun (w.weightedSobolev_clm_ext q
    (S := pairing A ∘L component i) (T := pairing C ∘L component j)
    fun ξ ↦ by simpa [pairing, component] using h ξ) x
  simpa [pairing, component] using key

/-- The second component of an element of `W_u` is the weak derivative of the first. -/
private theorem integral_smul_apply_one_eq (x : w.weightedSobolev q) {ζ : ℝ → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) :
    ∫ s, ζ s • (x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) 1 s =
      ∫ s, (-deriv ζ s) • (x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) 0 s := by
  have h := w.integral_apply_eq_of_forall_testFunction q (i := 1) (j := 0)
    (A := ⟨fun s ↦ ζ s • ContinuousLinearMap.id ℝ E, hζ.smul contDiff_const,
      hζc.smul_right, by simp⟩)
    (C := ⟨fun s ↦ (-deriv ζ s) • ContinuousLinearMap.id ℝ E,
      (contDiff_infty_iff_deriv.1 hζ).2.neg.smul contDiff_const, hζc.deriv.neg.smul_right,
      by simp⟩) (fun ξ ↦ ?_) x
  · simpa using h
  have hibp := integral_smul_deriv_eq_neg_integral_deriv_smul_of_hasCompactSupport
    (fun _ _ ↦ (hζ.of_le (by simp)).contDiffAt) ((w.sqrtWeightSMul ξ).contDiff.of_le (by simp))
    (w.sqrtWeightSMul ξ).hasCompactSupport
  rw [← integral_neg] at hibp
  refine Eq.trans (integral_congr_ae ?_) (hibp.trans (integral_congr_ae ?_))
  · filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := q) (ν := volume)
      (∂ₛ (w.sqrtWeightSMul ξ))] with s hs
    rw [weightedSobolevEmbedding_apply_one, hs, lineDerivOpCLM_apply,
      TestFunction.lineDerivOp_one_apply_eq_deriv]
    simp
  · filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := q) (ν := volume)
      (w.sqrtWeightSMul ξ)] with s hs
    simp [hs, smul_comm (deriv ζ s)]

/-- The third component `σ (P ξ)'` of an element of `W_u` is determined weakly by the first. -/
private theorem exists_integral_smul_apply_two_eq {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) : ∃ C : ℝ → E →L[ℝ] E, ∀ x : w.weightedSobolev q,
      ∫ s, ζ s • (x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) 2 s =
        ∫ s, C s ((x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) 0 s) := by
  have hσ := hζ.mul w.contDiff_weight
  have hσc : HasCompactSupport fun s ↦ ζ s * w.weight s := hζc.mul_right
  refine ⟨fun s ↦ (-(deriv (fun s ↦ ζ s * w.weight s) s * (√(w.weight s))⁻¹)) • w.proj s,
    fun x ↦ ?_⟩
  have h := w.integral_apply_eq_of_forall_testFunction q (i := 2) (j := 0)
    (A := ⟨fun s ↦ ζ s • ContinuousLinearMap.id ℝ E, hζ.smul contDiff_const,
      hζc.smul_right, by simp⟩)
    (C := ⟨fun s ↦ (-(deriv (fun s ↦ ζ s * w.weight s) s * (√(w.weight s))⁻¹)) • w.proj s,
      ((contDiff_infty_iff_deriv.1 hσ).2.mul w.contDiff_inv_sqrt_weight).neg.smul w.contDiff_proj,
      hσc.deriv.mul_right.neg.smul_right, by simp⟩) (fun ξ ↦ ?_) x
  · simpa using h
  have hibp := integral_smul_deriv_eq_neg_integral_deriv_smul_of_hasCompactSupport
    (fun _ _ ↦ (hσ.of_le (by simp)).contDiffAt) ((w.projApply ξ).contDiff.of_le (by simp))
    (w.projApply ξ).hasCompactSupport
  rw [← integral_neg] at hibp
  refine Eq.trans (integral_congr_ae ?_) (hibp.trans (integral_congr_ae ?_))
  · filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := q) (ν := volume)
      (w.weightSMul (∂ₛ (w.projApply ξ)))] with s hs
    rw [weightedSobolevEmbedding_apply_two, hs, weightSMul_apply, lineDerivOpCLM_apply,
      TestFunction.lineDerivOp_one_apply_eq_deriv]
    simp [smul_smul, mul_comm]
  · filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := q) (ν := volume)
      (w.sqrtWeightSMul ξ)] with s hs
    simp only [weightedSobolevEmbedding_apply_zero, hs, projApply_apply, TestFunction.coe_mk]
    rw [neg_smul, neg_apply, smul_apply, mul_smul,
      ← map_smul _ (√(w.weight s))⁻¹, inv_sqrt_weight_smul_sqrtWeightSMul_apply]

/-- **`W_u` embeds in `L^q(ℝ, E)`.** An element of `W_u` is determined by its first component
`σ^{1/2} ξ`: the other two, `(σ^{1/2} ξ)'` and `σ (P ξ)'`, are weak derivatives computed from it. -/
theorem injective_weightedSobolev_apply_zero : Function.Injective
    fun x : w.weightedSobolev q ↦ (x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) 0 := by
  suffices h : ∀ x : w.weightedSobolev q, (x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) 0 = 0 → x = 0 from
    fun x y hxy ↦ sub_eq_zero.1 (h (x - y) (by simpa [sub_eq_zero] using hxy))
  intro x hx
  have h0 : ∀ᵐ s, (x : PiLp 1 fun _ : Fin 3 ↦ Lqℝ) 0 s = 0 := Lp.eq_zero_iff_ae_eq_zero.1 hx
  refine Subtype.ext (PiLp.ext fun i ↦ ?_)
  fin_cases i
  · exact hx
  · refine Lp.eq_zero_of_forall_integral_testFunction_smul_eq_zero fun ζ ↦ ?_
    exact (w.integral_smul_apply_one_eq q x ζ.contDiff ζ.hasCompactSupport).trans
      (integral_eq_zero_of_ae (h0.mono fun s hs ↦ by simp [hs]))
  · refine Lp.eq_zero_of_forall_integral_testFunction_smul_eq_zero fun ζ ↦ ?_
    obtain ⟨C, hC⟩ := w.exists_integral_smul_apply_two_eq q ζ.contDiff ζ.hasCompactSupport
    exact (hC x).trans (integral_eq_zero_of_ae (h0.mono fun s hs ↦ by simp [hs]))

end Complete

/-! ### The derivative from `W_u` to `L_u` -/

omit [Fact (1 ≤ q)] in
/-- If `|(σ^{1/2})'| ≤ K σ^{1/2}` everywhere, then `K` is nonnegative, since `σ^{1/2} > 0`. -/
private theorem nonneg_of_abs_deriv_sqrt_weight_le {K : ℝ}
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s)) : 0 ≤ K :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hρ 0)) (w.sqrt_weight_pos 0)

/-- The product rule `σ^{1/2} ξ' = (σ^{1/2} ξ)' - (σ^{1/2})' ξ`. -/
private theorem sqrtWeightSMul_lineDerivOp (hρ' : ContDiff ℝ ∞ (deriv fun s ↦ √(w.weight s)))
    (ξ : 𝓓ℝ) :
    w.sqrtWeightSMul (∂ₛ ξ) =
      ∂ₛ (w.sqrtWeightSMul ξ) - TestFunction.smulLeftCLM _ _ _ (deriv fun s ↦ √(w.weight s)) ξ := by
  ext s
  have hd : HasDerivAt (fun s ↦ √(w.weight s) • ξ s)
      (√(w.weight s) • deriv ξ s + deriv (fun s ↦ √(w.weight s)) s • ξ s) s :=
    (w.contDiff_sqrt_weight.differentiable (by simp) s).hasDerivAt.smul
      (ξ.contDiff.differentiable (by simp) s).hasDerivAt
  rw [IsSubApply.sub_apply, sqrtWeightSMul_apply, lineDerivOpCLM_apply, lineDerivOpCLM_apply,
    TestFunction.lineDerivOp_one_apply_eq_deriv, TestFunction.lineDerivOp_one_apply_eq_deriv,
    coe_sqrtWeightSMul, hd.deriv, TestFunction.smulLeftCLM_apply_apply hρ', add_sub_cancel_right]

/-- The product rule `σ P ξ' = σ (P ξ)' - σ P' ξ`. -/
private theorem weightSMul_projApply_lineDerivOp (hP' : ContDiff ℝ ∞ (deriv w.proj)) (ξ : 𝓓ℝ) :
    w.weightSMul (w.projApply (∂ₛ ξ)) = w.weightSMul (∂ₛ (w.projApply ξ)) -
      w.weightSMul (TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hP' ξ) := by
  ext s
  rw [IsSubApply.sub_apply, weightSMul_apply, weightSMul_apply, projApply_apply,
    lineDerivOpCLM_apply, lineDerivOpCLM_apply, TestFunction.lineDerivOp_one_apply_eq_deriv,
    TestFunction.lineDerivOp_one_apply_eq_deriv, coe_projApply,
    deriv_clm_apply (w.contDiff_proj.differentiable (by simp) s)
      (ξ.contDiff.differentiable (by simp) s)]
  simp only [weightSMul_apply, TestFunction.bilinLeftCLM_apply, ContinuousLinearMap.apply_apply,
    ← smul_sub, add_sub_cancel_left]

/-- **The derivative is bounded from `W_u` to `L_u`.** If the square root of the weight and the
operator family vary slowly, `|(σ^{1/2})'| ≤ K σ^{1/2}` and `σ ‖P'‖ ≤ K σ^{1/2}`, then for every
test function `‖ξ'‖_{L_u} ≤ (1 + 2 K) ‖ξ‖_{W_u}`. -/
theorem norm_weightedLpEmbedding_lineDerivOp_le {K : ℝ}
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s))
    (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s)) (ξ : 𝓓ℝ) :
    ‖w.weightedLpEmbedding q (∂ₛ ξ)‖ ≤ (1 + 2 * K) * ‖w.weightedSobolevEmbedding q ξ‖ := by
  have hK := w.nonneg_of_abs_deriv_sqrt_weight_le hρ
  have hρ' : ContDiff ℝ ∞ (deriv fun s ↦ √(w.weight s)) :=
    w.contDiff_sqrt_weight.iterate_deriv 1
  have hP' : ContDiff ℝ ∞ (deriv w.proj) := w.contDiff_proj.iterate_deriv 1
  -- the correction terms `(σ^{1/2})' ξ` and `σ P' ξ` are bounded by `K σ^{1/2} ‖ξ‖`
  have ha : ‖toLpℝ q (TestFunction.smulLeftCLM _ _ _ (deriv fun s ↦ √(w.weight s)) ξ)‖ ≤
      K * ‖toLpℝ q (w.sqrtWeightSMul ξ)‖ :=
    TestFunction.norm_ambientToLp_le_mul fun s ↦ by
      rw [TestFunction.smulLeftCLM_apply_apply hρ', sqrtWeightSMul_apply, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_of_nonneg (w.sqrt_weight_pos s).le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hρ s) (norm_nonneg _)
  have hb : ‖toLpℝ q (w.weightSMul (TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hP'
      ξ))‖ ≤ K * ‖toLpℝ q (w.sqrtWeightSMul ξ)‖ :=
    TestFunction.norm_ambientToLp_le_mul fun s ↦ by
      simp only [weightSMul_apply, TestFunction.bilinLeftCLM_apply, sqrtWeightSMul_apply,
        ContinuousLinearMap.apply_apply, norm_smul, Real.norm_of_nonneg (w.weight_pos s).le,
        Real.norm_of_nonneg (w.sqrt_weight_pos s).le, ← mul_assoc]
      calc w.weight s * ‖deriv w.proj s (ξ s)‖
          ≤ w.weight s * ‖deriv w.proj s‖ * ‖ξ s‖ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left ((deriv w.proj s).le_opNorm _) (w.weight_pos s).le
        _ ≤ K * √(w.weight s) * ‖ξ s‖ := mul_le_mul_of_nonneg_right (hP s) (norm_nonneg _)
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, weightedLpEmbedding_apply_zero,
    weightedLpEmbedding_apply_one, w.sqrtWeightSMul_lineDerivOp hρ',
    w.weightSMul_projApply_lineDerivOp hP', map_sub, map_sub, PiLp.norm_eq_of_L1,
    Fin.sum_univ_three, weightedSobolevEmbedding_apply_zero, weightedSobolevEmbedding_apply_one,
    weightedSobolevEmbedding_apply_two]
  have h₁ := norm_sub_le (toLpℝ q (∂ₛ (w.sqrtWeightSMul ξ)))
    (toLpℝ q (TestFunction.smulLeftCLM _ _ _ (deriv fun s ↦ √(w.weight s)) ξ))
  have h₂ := norm_sub_le (toLpℝ q (w.weightSMul (∂ₛ (w.projApply ξ))))
    (toLpℝ q (w.weightSMul (TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hP' ξ)))
  nlinarith [norm_nonneg (toLpℝ q (w.sqrtWeightSMul ξ)),
    norm_nonneg (toLpℝ q (∂ₛ (w.sqrtWeightSMul ξ))),
    norm_nonneg (toLpℝ q (w.weightSMul (∂ₛ (w.projApply ξ))))]

variable [CompleteSpace E]

/-- **The derivative `∂_s : W_u → L_u`**, the continuous extension to `W_u` of the derivative of
test functions. When the weight and the operator family vary slowly, it is characterized by its
values on test functions (`TauCeti.DegenerateEndWeight.derivCLM_toWeightedSobolev`) and bounded
(`TauCeti.DegenerateEndWeight.opNorm_derivCLM_le`). -/
def derivCLM : w.weightedSobolev q →L[ℝ] w.weightedLp q :=
  (w.toWeightedLp q ∘ₗ (∂ₛ : 𝓓ℝ →L[ℝ] 𝓓ℝ).toLinearMap).extendOfNorm (w.toWeightedSobolev q)

/-- On a test function, the derivative `∂_s : W_u → L_u` is the derivative. -/
theorem derivCLM_toWeightedSobolev {K : ℝ}
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s))
    (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s)) (ξ : 𝓓ℝ) :
    w.derivCLM q (w.toWeightedSobolev q ξ) = w.toWeightedLp q (∂ₛ ξ) :=
  LinearMap.extendOfNorm_eq (w.denseRange_toWeightedSobolev q)
    ⟨1 + 2 * K, w.norm_weightedLpEmbedding_lineDerivOp_le q hρ hP⟩ ξ

/-- The derivative `∂_s : W_u → L_u` has operator norm at most `1 + 2 K`. -/
theorem opNorm_derivCLM_le {K : ℝ}
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s))
    (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s)) :
    ‖w.derivCLM q‖ ≤ 1 + 2 * K :=
  LinearMap.opNorm_extendOfNorm_le (w.denseRange_toWeightedSobolev q)
    (by linarith [w.nonneg_of_abs_deriv_sqrt_weight_le hρ])
    (w.norm_weightedLpEmbedding_lineDerivOp_le q hρ hP)

end DegenerateEndWeight

/-! ### The weight data of a degenerate tail -/

namespace DegenerateEndWeight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ℝ → E} {c a : ℝ}

/-- **The weight data of a degenerate tail.** For a trajectory whose velocity `v = u_s` is smooth
and never vanishes: the tail weight `σ = TauCeti.tailWeight v c a`, equal to `c > 0` near `-∞` and
to `‖v‖⁻¹` near `+∞`, and the longitudinal projections `Π_L(s)` onto the lines `ℝ ∙ v s`. -/
def ofVelocity (v : ℝ → E) (c a : ℝ) (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (hc : 0 < c) :
    DegenerateEndWeight E where
  weight := tailWeight v c a
  proj s := (ℝ ∙ v s).starProjection
  weight_pos := tailWeight_pos hc fun s _ ↦ hne s
  contDiff_sqrt_weight := (contDiff_tailWeight hv fun s _ ↦ hne s).sqrt fun s ↦
    (tailWeight_pos hc (fun s _ ↦ hne s) s).ne'
  contDiff_proj := hv.starProjection_span_singleton hne

/-- The weight of a degenerate tail is the tail weight. -/
@[simp]
theorem ofVelocity_weight (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (hc : 0 < c) :
    (ofVelocity v c a hv hne hc).weight = tailWeight v c a :=
  (rfl)

/-- The operators of a degenerate tail are the longitudinal projections. -/
@[simp]
theorem ofVelocity_proj (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (hc : 0 < c) (s : ℝ) :
    (ofVelocity v c a hv hne hc).proj s = (ℝ ∙ v s).starProjection :=
  (rfl)

/-- Under the fold estimates, the weight data of a degenerate tail varies slowly, uniformly on the
line: `|(σ^{1/2})'| ≤ K σ^{1/2}` and `σ ‖Π_L'‖ ≤ K σ^{1/2}`. -/
theorem exists_bound_ofVelocity (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (hc : 0 < c)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) (hbot : deriv v =O[atBot] v) :
    ∃ K, (∀ s, |deriv (fun s ↦ √((ofVelocity v c a hv hne hc).weight s)) s| ≤
        K * √((ofVelocity v c a hv hne hc).weight s)) ∧
      ∀ s, (ofVelocity v c a hv hne hc).weight s * ‖deriv (ofVelocity v c a hv hne hc).proj s‖ ≤
        K * √((ofVelocity v c a hv hne hc).weight s) := by
  have hv₁ : ContDiff ℝ 1 v := hv.of_le (by simp)
  obtain ⟨K₁, h₁⟩ :=
    exists_forall_abs_deriv_sqrt_tailWeight_le (a := a) hv₁ (fun s _ ↦ hne s) hc hfold hfold'
  obtain ⟨K₂, h₂⟩ :=
    exists_forall_tailWeight_mul_norm_deriv_starProjection_le (a := a) hv₁ hne hc hfold hfold' hbot
  exact ⟨max K₁ K₂,
    fun s ↦ (h₁ s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)),
    fun s ↦ (h₂ s).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))⟩

variable (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- **The derivative is bounded from `W_u` to `L_u` along a degenerate tail.** Let the velocity
`v = u_s` of a trajectory be smooth and never vanish, satisfy the fold estimates `s⁻² = O(‖v s‖)`
and `v' = O(s⁻³)` at `+∞`, and `v' = O(v)` at `-∞`, as at a nondegenerate end. Then for the tail
weight and the longitudinal projection, `‖ξ'‖_{L_u} ≤ C ‖ξ‖_{W_u}` for every test function `ξ`. -/
theorem exists_norm_weightedLpEmbedding_lineDerivOp_le_ofVelocity (hv : ContDiff ℝ ∞ v)
    (hne : ∀ s, v s ≠ 0) (hc : 0 < c)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) (hbot : deriv v =O[atBot] v) :
    ∃ C, ∀ ξ, ‖(ofVelocity v c a hv hne hc).weightedLpEmbedding q (∂_{(1 : ℝ)} ξ)‖ ≤
      C * ‖(ofVelocity v c a hv hne hc).weightedSobolevEmbedding q ξ‖ := by
  obtain ⟨K, hρ, hP⟩ := exists_bound_ofVelocity (a := a) hv hne hc hfold hfold' hbot
  exact ⟨1 + 2 * K, (ofVelocity v c a hv hne hc).norm_weightedLpEmbedding_lineDerivOp_le q hρ hP⟩

/-- **The derivative `∂_s : W_u → L_u` on test functions along a degenerate tail.** Under the
hypotheses of
`TauCeti.DegenerateEndWeight.exists_norm_weightedLpEmbedding_lineDerivOp_le_ofVelocity`, the
continuous extension `TauCeti.DegenerateEndWeight.derivCLM` is the derivative on test functions. -/
theorem derivCLM_toWeightedSobolev_ofVelocity [CompleteSpace E] (hv : ContDiff ℝ ∞ v)
    (hne : ∀ s, v s ≠ 0) (hc : 0 < c)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) (hbot : deriv v =O[atBot] v)
    (ξ : 𝓓((⊤ : Opens ℝ), E)) :
    (ofVelocity v c a hv hne hc).derivCLM q ((ofVelocity v c a hv hne hc).toWeightedSobolev q ξ) =
      (ofVelocity v c a hv hne hc).toWeightedLp q (∂_{(1 : ℝ)} ξ) := by
  obtain ⟨K, hρ, hP⟩ := exists_bound_ofVelocity (a := a) hv hne hc hfold hfold' hbot
  exact (ofVelocity v c a hv hne hc).derivCLM_toWeightedSobolev q hρ hP ξ

end DegenerateEndWeight

end TauCeti
