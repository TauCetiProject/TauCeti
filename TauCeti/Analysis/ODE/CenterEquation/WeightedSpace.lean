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
public import TauCeti.Analysis.ODE.CenterEquation.LongitudinalProjection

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
`(σ^{1/2} ξ, (σ^{1/2} ξ)', σ (P ξ)')` of `L^q` functions (`TauCeti.DegenerateEndWeight.domainJet`)
and `η` the pair `(σ^{1/2} η, σ P η)` (`TauCeti.DegenerateEndWeight.targetJet`); both are
continuous linear maps for the topology of test functions. In the `ℓ¹` sums of copies of
`L^q(ℝ, E)` their norms are the two norms above (`TauCeti.DegenerateEndWeight.norm_domainJet`,
`TauCeti.DegenerateEndWeight.norm_targetJet`), and both maps are injective, since `σ > 0`
(`TauCeti.DegenerateEndWeight.domainJet_injective`,
`TauCeti.DegenerateEndWeight.targetJet_injective`). So the completions are the closures of their
ranges, `TauCeti.DegenerateEndWeight.domain` and `TauCeti.DegenerateEndWeight.target`, which are
Banach spaces when `E` is complete.

The derivative `∂_s` is bounded from `W_u` to `L_u` as soon as the weight and the operator family
vary slowly: if `|(σ^{1/2})'| ≤ K σ^{1/2}` and `σ ‖P'‖ ≤ K σ^{1/2}`, then
`‖ξ'‖_{L_u} ≤ (1 + 2 K) ‖ξ‖_{W_u}` (`TauCeti.DegenerateEndWeight.norm_targetJet_lineDerivOp_le`).
Indeed `σ^{1/2} ξ' = (σ^{1/2} ξ)' - (σ^{1/2})' ξ` and `σ P ξ' = σ (P ξ)' - σ P' ξ`, and both
correction terms are bounded pointwise by `K σ^{1/2} ‖ξ‖`. The derivative therefore extends to a
continuous operator `∂_s : W_u → L_u` (`TauCeti.DegenerateEndWeight.derivL`), of norm at most
`1 + 2 K`.

For a trajectory whose velocity `v = u_s` is smooth and never vanishes, the tail weight
`TauCeti.tailWeight v c a` and the longitudinal projections `(ℝ ∙ v s).starProjection` form such
weight data (`TauCeti.DegenerateEndWeight.ofVelocity`). Under the fold estimates `‖v s‖ ≍ s⁻²` and
`v' = O(s⁻³)` at `+∞`, and `v' = O(v)` at the nondegenerate end `-∞`, they vary slowly on the whole
line (`TauCeti.exists_forall_abs_deriv_sqrt_tailWeight_le`,
`TauCeti.exists_forall_tailWeight_mul_norm_deriv_starProjection_le`), so `∂_s : W_u → L_u` is
bounded (`TauCeti.DegenerateEndWeight.exists_opNorm_derivL_le_ofVelocity`).

The weight and the operator family are taken smooth, rather than `C¹`, so that the three
components of the jets are test functions, and the jets are composites of the multiplication
`TestFunction.smulLeftCLM`, Mathlib's `TestFunction.bilinLeftCLM` and `lineDerivOpCLM`, and
the class map `TestFunction.ambientToLp`. The tail weight of a smooth trajectory is smooth.

The model is that of the tail lemmas: sections are maps from the line into a fixed space `E` of
loops, so `W^{1,q}` measures the derivative in `s` only.

## Main definitions

* `TauCeti.DegenerateEndWeight`: a positive weight with smooth square root and a smooth family of
  operators.
* `TauCeti.DegenerateEndWeight.domainJet`, `TauCeti.DegenerateEndWeight.targetJet`: the embeddings
  of the test functions, with the norms of `W_u` and `L_u`, into `ℓ¹` sums of `L^q(ℝ, E)`.
* `TauCeti.DegenerateEndWeight.domain`, `TauCeti.DegenerateEndWeight.target`: the completions
  `W_u` and `L_u`, with the test functions `TauCeti.DegenerateEndWeight.toDomain` and
  `TauCeti.DegenerateEndWeight.toTarget` dense in them.
* `TauCeti.DegenerateEndWeight.derivL`: the derivative `∂_s : W_u → L_u`.
* `TauCeti.DegenerateEndWeight.ofVelocity`: the tail weight and the longitudinal projections of a
  trajectory.

## Main results

* `TauCeti.DegenerateEndWeight.norm_domainJet`, `TauCeti.DegenerateEndWeight.norm_targetJet`: the
  norms of the jets are the norms of `W_u` and `L_u`.
* `TauCeti.DegenerateEndWeight.domainJet_injective`,
  `TauCeti.DegenerateEndWeight.targetJet_injective`: these norms are norms.
* `TauCeti.DegenerateEndWeight.norm_targetJet_lineDerivOp_le`: the derivative is bounded from
  `W_u` to `L_u`; `TauCeti.DegenerateEndWeight.derivL_toDomain` and
  `TauCeti.DegenerateEndWeight.opNorm_derivL_le` for its extension.
* `TauCeti.DegenerateEndWeight.exists_norm_targetJet_lineDerivOp_le_ofVelocity`,
  `TauCeti.DegenerateEndWeight.exists_opNorm_derivL_le_ofVelocity`: the same for the tail weight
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

/-! ### The jets of a test function -/

/-- Multiplication of test functions by the square root `σ^{1/2}` of the weight. -/
def sqrtWeightSMul : 𝓓ℝ →L[ℝ] 𝓓ℝ :=
  TestFunction.smulLeftCLM w.contDiff_sqrt_weight

/-- Multiplication of test functions by the weight `σ`. -/
def weightSMul : 𝓓ℝ →L[ℝ] 𝓓ℝ :=
  TestFunction.smulLeftCLM w.contDiff_weight

/-- Pointwise application of the operator family, `ξ ↦ P ξ`. -/
def projApply : 𝓓ℝ →L[ℝ] 𝓓ℝ :=
  TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) w.contDiff_proj

/-- The value of `σ^{1/2} ξ`. -/
@[simp]
theorem sqrtWeightSMul_apply (ξ : 𝓓ℝ) (s : ℝ) : w.sqrtWeightSMul ξ s = √(w.weight s) • ξ s :=
  TestFunction.smulLeftCLM_apply _ _ _

/-- The value of `σ ξ`. -/
@[simp]
theorem weightSMul_apply (ξ : 𝓓ℝ) (s : ℝ) : w.weightSMul ξ s = w.weight s • ξ s :=
  TestFunction.smulLeftCLM_apply _ _ _

/-- The value of `P ξ`. -/
@[simp]
theorem projApply_apply (ξ : 𝓓ℝ) (s : ℝ) : w.projApply ξ s = w.proj s (ξ s) :=
  (rfl)

/-- The section `σ^{1/2} ξ`, as a function. -/
theorem coe_sqrtWeightSMul (ξ : 𝓓ℝ) : ⇑(w.sqrtWeightSMul ξ) = fun s ↦ √(w.weight s) • ξ s :=
  funext (w.sqrtWeightSMul_apply ξ)

/-- The section `P ξ`, as a function. -/
theorem coe_projApply (ξ : 𝓓ℝ) : ⇑(w.projApply ξ) = fun s ↦ w.proj s (ξ s) :=
  (rfl)

variable (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- **The jet of the domain norm.** A test function `ξ` goes to the triple
`(σ^{1/2} ξ, (σ^{1/2} ξ)', σ (P ξ)')` in the `ℓ¹` sum of three copies of `L^q(ℝ, E)`, whose norm is
the norm `‖σ^{1/2} ξ‖_{W^{1,q}} + ‖σ ∇_s (P ξ)‖_{L^q}` of `W_u`
(`TauCeti.DegenerateEndWeight.norm_domainJet`). -/
def domainJet : 𝓓ℝ →L[ℝ] PiLp 1 (fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ)) :=
  (PiLp.continuousLinearEquiv 1 ℝ _).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi ![toLpℝ q ∘L w.sqrtWeightSMul, toLpℝ q ∘L ∂ₛ ∘L w.sqrtWeightSMul,
      toLpℝ q ∘L w.weightSMul ∘L ∂ₛ ∘L w.projApply]

/-- **The jet of the target norm.** A test function `η` goes to the pair `(σ^{1/2} η, σ P η)` in
the `ℓ¹` sum of two copies of `L^q(ℝ, E)`, whose norm is the norm
`‖σ^{1/2} η‖_{L^q} + ‖σ P η‖_{L^q}` of `L_u` (`TauCeti.DegenerateEndWeight.norm_targetJet`). -/
def targetJet : 𝓓ℝ →L[ℝ] PiLp 1 (fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) :=
  (PiLp.continuousLinearEquiv 1 ℝ _).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi ![toLpℝ q ∘L w.sqrtWeightSMul, toLpℝ q ∘L w.weightSMul ∘L w.projApply]

/-- The first component of the domain jet is the class of `σ^{1/2} ξ`. -/
@[simp]
theorem domainJet_apply_zero (ξ : 𝓓ℝ) : w.domainJet q ξ 0 = toLpℝ q (w.sqrtWeightSMul ξ) :=
  (rfl)

/-- The second component of the domain jet is the class of `(σ^{1/2} ξ)'`. -/
@[simp]
theorem domainJet_apply_one (ξ : 𝓓ℝ) :
    w.domainJet q ξ 1 = toLpℝ q (∂ₛ (w.sqrtWeightSMul ξ)) :=
  (rfl)

/-- The third component of the domain jet is the class of `σ (P ξ)'`. -/
@[simp]
theorem domainJet_apply_two (ξ : 𝓓ℝ) :
    w.domainJet q ξ 2 = toLpℝ q (w.weightSMul (∂ₛ (w.projApply ξ))) :=
  (rfl)

/-- The first component of the target jet is the class of `σ^{1/2} η`. -/
@[simp]
theorem targetJet_apply_zero (η : 𝓓ℝ) : w.targetJet q η 0 = toLpℝ q (w.sqrtWeightSMul η) :=
  (rfl)

/-- The second component of the target jet is the class of `σ P η`. -/
@[simp]
theorem targetJet_apply_one (η : 𝓓ℝ) :
    w.targetJet q η 1 = toLpℝ q (w.weightSMul (w.projApply η)) :=
  (rfl)

/-- **The norm of `W_u`.** The norm of the jet of `ξ` is
`‖σ^{1/2} ξ‖_{L^q} + ‖(σ^{1/2} ξ)'‖_{L^q} + ‖σ (P ξ)'‖_{L^q}`. -/
theorem norm_domainJet (ξ : 𝓓ℝ) :
    ‖w.domainJet q ξ‖ =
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
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three, domainJet_apply_zero, domainJet_apply_one,
    domainJet_apply_two, TestFunction.norm_ambientToLp, TestFunction.norm_ambientToLp,
    TestFunction.norm_ambientToLp, h₁, h₂, coe_sqrtWeightSMul]

/-- **The norm of `L_u`.** The norm of the jet of `η` is
`‖σ^{1/2} η‖_{L^q} + ‖σ P η‖_{L^q}`. -/
theorem norm_targetJet (η : 𝓓ℝ) :
    ‖w.targetJet q η‖ =
      (eLpNorm (fun s ↦ √(w.weight s) • η s) q volume).toReal +
        (eLpNorm (fun s ↦ w.weight s • w.proj s (η s)) q volume).toReal := by
  have h : ⇑(w.weightSMul (w.projApply η)) = fun s ↦ w.weight s • w.proj s (η s) := by
    ext s
    rw [weightSMul_apply, projApply_apply]
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, targetJet_apply_zero, targetJet_apply_one,
    TestFunction.norm_ambientToLp, TestFunction.norm_ambientToLp, h, coe_sqrtWeightSMul]

/-- A test function is determined by the class of `σ^{1/2} ξ`, since the weight is positive. -/
theorem toLp_sqrtWeightSMul_injective :
    Function.Injective fun ξ : 𝓓ℝ ↦ toLpℝ q (w.sqrtWeightSMul ξ) := by
  intro ξ η h
  -- Two continuous functions equal almost everywhere are equal.
  have hae : (w.sqrtWeightSMul ξ : ℝ → E) =ᵐ[volume] w.sqrtWeightSMul η :=
    (TestFunction.coeFn_ambientToLp _).symm.trans
      ((congrArg (fun f : Lp E q volume ↦ (f : ℝ → E)) h).symm ▸
        TestFunction.coeFn_ambientToLp _)
  have heq := (Continuous.ae_eq_iff_eq volume (w.sqrtWeightSMul ξ).continuous
    (w.sqrtWeightSMul η).continuous).1 hae
  ext s
  have hs := congrFun heq s
  simp only [sqrtWeightSMul_apply] at hs
  exact smul_right_injective E (w.sqrt_weight_pos s).ne' hs

/-- The norm of `W_u` is a norm: the jet of the domain is injective. -/
theorem domainJet_injective : Function.Injective (w.domainJet q) :=
  fun _ _ h ↦ w.toLp_sqrtWeightSMul_injective q (congrArg (· 0) h)

/-- The norm of `L_u` is a norm: the jet of the target is injective. -/
theorem targetJet_injective : Function.Injective (w.targetJet q) :=
  fun _ _ h ↦ w.toLp_sqrtWeightSMul_injective q (congrArg (· 0) h)

/-! ### The spaces `W_u` and `L_u` -/

/-- **The space `W_u`**: the completion of the test functions in the norm
`‖σ^{1/2} ξ‖_{W^{1,q}} + ‖σ ∇_s (P ξ)‖_{L^q}`, realized as the closure of the range of the
isometric jet `TauCeti.DegenerateEndWeight.domainJet`. -/
def domain : Submodule ℝ (PiLp 1 (fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ))) :=
  (LinearMap.range (w.domainJet q : 𝓓ℝ →ₗ[ℝ] _)).topologicalClosure

/-- **The space `L_u`**: the completion of the test functions in the norm
`‖σ^{1/2} η‖_{L^q} + ‖σ P η‖_{L^q}`, realized as the closure of the range of the isometric jet
`TauCeti.DegenerateEndWeight.targetJet`. -/
def target : Submodule ℝ (PiLp 1 (fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ))) :=
  (LinearMap.range (w.targetJet q : 𝓓ℝ →ₗ[ℝ] _)).topologicalClosure

/-- `W_u` is the closure of the jets of the test functions. -/
theorem mem_domain_iff {x : PiLp 1 (fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ))} :
    x ∈ w.domain q ↔ x ∈ closure (Set.range (w.domainJet q)) := by
  rw [domain, ← SetLike.mem_coe, Submodule.topologicalClosure_coe, LinearMap.coe_range,
    ContinuousLinearMap.coe_coe]

/-- `L_u` is the closure of the jets of the test functions. -/
theorem mem_target_iff {x : PiLp 1 (fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ))} :
    x ∈ w.target q ↔ x ∈ closure (Set.range (w.targetJet q)) := by
  rw [target, ← SetLike.mem_coe, Submodule.topologicalClosure_coe, LinearMap.coe_range,
    ContinuousLinearMap.coe_coe]

/-- `W_u` is closed in the `ℓ¹` sum of copies of `L^q(ℝ, E)`. -/
theorem isClosed_domain :
    IsClosed (w.domain q : Set (PiLp 1 (fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ)))) :=
  Submodule.isClosed_topologicalClosure _

/-- `L_u` is closed in the `ℓ¹` sum of copies of `L^q(ℝ, E)`. -/
theorem isClosed_target :
    IsClosed (w.target q : Set (PiLp 1 (fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)))) :=
  Submodule.isClosed_topologicalClosure _

/-- `W_u` is a Banach space. -/
instance [CompleteSpace E] : CompleteSpace (w.domain q) :=
  (w.isClosed_domain q).completeSpace_coe

/-- `L_u` is a Banach space. -/
instance [CompleteSpace E] : CompleteSpace (w.target q) :=
  (w.isClosed_target q).completeSpace_coe

/-- The jet of a test function lies in `W_u`. -/
theorem domainJet_mem_domain (ξ : 𝓓ℝ) : w.domainJet q ξ ∈ w.domain q :=
  Submodule.le_topologicalClosure _ ⟨ξ, rfl⟩

/-- The jet of a test function lies in `L_u`. -/
theorem targetJet_mem_target (η : 𝓓ℝ) : w.targetJet q η ∈ w.target q :=
  Submodule.le_topologicalClosure _ ⟨η, rfl⟩

/-- A test function as an element of `W_u`. -/
def toDomain : 𝓓ℝ →ₗ[ℝ] w.domain q :=
  (w.domainJet q : 𝓓ℝ →ₗ[ℝ] _).codRestrict (w.domain q) (w.domainJet_mem_domain q)

/-- A test function as an element of `L_u`. -/
def toTarget : 𝓓ℝ →ₗ[ℝ] w.target q :=
  (w.targetJet q : 𝓓ℝ →ₗ[ℝ] _).codRestrict (w.target q) (w.targetJet_mem_target q)

/-- A test function in `W_u` is its domain jet. -/
@[simp]
theorem coe_toDomain (ξ : 𝓓ℝ) : (w.toDomain q ξ : PiLp 1 _) = w.domainJet q ξ :=
  (rfl)

/-- A test function in `L_u` is its target jet. -/
@[simp]
theorem coe_toTarget (η : 𝓓ℝ) : (w.toTarget q η : PiLp 1 _) = w.targetJet q η :=
  (rfl)

/-- The test functions are dense in `W_u`. -/
theorem denseRange_toDomain : DenseRange (w.toDomain q) := by
  rw [DenseRange, Subtype.dense_iff]
  intro x hx
  rw [← Set.range_comp]
  exact (w.mem_domain_iff q).1 hx

/-- The test functions are dense in `L_u`. -/
theorem denseRange_toTarget : DenseRange (w.toTarget q) := by
  rw [DenseRange, Subtype.dense_iff]
  intro x hx
  rw [← Set.range_comp]
  exact (w.mem_target_iff q).1 hx

/-! ### The derivative from `W_u` to `L_u` -/

omit [Fact (1 ≤ q)] in
/-- If `|(σ^{1/2})'| ≤ K σ^{1/2}` everywhere, then `K` is nonnegative, since `σ^{1/2} > 0`. -/
private theorem nonneg_of_abs_deriv_sqrt_weight_le {K : ℝ}
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s)) : 0 ≤ K :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hρ 0)) (w.sqrt_weight_pos 0)

/-- The product rule `σ^{1/2} ξ' = (σ^{1/2} ξ)' - (σ^{1/2})' ξ`. -/
private theorem sqrtWeightSMul_lineDerivOp (hρ' : ContDiff ℝ ∞ (deriv fun s ↦ √(w.weight s)))
    (ξ : 𝓓ℝ) :
    w.sqrtWeightSMul (∂ₛ ξ) = ∂ₛ (w.sqrtWeightSMul ξ) - TestFunction.smulLeftCLM hρ' ξ := by
  ext s
  have hd : HasDerivAt (fun s ↦ √(w.weight s) • ξ s)
      (√(w.weight s) • deriv ξ s + deriv (fun s ↦ √(w.weight s)) s • ξ s) s :=
    (w.contDiff_sqrt_weight.differentiable (by simp) s).hasDerivAt.smul
      (ξ.contDiff.differentiable (by simp) s).hasDerivAt
  rw [IsSubApply.sub_apply, sqrtWeightSMul_apply, lineDerivOpCLM_apply, lineDerivOpCLM_apply,
    TestFunction.lineDerivOp_one_apply_eq_deriv, TestFunction.lineDerivOp_one_apply_eq_deriv,
    coe_sqrtWeightSMul, hd.deriv, TestFunction.smulLeftCLM_apply, add_sub_cancel_right]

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
test function `‖ξ'‖_{L_u} ≤ (1 + 2 K) ‖ξ‖_{W_u}`. The two terms of `‖ξ'‖_{L_u}` are
`σ^{1/2} ξ' = (σ^{1/2} ξ)' - (σ^{1/2})' ξ` and `σ P ξ' = σ (P ξ)' - σ P' ξ`, whose correction terms
are bounded pointwise by `K σ^{1/2} ‖ξ‖`. -/
theorem norm_targetJet_lineDerivOp_le {K : ℝ}
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s))
    (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s)) (ξ : 𝓓ℝ) :
    ‖w.targetJet q (∂ₛ ξ)‖ ≤ (1 + 2 * K) * ‖w.domainJet q ξ‖ := by
  have hK := w.nonneg_of_abs_deriv_sqrt_weight_le hρ
  have hρ' : ContDiff ℝ ∞ (deriv fun s ↦ √(w.weight s)) :=
    w.contDiff_sqrt_weight.iterate_deriv 1
  have hP' : ContDiff ℝ ∞ (deriv w.proj) := w.contDiff_proj.iterate_deriv 1
  -- the correction terms `(σ^{1/2})' ξ` and `σ P' ξ` are bounded by `K σ^{1/2} ‖ξ‖`
  have ha : ‖toLpℝ q (TestFunction.smulLeftCLM hρ' ξ)‖ ≤ K * ‖toLpℝ q (w.sqrtWeightSMul ξ)‖ :=
    TestFunction.norm_ambientToLp_le_mul fun s ↦ by
      rw [TestFunction.smulLeftCLM_apply, sqrtWeightSMul_apply, norm_smul, norm_smul,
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
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, targetJet_apply_zero, targetJet_apply_one,
    w.sqrtWeightSMul_lineDerivOp hρ', w.weightSMul_projApply_lineDerivOp hP', map_sub, map_sub,
    PiLp.norm_eq_of_L1, Fin.sum_univ_three, domainJet_apply_zero, domainJet_apply_one,
    domainJet_apply_two]
  have h₁ := norm_sub_le (toLpℝ q (∂ₛ (w.sqrtWeightSMul ξ)))
    (toLpℝ q (TestFunction.smulLeftCLM hρ' ξ))
  have h₂ := norm_sub_le (toLpℝ q (w.weightSMul (∂ₛ (w.projApply ξ))))
    (toLpℝ q (w.weightSMul (TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hP' ξ)))
  nlinarith [norm_nonneg (toLpℝ q (w.sqrtWeightSMul ξ)),
    norm_nonneg (toLpℝ q (∂ₛ (w.sqrtWeightSMul ξ))),
    norm_nonneg (toLpℝ q (w.weightSMul (∂ₛ (w.projApply ξ))))]

variable [CompleteSpace E]

/-- **The derivative `∂_s : W_u → L_u`**, the continuous extension to `W_u` of the derivative of
test functions. When the weight and the operator family vary slowly, it is characterized by its
values on test functions (`TauCeti.DegenerateEndWeight.derivL_toDomain`) and bounded
(`TauCeti.DegenerateEndWeight.opNorm_derivL_le`). -/
def derivL : w.domain q →L[ℝ] w.target q :=
  (w.toTarget q ∘ₗ (∂ₛ : 𝓓ℝ →L[ℝ] 𝓓ℝ).toLinearMap).extendOfNorm (w.toDomain q)

/-- On a test function, the derivative `∂_s : W_u → L_u` is the derivative. -/
theorem derivL_toDomain {K : ℝ}
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s))
    (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s)) (ξ : 𝓓ℝ) :
    w.derivL q (w.toDomain q ξ) = w.toTarget q (∂ₛ ξ) :=
  LinearMap.extendOfNorm_eq (w.denseRange_toDomain q)
    ⟨1 + 2 * K, w.norm_targetJet_lineDerivOp_le q hρ hP⟩ ξ

/-- The derivative `∂_s : W_u → L_u` has operator norm at most `1 + 2 K`. -/
theorem opNorm_derivL_le {K : ℝ}
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s))
    (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s)) :
    ‖w.derivL q‖ ≤ 1 + 2 * K :=
  LinearMap.opNorm_extendOfNorm_le (w.denseRange_toDomain q)
    (by linarith [w.nonneg_of_abs_deriv_sqrt_weight_le hρ])
    (w.norm_targetJet_lineDerivOp_le q hρ hP)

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
private theorem exists_bound_ofVelocity (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (hc : 0 < c)
    (hfold : (fun s ↦ ‖v s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) (hbot : deriv v =O[atBot] v) :
    ∃ K, (∀ s, |deriv (fun s ↦ √((ofVelocity v c a hv hne hc).weight s)) s| ≤
        K * √((ofVelocity v c a hv hne hc).weight s)) ∧
      ∀ s, (ofVelocity v c a hv hne hc).weight s * ‖deriv (ofVelocity v c a hv hne hc).proj s‖ ≤
        K * √((ofVelocity v c a hv hne hc).weight s) := by
  have hv₁ : ContDiff ℝ 1 v := hv.of_le (by simp)
  obtain ⟨K₁, h₁⟩ := exists_forall_abs_deriv_sqrt_tailWeight_le (a := a) hv₁ hne hc hfold hfold'
  obtain ⟨K₂, h₂⟩ :=
    exists_forall_tailWeight_mul_norm_deriv_starProjection_le (a := a) hv₁ hne hc hfold hfold' hbot
  exact ⟨max K₁ K₂,
    fun s ↦ (h₁ s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)),
    fun s ↦ (h₂ s).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))⟩

variable (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- **The derivative is bounded from `W_u` to `L_u` along a degenerate tail.** Let the velocity
`v = u_s` of a trajectory be smooth and never vanish, satisfy the fold estimates `‖v s‖ ≍ s⁻²` and
`v' = O(s⁻³)` at `+∞`, and `v' = O(v)` at `-∞`, as at a nondegenerate end. Then for the tail weight
and the longitudinal projection, `‖ξ'‖_{L_u} ≤ C ‖ξ‖_{W_u}` for every test function `ξ`. -/
theorem exists_norm_targetJet_lineDerivOp_le_ofVelocity (hv : ContDiff ℝ ∞ v)
    (hne : ∀ s, v s ≠ 0) (hc : 0 < c) (hfold : (fun s ↦ ‖v s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) (hbot : deriv v =O[atBot] v) :
    ∃ C, ∀ ξ, ‖(ofVelocity v c a hv hne hc).targetJet q (∂_{(1 : ℝ)} ξ)‖ ≤
      C * ‖(ofVelocity v c a hv hne hc).domainJet q ξ‖ := by
  obtain ⟨K, hρ, hP⟩ := exists_bound_ofVelocity (a := a) hv hne hc hfold hfold' hbot
  exact ⟨1 + 2 * K, (ofVelocity v c a hv hne hc).norm_targetJet_lineDerivOp_le q hρ hP⟩

/-- **The derivative `∂_s : W_u → L_u` along a degenerate tail.** Under the hypotheses of
`TauCeti.DegenerateEndWeight.exists_norm_targetJet_lineDerivOp_le_ofVelocity`, the continuous
extension `TauCeti.DegenerateEndWeight.derivL` of the derivative of test functions is bounded and
is the derivative on test functions. -/
theorem exists_opNorm_derivL_le_ofVelocity [CompleteSpace E] (hv : ContDiff ℝ ∞ v)
    (hne : ∀ s, v s ≠ 0) (hc : 0 < c) (hfold : (fun s ↦ ‖v s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) (hbot : deriv v =O[atBot] v) :
    ∃ C, ‖(ofVelocity v c a hv hne hc).derivL q‖ ≤ C ∧
      ∀ ξ, (ofVelocity v c a hv hne hc).derivL q ((ofVelocity v c a hv hne hc).toDomain q ξ) =
        (ofVelocity v c a hv hne hc).toTarget q (∂_{(1 : ℝ)} ξ) := by
  obtain ⟨K, hρ, hP⟩ := exists_bound_ofVelocity (a := a) hv hne hc hfold hfold' hbot
  exact ⟨1 + 2 * K, (ofVelocity v c a hv hne hc).opNorm_derivL_le q hρ hP,
    (ofVelocity v c a hv hne hc).derivL_toDomain q hρ hP⟩

end DegenerateEndWeight

end TauCeti
