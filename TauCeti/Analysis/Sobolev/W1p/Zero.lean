/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Divergence.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Normed.Group.Pi
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The Sobolev space `W^{1,p}_0(Ω)`

This file builds `W^{1,p}_0(Ω)`, the closure of the test functions `C_c^∞(Ω)` inside the weak
Sobolev space `W^{1,p}(Ω)` of `TauCeti/Analysis/Sobolev/W1p/Basic.lean`. Meyers--Serrin density
is not proved here.

## Test functions as Sobolev functions

The embedding `C_c^∞(Ω) → W^{1,p}(Ω)` sends `φ` to the value-gradient jet `(φ, ∇φ)`, where `∇`
is Mathlib's `gradient`, the Riesz representative of the Fréchet derivative. Two things have to be
checked, and both are easy for a test function: the jet is `Lᵖ`, because `φ` and `∇φ` are
continuous with compact support; and the weak-derivative identity holds, because `∇φ` represents
the *classical* derivative, which is a weak derivative by
`TauCeti.hasWeakFDerivOn_of_differentiableOn`. The embedding is linear
(`TauCeti.W1p.ofTestFunctionₗ`), which is what makes its range a subspace.

## Why the closure, and why not all of `W^{1,p}(Ω)`

`W^{1,p}_0(Ω)` is defined as `TauCeti.w1p0Submodule`, the topological closure of that range. It is
the Sobolev-space stand-in for the homogeneous Dirichlet boundary condition `u|_{∂Ω} = 0`: no
boundary regularity of `Ω` is assumed, and no trace operator is needed to state it. The
distinction from `W^{1,p}(Ω)` is real: for example, the Poincaré inequality holds on this closed
subspace under a suitable geometric hypothesis but not on all of `W^{1,p}(Ω)`.

## Main declarations

* `TauCeti.W1p.ofTestFunctionₗ` and `TauCeti.W1p.ofTestFunctionₗ_injective`: the linear embedding
  `C_c^∞(Ω) → W^{1,p}(Ω)`, and its injectivity.
* `TauCeti.W1p.norm_sq_ofTestFunctionₗ_top_le`: on the whole space, the squared `W^{1,2}` norm of
  a finite family of test functions is at most the integral of their squared values and gradients.
* `TauCeti.W1p.exists_seq_norm_ofTestFunctionₗ_le_and_le_norm_testFunctionLp_sub_of_norm_le`:
  rescaling a bounded sequence of test functions, separated in `L^q(Ω)`, into the unit ball of
  `W^{1,p}(Ω)`.
* `TauCeti.w1p0Submodule` and `TauCeti.W1p0`: the space `W^{1,p}_0(Ω)`, complete for the graph
  norm.
* `TauCeti.W1p0.valueL`, `TauCeti.W1p0.valueL_injective` and `TauCeti.W1p0.norm_valueL_le_one`:
  the canonical continuous value map into `Lᵖ(Ω)`, its injectivity, and its operator norm at most
  one.
* `TauCeti.W1p0.aestronglyMeasurable_value` and `TauCeti.W1p0.aestronglyMeasurable_gradient`: the
  values and the gradients of an almost everywhere strongly measurable family in `W^{1,p}_0(Ω)`
  are almost everywhere strongly measurable families in `Lᵖ(Ω)`.
* `TauCeti.W1p0.denseRange_valueL_two`: test functions make the value map from
  `W^{1,2}_0(Ω)` dense in `L²(Ω)`, and `TauCeti.W1p0.valueL_ne_zero`: on a nonempty `Ω` the value
  map is nonzero for every `p`.
* `TauCeti.w1p0Submodule_subset_of_isClosed`: a closed set containing every test-function jet
  contains `W^{1,p}_0(Ω)`, which is how a property is extended from test functions to the whole
  space.
* `TauCeti.W1p.setIntegral_inner_gradient_mul_value_eq_neg`: integration by parts of
  `f ∈ W^{1,p}(Ω)` against `g ∈ W^{1,q}_0(Ω)` for Hölder conjugate exponents.
* `TauCeti.W1p.w1p0Submodule_le_ker_of_ae_mem_frontier`: a bounded operator into `L^q` of a
  measure carried by `frontier Ω` that sends every function continuous up to the boundary to its
  restriction vanishes on `W^{1,p}_0(Ω)`; this is how every trace operator kills `W^{1,p}_0(Ω)`.
* `TauCeti.mem_w1p0Submodule_iff_exists_seq_tendsto`: the elements of `W^{1,p}_0(Ω)` are exactly
  the graph-norm limits of sequences of test-function jets.
* `TauCeti.W1p.ofExponentLE_mem_w1p0Submodule` and `TauCeti.W1p0.ofExponentLEL`: on a set of
  finite measure and for `p ≤ q`, lowering the exponent maps `W^{1,q}_0(Ω)` into `W^{1,p}_0(Ω)`,
  as a continuous linear inclusion whose underlying `W^{1,p}(Ω)` function is
  `TauCeti.W1p.ofExponentLE` of the original one (`TauCeti.W1p0.coe_ofExponentLEL`).
* `TauCeti.W1p0.instNormedAddCommGroup` and `TauCeti.W1p0.instInnerProductSpace`: shortcut
  instances for the normed group structure of `W^{1,p}_0(Ω)` and the Hilbert space structure of
  `W^{1,2}_0(Ω)`. They are `local`: a file that needs them registers them.

## References

L. C. Evans, *Partial Differential Equations*, Section 5.2.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-! ### Test functions as Sobolev functions -/

omit [Fact (1 ≤ p)] in
private theorem hasWeakFDerivOn_testFunctionLp (phi : 𝓓(Omega, ℝ)) :
    HasWeakFDerivOn mu Omega (testFunctionLp (mu := mu) p phi)
      fun x => innerSL ℝ (gradientTestFunctionLp (mu := mu) p phi x) := by
  refine ((hasWeakFDerivOn_testFunction (μ := mu) phi).congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [testFunctionLp_apply_ae (mu := mu) p phi] with x hx using hx.symm
  · filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) p phi] with x hx
    rw [hx]

/-- **The test functions inside `W^{1,p}(Ω)`**: the linear embedding sending `φ ∈ C_c^∞(Ω)` to the
value-gradient jet `(φ, ∇φ)`. Linearity is what makes the range a subspace, hence its closure
`TauCeti.w1p0Submodule` a subspace too. -/
def W1p.ofTestFunctionₗ (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ENNReal)
    [Fact (1 ≤ p)] : 𝓓(Omega, ℝ) →ₗ[ℝ] W1p mu Omega p where
  toFun phi := W1p.mk (testFunctionLp p phi) (gradientTestFunctionLp p phi)
    (hasWeakFDerivOn_testFunctionLp phi)
  map_add' phi psi := by
    apply W1p.ext <;>
      simp only [map_add] <;> simp
  map_smul' c phi := by
    apply W1p.ext <;>
      simp only [map_smul] <;> simp

@[simp]
theorem W1p.value_ofTestFunctionₗ (phi : 𝓓(Omega, ℝ)) :
    W1p.value (W1p.ofTestFunctionₗ mu Omega p phi) = testFunctionLp p phi :=
  W1p.value_mk _ _ _

/-- The value of an embedded test function agrees almost everywhere on `Ω` with the test
function itself. -/
theorem W1p.value_ofTestFunctionₗ_ae (phi : 𝓓(Omega, ℝ)) :
    W1p.value (W1p.ofTestFunctionₗ mu Omega p phi) =ᵐ[mu.restrict Omega] phi := by
  rw [W1p.value_ofTestFunctionₗ]
  exact testFunctionLp_apply_ae p phi

/-- Pairing a square-integrable function with the value of an embedded test function gives
the integral of their product over the domain. -/
theorem _root_.MeasureTheory.MemLp.inner_toLp_value_ofTestFunctionₗ {f : E → ℝ}
    (hf : MemLp f 2 (mu.restrict Omega)) (phi : 𝓓(Omega, ℝ)) :
    ⟪hf.toLp, W1p.value (W1p.ofTestFunctionₗ mu Omega 2 phi)⟫_ℝ =
      ∫ x in Omega, f x * phi x ∂mu := by
  rw [L2.toLp_inner_of_ae_eq hf (W1p.value_ofTestFunctionₗ_ae phi)]
  simp [mul_comm]

@[simp]
theorem W1p.gradient_ofTestFunctionₗ (phi : 𝓓(Omega, ℝ)) :
    W1p.gradient (W1p.ofTestFunctionₗ mu Omega p phi) = gradientTestFunctionLp p phi :=
  W1p.gradient_mk _ _ _

open scoped Gradient in
/-- Pairing a field with the gradient of an embedded test function over `Ω` is pairing it with the
classical gradient of the test function. -/
theorem W1p.setIntegral_inner_gradient_ofTestFunctionₗ (g : E → E) (phi : 𝓓(Omega, ℝ)) :
    ∫ x in Omega, ⟪g x, W1p.gradient (W1p.ofTestFunctionₗ mu Omega p phi) x⟫_ℝ ∂mu =
      ∫ x in Omega, ⟪g x, ∇ (phi : E → ℝ) x⟫_ℝ ∂mu := by
  refine integral_congr_ae ?_
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) p phi] with x hx
  rw [W1p.gradient_ofTestFunctionₗ, hx]

/-- On the whole space, the value of an embedded test function agrees `μ`-almost everywhere with
the test function itself. -/
theorem W1p.value_ofTestFunctionₗ_top_ae (phi : 𝓓((⊤ : Opens E), ℝ)) :
    W1p.value (W1p.ofTestFunctionₗ mu ⊤ p phi) =ᵐ[mu] phi := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := ⊤) (p := p) phi

/-- On the whole space, the gradient of an embedded test function agrees `μ`-almost everywhere
with the gradient of the test function itself. -/
theorem W1p.gradient_ofTestFunctionₗ_top_ae (phi : 𝓓((⊤ : Opens E), ℝ)) :
    W1p.gradient (W1p.ofTestFunctionₗ mu ⊤ p phi) =ᵐ[mu] _root_.gradient (phi : E → ℝ) := by
  rw [W1p.gradient_ofTestFunctionₗ]
  have h := gradientTestFunctionLp_apply_ae (mu := mu) (Omega := ⊤) p phi
  simp only [Opens.coe_top, Measure.restrict_univ] at h
  exact h

/-- On the whole space, the squared `L²` norm of the value of an embedded test function is
`∫ φ²`. -/
theorem W1p.norm_value_ofTestFunctionₗ_top_sq (phi : 𝓓((⊤ : Opens E), ℝ)) :
    ‖W1p.value (W1p.ofTestFunctionₗ mu ⊤ 2 phi)‖ ^ 2 = ∫ x, phi x ^ 2 ∂mu := by
  rw [← W1p.integral_value_sq_eq_norm_value_sq]
  simp only [Opens.coe_top, Measure.restrict_univ]
  exact integral_congr_ae ((W1p.value_ofTestFunctionₗ_top_ae (p := 2) phi).mono fun x hx ↦ by
    simp only [hx])

/-- On the whole space, the squared `L²` norm of the gradient of an embedded test function is
`∫ ‖Dφ‖²`. -/
theorem W1p.norm_gradient_ofTestFunctionₗ_top_sq (phi : 𝓓((⊤ : Opens E), ℝ)) :
    ‖W1p.gradient (W1p.ofTestFunctionₗ mu ⊤ 2 phi)‖ ^ 2 = ∫ x, ‖fderiv ℝ phi x‖ ^ 2 ∂mu := by
  rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  simp only [Opens.coe_top, Measure.restrict_univ]
  exact integral_congr_ae ((W1p.gradient_ofTestFunctionₗ_top_ae (p := 2) phi).mono fun x hx ↦ by
    simp only [hx, norm_gradient_eq_norm_fderiv])

open scoped Gradient in
/-- On the whole space, the squared `W^{1,2}` norm of a finite family of embedded test functions,
with the sup norm on the family, is at most the integral of the sum of their squares plus the sum
of their squared gradients. -/
theorem W1p.norm_sq_ofTestFunctionₗ_top_le {ι : Type*} [Fintype ι]
    (phi : ι → 𝓓((⊤ : Opens E), ℝ)) :
    ‖fun i ↦ W1p.ofTestFunctionₗ mu ⊤ 2 (phi i)‖ ^ 2 ≤
      ∫ x, (∑ i, phi i x ^ 2 + ∑ i, ‖∇ (phi i : E → ℝ) x‖ ^ 2) ∂mu := by
  have hphi (i : ι) : Integrable (fun x ↦ phi i x ^ 2) mu := by
    simpa using (phi i).continuous.integrable_norm_sq_of_hasCompactSupport (μ := mu)
      (phi i).hasCompactSupport
  have hgrad (i : ι) : Integrable (fun x ↦ ‖∇ (phi i : E → ℝ) x‖ ^ 2) mu :=
    (continuous_gradient_testFunction (phi i)).integrable_norm_sq_of_hasCompactSupport
      (phi i).hasCompactSupport.gradient
  have hnorm (i : ι) : ‖W1p.ofTestFunctionₗ mu ⊤ 2 (phi i)‖ ^ 2 =
      (∫ x, phi i x ^ 2 ∂mu) + ∫ x, ‖∇ (phi i : E → ℝ) x‖ ^ 2 ∂mu := by
    simp only [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      W1p.norm_value_ofTestFunctionₗ_top_sq, W1p.norm_gradient_ofTestFunctionₗ_top_sq,
      norm_gradient_eq_norm_fderiv]
  refine (Pi.norm_pow_le_sum_norm_pow _ two_ne_zero).trans (le_of_eq ?_)
  simp_rw [hnorm, Finset.sum_add_distrib]
  rw [← integral_finsetSum _ fun i _ ↦ hphi i, ← integral_finsetSum _ fun i _ ↦ hgrad i,
    ← integral_add (integrable_finsetSum _ fun i _ ↦ hphi i)
      (integrable_finsetSum _ fun i _ ↦ hgrad i)]

/-- The embedding of the test functions is **injective**: two test functions with the same jet
agree almost everywhere on `Ω`, hence everywhere, being continuous, supported in `Ω`, and measured
by a Haar measure, which is positive on nonempty open sets. So `W^{1,p}(Ω)` really does contain a
copy of `C_c^∞(Ω)`, not just a quotient of it. -/
theorem W1p.ofTestFunctionₗ_injective :
    Function.Injective (W1p.ofTestFunctionₗ mu Omega p) := by
  intro phi psi h
  apply testFunctionLp_injective (nu := mu) (U := Omega) p
  simpa using congrArg W1p.value h

/-- **Normalising a separated sequence into the unit ball.** If test functions `v k` have
`W^{1,p}` norm at most `C` and are pairwise at least `δ > 0` apart in `L^q(Ω)`, then rescaling
them by `(C + 1)⁻¹` gives test functions in the closed unit ball of `W^{1,p}(Ω)` that are pairwise
a fixed positive distance apart in `L^q(Ω)`. This is the form in which a separated sequence
contradicts the compactness of a map `W^{1,p}(Ω) → L^q(Ω)`. -/
theorem W1p.exists_seq_norm_ofTestFunctionₗ_le_and_le_norm_testFunctionLp_sub_of_norm_le
    {q : ENNReal} {v : ℕ → 𝓓(Omega, ℝ)} {C δ : ℝ}
    (hv : ∀ k, ‖W1p.ofTestFunctionₗ mu Omega p (v k)‖ ≤ C) (hδ : 0 < δ)
    (hsep : ∀ i j, i ≠ j →
      δ ≤ ‖testFunctionLp (mu := mu) q (v i) - testFunctionLp (mu := mu) q (v j)‖) :
    ∃ (u : ℕ → 𝓓(Omega, ℝ)) (δ' : ℝ), 0 < δ' ∧
      (∀ j, ‖W1p.ofTestFunctionₗ mu Omega p (u j)‖ ≤ 1) ∧
      ∀ i j, i ≠ j →
        δ' ≤ ‖testFunctionLp (mu := mu) q (u i) - testFunctionLp (mu := mu) q (u j)‖ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hv 0)
  have hκ : 0 < (C + 1)⁻¹ := by positivity
  refine ⟨fun k => (C + 1)⁻¹ • v k, (C + 1)⁻¹ * δ, mul_pos hκ hδ, fun j => ?_, fun i j hij => ?_⟩
  · rw [map_smul, norm_smul, Real.norm_of_nonneg hκ.le, inv_mul_le_iff₀ (by positivity)]
    linarith [hv j]
  · -- The `L^q` norm is homogeneous for every `q`, without `1 ≤ q`.
    rw [testFunctionLp_smul, testFunctionLp_smul, ← smul_sub, Lp.norm_def,
      eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm,
      Real.norm_of_nonneg hκ.le, ← Lp.norm_def]
    exact mul_le_mul_of_nonneg_left (hsep i j hij) hκ.le

/-! ### The space `W^{1,p}_0(Ω)` -/

/-- **The closed subspace `W^{1,p}_0(Ω)` of `W^{1,p}(Ω)`**: the closure of the test functions
`C_c^∞(Ω)`, the Sobolev formulation of the homogeneous Dirichlet boundary condition. No
regularity, and no boundedness, of `Ω` is assumed. -/
def w1p0Submodule (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ENNReal)
    [Fact (1 ≤ p)] : ClosedSubmodule ℝ (W1p mu Omega p) :=
  (LinearMap.range (W1p.ofTestFunctionₗ mu Omega p)).closure

/-- `W^{1,p}_0(Ω)` is the closure of the set of test-function jets. -/
theorem coe_w1p0Submodule :
    (w1p0Submodule mu Omega p : Set (W1p mu Omega p)) =
      closure (Set.range (W1p.ofTestFunctionₗ mu Omega p)) := by
  rw [w1p0Submodule, Submodule.coe_closure, LinearMap.coe_range]

/-- A test function, viewed in `W^{1,p}(Ω)`, lies in `W^{1,p}_0(Ω)`. -/
theorem W1p.ofTestFunctionₗ_mem_w1p0Submodule (phi : 𝓓(Omega, ℝ)) :
    W1p.ofTestFunctionₗ mu Omega p phi ∈ w1p0Submodule mu Omega p :=
  Submodule.mem_closure_iff.2 (Submodule.le_topologicalClosure _ ⟨phi, rfl⟩)

/-- **Minimality of the closure**: a closed set containing every test-function jet contains all
of `W^{1,p}_0(Ω)`. -/
theorem w1p0Submodule_subset_of_isClosed {s : Set (W1p mu Omega p)} (hs : IsClosed s)
    (h : ∀ phi, W1p.ofTestFunctionₗ mu Omega p phi ∈ s) :
    (w1p0Submodule mu Omega p : Set (W1p mu Omega p)) ⊆ s := by
  rw [coe_w1p0Submodule]
  exact closure_minimal (by rintro _ ⟨phi, rfl⟩; exact h phi) hs

/-- **Integration by parts in `W^{1,p} × W^{1,q}_0`.** For `f ∈ W^{1,p}(Ω)` and `g ∈ W^{1,q}_0(Ω)`
with Hölder conjugate exponents and a direction `v`, `∫_Ω ⟪∇f, v⟫ g = -∫_Ω f ⟪∇g, v⟫`. The open set
`Ω` may be unbounded and its frontier arbitrary. -/
theorem W1p.setIntegral_inner_gradient_mul_value_eq_neg {q : ENNReal} [Fact (1 ≤ q)]
    [p.HolderConjugate q] (f : W1p mu Omega p) {g : W1p mu Omega q}
    (hg : g ∈ w1p0Submodule mu Omega q) (v : E) :
    ∫ x in Omega, ⟪W1p.gradient f x, v⟫_ℝ * W1p.value g x ∂mu =
      -∫ x in Omega, W1p.value f x * ⟪W1p.gradient g x, v⟫_ℝ ∂mu := by
  -- Both sides are continuous linear functionals of `g ∈ W^{1,q}(Ω)`.
  let A : W1p mu Omega q →L[ℝ] ℝ :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (mu.restrict Omega) p q
      (W1p.directionalGradientL v f)).comp W1p.value
  let B : W1p mu Omega q →L[ℝ] ℝ :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (mu.restrict Omega) p q
      (W1p.value f)).comp (W1p.directionalGradientL v)
  have hA (h : W1p mu Omega q) : A h =
      ∫ x in Omega, ⟪W1p.gradient f x, v⟫_ℝ * W1p.value h x ∂mu := by
    simp only [A, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [W1p.coeFn_directionalGradientL v f] with x hx
    rw [ContinuousLinearMap.mul_apply', hx, real_inner_comm]
  have hB (h : W1p mu Omega q) : B h =
      ∫ x in Omega, W1p.value f x * ⟪W1p.gradient h x, v⟫_ℝ ∂mu := by
    simp only [B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [W1p.coeFn_directionalGradientL v h] with x hx
    rw [ContinuousLinearMap.mul_apply', hx, real_inner_comm]
  -- They agree on test functions, by the definition of the weak gradient of `f`.
  have htest (φ : 𝓓(Omega, ℝ)) :
      A (W1p.ofTestFunctionₗ mu Omega q φ) = -B (W1p.ofTestFunctionₗ mu Omega q φ) := by
    have hvalue := W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := q) φ
    have hgradient := gradientTestFunctionLp_apply_ae (mu := mu) q φ
    rw [← W1p.gradient_ofTestFunctionₗ] at hgradient
    have hAφ : A (W1p.ofTestFunctionₗ mu Omega q φ) =
        ∫ x in Omega, φ x • innerSL ℝ (W1p.gradient f x) v ∂mu := by
      rw [hA]
      refine integral_congr_ae ?_
      filter_upwards [hvalue] with x hx
      rw [hx, smul_eq_mul, mul_comm, innerSL_apply_apply]
    have hBφ : B (W1p.ofTestFunctionₗ mu Omega q φ) =
        ∫ x in Omega, lineDeriv ℝ φ x v • W1p.value f x ∂mu := by
      rw [hB]
      refine integral_congr_ae ?_
      filter_upwards [hgradient] with x hx
      rw [hx, TestFunction.lineDeriv_eq_fderiv _ le_top, smul_eq_mul, mul_comm, inner_gradient_left]
    have h := ((W1p.hasWeakFDerivOn f).hasWeakLineDerivOn v)
      |>.integral_lineDeriv_smul_eq_neg_integral_smul φ
    rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
      ← setIntegral_smul_eq_integral_smul] at h
    rw [hAφ, hBφ, h, neg_neg]
  -- Hence they agree on the closure `W^{1,q}_0(Ω)` of the test functions.
  have key : A g = -B g :=
    w1p0Submodule_subset_of_isClosed (isClosed_eq A.continuous B.continuous.neg) htest hg
  rwa [hA, hB] at key

section Frontier

variable {q : ENNReal} [Fact (1 ≤ q)] {sigma : Measure E}

omit [FiniteDimensional ℝ E] in
/-- **A function continuous up to the boundary and vanishing on it has zero trace.** Let
`T : W^{1,p}(Ω) → L^q(σ)`, for a measure `σ` carried by `frontier Ω`, send every function
continuous up to the boundary to its restriction. If `u ∈ W^{1,p}(Ω)` agrees almost everywhere on
`Ω` with a function `f` continuous on `closure Ω` that vanishes on `frontier Ω`, then `T u = 0`. -/
theorem W1p.apply_eq_zero_of_ae_mem_frontier (hsigma : ∀ᵐ x ∂sigma, x ∈ frontier (Omega : Set E))
    {T : W1p mu Omega p →L[ℝ] Lp ℝ q sigma}
    (hT : ∀ (u : W1p mu Omega p) (f : E → ℝ), ContinuousOn f (closure (Omega : Set E)) →
      W1p.value u =ᵐ[mu.restrict (Omega : Set E)] f → T u =ᵐ[sigma] f)
    {u : W1p mu Omega p} {f : E → ℝ} (hf : ContinuousOn f (closure (Omega : Set E)))
    (hu : W1p.value u =ᵐ[mu.restrict (Omega : Set E)] f)
    (hf0 : ∀ x ∈ frontier (Omega : Set E), f x = 0) :
    T u = 0 := by
  refine Lp.ext ((hT u f hf hu).trans ?_)
  filter_upwards [hsigma, (Lp.coeFn_zero ℝ q sigma).symm] with x hxF hx0
  rw [← hx0]
  exact hf0 x hxF

/-- **Functions in `W^{1,p}_0(Ω)` have zero trace.** A bounded linear operator
`T : W^{1,p}(Ω) → L^q(σ)`, for a measure `σ` carried by `frontier Ω`, that sends every function
continuous up to the boundary to its restriction vanishes on the closure `W^{1,p}_0(Ω)` of the
test functions. -/
theorem W1p.w1p0Submodule_le_ker_of_ae_mem_frontier
    (hsigma : ∀ᵐ x ∂sigma, x ∈ frontier (Omega : Set E)) {T : W1p mu Omega p →L[ℝ] Lp ℝ q sigma}
    (hT : ∀ (u : W1p mu Omega p) (f : E → ℝ), ContinuousOn f (closure (Omega : Set E)) →
      W1p.value u =ᵐ[mu.restrict (Omega : Set E)] f → T u =ᵐ[sigma] f) :
    (w1p0Submodule mu Omega p : Submodule ℝ (W1p mu Omega p)) ≤ LinearMap.ker T.toLinearMap := by
  -- The kernel is closed, so it suffices to treat test functions supported in `Ω`.
  intro u hu
  refine w1p0Submodule_subset_of_isClosed T.isClosed_ker (fun phi ↦ ?_) hu
  rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  -- A test function supported in the open set `Ω` vanishes on its frontier.
  exact W1p.apply_eq_zero_of_ae_mem_frontier hsigma hT phi.continuous.continuousOn
    (W1p.value_ofTestFunctionₗ_ae phi) fun x hxF ↦ image_eq_zero_of_notMem_tsupport fun hxs ↦
      (Omega.isOpen.frontier_eq ▸ hxF).2 (phi.tsupport_subset hxs)

end Frontier

open Filter Topology in
/-- **Sequential characterization of `W^{1,p}_0(Ω)`**: an element of `W^{1,p}(Ω)` lies in
`W^{1,p}_0(Ω)` exactly when it is the graph-norm limit of a sequence of test-function jets. -/
theorem mem_w1p0Submodule_iff_exists_seq_tendsto {u : W1p mu Omega p} :
    u ∈ w1p0Submodule mu Omega p ↔
      ∃ phi : ℕ → 𝓓(Omega, ℝ),
        Tendsto (fun k => W1p.ofTestFunctionₗ mu Omega p (phi k)) atTop (𝓝 u) := by
  rw [← SetLike.mem_coe, coe_w1p0Submodule, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨w, hw, hlim⟩
    choose phi hphi using hw
    exact ⟨phi, by simpa only [hphi] using hlim⟩
  · rintro ⟨phi, hphi⟩
    exact ⟨_, fun k => ⟨phi k, rfl⟩, hphi⟩

/-- **The Sobolev space `W^{1,p}_0(Ω)`**, the closure of `C_c^∞(Ω)` in `W^{1,p}(Ω)`. -/
abbrev W1p0 (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ENNReal)
    [Fact (1 ≤ p)] := (w1p0Submodule mu Omega p).toSubmodule

/-- Shortcut instance for the norm `W^{1,p}_0(Ω)` inherits through the two nested Sobolev
subspaces; instance search does not find it on its own. -/
noncomputable instance instSeminormedAddCommGroupW1p0 :
    SeminormedAddCommGroup (W1p0 mu Omega p) := inferInstance

/-- Shortcut instance for the scalar action `W^{1,p}_0(Ω)` inherits through the two nested
Sobolev subspaces. -/
noncomputable instance instNormedSpaceW1p0 : NormedSpace ℝ (W1p0 mu Omega p) := inferInstance

/-- The zero-boundary Sobolev space contains the zero function. -/
instance W1p0.instNonempty : Nonempty (w1p0Submodule mu Omega p) := ⟨0⟩

/-- **The canonical value map of `W^{1,p}_0(Ω)`**, the value component of the Sobolev jet read
off a zero-boundary function, as a continuous linear map into `Lᵖ(Ω)`. -/
def W1p0.valueL : W1p0 mu Omega p →L[ℝ] Lp ℝ p (mu.restrict Omega) :=
  W1p.value.comp (w1p0Submodule mu Omega p).toSubmodule.subtypeL

@[simp]
theorem W1p0.valueL_apply (u : W1p0 mu Omega p) :
    W1p0.valueL u = W1p.value (u : W1p mu Omega p) :=
  by simp [W1p0.valueL]

section Divergence

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)}

/-- Divergence restricted to Sobolev fields with zero boundary values. -/
def W1p0.divergenceL : (ι → W1p0 μ Ω p) →L[ℝ] Lp ℝ p (μ.restrict Ω) :=
  W1p.divergenceL ∘L ContinuousLinearMap.piMap (fun _ : ι ↦ (W1p0 μ Ω p).subtypeL)

-- Keep the restricted operator visible to the simp rules for extension and integration.
/-- The divergence of a zero-boundary field is that of its underlying Sobolev field. -/
theorem W1p0.divergenceL_apply (v : ι → W1p0 μ Ω p) :
    W1p0.divergenceL v = W1p.divergenceL (fun i ↦ (v i : W1p μ Ω p)) := (rfl)

end Divergence

/-- The `Lᵖ` norm of the value of a function in `W^{1,p}_0(Ω)` is at most its Sobolev norm. -/
theorem W1p0.norm_valueL_apply_le (u : W1p0 mu Omega p) : ‖W1p0.valueL u‖ ≤ ‖u‖ := by
  rw [W1p0.valueL_apply]
  exact W1p.norm_value_le (u : W1p mu Omega p)

/-- The value map of `W^{1,p}_0(Ω)` has operator norm at most one. -/
theorem W1p0.norm_valueL_le_one : ‖(W1p0.valueL : W1p0 mu Omega p →L[ℝ] _)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa using W1p0.norm_valueL_apply_le u

/-- The value map of `W^{1,p}_0(Ω)` is that of `W^{1,p}(Ω)` restricted to the subspace. -/
theorem W1p0.valueL_eq_comp :
    W1p0.valueL (mu := mu) (Omega := Omega) (p := p) =
      W1p.value.comp (w1p0Submodule mu Omega p).toSubmodule.subtypeL := by
  ext1 u
  simp

/-- The value map of `W^{1,p}_0(Ω)` is injective: an element is determined by its value. -/
theorem W1p0.valueL_injective :
    Function.Injective (W1p0.valueL (mu := mu) (Omega := Omega) (p := p)) :=
  fun _ _ h ↦ Subtype.ext (W1p.ext_value (by simpa only [W1p0.valueL_apply] using h))

/-- The values of an almost everywhere strongly measurable family in `W^{1,p}_0(Ω)` form an almost
everywhere strongly measurable family in `Lᵖ(Ω)`. -/
theorem W1p0.aestronglyMeasurable_value {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {u : α → W1p0 mu Omega p} (hu : AEStronglyMeasurable u ν) :
    AEStronglyMeasurable (fun t => W1p.value (u t : W1p mu Omega p)) ν := by
  simpa only [W1p0.valueL_apply] using W1p0.valueL.continuous.comp_aestronglyMeasurable hu

/-- The gradients of an almost everywhere strongly measurable family in `W^{1,p}_0(Ω)` form an
almost everywhere strongly measurable family in `Lᵖ(Ω)`. -/
theorem W1p0.aestronglyMeasurable_gradient {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {u : α → W1p0 mu Omega p} (hu : AEStronglyMeasurable u ν) :
    AEStronglyMeasurable (fun t => W1p.gradient (u t : W1p mu Omega p)) ν := by
  simpa only [Function.comp_apply] using
    (W1p.gradient.continuous.comp continuous_subtypeVal).comp_aestronglyMeasurable hu

/-- The value map `W^{1,2}_0(Ω) → L²(Ω)` has dense range.  Indeed, its range contains
all test functions, and an `L²` function orthogonal to every test function vanishes almost
everywhere by the fundamental lemma of the calculus of variations. -/
theorem W1p0.denseRange_valueL_two :
    DenseRange (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)) := by
  have hcoe : (LinearMap.range (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2) :
      W1p0 mu Omega 2 →ₗ[ℝ] Lp ℝ 2 (mu.restrict Omega)) :
        Set (Lp ℝ 2 (mu.restrict Omega))) =
      Set.range (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)) := by
    rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  have hdense : Dense ((LinearMap.range (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2) :
      W1p0 mu Omega 2 →ₗ[ℝ] Lp ℝ 2 (mu.restrict Omega)) :
        Set (Lp ℝ 2 (mu.restrict Omega)))) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top,
      Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro f hf
    apply Lp.ext
    have hzero : ∀ᵐ x ∂mu.restrict Omega, f x = 0 := by
      rw [ae_restrict_iff' Omega.isOpen.measurableSet]
      refine Omega.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (Lp.locallyIntegrableOn f (by simp)) fun g hg hgc hgs => ?_
      let phi : 𝓓(Omega, ℝ) := ⟨g, hg, hgc, hgs⟩
      let u : W1p0 mu Omega 2 :=
        ⟨W1p.ofTestFunctionₗ mu Omega 2 phi, W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
      have hinner : ⟪W1p0.valueL u, f⟫_ℝ = 0 := hf _ ⟨u, rfl⟩
      rw [W1p0.valueL_apply, W1p.value_ofTestFunctionₗ, real_inner_comm] at hinner
      exact (Lp.inner_testFunctionLp f phi).symm.trans hinner
    exact Filter.EventuallyEq.trans hzero
      (Lp.coeFn_zero ℝ 2 (mu.restrict Omega)).symm
  rw [hcoe] at hdense
  exact hdense

/-- A nonempty open set contains a zero-boundary Sobolev function with nonzero `Lᵖ` value. -/
theorem W1p0.exists_value_ne_zero (hOmega : (Omega : Set E).Nonempty) :
    ∃ w : W1p0 mu Omega p, W1p.value (w : W1p mu Omega p) ≠ 0 := by
  obtain ⟨x, hx⟩ := hOmega
  obtain ⟨g, hgs, hgc, hg, _, hgx⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Omega.isOpen.mem_nhds hx)
  let phi : 𝓓(Omega, ℝ) := ⟨g, hg, hgc, hgs⟩
  let w : W1p0 mu Omega p :=
    ⟨W1p.ofTestFunctionₗ mu Omega p phi, W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
  refine ⟨w, ?_⟩
  rw [W1p.value_ofTestFunctionₗ]
  intro hzero
  have hzeroTest : testFunctionLp (mu := mu) (Omega := Omega) p (0 : 𝓓(Omega, ℝ)) = 0 := by
    apply Lp.ext
    exact Filter.EventuallyEq.trans
      (testFunctionLp_apply_ae (mu := mu) p (0 : 𝓓(Omega, ℝ)))
      (Lp.coeFn_zero ℝ p (mu.restrict Omega)).symm
  have hphi : phi = 0 := testFunctionLp_injective p (hzero.trans hzeroTest.symm)
  have : g x = 0 := by
    have := congrArg (fun q : 𝓓(Omega, ℝ) => q x) hphi
    simpa [phi] using this
  linarith

/-- On a nonempty open set the value map `W^{1,p}_0(Ω) → Lᵖ(Ω)` is nonzero: it does not kill the
test function of `TauCeti.W1p0.exists_value_ne_zero`. -/
theorem W1p0.valueL_ne_zero (hOmega : (Omega : Set E).Nonempty) :
    (W1p0.valueL (mu := mu) (Omega := Omega) (p := p)) ≠ 0 := by
  obtain ⟨w, hw⟩ := W1p0.exists_value_ne_zero (mu := mu) (Omega := Omega) (p := p) hOmega
  exact fun hzero => hw (by rw [← W1p0.valueL_apply, hzero, zero_apply])

/-- `W^{1,p}_0(Ω)` is complete: it is a closed subspace of the complete space `W^{1,p}(Ω)`. -/
instance : CompleteSpace (W1p0 mu Omega p) :=
  (w1p0Submodule mu Omega p).isClosed.completeSpace_coe

/-! ### Lowering the exponent on a set of finite measure

On a set of finite measure, `W^{1,q}(Ω) ⊆ W^{1,p}(Ω)` for `p ≤ q` (`TauCeti.W1p.ofExponentLEL`), and
this inclusion respects the homogeneous Dirichlet condition: a test function's jet in `W^{1,q}(Ω)`
is sent to its jet in `W^{1,p}(Ω)`, and `W^{1,p}_0(Ω)` is closed, so the closure of the test
functions in the stronger norm lands in their closure in the weaker one. -/

section Exponent

variable {q : ENNReal} [Fact (1 ≤ q)] [IsFiniteMeasure (mu.restrict (Omega : Set E))]

/-- Lowering the exponent sends the jet of a test function in `W^{1,q}(Ω)` to its jet in
`W^{1,p}(Ω)`. -/
@[simp]
theorem W1p.ofExponentLE_ofTestFunctionₗ (hpq : p ≤ q) (phi : 𝓓(Omega, ℝ)) :
    W1p.ofExponentLE hpq (W1p.ofTestFunctionₗ mu Omega q phi) =
      W1p.ofTestFunctionₗ mu Omega p phi := by
  refine W1p.ext (Lp.ext ?_) (Lp.ext ?_)
  · rw [W1p.coeFn_value_ofExponentLE]
    exact (W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := q) phi).trans
      (W1p.value_ofTestFunctionₗ_ae phi).symm
  · rw [W1p.coeFn_gradient_ofExponentLE, W1p.gradient_ofTestFunctionₗ,
      W1p.gradient_ofTestFunctionₗ]
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) q phi,
      gradientTestFunctionLp_apply_ae (mu := mu) p phi] with x hq hp
    rw [hq, hp]

/-- On a set of finite measure, lowering the exponent maps `W^{1,q}_0(Ω)` into `W^{1,p}_0(Ω)`. -/
theorem W1p.ofExponentLE_mem_w1p0Submodule (hpq : p ≤ q) {u : W1p mu Omega q}
    (hu : u ∈ w1p0Submodule mu Omega q) :
    W1p.ofExponentLE hpq u ∈ w1p0Submodule mu Omega p := by
  have hclosed : IsClosed {v : W1p mu Omega q |
      W1p.ofExponentLEL hpq v ∈ w1p0Submodule mu Omega p} :=
    (w1p0Submodule mu Omega p).isClosed.preimage (W1p.ofExponentLEL hpq).continuous
  have h := w1p0Submodule_subset_of_isClosed hclosed (fun phi => by
    simpa only [Set.mem_ofPred_eq, W1p.ofExponentLEL_apply, W1p.ofExponentLE_ofTestFunctionₗ]
      using W1p.ofTestFunctionₗ_mem_w1p0Submodule phi) hu
  rwa [Set.mem_ofPred_eq, W1p.ofExponentLEL_apply] at h

/-- **The inclusion `W^{1,q}_0(Ω) → W^{1,p}_0(Ω)`** for `p ≤ q` on a set of finite measure: the
restriction of `TauCeti.W1p.ofExponentLEL` to the zero-boundary spaces. -/
def W1p0.ofExponentLEL (hpq : p ≤ q) : W1p0 mu Omega q →L[ℝ] W1p0 mu Omega p :=
  ContinuousLinearMap.codRestrict
    ((W1p.ofExponentLEL hpq).comp (w1p0Submodule mu Omega q).toSubmodule.subtypeL)
    (w1p0Submodule mu Omega p).toSubmodule
    fun u => by
      rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, W1p.ofExponentLEL_apply]
      exact W1p.ofExponentLE_mem_w1p0Submodule hpq u.property

/-- The underlying `W^{1,p}(Ω)` function of the inclusion is the exponent-lowered function. -/
@[simp]
theorem W1p0.coe_ofExponentLEL (hpq : p ≤ q) (u : W1p0 mu Omega q) :
    (W1p0.ofExponentLEL hpq u : W1p mu Omega p) = W1p.ofExponentLE hpq (u : W1p mu Omega q) := by
  rw [W1p0.ofExponentLEL, ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, W1p.ofExponentLEL_apply]

end Exponent

/-! ### Shortcut instances for the Hilbert space `W^{1,2}_0(Ω)`

The instances below are `local`, so they take part in instance search only in a file that
registers them with `attribute [local instance]`. -/

/-- Shortcut instance for the normed group structure of `W^{1,p}_0(Ω)`, the separated form of
`instSeminormedAddCommGroupW1p0`. Instance search finds this structure when the measure and the
open set are known, but it can time out while they are still metavariables, as happens when an
argument of an abstract Hilbert space lemma is elaborated. -/
noncomputable local instance W1p0.instNormedAddCommGroup :
    NormedAddCommGroup (W1p0 mu Omega p) := inferInstance

/-- Shortcut instance for the Hilbert space structure of `W^{1,2}_0(Ω)`, inherited from the `L²`
jet space through the two nested closed subspaces. A file that applies abstract Hilbert space
results to `W^{1,2}_0(Ω)` registers it together with `W1p0.instNormedAddCommGroup`. -/
noncomputable local instance W1p0.instInnerProductSpace :
    InnerProductSpace ℝ (W1p0 mu Omega 2) := inferInstance

/-- Shortcut for the canonical normed group structure on the Sobolev dual. Register this
locally when operator-norm synthesis would otherwise expand the nested Sobolev subtypes. -/
noncomputable local instance W1p0.instStrongDualNormedAddCommGroup :
    NormedAddCommGroup (StrongDual ℝ (W1p0 mu Omega p)) := inferInstance

/-- Shortcut for the canonical real normed space structure on the Sobolev dual. Use together
with `W1p0.instStrongDualNormedAddCommGroup` in files applying operator-norm lemmas. -/
noncomputable local instance W1p0.instStrongDualNormedSpace :
    NormedSpace ℝ (StrongDual ℝ (W1p0 mu Omega p)) := inferInstance

end TauCeti
