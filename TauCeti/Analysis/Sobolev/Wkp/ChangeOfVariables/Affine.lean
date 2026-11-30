/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedGradient.Pullback
public import TauCeti.Analysis.Sobolev.WeakDeriv.Affine
public import TauCeti.Analysis.Sobolev.Wkp.Exponent
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
public import TauCeti.Analysis.Sobolev.Wkp.Zero
public import TauCeti.LinearAlgebra.AffineSpace.AffineEquiv
public import TauCeti.MeasureTheory.Function.Lp.Dilation
-- Private: submodule restriction of continuous linear equivalences and restricted Haar
-- quasi-measure-preservation are used only inside proofs and `Wkp0.compAffineEquiv`.
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Affine transport in `W^{k,p}`

Let `B : E ≃L[ℝ] E'` be a continuous linear equivalence between finite-dimensional real inner
product spaces carrying additive Haar measures `μ` and `ν`, let `b : E'`, and let `U ⊆ E`,
`W ⊆ E'` be open sets.

Whenever `x ↦ B x + b` maps `U` into `W`, precomposition `u ↦ u (B · + b)` defines
`TauCeti.Wkp.compAffineL : W^{k,p}(W) →L[ℝ] W^{k,p}(U)` at every order `k` and exponent
`1 ≤ p ≤ ∞` (including `p = ∞`). For `u ∈ W^{k,p}(W)`, its value is `u (B · + b)` a.e.; for
`u ∈ W^{k+1,p}(W)`, the order-`k + 1` weak derivative of the pullback is
`(B.iteratedGradientPullback k) (D^{k+1}u (B · + b))` a.e., with zero lower-order mixing. When
`U = (fun x ↦ B x + b) ⁻¹' W`, the inverse map `y ↦ B.symm y - B.symm b` furnishes an isomorphism
`TauCeti.Wkp.compAffineEquiv` preserving and reflecting membership in `W^{k,p}_0`
(`TauCeti.wkp0Submodule`), the `W^{k,p}`-norm closure of `C_c^∞`.

Order-by-order seminorm scaling, Ciarlet geometric bounds, and exact dilation identities for
homotheties are in `TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Affine.Scaling`.

## Main declarations

* `TauCeti.Wkp.compAffineL`, `TauCeti.Wkp.compAffineEquiv`: affine pullback and Banach-space
  isomorphism on `W^{k,p}` for `1 ≤ p ≤ ∞`.
* `TauCeti.Wkp.value_compAffineL_eq`, `TauCeti.Wkp.iteratedGradient_compAffineL_eq`,
  `TauCeti.Wkp.value_compAffineL_ae`, `TauCeti.Wkp.value_compAffineEquiv_ae`,
  `TauCeti.W1p.value_compAffineEquiv_ae`, `TauCeti.W1p.gradient_compAffineEquiv_ae`,
  `TauCeti.Wkp.value_compAffineEquiv_symm_ae_of_ae_eq`,
  `TauCeti.Wkp.iteratedGradient_compAffineL_ae`,
  `TauCeti.Wkp.iteratedGradient_one_compAffineEquiv_ae`,
  `TauCeti.Wkp.iteratedGradient_one_compAffineEquiv_zero_ae`: value and derivative formulas.
* `TauCeti.Wkp.toOrderL_compAffineL`, `TauCeti.Wkp.restrictL_compAffineL`,
  `TauCeti.Wkp.restrictL_compAffineEquiv`, `TauCeti.Wkp.ofExponentLEL_compAffineL`,
  `TauCeti.Wkp.ofExponentLEL_compAffineEquiv`: order truncation, restriction, and
  exponent-lowering compatibility.
* `TauCeti.Wkp.compAffineL_ofTestFunctionₗ`, `TauCeti.Wkp.compAffineEquiv_ofTestFunctionₗ`,
  `TauCeti.Wkp.compAffineEquiv_mem_wkp0Submodule_iff`,
  `TauCeti.Wkp.firstOrder_compAffineEquiv_mem_w1p0Submodule`, `TauCeti.Wkp0.compAffineEquiv`:
  test function transport and `W^{k,p}_0` invariance.

## References

* P. G. Ciarlet, *The Finite Element Method for Elliptic Problems*, SIAM, 2002, §3.1, Thm. 3.1.3.
* S. C. Brenner, L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, §4.3.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace

namespace TauCeti

section GeneralSpaces

variable {E E' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {ν : Measure E'} [ν.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Opens E} {W : Opens E'}

namespace Wkp

/-! ### `Lᵖ` pullbacks along an affine map -/

/-- Contravariant pullback of `Lᵖ` iterated-gradient fields along `x ↦ B x + b`. -/
private def pullbackGradientLp (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : MapsTo (fun x ↦ B x + b) U W) (j : ℕ) :
    Lp (IteratedGradient E' j) p (ν.restrict W) →L[ℝ] Lp (IteratedGradient E j) p (μ.restrict U) :=
  (((B : E →L[ℝ] E').iteratedGradientPullback j).compLpL p (μ.restrict U)).comp
    (Lp.compContinuousLinearEquivAddRestrict ℝ μ ν B b hUW)

private theorem pullbackGradientLp_ae (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : MapsTo (fun x ↦ B x + b) U W) (j : ℕ)
    (f : Lp (IteratedGradient E' j) p (ν.restrict W)) :
    pullbackGradientLp μ B b hUW j f =ᵐ[μ.restrict U]
      fun x ↦ (B : E →L[ℝ] E').iteratedGradientPullback j (f (B x + b)) := by
  filter_upwards [ContinuousLinearMap.coeFn_compLpL ((B : E →L[ℝ] E').iteratedGradientPullback j)
      (Lp.compContinuousLinearEquivAddRestrict ℝ μ ν B b hUW f),
    Lp.coeFn_compContinuousLinearEquivAddRestrict (𝕜 := ℝ) f B b hUW] with x h1 h2
  exact h1.trans (congrArg ((B : E →L[ℝ] E').iteratedGradientPullback j) h2)

/-! ### First-order and arbitrary-order affine pullback -/

private theorem hasWeakFDerivOn_compAffineW1p (μ : Measure E) [μ.IsAddHaarMeasure]
    (B : E ≃L[ℝ] E') (b : E') (hUW : MapsTo (fun x ↦ B x + b) U W) (u : W1p ν W p) :
    HasWeakFDerivOn μ U (Lp.compContinuousLinearEquivAddRestrict ℝ μ ν B b hUW (W1p.value u))
      (fun x ↦ innerSL ℝ (pullbackGradientLp μ B b hUW 0 (W1p.gradient u) x)) := by
  have hweak := (W1p.hasWeakFDerivOn u).comp_continuousLinearEquiv_add_of_isAddHaarMeasure μ B b hUW
  refine (hweak.congr_ae
    (Lp.coeFn_compContinuousLinearEquivAddRestrict (𝕜 := ℝ) (W1p.value u) B b
      hUW).symm).congr_ae_deriv ?_
  filter_upwards [pullbackGradientLp_ae μ B b hUW 0 (W1p.gradient u)] with x hx
  ext w
  rw [hx, ContinuousLinearMap.iteratedGradientPullback_zero, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left]

private def compAffineW1p (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : MapsTo (fun x ↦ B x + b) U W) (u : W1p ν W p) : W1p μ U p :=
  W1p.mk (Lp.compContinuousLinearEquivAddRestrict ℝ μ ν B b hUW (W1p.value u))
    (pullbackGradientLp μ B b hUW 0 (W1p.gradient u)) (hasWeakFDerivOn_compAffineW1p μ B b hUW u)

private theorem gradient_compAffineW1p (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E')
    (b : E') (hUW : MapsTo (fun x ↦ B x + b) U W) (u : Wkp ν W p 1) :
    iteratedGradient 0 (compAffineW1p μ B b hUW u : Wkp μ U p 1) =
      pullbackGradientLp μ B b hUW 0 (iteratedGradient 0 u) := by
  rw [iteratedGradient_zero (mu := μ) (Omega := U) (p := p) (compAffineW1p μ B b hUW u),
    iteratedGradient_zero u]
  exact W1p.gradient_mk _ _ _

/-- Order-`k + 1` affine transport paired with its highest-derivative formula, by recursion on
`k`. -/
private def compAffineSpec (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : MapsTo (fun x ↦ B x + b) U W) :
    (k : ℕ) → {T : Wkp ν W p (k + 1) → Wkp μ U p (k + 1) //
      ∀ u, iteratedGradient k (T u) = pullbackGradientLp μ B b hUW k (iteratedGradient k u)}
  | 0 => ⟨fun u ↦ compAffineW1p μ B b hUW u, gradient_compAffineW1p μ B b hUW⟩
  | k + 1 => ⟨fun u ↦ mk k ((compAffineSpec μ B b hUW k).val (lowerOrder (k + 1) u))
      (pullbackGradientLp μ B b hUW (k + 1) (iteratedGradient (k + 1) u)) (by
        rw [(compAffineSpec μ B b hUW k).property]
        have h :=
          ((hasWeakFDerivOn_iteratedGradient k u).comp_continuousLinearEquiv_add_of_isAddHaarMeasure
            μ B b hUW).clm_comp ((B : E →L[ℝ] E').iteratedGradientPullback k)
        refine (h.congr_ae (pullbackGradientLp_ae μ B b hUW k _).symm).congr_ae_deriv ?_
        filter_upwards [pullbackGradientLp_ae μ B b hUW (k + 1) (iteratedGradient (k + 1) u)]
          with x hx
        rw [hx, ContinuousLinearMap.iteratedGradientPullback_succ_apply]),
      fun _ ↦ iteratedGradient_mk _ _ _ _⟩

private theorem lowerOrder_compAffineSpec (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E')
    (b : E') (hUW : MapsTo (fun x ↦ B x + b) U W) (k : ℕ) (u : Wkp ν W p (k + 2)) :
    lowerOrder (k + 1) ((compAffineSpec μ B b hUW (k + 1)).val u) =
      (compAffineSpec μ B b hUW k).val (lowerOrder (k + 1) u) :=
  lowerOrder_mk _ _ _ _

private theorem value_compAffineSpec (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : MapsTo (fun x ↦ B x + b) U W) :
    ∀ (k : ℕ) (u : Wkp ν W p (k + 1)),
      value (k + 1) ((compAffineSpec μ B b hUW k).val u) =
        Lp.compContinuousLinearEquivAddRestrict ℝ μ ν B b hUW (value (k + 1) u)
  | 0, u => (value_one (mu := μ) (Omega := U) (p := p) (compAffineW1p μ B b hUW u)).trans <| by
      rw [value_one u]; exact W1p.value_mk _ _ _
  | k + 1, u => by
      rw [value_succ (k + 1), lowerOrder_compAffineSpec, value_compAffineSpec μ B b hUW k,
        value_succ (k + 1) u]

private def compAffineBound (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : MapsTo (fun x ↦ B x + b) U W) : ℕ → ℝ
  | 0 => ‖Lp.compContinuousLinearEquivAddRestrict (G := ℝ) (p := p) ℝ μ ν B b hUW‖ +
      ‖pullbackGradientLp (ν := ν) (p := p) μ B b hUW 0‖
  | k + 1 => compAffineBound μ B b hUW k +
      ‖pullbackGradientLp (ν := ν) (p := p) μ B b hUW (k + 1)‖

private theorem compAffineBound_nonneg (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E')
    (b : E') (hUW : MapsTo (fun x ↦ B x + b) U W) :
    ∀ k : ℕ, 0 ≤ compAffineBound (ν := ν) (p := p) μ B b hUW k
  | 0 => add_nonneg (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)
  | k + 1 => add_nonneg (compAffineBound_nonneg μ B b hUW k) (ContinuousLinearMap.opNorm_nonneg _)

private theorem norm_compAffineSpec_le (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E')
    (b : E') (hUW : MapsTo (fun x ↦ B x + b) U W) :
    ∀ (k : ℕ) (u : Wkp ν W p (k + 1)),
      ‖(compAffineSpec μ B b hUW k).val u‖ ≤ compAffineBound (ν := ν) (p := p) μ B b hUW k * ‖u‖
  | 0, u => by
      refine (norm_le_norm_lowerOrder_add_norm_iteratedGradient 0 _).trans ?_
      have hlow : lowerOrder 0 ((compAffineSpec μ B b hUW 0).val u) =
          Lp.compContinuousLinearEquivAddRestrict ℝ μ ν B b hUW (value 1 u) :=
        (value_zero _).symm.trans ((value_succ 0 _).symm.trans (value_compAffineSpec μ B b hUW 0 u))
      rw [hlow, (compAffineSpec μ B b hUW 0).property, compAffineBound, add_mul]
      exact add_le_add
        (((Lp.compContinuousLinearEquivAddRestrict ℝ μ ν B b hUW).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (norm_value_le 1 u) (norm_nonneg _)))
        (((pullbackGradientLp μ B b hUW 0).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (norm_iteratedGradient_le 0 u) (norm_nonneg _)))
  | k + 1, u => by
      refine (norm_le_norm_lowerOrder_add_norm_iteratedGradient (k + 1) _).trans ?_
      rw [lowerOrder_compAffineSpec, (compAffineSpec μ B b hUW (k + 1)).property,
        compAffineBound, add_mul]
      exact add_le_add
        ((norm_compAffineSpec_le μ B b hUW k _).trans (mul_le_mul_of_nonneg_left
          (norm_lowerOrder_le (k + 1) u) (compAffineBound_nonneg μ B b hUW k)))
        (((pullbackGradientLp μ B b hUW (k + 1)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (norm_iteratedGradient_le (k + 1) u) (norm_nonneg _)))

private def compAffineₗ (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : MapsTo (fun x ↦ B x + b) U W) : (k : ℕ) → Wkp ν W p k →ₗ[ℝ] Wkp μ U p k
  | 0 => (Lp.compContinuousLinearEquivAddRestrict ℝ μ ν B b hUW).toLinearMap
  | k + 1 =>
    { toFun := (compAffineSpec μ B b hUW k).val
      map_add' u v := ext (k + 1) <| by
        rw [value_add, value_compAffineSpec, value_compAffineSpec, value_compAffineSpec,
          value_add, map_add]
      map_smul' c u := ext (k + 1) <| by
        rw [value_smul, value_compAffineSpec, RingHom.id_apply, value_compAffineSpec,
          value_smul, map_smul] }

/-- **Affine pullback on `W^{k,p}` for all `1 ≤ p ≤ ∞`.** If `B : E ≃L[ℝ] E'`, `b : E'`, and
`x ↦ B x + b` maps `U` into `W`, then precomposition `u ↦ u (B · + b)` is a continuous linear map
`W^{k,p}(W) →L[ℝ] W^{k,p}(U)` at every order `k` and every exponent `1 ≤ p ≤ ∞`. -/
def compAffineL (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : MapsTo (fun x ↦ B x + b) U W) : (k : ℕ) → Wkp ν W p k →L[ℝ] Wkp μ U p k
  | 0 => Lp.compContinuousLinearEquivAddRestrict ℝ μ ν B b hUW
  | k + 1 => (compAffineₗ μ B b hUW (k + 1)).mkContinuous
      (compAffineBound (ν := ν) (p := p) μ B b hUW k) (norm_compAffineSpec_le μ B b hUW k)

private theorem compAffineL_succ_apply (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E')
    (b : E') (hUW : MapsTo (fun x ↦ B x + b) U W) (k : ℕ) (u : Wkp ν W p (k + 1)) :
    compAffineL μ B b hUW (k + 1) u = (compAffineSpec μ B b hUW k).val u := by
  simp [compAffineL, compAffineₗ]

/-- The bundled `Lᵖ` value of `compAffineL μ B b hUW k u` is the restricted affine precomposition
of `value k u`. -/
theorem value_compAffineL_eq (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : MapsTo (fun x ↦ B x + b) U W) (k : ℕ) (u : Wkp ν W p k) :
    value k (compAffineL μ B b hUW k u) =
      Lp.compContinuousLinearEquivAddRestrict ℝ μ ν B b hUW (value k u) := by
  cases k with
  | zero => simp [compAffineL]
  | succ k => rw [compAffineL_succ_apply]; exact value_compAffineSpec μ B b hUW k u

/-- The bundled `Lᵖ` highest weak derivative of `compAffineL μ B b hUW (k + 1) u` is obtained by
first precomposing the highest weak derivative of `u` with `x ↦ B x + b` and then applying the
iterated-gradient pullback along `B` to its values. -/
theorem iteratedGradient_compAffineL_eq (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E')
    (b : E') (hUW : MapsTo (fun x ↦ B x + b) U W) (k : ℕ) (u : Wkp ν W p (k + 1)) :
    iteratedGradient k (compAffineL μ B b hUW (k + 1) u) =
      ((B : E →L[ℝ] E').iteratedGradientPullback k).compLpL p (μ.restrict U)
        (Lp.compContinuousLinearEquivAddRestrict ℝ μ ν B b hUW (iteratedGradient k u)) := by
  rw [compAffineL_succ_apply, (compAffineSpec μ B b hUW k).property,
    pullbackGradientLp, ContinuousLinearMap.comp_apply]

/-- The value of `compAffineL μ B b hUW k u` is `x ↦ value k u (B x + b)` almost everywhere on
`U`. -/
theorem value_compAffineL_ae (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : MapsTo (fun x ↦ B x + b) U W) (k : ℕ) (u : Wkp ν W p k) :
    (value k (compAffineL μ B b hUW k u) : E → ℝ) =ᵐ[μ.restrict U]
      fun x ↦ value k u (B x + b) := by
  rw [value_compAffineL_eq]
  exact Lp.coeFn_compContinuousLinearEquivAddRestrict (𝕜 := ℝ) (value k u) B b hUW

/-- **All-order chain rule for affine pullback.** Almost everywhere on `U`, the highest weak
derivative of `compAffineL μ B b hUW (k + 1) u` at `x` is the pullback along `B` in all `k + 1`
slots of the highest weak derivative of `u` at `B x + b`, with no lower-order derivative terms. -/
theorem iteratedGradient_compAffineL_ae (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E')
    (b : E') (hUW : MapsTo (fun x ↦ B x + b) U W) (k : ℕ) (u : Wkp ν W p (k + 1)) :
    iteratedGradient k (compAffineL μ B b hUW (k + 1) u) =ᵐ[μ.restrict U]
      fun x ↦ (B : E →L[ℝ] E').iteratedGradientPullback k (iteratedGradient k u (B x + b)) := by
  rw [compAffineL_succ_apply, (compAffineSpec μ B b hUW k).property]
  exact pullbackGradientLp_ae μ B b hUW k (iteratedGradient k u)

/-- An element of `W^{k,p}(U)` equals `compAffineL μ B b hUW k u` if and only if its value is
`x ↦ value k u (B x + b)` almost everywhere on `U`. -/
theorem compAffineL_eq_iff (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : MapsTo (fun x ↦ B x + b) U W) (k : ℕ) (u : Wkp ν W p k) (w : Wkp μ U p k) :
    compAffineL μ B b hUW k u = w ↔
      (value k w : E → ℝ) =ᵐ[μ.restrict U] fun x ↦ value k u (B x + b) :=
  ⟨fun hw ↦ hw ▸ value_compAffineL_ae μ B b hUW k u,
    fun hw ↦ ext k (Lp.ext ((value_compAffineL_ae μ B b hUW k u).trans hw.symm))⟩

/-- Affine pullback commutes with forgetting the highest weak derivative. -/
theorem lowerOrder_compAffineL (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : MapsTo (fun x ↦ B x + b) U W) (k : ℕ) (u : Wkp ν W p (k + 1)) :
    lowerOrder k (compAffineL μ B b hUW (k + 1) u) = compAffineL μ B b hUW k (lowerOrder k u) :=
  ext k <| by rw [← value_succ, value_compAffineL_eq, value_compAffineL_eq, value_succ]

/-- Affine pullback commutes with order truncation `TauCeti.Wkp.toOrderL`. -/
theorem toOrderL_compAffineL (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : MapsTo (fun x ↦ B x + b) U W) {j k : ℕ} (h : j ≤ k) (u : Wkp ν W p k) :
    toOrderL h (compAffineL μ B b hUW k u) = compAffineL μ B b hUW j (toOrderL h u) :=
  ext j <| by rw [value_toOrderL, value_compAffineL_eq, value_compAffineL_eq, value_toOrderL]

/-- Affine pullback commutes with taking the first-order Sobolev component. -/
theorem firstOrder_compAffineL (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : MapsTo (fun x ↦ B x + b) U W) (k : ℕ) (u : Wkp ν W p (k + 1)) :
    firstOrder k (compAffineL μ B b hUW (k + 1) u) =
      (compAffineL μ B b hUW 1 (firstOrder k u) : W1p μ U p) :=
  W1p.ext_value <|
    (value_firstOrder k _).trans <|
      (value_compAffineL_eq μ B b hUW (k + 1) u).trans <|
        (congrArg (Lp.compContinuousLinearEquivAddRestrict ℝ μ ν B b hUW)
          ((value_firstOrder k u).symm.trans
            (value_one (mu := ν) (Omega := W) (p := p) (firstOrder k u)).symm)).trans <|
          (value_compAffineL_eq μ B b hUW 1 (firstOrder k u)).symm.trans
            (value_one (mu := μ) (Omega := U) (p := p) _)

/-- Affine pullback commutes with restriction to open subdomains. -/
theorem restrictL_compAffineL (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    {U' : Opens E} {W' : Opens E'} (hU : U' ≤ U) (hW : W' ≤ W)
    (hUW : MapsTo (fun x ↦ B x + b) U W) (hUW' : MapsTo (fun x ↦ B x + b) U' W')
    (k : ℕ) (u : Wkp ν W p k) :
    restrictL hU k (compAffineL μ B b hUW k u) =
      compAffineL μ B b hUW' k (restrictL hW k u) := by
  refine ((compAffineL_eq_iff μ B b hUW' k (restrictL hW k u) _).2 ?_).symm
  have hqmp := Measure.quasiMeasurePreserving_continuousLinearEquiv_add_restrict μ ν B b hUW'
  filter_upwards [value_restrictL_ae hU k (compAffineL μ B b hUW k u),
    ae_restrict_of_ae_restrict_of_subset hU (value_compAffineL_ae μ B b hUW k u),
    hqmp.ae (value_restrictL_ae hW k u)] with x h1 h2 h3
  rw [h1, h2, h3]

/-- On finite-measure domains, lowering the integrability exponent commutes with
`TauCeti.Wkp.compAffineL`. -/
theorem ofExponentLEL_compAffineL {q : ℝ≥0∞} [Fact (1 ≤ q)] (μ : Measure E) [μ.IsAddHaarMeasure]
    [IsFiniteMeasure (μ.restrict (U : Set E))] [IsFiniteMeasure (ν.restrict (W : Set E'))]
    (B : E ≃L[ℝ] E') (b : E') (hUW : MapsTo (fun x ↦ B x + b) U W)
    (hpq : p ≤ q) (k : ℕ) (u : Wkp ν W q k) :
    ofExponentLEL hpq k (compAffineL μ B b hUW k u) =
      compAffineL μ B b hUW k (ofExponentLEL hpq k u) :=
  ext k <| by
    rw [value_ofExponentLEL, value_compAffineL_eq, value_compAffineL_eq, value_ofExponentLEL,
      Lp.ofExponentLEL_compContinuousLinearEquivAddRestrict]

/-- Precomposing with the identity affine map `x ↦ x + 0` is the identity operator on
`W^{k,p}(U)`. -/
@[simp]
theorem compAffineL_refl_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    (hU : MapsTo (fun x : E ↦ ContinuousLinearEquiv.refl ℝ E x + 0) U U) (k : ℕ) :
    compAffineL (ν := μ) (p := p) μ (ContinuousLinearEquiv.refl ℝ E) 0 hU k =
      ContinuousLinearMap.id ℝ (Wkp μ U p k) :=
  ContinuousLinearMap.ext fun u ↦ ext k <| by simp [value_compAffineL_eq]

/-- **Contravariant functoriality.** Precomposing with `y ↦ B₂ y + b₂` and then with
`x ↦ B₁ x + b₁` equals precomposing with `x ↦ (B₁.trans B₂) x + (B₂ b₁ + b₂)`. -/
theorem compAffineL_comp {E'' : Type*} [NormedAddCommGroup E''] [InnerProductSpace ℝ E'']
    [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] {ρ : Measure E''}
    [ρ.IsAddHaarMeasure] (μ : Measure E) [μ.IsAddHaarMeasure] {O : Opens E''}
    (B₁ : E ≃L[ℝ] E') (b₁ : E') (hUW : MapsTo (fun x ↦ B₁ x + b₁) U W)
    (B₂ : E' ≃L[ℝ] E'') (b₂ : E'') (hWO : MapsTo (fun y ↦ B₂ y + b₂) W O) (k : ℕ) :
    (compAffineL (ν := ν) (p := p) μ B₁ b₁ hUW k).comp
        (compAffineL (ν := ρ) (p := p) ν B₂ b₂ hWO k) =
      compAffineL (ν := ρ) (p := p) μ (B₁.trans B₂) (B₂ b₁ + b₂)
        (by exact B₁.toLinearEquiv.mapsTo_trans_add b₁ hUW B₂.toLinearEquiv b₂ hWO) k := by
  ext1 u
  exact ext k <| by
    rw [ContinuousLinearMap.comp_apply, value_compAffineL_eq, value_compAffineL_eq,
      value_compAffineL_eq, ← ContinuousLinearMap.comp_apply,
      Lp.compContinuousLinearEquivAddRestrict_comp]

/-! ### Preimage Banach-space isomorphism and `W^{k,p}_0` invariance -/

/-- **Affine Banach-space isomorphism of `W^{k,p}` for all `1 ≤ p ≤ ∞`.** When
`U = (fun x ↦ B x + b) ⁻¹' W`, precomposition with `x ↦ B x + b` is a continuous linear equivalence
`W^{k,p}(W) ≃L[ℝ] W^{k,p}(U)`, with inverse the precomposition with `y ↦ B.symm y - B.symm b`. -/
def compAffineEquiv (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) :
    Wkp ν W p k ≃L[ℝ] Wkp μ U p k :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (compAffineL μ B b (hUW ▸ mapsTo_preimage _ _) k)
    (compAffineL ν B.symm (-B.symm b) (B.toLinearEquiv.mapsTo_symm_add_neg b hUW) k)
    (by rw [compAffineL_comp (ν := ν) (ρ := μ) (p := p) μ B b (hUW ▸ mapsTo_preimage _ _)
          B.symm (-B.symm b) (B.toLinearEquiv.mapsTo_symm_add_neg b hUW) k]
        simp [B.self_trans_symm])
    (by rw [compAffineL_comp (ν := μ) (ρ := ν) (p := p) ν B.symm (-B.symm b)
          (B.toLinearEquiv.mapsTo_symm_add_neg b hUW) B b (hUW ▸ mapsTo_preimage _ _) k]
        simp [B.symm_trans_self])

/-- Evaluating `compAffineEquiv` applies `compAffineL` along the preimage inclusion. -/
theorem compAffineEquiv_apply (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) (u : Wkp ν W p k) :
    compAffineEquiv μ B b hUW k u = compAffineL μ B b (hUW ▸ mapsTo_preimage _ _) k u := by
  simp [compAffineEquiv]

/-- As a continuous linear map, `compAffineEquiv` is `compAffineL` along the preimage inclusion. -/
@[simp]
theorem coe_compAffineEquiv (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) :
    (compAffineEquiv (ν := ν) (p := p) μ B b hUW k : Wkp ν W p k →L[ℝ] Wkp μ U p k) =
      compAffineL μ B b (hUW ▸ mapsTo_preimage _ _) k :=
  ContinuousLinearMap.ext (compAffineEquiv_apply μ B b hUW k)

/-- Evaluating `(compAffineEquiv μ B b hUW k).symm` applies `compAffineL` along the inverse affine
map `y ↦ B.symm y + -B.symm b`. -/
theorem compAffineEquiv_symm_apply (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) (w : Wkp μ U p k) :
    (compAffineEquiv (ν := ν) (p := p) μ B b hUW k).symm w =
      compAffineL ν B.symm (-B.symm b)
        (by exact B.toLinearEquiv.mapsTo_symm_add_neg b hUW) k w := by
  simp [compAffineEquiv]

/-- The inverse of `compAffineEquiv μ B b` is `compAffineEquiv ν B.symm (-B.symm b)`. -/
theorem compAffineEquiv_symm (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) :
    (compAffineEquiv (ν := ν) (p := p) μ B b hUW k).symm =
      compAffineEquiv ν B.symm (-B.symm b)
        (by exact B.toLinearEquiv.eq_preimage_symm_add_neg b hUW) k :=
  ContinuousLinearEquiv.ext <| funext fun w ↦ by
    rw [compAffineEquiv_symm_apply μ B b hUW k w, compAffineEquiv_apply]

/-- An element of `W^{k,p}(U)` equals `compAffineEquiv μ B b hUW k u` if and only if its value is
`x ↦ value k u (B x + b)` almost everywhere on `U`. -/
theorem compAffineEquiv_eq_iff (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) (u : Wkp ν W p k) (w : Wkp μ U p k) :
    compAffineEquiv μ B b hUW k u = w ↔
      (value k w : E → ℝ) =ᵐ[μ.restrict U] fun x ↦ value k u (B x + b) :=
  (compAffineEquiv_apply μ B b hUW k u).symm ▸
    compAffineL_eq_iff μ B b (hUW ▸ mapsTo_preimage _ _) k u w

/-- The value of `compAffineEquiv μ B b hUW k u` is `x ↦ value k u (B x + b)` almost everywhere on
`U`. -/
theorem value_compAffineEquiv_ae (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) (u : Wkp ν W p k) :
    (value k (compAffineEquiv μ B b hUW k u) : E → ℝ) =ᵐ[μ.restrict U]
      fun x ↦ value k u (B x + b) :=
  (compAffineEquiv_apply μ B b hUW k u).symm ▸
    value_compAffineL_ae μ B b (hUW ▸ mapsTo_preimage _ _) k u

/-- If `v' ∈ W^{k,p}(U)` agrees almost everywhere with `x ↦ g (B x + b)` on
`U = (fun x ↦ B x + b) ⁻¹' W` for a function `g : E' → ℝ`, then the inverse pullback
`(compAffineEquiv μ B b hUW k).symm v'` agrees almost everywhere with `g` on `W`. -/
theorem value_compAffineEquiv_symm_ae_of_ae_eq
    (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ)
    {v' : Wkp μ U p k} {g : E' → ℝ}
    (h : (value k v' : E → ℝ) =ᵐ[μ.restrict U] fun x ↦ g (B x + b)) :
    (value k ((compAffineEquiv (ν := ν) (p := p) μ B b hUW k).symm v') : E' → ℝ)
      =ᵐ[ν.restrict W] g := by
  rw [compAffineEquiv_symm]
  have hq := Measure.quasiMeasurePreserving_continuousLinearEquiv_add_restrict ν μ
    B.symm (-B.symm b) (B.toLinearEquiv.mapsTo_symm_add_neg b hUW)
  filter_upwards [value_compAffineEquiv_ae (ν := μ) (p := p) ν B.symm (-B.symm b)
      (B.toLinearEquiv.eq_preimage_symm_add_neg b hUW) k v', hq.ae h] with y h₁ h₂
  rw [h₁, h₂]; simp

/-- **All-order chain rule for `compAffineEquiv`.** The weak derivative of order `k + 1` of
`compAffineEquiv μ B b hUW (k + 1) u` at `x` is `(B : E →L[ℝ] E').iteratedGradientPullback k`
applied to `iteratedGradient k u (B x + b)`, almost everywhere on `U`, with no lower-order
derivative terms. -/
theorem iteratedGradient_compAffineEquiv_ae (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E')
    (b : E') (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) (u : Wkp ν W p (k + 1)) :
    iteratedGradient k (compAffineEquiv μ B b hUW (k + 1) u) =ᵐ[μ.restrict U]
      fun x ↦ (B : E →L[ℝ] E').iteratedGradientPullback k (iteratedGradient k u (B x + b)) :=
  (compAffineEquiv_apply μ B b hUW (k + 1) u).symm ▸
    iteratedGradient_compAffineL_ae μ B b (hUW ▸ mapsTo_preimage _ _) k u

/-- **Order-two chain rule for `compAffineEquiv`.** The weak Hessian of `u ∘ (B · + b)` is
`B† ∘L D²u(B · + b) ∘L B` almost everywhere on `U`. -/
theorem iteratedGradient_one_compAffineEquiv_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    (B : E ≃L[ℝ] E') (b : E') (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W)
    (u : Wkp ν W p 2) :
    iteratedGradient 1 (compAffineEquiv μ B b hUW 2 u) =ᵐ[μ.restrict U]
      fun x ↦ (B : E →L[ℝ] E').adjoint.comp
        ((iteratedGradient 1 u (B x + b)).comp (B : E →L[ℝ] E')) := by
  filter_upwards [iteratedGradient_compAffineEquiv_ae μ B b hUW 1 u] with x hx
  rw [hx, ContinuousLinearMap.iteratedGradientPullback_one_apply]

/-- **Order-two chain rule for `compAffineEquiv` with zero translation.** The weak Hessian of
`u ∘ B` is `B† ∘L D²u(B ·) ∘L B` almost everywhere on `U`. -/
theorem iteratedGradient_one_compAffineEquiv_zero_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    (B : E ≃L[ℝ] E') (hUW : (U : Set E) = (fun x ↦ B x + 0) ⁻¹' W) (u : Wkp ν W p 2) :
    iteratedGradient 1 (compAffineEquiv μ B 0 hUW 2 u) =ᵐ[μ.restrict U]
      fun x ↦ (B : E →L[ℝ] E').adjoint.comp
        ((iteratedGradient 1 u (B x)).comp (B : E →L[ℝ] E')) := by
  simpa only [add_zero] using iteratedGradient_one_compAffineEquiv_ae μ B 0 hUW u

/-- `compAffineEquiv` commutes with forgetting the highest derivative. -/
theorem lowerOrder_compAffineEquiv (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) (u : Wkp ν W p (k + 1)) :
    lowerOrder k (compAffineEquiv μ B b hUW (k + 1) u) =
      compAffineEquiv μ B b hUW k (lowerOrder k u) := by
  rw [compAffineEquiv_apply, compAffineEquiv_apply]
  exact lowerOrder_compAffineL μ B b (hUW ▸ mapsTo_preimage _ _) k u

/-- `compAffineEquiv` commutes with order truncation `TauCeti.Wkp.toOrderL`. -/
theorem toOrderL_compAffineEquiv (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) {j k : ℕ} (h : j ≤ k) (u : Wkp ν W p k) :
    toOrderL h (compAffineEquiv μ B b hUW k u) = compAffineEquiv μ B b hUW j (toOrderL h u) := by
  rw [compAffineEquiv_apply, compAffineEquiv_apply]
  exact toOrderL_compAffineL μ B b (hUW ▸ mapsTo_preimage _ _) h u

/-- `compAffineEquiv` commutes with taking the first-order Sobolev component. -/
theorem firstOrder_compAffineEquiv (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) (u : Wkp ν W p (k + 1)) :
    firstOrder k (compAffineEquiv μ B b hUW (k + 1) u) =
      (compAffineEquiv μ B b hUW 1 (firstOrder k u) : W1p μ U p) := by
  rw [compAffineEquiv_apply μ B b hUW (k + 1) u]
  exact (firstOrder_compAffineL μ B b (hUW ▸ mapsTo_preimage _ _) k u).trans
    (congrArg (fun x : Wkp μ U p 1 ↦ (x : W1p μ U p))
      (compAffineEquiv_apply μ B b hUW 1 (firstOrder k u)).symm)

/-- `compAffineEquiv` commutes with restriction to open subdomains. -/
theorem restrictL_compAffineEquiv (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    {U' : Opens E} {W' : Opens E'} (hU : U' ≤ U) (hW : W' ≤ W)
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W)
    (hUW' : (U' : Set E) = (fun x ↦ B x + b) ⁻¹' W') (k : ℕ) (u : Wkp ν W p k) :
    restrictL hU k (compAffineEquiv μ B b hUW k u) =
      compAffineEquiv μ B b hUW' k (restrictL hW k u) := by
  rw [compAffineEquiv_apply, compAffineEquiv_apply]
  exact restrictL_compAffineL μ B b hU hW (hUW ▸ mapsTo_preimage _ _)
    (hUW' ▸ mapsTo_preimage _ _) k u

/-- On finite-measure domains, lowering the integrability exponent commutes with
`TauCeti.Wkp.compAffineEquiv`. -/
theorem ofExponentLEL_compAffineEquiv {q : ℝ≥0∞} [Fact (1 ≤ q)] (μ : Measure E) [μ.IsAddHaarMeasure]
    [IsFiniteMeasure (μ.restrict (U : Set E))] [IsFiniteMeasure (ν.restrict (W : Set E'))]
    (B : E ≃L[ℝ] E') (b : E') (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W)
    (hpq : p ≤ q) (k : ℕ) (u : Wkp ν W q k) :
    ofExponentLEL hpq k (compAffineEquiv μ B b hUW k u) =
      compAffineEquiv μ B b hUW k (ofExponentLEL hpq k u) := by
  rw [compAffineEquiv_apply, compAffineEquiv_apply]
  exact ofExponentLEL_compAffineL μ B b (hUW ▸ mapsTo_preimage _ _) hpq k u

/-- Precomposing with the identity affine map `x ↦ x + 0` is the identity equivalence on
`W^{k,p}(U)`. -/
@[simp]
theorem compAffineEquiv_refl_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    (hU : (U : Set E) = (fun x : E ↦ ContinuousLinearEquiv.refl ℝ E x + 0) ⁻¹' U) (k : ℕ) :
    compAffineEquiv (ν := μ) (p := p) μ (ContinuousLinearEquiv.refl ℝ E) 0 hU k =
      ContinuousLinearEquiv.refl ℝ (Wkp μ U p k) :=
  ContinuousLinearEquiv.ext <| funext fun u ↦ by simp [compAffineEquiv_apply]

/-- **Contravariant functoriality of `compAffineEquiv`.** Transporting along `y ↦ B₂ y + b₂` and
then along `x ↦ B₁ x + b₁` equals transporting along `x ↦ (B₁.trans B₂) x + (B₂ b₁ + b₂)`. -/
theorem compAffineEquiv_trans {E'' : Type*} [NormedAddCommGroup E''] [InnerProductSpace ℝ E'']
    [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] {ρ : Measure E''}
    [ρ.IsAddHaarMeasure] (μ : Measure E) [μ.IsAddHaarMeasure] {O : Opens E''}
    (B₁ : E ≃L[ℝ] E') (b₁ : E') (hUW : (U : Set E) = (fun x ↦ B₁ x + b₁) ⁻¹' W)
    (B₂ : E' ≃L[ℝ] E'') (b₂ : E'') (hWO : (W : Set E') = (fun y ↦ B₂ y + b₂) ⁻¹' O) (k : ℕ) :
    (compAffineEquiv (ν := ρ) (p := p) ν B₂ b₂ hWO k).trans
        (compAffineEquiv (ν := ν) (p := p) μ B₁ b₁ hUW k) =
      compAffineEquiv (ν := ρ) (p := p) μ (B₁.trans B₂) (B₂ b₁ + b₂)
        (by exact B₁.toLinearEquiv.eq_preimage_trans_add b₁ hUW B₂.toLinearEquiv b₂ hWO) k :=
  ContinuousLinearEquiv.ext <| funext fun u ↦ by
    simp only [ContinuousLinearEquiv.trans_apply, compAffineEquiv_apply,
      ← ContinuousLinearMap.comp_apply,
      compAffineL_comp μ B₁ b₁ (hUW ▸ mapsTo_preimage _ _) B₂ b₂ (hWO ▸ mapsTo_preimage _ _) k]

/-- Pulling back an embedded test function `φ` on `W` along `x ↦ B x + b` gives the embedded
composite `φ.compOfIsProperMap`, whenever the inverse affine map carries `W` into `U`. -/
theorem compAffineL_ofTestFunctionₗ (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E')
    (b : E') (hUW : MapsTo (fun x ↦ B x + b) U W)
    (hWU : MapsTo (fun y ↦ B.symm y + -B.symm b) W U) (k : ℕ) (φ : 𝓓(W, ℝ)) :
    compAffineL μ B b hUW k (ofTestFunctionₗ (mu := ν) (p := p) k φ) =
      ofTestFunctionₗ k (φ.compOfIsProperMap (f := fun x ↦ B x + b)
        ((B : E →L[ℝ] E').contDiff.add contDiff_const)
        ((B.toHomeomorph.trans (Homeomorph.addRight b)).isProperMap)
        fun _ hx ↦ by simpa using hWU hx) := by
  refine (compAffineL_eq_iff μ B b hUW k _ _).2 ?_
  filter_upwards [value_ofTestFunctionₗ_ae (mu := μ) (p := p) k _,
    (Measure.quasiMeasurePreserving_continuousLinearEquiv_add_restrict μ ν B b hUW).ae
      (value_ofTestFunctionₗ_ae (mu := ν) (p := p) k φ)] with x hx hy
  exact hx.trans ((TestFunction.compOfIsProperMap_apply _ _ _ _ x).trans hy.symm)

/-- Pulling back an embedded test function `φ` on `W` by `compAffineEquiv` gives the embedded
composite `φ.compOfIsProperMap`. -/
theorem compAffineEquiv_ofTestFunctionₗ (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E')
    (b : E') (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) (φ : 𝓓(W, ℝ)) :
    compAffineEquiv (ν := ν) (p := p) μ B b hUW k (ofTestFunctionₗ k φ) =
      ofTestFunctionₗ k (φ.compOfIsProperMap (f := fun x ↦ B x + b)
        ((B : E →L[ℝ] E').contDiff.add contDiff_const)
        ((B.toHomeomorph.trans (Homeomorph.addRight b)).isProperMap) hUW.ge) := by
  rw [compAffineEquiv_apply]; exact compAffineL_ofTestFunctionₗ μ B b
    (hUW ▸ mapsTo_preimage _ _) (B.toLinearEquiv.mapsTo_symm_add_neg b hUW) k φ

/-- `compAffineEquiv` maps `W^{k,p}_0(W)` into `W^{k,p}_0(U)` for every `1 ≤ p ≤ ∞`. -/
theorem compAffineEquiv_mem_wkp0Submodule (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E')
    (b : E') (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) {u : Wkp ν W p k}
    (hu : u ∈ wkp0Submodule ν W p k) :
    compAffineEquiv μ B b hUW k u ∈ wkp0Submodule μ U p k :=
  wkp0Submodule_subset_of_isClosed k
    ((wkp0Submodule μ U p k).isClosed.preimage (compAffineEquiv μ B b hUW k).continuous)
    (fun φ ↦ by rw [mem_preimage, compAffineEquiv_ofTestFunctionₗ]
                exact ofTestFunctionₗ_mem_wkp0Submodule k _) hu

/-- **`compAffineEquiv` preserves and reflects membership in `W^{k,p}_0`**, the `W^{k,p}`-norm
closure of `C_c^∞`, at every order `k` and every exponent `1 ≤ p ≤ ∞`. -/
@[simp]
theorem compAffineEquiv_mem_wkp0Submodule_iff (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E')
    (b : E') (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) {u : Wkp ν W p k} :
    compAffineEquiv μ B b hUW k u ∈ wkp0Submodule μ U p k ↔ u ∈ wkp0Submodule ν W p k := by
  refine ⟨fun hu ↦ ?_, compAffineEquiv_mem_wkp0Submodule μ B b hUW k⟩
  have h := compAffineEquiv_mem_wkp0Submodule (ν := μ) (p := p) ν B.symm (-B.symm b)
    (B.toLinearEquiv.eq_preimage_symm_add_neg b hUW) k hu
  rwa [← compAffineEquiv_symm μ B b hUW k, ContinuousLinearEquiv.symm_apply_apply] at h

/-- If `firstOrder k u` lies in `W^{1,p}_0(W)`, then the first-order component of
`compAffineEquiv μ B b hUW (k + 1) u` lies in `W^{1,p}_0(U)`. -/
theorem firstOrder_compAffineEquiv_mem_w1p0Submodule (μ : Measure E) [μ.IsAddHaarMeasure]
    (B : E ≃L[ℝ] E') (b : E') (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ)
    {u : Wkp ν W p (k + 1)} (hu : firstOrder k u ∈ w1p0Submodule ν W p) :
    firstOrder k (compAffineEquiv μ B b hUW (k + 1) u) ∈ w1p0Submodule μ U p := by
  rw [firstOrder_compAffineEquiv, ← wkp0Submodule_one]
  rw [← wkp0Submodule_one] at hu
  exact compAffineEquiv_mem_wkp0Submodule μ B b hUW 1 hu

end Wkp

/-- Order-one specialization of `TauCeti.Wkp.value_compAffineEquiv_ae` to `W1p`: since
`Wkp ν W p 1` is definitionally `W1p ν W p`, the `Lᵖ` value of `Wkp.compAffineEquiv μ B b hUW 1 u`
equals `x ↦ W1p.value u (B x + b)` almost everywhere on `U`. -/
theorem W1p.value_compAffineEquiv_ae (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E')
    (b : E') (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (u : W1p ν W p) :
    (W1p.value (Wkp.compAffineEquiv μ B b hUW 1 u : W1p μ U p) : E → ℝ) =ᵐ[μ.restrict U]
      fun x ↦ W1p.value u (B x + b) := by
  -- `Wkp _ _ p 1` is definitionally `W1p _ _ p` via semireducible `sobolevStage 0`.
  filter_upwards [Wkp.value_compAffineEquiv_ae μ B b hUW 1 u] with x hx
  simpa only [Wkp.value_one, Wkp.value_one (u : Wkp ν W p 1)] using hx

/-- Order-one gradient specialization of `TauCeti.Wkp.iteratedGradient_compAffineEquiv_ae` to
`W1p`: since `Wkp ν W p 1` is definitionally `W1p ν W p`, the `Lᵖ` weak gradient of
`Wkp.compAffineEquiv μ B b hUW 1 u` equals `x ↦ B† (W1p.gradient u (B x + b))` almost everywhere
on `U`. -/
theorem W1p.gradient_compAffineEquiv_ae (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E')
    (b : E') (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (u : W1p ν W p) :
    (W1p.gradient (Wkp.compAffineEquiv μ B b hUW 1 u : W1p μ U p) : E → E) =ᵐ[μ.restrict U]
      fun x ↦ (B : E →L[ℝ] E').adjoint (W1p.gradient u (B x + b)) := by
  -- `Wkp _ _ p 1` is definitionally `W1p _ _ p` via semireducible `sobolevStage 0`.
  filter_upwards [Wkp.iteratedGradient_compAffineEquiv_ae μ B b hUW 0 u] with x hx
  simpa only [Wkp.iteratedGradient_zero, Wkp.iteratedGradient_zero (u : Wkp ν W p 1),
    ContinuousLinearMap.iteratedGradientPullback_zero] using hx

/-- **Affine Banach-space isomorphism of `W^{k,p}_0` for all `1 ≤ p ≤ ∞`.** -/
def Wkp0.compAffineEquiv (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) :
    Wkp0 ν W p k ≃L[ℝ] Wkp0 μ U p k :=
  (Wkp.compAffineEquiv (ν := ν) (p := p) μ B b hUW k).ofSubmodules
    (wkp0Submodule ν W p k).toSubmodule (wkp0Submodule μ U p k).toSubmodule <| by
      ext w
      exact ⟨by rintro ⟨u, hu, rfl⟩; exact Wkp.compAffineEquiv_mem_wkp0Submodule μ B b hUW k hu,
        fun hw ↦ ⟨(Wkp.compAffineEquiv μ B b hUW k).symm w,
          (Wkp.compAffineEquiv_mem_wkp0Submodule_iff μ B b hUW k).1 (by simpa using hw), by simp⟩⟩

/-- Forgetting the zero-boundary condition intertwines `Wkp0.compAffineEquiv` with
`Wkp.compAffineEquiv`. -/
@[simp]
theorem Wkp0.coe_compAffineEquiv (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) (u : Wkp0 ν W p k) :
    (Wkp0.compAffineEquiv μ B b hUW k u : Wkp μ U p k) =
      Wkp.compAffineEquiv μ B b hUW k (u : Wkp ν W p k) := by simp [Wkp0.compAffineEquiv]

/-- Forgetting the zero-boundary condition intertwines `(Wkp0.compAffineEquiv ...).symm` with
`(Wkp.compAffineEquiv ...).symm`. -/
@[simp]
theorem Wkp0.coe_compAffineEquiv_symm (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E')
    (b : E') (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) (w : Wkp0 μ U p k) :
    ((Wkp0.compAffineEquiv (ν := ν) (p := p) μ B b hUW k).symm w : Wkp ν W p k) =
      (Wkp.compAffineEquiv (ν := ν) (p := p) μ B b hUW k).symm (w : Wkp μ U p k) := by
  simp [Wkp0.compAffineEquiv]

/-- The inverse of `Wkp0.compAffineEquiv μ B b` is `Wkp0.compAffineEquiv ν B.symm (-B.symm b)`. -/
theorem Wkp0.compAffineEquiv_symm (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E')
    (b : E') (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) :
    (Wkp0.compAffineEquiv (ν := ν) (p := p) μ B b hUW k).symm = Wkp0.compAffineEquiv ν B.symm
      (-B.symm b) (by exact B.toLinearEquiv.eq_preimage_symm_add_neg b hUW) k :=
  ContinuousLinearEquiv.ext <| funext fun w ↦
    Subtype.ext <| by simp [Wkp.compAffineEquiv_symm μ B b hUW k]

/-- Precomposing with the identity affine map `x ↦ x + 0` is the identity equivalence on
`W^{k,p}_0(U)`. -/
@[simp]
theorem Wkp0.compAffineEquiv_refl_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    (hU : (U : Set E) = (fun x : E ↦ ContinuousLinearEquiv.refl ℝ E x + 0) ⁻¹' U) (k : ℕ) :
    Wkp0.compAffineEquiv (ν := μ) (p := p) μ (ContinuousLinearEquiv.refl ℝ E) 0 hU k =
      ContinuousLinearEquiv.refl ℝ (Wkp0 μ U p k) :=
  ContinuousLinearEquiv.ext <| funext fun u ↦ Subtype.ext <| by simp

/-- **Contravariant functoriality of `Wkp0.compAffineEquiv`.** -/
theorem Wkp0.compAffineEquiv_trans {E'' : Type*} [NormedAddCommGroup E''] [InnerProductSpace ℝ E'']
    [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] {ρ : Measure E''}
    [ρ.IsAddHaarMeasure] (μ : Measure E) [μ.IsAddHaarMeasure] {O : Opens E''}
    (B₁ : E ≃L[ℝ] E') (b₁ : E') (hUW : (U : Set E) = (fun x ↦ B₁ x + b₁) ⁻¹' W)
    (B₂ : E' ≃L[ℝ] E'') (b₂ : E'') (hWO : (W : Set E') = (fun y ↦ B₂ y + b₂) ⁻¹' O) (k : ℕ) :
    (Wkp0.compAffineEquiv (ν := ρ) (p := p) ν B₂ b₂ hWO k).trans
        (Wkp0.compAffineEquiv (ν := ν) (p := p) μ B₁ b₁ hUW k) =
      Wkp0.compAffineEquiv (ν := ρ) (p := p) μ (B₁.trans B₂) (B₂ b₁ + b₂)
        (by exact B₁.toLinearEquiv.eq_preimage_trans_add b₁ hUW B₂.toLinearEquiv b₂ hWO) k :=
  ContinuousLinearEquiv.ext <| funext fun u ↦ Subtype.ext <| by
    simpa using congrArg (fun e ↦ e (u : Wkp ρ O p k))
      (Wkp.compAffineEquiv_trans μ B₁ b₁ hUW B₂ b₂ hWO k)

/-- `Wkp0.compAffineEquiv` commutes with forgetting the highest derivative (`Wkp0.lowerOrderL`). -/
theorem Wkp0.lowerOrderL_compAffineEquiv (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E')
    (b : E') (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) (u : Wkp0 ν W p (k + 1)) :
    Wkp0.lowerOrderL k (Wkp0.compAffineEquiv μ B b hUW (k + 1) u) =
      Wkp0.compAffineEquiv μ B b hUW k (Wkp0.lowerOrderL k u) := Subtype.ext <| by
  rw [Wkp0.coe_lowerOrderL, Wkp0.coe_compAffineEquiv, Wkp.lowerOrder_compAffineEquiv,
    Wkp0.coe_compAffineEquiv, Wkp0.coe_lowerOrderL]

end GeneralSpaces

end TauCeti
