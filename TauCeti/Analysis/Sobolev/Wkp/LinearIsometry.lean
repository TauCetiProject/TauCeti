/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
public import TauCeti.Analysis.Sobolev.Wkp.Zero
public import Mathlib.LinearAlgebra.Trace
import TauCeti.Analysis.Calculus.IteratedGradient.Trace

/-!
# Transport of `W^{k,p}` along linear isometries

Let `e : E ≃ₗᵢ[ℝ] E'` be a linear isometry between finite-dimensional real inner product spaces
carrying `μ` to `ν` (for instance `volume` to `volume`, `LinearIsometryEquiv.measurePreserving`),
and let `U = e⁻¹(W)` for open sets `U ⊆ E` and `W ⊆ E'`. For every order `k` and every exponent
`1 ≤ p ≤ ∞`, precomposition with `e` is a linear isometric equivalence

`TauCeti.Wkp.compLinearIsometryEquiv : W^{k,p}(W) ≃ₗᵢ[ℝ] W^{k,p}(U)`.

The value of `u ∘ e` is `u ∘ e`, and its weak derivative of order `k + 1` at `x` is the highest
weak derivative of `u` at `e x`, pulled back by `e` in every slot: at order two this is
`D²(u ∘ e)(x) = e† ∘ D²u(e x) ∘ e`, the formula of
`TauCeti.Wkp.exists_value_ae_eq_comp_continuousLinearEquiv`, where `e† = e⁻¹` is the adjoint of `e`.
The pullback of iterated gradients is `(e.iteratedGradientCongr j).symm`, where
`LinearIsometryEquiv.iteratedGradientCongr` pushes iterated gradients forward along `e`.
Zero boundary values are preserved and reflected: a test function on `W` composed with `e` is a
test function on `U`.

This transports results stated on a model space, such as the Lipschitz-domain theorems on
`WithLp 2 (ℝ × E)`, to any isometric copy of it, for instance from `WithLp 2 (ℝ × ℝ)` to `ℂ`
along `Complex.equivRealProdL2`.

## The argument

At first order the transport is `TauCeti.W1p.compMeasurePreservingL`, whose weak gradient is
`e† (∇u ∘ e) = e⁻¹ (∇u ∘ e)`. Above first order, the highest derivative `D` of `u` is the weak
derivative of the preceding field `G`; the weak chain rule for linear changes of variables
(`TauCeti.HasWeakFDerivOn.comp_continuousLinearEquiv_of_isAddHaarMeasure`) followed by the
pullback in the remaining slots (`TauCeti.HasWeakFDerivOn.clm_comp`) shows that the pullback of `D`
is the weak derivative of the pullback of `G`. Both pullbacks are isometric on `Lᵖ`, so the
transport does not increase the norm, and the transport along `e⁻¹` inverts it.

## Main declarations

* `TauCeti.Wkp.compLinearIsometryEquiv`: precomposition with `e` on `W^{k,p}`.
* `TauCeti.Wkp.value_compLinearIsometryEquiv_ae`,
  `TauCeti.Wkp.iteratedGradient_compLinearIsometryEquiv_ae`: its value and highest derivative.
* `TauCeti.Wkp.norm_iteratedGradient_compLinearIsometryEquiv`: it preserves the `Lᵖ` norm of the
  highest derivative.
* `TauCeti.Wkp.compLinearIsometryEquiv_mem_wkp0Submodule_iff`: zero boundary values are preserved
  and reflected.
* `TauCeti.Wkp.firstOrder_compLinearIsometryEquiv_mem_w1p0Submodule`: at order two, the
  first-order part keeps zero boundary values under the transport, as in the Dirichlet problem in
  `W^{2,p} ∩ W^{1,p}_0`.
* `TauCeti.Wkp.exists_firstOrder_mem_w1p0Submodule_and_trace_sub_mul_ae_eq_of_preimage`:
  the solvability of the Dirichlet problem for the shifted Laplacian `tr D²u - c u` in
  `W^{2,p} ∩ W^{1,p}_0` passes from `W` to `U`, since the trace of the Hessian is invariant under
  the transport.
* `TauCeti.Wkp.eq_zero_of_firstOrder_mem_w1p0Submodule_and_trace_sub_mul_ae_eq_zero_of_preimage`:
  the uniqueness of its solutions passes from `W` to `U` in the same way.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal

namespace TauCeti

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {ν : Measure E'} [ν.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Opens E} {W : Opens E'} {e : E ≃ₗᵢ[ℝ] E'}

namespace Wkp

/-- The pullback `f ↦ (e.iteratedGradientCongr j).symm ∘ f ∘ e` of `Lᵖ` iterated-gradient
fields. -/
private def pullbackLp (he : MeasurePreserving e μ ν) (hUW : (U : Set E) = e ⁻¹' W) (j : ℕ) :
    Lp (IteratedGradient E' j) p (ν.restrict W) →L[ℝ] Lp (IteratedGradient E j) p (μ.restrict U) :=
  (((e.iteratedGradientCongr j).symm.toLinearIsometry.toContinuousLinearMap).compLpL p
    (μ.restrict U)).comp
    (Lp.compMeasurePreservingₗᵢ ℝ e
      (hUW ▸ he.restrict_preimage W.isOpen.measurableSet)).toContinuousLinearMap

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  [FiniteDimensional ℝ E'] [ν.IsAddHaarMeasure] in
private theorem pullbackLp_ae (he : MeasurePreserving e μ ν) (hUW : (U : Set E) = e ⁻¹' W)
    (j : ℕ) (f : Lp (IteratedGradient E' j) p (ν.restrict W)) :
    pullbackLp he hUW j f =ᵐ[μ.restrict U] fun x => (e.iteratedGradientCongr j).symm (f (e x)) := by
  filter_upwards [ContinuousLinearMap.coeFn_compLp
      ((e.iteratedGradientCongr j).symm.toLinearIsometry.toContinuousLinearMap)
      (Lp.compMeasurePreserving e (hUW ▸ he.restrict_preimage W.isOpen.measurableSet) f),
    Lp.coeFn_compMeasurePreserving f (hUW ▸ he.restrict_preimage W.isOpen.measurableSet)]
    with x h1 h2
  exact h1.trans (congrArg (e.iteratedGradientCongr j).symm h2)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  [FiniteDimensional ℝ E'] [ν.IsAddHaarMeasure] in
private theorem norm_pullbackLp_le (he : MeasurePreserving e μ ν) (hUW : (U : Set E) = e ⁻¹' W)
    (j : ℕ) (f : Lp (IteratedGradient E' j) p (ν.restrict W)) :
    ‖pullbackLp he hUW j f‖ ≤ ‖f‖ := by
  refine (ContinuousLinearMap.norm_compLp_le _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _)
    (LinearIsometry.norm_toContinuousLinearMap_le _)).trans ?_
  exact ((Lp.compMeasurePreservingₗᵢ ℝ e
    (hUW ▸ he.restrict_preimage W.isOpen.measurableSet)).norm_map f).le

/-- First-order transport, `TauCeti.W1p.compMeasurePreservingL` with derivative bound `1`. -/
private def compW1p (he : MeasurePreserving e μ ν) (hUW : (U : Set E) = e ⁻¹' W) :
    W1p ν W p →L[ℝ] W1p μ U p :=
  W1p.compMeasurePreservingL (M := 1) he hUW
    (e : E →L[ℝ] E').lipschitzWith.locallyLipschitz.locallyLipschitzOn
    fun x _ => e.fderiv (x := x) ▸ e.toLinearIsometry.norm_toContinuousLinearMap_le

private theorem gradient_compW1p (he : MeasurePreserving e μ ν) (hUW : (U : Set E) = e ⁻¹' W)
    (u : Wkp ν W p 1) :
    iteratedGradient 0 (compW1p he hUW u : Wkp μ U p 1) =
      pullbackLp he hUW 0 (iteratedGradient 0 u) := by
  rw [iteratedGradient_zero (mu := μ) (Omega := U) (p := p) (compW1p he hUW u),
    iteratedGradient_zero u]
  refine Lp.ext ?_
  filter_upwards [W1p.gradient_compMeasurePreservingL_ae (p := p) (M := 1) he hUW
      (e : E →L[ℝ] E').lipschitzWith.locallyLipschitz.locallyLipschitzOn
      (fun x _ => e.fderiv (x := x) ▸ e.toLinearIsometry.norm_toContinuousLinearMap_le) u,
    pullbackLp_ae he hUW 0 (W1p.gradient u)] with x h1 h2
  rw [compW1p, h1, h2, e.fderiv, LinearIsometryEquiv.iteratedGradientCongr_zero]
  simp [LinearIsometryEquiv.adjoint_eq_symm]

/-- The order-`k + 1` transport together with its highest-derivative formula, by recursion on
`k`; the formula at order `k + 1` is what makes the transport at order `k + 2` well defined. -/
private def compSpec (he : MeasurePreserving e μ ν) (hUW : (U : Set E) = e ⁻¹' W) :
    (k : ℕ) → {T : Wkp ν W p (k + 1) → Wkp μ U p (k + 1) //
      ∀ u, iteratedGradient k (T u) = pullbackLp he hUW k (iteratedGradient k u)}
  | 0 => ⟨fun u => compW1p he hUW u, gradient_compW1p he hUW⟩
  | k + 1 => ⟨fun u => mk k ((compSpec he hUW k).val (lowerOrder (k + 1) u))
      (pullbackLp he hUW (k + 1) (iteratedGradient (k + 1) u)) (by
        rw [(compSpec he hUW k).property]
        have h := ((hasWeakFDerivOn_iteratedGradient k u)
          |>.comp_continuousLinearEquiv_of_isAddHaarMeasure (μ := μ) e.toContinuousLinearEquiv
            (hUW ▸ mapsTo_preimage e W)).clm_comp
          ((e.iteratedGradientCongr k).symm : IteratedGradient E' k →L[ℝ] IteratedGradient E k)
        refine (h.congr_ae (pullbackLp_ae he hUW k _).symm).congr_ae_deriv ?_
        filter_upwards [pullbackLp_ae he hUW (k + 1) (iteratedGradient (k + 1) u)] with x hx
        rw [hx, LinearIsometryEquiv.iteratedGradientCongr_symm_succ_apply,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv]),
      fun u => iteratedGradient_mk _ _ _ _⟩

private theorem lowerOrder_compSpec (he : MeasurePreserving e μ ν)
    (hUW : (U : Set E) = e ⁻¹' W) (k : ℕ) (u : Wkp ν W p (k + 2)) :
    lowerOrder (k + 1) ((compSpec he hUW (k + 1)).val u) =
      (compSpec he hUW k).val (lowerOrder (k + 1) u) :=
  lowerOrder_mk _ _ _ _

private theorem value_compSpec (he : MeasurePreserving e μ ν) (hUW : (U : Set E) = e ⁻¹' W) :
    ∀ (k : ℕ) (u : Wkp ν W p (k + 1)), value (k + 1) ((compSpec he hUW k).val u) =
      Lp.compMeasurePreserving e (hUW ▸ he.restrict_preimage W.isOpen.measurableSet)
        (value (k + 1) u)
  | 0, u => (value_one (mu := μ) (Omega := U) (p := p) (compW1p he hUW u)).trans <| by
    rw [value_one u]
    exact Lp.ext ((W1p.value_compMeasurePreservingL_ae (p := p) (M := 1) he hUW
      (e : E →L[ℝ] E').lipschitzWith.locallyLipschitz.locallyLipschitzOn
      (fun x _ => e.fderiv (x := x) ▸ e.toLinearIsometry.norm_toContinuousLinearMap_le) u).trans
      (Lp.coeFn_compMeasurePreserving _ _).symm)
  | k + 1, u => by
    rw [value_succ (k + 1), lowerOrder_compSpec, value_compSpec he hUW k, value_succ (k + 1) u]

private theorem norm_compSpec_le (he : MeasurePreserving e μ ν) (hUW : (U : Set E) = e ⁻¹' W) :
    ∀ (k : ℕ) (u : Wkp ν W p (k + 1)), ‖(compSpec he hUW k).val u‖ ≤ ‖u‖
  | 0, u => by
    -- `compSpec` at order one is `compW1p` by definition, and `Wkp ν W p 1` is `W1p ν W p`
    -- with the same norm; state the goal in `W1p` to apply its operator-norm bound.
    change ‖compW1p he hUW u‖ ≤ ‖(u : W1p ν W p)‖
    refine (ContinuousLinearMap.le_of_opNorm_le _ ?_ u).trans_eq (one_mul _)
    exact (W1p.norm_compMeasurePreservingL_le (p := p) (M := 1) he hUW
      (e : E →L[ℝ] E').lipschitzWith.locallyLipschitz.locallyLipschitzOn
      fun x _ => e.fderiv (x := x) ▸ e.toLinearIsometry.norm_toContinuousLinearMap_le).trans_eq
      (max_self 1)
  | k + 1, u => by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
      norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ,
      norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ k u,
      lowerOrder_compSpec, (compSpec he hUW (k + 1)).property]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_compSpec_le he hUW k _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_pullbackLp_le he hUW _ _) 2)

/-- The transport as a linear map at every order, including order zero. -/
private def compₗ (he : MeasurePreserving e μ ν) (hUW : (U : Set E) = e ⁻¹' W) :
    (k : ℕ) → Wkp ν W p k →ₗ[ℝ] Wkp μ U p k
  | 0 => Lp.compMeasurePreservingₗ ℝ e (hUW ▸ he.restrict_preimage W.isOpen.measurableSet)
  | k + 1 =>
    { toFun := (compSpec he hUW k).val
      map_add' u v := ext (k + 1) <| by
        rw [value_add, value_compSpec, value_compSpec, value_compSpec, value_add, map_add]
      map_smul' c u := ext (k + 1) <| by
        rw [value_smul, value_compSpec, value_compSpec, value_smul, RingHom.id_apply]
        exact (Lp.compMeasurePreservingₗ ℝ e
          (hUW ▸ he.restrict_preimage W.isOpen.measurableSet)).map_smul c _ }

private theorem value_compₗ (he : MeasurePreserving e μ ν) (hUW : (U : Set E) = e ⁻¹' W) :
    ∀ (k : ℕ) (u : Wkp ν W p k), value k (compₗ he hUW k u) =
      Lp.compMeasurePreserving e (hUW ▸ he.restrict_preimage W.isOpen.measurableSet) (value k u)
  | 0, u => by
    simp only [compₗ, Lp.compMeasurePreservingₗ_apply, ZeroHom.toFun_eq_coe,
      AddMonoidHom.toZeroHom_coe, value_zero]
  | k + 1, u => value_compSpec he hUW k u

private theorem norm_compₗ_le (he : MeasurePreserving e μ ν) (hUW : (U : Set E) = e ⁻¹' W) :
    ∀ (k : ℕ) (u : Wkp ν W p k), ‖compₗ he hUW k u‖ ≤ ‖u‖
  | 0, u => by
    simp only [compₗ, Lp.compMeasurePreservingₗ_apply]
    exact (Lp.norm_compMeasurePreserving _ _).le
  | k + 1, u => norm_compSpec_le he hUW k u

private theorem compₗ_compₗ (he : MeasurePreserving e μ ν) (hUW : (U : Set E) = e ⁻¹' W)
    (he' : MeasurePreserving e.symm ν μ) (hWU : (W : Set E') = e.symm ⁻¹' U) (k : ℕ)
    (u : Wkp μ U p k) : compₗ he hUW k (compₗ he' hWU k u) = u := by
  have hr : MeasurePreserving e (μ.restrict U) (ν.restrict W) :=
    hUW ▸ he.restrict_preimage W.isOpen.measurableSet
  have hr' : MeasurePreserving e.symm (ν.restrict W) (μ.restrict U) :=
    hWU ▸ he'.restrict_preimage U.isOpen.measurableSet
  refine ext k (Lp.ext ?_)
  rw [value_compₗ, value_compₗ]
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving e.symm hr' (value k u)) hr,
    hr.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving (value k u) hr')]
    with x h1 h2
  rw [h1, Function.comp_apply, h2, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]

private theorem compₗ_succ_apply (he : MeasurePreserving e μ ν) (hUW : (U : Set E) = e ⁻¹' W)
    (k : ℕ) (u : Wkp ν W p (k + 1)) : compₗ he hUW (k + 1) u = (compSpec he hUW k).val u :=
  (rfl)

/-- **Transport of `W^{k,p}` along a linear isometry.** If the linear isometry `e` carries `μ`
to `ν` and `U = e⁻¹(W)`, precomposition with `e` is a linear isometric equivalence
`W^{k,p}(W) ≃ₗᵢ[ℝ] W^{k,p}(U)` for every order `k` and every exponent `1 ≤ p ≤ ∞`. Its value and
highest derivative are `TauCeti.Wkp.value_compLinearIsometryEquiv_ae` and
`TauCeti.Wkp.iteratedGradient_compLinearIsometryEquiv_ae`. -/
def compLinearIsometryEquiv (he : MeasurePreserving e μ ν) (hUW : (U : Set E) = e ⁻¹' W)
    (k : ℕ) : Wkp ν W p k ≃ₗᵢ[ℝ] Wkp μ U p k where
  toLinearEquiv :=
    { compₗ he hUW k with
      invFun := compₗ (he.symm e.toHomeomorph.toMeasurableEquiv)
        (hUW ▸ (e.toEquiv.symm_preimage_preimage W).symm) k
      left_inv := compₗ_compₗ (e := e.symm) _ _ he hUW k
      right_inv := compₗ_compₗ he hUW _ _ k }
  norm_map' u := le_antisymm (norm_compₗ_le he hUW k u) <| by
    -- The coercion of the structure being built is `compₗ he hUW k`, which is not yet
    -- available as a named application lemma.
    change ‖u‖ ≤ ‖compₗ he hUW k u‖
    exact (congrArg norm (compₗ_compₗ (e := e.symm) _ _ he hUW k u)).symm.trans_le <|
      norm_compₗ_le (he.symm e.toHomeomorph.toMeasurableEquiv)
        (hUW ▸ (e.toEquiv.symm_preimage_preimage W).symm) k (compₗ he hUW k u)

/-- The inverse of the transport along `e` is the transport along `e⁻¹`. -/
theorem compLinearIsometryEquiv_symm (he : MeasurePreserving e μ ν)
    (hUW : (U : Set E) = e ⁻¹' W) (he' : MeasurePreserving e.symm ν μ)
    (hWU : (W : Set E') = e.symm ⁻¹' U) (k : ℕ) :
    (compLinearIsometryEquiv (p := p) he hUW k).symm = compLinearIsometryEquiv he' hWU k :=
  (rfl)

private theorem compLinearIsometryEquiv_apply (he : MeasurePreserving e μ ν)
    (hUW : (U : Set E) = e ⁻¹' W) (k : ℕ) (u : Wkp ν W p k) :
    compLinearIsometryEquiv he hUW k u = compₗ he hUW k u :=
  (rfl)

/-- The value of `u ∘ e` is the value of `u` composed with `e`. -/
theorem value_compLinearIsometryEquiv_ae (he : MeasurePreserving e μ ν)
    (hUW : (U : Set E) = e ⁻¹' W) (k : ℕ) (u : Wkp ν W p k) :
    value k (compLinearIsometryEquiv he hUW k u) =ᵐ[μ.restrict U] fun x => value k u (e x) := by
  rw [compLinearIsometryEquiv_apply, value_compₗ]
  exact Lp.coeFn_compMeasurePreserving _ _

/-- **The chain rule for the highest derivative.** The weak derivative of order `k + 1` of `u ∘ e`
at `x` is that of `u` at `e x`, pulled back by `e` in every slot; at order two it is
`e† ∘ D²u(e x) ∘ e` (`LinearIsometryEquiv.iteratedGradientCongr_symm_succ_apply`). -/
theorem iteratedGradient_compLinearIsometryEquiv_ae (he : MeasurePreserving e μ ν)
    (hUW : (U : Set E) = e ⁻¹' W) (k : ℕ) (u : Wkp ν W p (k + 1)) :
    iteratedGradient k (compLinearIsometryEquiv he hUW (k + 1) u) =ᵐ[μ.restrict U]
      fun x => (e.iteratedGradientCongr k).symm (iteratedGradient k u (e x)) := by
  rw [compLinearIsometryEquiv_apply, compₗ_succ_apply, (compSpec he hUW k).property]
  exact pullbackLp_ae he hUW k _

/-- The transport preserves the `Lᵖ` norm of the highest derivative: the pullback of iterated
gradients along `e` is isometric pointwise, and `e` carries `μ` on `U` to `ν` on `W`. -/
theorem norm_iteratedGradient_compLinearIsometryEquiv (he : MeasurePreserving e μ ν)
    (hUW : (U : Set E) = e ⁻¹' W) (k : ℕ) (u : Wkp ν W p (k + 1)) :
    ‖iteratedGradient k (compLinearIsometryEquiv he hUW (k + 1) u)‖ = ‖iteratedGradient k u‖ := by
  have heU : MeasurePreserving e (μ.restrict U) (ν.restrict W) :=
    hUW ▸ he.restrict_preimage W.isOpen.measurableSet
  have hmeas : AEStronglyMeasurable (fun x => (iteratedGradient k u : E' → _) (e x))
      (μ.restrict U) :=
    (Lp.aestronglyMeasurable _).comp_measurePreserving heU
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (iteratedGradient_compLinearIsometryEquiv_ae he hUW k u),
    eLpNorm_congr_norm_ae ((e.iteratedGradientCongr k).symm.continuous.comp_aestronglyMeasurable
      hmeas) hmeas (ae_of_all _ fun x => (e.iteratedGradientCongr k).symm.norm_map _)]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) heU)

/-- The transport commutes with forgetting the highest derivative. -/
theorem lowerOrder_compLinearIsometryEquiv (he : MeasurePreserving e μ ν)
    (hUW : (U : Set E) = e ⁻¹' W) (k : ℕ) (u : Wkp ν W p (k + 1)) :
    lowerOrder k (compLinearIsometryEquiv he hUW (k + 1) u) =
      compLinearIsometryEquiv he hUW k (lowerOrder k u) := by
  refine ext k ?_
  rw [← value_succ]
  rw [compLinearIsometryEquiv_apply, compLinearIsometryEquiv_apply, value_compₗ, value_compₗ,
    value_succ]

/-- The transport of a test function `φ` on `W` is the test function `φ ∘ e` on `U`. -/
theorem compLinearIsometryEquiv_ofTestFunctionₗ (he : MeasurePreserving e μ ν)
    (hUW : (U : Set E) = e ⁻¹' W) (hWU : MapsTo e.symm W U) (k : ℕ) (φ : 𝓓(W, ℝ)) :
    compLinearIsometryEquiv he hUW k (ofTestFunctionₗ (mu := ν) (p := p) k φ) =
      ofTestFunctionₗ k (e.symm.toContinuousLinearEquiv.transportTestFunction ℝ hWU φ) := by
  refine ext k (Lp.ext ?_)
  rw [compLinearIsometryEquiv_apply, value_compₗ, value_ofTestFunctionₗ, value_ofTestFunctionₗ]
  filter_upwards [Lp.coeFn_compMeasurePreserving (testFunctionLp (mu := ν) p φ)
      (hUW ▸ he.restrict_preimage W.isOpen.measurableSet),
    (hUW ▸ he.restrict_preimage W.isOpen.measurableSet).quasiMeasurePreserving.ae
      (testFunctionLp_apply_ae (mu := ν) p φ),
    testFunctionLp_apply_ae (mu := μ) p
      (e.symm.toContinuousLinearEquiv.transportTestFunction ℝ hWU φ)] with x h1 h2 h3
  rw [h1, Function.comp_apply, h2, h3]
  exact (ContinuousLinearEquiv.transportTestFunction_apply e.symm.toContinuousLinearEquiv hWU φ
    x).symm

/-- The transport maps `W^{k,p}_0(W)` into `W^{k,p}_0(U)`. -/
theorem compLinearIsometryEquiv_mem_wkp0Submodule (he : MeasurePreserving e μ ν)
    (hUW : (U : Set E) = e ⁻¹' W) (k : ℕ) {u : Wkp ν W p k} (hu : u ∈ wkp0Submodule ν W p k) :
    compLinearIsometryEquiv he hUW k u ∈ wkp0Submodule μ U p k := by
  have hWU : MapsTo e.symm W U := fun y hy => by
    rw [hUW, mem_preimage, LinearIsometryEquiv.apply_symm_apply]
    exact hy
  refine wkp0Submodule_subset_of_isClosed k
    ((wkp0Submodule μ U p k).isClosed.preimage (compLinearIsometryEquiv he hUW k).continuous)
    (fun φ => ?_) hu
  rw [mem_preimage, compLinearIsometryEquiv_ofTestFunctionₗ he hUW hWU]
  exact ofTestFunctionₗ_mem_wkp0Submodule k _

/-- **Zero boundary values are invariant under linear isometries.** The transport `u ∘ e` lies in
`W^{k,p}_0(U)` exactly when `u` lies in `W^{k,p}_0(W)`. -/
@[simp]
theorem compLinearIsometryEquiv_mem_wkp0Submodule_iff (he : MeasurePreserving e μ ν)
    (hUW : (U : Set E) = e ⁻¹' W) (k : ℕ) {u : Wkp ν W p k} :
    compLinearIsometryEquiv he hUW k u ∈ wkp0Submodule μ U p k ↔ u ∈ wkp0Submodule ν W p k := by
  refine ⟨fun hu => ?_, compLinearIsometryEquiv_mem_wkp0Submodule he hUW k⟩
  have he' : MeasurePreserving e.symm ν μ := he.symm e.toHomeomorph.toMeasurableEquiv
  have hWU : (W : Set E') = e.symm ⁻¹' U := hUW ▸ (e.toEquiv.symm_preimage_preimage W).symm
  simpa [← compLinearIsometryEquiv_symm he hUW he' hWU] using
    compLinearIsometryEquiv_mem_wkp0Submodule he' hWU k hu

/-- At order two, the transport along `e` preserves zero boundary values of the first-order
part. -/
theorem firstOrder_compLinearIsometryEquiv_mem_w1p0Submodule (he : MeasurePreserving e μ ν)
    (hUW : (U : Set E) = e ⁻¹' W) {u : Wkp ν W p 2} (hu : firstOrder 1 u ∈ w1p0Submodule ν W p) :
    firstOrder 1 (compLinearIsometryEquiv he hUW 2 u) ∈ w1p0Submodule μ U p := by
  have h := compLinearIsometryEquiv_mem_wkp0Submodule he hUW 1
    (show lowerOrder 1 u ∈ wkp0Submodule ν W p 1 by rwa [wkp0Submodule_one, ← firstOrder_one])
  rwa [wkp0Submodule_one, ← lowerOrder_compLinearIsometryEquiv, ← firstOrder_one] at h

/-- **The shifted Laplacian along a linear isometry.** If the linear isometry `e` carries `μ` to
`ν` and `U = e⁻¹(W)`, then for `u ∈ W^{2,p}(W)` and `c : ℝ` the transport `u ∘ e` satisfies
`tr D²(u ∘ e) - c (u ∘ e) = (tr D²u - c u) ∘ e` almost everywhere on `U`, since the pullback along
`e` keeps the trace of the Hessian (`LinearIsometryEquiv.trace_iteratedGradientCongr_symm_one`). -/
theorem trace_iteratedGradient_sub_mul_compLinearIsometryEquiv_ae (he : MeasurePreserving e μ ν)
    (hUW : (U : Set E) = e ⁻¹' W) (c : ℝ) (u : Wkp ν W p 2) :
    ∀ᵐ x ∂μ.restrict U,
      LinearMap.trace ℝ E (iteratedGradient 1 (compLinearIsometryEquiv he hUW 2 u) x) -
          c * value 2 (compLinearIsometryEquiv he hUW 2 u) x =
        LinearMap.trace ℝ E' (iteratedGradient 1 u (e x)) - c * value 2 u (e x) := by
  filter_upwards [iteratedGradient_compLinearIsometryEquiv_ae he hUW 1 u,
    value_compLinearIsometryEquiv_ae he hUW 2 u] with x h₁ h₂
  rw [h₁, h₂, LinearIsometryEquiv.trace_iteratedGradientCongr_symm_one]

/-- **The Dirichlet problem for the shifted Laplacian along a linear isometry.** If the linear
isometry `e` carries `μ` to `ν` and `U = e⁻¹(W)`, `c : ℝ`, and every `f' ∈ Lᵖ(W)` is
`tr D²u' - c u'` for some `u' ∈ W^{2,p}(W) ∩ W^{1,p}_0(W)`, then every `f ∈ Lᵖ(U)` is
`tr D²u - c u` for some `u ∈ W^{2,p}(U) ∩ W^{1,p}_0(U)`: take `u = u' ∘ e` for the solution `u'`
with datum `f ∘ e⁻¹`, as the pullback along `e` keeps the trace of the Hessian
(`TauCeti.Wkp.trace_iteratedGradient_sub_mul_compLinearIsometryEquiv_ae`). For `c = 0` this is the
Dirichlet problem for the Laplacian `tr D²u = Δu`. -/
theorem exists_firstOrder_mem_w1p0Submodule_and_trace_sub_mul_ae_eq_of_preimage
    (he : MeasurePreserving e μ ν) (hUW : (U : Set E) = e ⁻¹' W) (c : ℝ)
    (h : ∀ f' : Lp ℝ p (ν.restrict W), ∃ u' : Wkp ν W p 2,
      firstOrder 1 u' ∈ w1p0Submodule ν W p ∧
        ∀ᵐ y ∂ν.restrict W,
          LinearMap.trace ℝ E' (iteratedGradient 1 u' y) - c * value 2 u' y = f' y)
    (f : Lp ℝ p (μ.restrict U)) :
    ∃ u : Wkp μ U p 2, firstOrder 1 u ∈ w1p0Submodule μ U p ∧
      ∀ᵐ x ∂μ.restrict U,
        LinearMap.trace ℝ E (iteratedGradient 1 u x) - c * value 2 u x = f x := by
  have hr : MeasurePreserving e (μ.restrict U) (ν.restrict W) :=
    hUW ▸ he.restrict_preimage W.isOpen.measurableSet
  have hWU : (W : Set E') = e.symm ⁻¹' U := hUW ▸ (e.toEquiv.symm_preimage_preimage W).symm
  have hr' : MeasurePreserving e.symm (ν.restrict W) (μ.restrict U) :=
    hWU ▸ (he.symm e.toHomeomorph.toMeasurableEquiv).restrict_preimage U.isOpen.measurableSet
  obtain ⟨u', hu'0, hu'⟩ := h (Lp.compMeasurePreserving e.symm hr' f)
  refine ⟨compLinearIsometryEquiv he hUW 2 u',
    firstOrder_compLinearIsometryEquiv_mem_w1p0Submodule he hUW hu'0, ?_⟩
  filter_upwards [trace_iteratedGradient_sub_mul_compLinearIsometryEquiv_ae he hUW c u',
    hr.quasiMeasurePreserving.ae hu',
    hr.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hr')] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]

/-- **Uniqueness for the Dirichlet problem for the shifted Laplacian along a linear isometry.** If
the linear isometry `e` carries `μ` to `ν` and `U = e⁻¹(W)`, `c : ℝ`, and the only
`u' ∈ W^{2,p}(W) ∩ W^{1,p}_0(W)` with `tr D²u' - c u' = 0` is `0`, then the same holds on `U`: the
transport of a solution on `U` along `e⁻¹` is a solution on `W`, as the pullback keeps the trace
of the Hessian (`TauCeti.Wkp.trace_iteratedGradient_sub_mul_compLinearIsometryEquiv_ae`). -/
theorem eq_zero_of_firstOrder_mem_w1p0Submodule_and_trace_sub_mul_ae_eq_zero_of_preimage
    (he : MeasurePreserving e μ ν) (hUW : (U : Set E) = e ⁻¹' W) (c : ℝ)
    (h : ∀ u' : Wkp ν W p 2, firstOrder 1 u' ∈ w1p0Submodule ν W p →
      (∀ᵐ y ∂ν.restrict W,
        LinearMap.trace ℝ E' (iteratedGradient 1 u' y) - c * value 2 u' y = 0) → u' = 0)
    {u : Wkp μ U p 2} (hu0 : firstOrder 1 u ∈ w1p0Submodule μ U p)
    (hu : ∀ᵐ x ∂μ.restrict U,
      LinearMap.trace ℝ E (iteratedGradient 1 u x) - c * value 2 u x = 0) :
    u = 0 := by
  have hWU : (W : Set E') = e.symm ⁻¹' U := hUW ▸ (e.toEquiv.symm_preimage_preimage W).symm
  have he' : MeasurePreserving e.symm ν μ := he.symm e.toHomeomorph.toMeasurableEquiv
  have hr' : MeasurePreserving e.symm (ν.restrict W) (μ.restrict U) :=
    hWU ▸ he'.restrict_preimage U.isOpen.measurableSet
  -- `u = u' ∘ e` for the transport `u'` of `u` along `e⁻¹`, which solves the problem on `W`.
  set u' := (compLinearIsometryEquiv he hUW 2).symm u
  have hu' : compLinearIsometryEquiv he hUW 2 u' = u := LinearIsometryEquiv.apply_symm_apply _ _
  have hu'0 : firstOrder 1 u' ∈ w1p0Submodule ν W p := by
    rw [show u' = compLinearIsometryEquiv he' hWU 2 u from
      congrArg (· u) (compLinearIsometryEquiv_symm he hUW he' hWU 2)]
    exact firstOrder_compLinearIsometryEquiv_mem_w1p0Submodule he' hWU hu0
  have hcomp : ∀ᵐ x ∂μ.restrict U,
      LinearMap.trace ℝ E' (iteratedGradient 1 u' (e x)) - c * value 2 u' (e x) = 0 := by
    filter_upwards [trace_iteratedGradient_sub_mul_compLinearIsometryEquiv_ae he hUW c u', hu]
      with x h₁ h₂
    rwa [← h₁, hu']
  have h0 := h u' hu'0 (by
    filter_upwards [hr'.quasiMeasurePreserving.ae hcomp] with y hy
    rwa [LinearIsometryEquiv.apply_symm_apply] at hy)
  rw [← hu', h0, map_zero]

end Wkp

end TauCeti
