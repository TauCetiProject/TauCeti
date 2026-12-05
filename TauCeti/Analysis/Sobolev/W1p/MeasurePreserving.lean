/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import TauCeti.Analysis.Normed.Affine.Isometry.Basic
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Dynamics.Ergodic.MeasurePreserving
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv

/-!
# Measure-preserving Lipschitz changes of variables in `W^{1,p}`

Let `Φ : E → E'` be a measure-preserving map between finite-dimensional real inner product spaces
carrying additive Haar measures, and let `U = Φ⁻¹(V)` for open sets `U ⊆ E`, `V ⊆ E'`. If `Φ` is
locally Lipschitz on `U` with `‖fderiv ℝ Φ x‖ ≤ M` there, precomposition with `Φ` is a bounded
linear operator

`TauCeti.W1p.compMeasurePreservingL : W^{1,p}(V) →L[ℝ] W^{1,p}(U)`,

of norm at most `max 1 M`. The value of `u ∘ Φ` is `u ∘ Φ` and its weak gradient is
`x ↦ (fderiv ℝ Φ x)† (∇u (Φ x))`, the weak chain rule
`TauCeti.HasWeakFDerivOn.comp_measurePreserving` read through the Riesz representation. For
`p < ∞` and `Φ` proper (for instance a homeomorphism) the operator maps `W^{1,p}_0(V)` into
`W^{1,p}_0(U)`: a test function on `V` composed with `Φ` is supported in the compact set
`Φ⁻¹(tsupport φ) ⊆ U`.

Such changes of variables are the local charts of the boundary theory: a shear of a product
flattens the region above the graph of a Lipschitz function onto a half-space, and transports the
half-space trace to that region. Since `fderiv ℝ Φ` vanishes where `Φ` is not differentiable, a
`K`-Lipschitz `Φ` satisfies the derivative bound with `M = K` (`norm_fderiv_le_of_lipschitz`).

## Main declarations

* `TauCeti.W1p.compMeasurePreservingL`: the composition operator.
* `TauCeti.W1p.value_compMeasurePreservingL_ae`, `TauCeti.W1p.gradient_compMeasurePreservingL_ae`:
  its value and weak gradient.
* `TauCeti.W1p.norm_compMeasurePreservingL_le`: the bound `‖u ∘ Φ‖ ≤ max 1 M ‖u‖`.
* `TauCeti.W1p.value_compMeasurePreservingL_ae_nonneg`: almost-everywhere nonnegativity of the
  value is preserved.
* `TauCeti.W1p.restrictL_compMeasurePreservingL`: the operator commutes with restriction to
  smaller open sets.
* `TauCeti.W1p.compMeasurePreservingL_mem_w1p0Submodule`: zero boundary values are preserved.
* `TauCeti.W1p.compMeasurePreservingL_mem_w1p0Submodule_of_contDiff`: the same for smooth proper
  `Φ` and every exponent, without mollification.
* `TauCeti.W1p.compAffineIsometryEquivL`: precomposition with an affine isometry `g`, the rigid
  change of coordinates of a boundary chart. Its weak gradient at `x` is the inverse of the linear
  part of `g` applied to `∇u (g x)`, so the `Lᵖ` norm of the gradient is unchanged
  (`TauCeti.W1p.norm_gradient_compAffineIsometryEquivL`), and it does not increase the norm. It
  preserves and reflects zero boundary values
  (`TauCeti.W1p.compAffineIsometryEquivL_mem_w1p0Submodule_iff`), and it commutes with restriction
  to smaller open sets (`TauCeti.W1p.restrictL_compAffineIsometryEquivL`).
* `TauCeti.W1p.eLpNorm_value_compAffineIsometryEquivL_sub` and
  `TauCeti.W1p.setAverage_value_compAffineIsometryEquivL`: precomposition with an affine isometry
  preserves the `Lᵖ` distance of the value from a constant, and the mean over a subset of the
  domain.
* `TauCeti.W1p.isCompactOperator_valueL_of_affineIsometryEquiv`: compactness of the value map
  `W^{1,p} → Lᵖ` transfers along an affine isometry.
* `TauCeti.W1p.eLpNorm_value_le_of_affineIsometryEquiv`: a bound `‖u‖_{Lˢ} ≤ C ‖u‖_{W^{1,p}}`
  transfers along an affine isometry, with the same constant.
* `TauCeti.W1p.setIntegral_inner_gradient_compAffineIsometryEquivL`: the Dirichlet pairing
  `∫ ⟪∇u, ∇φ⟫` of `u` against a test function `φ` is invariant under a linear isometric change of
  coordinates.
* `TauCeti.W1p.setIntegral_inner_gradient_compAffineIsometryEquivL_eq_setIntegral_mul`: a weak
  solution of `-Δu = f` stays a weak solution, of `-Δ(u ∘ e) = f ∘ e`, after a linear isometric
  change of coordinates `e`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {ν : Measure E'} [ν.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Opens E} {V : Opens E'} {Φ : E → E'} {M : ℝ}

omit [μ.IsAddHaarMeasure] in
/-- The transported gradient `x ↦ (fderiv ℝ Φ x)† (∇u (Φ x))` lies in `Lᵖ(U)`. -/
private theorem memLp_adjoint_gradient (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) (u : W1p ν V p) :
    MemLp (fun x => ContinuousLinearMap.adjoint (fderiv ℝ Φ x) (W1p.gradient u (Φ x))) p
      (μ.restrict U) := by
  have hg := (Lp.memLp (W1p.gradient u)).comp_measurePreserving
    (hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV)
  refine hg.of_le_mul (c := M) ?_ ((ae_restrict_iff' U.isOpen.measurableSet).2 <|
    Filter.Eventually.of_forall fun x hx => ?_)
  · exact (ContinuousLinearMap.apply ℝ E).aestronglyMeasurable_comp₂ hg.aestronglyMeasurable
      (ContinuousLinearMap.adjoint.continuous.measurable.comp
        (measurable_fderiv ℝ Φ)).aestronglyMeasurable |>.congr
        (Filter.Eventually.of_forall fun x => rfl)
  · exact ((ContinuousLinearMap.adjoint (fderiv ℝ Φ x)).le_opNorm _).trans <| by
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)

/-- The element `u ∘ Φ` of `W^{1,p}(U)`, before linearity and boundedness are proved. -/
private def compAux (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) (u : W1p ν V p) :
    W1p μ U p :=
  W1p.mk (Lp.compMeasurePreserving Φ (hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV)
      (W1p.value u))
    ((memLp_adjoint_gradient hΦ hUV hM u).toLp _) <| by
      have hmaps : MapsTo Φ U V := fun x hx => by rwa [hUV] at hx
      refine (((W1p.hasWeakFDerivOn u).comp_measurePreserving hΦ hΦl
        hmaps).congr_ae (Lp.coeFn_compMeasurePreserving _ _).symm).congr_ae_deriv ?_
      filter_upwards [(memLp_adjoint_gradient hΦ hUV hM u).coeFn_toLp] with x hx
      ext v
      simp [hx, ContinuousLinearMap.adjoint_inner_left]

private theorem value_compAux_ae (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) (u : W1p ν V p) :
    W1p.value (compAux hΦ hUV hΦl hM u) =ᵐ[μ.restrict U] fun x => W1p.value u (Φ x) := by
  rw [compAux, W1p.value_mk]
  exact Lp.coeFn_compMeasurePreserving _ _

private theorem gradient_compAux_ae (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) (u : W1p ν V p) :
    W1p.gradient (compAux hΦ hUV hΦl hM u) =ᵐ[μ.restrict U]
      fun x => ContinuousLinearMap.adjoint (fderiv ℝ Φ x) (W1p.gradient u (Φ x)) := by
  rw [compAux, W1p.gradient_mk]
  exact MemLp.coeFn_toLp _

/-- The pointwise bound behind `TauCeti.W1p.norm_compMeasurePreservingL_le`. -/
private theorem norm_compAux_le (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) (u : W1p ν V p) :
    ‖compAux hΦ hUV hΦl hM u‖ ≤ max 1 M * ‖u‖ := by
  have hres := hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV
  rw [← Submodule.norm_coe, ← Submodule.norm_coe u,
    ← Lp.norm_compMeasurePreserving (u : Sobolev1JetLp ν V p) hres]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [W1p.norm_apply_sq_ae (compAux hΦ hUV hΦl hM u),
    value_compAux_ae hΦ hUV hΦl hM u, gradient_compAux_ae hΦ hUV hΦl hM u,
    hres.quasiMeasurePreserving.ae (W1p.norm_apply_sq_ae u),
    Lp.coeFn_compMeasurePreserving (u : Sobolev1JetLp ν V p) hres,
    ae_restrict_mem U.isOpen.measurableSet] with x h1 h2 h3 h4 h5 hx
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  have hadj : ‖ContinuousLinearMap.adjoint (fderiv ℝ Φ x) (W1p.gradient u (Φ x))‖ ≤
      M * ‖W1p.gradient u (Φ x)‖ :=
    ((ContinuousLinearMap.adjoint (fderiv ℝ Φ x)).le_opNorm _).trans <| by
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)
  have h1M : 1 ≤ max 1 M := le_max_left _ _
  have hMM : M ≤ max 1 M := le_max_right _ _
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, h1, mul_pow, h5,
    Function.comp_apply, h4, h2, h3]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hadj 2, sq_nonneg ‖W1p.value u (Φ x)‖,
    sq_nonneg ‖W1p.gradient u (Φ x)‖, mul_le_mul hMM hMM hM0 (by positivity),
    mul_le_mul h1M h1M zero_le_one (by positivity)]

/-- **Precomposition with a measure-preserving Lipschitz map on `W^{1,p}`.** If
`U = Φ⁻¹(V)` and `Φ` is locally Lipschitz on `U` with `‖fderiv ℝ Φ‖ ≤ M` there, then
`u ↦ u ∘ Φ` maps `W^{1,p}(V)` to `W^{1,p}(U)`, with weak gradient `x ↦ (fderiv ℝ Φ x)† (∇u (Φ x))`
(`TauCeti.W1p.value_compMeasurePreservingL_ae`, `TauCeti.W1p.gradient_compMeasurePreservingL_ae`).
-/
def W1p.compMeasurePreservingL (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) :
    W1p ν V p →L[ℝ] W1p μ U p :=
  LinearMap.mkContinuous
    { toFun := compAux hΦ hUV hΦl hM
      map_add' u v := W1p.ext_value <| by
        have h := map_add (W1p.valueL : W1p μ U p →L[ℝ] _) (compAux hΦ hUV hΦl hM u)
          (compAux hΦ hUV hΦl hM v)
        simp only [W1p.valueL_apply] at h
        rw [h]
        simp only [compAux, W1p.value_mk]
        simp only [← W1p.valueL_apply, map_add]
      map_smul' c u := W1p.ext_value <| by
        have h := map_smul (W1p.valueL : W1p μ U p →L[ℝ] _) c (compAux hΦ hUV hΦl hM u)
        simp only [W1p.valueL_apply] at h
        rw [RingHom.id_apply, h]
        simp only [compAux, W1p.value_mk]
        rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
        -- `Lp.compMeasurePreservingₗ` bundles `Lp.compMeasurePreserving` as a linear map.
        exact (Lp.compMeasurePreservingₗ (E := ℝ) (p := p) ℝ Φ
          (hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV)).map_smul c _ }
    (max 1 M) (norm_compAux_le hΦ hUV hΦl hM)

/-- The value of `u ∘ Φ` is the composition of the value of `u` with `Φ`. -/
theorem W1p.value_compMeasurePreservingL_ae (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) (u : W1p ν V p) :
    W1p.value (W1p.compMeasurePreservingL hΦ hUV hΦl hM u) =ᵐ[μ.restrict U]
      fun x => W1p.value u (Φ x) :=
  value_compAux_ae hΦ hUV hΦl hM u

/-- **The chain rule in `W^{1,p}`**: the weak gradient of `u ∘ Φ` at `x` is the adjoint of
`fderiv ℝ Φ x` applied to the weak gradient of `u` at `Φ x`. -/
theorem W1p.gradient_compMeasurePreservingL_ae (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) (u : W1p ν V p) :
    W1p.gradient (W1p.compMeasurePreservingL hΦ hUV hΦl hM u) =ᵐ[μ.restrict U]
      fun x => ContinuousLinearMap.adjoint (fderiv ℝ Φ x) (W1p.gradient u (Φ x)) :=
  gradient_compAux_ae hΦ hUV hΦl hM u

/-- Precomposition with `Φ` multiplies the `W^{1,p}` norm by at most `max 1 M`. -/
theorem W1p.norm_compMeasurePreservingL_le (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) :
    ‖(W1p.compMeasurePreservingL hΦ hUV hΦl hM : W1p ν V p →L[ℝ] W1p μ U p)‖ ≤ max 1 M :=
  LinearMap.mkContinuous_norm_le _ (zero_le_one.trans (le_max_left _ _)) _

/-- Precomposition with `Φ` undoes precomposition with a left inverse `Ψ` of `Φ` on `U`:
`(u ∘ Ψ) ∘ Φ = u`. -/
theorem W1p.compMeasurePreservingL_compMeasurePreservingL {Ψ : E' → E} {M' : ℝ}
    (hΦ : MeasurePreserving Φ μ ν) (hUV : (U : Set E) = Φ ⁻¹' V)
    (hΦl : LocallyLipschitzOn U Φ) (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M)
    (hΨ : MeasurePreserving Ψ ν μ) (hVU : (V : Set E') = Ψ ⁻¹' U)
    (hΨl : LocallyLipschitzOn V Ψ)
    (hM' : ∀ x ∈ (V : Set E'), ‖fderiv ℝ Ψ x‖ ≤ M') (hΨΦ : ∀ x ∈ (U : Set E), Ψ (Φ x) = x)
    (u : W1p μ U p) :
    W1p.compMeasurePreservingL hΦ hUV hΦl hM
      (W1p.compMeasurePreservingL hΨ hVU hΨl hM' u) = u := by
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [W1p.value_compMeasurePreservingL_ae (p := p) hΦ hUV hΦl hM _,
    (hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV).quasiMeasurePreserving.ae
      (W1p.value_compMeasurePreservingL_ae hΨ hVU hΨl hM' u),
    ae_restrict_mem U.isOpen.measurableSet] with x h1 h2 hx
  rw [h1, h2, hΨΦ x hx]

/-- Precomposition with `Φ` preserves almost-everywhere nonnegativity of the value: if `u ≥ 0`
almost everywhere on `V`, then `u ∘ Φ ≥ 0` almost everywhere on `U`. -/
theorem W1p.value_compMeasurePreservingL_ae_nonneg (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) {u : W1p ν V p}
    (hu : ∀ᵐ y ∂ν.restrict V, 0 ≤ W1p.value u y) :
    ∀ᵐ x ∂μ.restrict U, 0 ≤ W1p.value (W1p.compMeasurePreservingL hΦ hUV hΦl hM u) x := by
  have hmp := hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV
  filter_upwards [W1p.value_compMeasurePreservingL_ae hΦ hUV hΦl hM u,
    hmp.quasiMeasurePreserving.ae hu] with x h1 h2
  rw [h1]
  exact h2

/-- Precomposition with `Φ` commutes with restriction: for `U = Φ⁻¹(V)` and `U₀ = Φ⁻¹(V₀)` with
`U₀ ⊆ U`, `V₀ ⊆ V`, restricting `u ∘ Φ` to `U₀` gives `(u|_{V₀}) ∘ Φ`. -/
theorem W1p.restrictL_compMeasurePreservingL (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) {U₀ : Opens E} {V₀ : Opens E'} (hU₀ : U₀ ≤ U)
    (hV₀ : V₀ ≤ V) (hUV₀ : (U₀ : Set E) = Φ ⁻¹' V₀) (u : W1p ν V p) :
    W1p.restrictL hU₀ (W1p.compMeasurePreservingL hΦ hUV hΦl hM u) =
      W1p.compMeasurePreservingL hΦ hUV₀ (hΦl.mono hU₀) (fun x hx => hM x (hU₀ hx))
        (W1p.restrictL hV₀ u) := by
  have hmp := hΦ.restrict_of_preimage_eq V₀.isOpen.measurableSet hUV₀
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [W1p.value_restrictL_ae hU₀ (W1p.compMeasurePreservingL hΦ hUV hΦl hM u),
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hU₀)
      (W1p.value_compMeasurePreservingL_ae hΦ hUV hΦl hM u),
    W1p.value_compMeasurePreservingL_ae hΦ hUV₀ (hΦl.mono hU₀) (fun x hx => hM x (hU₀ hx))
      (W1p.restrictL hV₀ u),
    hmp.quasiMeasurePreserving.ae (W1p.value_restrictL_ae hV₀ u)] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- **Zero boundary values are preserved.** For `p < ∞` and a proper map `Φ`, precomposition
with `Φ` maps `W^{1,p}_0(V)` into `W^{1,p}_0(U)`. -/
theorem W1p.compMeasurePreservingL_mem_w1p0Submodule (hp : p ≠ ∞) (hΦp : IsProperMap Φ)
    (hΦ : MeasurePreserving Φ μ ν) (hUV : (U : Set E) = Φ ⁻¹' V)
    (hΦl : LocallyLipschitzOn U Φ) (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) {u : W1p ν V p}
    (hu : u ∈ w1p0Submodule ν V p) :
    W1p.compMeasurePreservingL hΦ hUV hΦl hM u ∈ w1p0Submodule μ U p := by
  refine w1p0Submodule_subset_of_isClosed (p := p)
    ((w1p0Submodule μ U p).isClosed.preimage
      (W1p.compMeasurePreservingL hΦ hUV hΦl hM).continuous)
    (fun φ => ?_) hu
  -- A test function `φ` on `V` composed with `Φ` vanishes off the compact `Φ⁻¹(tsupport φ) ⊆ U`.
  have hK : IsCompact (Φ ⁻¹' tsupport φ) := hΦp.isCompact_preimage φ.hasCompactSupport.isCompact
  have hKU : Φ ⁻¹' tsupport φ ⊆ U := hUV ▸ preimage_mono φ.tsupport_subset
  refine W1p.mem_w1p0Submodule_of_isCompact hp hK hKU ?_
  filter_upwards [W1p.value_compMeasurePreservingL_ae (p := p) hΦ hUV hΦl hM _,
    (hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV).quasiMeasurePreserving.ae
      (testFunctionLp_apply_ae (mu := ν) p φ)] with x h1 h2 hxK
  rw [h1, W1p.value_ofTestFunctionₗ, h2]
  exact image_eq_zero_of_notMem_tsupport hxK

open scoped ContDiff Distributions in
/-- **Zero boundary values are preserved by smooth proper changes of variables.** If `Φ` is smooth
and proper, precomposition with `Φ` maps `W^{1,p}_0(V)` into `W^{1,p}_0(U)`, for every exponent:
the composite `φ ∘ Φ` of a test function is again a test function, so no mollification is needed
(compare `TauCeti.W1p.compMeasurePreservingL_mem_w1p0Submodule`, which needs `p < ∞`). -/
theorem W1p.compMeasurePreservingL_mem_w1p0Submodule_of_contDiff (hΦc : ContDiff ℝ ∞ Φ)
    (hΦp : IsProperMap Φ) (hΦ : MeasurePreserving Φ μ ν) (hUV : (U : Set E) = Φ ⁻¹' V)
    (hΦl : LocallyLipschitzOn U Φ) (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) {u : W1p ν V p}
    (hu : u ∈ w1p0Submodule ν V p) :
    W1p.compMeasurePreservingL hΦ hUV hΦl hM u ∈ w1p0Submodule μ U p := by
  refine w1p0Submodule_subset_of_isClosed (p := p)
    ((w1p0Submodule μ U p).isClosed.preimage
      (W1p.compMeasurePreservingL hΦ hUV hΦl hM).continuous)
    (fun φ => ?_) hu
  let ψ : 𝓓(U, ℝ) := φ.compOfIsProperMap hΦc.contDiffOn hΦp hUV.ge
  have heq : W1p.compMeasurePreservingL hΦ hUV hΦl hM (W1p.ofTestFunctionₗ ν V p φ) =
      W1p.ofTestFunctionₗ μ U p ψ := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_compMeasurePreservingL_ae (p := p) hΦ hUV hΦl hM _,
      (hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV).quasiMeasurePreserving.ae
        (testFunctionLp_apply_ae (mu := ν) p φ),
      testFunctionLp_apply_ae (mu := μ) p ψ] with x h1 h2 h3
    rw [h1, W1p.value_ofTestFunctionₗ, h2, W1p.value_ofTestFunctionₗ, h3,
      TestFunction.compOfIsProperMap_apply, Function.comp_apply]
  rw [Set.mem_preimage, heq]
  exact W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ

/-! ### Affine isometries -/

section AffineIsometry

variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
  [FiniteDimensional ℝ F'] [MeasurableSpace F'] [BorelSpace F'] {U : Opens F} {V : Opens F'}

/-- **Rigid changes of variables in `W^{1,p}`.** Precomposition with an affine isometry `g` is a
bounded operator from `W^{1,p}(V)` to `W^{1,p}(U)` for `U = g⁻¹(V)`, of norm at most one
(`TauCeti.W1p.norm_compAffineIsometryEquivL_le`). -/
def W1p.compAffineIsometryEquivL (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V) :
    W1p volume V p →L[ℝ] W1p volume U p :=
  W1p.compMeasurePreservingL (M := 1) g.measurePreserving hUV
    g.lipschitzWith.locallyLipschitz.locallyLipschitzOn
    fun x _ => g.norm_fderiv_le x

/-- The value of `u ∘ g` is the composition of the value of `u` with `g`. -/
theorem W1p.value_compAffineIsometryEquivL_ae (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V)
    (u : W1p volume V p) :
    W1p.value (W1p.compAffineIsometryEquivL g hUV u) =ᵐ[volume.restrict U]
      fun x => W1p.value u (g x) :=
  W1p.value_compMeasurePreservingL_ae _ _ _ _ u

/-- Precomposition with an affine isometry preserves almost-everywhere nonnegativity of the
value: if `u ≥ 0` almost everywhere on `V`, then `u ∘ g ≥ 0` almost everywhere on `U`. -/
theorem W1p.value_compAffineIsometryEquivL_ae_nonneg (g : F ≃ᵃⁱ[ℝ] F')
    (hUV : (U : Set F) = g ⁻¹' V) {u : W1p volume V p}
    (hu : ∀ᵐ y ∂volume.restrict V, 0 ≤ W1p.value u y) :
    ∀ᵐ x ∂volume.restrict U, 0 ≤ W1p.value (W1p.compAffineIsometryEquivL g hUV u) x :=
  W1p.value_compMeasurePreservingL_ae_nonneg _ _ _ _ hu

/-- The weak gradient of `u ∘ g` is the gradient of `u` at `g x`, pulled back by the inverse of
the linear part of `g`. -/
theorem W1p.gradient_compAffineIsometryEquivL_ae (g : F ≃ᵃⁱ[ℝ] F')
    (hUV : (U : Set F) = g ⁻¹' V) (u : W1p volume V p) :
    W1p.gradient (W1p.compAffineIsometryEquivL g hUV u) =ᵐ[volume.restrict U]
      fun x => g.linearIsometryEquiv.symm (W1p.gradient u (g x)) := by
  filter_upwards [W1p.gradient_compMeasurePreservingL_ae (p := p) (M := 1) g.measurePreserving hUV
    g.lipschitzWith.locallyLipschitz.locallyLipschitzOn
    (fun x _ => g.norm_fderiv_le x) u] with x hx
  -- The derivative of `g` is its linear part, whose adjoint is its inverse.
  have hg : ⇑g = fun y => g.linearIsometryEquiv y + g 0 := funext fun y => by
    simpa using g.map_vadd 0 y
  have hfderiv : fderiv ℝ g x = (g.linearIsometryEquiv : F →L[ℝ] F') := by
    rw [hg]
    exact ((g.linearIsometryEquiv : F →L[ℝ] F').hasFDerivAt.add_const _).fderiv
  rw [W1p.compAffineIsometryEquivL, hx, hfderiv, LinearIsometryEquiv.adjoint_eq_symm]
  simp

/-- Precomposition with an affine isometry does not increase the `W^{1,p}` norm. -/
theorem W1p.norm_compAffineIsometryEquivL_le (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V)
    (u : W1p volume V p) : ‖W1p.compAffineIsometryEquivL g hUV u‖ ≤ ‖u‖ := by
  rw [W1p.compAffineIsometryEquivL]
  refine (ContinuousLinearMap.le_of_opNorm_le _ ?_ u).trans_eq (one_mul _)
  simpa using W1p.norm_compMeasurePreservingL_le (p := p) (M := 1) g.measurePreserving hUV
    g.lipschitzWith.locallyLipschitz.locallyLipschitzOn
    fun x _ => g.norm_fderiv_le x

/-- Precomposition with an affine isometry preserves the `Lᵖ` norm of the weak gradient. -/
@[simp] theorem W1p.norm_gradient_compAffineIsometryEquivL (g : F ≃ᵃⁱ[ℝ] F')
    (hUV : (U : Set F) = g ⁻¹' V) (u : W1p volume V p) :
    ‖W1p.gradient (W1p.compAffineIsometryEquivL g hUV u)‖ = ‖W1p.gradient u‖ := by
  have hmp := g.measurePreserving.restrict_of_preimage_eq V.isOpen.measurableSet hUV
  have hm : AEStronglyMeasurable (fun x => W1p.gradient u (g x)) (volume.restrict (U : Set F)) :=
    (Lp.aestronglyMeasurable _).comp_measurePreserving hmp
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) hm
    ((W1p.gradient_compAffineIsometryEquivL_ae g hUV u).mono fun x hx => by
      rw [hx, LinearIsometryEquiv.norm_map])]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmp)

/-- Precomposition with an affine isometry preserves the `Lᵖ` norm of the value. -/
@[simp] theorem W1p.norm_value_compAffineIsometryEquivL (g : F ≃ᵃⁱ[ℝ] F')
    (hUV : (U : Set F) = g ⁻¹' V) (u : W1p volume V p) :
    ‖W1p.value (W1p.compAffineIsometryEquivL g hUV u)‖ = ‖W1p.value u‖ := by
  have hmp := g.measurePreserving.restrict_of_preimage_eq V.isOpen.measurableSet hUV
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (W1p.value_compAffineIsometryEquivL_ae g hUV u)]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmp)

/-- Precomposition with an affine isometry preserves the `Lᵖ` distance of the value from a
constant: `‖u ∘ g - c‖_{Lᵖ(U)} = ‖u - c‖_{Lᵖ(V)}`. -/
theorem W1p.eLpNorm_value_compAffineIsometryEquivL_sub (g : F ≃ᵃⁱ[ℝ] F')
    (hUV : (U : Set F) = g ⁻¹' V) (u : W1p volume V p) (c : ℝ) :
    eLpNorm (fun x => W1p.value (W1p.compAffineIsometryEquivL g hUV u) x - c) p
        (volume.restrict U) =
      eLpNorm (fun y => W1p.value u y - c) p (volume.restrict V) := by
  have hmp := g.measurePreserving.restrict_of_preimage_eq V.isOpen.measurableSet hUV
  have h : (fun x => W1p.value (W1p.compAffineIsometryEquivL g hUV u) x - c) =ᵐ[volume.restrict U]
      (fun y => W1p.value u y - c) ∘ g :=
    (W1p.value_compAffineIsometryEquivL_ae g hUV u).mono fun x hx => by
      simp only [hx, Function.comp_apply]
  rw [eLpNorm_congr_ae h]
  exact eLpNorm_comp_measurePreserving ((Lp.aestronglyMeasurable _).sub aestronglyMeasurable_const)
    hmp

/-- Precomposition with an affine isometry preserves means: for `S ⊆ V`, the mean of `u ∘ g` over
`g⁻¹(S)` is the mean of `u` over `S`. -/
theorem W1p.setAverage_value_compAffineIsometryEquivL (g : F ≃ᵃⁱ[ℝ] F')
    (hUV : (U : Set F) = g ⁻¹' V) (u : W1p volume V p) {S : Set F'} (hS : S ⊆ V) :
    ⨍ x in g ⁻¹' S, W1p.value (W1p.compAffineIsometryEquivL g hUV u) x =
      ⨍ y in S, W1p.value u y := by
  have hSU : g ⁻¹' S ⊆ U := hUV ▸ preimage_mono hS
  rw [average_congr (ae_restrict_of_ae_restrict_of_subset hSU
    (W1p.value_compAffineIsometryEquivL_ae g hUV u))]
  exact setAverage_comp_preimage_of_map_eq_smul (e := g.toHomeomorph.toMeasurableEquiv)
    (by rw [one_smul]; exact g.measurePreserving.map_eq) one_ne_zero ENNReal.one_ne_top _ S

/-- Rigid changes of coordinates preserve zero Sobolev boundary values. -/
theorem W1p.compAffineIsometryEquivL_mem_w1p0Submodule
    (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V) {u : W1p volume V p}
    (hu : u ∈ w1p0Submodule volume V p) :
    W1p.compAffineIsometryEquivL g hUV u ∈ w1p0Submodule volume U p := by
  rw [W1p.compAffineIsometryEquivL]
  exact W1p.compMeasurePreservingL_mem_w1p0Submodule_of_contDiff (Φ := ⇑g)
    g.toAffineIsometry.toContinuousAffineMap.contDiff g.toHomeomorph.isProperMap _ _ _ _ hu

/-- Precomposition with `g.symm` undoes precomposition with `g`: `(u ∘ g) ∘ g⁻¹ = u`. -/
@[simp] theorem W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL (g : F ≃ᵃⁱ[ℝ] F')
    (hUV : (U : Set F) = g ⁻¹' V) (hVU : (V : Set F') = g.symm ⁻¹' U) (u : W1p volume V p) :
    W1p.compAffineIsometryEquivL g.symm hVU (W1p.compAffineIsometryEquivL g hUV u) = u :=
  W1p.compMeasurePreservingL_compMeasurePreservingL _ _ _ _ _ _ _ _
    (fun x _ => g.apply_symm_apply x) u

/-- Precomposition with an affine isometry commutes with restriction: for `U = g⁻¹(V)` and
`U₀ = g⁻¹(V₀)` with `U₀ ⊆ U`, `V₀ ⊆ V`, restricting `u ∘ g` to `U₀` gives `(u|_{V₀}) ∘ g`. -/
theorem W1p.restrictL_compAffineIsometryEquivL (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V)
    {U₀ : Opens F} {V₀ : Opens F'} (hU₀ : U₀ ≤ U) (hV₀ : V₀ ≤ V)
    (hUV₀ : (U₀ : Set F) = g ⁻¹' V₀) (u : W1p volume V p) :
    W1p.restrictL hU₀ (W1p.compAffineIsometryEquivL g hUV u) =
      W1p.compAffineIsometryEquivL g hUV₀ (W1p.restrictL hV₀ u) :=
  W1p.restrictL_compMeasurePreservingL _ _ _ _ hU₀ hV₀ hUV₀ u

/-- **Zero boundary values are invariant under rigid changes of coordinates.** For
`U = g⁻¹(V)`, the function `u ∘ g` lies in `W^{1,p}_0(U)` exactly when `u` lies in
`W^{1,p}_0(V)`. -/
@[simp] theorem W1p.compAffineIsometryEquivL_mem_w1p0Submodule_iff
    (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V) {u : W1p volume V p} :
    W1p.compAffineIsometryEquivL g hUV u ∈ w1p0Submodule volume U p ↔
      u ∈ w1p0Submodule volume V p := by
  have hVU : (V : Set F') = g.symm ⁻¹' U :=
    hUV ▸ (g.toHomeomorph.toEquiv.symm_preimage_preimage V).symm
  refine ⟨fun hu => ?_, W1p.compAffineIsometryEquivL_mem_w1p0Submodule g hUV⟩
  rw [← W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL g hUV hVU u]
  exact W1p.compAffineIsometryEquivL_mem_w1p0Submodule g.symm hVU hu

/-- **Rellich compactness is invariant under rigid changes of coordinates.** For `U = g⁻¹(V)`, if
the value map `W^{1,p}(V) → Lᵖ(V)` is a compact operator, so is `W^{1,p}(U) → Lᵖ(U)`: the value
of `u` is the value of `u ∘ g⁻¹` composed with `g`. -/
theorem W1p.isCompactOperator_valueL_of_affineIsometryEquiv (g : F ≃ᵃⁱ[ℝ] F')
    (hUV : (U : Set F) = g ⁻¹' V)
    (hK : IsCompactOperator (W1p.valueL (mu := volume) (Omega := V) (p := p))) :
    IsCompactOperator (W1p.valueL (mu := volume) (Omega := U) (p := p)) := by
  have hVU : (V : Set F') = g.symm ⁻¹' U :=
    hUV ▸ (g.toHomeomorph.toEquiv.symm_preimage_preimage V).symm
  have hmp := g.measurePreserving.restrict_of_preimage_eq V.isOpen.measurableSet hUV
  let C : Lp ℝ p (volume.restrict (V : Set F')) →L[ℝ] Lp ℝ p (volume.restrict (U : Set F)) :=
    (Lp.compMeasurePreservingₗᵢ ℝ g hmp).toContinuousLinearMap
  convert (hK.clm_comp C).comp_clm (W1p.compAffineIsometryEquivL g.symm hVU) using 1
  ext1 u
  refine Lp.ext ?_
  have hv := hmp.quasiMeasurePreserving.ae_eq_comp
    (W1p.value_compAffineIsometryEquivL_ae g.symm hVU u)
  filter_upwards [Lp.coeFn_compMeasurePreserving
    (W1p.value (W1p.compAffineIsometryEquivL g.symm hVU u)) hmp, hv] with x h1 h2
  simp only [Function.comp_apply, W1p.valueL_apply, C, LinearIsometry.coe_toContinuousLinearMap,
    Lp.compMeasurePreservingₗᵢ_apply] at h1 h2 ⊢
  rw [h1, h2, AffineIsometryEquiv.symm_apply_apply]

open scoped Distributions Gradient in
/-- **The Dirichlet pairing under a linear isometry.** For a linear isometry equivalence `e` and
`U = e⁻¹(V)`, pairing the gradient of `u ∘ e` with the gradient of a test function `φ` on `U` is
the same as pairing the gradient of `u` with the gradient of the transported test function
`φ ∘ e⁻¹` on `V`. -/
theorem W1p.setIntegral_inner_gradient_compAffineIsometryEquivL (e : F ≃ₗᵢ[ℝ] F')
    (hUV : (U : Set F) = e ⁻¹' V) (u : W1p volume V p) (φ : 𝓓(U, ℝ)) :
    ∫ y in U, ⟪W1p.gradient (W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv hUV u) y,
      ∇ (φ : F → ℝ) y⟫_ℝ =
      ∫ x in V, ⟪W1p.gradient u x, ∇ (e.toContinuousLinearEquiv.transportTestFunction ℝ
        (mapsTo_iff_subset_preimage.2 hUV.subset) φ : F' → ℝ) x⟫_ℝ := by
  set ψ := e.toContinuousLinearEquiv.transportTestFunction ℝ
    (mapsTo_iff_subset_preimage.2 hUV.subset) φ with hψ
  -- Pointwise, both integrands are `Dφ(y) (e⁻¹ ∇u(e y))`.
  have hpt : ∀ y, ⟪e.symm (W1p.gradient u (e y)), ∇ (φ : F → ℝ) y⟫_ℝ =
      ⟪W1p.gradient u (e y), ∇ (ψ : F' → ℝ) (e y)⟫_ℝ := fun y => by
    rw [real_inner_comm, inner_gradient_left, real_inner_comm, inner_gradient_left, hψ,
      ContinuousLinearEquiv.fderiv_transportTestFunction]
    simp
  calc ∫ y in U, ⟪W1p.gradient (W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv hUV u) y,
        ∇ (φ : F → ℝ) y⟫_ℝ
      = ∫ y in e ⁻¹' V, ⟪W1p.gradient u (e y), ∇ (ψ : F' → ℝ) (e y)⟫_ℝ := by
        rw [← hUV]
        refine integral_congr_ae ?_
        filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv hUV u]
          with y hy
        rw [hy, ← hpt]
        simp
    _ = ∫ x in V, ⟪W1p.gradient u x, ∇ (ψ : F' → ℝ) x⟫_ℝ :=
        e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
          (fun x => ⟪W1p.gradient u x, ∇ (ψ : F' → ℝ) x⟫_ℝ) _

open scoped Distributions Gradient in
/-- **Poisson's equation under a linear isometry.** For a linear isometry equivalence `e` and
`U = e⁻¹(V)`, if `u` solves `-Δu = f` weakly on `V`, that is `∫_V ⟪∇u, ∇ψ⟫ = ∫_V f ψ` for every
test function `ψ` on `V`, then `u ∘ e` solves `-Δ(u ∘ e) = f ∘ e` weakly on `U`. -/
theorem W1p.setIntegral_inner_gradient_compAffineIsometryEquivL_eq_setIntegral_mul
    (e : F ≃ₗᵢ[ℝ] F') (hUV : (U : Set F) = e ⁻¹' V) (u : W1p volume V p) {f : F' → ℝ}
    (hu : ∀ ψ : 𝓓(V, ℝ),
      ∫ x in V, ⟪W1p.gradient u x, ∇ (ψ : F' → ℝ) x⟫_ℝ = ∫ x in V, f x * ψ x)
    (φ : 𝓓(U, ℝ)) :
    ∫ y in U, ⟪W1p.gradient (W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv hUV u) y,
      ∇ (φ : F → ℝ) y⟫_ℝ = ∫ y in U, f (e y) * φ y := by
  rw [W1p.setIntegral_inner_gradient_compAffineIsometryEquivL, hu,
    ← e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding]
  simp [hUV]

/-- **`Lˢ` bounds on the values are invariant under rigid changes of coordinates.** For
`U = g⁻¹(V)`, if `‖v‖_{Lˢ(V)} ≤ C ‖v‖_{W^{1,p}(V)}` for every `v ∈ W^{1,p}(V)`, then
`‖u‖_{Lˢ(U)} ≤ C ‖u‖_{W^{1,p}(U)}` for every `u ∈ W^{1,p}(U)`: the value of `u` is the value of
`u ∘ g⁻¹` composed with `g`, and precomposition with `g⁻¹` does not increase the norm. -/
theorem W1p.eLpNorm_value_le_of_affineIsometryEquiv (g : F ≃ᵃⁱ[ℝ] F')
    (hUV : (U : Set F) = g ⁻¹' V) {s : ℝ≥0∞} {C : ℝ≥0∞}
    (hC : ∀ v : W1p volume V p, eLpNorm (W1p.value v) s (volume.restrict (V : Set F')) ≤ C * ‖v‖ₑ)
    (u : W1p volume U p) :
    eLpNorm (W1p.value u) s (volume.restrict (U : Set F)) ≤ C * ‖u‖ₑ := by
  have hVU : (V : Set F') = g.symm ⁻¹' U :=
    hUV ▸ (g.toHomeomorph.toEquiv.symm_preimage_preimage V).symm
  have hmp := g.symm.measurePreserving.restrict_of_preimage_eq U.isOpen.measurableSet hVU
  calc eLpNorm (W1p.value u) s (volume.restrict (U : Set F))
      = eLpNorm (W1p.value u ∘ g.symm) s (volume.restrict (V : Set F')) :=
        (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmp).symm
    _ = eLpNorm (W1p.value (W1p.compAffineIsometryEquivL g.symm hVU u)) s
          (volume.restrict (V : Set F')) :=
        eLpNorm_congr_ae (W1p.value_compAffineIsometryEquivL_ae g.symm hVU u).symm
    _ ≤ C * ‖W1p.compAffineIsometryEquivL g.symm hVU u‖ₑ := hC _
    _ ≤ C * ‖u‖ₑ := by
        gcongr
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (W1p.norm_compAffineIsometryEquivL_le g.symm hVU u)

end AffineIsometry

end TauCeti
