/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import TauCeti.Analysis.Sobolev.VectorD1p.Embedding
public import TauCeti.Analysis.Sobolev.WeakDeriv.PointwiseNorm
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# The covariant derivative on the homogeneous Sobolev space

Let `ρ : U → V → V` be a bounded bilinear map, for example the bracket of a Lie algebra
`U = V = 𝔤`, and let `A` be a potential on `E`, a field of linear maps `A x : E → U`. The covariant
derivative of `B : E → V` is

`(D_A B)(x) e = (∇B)(x) e + ρ (A x e) (B x)`, that is `D_j B = ∂_j B + [A_j, B]`.

This file defines `D_A` for `A ∈ Lʳ` as a bounded map from the homogeneous Sobolev space
`D^{1,p}(E; V) = {B ∈ L^q : ∇B ∈ Lᵖ}` (`TauCeti.VectorD1p`) to `Lᵖ`, where `1/r + 1/q = 1/p`. If `q`
is the Sobolev conjugate of `p`, then `r` is the dimension of `E`; in dimension four with `p = 2`,
`q = r = 4`, and `D_A` maps `\dot H^1` to `L²` for every potential in `L⁴`.

If `V` is an inner product space and every `ρ u` is skew, `⟪ρ u v, v⟫ = 0`, then `D_A` has the same
effect on the length `|B|` as the derivative, `∂_j |B| = ⟪B, D_j B⟫ / |B|`. This gives the
**covariant diamagnetic inequality** `|∇|B|| ≤ |D_A B|`. With the Sobolev inequality for the real
function `|B|` it bounds `B` by `D_A B` alone, for potentials of any size:

`‖B‖_q ≤ C ‖D_A B‖_p` and `‖∇B‖_p ≤ (1 + C ‖ρ‖ ‖A‖_r) ‖D_A B‖_p`.

## Main declarations

* `ContinuousLinearMap.covariantDerivL`: the covariant derivative as a bounded map
  `D^{1,p}(E; V) → Lᵖ`, with its pointwise formula
  `ContinuousLinearMap.ae_covariantDerivL_apply` and the bound
  `ContinuousLinearMap.norm_covariantDerivL_apply_le`.
* `ContinuousLinearMap.covariantDerivL_compVectorD1pL`: covariance under constant linear maps.
* `TauCeti.hasWeakFDerivOn_norm_valueTopL_covariantDerivL`: the weak derivative of `|B|` is
  `⟪B, D_A B⟫ / |B|`.
* `TauCeti.exists_valueTopL_ae_eq_norm_and_norm_weakFDerivTopL_le_norm_covariantDerivL`: the
  covariant diamagnetic inequality.
* `TauCeti.norm_valueTopL_le_mul_norm_covariantDerivL`,
  `TauCeti.norm_weakFDerivTopL_le_mul_norm_covariantDerivL` and
  `TauCeti.norm_le_mul_norm_covariantDerivL`: the bounds of `B` by `D_A B`.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436 (2022),
  [arXiv:1709.08599](https://arxiv.org/abs/1709.08599), Section 4.
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory Module TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal

namespace TauCeti

/-! ### The covariant derivative -/

section Definition

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {r q p : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)] [Fact (1 ≤ p)] [ENNReal.HolderTriple r q p]

/-- The **covariant derivative** `D_A B = ∇B + ρ(A, B)` of `B ∈ D^{1,p}(E; V)` for a potential
`A ∈ Lʳ(E; E →L[ℝ] U)` acting through the bilinear map `ρ`, where `1/r + 1/q = 1/p`. In coordinates
it is `D_j B = ∂_j B + ρ(A_j, B)`. -/
def _root_.ContinuousLinearMap.covariantDerivL (ρ : U →L[ℝ] V →L[ℝ] V) (A : Lp (E →L[ℝ] U) r μ) :
    VectorD1p μ ⊤ V q p →L[ℝ] Lp (E →L[ℝ] V) p μ :=
  VectorD1p.weakFDerivTopL μ V q p +
    ((precompL E ρ).holderL μ r q p A).comp (VectorD1p.valueTopL μ V q p)

variable (ρ : U →L[ℝ] V →L[ℝ] V) (A A' : Lp (E →L[ℝ] U) r μ) (B : VectorD1p μ ⊤ V q p)

/-- The covariant derivative is the sum of the weak derivative and the class of
`x ↦ ρ(A x ·, B x)`. -/
theorem _root_.ContinuousLinearMap.covariantDerivL_apply :
    covariantDerivL ρ A B = VectorD1p.weakFDerivTopL μ V q p B +
      (precompL E ρ).holder p A (VectorD1p.valueTopL μ V q p B) := by
  rw [covariantDerivL, add_apply, comp_apply, holderL_apply_apply]

/-- The covariant derivative at almost every point, as a linear map. -/
theorem _root_.ContinuousLinearMap.ae_covariantDerivL :
    ∀ᵐ x ∂μ, covariantDerivL ρ A B x = VectorD1p.weakFDerivTopL μ V q p B x +
      precompL E ρ (A x) (VectorD1p.valueTopL μ V q p B x) := by
  rw [covariantDerivL_apply]
  filter_upwards [Lp.coeFn_add (VectorD1p.weakFDerivTopL μ V q p B)
      ((precompL E ρ).holder p A (VectorD1p.valueTopL μ V q p B)),
    (precompL E ρ).coeFn_holder (r := p) A (VectorD1p.valueTopL μ V q p B)] with x h₁ h₂
  rw [h₁, Pi.add_apply, h₂]

/-- **The formula for the covariant derivative**: at almost every `x`,
`(D_A B)(x) e = (∇B)(x) e + ρ (A x e) (B x)` for every direction `e`. -/
theorem _root_.ContinuousLinearMap.ae_covariantDerivL_apply :
    ∀ᵐ x ∂μ, ∀ e, covariantDerivL ρ A B x e = VectorD1p.weakFDerivTopL μ V q p B x e +
      ρ (A x e) (VectorD1p.valueTopL μ V q p B x) := by
  filter_upwards [ae_covariantDerivL ρ A B] with x hx e
  rw [hx, add_apply, precompL_apply]

/-- For the zero potential the covariant derivative is the weak derivative. -/
@[simp]
theorem _root_.ContinuousLinearMap.covariantDerivL_zero :
    covariantDerivL ρ (0 : Lp (E →L[ℝ] U) r μ) = VectorD1p.weakFDerivTopL μ V q p := by
  rw [covariantDerivL, map_zero, zero_comp, add_zero]

/-- Changing the potential by `A'` changes `D_A B` by `ρ(A', B)`. -/
theorem _root_.ContinuousLinearMap.covariantDerivL_add_left_apply :
    covariantDerivL ρ (A + A') B = covariantDerivL ρ A B +
      (precompL E ρ).holder p A' (VectorD1p.valueTopL μ V q p B) := by
  rw [covariantDerivL_apply, covariantDerivL_apply, holder_add_left, add_assoc]

/-- **The covariant derivative is bounded** from `D^{1,p}(E; V)` to `Lᵖ`:
`‖D_A B‖_p ≤ (1 + ‖ρ‖ ‖A‖_r) ‖B‖`. -/
theorem _root_.ContinuousLinearMap.norm_covariantDerivL_apply_le :
    ‖covariantDerivL ρ A B‖ ≤ (1 + ‖ρ‖ * ‖A‖) * ‖B‖ := by
  rw [covariantDerivL_apply, add_mul, one_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((ρ.norm_holder_precompL_le A _).trans ?_))
  · rw [VectorD1p.norm_weakFDerivTopL]
    exact VectorD1p.norm_weakFDerivL_le B
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [VectorD1p.norm_valueTopL]
    exact VectorD1p.norm_valueL_le B

/-- The operator norm of the covariant derivative is at most `1 + ‖ρ‖ ‖A‖_r`. -/
theorem _root_.ContinuousLinearMap.norm_covariantDerivL_le :
    ‖(covariantDerivL ρ A : VectorD1p μ ⊤ V q p →L[ℝ] Lp (E →L[ℝ] V) p μ)‖ ≤
      1 + ‖ρ‖ * ‖A‖ :=
  opNorm_le_bound _ (by positivity) (norm_covariantDerivL_apply_le ρ A)

/-- The weak derivative is bounded by the covariant derivative and the zeroth-order term:
`‖∇B‖_p ≤ ‖D_A B‖_p + ‖ρ‖ ‖A‖_r ‖B‖_q`. -/
theorem _root_.ContinuousLinearMap.norm_weakFDerivTopL_le_norm_covariantDerivL_add :
    ‖VectorD1p.weakFDerivTopL μ V q p B‖ ≤
      ‖covariantDerivL ρ A B‖ + ‖ρ‖ * ‖A‖ * ‖VectorD1p.valueTopL μ V q p B‖ := by
  have h : VectorD1p.weakFDerivTopL μ V q p B = covariantDerivL ρ A B -
      (precompL E ρ).holder p A (VectorD1p.valueTopL μ V q p B) := by
    rw [covariantDerivL_apply, add_sub_cancel_right]
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (ρ.norm_holder_precompL_le A _))

/-- **Covariance under constant linear maps.** If `L (ρ u v) = ρ' (M u) (L v)`, then
`D_{M A} (L B) = L (D_A B)`. For `ρ = ρ'` the bracket of a Lie algebra and `M = L = Ad(g)`, this is
covariance under a constant gauge transformation. -/
theorem _root_.ContinuousLinearMap.covariantDerivL_compVectorD1pL {U' V' : Type*}
    [NormedAddCommGroup U'] [NormedSpace ℝ U'] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [CompleteSpace V'] {ρ' : U' →L[ℝ] V' →L[ℝ] V'}
    {M : U →L[ℝ] U'} {L : V →L[ℝ] V'} (hL : ∀ u v, L (ρ u v) = ρ' (M u) (L v)) :
    covariantDerivL ρ' ((compL ℝ E U U' M).compLp A) (L.compVectorD1pL μ ⊤ q p B) =
      (compL ℝ E V V' L).compLp (covariantDerivL ρ A B) := by
  have h := ae_covariantDerivL_apply ρ' ((compL ℝ E U U' M).compLp A) (L.compVectorD1pL μ ⊤ q p B)
  rw [valueTopL_compVectorD1pL, weakFDerivTopL_compVectorD1pL] at h
  refine Lp.ext ?_
  filter_upwards [h, ae_covariantDerivL_apply ρ A B,
    (compL ℝ E V V' L).coeFn_compLp (covariantDerivL ρ A B),
    (compL ℝ E U U' M).coeFn_compLp A,
    L.coeFn_compLp (VectorD1p.valueTopL μ V q p B),
    (compL ℝ E V V' L).coeFn_compLp (VectorD1p.weakFDerivTopL μ V q p B)]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  ext e
  simp only [h₁ e, h₃, h₄, h₅, h₆, compL_apply, comp_apply, h₂ e, map_add, hL]

end Definition

section TestFunction

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {r q p : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)] [Fact (1 ≤ p)] [ENNReal.HolderTriple r q p]

/-- On a test function `φ` the covariant derivative is `x ↦ ∇φ(x) + ρ(A x ·, φ x)`. -/
theorem _root_.ContinuousLinearMap.ae_covariantDerivL_ofTestFunctionₗ (ρ : U →L[ℝ] V →L[ℝ] V)
    (A : Lp (E →L[ℝ] U) r μ) (φ : 𝓓((⊤ : Opens E), V)) :
    ∀ᵐ x ∂μ, ∀ e, covariantDerivL ρ A (VectorD1p.ofTestFunctionₗ μ ⊤ V q p φ) x e =
      fderiv ℝ (φ : E → V) x e + ρ (A x e) (φ x) := by
  have h := ae_covariantDerivL_apply ρ A (VectorD1p.ofTestFunctionₗ μ ⊤ V q p φ)
  rw [VectorD1p.valueTopL_ofTestFunctionₗ, VectorD1p.weakFDerivTopL_ofTestFunctionₗ] at h
  filter_upwards [h, TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := q) (ν := μ) φ,
    TestFunction.coeFn_ambientToLp_fderivCLM (p := p) (ν := μ) (k := ⊤) le_top φ]
    with x h₁ h₂ h₃ e
  rw [h₁ e, h₂, h₃]

end TestFunction

/-! ### The covariant diamagnetic inequality -/

section Diamagnetic

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E}
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {r q p : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)] [Fact (1 ≤ p)] [ENNReal.HolderTriple r q p]
  {ρ : U →L[ℝ] V →L[ℝ] V}

/-- If every `ρ u` is skew, then `⟪B, D_A B⟫ = ⟪B, ∇B⟫`: the potential does not contribute to the
component of the covariant derivative along `B`. -/
theorem ae_innerSL_comp_covariantDerivL [IsFiniteMeasureOnCompacts μ]
    (hρ : ∀ u v, ⟪ρ u v, v⟫_ℝ = 0) (A : Lp (E →L[ℝ] U) r μ) (B : VectorD1p μ ⊤ V q p) :
    ∀ᵐ x ∂μ, (innerSL ℝ (VectorD1p.valueTopL μ V q p B x)).comp (covariantDerivL ρ A B x) =
      (innerSL ℝ (VectorD1p.valueTopL μ V q p B x)).comp
        (VectorD1p.weakFDerivTopL μ V q p B x) := by
  filter_upwards [ae_covariantDerivL_apply ρ A B] with x hx
  ext e
  rw [comp_apply, comp_apply, innerSL_apply_apply, innerSL_apply_apply, hx e, inner_add_right,
    real_inner_comm (ρ _ _), hρ, add_zero]

variable [μ.IsAddHaarMeasure]

/-- **The derivative of `|B|` through the covariant derivative.** If every `ρ u` is skew, then `|B|`
has the weak derivative `⟪B, D_A B⟫ / |B|`, read as `0` where `B = 0`. In coordinates,
`∂_j |B| = ⟪B, D_j B⟫ / |B|`. -/
theorem hasWeakFDerivOn_norm_valueTopL_covariantDerivL (hρ : ∀ u v, ⟪ρ u v, v⟫_ℝ = 0)
    (A : Lp (E →L[ℝ] U) r μ) (B : VectorD1p μ ⊤ V q p) :
    HasWeakFDerivOn μ ⊤ (fun x ↦ ‖VectorD1p.valueTopL μ V q p B x‖) fun x ↦
      (‖VectorD1p.valueTopL μ V q p B x‖⁻¹ • innerSL ℝ (VectorD1p.valueTopL μ V q p B x)).comp
        (covariantDerivL ρ A B x) := by
  refine (VectorD1p.hasWeakFDerivOn_top B).norm.congr_ae_deriv (ae_restrict_of_ae ?_)
  filter_upwards [ae_innerSL_comp_covariantDerivL hρ A B] with x hx
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp, hx]

/-- **The covariant diamagnetic inequality** `|∇|B|| ≤ |D_A B|`. If every `ρ u` is skew and
`B ∈ D^{1,p}(E; V)`, then `|B|` is an element `w` of `D^{1,p}(E; ℝ)`, and
`‖∇w(x)‖ ≤ ‖(D_A B)(x)‖` at almost every `x`. -/
theorem exists_valueTopL_ae_eq_norm_and_norm_weakFDerivTopL_le_norm_covariantDerivL
    (hρ : ∀ u v, ⟪ρ u v, v⟫_ℝ = 0) (A : Lp (E →L[ℝ] U) r μ) (B : VectorD1p μ ⊤ V q p) :
    ∃ w : VectorD1p μ ⊤ ℝ q p,
      (∀ᵐ x ∂μ, VectorD1p.valueTopL μ ℝ q p w x = ‖VectorD1p.valueTopL μ V q p B x‖) ∧
        ∀ᵐ x ∂μ, ‖VectorD1p.weakFDerivTopL μ ℝ q p w x‖ ≤ ‖covariantDerivL ρ A B x‖ := by
  have h := hasWeakFDerivOn_norm_valueTopL_covariantDerivL hρ A B
  -- The derivative of `|B|` is in `Lᵖ`, being dominated by `D_A B`.
  have hmeas := h.locallyIntegrableOn_deriv.aestronglyMeasurable
  rw [Measure.restrict_coe_opens_top] at hmeas
  have hD := (Lp.memLp (covariantDerivL ρ A B)).of_le hmeas
    (.of_forall fun x ↦ norm_inv_smul_innerSL_comp_le _ _)
  have hB : MemLp (fun x ↦ ‖VectorD1p.valueTopL μ V q p B x‖) q μ := (Lp.memLp _).norm
  have h' : HasWeakFDerivOn μ ⊤ (hB.toLp _) fun x ↦
      (‖VectorD1p.valueTopL μ V q p B x‖⁻¹ • innerSL ℝ (VectorD1p.valueTopL μ V q p B x)).comp
        (covariantDerivL ρ A B x) :=
    h.congr_ae (Filter.EventuallyEq.symm (ae_restrict_of_ae hB.coeFn_toLp))
  obtain ⟨w, hw⟩ := VectorD1p.mem_range_valueTopL_iff.2 ⟨_, hD, h'⟩
  refine ⟨w, by rw [hw]; exact hB.coeFn_toLp, ?_⟩
  have hw' := VectorD1p.hasWeakFDerivOn_top w
  rw [hw] at hw'
  filter_upwards [Measure.ae_le_ae_restrict_coe_opens_top (hw'.ae_eq h')] with x hx
  rw [hx]
  exact norm_inv_smul_innerSL_comp_le _ _

end Diamagnetic

/-! ### Bounds by the covariant derivative -/

section Sobolev

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {r q p : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)] [Fact (1 ≤ p)] [ENNReal.HolderTriple r q p]
  {ρ : U →L[ℝ] V →L[ℝ] V}

/-- **The Sobolev inequality for the covariant derivative**: if every `ρ u` is skew and `q` is the
Sobolev conjugate of `p`, then `‖B‖_q ≤ C ‖D_A B‖_p`, where `C` is the constant of the Sobolev
inequality for real functions. It does not depend on the potential. -/
theorem norm_valueTopL_le_mul_norm_covariantDerivL (hρ : ∀ u v, ⟪ρ u v, v⟫_ℝ = 0) (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (A : Lp (E →L[ℝ] U) r μ)
    (B : VectorD1p μ ⊤ V q p) :
    ‖VectorD1p.valueTopL μ V q p B‖ ≤
      SNormLESNormFDerivOfEqConst ℝ μ p.toReal * ‖covariantDerivL ρ A B‖ := by
  obtain ⟨w, hw, hDw⟩ :=
    exists_valueTopL_ae_eq_norm_and_norm_weakFDerivTopL_le_norm_covariantDerivL hρ A B
  calc ‖VectorD1p.valueTopL μ V q p B‖ = ‖VectorD1p.valueTopL μ ℝ q p w‖ :=
        Lp.norm_eq_norm_of_ae_eq (hw.mono fun x hx ↦ by rw [hx, norm_norm])
    _ ≤ SNormLESNormFDerivOfEqConst ℝ μ p.toReal * ‖VectorD1p.weakFDerivTopL μ ℝ q p w‖ :=
        VectorD1p.norm_valueTopL_le_mul_norm_weakFDerivTopL hq hexp w
    _ ≤ SNormLESNormFDerivOfEqConst ℝ μ p.toReal * ‖covariantDerivL ρ A B‖ :=
        mul_le_mul_of_nonneg_left (Lp.norm_le_norm_of_ae_le hDw) (NNReal.coe_nonneg _)

/-- **The weak derivative is bounded by the covariant derivative**, with a constant linear in the
size of the potential: `‖∇B‖_p ≤ (1 + ‖ρ‖ ‖A‖_r C) ‖D_A B‖_p`. -/
theorem norm_weakFDerivTopL_le_mul_norm_covariantDerivL (hρ : ∀ u v, ⟪ρ u v, v⟫_ℝ = 0)
    (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (A : Lp (E →L[ℝ] U) r μ)
    (B : VectorD1p μ ⊤ V q p) :
    ‖VectorD1p.weakFDerivTopL μ V q p B‖ ≤
      (1 + ‖ρ‖ * ‖A‖ * SNormLESNormFDerivOfEqConst ℝ μ p.toReal) * ‖covariantDerivL ρ A B‖ :=
  calc ‖VectorD1p.weakFDerivTopL μ V q p B‖
      ≤ ‖covariantDerivL ρ A B‖ + ‖ρ‖ * ‖A‖ * ‖VectorD1p.valueTopL μ V q p B‖ :=
        norm_weakFDerivTopL_le_norm_covariantDerivL_add ρ A B
    _ ≤ ‖covariantDerivL ρ A B‖ + ‖ρ‖ * ‖A‖ *
          (SNormLESNormFDerivOfEqConst ℝ μ p.toReal * ‖covariantDerivL ρ A B‖) := by
        gcongr
        exact norm_valueTopL_le_mul_norm_covariantDerivL hρ hq hexp A B
    _ = (1 + ‖ρ‖ * ‖A‖ * SNormLESNormFDerivOfEqConst ℝ μ p.toReal) *
          ‖covariantDerivL ρ A B‖ := by ring

/-- **The norm of `D^{1,p}(E; V)` is bounded by the covariant derivative**:
`‖B‖ ≤ (C + 1 + ‖ρ‖ ‖A‖_r C) ‖D_A B‖_p`. The potential need not be small. -/
theorem norm_le_mul_norm_covariantDerivL (hρ : ∀ u v, ⟪ρ u v, v⟫_ℝ = 0) (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (A : Lp (E →L[ℝ] U) r μ)
    (B : VectorD1p μ ⊤ V q p) :
    ‖B‖ ≤ (SNormLESNormFDerivOfEqConst ℝ μ p.toReal + 1 +
      ‖ρ‖ * ‖A‖ * SNormLESNormFDerivOfEqConst ℝ μ p.toReal) * ‖covariantDerivL ρ A B‖ := by
  rw [VectorD1p.norm_eq, ← VectorD1p.norm_valueTopL, ← VectorD1p.norm_weakFDerivTopL, add_assoc,
    add_mul]
  exact add_le_add (norm_valueTopL_le_mul_norm_covariantDerivL hρ hq hexp A B)
    (norm_weakFDerivTopL_le_mul_norm_covariantDerivL hρ hq hexp A B)

end Sobolev

end TauCeti
