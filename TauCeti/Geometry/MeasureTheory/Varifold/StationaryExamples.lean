/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.LineVarifold
public import TauCeti.Geometry.MeasureTheory.Varifold.Stationary
import Mathlib.Analysis.Normed.Module.Span
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Measure.Subtype
import TauCeti.Topology.Algebra.Module.Trace
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Stationary varifolds: planes and constant plane fields

Let `E` be a finite-dimensional real inner product space. This file checks that a family of
`k`-varifolds carried by affine planes have vanishing first variation
`δV(X) = ∫ tr (P ∘ DX(x)) dV(x, P)` (`Euclidean.firstVariation`), that is, are stationary.

For a subspace `S`, `a ∈ E`, an additive Haar measure `ν` on `S`, an open `W ⊆ E` and a fixed
plane `P ∈ G(E, k)` contained in `S`, let `ρ` be the image of `ν` under `s ↦ a + s`. The varifold
`ρ⌞W ⊗ δ_P`, the image of `ρ` on `W` under `x ↦ (x, P)`, is stationary
(`Euclidean.firstVariation_map_affinePlane_eq_zero`). Since `X` vanishes off `W`, its first
variation is `∫_S tr (P ∘ DX(a + s)) dν(s) = ∫_S tr (Dg(s)) dν(s) = 0`, with
`g = P ∘ X ∘ (a + ·) : S → S` compactly supported, by the cyclicity of the trace.

* *An affine plane.* For `P = P_S`, the orthogonal projection onto a `k`-dimensional `S`, this is
  the varifold of the affine plane `a + S` in `W` with constant multiplicity. Multiplicity one is
  `ν = volume`; for `k = 1` this is the varifold of a line.
* *A measure with a constant plane field.* For `S = E`, `ρ` is any additive Haar measure `μ` on
  `E`, and `μ⌞W ⊗ δ_P` is stationary for every plane `P`
  (`Euclidean.firstVariation_map_prodMk_right_eq_zero`). For `k = dim E` the only plane is `E`,
  and this is the volume of `W`; for `E = ℝ²` and `k = 1` it is Lebesgue measure lifted with a
  constant line.

## Main results

* `Euclidean.firstVariation_map_affinePlane_eq_zero`: a Haar measure on an affine plane, with a
  constant plane field contained in it, is stationary.
* `Euclidean.firstVariation_map_prodMk_right_eq_zero`: a Haar measure with a constant plane field
  is stationary.
* `Euclidean.isStationary_lineVarifold`: a line carrying its own direction is stationary.
* `Euclidean.not_isStationary_verticalLift`: the vertical lift of a line along an orthogonal vector
  is not stationary.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §39.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Module
open scoped Distributions RealInnerProductSpace

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The tangential divergence along a map `P` with range in `S` is the trace on `S` of the
derivative of `g = P ∘ X ∘ (a + ·) : S → S`. -/
private theorem tangentialDivergence_eq_traceCLM_fderiv (S : Submodule ℝ E) {P : E →L[ℝ] E}
    (hP : ∀ x, P x ∈ S) {X : E → E} (hX : Differentiable ℝ X) (a : E) (s : S) :
    tangentialDivergence X (a + s) P = TauCeti.traceCLM ℝ S
      (fderiv ℝ (fun s : S => P.codRestrict S hP (X (a + s))) s) := by
  set Q := P.codRestrict S hP
  have hd : HasFDerivAt (fun s : S => Q (X (a + s))) (Q ∘L fderiv ℝ X (a + s) ∘L S.subtypeL) s :=
    Q.hasFDerivAt.comp s ((hX (a + s)).hasFDerivAt.comp s (S.subtypeL.hasFDerivAt.const_add a))
  -- Cyclicity of the trace moves the inclusion `S → E` from the left to the right.
  rw [hd.fderiv, tangentialDivergence_def, TauCeti.traceCLM_apply,
    ← P.subtypeL_comp_codRestrict S hP]
  simpa only [Q, ContinuousLinearMap.toLinearMap_comp, LinearMap.comp_assoc] using
    (LinearMap.trace_comp_comm' (S.subtypeL : S →ₗ[ℝ] E) (Q ∘L fderiv ℝ X (a + s))).symm

/-- **A plane field tangent to an affine plane is stationary.** For a subspace `S`, `a ∈ E`, an
additive Haar measure `ν` on `S`, an open set `W` and a plane `P ∈ G(E, k)` contained in `S`, the
varifold `ρ⌞W ⊗ δ_P`, where `ρ` is the image of `ν` under `s ↦ a + s`, has first variation zero.
With `P = P_S` and `k = dim S` this is the varifold of the affine plane `a + S` in `W` with
constant multiplicity; multiplicity one is `ν = volume`. -/
theorem firstVariation_map_affinePlane_eq_zero (S : Submodule ℝ E) (a : E) (ν : Measure S)
    [ν.IsAddHaarMeasure] (W : Opens E) (P : grassmannian ℝ E k)
    (hP : ∀ x, (P : E →L[ℝ] E) x ∈ S) :
    firstVariation (((ν.map fun s : S => a + (s : E)).comap ((↑) : W → E)).map
      fun x => (x, P)) = 0 := by
  -- `s ↦ a + s` is a closed embedding of `S` into `E`.
  have hg : Topology.IsClosedEmbedding fun s : S => a + (s : E) :=
    (Homeomorph.addLeft a).isClosedEmbedding.comp
      S.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal
  have := Measure.isFiniteMeasureOnCompacts_map_of_isProperMap ν hg.isProperMap
  ext X
  rw [firstVariation_map_apply _ (isClosed_singleton (x := P)).isProperMap_prodMk_right, zero_apply]
  refine (integral_subtype_comap W.isOpen.measurableSet
    (fun x => tangentialDivergence X x P)).trans ?_
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      tangentialDivergence_eq_zero_of_notMem_tsupport (fun h => hx (X.tsupport_subset h)) _,
    hg.measurableEmbedding.integral_map]
  have hX : Differentiable ℝ (X : E → E) := X.contDiff.differentiable one_ne_zero
  simp_rw [tangentialDivergence_eq_traceCLM_fderiv S hP hX a]
  -- `g = P ∘ X ∘ (a + ·)` is a compactly supported `C¹` map of `S`.
  set Q := (P : E →L[ℝ] E).codRestrict S hP
  have hgd : ContDiff ℝ 1 fun s : S => Q (X (a + s)) :=
    Q.contDiff.comp (X.contDiff.comp (contDiff_const.add S.subtypeL.contDiff))
  have hgc : HasCompactSupport fun s : S => Q (X (a + s)) :=
    (X.hasCompactSupport.comp_isClosedEmbedding hg).comp_left (map_zero _)
  rw [ContinuousLinearMap.integral_comp_comm _ ((hgd.continuous_fderiv one_ne_zero)
    |>.integrable_of_hasCompactSupport (hgc.fderiv (𝕜 := ℝ))),
    TauCeti.integral_fderiv_eq_zero_of_hasCompactSupport hgd hgc, map_zero]

/-- **A Haar measure with a constant plane field is stationary.** For an additive Haar measure `μ`,
an open set `W` and a plane `P ∈ G(E, k)`, the varifold `μ⌞W ⊗ δ_P` has first variation zero. -/
theorem firstVariation_map_prodMk_right_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    (W : Opens E) (P : grassmannian ℝ E k) :
    firstVariation ((μ.comap ((↑) : W → E)).map fun x => (x, P)) = 0 := by
  -- `μ` is the image of a Haar measure on `S = E` under `s ↦ 0 + s`.
  let e : E ≃L[ℝ] (⊤ : Submodule ℝ E) := Submodule.topEquiv.symm.toContinuousLinearEquiv
  have hμ : ((μ.map e).map fun s : (⊤ : Submodule ℝ E) => 0 + (s : E)) = μ := by
    rw [Measure.map_map (by fun_prop) e.continuous.measurable]
    convert Measure.map_id
    ext x
    simp [e]
  rw [← hμ]
  exact firstVariation_map_affinePlane_eq_zero ⊤ 0 (μ.map e) W P fun _ => trivial

/-! ### Lines -/

/-- **A line carrying its own direction is stationary.** -/
theorem isStationary_lineVarifold (a : E) {u : E} (hu : u ≠ 0) :
    IsStationary (lineVarifold a u (grassmannian.spanLine ℝ u hu)) := by
  -- The line is the image of a Haar measure on `ℝ ∙ u` under `s ↦ a + s`.
  let e := ContinuousLinearEquiv.toSpanNonzeroSingleton ℝ u hu
  -- The linear equivalence underlying `e` is `LinearEquiv.toSpanNonzeroSingleton`.
  have he (t : ℝ) : (e t : E) = t • u :=
    congrArg Subtype.val (LinearEquiv.toSpanNonzeroSingleton_apply ℝ E u hu t)
  have hline : lineVarifold a u (grassmannian.spanLine ℝ u hu) =
      ((((volume : Measure ℝ).map e).map fun s : ℝ ∙ u ↦ a + (s : E)).comap
        ((↑) : (⊤ : Opens E) → E)).map fun x ↦ (x, grassmannian.spanLine ℝ u hu) := by
    let g : ℝ → (⊤ : Opens E) := fun t ↦ ⟨a + t • u, by simp⟩
    have hg : Measurable g := Measurable.subtype_mk (by fun_prop)
    have hcoe : (fun s : ℝ ∙ u ↦ a + (s : E)) ∘ e = ((↑) : (⊤ : Opens E) → E) ∘ g := by
      funext t
      simp [g, he]
    have hemb : MeasurableEmbedding ((↑) : (⊤ : Opens E) → E) :=
      .subtypeVal (⊤ : Opens E).isOpen.measurableSet
    rw [Measure.map_map (by fun_prop) e.continuous.measurable, hcoe,
      ← Measure.map_map hemb.measurable hg, hemb.comap_map, Measure.map_map (by fun_prop) hg,
      lineVarifold_def]
    exact congrArg (Measure.map · volume) (funext fun t ↦ lineVarifoldParam_apply a u _ t)
  have := e.isAddHaarMeasure_map (volume : Measure ℝ)
  refine isStationary_iff.2 fun X ↦ ?_
  rw [hline, firstVariation_map_affinePlane_eq_zero (ℝ ∙ u) a _ ⊤ _ fun x ↦ ?_, zero_apply]
  rw [← grassmannian.range_coe_spanLine u hu]
  exact LinearMap.mem_range_self _ x

/-- **The vertical lift of a line along an orthogonal vector is not stationary.** -/
theorem not_isStationary_verticalLift (a : E) {u w : E} (hu : u ≠ 0) (hw : w ≠ 0)
    (huw : ⟪w, u⟫ = 0) : ¬IsStationary (verticalLift a u w hw) := fun h ↦ by
  have hw₁ : ‖‖w‖⁻¹ • w‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hw
  have hw₀ : ‖w‖⁻¹ • w ≠ 0 := norm_ne_zero_iff.1 (hw₁ ▸ one_ne_zero)
  have hspan : grassmannian.spanLine ℝ w hw = grassmannian.spanLine ℝ (‖w‖⁻¹ • w) hw₀ :=
    grassmannian.ext_range <| by
      rw [grassmannian.range_coe_spanLine, grassmannian.range_coe_spanLine,
        Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero (norm_ne_zero_iff.2 hw)))]
  rw [verticalLift_def, hspan, ← verticalLift_def] at h
  exact not_exists_abs_firstVariation_verticalLift_le (a := a) hu
    (by rw [real_inner_smul_left, huw, mul_zero]) hw₁ one_pos
    ⟨0, fun X _ M _ ↦ by rw [isStationary_iff.1 h X, abs_zero, zero_mul]⟩

end Euclidean
