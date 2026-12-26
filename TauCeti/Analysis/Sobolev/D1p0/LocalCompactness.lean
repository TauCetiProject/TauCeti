/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.D1p0.Basic
public import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
public import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Local Rellich compactness for homogeneous Sobolev spaces

For a finite Sobolev exponent `q`, the embedding into `L^q(Ω)` fixes a representative of each
element of `D^{1,p}_0(Ω)`. On a finite-measure open subset this representative belongs to
`W^{1,p}` by Hölder's inequality. Restricting once more to a relatively compact open subset
gives a compact operator into `Lᵖ` by local Rellich compactness.
-/

public section

noncomputable section

open MeasureTheory Module TopologicalSpace
open scoped ENNReal

namespace TauCeti.D1p0

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω U V : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

section Restriction

variable (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
  (hU : U ≤ Ω) [IsFiniteMeasure (μ.restrict U)]

/-- Restrict the Sobolev representative and its weak gradient to a finite-measure open set. -/
def restrictW1pL : D1p0 μ Ω p →L[ℝ] W1p μ U p := by
  letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  have hpq : p ≤ q := ENNReal.inv_le_inv.1 (le_self_add.trans_eq hexp)
  have i := SetLike.coe_subset_coe.mpr hU
  let A : D1p0 μ Ω p →L[ℝ] Lp ℝ p (μ.restrict U) :=
    Lp.ofExponentLEL ℝ ℝ hpq ∘L Lp.restrictOfSubsetL i ∘L sobolevEmbeddingL hexp
  let G : D1p0 μ Ω p →L[ℝ] Lp E p (μ.restrict U) :=
    Lp.restrictOfSubsetL i ∘L (d1p0Submodule μ Ω p).toSubmodule.subtypeL
  have hw (u : D1p0 μ Ω p) :
      HasWeakFDerivOn μ U (A u) (fun x ↦ innerSL ℝ (G u x)) := by
    have ha : A u =ᵐ[μ.restrict U] sobolevEmbeddingL hexp u := by
      simp only [A, ContinuousLinearMap.comp_apply, Lp.coeFn_ofExponentLEL]
      exact Lp.coeFn_restrictOfSubsetL i _
    have hd := (hasWeakFDerivOn_sobolevEmbeddingL hq hexp u).mono hU
    refine (hd.congr_ae ha.symm).congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_restrictOfSubsetL i (u : Lp E p (μ.restrict Ω))] with x hx
    exact congrArg (innerSL ℝ) hx.symm
  refine LinearMap.mkContinuous
    { toFun := fun u ↦ W1p.mk (A u) (G u) (hw u)
      map_add' := by intros; apply W1p.ext_value; simp
      map_smul' := by intros; apply W1p.ext_value; simp }
    (‖A‖ + ‖G‖) ?_
  intro u
  apply (W1p.norm_le_norm_value_add_norm_gradient _).trans
  simp only [LinearMap.coe_mk, AddHom.coe_mk, W1p.value_mk, W1p.gradient_mk, add_mul]
  exact add_le_add (A.le_opNorm u) (G.le_opNorm u)

/-- The value of the restriction is the Sobolev representative restricted to `U` and
included in `Lᵖ(U)` by Hölder's inequality. -/
@[simp]
theorem value_restrictW1pL (u : D1p0 μ Ω p) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    W1p.value (restrictW1pL hq hexp hU u) =
      Lp.ofExponentLEL ℝ ℝ (ENNReal.inv_le_inv.1 (le_self_add.trans_eq hexp))
        (Lp.restrictOfSubsetL (SetLike.coe_subset_coe.mpr hU) (sobolevEmbeddingL hexp u)) := by
  simp [restrictW1pL]

/-- Restriction retains the value of the Sobolev representative almost everywhere. -/
theorem value_restrictW1pL_ae (u : D1p0 μ Ω p) :
    W1p.value (restrictW1pL hq hexp hU u) =ᵐ[μ.restrict U] sobolevEmbeddingL hexp u := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  rw [value_restrictW1pL, Lp.coeFn_ofExponentLEL]
  exact Lp.coeFn_restrictOfSubsetL (SetLike.coe_subset_coe.mpr hU) (sobolevEmbeddingL hexp u)

/-- The weak gradient of the restriction is the restricted gradient field. -/
@[simp]
theorem gradient_restrictW1pL (u : D1p0 μ Ω p) :
    W1p.gradient (restrictW1pL hq hexp hU u) =
      Lp.restrictOfSubsetL (SetLike.coe_subset_coe.mpr hU) (u : Lp E p (μ.restrict Ω)) := by
  simp [restrictW1pL]

end Restriction

/-- Restriction of homogeneous Sobolev functions to an interior, relatively compact open set
is compact into `Lᵖ`. -/
theorem isCompactOperator_value_restrictW1pL (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (hVc : IsCompact (closure (V : Set E))) (hVΩ : closure (V : Set E) ⊆ (Ω : Set E)) :
    letI : IsFiniteMeasure (μ.restrict V) :=
      isFiniteMeasure_restrict.mpr (hVc.isBounded.subset subset_closure).measure_lt_top.ne
    IsCompactOperator ((W1p.value (mu := μ)).comp
      (restrictW1pL hq hexp (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)))) := by
  let _ : IsFiniteMeasure (μ.restrict V) :=
    isFiniteMeasure_restrict.mpr (hVc.isBounded.subset subset_closure).measure_lt_top.ne
  obtain ⟨R, hR⟩ := hVc.isBounded.subset_ball (0 : E)
  let U : Opens E := Ω ⊓ ⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩
  have hU : U ≤ Ω := inf_le_left
  have hVU : closure (V : Set E) ⊆ (U : Set E) := fun _ hx ↦ ⟨hVΩ hx, hR hx⟩
  have h : V ≤ U := SetLike.coe_subset_coe.mp (subset_closure.trans hVU)
  have hb : Bornology.IsBounded (U : Set E) :=
    (Metric.isBounded_ball (x := (0 : E)) (r := R)).subset fun _ hx ↦ hx.2
  let _ : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have heq : (W1p.value (mu := μ)).comp (restrictW1pL hq hexp (h.trans hU)) =
      (W1p.value.comp (W1p.restrictL h)).comp (restrictW1pL hq hexp hU) := by
    refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
    exact (value_restrictW1pL_ae hq hexp (h.trans hU) u).trans
      ((W1p.value_restrictL_ae h (restrictW1pL hq hexp hU u)).trans
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr h)
          (value_restrictW1pL_ae hq hexp hU u))).symm
  rw [heq]
  exact (W1p.isCompactOperator_value_restrictL hVc hVU).comp_clm _

end TauCeti.D1p0
