/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.DifferentialForm.Zero
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Sobolev.DifferentialForm.Multiplication
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Localization of Sobolev differential forms

Multiplying by a smooth cutoff and restricting to a smaller open set is bounded in the
graph norm of the exterior derivative. For a form with zero boundary values, it suffices
that the cutoff vanish off the patch and near its boundary inside the original domain.
Then the localized form has zero boundary values on the patch, even if it meets the old
boundary.

The weak Leibniz rule supplies the product. Since the value map is injective, the closed
graph theorem in `ContinuousLinearMap.exists_comp_eq_of_range_le_range` gives boundedness
from the corresponding operation on `Lᵖ`. This works also for `p = ∞`.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace TestFunction ContinuousLinearMap
open scoped ContDiff ENNReal Distributions

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {Ω U : Opens V} {k : ℕ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ζ : V → ℝ}

namespace WpForm

variable [IsFiniteMeasureOnCompacts μ]

/-- Multiplication by a smooth scalar with essentially bounded value and derivative on the
patch, followed by restriction to the patch, is bounded in the graph norm. -/
theorem exists_restrict_smul (hU : U ≤ Ω) (hζ : ContDiffOn ℝ ∞ ζ U)
    (hb : MemLp ζ ⊤ (μ.restrict U)) (hd : MemLp (fderiv ℝ ζ) ⊤ (μ.restrict U)) :
    ∃ T : WpForm μ Ω p k →L[ℝ] WpForm μ U p k,
      ∀ u, value (T u) =ᵐ[μ.restrict U] fun x ↦ ζ x • value u x := by
  let B := lsmul ℝ ℝ (E := Covector V k)
  let R := Lp.restrictOfSubsetL (μ := μ) (p := p) (F := Covector V k) hU
  let F := B.holderL (μ.restrict U) ⊤ p p (hb.toLp ζ) ∘L R ∘L
    (value (μ := μ) (Ω := Ω) (p := p) (k := k))
  have hF (u : WpForm μ Ω p k) :
      F u =ᵐ[μ.restrict U] fun x ↦ ζ x • value u x := by
    simp only [F, comp_apply, holderL_apply_apply]
    refine (B.coeFn_holder _ _).trans ?_
    filter_upwards [hb.coeFn_toLp, Lp.coeFn_restrictOfSubsetL hU (value u)] with x hx hy
    simp only [B, R, hx, hy, lsmul_apply]
  have hrange : F.range ≤ (value (μ := μ) (Ω := U) (p := p) (k := k)).range := by
    rintro _ ⟨u, rfl⟩
    have h := ((hasWeakExtDerivOn u).mono hU).congr_ae
      (Lp.coeFn_restrictOfSubsetL hU (value u)).symm
    have hw := h.congr_ae_deriv (Lp.coeFn_restrictOfSubsetL hU (extDeriv u)).symm
    obtain ⟨v, hv⟩ := (exists_value_eq_iff (R (value u))).2 ⟨_, hw⟩
    obtain ⟨w, hw', -⟩ := exists_value_extDeriv_ae_eq_smul v hζ hb hd
    refine ⟨w, Lp.ext (hw'.trans (Filter.EventuallyEq.trans ?_ (hF u).symm))⟩
    rw [hv]
    exact Filter.EventuallyEq.rfl.smul (Lp.coeFn_restrictOfSubsetL hU (value u))
  obtain ⟨T, hT⟩ := F.exists_comp_eq_of_range_le_range value value_injective hrange
  exact ⟨T, fun u ↦ by rw [← comp_apply, hT]; exact hF u⟩

end WpForm

open WpForm

/-- Localizing a zero-boundary form to a patch preserves zero boundary values if the cutoff
has closed support inside the patch relative to the original domain. -/
theorem WpForm0.exists_restrict_smul [μ.IsAddHaarMeasure] (hU : U ≤ Ω)
    (hζ : ContDiffOn ℝ ∞ ζ Ω) (hb : MemLp ζ ⊤ (μ.restrict U))
    (hd : MemLp (fderiv ℝ ζ) ⊤ (μ.restrict U)) (hs : tsupport ζ ∩ Ω ⊆ U) :
    ∃ T : WpForm0 μ Ω p k →L[ℝ] WpForm0 μ U p k,
      ∀ u, value (T u : WpForm μ U p k) =ᵐ[μ.restrict U]
        fun x ↦ ζ x • value (u : WpForm μ Ω p k) x := by
  obtain ⟨T, hT⟩ := WpForm.exists_restrict_smul (p := p) (k := k) hU (hζ.mono hU) hb hd
  have hmem (u : WpForm0 μ Ω p k) : T u ∈ wpForm0Submodule μ U p k := by
    refine WpForm0.denseRange_ofTestFunctionL.induction_on u
      ((wpForm0Submodule μ U p k).isClosed.preimage
        (T.continuous.comp continuous_subtypeVal)) ?_
    intro φ
    rw [WpForm0.coe_ofTestFunctionL]
    let B := lsmul ℝ ℝ (E := Covector V k)
    obtain ⟨ψ, hψ⟩ := exists_coe_eq_clm_apply_of_tsupport_inter_subset
      (A := B ∘ ζ)
      (B.contDiff.comp_contDiffOn hζ) (fun x hx ↦ hs
        ⟨tsupport_comp_subset (map_zero B) ζ hx.1, hx.2⟩) φ
    suffices T (WpForm.ofTestFunctionL φ) = WpForm.ofTestFunctionL ψ by
      rw [this]
      exact ofTestFunctionL_mem_wpForm0Submodule _
    apply WpForm.ext
    apply Lp.ext
    refine (hT _).trans ?_
    rw [value_ofTestFunctionL, value_ofTestFunctionL]
    refine Filter.EventuallyEq.trans ?_ (coeFn_ambientToLp ψ).symm
    rw [hψ]
    exact Filter.EventuallyEq.rfl.smul
      (ae_restrict_of_ae_restrict_of_subset hU (coeFn_ambientToLp φ))
  exact ⟨T.restrict (fun u hu ↦ hmem ⟨u, hu⟩), fun u ↦ hT u⟩

end TauCeti
