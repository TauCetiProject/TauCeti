/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
public import TauCeti.Analysis.Sobolev.GraphStep.WholeSpace
import TauCeti.Analysis.Distribution.TemperedDistribution.HaarMeasure
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Embedding
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LineDeriv
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Sobolev.GraphStep.TemperedDistribution

/-!
# The first-order Sobolev space between two Besov spaces

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, let `F`
be a complex Banach space and `1 ≤ p ≤ ∞`. The first-order Sobolev space `W^{1,p}(μ; F)`, the
whole-space weak-derivative graph `TauCeti.WeakDerivStep μ ⊤ p id` over `Lᵖ(μ; F)`, lies between
the Besov spaces of smoothness `1` with fine indices `1` and `∞`:

`B^1_{p,1}(E, F) ⊆ W^{1,p}(μ; F) ⊆ B^1_{p,∞}(E, F)`,

with continuous inclusions. Here a function is identified with the tempered distribution that it
defines through `μ`. Both inclusions follow from `B^0_{p,1} ⊆ Lᵖ ⊆ B^0_{p,∞}`, applied to the
first derivatives.

* If `u ∈ W^{1,p}`, then the partial derivatives of `u` along an orthonormal basis lie in
  `Lᵖ ⊆ B^0_{p,∞}`, and a function in `Lᵖ` whose first derivatives lie in `B^0_{p,∞}` is in
  `B^1_{p,∞}` (`TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_lineDerivOp_eq`).
* If `u ∈ B^1_{p,1}`, then `u` is a function in `Lᵖ` and its partial derivatives lie in
  `B^0_{p,1} ⊆ Lᵖ`, so `u ∈ W^{1,p}`
  (`TauCeti.WeakDerivStep.exists_topBaseL_eq_of_lineDerivOp_eq`).

No condition is imposed on the Banach space `F`, and `p = 1` and `p = ∞` are included. The two
Besov spaces have the same smoothness and differ only in the fine index, which the real
interpolation method does not see.

## Main declarations

* `TauCeti.WeakDerivStep.memBesov_topBaseL`, `TauCeti.WeakDerivStep.exists_topBaseL_eq_of_memBesov`:
  the two inclusions in terms of membership.
* `TauCeti.WeakDerivStep.toBesovCLM`: the inclusion `W^{1,p} → B^1_{p,∞}`.
* `TauCeti.WeakDerivStep.ofBesovCLM`: the inclusion `B^1_{p,1} → W^{1,p}`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Grundlehren 223, Springer,
  1976, Section 6.2.
-/

public section

noncomputable section

namespace TauCeti.WeakDerivStep

open MeasureTheory TemperedDistribution TopologicalSpace
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **`W^{1,p} ⊆ B^1_{p,∞}`**, membership form. The field selected by `base` in a whole-space
weak-derivative graph lies in `B^1_{p,∞}(E, F)` for `1 ≤ p ≤ ∞` and complex Banach space `F`. -/
theorem memBesov_topBaseL {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (φ : ContDiffBump (0 : E)) (base : X →L[ℝ] Lp F p (μ.restrict (⊤ : Opens E)))
    (u : WeakDerivStep μ ⊤ p base) :
    (topBaseL base u : 𝓢'(E, F)).MemBesov φ 1 p ∞ := by
  obtain ⟨_, hT⟩ := Lp.exists_toTemperedDistribution_eq_and_norm_le (F := F) (p := p) μ volume
  obtain ⟨C, -, h⟩ := BesovSpace.exists_toDistr_eq_and_norm_le_of_lineDerivOp_eq (F := F) φ
    (stdOrthonormalBasis ℝ E)
  obtain ⟨f, hf, -⟩ := hT (topBaseL _ u)
  choose g hg _ using fun i ↦ hT ((ContinuousLinearMap.apply ℝ F
    (stdOrthonormalBasis ℝ E i)).compLp (topWeakFDerivL _ u))
  obtain ⟨w, hw, -⟩ := h f (fun i ↦ BesovSpace.ofLpCLM F φ p (g i)) fun i ↦ by
    rw [BesovSpace.toDistr_ofLpCLM, hg, hf, lineDerivOp_toTemperedDistribution_topBaseL]
  rw [← hf, ← hw]
  simpa only [zero_add] using w.memBesov_toDistr

/-- **`B^1_{p,1} ⊆ W^{1,p}`**, membership form: a function `f ∈ Lᵖ(μ; F)` in the Besov space
`B^1_{p,1}(E, F)` is the field of an element of `W^{1,p}(μ; F)`, for every `1 ≤ p ≤ ∞` and every
complex Banach space `F`. -/
theorem exists_topBaseL_eq_of_memBesov {φ : ContDiffBump (0 : E)} {f : Lp F p μ}
    (hf : (f : 𝓢'(E, F)).MemBesov φ 1 p 1) :
    ∃ u : WeakDerivStep μ ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E)))),
      topBaseL _ u = f := by
  obtain ⟨_, hT⟩ := Lp.exists_toTemperedDistribution_eq_and_norm_le (F := F) (p := p) volume μ
  choose g' hg' _ using fun i ↦ BesovSpace.exists_toDistr_eq_and_norm_le_of_zero_one
    (BesovSpace.lineDerivCLM F φ p 1 (sub_self (1 : ℝ)).symm (stdOrthonormalBasis ℝ E i)
      hf.toBesovSpace)
  choose g hg _ using fun i ↦ hT (g' i)
  refine exists_topBaseL_eq_of_lineDerivOp_eq (stdOrthonormalBasis ℝ E).toBasis (g := g) fun i ↦ ?_
  rw [hg, ← hg', BesovSpace.toDistr_lineDerivCLM, MemBesov.toDistr_toBesovSpace,
    OrthonormalBasis.coe_toBasis]

private theorem exists_toDistr_eq_topBaseL (φ : ContDiffBump (0 : E)) :
    ∃ T : WeakDerivStep μ ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E)))) →L[ℝ]
        BesovSpace F φ 1 p ∞,
      ∀ u, (T u).toDistr = (topBaseL _ u : Lp F p μ) := by
  obtain ⟨T, hT⟩ := ContinuousLinearMap.exists_comp_eq_of_range_le_range
    (((Lp.toTemperedDistributionCLM F μ p).restrictScalars ℝ).comp
      (topBaseL (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E))))))
    ((BesovSpace.toDistrCLM F φ 1 p ∞).restrictScalars ℝ) BesovSpace.toDistrCLM_injective (by
      rintro _ ⟨u, rfl⟩
      exact ⟨(memBesov_topBaseL φ _ u).toBesovSpace, by simp⟩)
  exact ⟨T, fun u ↦ by simpa using DFunLike.congr_fun hT u⟩

variable (μ) in
private theorem exists_topBaseL_eq_toDistr (φ : ContDiffBump (0 : E)) :
    ∃ T : BesovSpace F φ 1 p 1 →L[ℝ] WeakDerivStep μ ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E)))),
      ∀ w, (topBaseL _ (T w) : 𝓢'(E, F)) = w.toDistr := by
  obtain ⟨T, hT⟩ := ContinuousLinearMap.exists_comp_eq_of_range_le_range
    ((BesovSpace.toDistrCLM F φ 1 p 1).restrictScalars ℝ)
    (((Lp.toTemperedDistributionCLM F μ p).restrictScalars ℝ).comp
      (topBaseL (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E))))))
    (Lp.toTemperedDistribution_injective.comp (topBaseL_injective Function.injective_id)) (by
      rintro _ ⟨w, rfl⟩
      obtain ⟨f, hf⟩ := BesovSpace.exists_toTemperedDistribution_eq_toDistr μ one_pos w
      obtain ⟨u, rfl⟩ := exists_topBaseL_eq_of_memBesov (hf ▸ w.memBesov_toDistr)
      exact ⟨u, by simpa using hf⟩)
  exact ⟨T, fun w ↦ by simpa using DFunLike.congr_fun hT w⟩

variable (F μ p) in
/-- **`W^{1,p} ⊆ B^1_{p,∞}`.** For `1 ≤ p ≤ ∞` and a complex Banach space `F`, the continuous
inclusion of the first-order Sobolev space `W^{1,p}(μ; F)` in the Besov space `B^1_{p,∞}(E, F)`. -/
def toBesovCLM (φ : ContDiffBump (0 : E)) :
    WeakDerivStep μ ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E)))) →L[ℝ] BesovSpace F φ 1 p ∞ :=
  (exists_toDistr_eq_topBaseL φ).choose

/-- The tempered distribution of `toBesovCLM F μ p φ u` is the field of `u`. -/
-- Simplify before `Opens.coe_top` rewrites the restriction in the graph type.
@[simp↓]
theorem toDistr_toBesovCLM (φ : ContDiffBump (0 : E))
    (u : WeakDerivStep μ ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E))))) :
    (toBesovCLM F μ p φ u).toDistr = (topBaseL _ u : Lp F p μ) :=
  (exists_toDistr_eq_topBaseL φ).choose_spec u

variable (F μ p) in
/-- **`B^1_{p,1} ⊆ W^{1,p}`.** For `1 ≤ p ≤ ∞` and a complex Banach space `F`, the continuous
inclusion of the Besov space `B^1_{p,1}(E, F)` in the first-order Sobolev space `W^{1,p}(μ; F)`. -/
def ofBesovCLM (φ : ContDiffBump (0 : E)) :
    BesovSpace F φ 1 p 1 →L[ℝ] WeakDerivStep μ ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E)))) :=
  (exists_topBaseL_eq_toDistr μ φ).choose

/-- The field of `ofBesovCLM F μ p φ w` represents the tempered distribution of `w`. -/
-- Simplify before `Opens.coe_top` rewrites the restriction in the graph type.
@[simp↓]
theorem toTemperedDistribution_topBaseL_ofBesovCLM (φ : ContDiffBump (0 : E))
    (w : BesovSpace F φ 1 p 1) :
    (topBaseL _ (ofBesovCLM F μ p φ w) : 𝓢'(E, F)) = w.toDistr :=
  (exists_topBaseL_eq_toDistr μ φ).choose_spec w

end TauCeti.WeakDerivStep
