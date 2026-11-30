/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Local convergence of compositions with `C¹` maps

Let `u_j → u` be continuous maps on a compact set `K`, converging uniformly on `K`, with
derivatives `Du_j → Du` in `Lᵖ(K)` and `Du ∈ Lᵖ(K)`, and let `g` be `C¹` on an open set `W`
containing `u(K)`. Then `g ∘ u_j → g ∘ u` uniformly on `K`
(`IsCompact.comp_tendstoUniformlyOn_of_continuousOn`, applied to the continuous map `g`), and the
derivatives given by the chain rule converge in `Lᵖ(K)`: `Dg(u_j) ∘ Du_j → Dg(u) ∘ Du`
(`TauCeti.tendsto_eLpNorm_fderiv_comp_sub_of_tendstoUniformlyOn`). For continuous members of
`W^{1,p}_loc(Ω; F)` these are the weak derivatives of the compositions, by
`TauCeti.HasWeakFDerivOn.contDiffOn_comp`. These are the two estimates from which continuity of
composition with a `C¹` map for local uniform and `W^{1,p}_loc` convergence of continuous maps is
built; this file does not state that continuity in terms of a `W^{1,p}_loc` norm. For maps on a
planar domain that statement is `TauCeti.tendsto_eLpNormWkp_one_comp_sub` (with its local form
`TauCeti.MemWkpLoc.tendsto_eLpNormWkp_one_comp_sub`), whose proof uses the same uniform-convergence
and `L^∞` lemmas. No uniform continuity of `Dg` on bounded subsets of `F` is needed: `u(K)` is
compact, `Dg` is continuous near it, and eventually every `u_j(K)` lies in `W`. The statement holds
for every exponent `p`, including `p = ∞`.

The measure-theoretic step is `TauCeti.tendsto_eLpNorm_clm_comp_sub_clm_comp`: if `A_j → A` in
`L^∞` with `A ∈ L^∞` and `B_j → B` in `Lᵖ` with `B ∈ Lᵖ`, then `A_j ∘ B_j → A ∘ B` in `Lᵖ`. Uniform
convergence on `K` is convergence in `L^∞(K)`
(`TauCeti.tendsto_eLpNorm_top_sub_of_tendstoUniformlyOn`).
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {E F G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {l : Filter ι} {p : ℝ≥0∞}
  {u : ι → E → F} {u₀ : E → F} {K : Set E} {g : F → G} {W : Set F}

/-- **Convergence of the chain-rule derivatives of compositions.** Let `u_j → u` uniformly on a
compact set `K`, with every `u_j` and `u` continuous on `K`, and let `g` be `C¹` on an open set
`W ⊇ u(K)`. If `Du_j → Du` in `Lᵖ(K)` and `‖Du‖_{Lᵖ(K)} < ∞`, then `Dg(u_j) ∘ Du_j → Dg(u) ∘ Du` in
`Lᵖ(K)`. For continuous members of `W^{1,p}_loc` these are the weak derivatives of the
compositions (`TauCeti.HasWeakFDerivOn.contDiffOn_comp`). -/
theorem tendsto_eLpNorm_fderiv_comp_sub_of_tendstoUniformlyOn {Du : ι → E → E →L[ℝ] F}
    {Du₀ : E → E →L[ℝ] F} (hK : IsCompact K) (hu : ∀ j, ContinuousOn (u j) K)
    (hu₀ : ContinuousOn u₀ K) (hW : IsOpen W) (hg : ContDiffOn ℝ 1 g W) (hu₀W : MapsTo u₀ K W)
    (h : TendstoUniformlyOn u u₀ l K)
    (hDu₀ : eLpNorm Du₀ p (μ.restrict K) ≠ ∞)
    (hDD : Tendsto (fun j ↦ eLpNorm (Du j - Du₀) p (μ.restrict K)) l (𝓝 0)) :
    Tendsto (fun j ↦ eLpNorm (fun x ↦ (fderiv ℝ g (u j x)).comp (Du j x) -
      (fderiv ℝ g (u₀ x)).comp (Du₀ x)) p (μ.restrict K)) l (𝓝 0) := by
  have hDg : ContinuousOn (fderiv ℝ g) W := hg.continuousOn_fderiv_of_isOpen hW le_rfl
  have hDgu₀ : ContinuousOn (fun x ↦ fderiv ℝ g (u₀ x)) K := hDg.comp hu₀ hu₀W
  have hm := hDgu₀.aestronglyMeasurable_of_isCompact (μ := μ) hK hK.measurableSet
  have hmaps : ∀ᶠ j in l, MapsTo (u j) K W := h.eventually_mapsTo_of_isOpen hK hu₀ hW hu₀W
  have hA : ∀ᶠ j in l, AEStronglyMeasurable (fun x ↦ fderiv ℝ g (u j x)) (μ.restrict K) :=
    hmaps.mono fun j hj ↦
      (hDg.comp (hu j) hj).aestronglyMeasurable_of_isCompact hK hK.measurableSet
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hDgu₀
  have hA₀t : eLpNorm (fun x ↦ fderiv ℝ g (u₀ x)) ∞ (μ.restrict K) ≠ ∞ :=
    (memLp_top_of_bound hm C ((ae_restrict_iff' hK.measurableSet).2 (.of_forall hC))).eLpNorm_ne_top
  exact tendsto_eLpNorm_clm_comp_sub_clm_comp hA hm
    (tendsto_eLpNorm_top_sub_of_tendstoUniformlyOn hK.measurableSet hA hm
      (hK.comp_tendstoUniformlyOn_of_continuousOn hu₀ hW hDg hu₀W h)) hA₀t hDD hDu₀

end TauCeti
