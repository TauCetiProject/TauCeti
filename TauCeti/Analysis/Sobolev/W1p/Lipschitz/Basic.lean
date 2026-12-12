/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Lipschitz
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Sobolev functions with a Lipschitz representative

A function `G` that is locally Lipschitz on `Ω` is differentiable almost everywhere on `Ω` by
Rademacher's theorem, and its derivative is its weak derivative. Hence:

* `TauCeti.W1p.exists_value_gradient_ae_eq_of_locallyLipschitzOn`: if `G` and its gradient `∇G`
  lie in `Lᵖ(Ω)`, then `G` is represented by an element of `W^{1,p}(Ω)` with weak gradient `∇G`.
* `TauCeti.W1p.exists_value_gradient_ae_eq_of_lipschitzOnWith`: in particular a bounded Lipschitz
  function on a set `Ω` of finite measure is represented by an element of `W^{1,p}(Ω)`.
* `TauCeti.W1p.exists_value_gradient_ae_eq_of_finite_closed_cover`: a function with a common
  Lipschitz bound on each member of a finite closed cover of a bounded `Ω`, such as a continuous
  piecewise polynomial on a mesh, is represented by an element of `W^{1,p}(Ω)`.
* `TauCeti.W1p.gradient_ae_eq_of_locallyLipschitzOn`: conversely, if the value of
  `u ∈ W^{1,p}(Ω)` agrees almost everywhere on `Ω` with a function `G` that is locally Lipschitz
  on `Ω`, then the weak gradient of `u` is the classical gradient `∇G`.
* `TauCeti.W1p.ae_norm_gradient_le_of_lipschitzOnWith`: if `G` is `K`-Lipschitz on `Ω`, this weak
  gradient is bounded by `K`.
* `TauCeti.W1p.exists_value_gradient_ae_eq_mul_of_lipschitzOnWith`: multiplication by a bounded
  Lipschitz function `ψ` preserves `W^{1,p}(Ω)`, and the weak gradient of `ψ u` is `ψ ∇u + u ∇ψ`.

This is the Lipschitz counterpart of `TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn` and
`TauCeti.W1p.gradient_ae_eq_of_contDiffOn`. It applies, for instance, to boundary data of the
Dirichlet problem given by a Lipschitz function, whose weak gradient then lies in `L^∞(Ω)`.
-/
public section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Gradient

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **A locally Lipschitz function with integrable gradient is a Sobolev function.** If `G` is
locally Lipschitz on `Ω` and both `G` and its gradient `∇G`, which exists almost everywhere on `Ω`
by Rademacher's theorem, lie in `Lᵖ(Ω)`, then `G` is represented by an element of `W^{1,p}(Ω)`
whose weak gradient is `∇G`. -/
theorem W1p.exists_value_gradient_ae_eq_of_locallyLipschitzOn {G : E → ℝ}
    (hG : LocallyLipschitzOn Omega G) (hv : MemLp G p (mu.restrict Omega))
    (hg : MemLp (∇ G) p (mu.restrict Omega)) :
    ∃ u : W1p mu Omega p, W1p.value u =ᵐ[mu.restrict Omega] G ∧
      W1p.gradient u =ᵐ[mu.restrict Omega] ∇ G :=
  W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hv
    (((InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      hg).ae_eq (ae_of_all _ fun _ => toDual_gradient)) hG.hasWeakFDerivOn_fderiv

/-- **A bounded Lipschitz function is a Sobolev function.** If `Ω` has finite measure and `G` is
bounded and Lipschitz on `Ω`, then `G` is represented by an element of `W^{1,p}(Ω)` whose weak
gradient is the classical gradient `∇G`. -/
theorem W1p.exists_value_gradient_ae_eq_of_lipschitzOnWith {G : E → ℝ} {K : ℝ≥0} {K₀ : ℝ}
    (hG : LipschitzOnWith K G Omega) (hG0 : ∀ x ∈ Omega, |G x| ≤ K₀)
    (hfin : mu Omega ≠ ∞) :
    ∃ u : W1p mu Omega p, W1p.value u =ᵐ[mu.restrict Omega] G ∧
      W1p.gradient u =ᵐ[mu.restrict Omega] ∇ G := by
  have : IsFiniteMeasure (mu.restrict Omega) := isFiniteMeasure_restrict.2 hfin
  have hΩ := ae_restrict_mem (μ := mu) Omega.isOpen.measurableSet
  have hgm : Measurable (∇ G) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ G)
  refine W1p.exists_value_gradient_ae_eq_of_locallyLipschitzOn hG.locallyLipschitzOn
    (MemLp.of_bound (hG.continuousOn.aestronglyMeasurable Omega.isOpen.measurableSet) K₀
      (hΩ.mono fun x hx => (Real.norm_eq_abs _).trans_le (hG0 x hx)))
    (MemLp.of_bound hgm.aestronglyMeasurable K (hΩ.mono fun x hx => ?_))
  rw [_root_.gradient, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitzOn ℝ (Omega.isOpen.mem_nhds hx) hG

/-- **A function Lipschitz on the pieces of a finite closed cover is a Sobolev function.** Let
`Ω` be bounded and covered by finitely many closed sets `C i`, on each of which `G` is
`K`-Lipschitz. Then `G` is represented by an element of `W^{1,p}(Ω)` whose weak gradient is the
classical gradient `∇G`. No condition across the common boundaries of the pieces is needed beyond
`G` being a single function on their union. -/
theorem W1p.exists_value_gradient_ae_eq_of_finite_closed_cover {ι : Type*} [Finite ι]
    (C : ι → Set E) (hC : ∀ i, IsClosed (C i)) {G : E → ℝ} {K : ℝ≥0}
    (hG : ∀ i, LipschitzOnWith K G (C i)) (hb : Bornology.IsBounded (Omega : Set E))
    (hΩ : (Omega : Set E) ⊆ ⋃ i, C i) :
    ∃ u : W1p mu Omega p, W1p.value u =ᵐ[mu.restrict Omega] G ∧
      W1p.gradient u =ᵐ[mu.restrict Omega] ∇ G := by
  have hΩm : MeasurableSet (Omega : Set E) := Omega.isOpen.measurableSet
  have hint : (Omega : Set E) ⊆ interior (⋃ i, C i) := interior_maximal hΩ Omega.isOpen
  have hloc : LocallyLipschitzOn Omega G :=
    (locallyLipschitzOn_interior_of_finite_closed_cover C hC hG).mono hint
  have : IsFiniteMeasure (mu.restrict Omega) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  -- `G` is continuous on the compact set `(⋃ i, C i) ∩ closure Ω`, hence bounded on `Ω`.
  obtain ⟨M, hM⟩ := (hb.isCompact_closure.inter_left (isClosed_iUnion_of_finite hC))
    |>.exists_bound_of_continuousOn <| ((locallyFinite_of_finite C).continuousOn_iUnion hC
      fun i => (hG i).continuousOn).mono Set.inter_subset_left
  refine W1p.exists_value_gradient_ae_eq_of_locallyLipschitzOn hloc
    (MemLp.of_bound (hloc.continuousOn.aestronglyMeasurable hΩm) M ?_)
    (MemLp.of_bound (measurable_gradient G).aestronglyMeasurable K ?_) <;>
    filter_upwards [ae_restrict_mem hΩm] with x hx
  · exact hM x ⟨hΩ hx, subset_closure hx⟩
  · rw [_root_.gradient, LinearIsometryEquiv.norm_map]
    exact norm_fderiv_le_of_finite_closed_cover C hC hG (hint hx)

/-- **The weak gradient of a locally Lipschitz representative is its classical gradient.** If the
value of `u ∈ W^{1,p}(Ω)` agrees almost everywhere on `Ω` with a function `G` that is locally
Lipschitz on `Ω`, then the weak gradient of `u` is `∇G` almost everywhere on `Ω`. -/
theorem W1p.gradient_ae_eq_of_locallyLipschitzOn (u : W1p mu Omega p) {G : E → ℝ}
    (huG : W1p.value u =ᵐ[mu.restrict Omega] G) (hG : LocallyLipschitzOn Omega G) :
    W1p.gradient u =ᵐ[mu.restrict Omega] ∇ G := by
  have h := ((W1p.hasWeakFDerivOn u).congr_ae huG).ae_eq hG.hasWeakFDerivOn_fderiv
  filter_upwards [h] with x hx
  exact innerSL_inj.mp (hx.trans toDual_gradient.symm)

/-- **The weak gradient of a Lipschitz representative is bounded by the Lipschitz constant.** If
the value of `u ∈ W^{1,p}(Ω)` agrees almost everywhere on `Ω` with a function that is
`K`-Lipschitz on `Ω`, then `‖∇u‖ ≤ K` almost everywhere on `Ω`. -/
theorem W1p.ae_norm_gradient_le_of_lipschitzOnWith (u : W1p mu Omega p) {G : E → ℝ} {K : ℝ≥0}
    (huG : W1p.value u =ᵐ[mu.restrict Omega] G) (hG : LipschitzOnWith K G Omega) :
    ∀ᵐ x ∂mu.restrict Omega, ‖W1p.gradient u x‖ ≤ K := by
  filter_upwards [W1p.gradient_ae_eq_of_locallyLipschitzOn u huG hG.locallyLipschitzOn,
    ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxΩ
  have hdual : innerSL ℝ (∇ G x) = fderiv ℝ G x := toDual_gradient
  rw [hx, ← innerSL_apply_norm ℝ, hdual]
  exact norm_fderiv_le_of_lipschitzOn ℝ (Omega.isOpen.mem_nhds hxΩ) hG

/-- **Multiplication by a bounded Lipschitz function.** If `ψ` is Lipschitz and bounded on `Ω`,
then for every `u ∈ W^{1,p}(Ω)` the product `ψ u` lies in `W^{1,p}(Ω)`, with weak gradient
`ψ ∇u + u ∇ψ`, where `∇ψ` is the classical gradient, which exists almost everywhere on `Ω` by
Rademacher's theorem. -/
theorem W1p.exists_value_gradient_ae_eq_mul_of_lipschitzOnWith {ψ : E → ℝ} {K : ℝ≥0} {M : ℝ}
    (hψ : LipschitzOnWith K ψ Omega) (hψb : ∀ x ∈ Omega, |ψ x| ≤ M) (u : W1p mu Omega p) :
    ∃ v : W1p mu Omega p, W1p.value v =ᵐ[mu.restrict Omega] (fun x => ψ x * W1p.value u x) ∧
      W1p.gradient v =ᵐ[mu.restrict Omega]
        (fun x => ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x) := by
  have hΩm : MeasurableSet (Omega : Set E) := Omega.isOpen.measurableSet
  have hdiff : ∀ᵐ x ∂mu.restrict Omega, DifferentiableAt ℝ ψ x :=
    (ae_restrict_iff' hΩm).2 (hψ.locallyLipschitzOn.ae_differentiableAt_of_mem Omega.isOpen)
  have hψm : AEStronglyMeasurable ψ (mu.restrict Omega) := hψ.continuousOn.aestronglyMeasurable hΩm
  -- The gradient of `ψ` is bounded by `K` wherever `ψ` is differentiable in `Ω`.
  have hgψ : ∀ᵐ x ∂mu.restrict Omega, ‖∇ ψ x‖ ≤ K := by
    filter_upwards [ae_restrict_mem hΩm] with x hx
    rw [_root_.gradient, LinearIsometryEquiv.norm_map]
    exact norm_fderiv_le_of_lipschitzOn ℝ (Omega.isOpen.mem_nhds hx) hψ
  have hval : MemLp (fun x => ψ x * W1p.value u x) p (mu.restrict Omega) :=
    ((Lp.memLp (W1p.value u)).const_mul M).of_le (hψm.mul (Lp.aestronglyMeasurable _)) (by
      filter_upwards [ae_restrict_mem hΩm] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hψb x hx).trans (le_abs_self M)) (abs_nonneg _))
  have hgψm : AEStronglyMeasurable (fun x => ∇ ψ x) (mu.restrict Omega) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_aestronglyMeasurable
      (measurable_fderiv ℝ ψ).aestronglyMeasurable
  have hgrad : MemLp (fun x => ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x) p
      (mu.restrict Omega) := by
    refine MemLp.add (((Lp.memLp (W1p.gradient u)).norm.const_mul M).of_le
      (hψm.smul (Lp.aestronglyMeasurable _)) ?_) (((Lp.memLp (W1p.value u)).const_mul K).of_le
      (by exact (Lp.aestronglyMeasurable (W1p.value u)).smul hgψm) ?_)
    · filter_upwards [ae_restrict_mem hΩm] with x hx
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_norm]
      exact mul_le_mul_of_nonneg_right ((hψb x hx).trans (le_abs_self M)) (norm_nonneg _)
    · filter_upwards [hgψ] with x hx
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, NNReal.abs_eq, mul_comm]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hW : HasWeakFDerivOn mu Omega (fun x => ψ x * W1p.value u x)
      (fun x => innerSL ℝ (ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x)) := by
    rw [hasWeakFDerivOn_iff]
    intro v
    refine (((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn v).lipschitzOnWith_smul hψ).congr_ae_deriv
      ?_
    filter_upwards [hdiff] with x hx
    rw [hx.lineDeriv_eq_fderiv, innerSL_apply_apply, innerSL_apply_apply, inner_add_left,
      inner_smul_left, inner_smul_left, _root_.gradient, InnerProductSpace.toDual_symm_apply]
    simp only [smul_eq_mul, RCLike.conj_to_real]
    ring
  refine ⟨W1p.mk (hval.toLp _) (hgrad.toLp _) ((hW.congr_ae hval.coeFn_toLp.symm).congr_ae_deriv
    (hgrad.coeFn_toLp.symm.mono fun x hx => congrArg (innerSL ℝ) hx)), ?_, ?_⟩
  · rw [W1p.value_mk]
    exact hval.coeFn_toLp
  · rw [W1p.gradient_mk]
    exact hgrad.coeFn_toLp

end TauCeti
