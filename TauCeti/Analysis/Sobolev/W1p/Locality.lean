/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Multiplication
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Calculus.BumpFunction.AEEq

/-!
# Operators on `W^{1,p}(Ω)` commuting with smooth multiplication

Let `T` be a map from `W^{1,p}(Ω)` to `L^q(σ)`, such as a boundary trace. This file proves two
generic facts about such maps, which need nothing about the shape of `Ω`. The first needs `T` to be
continuous; the second needs neither continuity nor linearity.

* If `T` sends every function continuous on `closure Ω` to itself, and restrictions of test
  functions are dense in `W^{1,p}(Ω)`, then `T (ψ u) = ψ T u` for every smooth `ψ` bounded together
  with its gradient on `Ω` (`TauCeti.W1p.apply_contDiffSMul_ae_of_denseRange`). The boundary values
  may be read through a parametrization of the boundary, such as that of a graph.
* If `T (ψ u) = ψ T u` for all such `ψ`, then `T` is **local**: `T u` on
  an open set `U` depends only on `u` on `Ω ∩ U` (`TauCeti.W1p.apply_ae_eq_of_value_ae_eq_inter`),
  and if `T` moreover sends functions continuous on `closure Ω` to themselves, then `T u = f` on `U`
  as soon as `u = f` on `Ω ∩ U` for some `f` continuous on `closure Ω ∩ U`
  (`TauCeti.W1p.apply_ae_eq_of_continuousOn_inter`).

For the locality statements, choose near each point of `U` a smooth cutoff `ψ` with compact
support in `U` that equals `1` near the point. Then `ψ u` depends only on `u` on `Ω ∩ U`
(`TauCeti.W1p.value_contDiffSMul_ae_of_value_ae_eq_inter`), and so does `ψ T u = T (ψ u)`.
Countably many such neighbourhoods cover `U`
(`IsOpen.ae_eq_restrict_of_forall_contDiff_smul_ae_eq`).

## Main declarations

* `TauCeti.W1p.apply_contDiffSMul_ae_of_denseRange`: a continuous map with the classical values
  on functions continuous up to the boundary commutes with smooth bounded multiplication.
* `TauCeti.W1p.value_contDiffSMul_ae_of_value_ae_eq_inter`: the product with a cutoff supported in
  `U` depends only on the function on `Ω ∩ U`.
* `TauCeti.W1p.ae_mem_closure_of_forall_value_ae_eq`: a boundary-value operator lives on
  `closure Ω`.
* `TauCeti.W1p.apply_ae_eq_of_value_ae_eq_inter`,
  `TauCeti.W1p.apply_ae_eq_of_continuousOn_inter`: locality of an operator commuting with smooth
  bounded multiplication.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.5, Theorem 1.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Gradient Distributions

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Ω : Opens F}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] {σ : Measure F} {ψ : F → ℝ} {M : ℝ} {U : Set F}

omit [FiniteDimensional ℝ F] in
/-- **A boundary-value operator sees only `closure Ω`.** Let `b : Y → F` be any map, for instance a
parametrization of the boundary or the identity. If `T` sends every `u` represented by a function
`f` continuous on `closure Ω` to `f ∘ b` almost everywhere for `ν`, then `b` takes values in
`closure Ω` almost everywhere. No continuity or linearity of `T` is used. -/
theorem W1p.ae_mem_closure_of_forall_value_ae_eq {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {b : Y → F} {T : W1p mu Ω p → Lp ℝ q ν}
    (hT : ∀ (u : W1p mu Ω p) (f : F → ℝ), ContinuousOn f (closure (Ω : Set F)) →
      W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f → T u =ᵐ[ν] f ∘ b) :
    ∀ᵐ y ∂ν, b y ∈ closure (Ω : Set F) := by
  classical
  -- The indicator of the complement of `closure Ω` and `0` both represent `0`.
  let f : F → ℝ := (closure (Ω : Set F))ᶜ.indicator 1
  have hf : ContinuousOn f (closure (Ω : Set F)) :=
    continuousOn_const.congr (g := f) (f := fun _ => (0 : ℝ)) fun x hx => by simp [f, hx]
  have h0 : W1p.value (0 : W1p mu Ω p) =ᵐ[mu.restrict (Ω : Set F)] f := by
    filter_upwards [W1p.value_zero_ae (mu := mu) (Omega := Ω) (p := p),
      ae_restrict_mem Ω.isOpen.measurableSet] with x h hx
    rw [h]
    simp [f, subset_closure hx]
  have h := (hT 0 f hf h0).symm.trans
    (hT 0 0 continuousOn_const (W1p.value_zero_ae (mu := mu) (Omega := Ω) (p := p)))
  filter_upwards [h] with y hy
  by_contra hc
  simp [f, hc] at hy

/-- **A boundary-value operator commutes with smooth bounded multiplication.** Let `T` be a
continuous, not necessarily linear, map from `W^{1,p}(Ω)` to `L^q(ν)`, for a measure `ν` on a space
`Y` with a map `b : Y → F`, that sends every `u` represented by a function `f` continuous on
`closure Ω` to `f ∘ b`; this forces `b` to take values in `closure Ω` almost everywhere. If the
restrictions to `Ω` of test functions on the whole space are dense in `W^{1,p}(Ω)`, then
`T (ψ u) = (ψ ∘ b) T u` almost everywhere for `ν`, for every smooth `ψ` bounded together with its
gradient on `Ω`. The trace operators of bounded Lipschitz domains are such operators, with `b = id`,
and so is the trace on a Lipschitz graph, with `b` the parametrization of the graph. The density
argument is adapted from the flat version `TauCeti.W1p.hyperplaneTrace_contDiffSMul_ae` in
`TauCeti.Analysis.Sobolev.Trace.Multiplication`. -/
theorem W1p.apply_contDiffSMul_ae_of_denseRange [Fact (1 ≤ q)] {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {b : Y → F} {T : W1p mu Ω p → Lp ℝ q ν} (hTc : Continuous T)
    (hd : DenseRange fun φ : 𝓓((⊤ : Opens F), ℝ) =>
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ mu ⊤ p φ))
    (hb : AEMeasurable b ν)
    (hT : ∀ (u : W1p mu Ω p) (f : F → ℝ), ContinuousOn f (closure (Ω : Set F)) →
      W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f → T u =ᵐ[ν] f ∘ b)
    (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (u : W1p mu Ω p) :
    T (W1p.contDiffSMul ψ hψ hψM hgM u) =ᵐ[ν] fun y => ψ (b y) * T u y := by
  have hν : ∀ᵐ y ∂ν, b y ∈ closure (Ω : Set F) := W1p.ae_mem_closure_of_forall_value_ae_eq hT
  -- On `closure Ω`, `ψ` is still bounded by `M`.
  have hB : MemLp (ψ ∘ b) ∞ ν := memLp_top_of_bound
    (hψ.continuous.measurable.comp_aemeasurable hb).aestronglyMeasurable M <|
    hν.mono fun x hx => closure_minimal (fun y hy => (Real.norm_eq_abs _).trans_le (hψM y hy))
      (isClosed_le hψ.continuous.norm continuous_const) hx
  let S : Lp ℝ q ν →L[ℝ] Lp ℝ q ν :=
    (ContinuousLinearMap.lsmul ℝ ℝ).holderL ν ∞ q q (hB.toLp (ψ ∘ b))
  have hS (f : Lp ℝ q ν) : S f =ᵐ[ν] fun y => ψ (b y) * f y := by
    filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := q) (hB.toLp (ψ ∘ b)) f,
      hB.coeFn_toLp] with y hy hψy
    simpa only [S, ContinuousLinearMap.holderL_apply_apply, hψy, Function.comp_apply,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hy
  -- Both sides are continuous in `u`, so it suffices to check restrictions of test functions.
  have heq : T (W1p.contDiffSMul ψ hψ hψM hgM u) = S (T u) := by
    refine hd.induction_on u (isClosed_eq ?_ ?_) fun φ => ?_
    · exact (hTc.comp (W1p.contDiffSMulL ψ hψ hψM hgM).continuous).congr fun v =>
        congrArg _ (W1p.contDiffSMulL_apply hψ hψM hgM v)
    · exact S.continuous.comp hTc
    have hφ := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := mu) (p := p) (le_top : Ω ≤ ⊤) φ
    refine Lp.ext <| (hT _ _ (hψ.continuous.mul φ.continuous).continuousOn
      (Filter.EventuallyEq.trans (W1p.value_contDiffSMul_ae hψ hψM hgM _)
        (Filter.EventuallyEq.rfl.smul hφ))).trans ?_
    exact ((hS _).trans (Filter.EventuallyEq.rfl.mul (hT _ _ φ.continuous.continuousOn hφ))).symm
  exact (Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ q ν => (f : Y → ℝ)) heq)).trans
    (hS _)

/-- **Multiplication by a cutoff only sees the function on its support.** If `ψ` is supported in
`U` and `u = g` almost everywhere on `Ω ∩ U`, then `ψ u = ψ g` almost everywhere on `Ω`. -/
theorem W1p.value_contDiffSMul_ae_of_value_ae_eq_inter (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (hts : Function.support ψ ⊆ U)
    {u : W1p mu Ω p} {g : F → ℝ} (hu : W1p.value u =ᵐ[mu.restrict ((Ω : Set F) ∩ U)] g) :
    W1p.value (W1p.contDiffSMul ψ hψ hψM hgM u) =ᵐ[mu.restrict (Ω : Set F)]
      fun x => ψ x * g x := by
  -- Where `ψ` vanishes both sides are zero, so only `Ω ∩ support ψ ⊆ Ω ∩ U` matters.
  have hu' := ae_imp_of_ae_restrict
    (ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_right _ hts) hu)
  filter_upwards [W1p.value_contDiffSMul_ae hψ hψM hgM u, ae_restrict_of_ae hu',
    ae_restrict_mem Ω.isOpen.measurableSet] with x hxu hx hxΩ
  rw [hxu, smul_eq_mul]
  by_cases hxs : ψ x = 0
  · rw [hxs, zero_mul, zero_mul]
  · rw [hx ⟨hxΩ, hxs⟩]

/-- **Operators commuting with smooth multiplication are local.** Let `T` be a map, not
necessarily linear, from `W^{1,p}(Ω)` to `L^q(σ)` with `T (ψ u) = ψ T u` for every smooth `ψ`
bounded together with its gradient on `Ω`. If `u = v` almost everywhere on `Ω ∩ U`, for an open set
`U`, then `T u = T v` almost everywhere on `U` for `σ`. -/
theorem W1p.apply_ae_eq_of_value_ae_eq_inter {T : W1p mu Ω p → Lp ℝ q σ}
    (hmul : ∀ (ψ : F → ℝ) (hψ : ContDiff ℝ ∞ ψ) (M : ℝ)
      (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (u : W1p mu Ω p),
      T (W1p.contDiffSMul ψ hψ hψM hgM u) =ᵐ[σ] fun x => ψ x * T u x)
    (hU : IsOpen U) {u v : W1p mu Ω p}
    (huv : W1p.value u =ᵐ[mu.restrict ((Ω : Set F) ∩ U)] W1p.value v) :
    T u =ᵐ[σ.restrict U] T v := by
  refine hU.ae_eq_restrict_of_forall_contDiff_smul_ae_eq fun ψ hψ hcpt hts => ?_
  simp only [smul_eq_mul]
  obtain ⟨M, -, hψM, hgM⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hcpt
  -- The cutoff vanishes off `U`, so `ψ u = ψ v`.
  have heq : W1p.contDiffSMul ψ hψ (fun x _ => hψM x) (fun x _ => hgM x) u =
      W1p.contDiffSMul ψ hψ (fun x _ => hψM x) (fun x _ => hgM x) v :=
    W1p.ext_value (Lp.ext
      ((W1p.value_contDiffSMul_ae_of_value_ae_eq_inter hψ _ _
          ((subset_tsupport ψ).trans hts) huv).trans
        (W1p.value_contDiffSMul_ae_of_value_ae_eq_inter hψ _ _
          ((subset_tsupport ψ).trans hts)
          Filter.EventuallyEq.rfl).symm))
  exact (hmul ψ hψ M _ _ u).symm.trans
    ((EventuallyEq.of_eq (congrArg (fun w => (T w : F → ℝ)) heq)).trans (hmul ψ hψ M _ _ v))

/-- **Local boundary values of continuous functions.** Let `T` be a map, not necessarily linear,
from `W^{1,p}(Ω)` to `L^q(σ)` with `T (ψ u) = ψ T u` for every smooth `ψ` bounded together with its
gradient on `Ω`, and sending every `u` represented by a function continuous on `closure Ω` to that
function. If `u` agrees almost everywhere on `Ω ∩ U`, for an open set `U`, with a function `f`
continuous on `closure Ω ∩ U`, then `T u = f` almost everywhere on `U` for `σ`. -/
theorem W1p.apply_ae_eq_of_continuousOn_inter {T : W1p mu Ω p → Lp ℝ q σ}
    (hmul : ∀ (ψ : F → ℝ) (hψ : ContDiff ℝ ∞ ψ) (M : ℝ)
      (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (u : W1p mu Ω p),
      T (W1p.contDiffSMul ψ hψ hψM hgM u) =ᵐ[σ] fun x => ψ x * T u x)
    (hT : ∀ (u : W1p mu Ω p) (f : F → ℝ), ContinuousOn f (closure (Ω : Set F)) →
      W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f → T u =ᵐ[σ] f)
    (hU : IsOpen U) {u : W1p mu Ω p} {f : F → ℝ} (hf : ContinuousOn f (closure (Ω : Set F) ∩ U))
    (hu : W1p.value u =ᵐ[mu.restrict ((Ω : Set F) ∩ U)] f) :
    T u =ᵐ[σ.restrict U] f := by
  refine hU.ae_eq_restrict_of_forall_contDiff_smul_ae_eq fun ψ hψ hcpt hts => ?_
  simp only [smul_eq_mul]
  obtain ⟨M, -, hψM, hgM⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hcpt
  -- `ψ f` is continuous on `closure Ω`: near points off `U` it vanishes identically.
  have hcont : ContinuousOn (fun x => ψ x * f x) (closure (Ω : Set F)) := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact hψ.continuous.continuousWithinAt.mul ((hf x ⟨hx, hxU⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (hU.mem_nhds hxU)))
    refine ((continuousAt_const : ContinuousAt (fun _ : F => (0 : ℝ)) x).congr
      ?_).continuousWithinAt
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds fun h => hxU (hts h)] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  exact (hmul ψ hψ M _ _ u).symm.trans (hT _ _ hcont
    (W1p.value_contDiffSMul_ae_of_value_ae_eq_inter hψ (fun x _ => hψM x) (fun x _ => hgM x)
      ((subset_tsupport ψ).trans hts) hu))

end TauCeti
