/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Infinity
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
import TauCeti.Analysis.Calculus.BumpFunction.AEEq

/-!
# Locality of the trace on a bounded Lipschitz domain

Let `Ω` be a bounded Lipschitz domain, `σ` normalized Euclidean Hausdorff measure of the boundary
dimension restricted to `frontier Ω`, and `T` the trace operator on `W^{1,p}(Ω)`. This file proves
that `T` is **local**: the trace on a relatively open piece `frontier Ω ∩ U` of the boundary depends
only on the function on `Ω ∩ U`, where `U` is any open set of the ambient space.

* If `u = v` almost everywhere on `Ω ∩ U`, then `T u = T v` almost everywhere on `U` for `σ`.
* If `u` agrees almost everywhere on `Ω ∩ U` with a function `f` continuous on `closure Ω ∩ U`,
  then `T u = f` almost everywhere on `U` for `σ`. This is the local form of the boundary values
  of functions continuous up to the boundary; nothing is assumed of `u` away from `U`.

Both hold for every bounded linear operator `T` from `W^{1,p}(Ω)` to `L^q(σ)` that commutes with
multiplication by smooth functions bounded together with their gradients
(`TauCeti.W1p.apply_ae_eq_of_value_ae_eq_inter`), the second one when `T` moreover sends each
function continuous up to the boundary to its restriction
(`TauCeti.W1p.apply_ae_eq_of_continuousOn_inter`). This covers the trace in the model space `ℝ × E`
(`TauCeti.W1p.frontierTrace`), the trace on a bounded Lipschitz domain of a Euclidean space for an
arbitrary Haar measure (`TauCeti.W1p.frontierTraceOfIsLipschitzDomain`), and the trace at the
infinite exponent (`TauCeti.W1p.frontierTraceTop`).

## The argument

For each point `x ∈ U` choose a smooth cutoff `ψ` with compact support in `U` that equals `1` on a
neighbourhood `V` of `x`. If `u = v` on `Ω ∩ U`, then `ψ u = ψ v` in `W^{1,p}(Ω)`, since `ψ`
vanishes off `U`, so `ψ T u = T (ψ u) = T (ψ v) = ψ T v`, and `T u = T v` on `V`. If instead
`u = f` on `Ω ∩ U`, then `ψ f`, extended by zero off the support of `ψ`, is continuous on
`closure Ω`, and `ψ T u = T (ψ u) = ψ f`. The open sets `V` cover `U`
(`IsOpen.ae_eq_restrict_of_forall_contDiff_mul_ae_eq`).

## Main declarations

* `TauCeti.W1p.apply_ae_eq_of_value_ae_eq_inter`,
  `TauCeti.W1p.apply_ae_eq_of_continuousOn_inter`: locality of an operator commuting with smooth
  bounded multiplication.
* `TauCeti.W1p.frontierTrace_ae_eq_of_value_ae_eq_inter`,
  `TauCeti.W1p.frontierTrace_ae_eq_of_continuousOn_inter`: the trace in the model space.
* `TauCeti.W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_value_ae_eq_inter`,
  `TauCeti.W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn_inter`: the trace on a
  bounded Lipschitz domain of a Euclidean space.
* `TauCeti.W1p.frontierTraceTop_ae_eq_of_value_ae_eq_inter`,
  `TauCeti.W1p.frontierTraceTop_ae_eq_of_continuousOn_inter`: the trace at the infinite exponent.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.5, Theorem 1.
* J. Nečas, *Direct Methods in the Theory of Elliptic Equations*, Chapter 2, §4.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal ContDiff Gradient

namespace TauCeti

/-! ### Operators commuting with smooth bounded multiplication -/

section Operator

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Ω : Opens F}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {σ : Measure F} {T : W1p mu Ω p →L[ℝ] Lp ℝ q σ}
  {U : Set F}

/-- **Operators commuting with smooth multiplication are local.** Let `T` be a bounded linear
operator from `W^{1,p}(Ω)` to `L^q(σ)` with `T (ψ u) = ψ T u` for every smooth `ψ` bounded together
with its gradient on `Ω`. If `u = v` almost everywhere on `Ω ∩ U`, for an open set `U`, then
`T u = T v` almost everywhere on `U` for `σ`. -/
theorem W1p.apply_ae_eq_of_value_ae_eq_inter
    (hmul : ∀ (ψ : F → ℝ) (hψ : ContDiff ℝ ∞ ψ) (M : ℝ) (hM : 0 ≤ M)
      (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (u : W1p mu Ω p),
      T (W1p.contDiffSMul ψ hψ hM hψM hgM u) =ᵐ[σ] fun x => ψ x * T u x)
    (hU : IsOpen U) {u v : W1p mu Ω p}
    (huv : W1p.value u =ᵐ[mu.restrict ((Ω : Set F) ∩ U)] W1p.value v) :
    T u =ᵐ[σ.restrict U] T v := by
  rw [inter_comm, ← Measure.restrict_restrict hU.measurableSet] at huv
  have huv' := (ae_restrict_iff' hU.measurableSet).1 huv
  refine hU.ae_eq_restrict_of_forall_contDiff_mul_ae_eq fun ψ hψ hcpt hts => ?_
  obtain ⟨M, hM, hψM, hgM⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hcpt
  -- The cutoff vanishes off `U`, so `ψ u = ψ v`.
  have heq : W1p.contDiffSMul ψ hψ hM (fun x _ => hψM x) (fun x _ => hgM x) u =
      W1p.contDiffSMul ψ hψ hM (fun x _ => hψM x) (fun x _ => hgM x) v := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_contDiffSMul_ae hψ hM (fun x _ => hψM x) (fun x _ => hgM x) u,
      W1p.value_contDiffSMul_ae hψ hM (fun x _ => hψM x) (fun x _ => hgM x) v, huv']
      with x hxu hxv hx
    rw [hxu, hxv]
    by_cases hxU : x ∈ U
    · rw [hx hxU]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hxU (hts h), zero_smul, zero_smul]
  exact (hmul ψ hψ M hM _ _ u).symm.trans
    ((EventuallyEq.of_eq (congrArg (fun w => (T w : F → ℝ)) heq)).trans (hmul ψ hψ M hM _ _ v))

/-- **Local boundary values of continuous functions.** Let `T` be a bounded linear operator from
`W^{1,p}(Ω)` to `L^q(σ)` with `T (ψ u) = ψ T u` for every smooth `ψ` bounded together with its
gradient on `Ω`, and sending every `u` represented by a function continuous on `closure Ω` to that
function. If `u` agrees almost everywhere on `Ω ∩ U`, for an open set `U`, with a function `f`
continuous on `closure Ω ∩ U`, then `T u = f` almost everywhere on `U` for `σ`. -/
theorem W1p.apply_ae_eq_of_continuousOn_inter
    (hmul : ∀ (ψ : F → ℝ) (hψ : ContDiff ℝ ∞ ψ) (M : ℝ) (hM : 0 ≤ M)
      (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (u : W1p mu Ω p),
      T (W1p.contDiffSMul ψ hψ hM hψM hgM u) =ᵐ[σ] fun x => ψ x * T u x)
    (hT : ∀ (u : W1p mu Ω p) (f : F → ℝ), ContinuousOn f (closure (Ω : Set F)) →
      W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f → T u =ᵐ[σ] f)
    (hU : IsOpen U) {u : W1p mu Ω p} {f : F → ℝ} (hf : ContinuousOn f (closure (Ω : Set F) ∩ U))
    (hu : W1p.value u =ᵐ[mu.restrict ((Ω : Set F) ∩ U)] f) :
    T u =ᵐ[σ.restrict U] f := by
  rw [inter_comm, ← Measure.restrict_restrict hU.measurableSet] at hu
  have hu' := (ae_restrict_iff' hU.measurableSet).1 hu
  refine hU.ae_eq_restrict_of_forall_contDiff_mul_ae_eq fun ψ hψ hcpt hts => ?_
  obtain ⟨M, hM, hψM, hgM⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hcpt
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
  have hval : W1p.value (W1p.contDiffSMul ψ hψ hM (fun x _ => hψM x) (fun x _ => hgM x) u) =ᵐ[
      mu.restrict (Ω : Set F)] fun x => ψ x * f x := by
    filter_upwards [W1p.value_contDiffSMul_ae hψ hM (fun x _ => hψM x) (fun x _ => hgM x) u, hu']
      with x hxu hx
    rw [hxu, smul_eq_mul]
    by_cases hxU : x ∈ U
    · rw [hx hxU]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hxU (hts h), zero_mul, zero_mul]
  exact (hmul ψ hψ M hM _ _ u).symm.trans (hT _ _ hcont hval)

end Operator

/-! ### The trace in the model space -/

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {U : Set (WithLp 2 (ℝ × E))}

section Finite

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The trace is local.** On a bounded Lipschitz domain and for `1 ≤ p < ∞`, if `u = v` almost
everywhere on `Ω ∩ U`, for an open set `U`, then their traces agree almost everywhere on
`frontier Ω ∩ U`. -/
theorem W1p.frontierTrace_ae_eq_of_value_ae_eq_inter (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (hU : IsOpen U) {u v : W1p volume Ω p}
    (huv : W1p.value u =ᵐ[volume.restrict ((Ω : Set (WithLp 2 (ℝ × E))) ∩ U)] W1p.value v) :
    W1p.frontierTrace hp hΩ hb u =ᵐ[((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict U] W1p.frontierTrace hp hΩ hb v :=
  W1p.apply_ae_eq_of_value_ae_eq_inter
    (fun _ hψ _ hM hψM hgM u => W1p.frontierTrace_contDiffSMul_ae hp hΩ hb hψ hM hψM hgM u) hU huv

/-- **Local boundary values.** On a bounded Lipschitz domain and for `1 ≤ p < ∞`, if `u` agrees
almost everywhere on `Ω ∩ U`, for an open set `U`, with a function `f` continuous on
`closure Ω ∩ U`, then the trace of `u` is `f` almost everywhere on `frontier Ω ∩ U`. -/
theorem W1p.frontierTrace_ae_eq_of_continuousOn_inter (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (hU : IsOpen U) {u : W1p volume Ω p}
    {f : WithLp 2 (ℝ × E) → ℝ} (hf : ContinuousOn f (closure (Ω : Set (WithLp 2 (ℝ × E))) ∩ U))
    (hu : W1p.value u =ᵐ[volume.restrict ((Ω : Set (WithLp 2 (ℝ × E))) ∩ U)] f) :
    W1p.frontierTrace hp hΩ hb u =ᵐ[((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict U] f :=
  W1p.apply_ae_eq_of_continuousOn_inter
    (fun _ hψ _ hM hψM hgM u => W1p.frontierTrace_contDiffSMul_ae hp hΩ hb hψ hM hψM hgM u)
    (fun _ _ hf hu => W1p.frontierTrace_ae_eq_of_continuousOn hp hΩ hb hf hu) hU hf hu

end Finite

/-- **The trace at the infinite exponent is local.** On a bounded Lipschitz domain, if
`u, v ∈ W^{1,∞}(Ω)` agree almost everywhere on `Ω ∩ U`, for an open set `U`, then their traces
agree almost everywhere on `frontier Ω ∩ U`. -/
theorem W1p.frontierTraceTop_ae_eq_of_value_ae_eq_inter
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (hU : IsOpen U) {u v : W1p volume Ω ∞}
    (huv : W1p.value u =ᵐ[volume.restrict ((Ω : Set (WithLp 2 (ℝ × E))) ∩ U)] W1p.value v) :
    W1p.frontierTraceTop hΩ hb u =ᵐ[((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict U] W1p.frontierTraceTop hΩ hb v :=
  W1p.apply_ae_eq_of_value_ae_eq_inter
    (fun _ hψ _ hM hψM hgM u => W1p.frontierTraceTop_contDiffSMul_ae hΩ hb hψ hM hψM hgM u) hU huv

/-- **Local boundary values at the infinite exponent.** On a bounded Lipschitz domain, if
`u ∈ W^{1,∞}(Ω)` agrees almost everywhere on `Ω ∩ U`, for an open set `U`, with a function `f`
continuous on `closure Ω ∩ U`, then the trace of `u` is `f` almost everywhere on
`frontier Ω ∩ U`. -/
theorem W1p.frontierTraceTop_ae_eq_of_continuousOn_inter
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (hU : IsOpen U) {u : W1p volume Ω ∞}
    {f : WithLp 2 (ℝ × E) → ℝ} (hf : ContinuousOn f (closure (Ω : Set (WithLp 2 (ℝ × E))) ∩ U))
    (hu : W1p.value u =ᵐ[volume.restrict ((Ω : Set (WithLp 2 (ℝ × E))) ∩ U)] f) :
    W1p.frontierTraceTop hΩ hb u =ᵐ[((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict U] f :=
  W1p.apply_ae_eq_of_continuousOn_inter
    (fun _ hψ _ hM hψM hgM u => W1p.frontierTraceTop_contDiffSMul_ae hΩ hb hψ hM hψM hgM u)
    (fun _ _ hf hu => W1p.frontierTraceTop_ae_eq_of_continuousOn hΩ hb hf hu) hU hf hu

end ModelSpace

/-! ### The trace on a bounded Lipschitz domain of a Euclidean space -/

section Intrinsic

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [Nontrivial F] {mu : Measure F} [mu.IsAddHaarMeasure]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {U : Set F}

/-- **The trace is local.** On a bounded Lipschitz domain of a Euclidean space, for an additive Haar
measure and `1 ≤ p < ∞`, if `u = v` almost everywhere on `Ω ∩ U`, for an open set `U`, then their
traces agree almost everywhere on `frontier Ω ∩ U`. -/
theorem W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_value_ae_eq_inter (hp : p ≠ ⊤)
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) (hU : IsOpen U)
    {u v : W1p mu Ω p} (huv : W1p.value u =ᵐ[mu.restrict ((Ω : Set F) ∩ U)] W1p.value v) :
    W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb u =ᵐ[((μHE[finrank ℝ F - 1] : Measure F).restrict
      (frontier (Ω : Set F))).restrict U] W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb v :=
  W1p.apply_ae_eq_of_value_ae_eq_inter (fun _ hψ _ hM hψM hgM u =>
    W1p.frontierTraceOfIsLipschitzDomain_contDiffSMul_ae hp hΩ hb hψ hM hψM hgM u) hU huv

/-- **Local boundary values.** On a bounded Lipschitz domain of a Euclidean space, for an additive
Haar measure and `1 ≤ p < ∞`, if `u` agrees almost everywhere on `Ω ∩ U`, for an open set `U`, with
a function `f` continuous on `closure Ω ∩ U`, then the trace of `u` is `f` almost everywhere on
`frontier Ω ∩ U`. -/
theorem W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn_inter (hp : p ≠ ⊤)
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) (hU : IsOpen U)
    {u : W1p mu Ω p} {f : F → ℝ} (hf : ContinuousOn f (closure (Ω : Set F) ∩ U))
    (hu : W1p.value u =ᵐ[mu.restrict ((Ω : Set F) ∩ U)] f) :
    W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb u =ᵐ[((μHE[finrank ℝ F - 1] : Measure F).restrict
      (frontier (Ω : Set F))).restrict U] f :=
  W1p.apply_ae_eq_of_continuousOn_inter (fun _ hψ _ hM hψM hgM u =>
      W1p.frontierTraceOfIsLipschitzDomain_contDiffSMul_ae hp hΩ hb hψ hM hψM hgM u)
    (fun _ _ hf hu => W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn hp hΩ hb hf hu)
    hU hf hu

end Intrinsic

end TauCeti
