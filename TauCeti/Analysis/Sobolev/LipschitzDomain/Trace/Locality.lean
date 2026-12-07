/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Infinity
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
import TauCeti.Analysis.Sobolev.W1p.Locality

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

Both hold for every map `T`, linear or not, from `W^{1,p}(Ω)` to `L^q(σ)` that commutes with
multiplication by smooth functions bounded together with their gradients
(`TauCeti.W1p.apply_ae_eq_of_value_ae_eq_inter`), the second one when `T` moreover sends each
function continuous up to the boundary to its restriction
(`TauCeti.W1p.apply_ae_eq_of_continuousOn_inter`); these generic statements are in
`TauCeti.Analysis.Sobolev.W1p.Locality`. This file applies them to the trace in the model space
`ℝ × E` (`TauCeti.W1p.frontierTrace`), the trace on a bounded Lipschitz domain of a Euclidean space
for an arbitrary Haar measure (`TauCeti.W1p.frontierTraceOfIsLipschitzDomain`), and the trace at
the infinite exponent in both settings (`TauCeti.W1p.frontierTraceTop`,
`TauCeti.W1p.frontierTraceTopOfIsLipschitzDomain`).

## The argument

For each point `x ∈ U` choose a smooth cutoff `ψ` with compact support in `U` that equals `1` on a
neighbourhood `V` of `x`. If `u = v` on `Ω ∩ U`, then `ψ u = ψ v` in `W^{1,p}(Ω)`, since `ψ`
vanishes off `U`, so `ψ T u = T (ψ u) = T (ψ v) = ψ T v`, and `T u = T v` on `V`. If instead
`u = f` on `Ω ∩ U`, then `ψ f`, extended by zero off the support of `ψ`, is continuous on
`closure Ω`, and `ψ T u = T (ψ u) = ψ f`. The open sets `V` cover `U`
(`IsOpen.ae_eq_restrict_of_forall_contDiff_smul_ae_eq`).

## Main declarations

* `TauCeti.W1p.frontierTrace_ae_eq_of_value_ae_eq_inter`,
  `TauCeti.W1p.frontierTrace_ae_eq_of_continuousOn_inter`: the trace in the model space.
* `TauCeti.W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_value_ae_eq_inter`,
  `TauCeti.W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn_inter`: the trace on a
  bounded Lipschitz domain of a Euclidean space.
* `TauCeti.W1p.frontierTraceTop_ae_eq_of_value_ae_eq_inter`,
  `TauCeti.W1p.frontierTraceTop_ae_eq_of_continuousOn_inter`: the trace at the infinite exponent.
* `TauCeti.W1p.frontierTraceTopOfIsLipschitzDomain_ae_eq_of_value_ae_eq_inter`,
  `TauCeti.W1p.frontierTraceTopOfIsLipschitzDomain_ae_eq_of_continuousOn_inter`: the trace at the
  infinite exponent on a bounded Lipschitz domain of a Euclidean space.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.5, Theorem 1.
* J. Nečas, *Direct Methods in the Theory of Elliptic Equations*, Chapter 2, §4.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal ContDiff Gradient

namespace TauCeti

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
  [MeasurableSpace F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens F} {U : Set F}

section Finite

variable [Nontrivial F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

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

end Finite

/-- **The trace at the infinite exponent is local.** On a bounded Lipschitz domain of a Euclidean
space, for an additive Haar measure, if `u, v ∈ W^{1,∞}(Ω)` agree almost everywhere on `Ω ∩ U`, for
an open set `U`, then their traces agree almost everywhere on `frontier Ω ∩ U`. -/
theorem W1p.frontierTraceTopOfIsLipschitzDomain_ae_eq_of_value_ae_eq_inter
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) (hU : IsOpen U)
    {u v : W1p mu Ω ∞} (huv : W1p.value u =ᵐ[mu.restrict ((Ω : Set F) ∩ U)] W1p.value v) :
    W1p.frontierTraceTopOfIsLipschitzDomain hΩ hb u =ᵐ[
      ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))).restrict U]
      W1p.frontierTraceTopOfIsLipschitzDomain hΩ hb v :=
  W1p.apply_ae_eq_of_value_ae_eq_inter (fun _ hψ _ hM hψM hgM u =>
    W1p.frontierTraceTopOfIsLipschitzDomain_contDiffSMul_ae hΩ hb hψ hM hψM hgM u) hU huv

/-- **Local boundary values at the infinite exponent.** On a bounded Lipschitz domain of a
Euclidean space, for an additive Haar measure, if `u ∈ W^{1,∞}(Ω)` agrees almost everywhere on
`Ω ∩ U`, for an open set `U`, with a function `f` continuous on `closure Ω ∩ U`, then the trace of
`u` is `f` almost everywhere on `frontier Ω ∩ U`. -/
theorem W1p.frontierTraceTopOfIsLipschitzDomain_ae_eq_of_continuousOn_inter
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) (hU : IsOpen U)
    {u : W1p mu Ω ∞} {f : F → ℝ} (hf : ContinuousOn f (closure (Ω : Set F) ∩ U))
    (hu : W1p.value u =ᵐ[mu.restrict ((Ω : Set F) ∩ U)] f) :
    W1p.frontierTraceTopOfIsLipschitzDomain hΩ hb u =ᵐ[
      ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))).restrict U] f :=
  W1p.apply_ae_eq_of_continuousOn_inter (fun _ hψ _ hM hψM hgM u =>
      W1p.frontierTraceTopOfIsLipschitzDomain_contDiffSMul_ae hΩ hb hψ hM hψM hgM u)
    (fun _ _ hf hu => W1p.frontierTraceTopOfIsLipschitzDomain_ae_eq_of_continuousOn hΩ hb hf hu)
    hU hf hu

end Intrinsic

end TauCeti
