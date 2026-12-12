/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.RicciFlow.Width.Filling.MetricComparison
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Manifold.Riemannian.RicciFlow.MetricComparison

/-!
# Filling widths along Ricci flow

On a convex time set with a uniform quadratic Ricci bound, this file bounds the distortion
of the family and free homotopy class filling widths by `exp (2 * K * |t - s|)`.
Both extended widths and the real class width are continuous on the time set. Finiteness of
the class width at one time propagates throughout the set. These results are stated under
the diagonal Ricci equation and under `IsRicciFlowOn`.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 18.18,
  with the continuity proof in Section 18.4.1, Claim 18.21.
* [LeanEval filling-width continuity](https://github.com/frenzymath/lean-eval-submissions/blob/4e26ba44d2a12aea8ab6b676307e8ef99c51298e/submissions/poincare_3d_smooth/Submission/PoincareLib/Geometry/RicciFlow/Extinction/Width/SmoothTime/Continuity/Main.lean),
  in particular `m66_familyWidth_le_of_metric_le`, `m66_freeClassWidth_le_of_metric_le`,
  and `m66Width_continuousAt`.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Bundle.ContMDiffRiemannianMetric Filter Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti

section RicciFlow

variable {E H M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [PseudoEMetricSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [TopologicalSpace P]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)} {S : Set ℝ}
  (F : C(P, contractibleLoops M))

/-- If the metric pairings satisfy the diagonal Ricci equation `∂ₜ g(v,v) = -2 Ric(v,v)`
and a quadratic Ricci bound on a convex time set, then `exp (2 K |t - s|)` bounds the
distortion of the family filling width between two included times. -/
theorem familyFillingWidth_le_exp_mul_of_hasDerivWithinAt (hS : Convex ℝ S) (K : ℝ)
    (heq : ∀ τ ∈ S, ∀ x (v : TangentSpace I x), HasDerivWithinAt
      (fun t ↦ (g t).inner x v v) (-2 * (g τ).ricciTensor x v v) S τ)
    (hRic : ∀ t ∈ S, ∀ x (v : TangentSpace I x),
      |(g t).ricciTensor x v v| ≤ K * (g t).inner x v v)
    {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
     familyFillingWidth I F) ≤ ENNReal.ofReal (Real.exp ((2 * K) * |t - s|)) *
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g s).toRiemannianMetric⟩
       familyFillingWidth I F) :=
  (g s).familyFillingWidth_le_of_inner_le (g t) (Real.exp_pos _)
    (fun x v ↦ (Manifold.inner_self_le_exp_mul_and_le_exp_mul_of_ricci_bound g hS x v
      (fun τ hτ ↦ heq τ hτ x v) K (fun τ hτ ↦ hRic τ hτ x v) hs ht).1) F

/-- The same exponential distortion bound holds after taking the infimum over the
free homotopy class of the family. -/
theorem classFillingWidth_le_exp_mul_of_hasDerivWithinAt (hS : Convex ℝ S) (K : ℝ)
    (heq : ∀ τ ∈ S, ∀ x (v : TangentSpace I x), HasDerivWithinAt
      (fun t ↦ (g t).inner x v v) (-2 * (g τ).ricciTensor x v v) S τ)
    (hRic : ∀ t ∈ S, ∀ x (v : TangentSpace I x),
      |(g t).ricciTensor x v v| ≤ K * (g t).inner x v v)
    {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
     classFillingWidth I F) ≤ ENNReal.ofReal (Real.exp ((2 * K) * |t - s|)) *
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g s).toRiemannianMetric⟩
       classFillingWidth I F) :=
  (g s).classFillingWidth_le_of_inner_le (g t) (Real.exp_pos _)
    (fun x v ↦ (Manifold.inner_self_le_exp_mul_and_le_exp_mul_of_ricci_bound g hS x v
      (fun τ hτ ↦ heq τ hτ x v) K (fun τ hτ ↦ hRic τ hτ x v) hs ht).1) F

/-- A quadratic Ricci bound controls the family filling width between included times of
a convex Ricci-flow epoch. -/
theorem IsRicciFlowOn.familyFillingWidth_le_exp_mul (hflow : IsRicciFlowOn g S)
    (hS : Convex ℝ S) (K : ℝ)
    (hRic : ∀ t ∈ S, ∀ x (v : TangentSpace I x),
      |(g t).ricciTensor x v v| ≤ K * (g t).inner x v v)
    {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
     familyFillingWidth I F) ≤ ENNReal.ofReal (Real.exp ((2 * K) * |t - s|)) *
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g s).toRiemannianMetric⟩
       familyFillingWidth I F) :=
  familyFillingWidth_le_exp_mul_of_hasDerivWithinAt F hS K
    (fun τ hτ x v ↦ hflow.hasDerivWithinAt τ hτ x v v) hRic hs ht

/-- A quadratic Ricci bound controls the class filling width between included times of
a convex Ricci-flow epoch. -/
theorem IsRicciFlowOn.classFillingWidth_le_exp_mul (hflow : IsRicciFlowOn g S)
    (hS : Convex ℝ S) (K : ℝ)
    (hRic : ∀ t ∈ S, ∀ x (v : TangentSpace I x),
      |(g t).ricciTensor x v v| ≤ K * (g t).inner x v v)
    {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
     classFillingWidth I F) ≤ ENNReal.ofReal (Real.exp ((2 * K) * |t - s|)) *
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g s).toRiemannianMetric⟩
       classFillingWidth I F) :=
  classFillingWidth_le_exp_mul_of_hasDerivWithinAt F hS K
    (fun τ hτ x v ↦ hflow.hasDerivWithinAt τ hτ x v v) hRic hs ht

/-- The extended family filling width is continuous under the diagonal Ricci equation
and a uniform quadratic Ricci bound. -/
theorem continuousOn_familyFillingWidth_of_hasDerivWithinAt (hS : Convex ℝ S) (K : ℝ)
    (heq : ∀ τ ∈ S, ∀ x (v : TangentSpace I x), HasDerivWithinAt
      (fun t ↦ (g t).inner x v v) (-2 * (g τ).ricciTensor x v v) S τ)
    (hRic : ∀ τ ∈ S, ∀ x (v : TangentSpace I x),
      |(g τ).ricciTensor x v v| ≤ K * (g τ).inner x v v) :
    ContinuousOn (fun t ↦
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      familyFillingWidth I F) S :=
  continuousOn_familyFillingWidth_of_inner_le F (fun _ _ _ _ ↦ Real.exp_pos _)
    (fun s _ ↦ (Real.tendsto_exp_mul_abs_sub_nhds (2 * K) s).mono_left nhdsWithin_le_nhds)
    (fun s hs t ht x v ↦ Manifold.inner_self_le_exp_mul_and_le_exp_mul_of_ricci_bound
      g hS x v (fun τ hτ ↦ heq τ hτ x v) K (fun τ hτ ↦ hRic τ hτ x v)
      (s := s) (t := t) hs ht)

/-- The extended class filling width is continuous under the diagonal Ricci equation
and a uniform quadratic Ricci bound. -/
theorem continuousOn_classFillingWidth_of_hasDerivWithinAt (hS : Convex ℝ S) (K : ℝ)
    (heq : ∀ τ ∈ S, ∀ x (v : TangentSpace I x), HasDerivWithinAt
      (fun t ↦ (g t).inner x v v) (-2 * (g τ).ricciTensor x v v) S τ)
    (hRic : ∀ τ ∈ S, ∀ x (v : TangentSpace I x),
      |(g τ).ricciTensor x v v| ≤ K * (g τ).inner x v v) :
    ContinuousOn (fun t ↦
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      classFillingWidth I F) S :=
  continuousOn_classFillingWidth_of_inner_le F (fun _ _ _ _ ↦ Real.exp_pos _)
    (fun s _ ↦ (Real.tendsto_exp_mul_abs_sub_nhds (2 * K) s).mono_left nhdsWithin_le_nhds)
    (fun s hs t ht x v ↦ Manifold.inner_self_le_exp_mul_and_le_exp_mul_of_ricci_bound
      g hS x v (fun τ hτ ↦ heq τ hτ x v) K (fun τ hτ ↦ hRic τ hτ x v)
      (s := s) (t := t) hs ht)

/-- The real class filling width is continuous under the diagonal Ricci equation
and a uniform quadratic Ricci bound. -/
theorem continuousOn_toReal_classFillingWidth_of_hasDerivWithinAt (hS : Convex ℝ S) (K : ℝ)
    (heq : ∀ τ ∈ S, ∀ x (v : TangentSpace I x), HasDerivWithinAt
      (fun t ↦ (g t).inner x v v) (-2 * (g τ).ricciTensor x v v) S τ)
    (hRic : ∀ τ ∈ S, ∀ x (v : TangentSpace I x),
      |(g τ).ricciTensor x v v| ≤ K * (g τ).inner x v v) :
    ContinuousOn (fun t ↦
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      (classFillingWidth I F).toReal) S :=
  continuousOn_toReal_classFillingWidth_of_inner_le F (fun _ _ _ _ ↦ Real.exp_pos _)
    (fun s _ ↦ (Real.tendsto_exp_mul_abs_sub_nhds (2 * K) s).mono_left nhdsWithin_le_nhds)
    (fun s hs t ht x v ↦ Manifold.inner_self_le_exp_mul_and_le_exp_mul_of_ricci_bound
      g hS x v (fun τ hτ ↦ heq τ hτ x v) K (fun τ hτ ↦ hRic τ hτ x v)
      (s := s) (t := t) hs ht)

/-- Under the diagonal Ricci equation and a uniform quadratic Ricci bound, finiteness at one
included time implies finiteness at any other included time of the convex domain. -/
theorem classFillingWidth_lt_top_of_hasDerivWithinAt (hS : Convex ℝ S) (K : ℝ)
    (heq : ∀ τ ∈ S, ∀ x (v : TangentSpace I x), HasDerivWithinAt
      (fun t ↦ (g t).inner x v v) (-2 * (g τ).ricciTensor x v v) S τ)
    (hRic : ∀ τ ∈ S, ∀ x (v : TangentSpace I x),
      |(g τ).ricciTensor x v v| ≤ K * (g τ).inner x v v)
    {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S)
    (hfin :
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g s).toRiemannianMetric⟩
       classFillingWidth I F) < ⊤) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
     classFillingWidth I F) < ⊤ :=
  classFillingWidth_lt_top_of_inner_le F (g s) (g t) (Real.exp_pos _)
    (fun x v ↦ (Manifold.inner_self_le_exp_mul_and_le_exp_mul_of_ricci_bound g hS x v
      (fun τ hτ ↦ heq τ hτ x v) K (fun τ hτ ↦ hRic τ hτ x v) hs ht).1) hfin

/-- Family filling width is continuous as an extended nonnegative quantity on a
convex time domain with a uniform quadratic Ricci bound. -/
theorem IsRicciFlowOn.continuousOn_familyFillingWidth (hflow : IsRicciFlowOn g S)
    (hS : Convex ℝ S) (K : ℝ)
    (hRic : ∀ t ∈ S, ∀ x (v : TangentSpace I x),
      |(g t).ricciTensor x v v| ≤ K * (g t).inner x v v) :
    ContinuousOn (fun t ↦
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      familyFillingWidth I F) S :=
  continuousOn_familyFillingWidth_of_hasDerivWithinAt F hS K
    (fun τ hτ x v ↦ hflow.hasDerivWithinAt τ hτ x v v) hRic

/-- The extended filling width of a free homotopy class is continuous on a convex
time domain with uniformly bounded quadratic Ricci curvature. -/
theorem IsRicciFlowOn.continuousOn_classFillingWidth (hflow : IsRicciFlowOn g S)
    (hS : Convex ℝ S) (K : ℝ)
    (hRic : ∀ t ∈ S, ∀ x (v : TangentSpace I x),
      |(g t).ricciTensor x v v| ≤ K * (g t).inner x v v) :
    ContinuousOn (fun t ↦
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      classFillingWidth I F) S :=
  continuousOn_classFillingWidth_of_hasDerivWithinAt F hS K
    (fun τ hτ x v ↦ hflow.hasDerivWithinAt τ hτ x v v) hRic

/-- A uniform quadratic Ricci bound propagates finite class filling width from one
included time to any other in the convex time domain. -/
theorem IsRicciFlowOn.classFillingWidth_lt_top_of_lt_top (hflow : IsRicciFlowOn g S)
    (hS : Convex ℝ S) (K : ℝ)
    (hRic : ∀ t ∈ S, ∀ x (v : TangentSpace I x),
      |(g t).ricciTensor x v v| ≤ K * (g t).inner x v v)
    {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S)
    (hfin :
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g s).toRiemannianMetric⟩
       classFillingWidth I F) < ⊤) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
     classFillingWidth I F) < ⊤ :=
  classFillingWidth_lt_top_of_hasDerivWithinAt F hS K
    (fun τ hτ x v ↦ hflow.hasDerivWithinAt τ hτ x v v) hRic hs ht hfin

/-- The real projection of class filling width is continuous on a convex time domain
with uniformly bounded quadratic Ricci curvature.
If the extended width is infinite at every time, its real projection is identically zero. -/
theorem IsRicciFlowOn.continuousOn_toReal_classFillingWidth (hflow : IsRicciFlowOn g S)
    (hS : Convex ℝ S) (K : ℝ)
    (hRic : ∀ t ∈ S, ∀ x (v : TangentSpace I x),
      |(g t).ricciTensor x v v| ≤ K * (g t).inner x v v) :
    ContinuousOn (fun t ↦
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      (classFillingWidth I F).toReal) S :=
  continuousOn_toReal_classFillingWidth_of_hasDerivWithinAt F hS K
    (fun τ hτ x v ↦ hflow.hasDerivWithinAt τ hτ x v v) hRic

end RicciFlow

end TauCeti
