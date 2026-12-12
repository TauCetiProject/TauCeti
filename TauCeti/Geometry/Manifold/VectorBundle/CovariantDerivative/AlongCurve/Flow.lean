/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.TimeDependentFlow

/-!
# The covariant variational equation of an autonomous flow

The differential of the flow of a `C²` vector field satisfies the variational equation
of a torsion-free connection on the flow domain. The time maps agree near each point
with those of the time-independent specialization of the two-time flow.
-/

public section

open Filter TauCeti
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 2 M] [BoundarylessManifold I M]

/-- For a torsion-free connection, the covariant derivative of the linearized autonomous
flow is the derivative of the generating field in the direction of the moved tangent vector. -/
theorem alongCurve_mfderiv_flowOf
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (htor : cov.IsTorsionFree)
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 2 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    {x : M} {t : ℝ} (ht : (t, x) ∈ flowDomain X) (v : TangentSpace I x) :
    alongCurve cov (fun u ↦ flowOf X u x) (fun u ↦ mfderiv I I (flowOf X u) x v) t =
      cov X (flowOf X t x) (mfderiv I I (flowOf X t) x v) := by
  have hX₁ := hX.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have htd : ((0, t), x) ∈ timeDependentFlowDomain (fun _ ↦ X) :=
    (timeDependentFlowOf_const_eq_flowOf_of_mem hX₁ (by simpa only [sub_zero] using ht)).1
  have hev := eventually_flowOf_eventuallyEq_timeDependentFlowOf_of_mem hX₁ ht
  have hγ : (fun u ↦ flowOf X u x) =ᶠ[𝓝 t]
      (fun u ↦ timeDependentFlowOf (fun _ ↦ X) 0 u x) :=
    hev.mono fun _ hu ↦ hu.self_of_nhds
  have hV : ∀ᶠ u in 𝓝 t, (mfderiv I I (flowOf X u) x v : E) =
      mfderiv I I (timeDependentFlowOf (fun _ ↦ X) 0 u) x v := by
    filter_upwards [hev] with u hu
    rw [hu.mfderiv_eq]
    -- The two tangent fibres both use the model space `E` as their underlying type.
    rfl
  have hleft := alongCurve_congr_heq cov (fun u ↦ mfderiv I I (flowOf X u) x v)
    hγ (hV.mono fun _ hu ↦ heq_of_eq hu)
  have hright := congrArg₂ (fun (p : M) (w : E) ↦ (cov X p w : E))
    hγ.self_of_nhds hV.self_of_nhds
  exact (eq_of_heq hleft).trans
    ((alongCurve_mfderiv_timeDependentFlowOf cov htor (hX.comp contMDiff_snd) htd v).trans
      hright.symm)

end CovariantDerivative
