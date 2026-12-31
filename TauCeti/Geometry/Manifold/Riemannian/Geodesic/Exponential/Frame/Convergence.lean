/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Basic
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Topology.UniformSpace.HeineCantor
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Convergence of exponential maps in moving orthonormal frames

The exponential is jointly continuous in the frame and the coordinate vector on its domain,
giving uniform convergence on compact sets of coordinate vectors and along uniformly convergent
coordinate maps whose limiting image lies in such a set. The companion result
`TauCeti.OrthonormalFrameBundle.exists_subseq_tendsto` supplies convergent subsequences of
orthonormal frames over convergent sequences of centres.
-/

public noncomputable section

open Bundle Filter Manifold Metric Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local notation "Frames[" N "," V "]" => OrthonormalFrameBundle ℝ F (TangentSpace J : N → Type _) V

variable [J.Boundaryless]

section ContinuousAt

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- The native exponential, evaluated in a moving orthonormal frame, is jointly continuous on
its domain. -/
theorem continuousAt_riemannianExp_frame (e : Frames[N,V]) (x : V)
    (hx : e.frame x ∈ expDomain J N e.proj) :
    ContinuousAt
      (fun z : Frames[N,V] × V ↦ riemannianExp J N z.1.proj (z.1.frame z.2)) (e, x) := by
  have : FiniteDimensional ℝ V := e.finiteDimensional
  have hcont := OrthonormalFrameBundle.continuous_totalSpaceMk_frame_apply
    (𝕜 := ℝ) (F := F) (E := (TangentSpace J : N → Type _)) (V := V)
  exact (continuousOn_riemannianExp_tangentBundle.continuousAt
    (isOpen_setOfPred_mem_expDomain.mem_nhds hx)).comp hcont.continuousAt

end ContinuousAt

variable {N : Type*} [UniformSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- Exponential maps in converging orthonormal frames converge uniformly on a compact set of
coordinate points where the limiting exponential is defined. -/
theorem _root_.IsCompact.tendstoUniformlyOn_riemannianExp_frame {S : Set V} (hS : IsCompact S)
    {α : Type*} {l : Filter α} {e : α → Frames[N,V]} {e₀ : Frames[N,V]}
    (he : Tendsto e l (𝓝 e₀)) (hSexp : ∀ x ∈ S, e₀.frame x ∈ expDomain J N e₀.proj) :
    TendstoUniformlyOn (fun i x ↦ riemannianExp J N (e i).proj ((e i).frame x))
      (fun x ↦ riemannianExp J N e₀.proj (e₀.frame x)) l S := by
  have : T1Space N := J.t1Space N
  have h := hS.tendstoUniformlyOn_of_continuousAt
    (Φ := fun (e : Frames[N,V]) x ↦ riemannianExp J N e.proj (e.frame x))
    (fun x hx ↦ continuousAt_riemannianExp_frame e₀ x (hSexp x hx))
  intro U hU
  exact he (h U hU)

/-- Uniform convergence of coordinate maps implies uniform convergence after exponentiation in
converging orthonormal frames, when the limiting coordinate image lies in a compact subset of the
limiting exponential domain. -/
theorem _root_.IsCompact.tendstoUniformlyOn_riemannianExp_frame_comp {K : Set V}
    (hK : IsCompact K) {α X : Type*} {l : Filter α} {e : α → Frames[N,V]} {e₀ : Frames[N,V]}
    (he : Tendsto e l (𝓝 e₀)) (hKexp : ∀ x ∈ K, e₀.frame x ∈ expDomain J N e₀.proj)
    {S : Set X} {v : α → X → V} {v₀ : X → V} (hv : TendstoUniformlyOn v v₀ l S)
    (hmap₀ : MapsTo v₀ S K) :
    TendstoUniformlyOn (fun i y ↦ riemannianExp J N (e i).proj ((e i).frame (v i y)))
      (fun y ↦ riemannianExp J N e₀.proj (e₀.frame (v₀ y))) l S := by
  have : T1Space N := J.t1Space N
  have : FiniteDimensional ℝ V := e₀.finiteDimensional
  have : ProperSpace V := FiniteDimensional.proper_rclike ℝ V
  have hd : IsOpen (e₀.frame ⁻¹' expDomain J N e₀.proj) :=
    (isOpen_expDomain e₀.proj).preimage e₀.frame.continuous
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open hd hKexp
  have hc : IsCompact (cthickening δ K) := hK.cthickening
  have hm := hv.eventually_mapsTo hmap₀ hK
    (isOpen_thickening.mem_nhdsSet.2 (self_subset_thickening hδ K))
  have hg : ContinuousOn (fun x ↦ riemannianExp J N e₀.proj (e₀.frame x))
      (cthickening δ K) := fun x hx ↦
    ((continuousAt_riemannianExp_frame e₀ x (hδK hx)).comp
      (f := fun z : V ↦ (e₀, z)) (x := x)
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  exact (hc.tendstoUniformlyOn_riemannianExp_frame he hδK).comp_tendstoUniformlyOn
    (hc.uniformContinuousOn_of_continuous hg) hv
    (hm.mono fun _ hi ↦ hi.mono_right (thickening_subset_cthickening δ K))
    (hmap₀.mono_right (self_subset_cthickening K))

end TauCeti.Manifold
