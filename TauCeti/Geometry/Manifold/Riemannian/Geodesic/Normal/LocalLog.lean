/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Smooth local logarithms with changing centres

A local inverse of the variable-base exponential is smooth near a normal centre and target
pair. On other nearby pairs where the same radius defines a normal domain and the target
lies in its image, injectivity on the tangent ball identifies the inverse with the native
Riemannian logarithm.
-/

public section

open Bundle Filter Manifold Metric Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {r : ℝ}

/-- The native variable-base logarithm agrees with a smooth local map near a pair that belongs
to a normal ball of radius `r`, on all nearby pairs that belong to a normal ball of the same
radius about their respective centres. -/
theorem exists_contMDiffAt_eventuallyEq_riemannianLog {q p : M}
    (hq : IsNormalDomain I M q (ball 0 r)) (hp : p ∈ riemannianExp I M q '' ball 0 r) :
    let S := {y : M × M | IsNormalDomain I M y.1 (ball 0 r) ∧
      y.2 ∈ riemannianExp I M y.1 '' ball 0 r}
    ∃ L : M × M → TangentBundle I M, ContMDiffAt (I.prod I) I.tangent ∞ L (q, p) ∧
      L =ᶠ[𝓝[S] (q, p)] fun y ↦ ⟨y.1, riemannianLog I M y.1 (ball 0 r) y.2⟩ := by
  let S := {y : M × M | IsNormalDomain I M y.1 (ball 0 r) ∧
    y.2 ∈ riemannianExp I M y.1 '' ball 0 r}
  let F (z : TangentBundle I M) := (z.proj, riemannianExp I M z.proj z.snd)
  let z : TangentBundle I M := ⟨q, riemannianLog I M q (ball 0 r) p⟩
  have hz : z.snd ∈ ball 0 r := riemannianLog_mem hp
  have hF : F z = (q, p) := Prod.ext rfl (riemannianExp_riemannianLog hp)
  have he : IsLocalDiffeomorphAt I.tangent (I.prod I) ∞ F z :=
    isLocalDiffeomorphAt_prodMk_proj_riemannianExp (hq.subset_expDomain hz)
      (hq.isLocalDiffeomorphOn ⟨_, hz⟩)
  let L : M × M → TangentBundle I M := he.localInverse
  have hL : ContMDiffAt (I.prod I) I.tangent ∞ L (q, p) := hF ▸ he.contMDiffAt_localInverse
  have hL₀ : L (q, p) = z := hF ▸ he.localInverse_left_inv he.localInverse_mem_target
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hnorm : ∀ᶠ y in 𝓝 (q, p), ‖(L y).snd‖ < r := by
    change L ⁻¹' {w : TangentBundle I M | ‖w.snd‖ < r} ∈ 𝓝 (q, p)
    refine hL.continuousAt.preimage_mem_nhds ?_
    rw [hL₀]
    exact (isOpen_lt (TauCeti.continuous_norm_bundle E _) continuous_const).mem_nhds
      (mem_ball_zero_iff.1 hz)
  have hright : ∀ᶠ y in 𝓝 (q, p), F (L y) = y := hF ▸ he.localInverse_eventuallyEq_right
  refine ⟨L, hL, ?_⟩
  change _ =ᶠ[𝓝[S] (q, p)] _
  filter_upwards [self_mem_nhdsWithin, hnorm.filter_mono nhdsWithin_le_nhds,
    hright.filter_mono nhdsWithin_le_nhds] with y hy hynorm hyF
  have hproj : (L y).proj = y.1 := congrArg Prod.fst hyF
  have hFy : F ⟨y.1, riemannianLog I M y.1 (ball 0 r) y.2⟩ = y :=
    Prod.ext rfl (riemannianExp_riemannianLog hy.2)
  exact (injOn_prodMk_proj_riemannianExp
      (W := {x | IsNormalDomain I M x (ball 0 r)}) (fun _ hx ↦ hx.injOn))
    ⟨hproj ▸ hy.1, hynorm⟩ ⟨hy.1, mem_ball_zero_iff.1 (riemannianLog_mem hy.2)⟩
    (hyF.trans hFy.symm)

/-- The native logarithm is smooth on the set of normal centre-target pairs with fixed radius,
in the sense of smoothness within that set. -/
theorem contMDiffOn_totalSpaceMk_riemannianLog_normalDomainPairs :
    ContMDiffOn (I.prod I) I.tangent ∞
      (fun y : M × M ↦
        (⟨y.1, riemannianLog I M y.1 (ball 0 r) y.2⟩ : TangentBundle I M))
      {y : M × M | IsNormalDomain I M y.1 (ball 0 r) ∧
        y.2 ∈ riemannianExp I M y.1 '' ball 0 r} := by
  intro y hy
  obtain ⟨L, hL, hLlog⟩ := exists_contMDiffAt_eventuallyEq_riemannianLog hy.1 hy.2
  exact hL.contMDiffWithinAt.congr_of_eventuallyEq_of_mem hLlog.symm hy

end TauCeti.Manifold
