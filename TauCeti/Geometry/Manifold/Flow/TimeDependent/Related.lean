/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent
import TauCeti.Geometry.Manifold.Flow.Related
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Naturality of time-dependent flows under related maps

Let `X` and `Y` be time-dependent vector fields on manifolds `M` and `M'`, and let `f : M → M'`
be a differentiable map relating them at all times: `df_x (X u x) = Y u (f x)`. Then `f` carries
the curves of the time-dependent flow of `X` to solutions of the equation of `Y`, and by uniqueness
of solutions it intertwines the two flows,

`f (φ^X_{s,t} x) = φ^Y_{s,t} (f x)`

(`MDifferentiable.apply_timeDependentFlowOf`), wherever the flow of `X` is defined; there the flow
of `Y` is defined at `f x` (`MDifferentiable.mem_timeDependentFlowDomain`). No completeness is
needed. If `f` is proper, the flow of `X` is defined at `x` exactly when that of `Y` is defined at
`f x` (`MDifferentiable.mem_timeDependentFlowDomain_iff_of_isProperMap`). For a time-independent
field, projecting the suspension gives
`TauCeti.mem_flowDomain_of_mem_timeDependentFlowDomain_const`. As for autonomous flows
(`TauCeti.Geometry.Manifold.Flow.Related`), no inverse of `f` is needed.

For instance, when a group acts on `M` by maps `y ↦ g • y` whose differentials carry `X u` to
itself, every time map of the flow of `X` commutes with the action. This is how a Moser isotopy
built from invariant data is shown to be equivariant.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013),
  Proposition 9.6 (naturality of integral curves) and Theorem 9.48 (time-dependent flows).
-/

public section

noncomputable section

open Set
open scoped Manifold

namespace MDifferentiable

open TauCeti

variable {E H M E' H' M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [T2Space M'] [IsManifold I' 1 M']
  {X : ℝ → (x : M) → TangentSpace I x} {Y : ℝ → (y : M') → TangentSpace I' y} {f : M → M'}
  {s t : ℝ} {x : M}

omit [T2Space M'] [IsManifold I' 1 M'] in
/-- If `f` relates `X` to `Y`, the image under `f` of a curve of the flow of `X` solves the equation
of `Y` wherever that curve is defined. -/
private theorem hasMFDerivAt_apply_timeDependentFlowOf (hf : MDifferentiable I I' f)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hXY : ∀ u x, mfderiv I I' f x (X u x) = Y u (f x)) {u : ℝ}
    (hu : ((s, u), x) ∈ timeDependentFlowDomain X) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I' (fun u ↦ f (timeDependentFlowOf X s u x)) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Y u (f (timeDependentFlowOf X s u x)))) := by
  refine ((hf _).hasMFDerivAt.comp u (hasMFDerivAt_timeDependentFlowOf hX hu)).congr_mfderiv ?_
  simpa only [hXY] using! (mfderiv I I' f (timeDependentFlowOf X s u x)).comp_smulRight
    (1 : ℝ →L[ℝ] ℝ) (X u (timeDependentFlowOf X s u x))

omit [T2Space M'] [IsManifold I' 1 M'] in
/-- **Related maps preserve the domain of time-dependent flows.** Let `f` be a differentiable map
whose differential carries the field `X u` to the field `Y u` at every time `u`, with `X` jointly
`C¹`. Wherever the time-dependent flow of `X` from time `s` to time `t` is defined at `x`, the flow
of `Y` from time `s` to time `t` is defined at `f x`. -/
theorem mem_timeDependentFlowDomain (hf : MDifferentiable I I' f)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hXY : ∀ u x, mfderiv I I' f x (X u x) = Y u (f x))
    (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    ((s, t), f x) ∈ timeDependentFlowDomain Y := by
  obtain ⟨a, b, hs, ht, hab⟩ := exists_Ioo_of_mem_timeDependentFlowDomain h
  have h' := mem_timeDependentFlowDomain_of_hasMFDerivAt
    (fun u hu ↦ hasMFDerivAt_apply_timeDependentFlowOf hf hX hXY (hab u hu)) hs ht
  rwa [timeDependentFlowOf_self] at h'

/-- **Time-dependent flows of related fields are intertwined.** Let `f` be a differentiable map
whose differential carries the field `X u` to the field `Y u` at every time `u`, with `X` and `Y`
jointly `C¹`. Wherever the time-dependent flow of `X` from time `s` to time `t` is defined at `x`,
`f` carries it to that of `Y`: `f (φ^X_{s,t} x) = φ^Y_{s,t} (f x)`. -/
theorem apply_timeDependentFlowOf (hf : MDifferentiable I I' f)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hY : ContMDiff (𝓘(ℝ, ℝ).prod I') I'.tangent 1
      (fun p : ℝ × M' ↦ (⟨p.2, Y p.1 p.2⟩ : TangentBundle I' M')))
    (hXY : ∀ u x, mfderiv I I' f x (X u x) = Y u (f x))
    (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    f (timeDependentFlowOf X s t x) = timeDependentFlowOf Y s t (f x) := by
  obtain ⟨a, b, hs, ht, hab⟩ := exists_Ioo_of_mem_timeDependentFlowDomain h
  -- On a common interval of existence, the image under `f` of the curve of the flow of `X` solves
  -- the equation of `Y`.
  have h' := timeDependentFlowOf_eq_of_hasMFDerivAt (fun _ _ ↦ hY.contMDiffAt)
    (fun u hu ↦ hasMFDerivAt_apply_timeDependentFlowOf hf hX hXY (hab u hu)) hs ht
  rwa [timeDependentFlowOf_self, eq_comm] at h'

/-- **Time-dependent flows of related fields over a proper map have corresponding domains.** Let `f`
be a proper differentiable map whose differential carries the field `X u` to the field `Y u` at
every time `u`, with `X` and `Y` jointly `C¹`. The flow of `X` from time `s` to time `t` is defined
at `x` exactly when that of `Y` is defined at `f x`. -/
theorem mem_timeDependentFlowDomain_iff_of_isProperMap [CompleteSpace E]
    [BoundarylessManifold I M] (hf : MDifferentiable I I' f) (hfp : IsProperMap f)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hY : ContMDiff (𝓘(ℝ, ℝ).prod I') I'.tangent 1
      (fun p : ℝ × M' ↦ (⟨p.2, Y p.1 p.2⟩ : TangentBundle I' M')))
    (hXY : ∀ u x, mfderiv I I' f x (X u x) = Y u (f x)) :
    ((s, t), x) ∈ timeDependentFlowDomain X ↔ ((s, t), f x) ∈ timeDependentFlowDomain Y := by
  -- The proper map `id × f` relates the suspensions of `X` and `Y`.
  have hrel (p : ℝ × M) : mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I') (Prod.map id f) p
      (timeDependentSuspensionField X p) = timeDependentSuspensionField Y (Prod.map id f p) := by
    rw [mfderiv_prodMap mdifferentiableAt_id (hf p.2), mfderiv_id]
    refine Prod.ext ?_ ?_
    · exact (timeDependentSuspensionField_fst X p).trans (timeDependentSuspensionField_fst Y _).symm
    · exact (congrArg _ (timeDependentSuspensionField_snd X p)).trans
        ((hXY p.1 p.2).trans (timeDependentSuspensionField_snd Y (Prod.map id f p)).symm)
  rw [TauCeti.mem_timeDependentFlowDomain, TauCeti.mem_timeDependentFlowDomain,
    (mdifferentiable_id.prodMap hf).flowDomain_eq_preimage_of_isProperMap
      (isProperMap_id.prodMap hfp) (contMDiff_timeDependentSuspensionField hX)
      (contMDiff_timeDependentSuspensionField hY) hrel]
  simp only [Set.mem_preimage, Prod.map_apply, id_eq]

end MDifferentiable

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Projecting the suspension of a time-independent field `v` gives a trajectory of `v`,
so membership in the two-time domain implies membership in the domain of `flowOf` at `t - s`. -/
theorem mem_flowDomain_of_mem_timeDependentFlowDomain_const {v : (x : M) → TangentSpace I x}
    {s t : ℝ} {x : M} (h : ((s, t), x) ∈ timeDependentFlowDomain (fun _ ↦ v)) :
    (t - s, x) ∈ flowDomain v := by
  have hproj (p : ℝ × M) :
      mfderiv (𝓘(ℝ, ℝ).prod I) I Prod.snd p
        (timeDependentSuspensionField (fun _ ↦ v) p) = v p.2 := by
    rw [mfderiv_snd]
    exact timeDependentSuspensionField_snd (fun _ ↦ v) p
  exact mem_flowDomain.mpr (mdifferentiable_snd.maximalIntegralCurveInterval_subset
    hproj (s, x) (mem_flowDomain.mp (mem_timeDependentFlowDomain.mp h)))

end TauCeti
