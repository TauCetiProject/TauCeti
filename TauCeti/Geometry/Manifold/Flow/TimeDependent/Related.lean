/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent
import TauCeti.Geometry.Manifold.Flow.Related

/-!
# Naturality of time-dependent flows under related maps

Let `X` and `Y` be time-dependent vector fields on manifolds `M` and `M'`, and let `f : M → M'`
be a differentiable map relating them at all times: `df_x (X u x) = Y u (f x)`. Then `f` carries
the domain of the flow of `X` into that of `Y`. When `Y` is jointly `C¹` on a Hausdorff manifold,
uniqueness of solutions in the target implies that `f` intertwines the two flows,

`f (φ^X_{s,t} x) = φ^Y_{s,t} (f x)`

(`MDifferentiable.apply_timeDependentFlowOf`), wherever the flow of `X` is defined. There the flow
of `Y` is defined at `f x` (`MDifferentiable.mem_timeDependentFlowDomain`). The identity also
holds outside both domains, where the flows fix their initial points. Thus if the two time
domains coincide it holds at every time, even for incomplete fields.
For a time-independent field, projecting the suspension gives
`TauCeti.mem_flowDomain_of_mem_timeDependentFlowDomain_const`. As for autonomous flows
(`TauCeti.Geometry.Manifold.Flow.Related`), no inverse of `f` is needed.
For a `C¹` autonomous field on a Hausdorff manifold, `TauCeti.timeDependentFlowOf_const_eq_flowOf`
identifies the two-time map with the map at elapsed time, even for incomplete fields.
Scaling the field by `c` scales that elapsed time by `c` (`TauCeti.timeDependentFlowOf_const_smul`).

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
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  {X : ℝ → (x : M) → TangentSpace I x} {Y : ℝ → (y : M') → TangentSpace I' y} {f : M → M'}
  {s t : ℝ} {x : M}

/-- Keeping the clock fixed lifts the relation between the fields to their suspensions. -/
theorem mfderiv_prodMap_timeDependentSuspensionField (hf : MDifferentiable I I' f)
    (hXY : ∀ u x, mfderiv I I' f x (X u x) = Y u (f x)) (p : ℝ × M) :
    mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I') (Prod.map id f) p
      (timeDependentSuspensionField X p) =
        timeDependentSuspensionField Y (Prod.map id f p) := by
  rw [mfderiv_prodMap mdifferentiableAt_id (hf p.2), mfderiv_id]
  -- The product derivative acts componentwise on the product tangent space.
  exact Prod.ext ((timeDependentSuspensionField_fst X p).trans
    (timeDependentSuspensionField_fst Y _).symm)
    ((congrArg (mfderiv I I' f p.2) (timeDependentSuspensionField_snd X p)).trans
      ((hXY p.1 p.2).trans (timeDependentSuspensionField_snd Y (Prod.map id f p)).symm))

/-- **Related maps preserve the domain of time-dependent flows.** Let `f` be a differentiable map
whose differential carries the field `X u` to the field `Y u` at every time `u`.
Wherever the time-dependent flow of `X` from time `s` to time `t` is defined at `x`, the flow
of `Y` from time `s` to time `t` is defined at `f x`. -/
theorem mem_timeDependentFlowDomain (hf : MDifferentiable I I' f)
    (hXY : ∀ u x, mfderiv I I' f x (X u x) = Y u (f x))
    (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    ((s, t), f x) ∈ timeDependentFlowDomain Y := by
  have hd := (mdifferentiable_id (I := 𝓘(ℝ, ℝ)) (M := ℝ)).prodMap hf
  exact TauCeti.mem_timeDependentFlowDomain.mpr (mem_flowDomain.mpr
    (hd.maximalIntegralCurveInterval_subset (hf.mfderiv_prodMap_timeDependentSuspensionField hXY)
      (s, x) (mem_flowDomain.mp (TauCeti.mem_timeDependentFlowDomain.mp h))))

/-- **Time-dependent flows of related fields are intertwined.** Let `f` be a differentiable map
whose differential carries the field `X u` to the field `Y u` at every time `u`, with `Y`
jointly `C¹` on a Hausdorff target. If existence from `s` to `t` at `f x` implies existence
at `x`, then `f (φ^X_{s,t} x) = φ^Y_{s,t} (f x)`. This includes the case where neither flow
is defined at the given times. -/
theorem apply_timeDependentFlowOf [T2Space M'] [IsManifold I' 1 M'] (hf : MDifferentiable I I' f)
    (hY : ContMDiff (𝓘(ℝ, ℝ).prod I') I'.tangent 1
      (fun p : ℝ × M' ↦ (⟨p.2, Y p.1 p.2⟩ : TangentBundle I' M')))
    (hXY : ∀ u x, mfderiv I I' f x (X u x) = Y u (f x))
    (h : ((s, t), f x) ∈ timeDependentFlowDomain Y → ((s, t), x) ∈ timeDependentFlowDomain X) :
    f (timeDependentFlowOf X s t x) = timeDependentFlowOf Y s t (f x) := by
  have hd := (mdifferentiable_id (I := 𝓘(ℝ, ℝ)) (M := ℝ)).prodMap hf
  rw [timeDependentFlowOf_def, timeDependentFlowOf_def]
  exact congrArg Prod.snd (hd.apply_flowOf_of_mem_imp (contMDiff_timeDependentSuspensionField hY)
    (hf.mfderiv_prodMap_timeDependentSuspensionField hXY)
    (TauCeti.mem_timeDependentFlowDomain.mp ∘ h ∘ TauCeti.mem_timeDependentFlowDomain.mpr))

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

/-- On a Hausdorff manifold, the time-dependent flow of an autonomous `C¹` field agrees
with its maximal flow at the elapsed time. Both maps fix points outside the domain. -/
theorem timeDependentFlowOf_const_eq_flowOf [T2Space M] [IsManifold I 1 M]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (s t : ℝ) :
    timeDependentFlowOf (fun _ ↦ v) s t = flowOf v (t - s) := by
  funext x
  by_cases h : (t - s, x) ∈ flowDomain v
  · exact (timeDependentFlowOf_const_eq_flowOf_of_mem hv h).2
  · rw [timeDependentFlowOf_of_notMem (mt mem_flowDomain_of_mem_timeDependentFlowDomain_const h),
      flowOf_of_notMem h]

/-- For an autonomous C¹ field `v` on a Hausdorff manifold, flowing the field `c • v` from
time `s` to time `t` gives the time-`(t - s) * c` map of `v`, including when `c = 0` and outside
the domains of definition. -/
theorem timeDependentFlowOf_const_smul [T2Space M] [IsManifold I 1 M]
    {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (c s t : ℝ) :
    timeDependentFlowOf (fun _ ↦ c • v) s t = flowOf v ((t - s) * c) := by
  rw [timeDependentFlowOf_const_eq_flowOf (ContMDiff.const_smul_section (a := c) hv),
    flowOf_smul hv]

end TauCeti
