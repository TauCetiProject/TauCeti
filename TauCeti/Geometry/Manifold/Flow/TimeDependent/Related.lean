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
be a differentiable map relating them at all times, `df_x (X u x) = Y u (f x)`. Fixing the clock
gives a map `Prod.map id f` relating their suspensions. Thus wherever the flow of `X` is defined
at `x`, the flow of `Y` is defined at `f x` (`MDifferentiable.mem_timeDependentFlowDomain`).
This uses neither regularity of the fields nor uniqueness of solutions.

For a Hausdorff `C¹` target manifold, suppose `Y` is jointly `C¹` at `(u, f z)` for every source
point `z` and every time `u` between `s` and `t`. Then `f` intertwines the two flows,

`f (φ^X_{s,t} x) = φ^Y_{s,t} (f x)`,

on the domain of the first (`MDifferentiable.apply_timeDependentFlowOf`). The identity also holds
when both flows are undefined, since both return their initial points
(`MDifferentiable.apply_timeDependentFlowOf_of_mem_imp`).

For a proper map between Hausdorff `C¹` manifolds, with the source boundaryless and modeled on
a complete space and both fields jointly `C¹`, the two flow domains correspond
(`MDifferentiable.mem_timeDependentFlowDomain_iff_of_isProperMap`).

For a time-independent field, projecting the suspension gives
`TauCeti.mem_flowDomain_of_mem_timeDependentFlowDomain_const`.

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

/-- **Related maps preserve the domain of time-dependent flows.** Wherever the flow of `X`
from time `s` to time `t` is defined at `x`, the flow of `Y` is defined at `f x`. No regularity
of either field is needed. -/
theorem mem_timeDependentFlowDomain (hf : MDifferentiable I I' f)
    (hXY : ∀ u x, mfderiv I I' f x (X u x) = Y u (f x))
    (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    ((s, t), f x) ∈ timeDependentFlowDomain Y := by
  rw [TauCeti.mem_timeDependentFlowDomain, mem_flowDomain] at h ⊢
  exact (mdifferentiable_id.prodMap hf).maximalIntegralCurveInterval_subset
    (fun p ↦ (hf p.2).mfderiv_prodMap_timeDependentSuspensionField (hXY p.1 p.2)) (s, x) h

variable [T2Space M'] [IsManifold I' 1 M']

/-- **Naturality of time-dependent flows, including times outside both domains.** It suffices
that whenever the flow of `Y` runs from `s` to `t` at `f x`, the flow of `X` does so at `x`.
Only the target field needs to be jointly `C¹`, at `(u, f z)` for every source point `z` and
every time `u` between `s` and `t`. -/
theorem apply_timeDependentFlowOf_of_mem_imp (hf : MDifferentiable I I' f)
    (hY : ∀ u ∈ uIcc s t, ∀ z, ContMDiffAt (𝓘(ℝ, ℝ).prod I') I'.tangent 1
      (fun p : ℝ × M' ↦ (⟨p.2, Y p.1 p.2⟩ : TangentBundle I' M')) (u, f z))
    (hXY : ∀ u x, mfderiv I I' f x (X u x) = Y u (f x))
    (h : ((s, t), f x) ∈ timeDependentFlowDomain Y → ((s, t), x) ∈ timeDependentFlowDomain X) :
    f (timeDependentFlowOf X s t x) = timeDependentFlowOf Y s t (f x) := by
  rw [timeDependentFlowOf_def, timeDependentFlowOf_def]
  rw [TauCeti.mem_timeDependentFlowDomain, TauCeti.mem_timeDependentFlowDomain] at h
  refine congrArg Prod.snd ((mdifferentiable_id.prodMap hf).apply_flowOf_of_contMDiffAt_along ?_
    (fun p ↦ (hf p.2).mfderiv_prodMap_timeDependentSuspensionField (hXY p.1 p.2)) h)
  intro γ hγ hγ₀ u hu
  refine contMDiffWithinAt_timeDependentSuspensionField (hY (γ u).1 ?_ (γ u).2)
  rw [hγ.fst_timeDependentSuspensionField isPreconnected_uIcc left_mem_uIcc hγ₀ hu]
  simpa only [image_const_add_uIcc, add_zero, add_sub_cancel] using
    mem_image_of_mem (s + ·) hu

/-- **Time-dependent flows of related fields are intertwined** wherever the flow of `X` is
defined. The target field need only be jointly `C¹` at `(u, f z)` for every source point `z` and
every time `u` between `s` and `t`. -/
theorem apply_timeDependentFlowOf (hf : MDifferentiable I I' f)
    (hY : ∀ u ∈ uIcc s t, ∀ z, ContMDiffAt (𝓘(ℝ, ℝ).prod I') I'.tangent 1
      (fun p : ℝ × M' ↦ (⟨p.2, Y p.1 p.2⟩ : TangentBundle I' M')) (u, f z))
    (hXY : ∀ u x, mfderiv I I' f x (X u x) = Y u (f x))
    (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    f (timeDependentFlowOf X s t x) = timeDependentFlowOf Y s t (f x) :=
  hf.apply_timeDependentFlowOf_of_mem_imp hY hXY fun _ ↦ h

/-- **Time-dependent flows of related fields over a proper map have corresponding domains.** Let `f`
be a proper differentiable map whose differential carries the field `X u` to the field `Y u` at
every time `u`, with `X` and `Y` jointly `C¹`. The flow of `X` from time `s` to time `t` is defined
at `x` exactly when that of `Y` is defined at `f x`. -/
theorem mem_timeDependentFlowDomain_iff_of_isProperMap [T2Space M] [IsManifold I 1 M]
    [CompleteSpace E] [BoundarylessManifold I M] (hf : MDifferentiable I I' f) (hfp : IsProperMap f)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hY : ContMDiff (𝓘(ℝ, ℝ).prod I') I'.tangent 1
      (fun p : ℝ × M' ↦ (⟨p.2, Y p.1 p.2⟩ : TangentBundle I' M')))
    (hXY : ∀ u x, mfderiv I I' f x (X u x) = Y u (f x)) :
    ((s, t), x) ∈ timeDependentFlowDomain X ↔ ((s, t), f x) ∈ timeDependentFlowDomain Y := by
  -- The proper map `id × f` relates the suspensions of `X` and `Y`.
  rw [TauCeti.mem_timeDependentFlowDomain, TauCeti.mem_timeDependentFlowDomain,
    (mdifferentiable_id.prodMap hf).flowDomain_eq_preimage_of_isProperMap
      (isProperMap_id.prodMap hfp) (contMDiff_timeDependentSuspensionField hX)
      (contMDiff_timeDependentSuspensionField hY)
      (fun p ↦ (hf p.2).mfderiv_prodMap_timeDependentSuspensionField (hXY p.1 p.2))]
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
