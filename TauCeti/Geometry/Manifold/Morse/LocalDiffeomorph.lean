/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Basic
public import TauCeti.Geometry.Manifold.Morse.Hessian

/-!
# Critical points under local diffeomorphisms

Let `π : M → M'` be a `C^n` local diffeomorphism and let `f : M' → ℝ`. Since the differential
of `π` is invertible, the chain rule shows that `x` is a critical point of `f ∘ π` exactly when
`π x` is a critical point of `f`; this holds for any models, with or without boundary.

For nondegeneracy and the Morse index, let `M` and `M'` be boundaryless with the same model. Near
`x`, a chart of `M'` at `π x` composed with `π` is a chart of the maximal atlas of `M`, and in it
the coordinate expression of `f ∘ π` is the coordinate expression of `f`. Since nondegeneracy and
the Morse index of a `C²` function can be read in any chart of the maximal atlas, both are
unchanged under composition with `π`.

This is how Morse data is lifted to a covering space: the critical points of `f ∘ π` are the
preimages of those of `f`, with the same nondegeneracy and indices.

## Main results

* `IsLocalDiffeomorphAt.isManifoldNondegenerateCriticalPoint_comp_iff`: the same for
  nondegenerate critical points.
* `IsLocalDiffeomorphAt.manifoldMorseIndex_comp`: at a critical point the Morse index of `f ∘ π`
  at `x` is that of `f` at `π x`.
* `IsLocalDiffeomorphAt.ker_criticalHessian_eq_map`: at a critical point the differential of `π`
  carries the kernel of the critical Hessian of `f ∘ π` onto that of `f`.
* `IsLocalDiffeomorph.criticalPoints_comp`: the critical set of `f ∘ π`, for a local
  diffeomorphism `π`, is the preimage under `π` of that of `f`.
* `TauCeti.IsMorse.comp_isLocalDiffeomorph`: a Morse function pulls back to a Morse function along
  a smooth local diffeomorphism, for instance to every open submanifold.

## References

* J. Milnor, *Morse Theory*, Princeton University Press, 1963, §2.
-/

public section

open Filter Function Set Topology TauCeti
open scoped ContDiff Manifold

namespace IsLocalDiffeomorphAt

variable {E H M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H M'] {n : WithTop ℕ∞} [IsManifold I n M]
  [IsManifold I n M'] {π : M → M'} {x : M}

/-- **Nondegeneracy under a local diffeomorphism.** If `π` is a `C^n` local diffeomorphism at `x`
with `2 ≤ n`, then `x` is a nondegenerate critical point of `f ∘ π` exactly when `π x` is a
nondegenerate critical point of `f`. -/
theorem isManifoldNondegenerateCriticalPoint_comp_iff
    (hπ : IsLocalDiffeomorphAt I I n π x) (hn : 2 ≤ n) {f : M' → ℝ} :
    IsManifoldNondegenerateCriticalPoint I (f ∘ π) x ↔
      IsManifoldNondegenerateCriticalPoint I f (π x) := by
  have : IsManifold I 2 M := IsManifold.of_le hn
  have : IsManifold I 2 M' := IsManifold.of_le hn
  obtain ⟨e, he, hx, hpt, hcomp⟩ := hπ.exists_mem_maximalAtlas_extend_eventuallyEq
    (IsManifold.chart_mem_maximalAtlas (π x)) (mem_chart_source H (π x))
  have hcomp' : (f ∘ π) ∘ (e.extend I).symm =ᶠ[𝓝 (e.extend I x)]
      f ∘ ((chartAt H (π x)).extend I).symm := hcomp.fun_comp f
  rw [isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_of_le hn he) hx,
    isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (π x)) (mem_chart_source H (π x)), ← hpt]
  exact ⟨fun h ↦ h.congr_of_eventuallyEq hcomp', fun h ↦ h.congr_of_eventuallyEq hcomp'.symm⟩

/-- **The Morse index under a local diffeomorphism.** If `π` is a `C^n` local diffeomorphism at
`x` with `2 ≤ n`, and `π x` is a critical point of a function `f` which is `C²` there, then the
Morse index of `f ∘ π` at `x` is the Morse index of `f` at `π x`. -/
theorem manifoldMorseIndex_comp
    (hπ : IsLocalDiffeomorphAt I I n π x) (hn : 2 ≤ n) {f : M' → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (π x)) (hcrit : π x ∈ criticalPoints I f) :
    manifoldMorseIndex I (f ∘ π) x = manifoldMorseIndex I f (π x) := by
  have : IsManifold I 2 M := IsManifold.of_le hn
  have : IsManifold I 2 M' := IsManifold.of_le hn
  have hcrit' : x ∈ criticalPoints I (f ∘ π) :=
    (hπ.mem_criticalPoints_comp_iff (one_le_two.trans hn)).2 hcrit
  obtain ⟨e, he, hx, hpt, hcomp⟩ := hπ.exists_mem_maximalAtlas_extend_eventuallyEq
    (IsManifold.chart_mem_maximalAtlas (π x)) (mem_chart_source H (π x))
  have hcomp' : (f ∘ π) ∘ (e.extend I).symm =ᶠ[𝓝 (e.extend I x)]
      f ∘ ((chartAt H (π x)).extend I).symm := hcomp.fun_comp f
  rw [manifoldMorseIndex_eq_morseIndex_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_of_le hn he) hx (hf.comp x (hπ.contMDiffAt.of_le hn))
      (mem_criticalPoints.1 hcrit'),
    manifoldMorseIndex_eq_morseIndex_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (π x))
      (mem_chart_source H (π x)) hf (mem_criticalPoints.1 hcrit),
    morseIndex_congr_of_eventuallyEq hcomp', hpt]

omit [IsManifold I n M] [IsManifold I n M'] in
/-- **The kernel of the critical Hessian under a local diffeomorphism.** If `π` is a `C^n` local
diffeomorphism at `x` with `2 ≤ n`, and `π x` is a critical point of a function `f` which is `C²`
there, then the differential of `π` at `x` carries the kernel of the critical Hessian of `f ∘ π`
at `x` onto the kernel of the critical Hessian of `f` at `π x`. This is how a degenerate direction,
such as the tangent direction of a Morse–Bott critical submanifold, is read on a covering space. -/
theorem ker_criticalHessian_eq_map
    (hπ : IsLocalDiffeomorphAt I I n π x) (hn : 2 ≤ n) {f : M' → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (π x)) (hcrit : π x ∈ criticalPoints I f) :
    (criticalHessian I f (π x)).ker =
      (criticalHessian I (f ∘ π) x).ker.map (mfderiv I I π x).toLinearMap := by
  have hD := hπ.isInvertible_mfderiv (two_pos.trans_le hn).ne'
  -- The second-order chain rule at the critical point `π x`.
  have hcomp (u w : TangentSpace I x) : criticalHessian I (f ∘ π) x u w =
      criticalHessian I f (π x) (mfderiv I I π x u) (mfderiv I I π x w) :=
    criticalHessian_comp_apply rfl hf (hπ.contMDiffAt.of_le hn) hcrit u w
  ext v
  simp only [Submodule.mem_map, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hv
    obtain ⟨u, rfl⟩ := hD.surjective v
    refine ⟨u, ContinuousLinearMap.ext fun w ↦ ?_, rfl⟩
    rw [hcomp, hv, zero_apply, zero_apply]
  · rintro ⟨u, hu, rfl⟩
    refine ContinuousLinearMap.ext fun w ↦ ?_
    obtain ⟨w, rfl⟩ := hD.surjective w
    rw [← hcomp, hu, zero_apply, zero_apply]

end IsLocalDiffeomorphAt

namespace IsLocalDiffeomorph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] {n : WithTop ℕ∞}
  {π : M → M'}

/-- **Critical points under a local diffeomorphism.** If `π : M → M'` is a `C^n` local
diffeomorphism with `1 ≤ n`, the critical set of `f ∘ π` is the preimage under `π` of the critical
set of `f`. -/
theorem criticalPoints_comp (hπ : IsLocalDiffeomorph I I' n π) (hn : 1 ≤ n) {f : M' → ℝ} :
    criticalPoints I (f ∘ π) = π ⁻¹' criticalPoints I' f :=
  ext fun x ↦ (hπ x).mem_criticalPoints_comp_iff hn

end IsLocalDiffeomorph

namespace TauCeti

variable {E H M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M] [IsManifold I ∞ M']
  {π : M → M'} {f : M' → ℝ}

/-- **Morse functions pull back along local diffeomorphisms.** If `π` is a smooth local
diffeomorphism between boundaryless manifolds with the same model and `f` is a Morse function, then
`f ∘ π` is a Morse function. In particular the restriction of a Morse function to an open
submanifold is a Morse function. -/
theorem IsMorse.comp_isLocalDiffeomorph (hf : IsMorse I f) (hπ : IsLocalDiffeomorph I I ∞ π) :
    IsMorse I (f ∘ π) := by
  rw [← isMorseOn_univ, isMorseOn_iff_criticalPoints] at hf ⊢
  refine ⟨((contMDiffOn_univ.1 hf.1).comp hπ.contMDiff).contMDiffOn, fun x _ hx ↦ ?_⟩
  have hx' : π x ∈ criticalPoints I f := ((hπ x).mem_criticalPoints_comp_iff (by simp)).1 hx
  exact ((hπ x).isManifoldNondegenerateCriticalPoint_comp_iff (by simp)).2
    (hf.2 _ (mem_univ _) hx')

end TauCeti
