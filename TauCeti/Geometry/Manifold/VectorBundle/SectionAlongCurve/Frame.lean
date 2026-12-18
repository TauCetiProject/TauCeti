/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Coefficients of sections in a moving frame along a curve

Let `V` be a vector bundle with model fibre `F` over a manifold `M`, and let `γ` be a curve in
`M`. A family of linear maps `Φ r : F → V (γ r)`, such as a frame of `V` along the curve, reads a
section `W` along `γ` through its coefficients `ζ`, with `Φ r (ζ r) = W r`. This file proves that
the coefficients are as regular as the frame and the section: if the fields `r ↦ Φ r v` and the
section `W` have coordinate readings (`TauCeti.Manifold.sectionCoord`) differentiable at `t`, and
`Φ t` is bijective, then `ζ` is differentiable at `t`
(`TauCeti.Manifold.differentiableAt_of_eventually_apply_eq`).

Read in the trivialization of `V` at `γ t`, the frame becomes a family `T r` of endomorphisms of
`F`, differentiable at `t` because each `T r v` is (`TauCeti.differentiableAt_clm_apply`), and
invertible at `t`. Invertibility is an open condition, and near `t` the coefficients are
`ζ r = T(r)⁻¹ c(r)` for the coordinate reading `c` of `W`; inversion is differentiable on the
units of the complete normed ring of endomorphisms (`differentiableAt_inverse`).

This is how a field along a map is turned into its coefficient function in a frame, so that
covariant equations along the map become ordinary differential equations for the coefficients.
-/

public section

open Bundle Filter
open scoped Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- **Coefficients of a section in a moving frame are differentiable.** Let `Φ r : F → V (γ r)` be
continuous linear maps along a curve `γ`, such as a frame of `V` along the curve, whose fields
`r ↦ Φ r v` have coordinate readings differentiable at `t`, with `Φ t` bijective. If `ζ` gives the
coefficients of a section `W` in them near `t`, `Φ r (ζ r) = W r`, and the coordinate reading of
`W` is differentiable at `t`, then `ζ` is differentiable at `t`. -/
theorem differentiableAt_of_eventually_apply_eq [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    {γ : 𝕜 → M} (Φ : ∀ r, F →L[𝕜] V (γ r)) {W : ∀ r, V (γ r)} {ζ : 𝕜 → F} {t : 𝕜}
    (hΦ : ∀ v, DifferentiableAt 𝕜 (sectionCoord 𝕜 (F := F) γ (fun r ↦ Φ r v) (γ t)) t)
    (hΦt : Function.Bijective (Φ t))
    (hW : DifferentiableAt 𝕜 (sectionCoord 𝕜 (F := F) γ W (γ t)) t)
    (hζ : ∀ᶠ r in 𝓝 t, Φ r (ζ r) = W r) :
    DifferentiableAt 𝕜 ζ t := by
  have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  set e := trivializationAt F V (γ t)
  -- The frame read in the trivialization at `γ t`.
  set T : 𝕜 → F →L[𝕜] F := fun r ↦ (e.continuousLinearMapAt 𝕜 (γ r)).comp (Φ r) with hTdef
  have hT : DifferentiableAt 𝕜 T t := differentiableAt_clm_apply.mpr fun v ↦ by
    convert hΦ v using 1
    ext r
    rw [sectionCoord_apply, hTdef, ContinuousLinearMap.comp_apply]
  have hunit : IsUnit (T t) := by
    have hb := FiberBundle.mem_baseSet_trivializationAt F V (γ t)
    rw [ContinuousLinearMap.isUnit_iff_bijective, hTdef, ContinuousLinearMap.coe_comp,
      ← e.coe_continuousLinearEquivAt_eq (R := 𝕜) hb]
    exact (e.continuousLinearEquivAt 𝕜 (γ t) hb).bijective.comp hΦt
  -- Near `t`, `T r` is invertible and carries `ζ r` to the coordinate reading of `W r`.
  refine (((differentiableAt_inverse hunit).comp t hT).clm_apply hW).congr_of_eventuallyEq ?_
  filter_upwards [hζ, hT.continuousAt.eventually (Units.isOpen.mem_nhds hunit)] with r hr hr'
  have hTr : T r (ζ r) = sectionCoord 𝕜 (F := F) γ W (γ t) r := by
    rw [hTdef, ContinuousLinearMap.comp_apply, hr, sectionCoord_apply]
  rw [Function.comp_apply, ← hTr, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hr',
    one_apply_eq_self]

end TauCeti.Manifold
