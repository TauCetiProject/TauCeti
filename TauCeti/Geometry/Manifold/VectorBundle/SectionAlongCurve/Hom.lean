/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Linear maps out of the fibres applied to a section along a curve

Let `W` be a section of a vector bundle `V` along a curve `γ`, and let `A r : V (γ r) →L G` be a
family of continuous linear maps from the fibres into a fixed normed space `G`, continuous as a
section of the bundle of linear maps `V →L G` along `γ`. At a parameter `t` where `W` vanishes,
the vector-valued map `r ↦ A r (W r)` has derivative `A t` applied to the derivative of the
coordinate reading of `W` in the canonical trivialization at `γ t`
(`TauCeti.Manifold.hasDerivWithinAt_clm_apply_of_eq_zero`,
`TauCeti.Manifold.hasDerivAt_clm_apply_of_eq_zero`). In coordinates `A r (W r)` is `a r (w r)`
for the operators `a r` read in that trivialization and the coordinates `w r` of `W r`, and the
variation of `a` is multiplied by `w t = 0`, so only continuity of `A` is needed.

For the tangent bundle and `A r` the differential of a map `φ` into a vector space at `γ r`, this
says that at a zero of a vector field along `γ` the derivative of its image under `dφ` is `dφ`
applied to its intrinsic derivative there, the derivative of its coordinates in any chart. It
compares an intrinsically defined linearization at a zero of a section with its reading under a
map into a vector space.
-/

public section

open Bundle Filter
open scoped Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

variable (γ : 𝕜 → M) (W : ∀ t, V (γ t))

/-- **Differentiating a linear map applied to a section at its zero.** Let `A r` be continuous
linear maps from the fibres of `V` along `γ` into `G`, continuous within `s` at `t` as a section
of the bundle of linear maps `V →L G`. If `W` vanishes at `t` and its coordinate reading in the
canonical trivialization at `γ t` has derivative `w` within `s` at `t`, then `r ↦ A r (W r)` has
derivative `A t` applied to the vector of `V (γ t)` with coordinates `w`. -/
theorem hasDerivWithinAt_clm_apply_of_eq_zero (A : ∀ r, V (γ r) →L[𝕜] G) {s : Set 𝕜} {t : 𝕜}
    {w : F}
    (hA : ContinuousWithinAt (fun r ↦ TotalSpace.mk' (F →L[𝕜] G)
      (E := fun x ↦ V x →L[𝕜] G) (γ r) (A r)) s t)
    (hW : HasDerivWithinAt (sectionCoord 𝕜 (F := F) γ W (γ t)) w s t) (hzero : W t = 0) :
    HasDerivWithinAt (fun r ↦ A r (W r))
      (A t ((trivializationAt F V (γ t)).symmL 𝕜 (γ t) w)) s t := by
  let e := trivializationAt F V (γ t)
  let a : 𝕜 → F →L[𝕜] G := fun r ↦ A r ∘L e.symmL 𝕜 (γ r)
  have hbase : γ t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (γ t)
  have hAc := (continuousWithinAt_hom_bundle _ _).1 hA
  -- The operators read in the trivialization at `γ t`; the target bundle is trivial.
  have ha : ContinuousWithinAt a s t := by
    simpa only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp] using hAc.2
  have hnear : ∀ᶠ r in 𝓝[s] t, γ r ∈ e.baseSet :=
    hAc.1.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hbase)
  have hread (r : 𝕜) (hr : γ r ∈ e.baseSet) :
      A r (W r) = a r (sectionCoord 𝕜 (F := F) γ W (γ t) r) := by
    simp only [a, ContinuousLinearMap.comp_apply, sectionCoord_apply]
    rw [e.symmL_continuousLinearMapAt hr]
  have h0 : sectionCoord 𝕜 (F := F) γ W (γ t) t = 0 := by
    simp only [sectionCoord_apply, hzero, map_zero]
  have hd := (hW.hasFDerivWithinAt.clm_apply_of_eq_zero ha h0).hasDerivWithinAt
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul, a] at hd
  exact hd.congr_of_eventuallyEq (hnear.mono hread) (hread t hbase)

/-- **Differentiating a linear map applied to a section at its zero.** Let `A r` be continuous
linear maps from the fibres of `V` along `γ` into `G`, continuous at `t` as a section of the
bundle of linear maps `V →L G`. If `W` vanishes at `t` and its coordinate reading in the
canonical trivialization at `γ t` has derivative `w` at `t`, then `r ↦ A r (W r)` has derivative
`A t` applied to the vector of `V (γ t)` with coordinates `w`. -/
theorem hasDerivAt_clm_apply_of_eq_zero (A : ∀ r, V (γ r) →L[𝕜] G) {t : 𝕜} {w : F}
    (hA : ContinuousAt (fun r ↦ TotalSpace.mk' (F →L[𝕜] G)
      (E := fun x ↦ V x →L[𝕜] G) (γ r) (A r)) t)
    (hW : HasDerivAt (sectionCoord 𝕜 (F := F) γ W (γ t)) w t) (hzero : W t = 0) :
    HasDerivAt (fun r ↦ A r (W r)) (A t ((trivializationAt F V (γ t)).symmL 𝕜 (γ t) w)) t := by
  rw [← hasDerivWithinAt_univ] at hW ⊢
  exact hasDerivWithinAt_clm_apply_of_eq_zero γ W A hA.continuousWithinAt hW hzero

end TauCeti.Manifold
