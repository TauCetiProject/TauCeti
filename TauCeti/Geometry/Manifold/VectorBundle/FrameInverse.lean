/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension

/-!
# Regularity of coordinates in a frame along a map

Let `V` be a vector bundle over `B`, let `b : P → B` be a map, and let `Φ p : G → V (b p)` be linear
maps from a fixed finite-dimensional space, whose values `p ↦ Φ p v` are `C^n` sections of `V` along
`b`. Where `Φ p₀` is invertible, `Φ` is a frame along `b`, and a `C^n` section `s` along `b` has
`C^n` coordinates `(Φ p)⁻¹ (s p)` near `p₀` (`ContMDiffAt.inverse_frame_apply`).

`ContMDiffAt.clm_bundle_inverse` treats inverses of `C^n` morphisms of vector bundles over `B`. Here
the frame is only given through its values on vectors, as when `Φ p` is the derivative of a map
in some of its variables.
-/

public section

open Bundle Filter TauCeti
open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP] [TopologicalSpace HP]
  {IP : ModelWithCorners 𝕜 EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : WithTop ℕ∞} {b : P → B} {Φ : ∀ p, G →L[𝕜] V (b p)} {s : ∀ p, V (b p)} {p₀ : P}

/-- **Coordinates in a frame along a map are regular.** Let `s` be a section of the vector bundle
`V` along `b`, and `Φ p : G →L[𝕜] V (b p)` a family of linear maps from a finite-dimensional space,
such that `s` and all `p ↦ Φ p v` are `C^n` at `p₀` as maps into the total space. If `Φ p₀` is
invertible, then the coordinates `(Φ p)⁻¹ (s p)` of `s` are `C^n` at `p₀`. -/
theorem ContMDiffAt.inverse_frame_apply
    (hs : ContMDiffAt IP (IB.prod 𝓘(𝕜, F)) n (fun p ↦ TotalSpace.mk' F (b p) (s p)) p₀)
    (hΦ : ∀ v, ContMDiffAt IP (IB.prod 𝓘(𝕜, F)) n (fun p ↦ TotalSpace.mk' F (b p) (Φ p v)) p₀)
    (hi : (Φ p₀).IsInvertible) :
    ContMDiffAt IP 𝓘(𝕜, G) n (fun p ↦ (Φ p).inverse (s p)) p₀ := by
  have : CompleteSpace G := FiniteDimensional.completeSpace 𝕜 G
  set e := trivializationAt F V (b p₀)
  have hb₀ : b p₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (b p₀)
  have hbase : ∀ᶠ p in 𝓝 p₀, b p ∈ e.baseSet :=
    (contMDiffAt_totalSpace_iff.1 hs).1.continuousAt.eventually (e.open_baseSet.mem_nhds hb₀)
  -- The frame and the section, read in the trivialization of `V` at `b p₀`.
  let T : P → G →L[𝕜] F := fun p ↦ (e.continuousLinearMapAt 𝕜 (b p)).comp (Φ p)
  have hT : ContMDiffAt IP 𝓘(𝕜, G →L[𝕜] F) n T p₀ := by
    refine contMDiffAt_clm_apply.2 fun v ↦
      (contMDiffAt_totalSpace_iff.1 (hΦ v)).2.congr_of_eventuallyEq (hbase.mono fun p hp ↦ ?_)
    exact e.continuousLinearMapAt_apply_of_mem 𝕜 hp _
  have hS : ContMDiffAt IP 𝓘(𝕜, F) n (fun p ↦ e.continuousLinearMapAt 𝕜 (b p) (s p)) p₀ :=
    (contMDiffAt_totalSpace_iff.1 hs).2.congr_of_eventuallyEq
      (hbase.mono fun p hp ↦ e.continuousLinearMapAt_apply_of_mem 𝕜 hp _)
  have hTe (p : P) (hp : b p ∈ e.baseSet) :
      T p = ((e.continuousLinearEquivAt 𝕜 (b p) hp : V (b p) →L[𝕜] F)).comp (Φ p) := by
    ext v
    simp [T, e.continuousLinearMapAt_apply_of_mem 𝕜 hp]
  have hTi : (T p₀).IsInvertible := by
    rw [hTe p₀ hb₀]
    exact ContinuousLinearMap.isInvertible_equiv.comp hi
  refine ((hTi.contDiffAt_map_inverse.contMDiffAt.comp p₀ hT).clm_apply hS).congr_of_eventuallyEq
    (hbase.mono fun p hp ↦ ?_)
  have h : e.continuousLinearMapAt 𝕜 (b p) (s p) = e.continuousLinearEquivAt 𝕜 (b p) hp (s p) :=
    (congrFun (e.coe_continuousLinearEquivAt_eq (R := 𝕜) hp) _).symm
  simp only [Function.comp_apply, hTe p hp, ContinuousLinearMap.inverse_equiv_comp, h,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
