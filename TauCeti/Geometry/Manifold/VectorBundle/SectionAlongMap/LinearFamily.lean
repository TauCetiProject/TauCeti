/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Families of linear maps into a vector bundle along a map

Let `E` be a vector bundle over `B`, let `f : Y → B` be a map and let `φ y : G → E (f y)` be a
family of linear maps from a finite-dimensional space `G`, for instance a frame of `E` along `f`.
If the values `y ↦ φ y v` at the fixed vectors `v` are `C^n` at `y₀` as maps into the total space,
then the family is as regular as one can ask:

* it is a `C^n` section along `f` of the bundle of linear maps from the trivial bundle with fibre
  `G` to `E` (`TauCeti.contMDiffAt_hom_trivial_of_forall_apply`);
* the map `(y, v) ↦ φ y v` is jointly `C^n` at every point over `y₀`
  (`TauCeti.contMDiffAt_uncurry_of_forall_apply`);
* for finite `n`, the values at the fixed vectors are `C^n` at every point near `y₀`
  (`TauCeti.eventually_contMDiffAt_of_forall_apply`).
-/

public section

open Bundle Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace 𝕜 EY] [TopologicalSpace HY]
  {IY : ModelWithCorners 𝕜 EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]
  {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module 𝕜 (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  {n : WithTop ℕ∞} {f : Y → B} {φ : ∀ y, G →L[𝕜] E (f y)} {y₀ : Y}

/-- A family of linear maps `φ y : G → E (f y)` whose values at the fixed vectors are `C^n` at `y₀`
is `C^n` there as a section along `f` of the bundle of linear maps from the trivial bundle to
`E`. -/
theorem contMDiffAt_hom_trivial_of_forall_apply [∀ b, IsTopologicalAddGroup (E b)]
    [∀ b, ContinuousSMul 𝕜 (E b)]
    (hφ : ∀ v, ContMDiffAt IY (IB.prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F (f y) (φ y v)) y₀) :
    ContMDiffAt IY (IB.prod 𝓘(𝕜, G →L[𝕜] F)) n (fun y ↦ TotalSpace.mk' (G →L[𝕜] F)
      (E := fun b ↦ Trivial B G b →L[𝕜] E b) (f y) (φ y)) y₀ := by
  have hf : ContMDiffAt IY IB n f y₀ := (contMDiffAt_totalSpace_iff.1 (hφ 0)).1
  refine (contMDiffAt_hom_bundle _).2 ⟨hf, contMDiffAt_clm_apply.2 fun v ↦ ?_⟩
  refine (contMDiffAt_totalSpace_iff.1 (hφ v)).2.congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.eventually ((trivializationAt F E (f y₀)).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' (f y₀)))] with y hy
  simp [ContinuousLinearMap.inCoordinates,
    Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ hy]

/-- A family of linear maps `φ y : G → E (f y)` whose values at the fixed vectors are `C^n` at `y₀`
is jointly `C^n` in `y` and the vector, at every point `(y₀, v)`. -/
theorem contMDiffAt_uncurry_of_forall_apply
    (hφ : ∀ v, ContMDiffAt IY (IB.prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F (f y) (φ y v)) y₀)
    (v : G) :
    ContMDiffAt (IY.prod 𝓘(𝕜, G)) (IB.prod 𝓘(𝕜, F)) n
      (fun p : Y × G ↦ TotalSpace.mk' F (f p.1) (φ p.1 p.2)) (y₀, v) := by
  have := VectorBundle.isTopologicalAddGroup 𝕜 F E
  have := VectorBundle.continuousSMul 𝕜 F E
  have hf : ContMDiffAt IY IB n f y₀ := (contMDiffAt_totalSpace_iff.1 (hφ 0)).1
  exact ((contMDiffAt_hom_trivial_of_forall_apply hφ).comp (y₀, v)
    contMDiffAt_fst).clm_bundle_apply (E₁ := Trivial B G)
      (Bundle.Trivial.contMDiffAt_mk_iff.2 ⟨hf.comp (y₀, v) contMDiffAt_fst, contMDiffAt_snd⟩)

/-- A family of linear maps `φ y : G → E (f y)` whose values at the fixed vectors are `C^n` at `y₀`,
for finite `n`, has values at the fixed vectors which are `C^n` at every point near `y₀`. -/
theorem eventually_contMDiffAt_of_forall_apply [IsManifold IY n Y] [IsManifold IB n B]
    [ContMDiffVectorBundle n F E IB] (hn : n ≠ ∞)
    (hφ : ∀ v, ContMDiffAt IY (IB.prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F (f y) (φ y v)) y₀) :
    ∀ᶠ y in 𝓝 y₀, ∀ v,
      ContMDiffAt IY (IB.prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F (f y) (φ y v)) y := by
  have := VectorBundle.isTopologicalAddGroup 𝕜 F E
  have := VectorBundle.continuousSMul 𝕜 F E
  have hf : ContMDiffAt IY IB n f y₀ := (contMDiffAt_totalSpace_iff.1 (hφ 0)).1
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds hn).1 hf,
    (contMDiffAt_iff_contMDiffAt_nhds hn).1 (contMDiffAt_hom_trivial_of_forall_apply hφ)]
    with y hfy hy v
  exact hy.clm_bundle_apply (E₁ := Trivial B G)
    (Bundle.Trivial.contMDiffAt_mk_iff.2 ⟨hfy, contMDiffAt_const (c := v)⟩)

end TauCeti
