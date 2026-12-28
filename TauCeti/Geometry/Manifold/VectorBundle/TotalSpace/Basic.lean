/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# Smoothness of maps into a fibre bundle by comparison of fibre coordinates

A map `g` into the total space of a fibre bundle is `C^n` at a point if its base map is `C^n`
there and, near that point, its fibre coordinates in the preferred trivialization agree with the
fibre coordinates of a `C^n` map `h` into another bundle with the same model fibre, possibly over
a different base (`Bundle.contMDiffAt_totalSpace_of_eventuallyEq`). This is how fibrewise
identifications of two bundles that agree in local frames are shown to be smooth.

For a `C^n` vector bundle, a map into the total space is `C^n` at a point if near that point it is
read through an atlas trivialization `e` as `x ↦ e.symm (b x) (u x)` for a base map `b` and
model-fibre coordinates `u` that are `C^n` there
(`Bundle.Trivialization.contMDiffAt_of_eventuallyEq_mk_symm`). Conversely, over a `C^n` manifold,
the coordinates `v ↦ (φ v.proj, (e v).2)` of the total space given by an extended chart `φ` of the
base and an atlas trivialization `e` are `C^n`
(`Bundle.Trivialization.contMDiffAt_extChartAt_proj_prodMk_snd`), and so are the inverse coordinates
`(p, y) ↦ e.symm (φ.symm p) y` at points `p` where the target of `φ` is a neighbourhood of `p`
(`Bundle.Trivialization.contMDiffAt_mk_extChartAt_symm_symm`).
-/

public section

open Bundle Filter Topology
open scoped Manifold

namespace Bundle

variable {n : WithTop ℕ∞} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EX HX X EB₁ HB₁ EB₂ HB₂ B₁ B₂ G : Type*} [NormedAddCommGroup EX] [NormedSpace 𝕜 EX]
  [TopologicalSpace HX] {IX : ModelWithCorners 𝕜 EX HX} [TopologicalSpace X] [ChartedSpace HX X]
  [NormedAddCommGroup EB₁] [NormedSpace 𝕜 EB₁] [TopologicalSpace HB₁]
  {IB₁ : ModelWithCorners 𝕜 EB₁ HB₁} [TopologicalSpace B₁] [ChartedSpace HB₁ B₁]
  [NormedAddCommGroup EB₂] [NormedSpace 𝕜 EB₂] [TopologicalSpace HB₂]
  {IB₂ : ModelWithCorners 𝕜 EB₂ HB₂} [TopologicalSpace B₂] [ChartedSpace HB₂ B₂]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {E₁ : B₁ → Type*} [TopologicalSpace (TotalSpace G E₁)] [∀ x, TopologicalSpace (E₁ x)]
  [FiberBundle G E₁]
  {E₂ : B₂ → Type*} [TopologicalSpace (TotalSpace G E₂)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle G E₂]

/-- A map into a fibre bundle is `C^n` at a point if its base map is `C^n` there and, near that
point, its fibre coordinates agree with those of a map into another bundle that is `C^n` there. -/
theorem contMDiffAt_totalSpace_of_eventuallyEq {g : X → TotalSpace G E₂}
    {h : X → TotalSpace G E₁} {p : X} (hg : ContMDiffAt IX IB₂ n (fun x ↦ (g x).proj) p)
    (hh : ContMDiffAt IX (IB₁.prod 𝓘(𝕜, G)) n h p)
    (hco : ∀ᶠ q in 𝓝 p, (trivializationAt G E₂ (g p).proj (g q)).2 =
      (trivializationAt G E₁ (h p).proj (h q)).2) :
    ContMDiffAt IX (IB₂.prod 𝓘(𝕜, G)) n g p := by
  rw [Bundle.contMDiffAt_totalSpace_iff]
  exact ⟨hg, (Bundle.contMDiffAt_totalSpace_iff.mp hh).2.congr_of_eventuallyEq hco⟩

/-- A map into a fibre bundle is `C^n` if its base map is `C^n` and, near each point, its fibre
coordinates agree with those of a `C^n` map into another bundle. -/
theorem contMDiff_totalSpace_of_eventuallyEq {g : X → TotalSpace G E₂}
    {h : X → TotalSpace G E₁} (hg : ContMDiff IX IB₂ n fun x ↦ (g x).proj)
    (hh : ContMDiff IX (IB₁.prod 𝓘(𝕜, G)) n h)
    (hco : ∀ p, ∀ᶠ q in 𝓝 p, (trivializationAt G E₂ (g p).proj (g q)).2 =
      (trivializationAt G E₁ (h p).proj (h q)).2) :
    ContMDiff IX (IB₂.prod 𝓘(𝕜, G)) n g :=
  fun p ↦ contMDiffAt_totalSpace_of_eventuallyEq (hg p) (hh p) (hco p)

end Bundle

namespace Bundle.Trivialization

variable {n : WithTop ℕ∞} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EX HX X EB HB B F : Type*} [NormedAddCommGroup EX] [NormedSpace 𝕜 EX]
  [TopologicalSpace HX] {IX : ModelWithCorners 𝕜 EX HX} [TopologicalSpace X] [ChartedSpace HX X]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [ContMDiffVectorBundle n F E IB] (e : Trivialization F (π F E)) [MemTrivializationAtlas e]

/-- A map `f` into the total space of a `C^n` vector bundle is `C^n` at `x` if, near `x`, it is read
through an atlas trivialization `e` as `f x' = e.symm (b x') (u x')` for a base map `b` and
model-fibre coordinates `u` that are `C^n` at `x`, with `b x` in the base set of `e`. -/
theorem contMDiffAt_of_eventuallyEq_mk_symm {f : X → TotalSpace F E} {b : X → B} {u : X → F}
    {x : X} (hb : ContMDiffAt IX IB n b x) (hx : b x ∈ e.baseSet)
    (hu : ContMDiffAt IX 𝓘(𝕜, F) n u x)
    (hf : ∀ᶠ x' in 𝓝 x, f x' = ⟨b x', e.symm (b x') (u x')⟩) :
    ContMDiffAt IX (IB.prod 𝓘(𝕜, F)) n f x := by
  refine ((e.contMDiffAt_symm (e.mk_mem_target.2 hx)).comp x
    (hb.prodMk hu)).congr_of_eventuallyEq ?_
  filter_upwards [hf, hb.continuousAt.eventually (e.open_baseSet.mem_nhds hx)] with x' hx' hb'
  rw [hx', e.mk_symm hb']
  rfl

/-- The coordinates `v ↦ (φ v.proj, (e v).2)` of the total space of a `C^n` vector bundle over a
`C^n` manifold, given by the extended chart `φ` of the base at `b₀` and an atlas trivialization `e`,
are `C^n` at every vector over the chart source and the base set of `e`. -/
theorem contMDiffAt_extChartAt_proj_prodMk_snd [IsManifold IB n B] {b₀ : B} {v : TotalSpace F E}
    (hv : v.proj ∈ e.baseSet) (hvc : v.proj ∈ (chartAt HB b₀).source) :
    ContMDiffAt (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, EB × F) n
      (fun v : TotalSpace F E ↦ (extChartAt IB b₀ v.proj, (e v).2)) v :=
  ((contMDiffAt_extChartAt' hvc).comp v (contMDiffAt_proj E)).prodMk_space
    (e.contMDiffAt (e.mem_source.2 hv)).snd

/-- The inverse coordinates `(p, y) ↦ ⟨φ.symm p, e.symm (φ.symm p) y⟩` of the total space of a `C^n`
vector bundle over a `C^n` manifold, given by the extended chart `φ` of the base at `b₀` and an
atlas trivialization `e`, are `C^n` at every `(p, y)` such that `φ.symm p` lies in the base set of
`e` and the target of `φ` is a neighbourhood of `p`. On a boundaryless manifold the latter holds for
every `p` in the target. -/
theorem contMDiffAt_mk_extChartAt_symm_symm [IsManifold IB n B] {b₀ : B} {q : EB × F}
    (hq : (extChartAt IB b₀).target ∈ 𝓝 q.1) (hqe : (extChartAt IB b₀).symm q.1 ∈ e.baseSet) :
    ContMDiffAt 𝓘(𝕜, EB × F) (IB.prod 𝓘(𝕜, F)) n
      (fun q : EB × F ↦ (⟨(extChartAt IB b₀).symm q.1,
        e.symm ((extChartAt IB b₀).symm q.1) q.2⟩ : TotalSpace F E)) q :=
  e.contMDiffAt_of_eventuallyEq_mk_symm
    (((contMDiffOn_extChartAt_symm b₀).contMDiffAt hq).comp q contDiff_fst.contMDiff.contMDiffAt)
    hqe contDiff_snd.contMDiff.contMDiffAt (.of_forall fun _ ↦ rfl)

end Bundle.Trivialization
