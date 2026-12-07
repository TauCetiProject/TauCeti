/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.CompLeftLinearMap
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Section
public import TauCeti.Geometry.Manifold.VectorBundle.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
public import TauCeti.LinearAlgebra.Complex.Complexification.Basis

/-!
# Sections of a complexified vector bundle, read in a chart and a frame

Let `M` be a manifold modelled on `ℝⁿ`, `e` a chart of its maximal smooth atlas, `V` a smooth real
vector bundle over `M` with a frame (trivialization) `t` over the chart source, and `b` a basis of
the model fibre. This file reads the smooth sections of the complexification `ℂ ⊗ V` in the chart
and the frame as functions on `ℝⁿ` with values in `ℂ^ι`, and pulls such functions back to sections
of `ℂ ⊗ V`: the bundle forms of `OpenPartialHomeomorph.cutoffPushforwardSchwartz` and
`OpenPartialHomeomorph.complexCutoffPullback`, built from the real
`OpenPartialHomeomorph.sectionCutoffPullback` and `OpenPartialHomeomorph.sectionCutoffPushforward`.

* A smooth function `h : ℝⁿ → ℂ^ι` and a real-linear functional `ℓ` on `ℂ`, such as the real or the
  imaginary part, give the real section of `V` with frame coefficients `θ(e x) ℓ(h(e x))` along `b`
  on the chart source, extended by zero
  (`OpenPartialHomeomorph.sectionFrameCutoffPullback`). A real section vanishing off
  `e⁻¹(supp ψ)` and with these coefficients on `e⁻¹(supp ψ)`, where `θ = 1`, is this section
  (`OpenPartialHomeomorph.eq_sectionFrameCutoffPullback`).
* The pullback of `h` through `θ` is the section of `ℂ ⊗ V` whose real and imaginary parts have the
  frame coefficients `θ Re h` and `θ Im h` (`OpenPartialHomeomorph.sectionComplexCutoffPullback`).
* The reading of a section `u` of `ℂ ⊗ V` through a cutoff `φ` is the Schwartz function
  `φ · t(u ∘ e⁻¹)` with values in `ℂ^ι` whose components are the frame coefficients of the real and
  imaginary parts of `u` (`OpenPartialHomeomorph.sectionComplexCutoffPushforwardSchwartz`).
  Pulling it back through `θ`, with `θ = 1` on the support of `φ`, gives `(φ ∘ e) u` by
`OpenPartialHomeomorph.sectionComplexCutoffPullback_sectionComplexCutoffPushforwardSchwartz_apply`,
  so over a finite atlas whose cutoffs `φᵢ ∘ eᵢ` add up to `1` the readings of `u`, pulled back and
  summed, give back `u`
  (`TauCeti.sum_sectionComplexCutoffPullback_sectionComplexCutoffPushforwardSchwartz`).
* These readings and pullbacks are those of the complex frame `t_ℂ`
  (`Bundle.Trivialization.complexification`) of `ℂ ⊗ V` in the complex basis `b_ℂ` of the
  complexified model fibre given by `b`: the components of the reading of `u` are the readings of
  its cut-off frame coefficients in `t_ℂ`
  (`OpenPartialHomeomorph.cutoffPushforwardSchwartz_cutoffFrameCoeff_complexification`), and the
  pullback of `g` is the sum of its components, pulled back to functions on `M`, against the cut-off
  frame sections of `t_ℂ`
  (`OpenPartialHomeomorph.sectionComplexCutoffPullback_ofContDiff_eq_sum_smul_cutoffFrameSection`).
  So operators built from them can be compared with those acting on the Sobolev spaces of the
  complex bundle `ℂ ⊗ V`, which read sections in complex frames.

## Main definitions

* `OpenPartialHomeomorph.sectionFrameCutoffPullback`: a function with values in `ℂ^ι` on a chart,
  composed with a real functional on `ℂ`, pulled back to a real section of `V`.
* `OpenPartialHomeomorph.sectionComplexCutoffPullback`: a function with values in `ℂ^ι` on a chart
  pulled back to a section of `ℂ ⊗ V`.
* `OpenPartialHomeomorph.sectionComplexCutoffPushforwardSchwartz`: a section of `ℂ ⊗ V` read in a
  chart and a frame, as a Schwartz function with values in `ℂ^ι`.
-/

public section

noncomputable section

open Bundle Filter Set TauCeti
open scoped ContDiff Manifold Topology Distributions SchwartzMap

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t] (ht : e.source ⊆ t.baseSet)
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ F)

/-- The smooth functions on `ℝⁿ` with values in `ℂ^ι`. -/
local notation "𝒞ℂ" =>
  C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; 𝓘(ℝ, ι → ℂ), ι → ℂ⟯

namespace OpenPartialHomeomorph

/-! ### Real sections with given frame coefficients in a chart -/

omit [FiniteDimensional ℝ F] in
/-- At a point of the chart source, the real section with frame coefficients `θ g_j` along `b` reads
in the frame as `θ(e x) • ∑ⱼ g_j(e x) • b j`. -/
private theorem continuousLinearMapAt_sum_sectionCutoffPullback
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯)
    {x : M} (hx : x ∈ e.source) :
    t.continuousLinearMapAt ℝ x ((∑ j, e.sectionCutoffPullback he t ht θ (b j) (g j)) x) =
      ∑ j, (θ (e x) * g j (e x)) • b j := by
  simp only [ContMDiffSection.coe_sum, Finset.sum_apply, map_sum,
    e.sectionCutoffPullback_apply_of_mem he t ht _ _ _ hx,
    t.continuousLinearMapAt_symmL (ht hx)]

omit [FiniteDimensional ℝ F] in
/-- At a point of the chart source, the coefficient along `b i` of the real section with frame
coefficients `θ g_j` along `b` is `θ(e x) g_i(e x)`. -/
private theorem repr_continuousLinearMapAt_sum_sectionCutoffPullback
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯)
    {x : M} (hx : x ∈ e.source) (i : ι) :
    b.repr (t.continuousLinearMapAt ℝ x ((∑ j, e.sectionCutoffPullback he t ht θ (b j) (g j)) x))
      i =
      θ (e x) * g i (e x) := by
  rw [continuousLinearMapAt_sum_sectionCutoffPullback he t ht b θ g hx, b.repr_sum_self]

omit [FiniteDimensional ℝ F] in
/-- Off the compact set `e⁻¹(supp ψ)`, the real section with frame coefficients `θ g_j` vanishes
near every point, if every `g_j` vanishes off the support of `ψ`. -/
private theorem eventually_sum_sectionCutoffPullback_eq_zero
    {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯}
    (hg : ∀ j, ∀ y ∉ tsupport ψ, g j y = 0) {x : M} (hx : x ∉ e.symm '' tsupport ψ) :
    ∀ᶠ x' in 𝓝 x, (∑ j, e.sectionCutoffPullback he t ht θ (b j) (g j)) x' = 0 := by
  have hK : IsClosed (e.symm '' tsupport ψ) :=
    (ψ.hasCompactSupport.isCompact.image_of_continuousOn
      (e.continuousOn_symm.mono ψ.tsupport_subset)).isClosed
  filter_upwards [hK.isOpen_compl.mem_nhds hx] with x' hx'
  by_cases hx's : x' ∈ e.source
  · have hy : e x' ∉ tsupport ψ := fun hy ↦ hx' ⟨e x', hy, e.left_inv hx's⟩
    simp [ContMDiffSection.coe_sum, e.sectionCutoffPullback_apply_of_mem he t ht _ _ _ hx's,
      hg _ _ hy]
  · simp [ContMDiffSection.coe_sum, e.sectionCutoffPullback_apply_of_notMem he t ht _ _ _ hx's]

include he ht in
/-- **Real sections with frame coefficients given on a chart.** For a cutoff `θ` with compact
support in the target of the chart `e`, a frame `t` of `V` over the chart source, a basis `b` of the
model fibre and a real-linear functional `ℓ` on `ℂ` such as the real or the imaginary part, the
real section of `V` with frame coefficients `θ(e x) ℓ(h(e x))` along `b` on the chart source,
vanishing elsewhere, as a real-linear map in the smooth function `h : ℝⁿ → ℂ^ι`. -/
def sectionFrameCutoffPullback (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (ℓ : ℂ →L[ℝ] ℝ) : 𝒞ℂ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ :=
  ∑ j, e.sectionCutoffPullback he t ht θ (b j) ∘ₗ
    ContMDiffMap.compLeftLinearMap 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n)
      (ℓ ∘L ContinuousLinearMap.proj j)

omit [FiniteDimensional ℝ F] in
/-- `sectionFrameCutoffPullback θ ℓ h` is the sum over `j` of the real sections with frame
coefficients `θ ℓ(h_j)` along `b j`. -/
theorem sectionFrameCutoffPullback_apply
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ℓ : ℂ →L[ℝ] ℝ) (h : 𝒞ℂ) :
    e.sectionFrameCutoffPullback he t ht b θ ℓ h =
      ∑ j, e.sectionCutoffPullback he t ht θ (b j)
        (ContMDiffMap.compLeftLinearMap 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n)
          (ℓ ∘L ContinuousLinearMap.proj j) h) := by
  simp [OpenPartialHomeomorph.sectionFrameCutoffPullback]

omit [FiniteDimensional ℝ F] in
/-- At a point of the chart source, the coefficient along `b i` of
`sectionFrameCutoffPullback θ ℓ h` is `θ(e x) ℓ(h(e x)ᵢ)`. -/
theorem repr_continuousLinearMapAt_sectionFrameCutoffPullback_apply
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ℓ : ℂ →L[ℝ] ℝ) (h : 𝒞ℂ) {x : M} (hx : x ∈ e.source)
    (i : ι) :
    b.repr (t.continuousLinearMapAt ℝ x (e.sectionFrameCutoffPullback he t ht b θ ℓ h x)) i =
      θ (e x) * ℓ (h (e x) i) := by
  rw [OpenPartialHomeomorph.sectionFrameCutoffPullback_apply,
    repr_continuousLinearMapAt_sum_sectionCutoffPullback he t ht b θ _ hx,
    ContMDiffMap.compLeftLinearMap_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]

omit [FiniteDimensional ℝ F] in
/-- Off the chart source, `sectionFrameCutoffPullback θ ℓ h` vanishes. -/
theorem sectionFrameCutoffPullback_apply_of_notMem
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ℓ : ℂ →L[ℝ] ℝ) (h : 𝒞ℂ) {x : M} (hx : x ∉ e.source) :
    e.sectionFrameCutoffPullback he t ht b θ ℓ h x = 0 := by
  simp [OpenPartialHomeomorph.sectionFrameCutoffPullback_apply, ContMDiffSection.coe_sum,
    e.sectionCutoffPullback_apply_of_notMem he t ht _ _ _ hx]

omit [FiniteDimensional ℝ F] in
/-- Off the compact set `e⁻¹(supp ψ)`, `sectionFrameCutoffPullback θ ℓ h` vanishes near every point,
if `h` vanishes off the support of `ψ`. -/
theorem eventually_sectionFrameCutoffPullback_apply_eq_zero
    {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ℓ : ℂ →L[ℝ] ℝ)
    {h : 𝒞ℂ} (hh : ∀ y ∉ tsupport ψ, h y = 0) {x : M} (hx : x ∉ e.symm '' tsupport ψ) :
    ∀ᶠ x' in 𝓝 x, e.sectionFrameCutoffPullback he t ht b θ ℓ h x' = 0 := by
  rw [OpenPartialHomeomorph.sectionFrameCutoffPullback_apply]
  exact eventually_sum_sectionCutoffPullback_eq_zero he t ht b θ
    (fun j y hy ↦ by simp [hh y hy]) hx

omit [FiniteDimensional ℝ F] in
/-- **Real sections determined by their coefficients on `e⁻¹(supp ψ)`.** If `θ = 1` on the support
of `ψ` and `h` vanishes at the points of the chart source off `e⁻¹(supp ψ)`, then a real section of
`V` vanishing off `e⁻¹(supp ψ)`, with coefficients `ℓ(h(y)ᵢ)` along `b i` at `e⁻¹ y` for
`y ∈ supp ψ`, is `sectionFrameCutoffPullback θ ℓ h`. -/
theorem eq_sectionFrameCutoffPullback
    {ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθψ : ∀ x ∈ tsupport ψ, θ x = 1) (ℓ : ℂ →L[ℝ] ℝ)
    {h : 𝒞ℂ} {S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
    (hS : ∀ y ∈ tsupport ψ, ∀ i,
      b.repr (t.continuousLinearMapAt ℝ (e.symm y) (S (e.symm y))) i = ℓ (h y i))
    (hS0 : ∀ x ∉ e.symm '' tsupport ψ, S x = 0)
    (hh : ∀ x ∈ e.source, x ∉ e.symm '' tsupport ψ → h (e x) = 0) :
    S = e.sectionFrameCutoffPullback he t ht b θ ℓ h := by
  ext x
  by_cases hxK : x ∈ e.symm '' tsupport ψ
  · obtain ⟨y, hy, rfl⟩ := hxK
    have hx : e.symm y ∈ e.source := e.map_target (ψ.tsupport_subset hy)
    refine (t.continuousLinearEquivAt ℝ _ (ht hx)).injective (b.ext_elem fun i ↦ ?_)
    rw [t.coe_continuousLinearEquivAt_eq, hS y hy i,
      OpenPartialHomeomorph.repr_continuousLinearMapAt_sectionFrameCutoffPullback_apply he t ht b
        θ ℓ h hx,
      e.right_inv (ψ.tsupport_subset hy), hθψ y hy, one_mul]
  · rw [hS0 x hxK]
    by_cases hx : x ∈ e.source
    · refine (t.continuousLinearEquivAt ℝ _ (ht hx)).injective (b.ext_elem fun i ↦ ?_)
      rw [t.coe_continuousLinearEquivAt_eq,
        OpenPartialHomeomorph.repr_continuousLinearMapAt_sectionFrameCutoffPullback_apply he t ht b
          θ ℓ h hx, hh x hx hxK]
      simp
    · exact (OpenPartialHomeomorph.sectionFrameCutoffPullback_apply_of_notMem he t ht b θ ℓ h
        hx).symm

end OpenPartialHomeomorph

/-! ### Pulling functions on a chart back to sections of `ℂ ⊗ V` -/

section Complexification

open scoped TensorProduct

variable [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)]
  [∀ x, IsComplexificationTopology (V x)]

/-- The smooth sections of the complexification `ℂ ⊗ V`. -/
local notation "Γℂ" => Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯

namespace OpenPartialHomeomorph

include he ht in
/-- **Pulling a function on a chart back to a section of `ℂ ⊗ V`.** For a cutoff `θ` with compact
support in the target of the chart `e`, a frame `t` of `V` over the chart source and a basis `b` of
the model fibre, the smooth section of the complexification `ℂ ⊗ V` whose real and imaginary parts
have the coefficients `θ(e x) Re h(e x)` and `θ(e x) Im h(e x)` in the frame along `b`, on the chart
source, and which vanishes elsewhere, as a real-linear map in the smooth function `h : ℝⁿ → ℂ^ι`.
It is the bundle form of `OpenPartialHomeomorph.complexCutoffPullback`. -/
def sectionComplexCutoffPullback
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) : 𝒞ℂ →ₗ[ℝ] Γℂ :=
  ContMDiffSection.oneTmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V ∘ₗ
      e.sectionFrameCutoffPullback he t ht b θ Complex.reCLM +
    ContMDiffSection.ITmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V ∘ₗ
      e.sectionFrameCutoffPullback he t ht b θ Complex.imCLM

omit [FiniteDimensional ℝ F] in
/-- The pullback of `h` is `1 ⊗ S_re + i ⊗ S_im`, with `S_re` and `S_im` the real sections with
frame coefficients `θ Re h` and `θ Im h`. -/
theorem sectionComplexCutoffPullback_apply
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (h : 𝒞ℂ) :
    e.sectionComplexCutoffPullback he t ht b θ h =
      ContMDiffSection.oneTmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V
          (e.sectionFrameCutoffPullback he t ht b θ Complex.reCLM h) +
        ContMDiffSection.ITmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V
          (e.sectionFrameCutoffPullback he t ht b θ Complex.imCLM h) :=
  (rfl)

omit [FiniteDimensional ℝ F] in
/-- The real part of the pullback of `h` is the real section with frame coefficients `θ Re h`. -/
@[simp]
theorem realPartLinearMap_sectionComplexCutoffPullback
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (h : 𝒞ℂ) :
    ContMDiffSection.realPartLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V
        (e.sectionComplexCutoffPullback he t ht b θ h) =
      e.sectionFrameCutoffPullback he t ht b θ Complex.reCLM h := by
  simp [OpenPartialHomeomorph.sectionComplexCutoffPullback_apply]

omit [FiniteDimensional ℝ F] in
/-- The imaginary part of the pullback of `h` is the real section with frame coefficients
`θ Im h`. -/
@[simp]
theorem imaginaryPartLinearMap_sectionComplexCutoffPullback
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (h : 𝒞ℂ) :
    ContMDiffSection.imaginaryPartLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V
        (e.sectionComplexCutoffPullback he t ht b θ h) =
      e.sectionFrameCutoffPullback he t ht b θ Complex.imCLM h := by
  simp [OpenPartialHomeomorph.sectionComplexCutoffPullback_apply]

omit [FiniteDimensional ℝ F] in
/-- On the chart source, the real part of the pullback of `h` through `θ` has the frame
coefficients `θ(e x) Re h(e x)` along `b`. -/
theorem realPart_sectionComplexCutoffPullback_apply_of_mem
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (h : 𝒞ℂ) {x : M} (hx : x ∈ e.source) :
    realPart (V x) (e.sectionComplexCutoffPullback he t ht b θ h x) =
      t.symmL ℝ x (∑ j, (θ (e x) * (h (e x) j).re) • b j) := by
  rw [← ContMDiffSection.realPartLinearMap_apply, realPartLinearMap_sectionComplexCutoffPullback,
    OpenPartialHomeomorph.sectionFrameCutoffPullback_apply]
  simp [ContMDiffSection.coe_sum, e.sectionCutoffPullback_apply_of_mem he t ht _ _ _ hx]

omit [FiniteDimensional ℝ F] in
/-- On the chart source, the imaginary part of the pullback of `h` through `θ` has the frame
coefficients `θ(e x) Im h(e x)` along `b`. -/
theorem imaginaryPart_sectionComplexCutoffPullback_apply_of_mem
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (h : 𝒞ℂ) {x : M} (hx : x ∈ e.source) :
    imaginaryPart (V x) (e.sectionComplexCutoffPullback he t ht b θ h x) =
      t.symmL ℝ x (∑ j, (θ (e x) * (h (e x) j).im) • b j) := by
  rw [← ContMDiffSection.imaginaryPartLinearMap_apply,
    imaginaryPartLinearMap_sectionComplexCutoffPullback,
    OpenPartialHomeomorph.sectionFrameCutoffPullback_apply]
  simp [ContMDiffSection.coe_sum, e.sectionCutoffPullback_apply_of_mem he t ht _ _ _ hx]

omit [FiniteDimensional ℝ F] in
/-- Off the chart source, the pullback of `h` through `θ` vanishes. -/
theorem sectionComplexCutoffPullback_apply_of_notMem
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (h : 𝒞ℂ) {x : M} (hx : x ∉ e.source) :
    e.sectionComplexCutoffPullback he t ht b θ h x = 0 := by
  simp [OpenPartialHomeomorph.sectionComplexCutoffPullback_apply,
    OpenPartialHomeomorph.sectionFrameCutoffPullback_apply_of_notMem he t ht b θ _ h hx]

include he ht in
/-- **Reading a section of `ℂ ⊗ V` in a chart and a frame.** For a cutoff `φ` with compact support
in the target of the chart `e`, a frame `t` of `V` over the chart source and a basis `b` of the
model fibre, the Schwartz function on `ℝⁿ` with values in `ℂ^ι` whose `j`-th component at `y` is
`φ(y) (b_j*(t(Re u(e⁻¹ y))) + i b_j*(t(Im u(e⁻¹ y))))`, as a real-linear map in the section `u` of
`ℂ ⊗ V`. It is the bundle form of `OpenPartialHomeomorph.cutoffPushforwardSchwartz`. -/
def sectionComplexCutoffPushforwardSchwartz
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) : Γℂ →ₗ[ℝ] 𝓢(CoordinateSpace n, ι → ℂ) where
  toFun u := HasCompactSupport.toSchwartzMap
    (f := fun y j ↦
      (e.sectionCutoffPushforward he t ht φ (LinearMap.toContinuousLinearMap (b.coord j))
        (ContMDiffSection.realPartLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V u) y : ℂ) +
      Complex.I *
        (e.sectionCutoffPushforward he t ht φ (LinearMap.toContinuousLinearMap (b.coord j))
          (ContMDiffSection.imaginaryPartLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V u) y : ℂ))
    (φ.hasCompactSupport.mono' fun y hy ↦ subset_tsupport _ fun hφ ↦
      hy (funext fun j ↦ by simp [hφ]))
    (contDiff_pi.2 fun j ↦
      (Complex.ofRealCLM.contDiff.comp (contMDiff_iff_contDiff.1 (ContMDiffMap.contMDiff _))).add
        (contDiff_const.mul
          (Complex.ofRealCLM.contDiff.comp (contMDiff_iff_contDiff.1 (ContMDiffMap.contMDiff _)))))
  map_add' u v := by
    ext y j
    simp only [HasCompactSupport.toSchwartzMap_toFun, map_add, ContMDiffMap.coe_add, Pi.add_apply,
      Complex.ofReal_add, add_apply]
    ring
  map_smul' c u := by
    ext y j
    simp only [HasCompactSupport.toSchwartzMap_toFun, map_smul, ContMDiffMap.coe_smul,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, smul_apply, RingHom.id_apply,
      Complex.real_smul]
    ring

omit [T2Space M] in
@[simp]
theorem sectionComplexCutoffPushforwardSchwartz_apply
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (u : Γℂ) (y : CoordinateSpace n) (j : ι) :
    e.sectionComplexCutoffPushforwardSchwartz he t ht b φ u y j =
      ((φ y * b.coord j (t.continuousLinearMapAt ℝ (e.symm y)
          (realPart (V (e.symm y)) (u (e.symm y)))) : ℝ) : ℂ) +
        Complex.I * ((φ y * b.coord j (t.continuousLinearMapAt ℝ (e.symm y)
          (imaginaryPart (V (e.symm y)) (u (e.symm y)))) : ℝ) : ℂ) := by
  simp [OpenPartialHomeomorph.sectionComplexCutoffPushforwardSchwartz]

/-- **Pulling back the reading of a section.** If `θ = 1` on the support of `φ`, pulling back
through `θ` the reading `φ · t(u ∘ e⁻¹)` of a section `u` of `ℂ ⊗ V` in the chart and the frame
gives `(φ ∘ e) u`, where `φ ∘ e` is extended by `0` off the chart source. -/
theorem sectionComplexCutoffPullback_sectionComplexCutoffPushforwardSchwartz_apply
    {φ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθφ : ∀ x ∈ tsupport φ, θ x = 1) (u : Γℂ) (x : M) :
    e.sectionComplexCutoffPullback he t ht b θ
        (ContMDiffMap.ofContDiff (e.sectionComplexCutoffPushforwardSchwartz he t ht b φ u)
          ((e.sectionComplexCutoffPushforwardSchwartz he t ht b φ u).smooth ⊤)) x =
      e.cutoffPullback he φ 1 x • u x := by
  by_cases hx : x ∉ e.source
  · simp [OpenPartialHomeomorph.sectionComplexCutoffPullback_apply_of_notMem he t ht b θ _ hx,
      e.cutoffPullback_apply_of_notMem he _ _ hx]
  rw [not_not] at hx
  have hθ : θ (e x) * φ (e x) = φ (e x) := by
    by_cases hφ : φ (e x) = 0
    · simp [hφ]
    · rw [hθφ _ (subset_tsupport _ hφ), one_mul]
  -- The real and the imaginary parts have the same frame coefficients.
  refine complexification_ext ?_ ?_ <;>
    [rw [← ContMDiffSection.realPartLinearMap_apply,
      realPartLinearMap_sectionComplexCutoffPullback, map_smul];
    rw [← ContMDiffSection.imaginaryPartLinearMap_apply,
      imaginaryPartLinearMap_sectionComplexCutoffPullback, map_smul]] <;>
  · refine (t.continuousLinearEquivAt ℝ _ (ht hx)).injective (b.ext_elem fun i ↦ ?_)
    rw [t.coe_continuousLinearEquivAt_eq,
      OpenPartialHomeomorph.repr_continuousLinearMapAt_sectionFrameCutoffPullback_apply he t ht b
        θ _ _ hx]
    simp only [ContMDiffMap.coe_ofContDiff,
      OpenPartialHomeomorph.sectionComplexCutoffPushforwardSchwartz_apply]
    rw [e.left_inv hx]
    simp [e.cutoffPullback_apply_of_mem he _ _ hx, ← mul_assoc, hθ, Module.Basis.coord_apply]


/-! ### Reading in the complexified frame -/

omit [T2Space M] in
/-- **The reading in the complexified frame.** The complexification `t_ℂ` of the frame `t`
(`Bundle.Trivialization.complexification`) is a complex frame of `ℂ ⊗ V`, and the real basis `b` is
a complex basis `b_ℂ` of the complexified model fibre. If `ρ = 1` on `e⁻¹(supp φ)`, the reading
`φ · (ρ b_ℂ,k*(t_ℂ u) ∘ e⁻¹)` of the cut-off frame coefficient of a section `u` of `ℂ ⊗ V` along
`b_ℂ,k` is the `k`-th component of its reading `φ · t(u ∘ e⁻¹)` in the chart and the real frame. -/
theorem cutoffPushforwardSchwartz_cutoffFrameCoeff_complexification
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    (hρ : tsupport ρ ⊆ t.complexification.baseSet) (hρφ : ∀ y ∈ tsupport φ, ρ (e.symm y) = 1)
    (u : Γℂ) (k : ι) :
    e.cutoffPushforwardSchwartz he φ (t.complexification.cutoffFrameCoeff ρ hρ
        ((IsBaseChange.basis b (Complexification.isBaseChange F)).coord k).toContinuousLinearMap
        u) =
      (e.sectionComplexCutoffPushforwardSchwartz he t ht b φ u).postcompCLM
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) k) := by
  ext y
  simp only [OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply, SchwartzMap.postcompCLM_apply,
    ContinuousLinearMap.proj_apply,
    OpenPartialHomeomorph.sectionComplexCutoffPushforwardSchwartz_apply,
    Trivialization.cutoffFrameCoeff_apply]
  by_cases hφ : φ y = 0
  · simp [hφ]
  -- On the support of `φ`, the point `e⁻¹ y` lies in the base set of `t` and `ρ = 1` there.
  have hx : e.symm y ∈ t.baseSet := ht (e.map_target (φ.tsupport_subset (subset_tsupport _ hφ)))
  have hx' : e.symm y ∈ t.complexification.baseSet := by simpa using hx
  rw [hρφ y (subset_tsupport _ hφ), one_smul, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_isBaseChange_basis_complexification,
    ← t.complexification.coe_continuousLinearEquivAt_eq hx',
    ← t.coe_continuousLinearEquivAt_eq hx]
  have hre : (t.complexification.continuousLinearEquivAt ℂ _ hx' (u (e.symm y))).re =
      t.continuousLinearEquivAt ℝ _ hx (realPart _ (u (e.symm y))) := by
    simp [t.continuousLinearEquivAt_complexification hx]
  have him : (t.complexification.continuousLinearEquivAt ℂ _ hx' (u (e.symm y))).im =
      t.continuousLinearEquivAt ℝ _ hx (imaginaryPart _ (u (e.symm y))) := by
    simp [t.continuousLinearEquivAt_complexification hx]
  rw [hre, him, Complex.real_smul]
  push_cast
  ring

omit [FiniteDimensional ℝ F] in
/-- **The pullback in the complexified frame.** If `ρ = 1` on `e⁻¹(supp θ)`, pulling a smooth
function `g : ℝⁿ → ℂ^ι` back through `θ` to a section of `ℂ ⊗ V` is summing its components `g_l`,
pulled back through `θ` to functions on `M`, against the cut-off frame sections `ρ t_ℂ⁻¹ b_ℂ,l` of
the complexified frame. -/
theorem sectionComplexCutoffPullback_ofContDiff_eq_sum_smul_cutoffFrameSection
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    (hρ : tsupport ρ ⊆ t.complexification.baseSet) (hρθ : ∀ y ∈ tsupport θ, ρ (e.symm y) = 1)
    {g : CoordinateSpace n → ι → ℂ} (hg : ContDiff ℝ ∞ g) :
    e.sectionComplexCutoffPullback he t ht b θ (ContMDiffMap.ofContDiff g hg) =
      ∑ l, e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff (fun y ↦ g y l)
          (contDiff_pi.1 hg l)) •
        t.complexification.cutoffFrameSection ρ hρ
          (IsBaseChange.basis b (Complexification.isBaseChange F) l) := by
  classical
  ext x
  simp only [ContMDiffSection.coe_sum, Finset.sum_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra]
  by_cases hx : x ∉ e.source
  · simp [OpenPartialHomeomorph.sectionComplexCutoffPullback_apply_of_notMem he t ht b θ _ hx,
      e.complexCutoffPullback_apply_of_notMem he _ _ hx]
  rw [not_not] at hx
  have hxt : x ∈ t.baseSet := ht hx
  have hxt' : x ∈ t.complexification.baseSet := by simpa using hxt
  -- Compare the coordinates of both sides in the complexified frame.
  refine (t.complexification.continuousLinearEquivAt ℂ x hxt').injective
    ((IsBaseChange.basis b (Complexification.isBaseChange F)).ext_elem fun l ↦ ?_)
  have hc (v : Complexification F) : t.complexification.continuousLinearMapAt ℂ x
      (t.complexification.symm x v) = v := by
    rw [← Trivialization.symmL_apply (R := ℂ) _ hxt',
      Trivialization.continuousLinearMapAt_symmL _ hxt']
  have hc' (r : ℝ) (v : Complexification F) : t.complexification.continuousLinearMapAt ℂ x
      (r • t.complexification.symm x v) = (r : ℂ) • v := by
    rw [← algebraMap_smul ℂ r (t.complexification.symm x v), map_smul, hc]
    rfl
  -- The real and imaginary parts of the coordinates in `t ⊗ ℂ` are the coordinates in `t` of the
  -- real and imaginary parts.
  have hre (w : ℂ ⊗[ℝ] V x) : (t.complexification.continuousLinearMapAt ℂ x w).re =
      t.continuousLinearMapAt ℝ x (realPart _ w) := by
    rw [← t.complexification.coe_continuousLinearEquivAt_eq hxt',
      ← t.coe_continuousLinearEquivAt_eq hxt]
    simp [t.continuousLinearEquivAt_complexification hxt]
  have him (w : ℂ ⊗[ℝ] V x) : (t.complexification.continuousLinearMapAt ℂ x w).im =
      t.continuousLinearMapAt ℝ x (imaginaryPart _ w) := by
    rw [← t.complexification.coe_continuousLinearEquivAt_eq hxt',
      ← t.coe_continuousLinearEquivAt_eq hxt]
    simp [t.continuousLinearEquivAt_complexification hxt]
  rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply]
  simp only [map_sum, map_smul, Trivialization.cutoffFrameSection_apply,
    Trivialization.coe_continuousLinearEquivAt_eq, hc', Module.Basis.coord_apply,
    Module.Basis.repr_self, ContMDiffMap.coe_ofContDiff, smul_eq_mul,
    e.complexCutoffPullback_apply_of_mem he _ _ hx]
  rw [← Module.Basis.coord_apply, Module.Basis.coord_isBaseChange_basis_complexification, hre, him,
    OpenPartialHomeomorph.realPart_sectionComplexCutoffPullback_apply_of_mem he t ht b θ _ hx,
    OpenPartialHomeomorph.imaginaryPart_sectionComplexCutoffPullback_apply_of_mem he t ht b θ _ hx,
    Trivialization.continuousLinearMapAt_symmL _ hxt,
    Trivialization.continuousLinearMapAt_symmL _ hxt]
  simp only [map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, ContMDiffMap.coe_ofContDiff, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hθ : θ (e x) = 0
  · simp [hθ]
  have hρx : ρ x = 1 := by simpa [e.left_inv hx] using hρθ (e x) (subset_tsupport _ hθ)
  apply Complex.ext <;> simp [hρx]

end OpenPartialHomeomorph

namespace TauCeti

/-- **The readings of a section, pulled back and summed over a partition.** Let `φᵢ` be cutoffs in
charts `eᵢ`, over whose sources `V` has frames `tᵢ`, such that the readings `φᵢ ∘ eᵢ` on `M` add up
to `1`, and `θᵢ = 1` on the support of `φᵢ`. Then pulling back through `θᵢ` the readings
`φᵢ · tᵢ(u ∘ eᵢ⁻¹)` of a section `u` of `ℂ ⊗ V` and summing over `i` gives back `u`. -/
theorem sum_sectionComplexCutoffPullback_sectionComplexCutoffPushforwardSchwartz {κ : Type*}
    [Fintype κ] {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : κ → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (t i)]
    (ht : ∀ i, (e i).source ⊆ (t i).baseSet) {φ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hθφ : ∀ i, ∀ x ∈ tsupport (φ i), θ i x = 1) (u : Γℂ) :
    ∑ i, (e i).sectionComplexCutoffPullback (he i) (t i) (ht i) b (θ i)
        (ContMDiffMap.ofContDiff ((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i)
          b (φ i) u) (((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b (φ i)
            u).smooth ⊤)) = u := by
  ext x
  simp [ContMDiffSection.coe_sum,
    OpenPartialHomeomorph.sectionComplexCutoffPullback_sectionComplexCutoffPushforwardSchwartz_apply
      _ _ _ _ (hθφ _), ← Finset.sum_smul, hφ x]

end TauCeti

end Complexification
