/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.Topology.ContinuousMap.CompactlySupported
import TauCeti.Topology.VectorBundle.OrthonormalTrivialization
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Topology.VectorBundle.Section
public import TauCeti.Topology.VectorBundle.Smul
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.VectorValued

/-!
# The Riesz representation theorem for sections of a Riemannian vector bundle

Let `E → B` be a continuous Riemannian vector bundle with finite-dimensional model fibre `F` over a
Hausdorff, second-countable topological manifold `B` modelled on a finite-dimensional real normed
space `H`, for instance the tangent bundle of a Riemannian manifold. Its compactly supported
continuous sections form the submodule `TauCeti.compactlySupportedSections F E`. A linear functional
`L` on them that is bounded on each compact set,

`sup { L X | ‖X x‖ ≤ 1 for all x, tsupport ‖X‖ ⊆ K } < ∞` for every compact `K ⊆ B`,

is integration against a measure with a unit section: there are a measure `‖L‖` on `B`, finite on
compact sets, and a measurable section `η` with `‖η x‖ = 1` for `‖L‖`-almost every `x`, such that

`L X = ∫ ⟪η x, X x⟫ d‖L‖(x)` for every compactly supported continuous section `X`,

and `‖L‖ (W) = sup { L X | ‖X x‖ ≤ 1 for all x, tsupport ‖X‖ ⊆ W }` for every open `W ⊆ B`
(`TauCeti.exists_apply_eq_integral_inner_section`). The measure is unique and the section is unique
almost everywhere (`TauCeti.measure_eq_and_ae_eq_of_apply_eq_integral_inner_section`), and
conversely every such representation bounds `L` on compact sets
(`TauCeti.exists_le_of_apply_eq_integral_inner_section`). This is the form of the Riesz
representation theorem in which the first variation of a varifold on a Riemannian manifold with
locally bounded first variation is a vector-valued Radon measure.

Measurability of a section `η` means measurability of `x ↦ (x, η x)` into the total space with its
Borel σ-algebra; the fibre inner product of two measurable sections is then measurable
(`TauCeti.measurable_inner_section`).

## The argument

Near each point, a chart of `B` and a linear trivialization of `E` with isometric fibre maps
(`OrthonormalBasis.exists_orthonormal_trivialization`) identify the sections supported in their
common domain with the compactly supported continuous vector fields on an open set of `H`, fibre
norms with Euclidean norms (`TauCeti.localSection`, `TauCeti.localCoord`). The Riesz
representation theorem for vector fields, `TauCeti.RealRMK.exists_apply_eq_integral_inner`, then
gives the local measure and unit section (`TauCeti.exists_local_apply_eq_integral_inner`), and its
uniqueness gives uniqueness on each open subset of the domain
(`TauCeti.restrict_eq_and_ae_eq_of_local_apply_eq_integral_inner`). Countably many such domains
cover `B`; the local pairs agree on overlaps, so they glue along the disjointed cover. A partition
of unity subordinate to the cover splits each section into finitely many local ones, which gives
the representation. For the formula on an open set `W`, a cutoff of a compact `K ⊆ W` is split by
the partition of unity, and on each piece a nearly optimal local section exists by the local
formula; their weighted sum is a section of norm at most one supported in `W` with `L` at least
`‖L‖ (K) - ε`.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, Theorems 4.1 and 4.2 (the Riesz
  representation theorem for vector-valued functionals).
-/

public section

noncomputable section

open Bundle MeasureTheory Set TopologicalSpace Function Topology
open scoped ENNReal Topology InnerProductSpace RealInnerProductSpace CompactlySupported

namespace TauCeti

section Sections

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

variable (F E) in
/-- The compactly supported continuous sections of a real vector bundle `E` with normed fibres:
the sections `X` with `x ↦ (x, X x)` continuous into the total space and with fibre norm
`x ↦ ‖X x‖` of compact support. -/
def compactlySupportedSections : Submodule ℝ (∀ x, E x) where
  carrier := {X | Continuous (fun x ↦ TotalSpace.mk' F x (X x)) ∧
    HasCompactSupport fun x ↦ ‖X x‖}
  add_mem' {X Y} hX hY := by
    refine ⟨hX.1.add_section ℝ hY.1, (hX.2.add hY.2).mono' fun x hx ↦ subset_tsupport _ ?_⟩
    intro h
    simp only [Pi.add_apply] at h
    rw [add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _), norm_eq_zero,
      norm_eq_zero] at h
    exact hx (by simp [h.1, h.2])
  zero_mem' := ⟨Trivialization.continuous_zeroSection ℝ (F := F) (E := E), by
    simp [HasCompactSupport]⟩
  smul_mem' c X hX := by
    refine ⟨continuous_const.smul_totalSpace hX.1, hX.2.mono fun x hx ↦ ?_⟩
    simp only [mem_support, ne_eq, Pi.smul_apply, norm_smul, mul_eq_zero, not_or] at hx ⊢
    exact hx.2

/-- The product of a compactly supported continuous section by a continuous function is a
compactly supported continuous section. -/
theorem smul_mem_compactlySupportedSections {c : B → ℝ} (hc : Continuous c) {X : ∀ x, E x}
    (hX : X ∈ compactlySupportedSections F E) :
    (fun x ↦ c x • X x) ∈ compactlySupportedSections F E :=
  ⟨continuous_iff_continuousAt.2 fun x ↦ hc.continuousAt.smul_section hX.1.continuousAt,
    hX.2.mono fun x hx ↦ by
    simp only [mem_support, ne_eq, norm_smul, mul_eq_zero, not_or] at hx ⊢
    exact hx.2⟩

/-- The closed support of `c • X` lies in the closed support of `c`. -/
theorem tsupport_norm_smul_subset_left (c : B → ℝ) (X : ∀ x, E x) :
    tsupport (fun x ↦ ‖c x • X x‖) ⊆ tsupport c :=
  closure_mono fun x hx ↦ by
    simp only [mem_support, ne_eq, norm_smul, mul_eq_zero, not_or, norm_eq_zero] at hx ⊢
    exact hx.1

/-- The closed support of `c • X` lies in the closed support of the fibre norm of `X`. -/
theorem tsupport_norm_smul_subset_right (c : B → ℝ) (X : ∀ x, E x) :
    tsupport (fun x ↦ ‖c x • X x‖) ⊆ tsupport fun x ↦ ‖X x‖ :=
  closure_mono fun x hx ↦ by
    simp only [mem_support, ne_eq, norm_smul, mul_eq_zero, not_or] at hx ⊢
    exact hx.2

end Sections

/-- A section vanishes off the closed support of its fibre norm. -/
theorem eq_zero_of_notMem_tsupport_norm {B : Type*} [TopologicalSpace B] {E : B → Type*}
    [∀ x, NormedAddCommGroup (E x)] {X : ∀ x, E x} {x : B}
    (hx : x ∉ tsupport fun x ↦ ‖X x‖) : X x = 0 :=
  norm_eq_zero.1 (image_eq_zero_of_notMem_tsupport (f := fun x ↦ ‖X x‖) hx)

/-- The integral of the fibre inner product with a section supported in `S` is the integral over
`S`. -/
theorem integral_restrict_of_tsupport_subset {B : Type*} [TopologicalSpace B] {E : B → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)] [MeasurableSpace B]
    {ν : Measure B} {ξ X : ∀ x, E x} {S : Set B} (hX : tsupport (fun x ↦ ‖X x‖) ⊆ S) :
    ∫ x in S, ⟪ξ x, X x⟫ ∂ν = ∫ x, ⟪ξ x, X x⟫ ∂ν :=
  setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ fun x hx ↦ by
    rw [eq_zero_of_notMem_tsupport_norm fun h ↦ hx (hX h), inner_zero_right])

section Local

variable {H : Type*} [NormedAddCommGroup H]
  {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  (e : Trivialization F (π F E)) [e.IsLinear ℝ] {Ω : Opens H} {ι : Ω → B}

omit [FiberBundle F E] [VectorBundle ℝ F E] in
/-- A linear trivialization with isometric fibre maps preserves inner products. -/
theorem inner_trivialization_symm (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖)
    {b : B} (hb : b ∈ e.baseSet) (u : F) (v : E b) :
    ⟪e.symm b u, v⟫ = ⟪u, (e ⟨b, v⟩).2⟫ := by
  let A : E b ≃ₗᵢ[ℝ] F :=
    { toLinearEquiv := (e.linearEquivAt ℝ b hb)
      norm_map' := fun v ↦ by simpa [Trivialization.linearEquivAt_apply] using he b hb v }
  have hA (v : E b) : A v = (e ⟨b, v⟩).2 := by simp [A, Trivialization.linearEquivAt_apply]
  have hsymm : e.symm b u = A.symm u := by
    apply A.injective
    rw [hA, Trivialization.apply_mk_symm e hb, LinearIsometryEquiv.apply_symm_apply]
  rw [hsymm, ← A.inner_map_map, ← hA]
  simp

omit [InnerProductSpace ℝ F] [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [e.IsLinear ℝ] in
/-- A linear trivialization with isometric fibre maps has isometric inverse fibre maps. -/
theorem norm_trivialization_symm (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖)
    {b : B} (hb : b ∈ e.baseSet) (u : F) : ‖e.symm b u‖ = ‖u‖ := by
  rw [← he b hb, Trivialization.apply_mk_symm e hb]

variable (ι) in
/-- The section of `E` with coordinates `f` in the trivialization `e`, read through `ι`: its value
at `ι y` is `e.symm (ι y) (f y)`, and it vanishes off the range of `ι`. -/
def localSection (f : Ω → F) : ∀ x, E x :=
  fun x ↦ e.symmL ℝ x (extend ι f 0 x)

omit [VectorBundle ℝ F E] in
/-- At a point `ι y`, the local section is `e.symm (ι y) (f y)`. -/
theorem localSection_apply (hι : Injective ι) (hιe : range ι ⊆ e.baseSet) (f : Ω → F) (y : Ω) :
    localSection e ι f (ι y) = e.symm (ι y) (f y) := by
  simp [localSection, hι.extend_apply, e.symmL_apply (hιe (mem_range_self y))]

omit [VectorBundle ℝ F E] in
/-- The local section vanishes off the range of `ι`. -/
theorem localSection_of_notMem (f : Ω → F) {x : B} (hx : x ∉ range ι) :
    localSection e ι f x = 0 := by
  rw [localSection, extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx ⟨y, hy⟩, Pi.zero_apply, map_zero]

omit [VectorBundle ℝ F E] in
/-- For an isometric trivialization, the fibre norm of the local section is the norm of its
coordinates. -/
theorem norm_localSection (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖)
    (hιe : range ι ⊆ e.baseSet) (f : Ω → F) (x : B) :
    ‖localSection e ι f x‖ = ‖extend ι f 0 x‖ := by
  by_cases hx : x ∈ range ι
  · rw [localSection, e.symmL_apply (hιe hx), norm_trivialization_symm e he (hιe hx)]
  · rw [localSection_of_notMem e f hx, extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx ⟨y, hy⟩]
    simp

omit [VectorBundle ℝ F E] in
/-- The local section is additive in its coordinates. -/
theorem localSection_add (f g : Ω → F) :
    localSection e ι (f + g) = localSection e ι f + localSection e ι g := by
  ext x
  simp only [localSection, Pi.add_apply, ← map_add]
  congr 1
  by_cases h : ∃ y, ι y = x
  · classical
    simp only [Function.extend_def, h, dite_true, Pi.add_apply]
  · simp [extend_apply' _ _ _ h]

omit [VectorBundle ℝ F E] in
/-- The local section is homogeneous in its coordinates. -/
theorem localSection_smul (c : ℝ) (f : Ω → F) :
    localSection e ι (c • f) = c • localSection e ι f := by
  ext x
  simp only [localSection, Pi.smul_apply, ← map_smul]
  congr 1
  by_cases h : ∃ y, ι y = x
  · classical
    simp only [Function.extend_def, h, dite_true, Pi.smul_apply]
  · simp [extend_apply' _ _ _ h]

omit [VectorBundle ℝ F E] in
/-- For an isometric trivialization, the fibre norm of the local section is the norm of its
coordinates, as functions. -/
theorem norm_localSection_eq (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖)
    (hιe : range ι ⊆ e.baseSet) (f : Ω → F) :
    (fun x ↦ ‖localSection e ι f x‖) = fun x ↦ ‖extend ι f 0 x‖ :=
  funext (norm_localSection e he hιe f)

variable [T2Space B]

/-- The local section with continuous, compactly supported coordinates is continuous. -/
theorem continuous_localSection (hι : IsOpenEmbedding ι) (hιe : range ι ⊆ e.baseSet)
    (f : C_c(Ω, F)) : Continuous fun x ↦ TotalSpace.mk' F x (localSection e ι f x) := by
  have hg : Continuous (extend ι f 0) := by
    rw [← CompactlySupportedContinuousMap.coe_extendZero hι]
    exact (f.extendZero hι).continuous
  have hfs := f.hasCompactSupport
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : x ∈ e.baseSet
  · rw [e.continuousAt_section_iff hx]
    refine hg.continuousAt.congr ?_
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    simp [localSection, e.symmL_apply hy, e.apply_mk_symm hy]
  · have hx' : x ∉ tsupport (extend ι f 0) := fun h ↦ hx (hιe
      (image_subset_range _ _ (hfs.tsupport_extend_zero_subset hι.continuous h)))
    refine (Trivialization.continuousAt_zeroSection ℝ (F := F) (E := E) x).congr ?_
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx'] with y hy
    simp [zeroSection, localSection, image_eq_zero_of_notMem_tsupport hy]

omit [VectorBundle ℝ F E] in
/-- The closed support of the local section lies in the image of the closed support of its
coordinates. -/
theorem tsupport_norm_localSection_subset (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖)
    (hι : IsOpenEmbedding ι) (hιe : range ι ⊆ e.baseSet) {f : Ω → F} (hfs : HasCompactSupport f) :
    tsupport (fun x ↦ ‖localSection e ι f x‖) ⊆ ι '' tsupport f := by
  rw [norm_localSection_eq e he hιe, tsupport, show (fun x ↦ ‖extend ι f 0 x‖) =
    norm ∘ extend ι f 0 from rfl, support_comp_eq norm (fun {_} ↦ norm_eq_zero)]
  exact hfs.tsupport_extend_zero_subset hι.continuous

variable (ι) in
/-- The local section of a compactly supported continuous coordinate field, as a linear map into
the compactly supported continuous sections. -/
def localSectionₗ (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖)
    (hι : IsOpenEmbedding ι) (hιe : range ι ⊆ e.baseSet) :
    C_c(Ω, F) →ₗ[ℝ] compactlySupportedSections F E where
  toFun f := ⟨localSection e ι f, continuous_localSection e hι hιe f,
    by
      rw [norm_localSection_eq e he hιe]
      exact (f.hasCompactSupport.extend_zero hι.continuous).norm⟩
  map_add' f g := Subtype.ext (localSection_add e f g)
  map_smul' c f := Subtype.ext (localSection_smul e c f)

variable (ι) in
/-- The coordinates in the trivialization `e` of a section, read through `ι`. -/
def localCoord (X : ∀ x, E x) : Ω → F :=
  fun y ↦ (e ⟨ι y, X (ι y)⟩).2

omit [InnerProductSpace ℝ F] [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [e.IsLinear ℝ] [T2Space B] in
/-- For an isometric trivialization, the coordinates of a section have the norm of the section. -/
theorem norm_localCoord (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖)
    (hιe : range ι ⊆ e.baseSet) (X : ∀ x, E x) (y : Ω) :
    ‖localCoord e ι X y‖ = ‖X (ι y)‖ :=
  he _ (hιe ⟨y, rfl⟩) _

omit [InnerProductSpace ℝ F] [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [e.IsLinear ℝ] [T2Space B] [∀ x, NormedAddCommGroup (E x)] in
/-- The coordinates of a continuous section are continuous. -/
theorem continuous_localCoord (hι : Continuous ι) (hιe : range ι ⊆ e.baseSet) {X : ∀ x, E x}
    (hX : Continuous fun x ↦ TotalSpace.mk' F x (X x)) : Continuous (localCoord e ι X) :=
  continuous_snd.comp (e.continuousOn.comp_continuous (hX.comp hι) fun y ↦
    e.mem_source.2 (hιe ⟨y, rfl⟩))

omit [InnerProductSpace ℝ F] [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [e.IsLinear ℝ] [T2Space B] in
/-- The closed support of the coordinates of a section lies over the closed support of its fibre
norm. -/
theorem tsupport_localCoord_subset (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖)
    (hι : Continuous ι) (hιe : range ι ⊆ e.baseSet) (X : ∀ x, E x) :
    tsupport (localCoord e ι X) ⊆ ι ⁻¹' tsupport fun x ↦ ‖X x‖ :=
  closure_minimal (fun y hy ↦ subset_tsupport _ (by
    simpa [mem_support, ← norm_localCoord e he hιe X y] using hy))
    ((isClosed_tsupport _).preimage hι)

omit [InnerProductSpace ℝ F] [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [e.IsLinear ℝ] [T2Space B] in
/-- The coordinates of a section with compact support in the range of `ι` have compact
support. -/
theorem hasCompactSupport_localCoord (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖)
    (hι : IsOpenEmbedding ι) (hιe : range ι ⊆ e.baseSet) {X : ∀ x, E x}
    (hX : HasCompactSupport fun x ↦ ‖X x‖) (hXι : tsupport (fun x ↦ ‖X x‖) ⊆ range ι) :
    HasCompactSupport (localCoord e ι X) :=
  IsCompact.of_isClosed_subset (hι.isInducing.isCompact_preimage' hX hXι) (isClosed_tsupport _)
    (tsupport_localCoord_subset e he hι.continuous hιe X)

omit [T2Space B] [VectorBundle ℝ F E] in
/-- A section supported in the range of `ι` is the local section of its coordinates. -/
theorem localSection_localCoord (hι : Injective ι) (hιe : range ι ⊆ e.baseSet)
    {X : ∀ x, E x} (hXι : tsupport (fun x ↦ ‖X x‖) ⊆ range ι) :
    localSection e ι (localCoord e ι X) = X := by
  ext x
  by_cases hx : x ∈ range ι
  · obtain ⟨y, rfl⟩ := hx
    rw [localSection_apply e hι hιe, localCoord, e.symm_apply_apply_mk (hιe ⟨y, rfl⟩)]
  · rw [localSection_of_notMem e _ hx]
    exact (norm_eq_zero.1 (image_eq_zero_of_notMem_tsupport (f := fun x ↦ ‖X x‖)
      fun h ↦ hx (hXι h))).symm

omit [T2Space B] [VectorBundle ℝ F E] in
/-- The coordinates of a local section are its coordinate function. -/
theorem localCoord_localSection (hι : Injective ι) (hιe : range ι ⊆ e.baseSet) (f : Ω → F) :
    localCoord e ι (localSection e ι f) = f := by
  ext y
  rw [localCoord, localSection_apply e hι hιe, e.apply_mk_symm (hιe ⟨y, rfl⟩)]

omit [TopologicalSpace B] [InnerProductSpace ℝ F] [T2Space B] in
/-- Extension by zero preserves a bound of one on the norm. -/
theorem norm_extend_zero_le {f : Ω → F} (hf : ∀ y, ‖f y‖ ≤ 1) (hι : Injective ι) (x : B) :
    ‖extend ι f 0 x‖ ≤ 1 := by
  by_cases hx : ∃ y, ι y = x
  · obtain ⟨y, rfl⟩ := hx
    rw [hι.extend_apply]
    exact hf y
  · simp [extend_apply' _ _ _ hx]

omit [T2Space B] in
/-- A section given in the trivialization `e` by measurable coordinates `g` on the base is
measurable into the total space. -/
theorem measurable_symmL_section [MeasurableSpace B] [BorelSpace B] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopologyEither B F] [MeasurableSpace (TotalSpace F E)]
    [BorelSpace (TotalSpace F E)] {g : B → F} (hg : Measurable g) :
    Measurable fun x ↦ TotalSpace.mk' F x (e.symmL ℝ x (g x)) := by
  classical
  let s : Set (B × F) := e.baseSet ×ˢ univ
  have hΦ : Measurable (s.piecewise (fun z ↦ TotalSpace.mk' F z.1 (e.symm z.1 z.2))
      fun p ↦ zeroSection F E p.1) :=
    ContinuousOn.measurable_piecewise e.continuousOn_symm
      ((Trivialization.continuous_zeroSection ℝ).comp continuous_fst).continuousOn
      (e.open_baseSet.measurableSet.prod MeasurableSet.univ)
  convert hΦ.comp (measurable_id.prodMk hg) using 1
  funext x
  by_cases hx : x ∈ e.baseSet
  · simp [s, hx, Set.piecewise, e.symmL_apply hx]
  · simp [s, hx, Set.piecewise, e.symmL_apply_of_notMem hx, zeroSection]

omit [T2Space B] in
/-- A local section with measurable coordinates is measurable into the total space. -/
theorem measurable_localSection [MeasurableSpace B] [BorelSpace B] [MeasurableSpace H]
    [BorelSpace H] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopologyEither B F]
    [MeasurableSpace (TotalSpace F E)] [BorelSpace (TotalSpace F E)] (hι : IsOpenEmbedding ι)
    {f : Ω → F} (hf : Measurable f) :
    Measurable fun x ↦ TotalSpace.mk' F x (localSection e ι f x) :=
  measurable_symmL_section e (hι.measurableEmbedding.measurable_extend hf measurable_const)

omit [InnerProductSpace ℝ F] [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [e.IsLinear ℝ] [T2Space B] [∀ x, NormedAddCommGroup (E x)] in
/-- The coordinates of a measurable section are measurable. -/
theorem measurable_localCoord [MeasurableSpace B] [BorelSpace B] [MeasurableSpace H]
    [BorelSpace H] [MeasurableSpace F] [BorelSpace F] [MeasurableSpace (TotalSpace F E)]
    [BorelSpace (TotalSpace F E)] (hι : IsOpenEmbedding ι) (hιe : range ι ⊆ e.baseSet)
    {X : ∀ x, E x} (hX : Measurable fun x ↦ TotalSpace.mk' F x (X x)) :
    Measurable (localCoord e ι X) := by
  classical
  have hΦ : Measurable (e.source.piecewise (fun z ↦ (e z).2) 0) :=
    ContinuousOn.measurable_piecewise (continuous_snd.comp_continuousOn e.continuousOn)
      continuousOn_const e.open_source.measurableSet
  convert hΦ.comp (hX.comp hι.continuous.measurable) using 1
  funext y
  have hy : TotalSpace.mk' F (ι y) (X (ι y)) ∈ e.source := e.mem_source.2 (hιe ⟨y, rfl⟩)
  simp [localCoord, hy]

variable [NormedSpace ℝ H] [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {L : compactlySupportedSections F E →ₗ[ℝ] ℝ}

/-- **The Riesz representation theorem for sections, local form.** Let `e` be a linear
trivialization with isometric fibre maps and `ι` an open embedding of an open set of a
finite-dimensional space into its base set. A linear functional `L` on the compactly supported
continuous sections that is bounded above on the sections of norm at most one supported in each
compact set is, on the sections supported in the range of `ι`, integration against a measure `μ`
carried by the range of `ι` with a unit section `η`: `L X = ∫ ⟪η x, X x⟫ dμ(x)`. On each open set
`W` in the range of `ι`, `μ W` is the supremum of `L X` over the sections of norm at most one
supported in `W`. -/
theorem exists_local_apply_eq_integral_inner
    [MeasurableSpace (TotalSpace F E)] [BorelSpace (TotalSpace F E)]
    (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖) (hι : IsOpenEmbedding ι)
    (hιe : range ι ⊆ e.baseSet)
    (hL : ∀ K : Set B, IsCompact K → ∃ C : ℝ, ∀ X : compactlySupportedSections F E,
      tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ K → (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) → L X ≤ C) :
    ∃ (μ : Measure B) (η : ∀ x, E x), μ (range ι)ᶜ = 0 ∧
      (∀ K, IsCompact K → K ⊆ range ι → μ K < ∞) ∧
      (Measurable fun x ↦ TotalSpace.mk' F x (η x)) ∧ (∀ᵐ x ∂μ, ‖η x‖ = 1) ∧
      (∀ X : compactlySupportedSections F E, tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ range ι →
        L X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ) ∧
      ∀ W : Set B, IsOpen W → W ⊆ range ι → μ W =
        ⨆ (X : compactlySupportedSections F E) (_ : tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ W)
          (_ : ∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1), ENNReal.ofReal (L X) := by
  set S := localSectionₗ e ι he hι hιe
  -- The coordinates of a section supported in the range of `ι`, as a compactly supported field.
  let coord (X : compactlySupportedSections F E)
      (hX : tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ range ι) : C_c(Ω, F) :=
    ⟨⟨localCoord e ι X, continuous_localCoord e hι.continuous hιe X.property.1⟩,
      hasCompactSupport_localCoord e he hι hιe X.property.2 hX⟩
  have hS (X : compactlySupportedSections F E)
      (hX : tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ range ι) : S (coord X hX) = X :=
    Subtype.ext (localSection_localCoord e hι.injective hιe hX)
  have hSn (f : C_c(Ω, F)) (hf : ∀ y, ‖f y‖ ≤ 1) (x : B) : ‖(S f : ∀ x, E x) x‖ ≤ 1 := by
    change ‖localSection e ι f x‖ ≤ 1
    rw [norm_localSection e he hιe]
    exact norm_extend_zero_le hf hι.injective x
  have hSs (f : C_c(Ω, F)) : tsupport (fun x ↦ ‖(S f : ∀ x, E x) x‖) ⊆ ι '' tsupport f :=
    tsupport_norm_localSection_subset e he hι hιe f.hasCompactSupport
  have hLΩ : ∀ K : Set Ω, IsCompact K → ∃ C : ℝ, ∀ f : C_c(Ω, F), tsupport f ⊆ K →
      (∀ y, ‖f y‖ ≤ 1) → (L ∘ₗ S) f ≤ C := by
    intro K hK
    obtain ⟨C, hC⟩ := hL _ (hK.image hι.continuous)
    exact ⟨C, fun f hfK hf ↦ hC _ ((hSs f).trans (image_mono hfK)) (hSn f hf)⟩
  obtain ⟨μ, η, hμ, hηm, hη, hrep, hU⟩ := RealRMK.exists_apply_eq_integral_inner hLΩ
  have hme := hι.measurableEmbedding
  refine ⟨μ.map ι, localSection e ι η, ?_, fun K hK hKι ↦ ?_, measurable_localSection e hι hηm,
    ?_, fun X hX ↦ ?_, fun W hW hWι ↦ ?_⟩
  · rw [hme.map_apply]
    simp
  · rw [hme.map_apply]
    exact (hι.isInducing.isCompact_preimage' hK hKι).measure_lt_top
  · rw [hme.ae_map_iff]
    filter_upwards [hη] with y hy
    rw [norm_localSection e he hιe, hι.injective.extend_apply, hy]
  · rw [hme.integral_map, ← hS X hX]
    refine (hrep _).trans (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
    change ⟪η y, localCoord e ι X y⟫ =
      ⟪localSection e ι η (ι y), localSection e ι (localCoord e ι X) (ι y)⟫
    rw [localSection_localCoord e hι.injective hιe hX, localSection_apply e hι.injective hιe,
      inner_trivialization_symm e he (hιe ⟨y, rfl⟩), localCoord]
  · rw [hme.map_apply, hU _ (hW.preimage hι.continuous)]
    refine le_antisymm (iSup₂_le fun f hfW ↦ iSup_le fun hf ↦ ?_)
      (iSup₂_le fun X hXW ↦ iSup_le fun hX ↦ ?_)
    · exact le_iSup₂_of_le (S f) ((hSs f).trans ((image_mono hfW).trans
        (image_preimage_subset ι W))) (le_iSup_of_le (hSn f hf) le_rfl)
    · refine le_iSup₂_of_le (coord X (hXW.trans hWι))
        ((tsupport_localCoord_subset e he hι.continuous hιe X).trans (preimage_mono hXW))
        (le_iSup_of_le (fun y ↦ ?_) ?_)
      · rw [show (coord X (hXW.trans hWι)) y = localCoord e ι X y from rfl,
          norm_localCoord e he hιe]
        exact hX _
      · rw [LinearMap.comp_apply, hS X (hXW.trans hWι)]

/-- **Uniqueness in the local Riesz representation for sections.** Two measures that are finite on
the compact subsets of the range of `ι`, with measurable sections of norm one almost everywhere,
that represent `L` on the sections supported in the range of `ι` agree on the range of `ι`, and so
do the sections, almost everywhere. -/
theorem restrict_eq_and_ae_eq_of_local_apply_eq_integral_inner
    [MeasurableSpace (TotalSpace F E)] [BorelSpace (TotalSpace F E)]
    (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖) (hι : IsOpenEmbedding ι)
    (hιe : range ι ⊆ e.baseSet) {μ₁ μ₂ : Measure B} {η₁ η₂ : ∀ x, E x}
    (hμ₁ : ∀ K, IsCompact K → K ⊆ range ι → μ₁ K < ∞)
    (hμ₂ : ∀ K, IsCompact K → K ⊆ range ι → μ₂ K < ∞)
    (hη₁m : Measurable fun x ↦ TotalSpace.mk' F x (η₁ x))
    (hη₂m : Measurable fun x ↦ TotalSpace.mk' F x (η₂ x))
    (hη₁ : ∀ᵐ x ∂μ₁, ‖η₁ x‖ = 1) (hη₂ : ∀ᵐ x ∂μ₂, ‖η₂ x‖ = 1)
    (h₁ : ∀ X : compactlySupportedSections F E, tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ range ι →
      L X = ∫ x, ⟪η₁ x, (X : ∀ x, E x) x⟫ ∂μ₁)
    (h₂ : ∀ X : compactlySupportedSections F E, tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ range ι →
      L X = ∫ x, ⟪η₂ x, (X : ∀ x, E x) x⟫ ∂μ₂) :
    μ₁.restrict (range ι) = μ₂.restrict (range ι) ∧
      ∀ᵐ x ∂μ₁.restrict (range ι), η₁ x = η₂ x := by
  set S := localSectionₗ e ι he hι hιe
  have hme := hι.measurableEmbedding
  -- Each representation, read in the coordinates, represents `L ∘ S` on `Ω`.
  have key {μ : Measure B} {η : ∀ x, E x} (hμ : ∀ K, IsCompact K → K ⊆ range ι → μ K < ∞)
      (hηm : Measurable fun x ↦ TotalSpace.mk' F x (η x)) (hη : ∀ᵐ x ∂μ, ‖η x‖ = 1)
      (h : ∀ X : compactlySupportedSections F E,
        tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ range ι →
        L X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ) :
      IsFiniteMeasureOnCompacts (μ.comap ι) ∧ AEStronglyMeasurable (localCoord e ι η) (μ.comap ι) ∧
        (∀ᵐ y ∂μ.comap ι, ‖localCoord e ι η y‖ = 1) ∧
        ∀ f : C_c(Ω, F), (L ∘ₗ S) f = ∫ y, ⟪localCoord e ι η y, f y⟫ ∂μ.comap ι := by
    refine ⟨⟨fun K hK ↦ ?_⟩, (measurable_localCoord e hι hιe hηm).aestronglyMeasurable, ?_,
      fun f ↦ ?_⟩
    · rw [hme.comap_apply]
      exact hμ _ (hK.image hι.continuous) (image_subset_range _ _)
    · have : ∀ᵐ x ∂(μ.comap ι).map ι, ‖η x‖ = 1 := by
        rw [hme.map_comap]
        exact ae_restrict_of_ae hη
      filter_upwards [hme.ae_map_iff.1 this] with y hy
      rw [norm_localCoord e he hιe, hy]
    · have hsupp : tsupport (fun x ↦ ‖(S f : ∀ x, E x) x‖) ⊆ range ι :=
        (tsupport_norm_localSection_subset e he hι hιe f.hasCompactSupport).trans
          (image_subset_range _ _)
      rw [LinearMap.comp_apply, h _ hsupp, ← setIntegral_eq_integral_of_ae_compl_eq_zero
        (ae_of_all _ fun x hx ↦ ?_), ← hme.map_comap, hme.integral_map]
      · refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        change ⟪η (ι y), localSection e ι f (ι y)⟫ = ⟪localCoord e ι η y, f y⟫
        rw [localSection_apply e hι.injective hιe, real_inner_comm,
          inner_trivialization_symm e he (hιe ⟨y, rfl⟩), real_inner_comm, localCoord]
      · change ⟪η x, localSection e ι f x⟫ = 0
        rw [localSection_of_notMem e f hx, inner_zero_right]
  obtain ⟨hν₁, hτ₁m, hτ₁, hr₁⟩ := key hμ₁ hη₁m hη₁ h₁
  obtain ⟨hν₂, hτ₂m, hτ₂, hr₂⟩ := key hμ₂ hη₂m hη₂ h₂
  have hν := RealRMK.measure_eq_of_apply_eq_integral_inner hτ₁m hτ₂m hτ₁ hτ₂ hr₁ hr₂
  have hτ := RealRMK.ae_eq_of_apply_eq_integral_inner hτ₁m hτ₂m hτ₁ hτ₂ hr₁ hr₂
  refine ⟨by rw [← hme.map_comap, ← hme.map_comap, hν], ?_⟩
  rw [← hme.map_comap, hme.ae_map_iff]
  filter_upwards [hτ] with y hy
  rw [← e.symm_apply_apply_mk (hιe ⟨y, rfl⟩) (η₁ (ι y)),
    ← e.symm_apply_apply_mk (hιe ⟨y, rfl⟩) (η₂ (ι y))]
  exact congrArg _ hy

end Local

section Global

/-- A second-countable space covered by open neighbourhoods `U x` of its points is covered by
countably many of them. -/
theorem exists_seq_iUnion_eq_univ {B : Type*} [TopologicalSpace B] [SecondCountableTopology B]
    [Nonempty B] {U : B → Set B} (hU : ∀ x, IsOpen (U x)) (hx : ∀ x, x ∈ U x) :
    ∃ s : ℕ → B, ⋃ n, U (s n) = univ := by
  obtain ⟨T, hTc, hT⟩ := isOpen_iUnion_countable U hU
  have hall : ⋃ i, U i = univ := eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨x, hx x⟩
  have hTne : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp only [h, mem_empty_iff_false, iUnion_of_empty, iUnion_empty, hall] at hT
    exact empty_ne_univ hT
  obtain ⟨s, rfl⟩ := hTc.exists_eq_range hTne
  exact ⟨s, by rw [← hall, ← hT, biUnion_range]⟩

/-- The inverse of a chart, on the image of an open subset of its source, is an open embedding of
an open set of the model with range that subset. -/
theorem exists_isOpenEmbedding_range_eq_of_openPartialHomeomorph {B H : Type*} [TopologicalSpace B]
    [TopologicalSpace H] (φ : OpenPartialHomeomorph B H) {U : Set B} (hU : IsOpen U)
    (hUφ : U ⊆ φ.source) :
    ∃ (Ω : Opens H) (ι : Ω → B), IsOpenEmbedding ι ∧ range ι = U := by
  let Ω : Opens H := ⟨φ '' U, φ.isOpen_image_of_subset_source hU hUφ⟩
  have hΩ : (Ω : Set H) ⊆ φ.target := (image_mono hUφ).trans φ.image_source_subset
  refine ⟨Ω, fun y ↦ φ.symm y, .of_continuous_injective_isOpenMap ?_ ?_ ?_, ?_⟩
  · exact φ.continuousOn_symm.comp_continuous continuous_subtypeVal fun y ↦ hΩ y.property
  · intro y₁ y₂ h
    exact Subtype.ext (φ.symm.injOn (hΩ y₁.property) (hΩ y₂.property) h)
  · intro V hV
    rw [show (fun y : Ω ↦ φ.symm y) '' V = φ.symm '' ((↑) '' V) from (image_image _ _ _).symm]
    exact φ.symm.isOpen_image_of_subset_source (Ω.isOpen.isOpenMap_subtypeVal V hV)
      ((image_subset_range _ _).trans (by simpa using hΩ))
  · ext x
    constructor
    · rintro ⟨⟨_, z, hz, rfl⟩, rfl⟩
      simpa [φ.left_inv (hUφ hz)] using hz
    · intro hx
      exact ⟨⟨φ x, x, hx, rfl⟩, φ.left_inv (hUφ hx)⟩

section Glue

variable {α : Type*} [MeasurableSpace α] {V : ℕ → Set α} {μ : ℕ → Measure α}

/-- Measures that agree on the overlaps of a countable measurable cover glue: the sum of their
restrictions to the disjointed pieces of the cover restricts to each of them on its set. -/
private theorem restrict_sum_restrict_disjointed (hVm : ∀ n, MeasurableSet (V n))
    (hVu : ⋃ n, V n = univ) (h : ∀ m n, (μ m).restrict (V m ∩ V n) = (μ n).restrict (V m ∩ V n))
    (n : ℕ) :
    (Measure.sum fun k ↦ (μ k).restrict (disjointed V k)).restrict (V n) =
      (μ n).restrict (V n) := by
  have hDm (k : ℕ) : MeasurableSet (disjointed V k) := MeasurableSet.disjointed hVm k
  have hVD : V n = ⋃ k, disjointed V k ∩ V n := by
    rw [← iUnion_inter, iUnion_disjointed, hVu, univ_inter]
  rw [Measure.restrict_sum _ (hVm n)]
  conv_rhs => rw [hVD, Measure.restrict_iUnion (fun i j hij ↦
    (disjoint_disjointed V hij).mono inter_subset_left inter_subset_left)
    (fun k ↦ (hDm k).inter (hVm n))]
  congr 1
  funext k
  rw [Measure.restrict_restrict (hVm n), inter_comm]
  have h' := congrArg (fun ν : Measure α ↦ ν.restrict (disjointed V k ∩ V n)) (h k n)
  simp only [Measure.restrict_restrict ((hDm k).inter (hVm n))] at h'
  rwa [show disjointed V k ∩ V n ∩ (V k ∩ V n) = disjointed V k ∩ V n from inter_eq_left.2
    (subset_inter (inter_subset_left.trans (disjointed_subset V k)) inter_subset_right)] at h'

/-- Functions that agree almost everywhere on the overlaps of a countable measurable cover glue:
the function equal to the `n`-th one on the `n`-th disjointed piece agrees with each of them almost
everywhere on its set. -/
private theorem ae_restrict_find_eq {E : α → Type*} [∀ x n, Decidable (x ∈ V n)]
    (hVm : ∀ n, MeasurableSet (V n)) (hVu : ⋃ n, V n = univ)
    (h : ∀ m n, (μ m).restrict (V m ∩ V n) = (μ n).restrict (V m ∩ V n)) (f : ℕ → ∀ x, E x)
    (hf : ∀ m n, ∀ᵐ x ∂(μ m).restrict (V m ∩ V n), f m x = f n x)
    (hcov : ∀ x, ∃ n, x ∈ V n) (n : ℕ) :
    ∀ᵐ x ∂(μ n).restrict (V n), f (Nat.find (hcov x)) x = f n x := by
  have hDm (k : ℕ) : MeasurableSet (disjointed V k) := MeasurableSet.disjointed hVm k
  have hVD : V n = ⋃ k, disjointed V k ∩ V n := by
    rw [← iUnion_inter, iUnion_disjointed, hVu, univ_inter]
  rw [hVD, ae_restrict_iUnion_iff]
  intro k
  have h₁ : ∀ᵐ x ∂(μ n).restrict (disjointed V k ∩ V n), f k x = f n x := by
    have h' := hf k n
    rw [h k n] at h'
    exact ae_restrict_of_ae_restrict_of_subset
      (subset_inter (inter_subset_left.trans (disjointed_subset V k)) inter_subset_right) h'
  filter_upwards [h₁, ae_restrict_mem ((hDm k).inter (hVm n))] with x hx hxD
  have hk : Nat.find (hcov x) = k := by
    have := hxD.1
    rw [← preimage_find_eq_disjointed V hcov k] at this
    exact this
  rw [hk, hx]

end Glue

/-- Over a compact set `C`, the finitely many functions of a partition of unity whose supports
meet `C` sum to one. -/
private theorem sum_partitionOfUnity_eq_one {B : Type*} [TopologicalSpace B]
    (ρ : PartitionOfUnity ℕ B univ) {C : Set B} (hC : IsCompact C) {x : B} (hx : x ∈ C) :
    ∑ i ∈ (ρ.locallyFinite.finite_nonempty_inter_compact hC).toFinset, ρ i x = 1 :=
  ρ.sum_finsupport' (mem_univ x) fun i hi ↦ by
    simp only [PartitionOfUnity.mem_finsupport, mem_support] at hi
    simp only [Finite.mem_toFinset, mem_ofPred_eq]
    exact ⟨x, hi, hx⟩

/-- Any finitely many functions of a partition of unity sum to at most one. -/
private theorem sum_partitionOfUnity_le_one {B : Type*} [TopologicalSpace B]
    (ρ : PartitionOfUnity ℕ B univ) {C : Set B} (hC : IsCompact C) (x : B) :
    ∑ i ∈ (ρ.locallyFinite.finite_nonempty_inter_compact hC).toFinset, ρ i x ≤ 1 := by
  classical
  exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    fun i _ _ ↦ ρ.nonneg i x).trans_eq (ρ.sum_finsupport' (mem_univ x) Finset.subset_union_right)

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E] [FiniteDimensional ℝ F]

/-- The fibre inner product of two measurable sections of a continuous Riemannian bundle over a
second-countable base is measurable. -/
theorem measurable_inner_section [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace (TotalSpace F E)] [BorelSpace (TotalSpace F E)] {X Y : ∀ x, E x}
    (hX : Measurable fun x ↦ TotalSpace.mk' F x (X x))
    (hY : Measurable fun x ↦ TotalSpace.mk' F x (Y x)) :
    Measurable fun x ↦ ⟪X x, Y x⟫ := by
  classical
  borelize F
  rcases isEmpty_or_nonempty B with hB | hB
  · exact Subsingleton.measurable
  choose e he_lin hxe he using fun x : B ↦
    (stdOrthonormalBasis ℝ F).exists_orthonormal_trivialization (E := E) x
  obtain ⟨s, hs⟩ := exists_seq_iUnion_eq_univ (fun x ↦ (e x).open_baseSet) hxe
  have hcov (x : B) : ∃ n, x ∈ (e (s n)).baseSet := mem_iUnion.1 (hs ▸ mem_univ x)
  let P (n : ℕ) : TotalSpace F E → F := (e (s n)).source.piecewise (fun z ↦ (e (s n) z).2) 0
  have hP (n : ℕ) : Measurable (P n) :=
    ContinuousOn.measurable_piecewise (continuous_snd.comp_continuousOn (e (s n)).continuousOn)
      continuousOn_const (e (s n)).open_source.measurableSet
  convert Measurable.find (f := fun n x ↦ ⟪P n (TotalSpace.mk' F x (X x)),
    P n (TotalSpace.mk' F x (Y x))⟫) (p := fun n x ↦ x ∈ (e (s n)).baseSet)
    (fun n ↦ ((hP n).comp hX).inner ((hP n).comp hY))
    (fun n ↦ (e (s n)).open_baseSet.measurableSet) hcov using 1
  funext x
  have hx := Nat.find_spec (hcov x)
  set n := Nat.find (hcov x)
  have := he_lin (s n)
  have hsrc (v : E x) : TotalSpace.mk' F x v ∈ (e (s n)).source := (e (s n)).mem_source.2 hx
  simp only [P, piecewise, hsrc, ite_true]
  rw [← inner_trivialization_symm (e (s n)) (he (s n)) hx, (e (s n)).symm_apply_apply_mk hx]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [ChartedSpace H B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace (TotalSpace F E)] [BorelSpace (TotalSpace F E)]
  {L : compactlySupportedSections F E →ₗ[ℝ] ℝ}

variable (L) in
/-- The supremum of `L X` over the sections `X` of norm at most one supported in `W`. -/
private def supOn (W : Set B) : ℝ≥0∞ :=
  ⨆ (X : compactlySupportedSections F E) (_ : tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ W)
    (_ : ∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1), ENNReal.ofReal (L X)

variable (L) in
/-- A pair `(μ, η)` represents `L` on the sections supported in `W`. -/
private structure IsRepOn (W : Set B) (μ : Measure B) (η : ∀ x, E x) : Prop where
  finite : ∀ K, IsCompact K → K ⊆ W → μ K < ∞
  meas : Measurable fun x ↦ TotalSpace.mk' F x (η x)
  norm : ∀ᵐ x ∂μ, ‖η x‖ = 1
  rep : ∀ X : compactlySupportedSections F E, tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ W →
    L X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ

omit [IsContinuousRiemannianBundle F E] [FiniteDimensional ℝ F] [T2Space B] [BorelSpace B]
  [BorelSpace (TotalSpace F E)] in
private theorem IsRepOn.mono {W W' : Set B} {μ : Measure B} {η : ∀ x, E x}
    (h : IsRepOn L W μ η) (hW : W' ⊆ W) : IsRepOn L W' μ η :=
  ⟨fun K hK hKW ↦ h.finite K hK (hKW.trans hW), h.meas, h.norm,
    fun X hX ↦ h.rep X (hX.trans hW)⟩

omit [FiniteDimensional ℝ H] [T2Space B] [MeasurableSpace (TotalSpace F E)]
  [BorelSpace (TotalSpace F E)] in
/-- Every point has an open neighbourhood `U` on which `L` has a representation, with the
open-set formula, and on whose open subsets representations are unique. -/
private theorem exists_nhds_isRepOn [T2Space B] [MeasurableSpace (TotalSpace F E)]
    [BorelSpace (TotalSpace F E)] [FiniteDimensional ℝ H]
    (hL : ∀ K : Set B, IsCompact K → ∃ C : ℝ, ∀ X : compactlySupportedSections F E,
      tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ K → (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) → L X ≤ C)
    (x : B) :
    ∃ U : Set B, IsOpen U ∧ x ∈ U ∧
      (∃ (μ : Measure B) (η : ∀ x, E x), μ Uᶜ = 0 ∧ IsRepOn L U μ η ∧
        ∀ W, IsOpen W → W ⊆ U → μ W = supOn L W) ∧
      ∀ W, IsOpen W → W ⊆ U → ∀ (μ₁ μ₂ : Measure B) (η₁ η₂ : ∀ x, E x), IsRepOn L W μ₁ η₁ →
        IsRepOn L W μ₂ η₂ → μ₁.restrict W = μ₂.restrict W ∧ ∀ᵐ x ∂μ₁.restrict W, η₁ x = η₂ x := by
  borelize H F
  obtain ⟨e, he_lin, hxe, he⟩ :=
    (stdOrthonormalBasis ℝ F).exists_orthonormal_trivialization (E := E) x
  have := he_lin
  let φ := chartAt H x
  let U := φ.source ∩ e.baseSet
  have hU : IsOpen U := φ.open_source.inter e.open_baseSet
  refine ⟨U, hU, ⟨mem_chart_source H x, hxe⟩, ?_, fun W hW hWU μ₁ μ₂ η₁ η₂ h₁ h₂ ↦ ?_⟩
  · obtain ⟨Ω, ι, hι, hιU⟩ :=
      exists_isOpenEmbedding_range_eq_of_openPartialHomeomorph φ hU inter_subset_left
    obtain ⟨μ, η, hμc, hμK, hηm, hη, hrep, hsup⟩ := exists_local_apply_eq_integral_inner e he hι
      (hιU ▸ inter_subset_right) hL
    rw [hιU] at hμc hμK hrep hsup
    exact ⟨μ, η, hμc, ⟨hμK, hηm, hη, hrep⟩, hsup⟩
  · obtain ⟨Ω, ι, hι, hιW⟩ := exists_isOpenEmbedding_range_eq_of_openPartialHomeomorph φ hW
      (hWU.trans inter_subset_left)
    have hWe : range ι ⊆ e.baseSet := hιW ▸ hWU.trans inter_subset_right
    rw [← hιW] at h₁ h₂ ⊢
    exact restrict_eq_and_ae_eq_of_local_apply_eq_integral_inner e he hι hWe h₁.finite h₂.finite
      h₁.meas h₂.meas h₁.norm h₂.norm h₁.rep h₂.rep

omit [FiniteDimensional ℝ H] [T2Space B] [MeasurableSpace (TotalSpace F E)]
  [BorelSpace (TotalSpace F E)] in
/-- The local representations glue along a countable cover to a pair `(μ, η)` that represents `L`
on each set of the cover, with the open-set formula on its open subsets. -/
private theorem exists_glued [T2Space B] [MeasurableSpace (TotalSpace F E)]
    [BorelSpace (TotalSpace F E)] [FiniteDimensional ℝ H] [SecondCountableTopology B]
    [Nonempty B]
    (hL : ∀ K : Set B, IsCompact K → ∃ C : ℝ, ∀ X : compactlySupportedSections F E,
      tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ K → (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) → L X ≤ C) :
    ∃ (μ : Measure B) (η : ∀ x, E x) (V : ℕ → Set B), (∀ n, IsOpen (V n)) ∧ ⋃ n, V n = univ ∧
      (∀ n, IsRepOn L (V n) μ η) ∧ ∀ n W, IsOpen W → W ⊆ V n → μ W = supOn L W := by
  classical
  choose U hUo hxU hrep huniq using exists_nhds_isRepOn (H := H) hL
  choose μ η _ hrepμ hsup using hrep
  obtain ⟨s, hs⟩ := exists_seq_iUnion_eq_univ hUo hxU
  set V : ℕ → Set B := fun n ↦ U (s n)
  have hVo (n : ℕ) : IsOpen (V n) := hUo _
  have hVm (n : ℕ) : MeasurableSet (V n) := (hVo n).measurableSet
  have compat (m n : ℕ) := huniq (s m) _ ((hVo m).inter (hVo n)) inter_subset_left _ _ _ _
    ((hrepμ (s m)).mono inter_subset_left) ((hrepμ (s n)).mono inter_subset_right)
  have hcov (x : B) : ∃ n, x ∈ V n := mem_iUnion.1 (hs ▸ mem_univ x)
  set μ' : Measure B := Measure.sum fun n ↦ (μ (s n)).restrict (disjointed V n)
  set η' : ∀ x, E x := fun x ↦ η (s (Nat.find (hcov x))) x
  have hres (n : ℕ) : μ'.restrict (V n) = (μ (s n)).restrict (V n) :=
    restrict_sum_restrict_disjointed hVm hs (fun m n ↦ (compat m n).1) n
  have hae (n : ℕ) : ∀ᵐ x ∂μ'.restrict (V n), η' x = η (s n) x := by
    rw [hres]
    exact ae_restrict_find_eq hVm hs (fun m n ↦ (compat m n).1) (fun n ↦ η (s n))
      (fun m n ↦ (compat m n).2) hcov n
  have hηm : Measurable fun x ↦ TotalSpace.mk' F x (η' x) :=
    Measurable.find (f := fun n x ↦ TotalSpace.mk' F x (η (s n) x))
      (fun n ↦ (hrepμ (s n)).meas) hVm hcov
  refine ⟨μ', η', V, hVo, hs, fun n ↦ ⟨fun K hK hKV ↦ ?_, hηm, ?_, fun X hX ↦ ?_⟩,
    fun n W hW hWV ↦ ?_⟩
  · rw [← Measure.restrict_eq_self _ hKV, hres]
    exact ((Measure.restrict_apply_le _ _).trans_lt ((hrepμ (s n)).finite K hK hKV))
  · rw [← Measure.restrict_univ (μ := μ'), ← hs]
    refine (ae_restrict_iUnion_iff _ _).2 fun k ↦ ?_
    filter_upwards [hae k, by rw [hres]; exact ae_restrict_of_ae (hrepμ (s k)).norm] with x hx h1
    rw [hx, h1]
  · rw [(hrepμ (s n)).rep X hX, ← integral_restrict_of_tsupport_subset (ν := μ (s n)) hX,
      ← integral_restrict_of_tsupport_subset (ν := μ') hX, ← hres]
    exact integral_congr_ae ((hae n).mono fun x hx ↦ by simp only [hx])
  · rw [← Measure.restrict_eq_self _ hWV, hres, Measure.restrict_eq_self _ hWV]
    exact hsup (s n) W hW hWV

omit [FiniteDimensional ℝ H] [T2Space B] [ChartedSpace H B] in
/-- Against a measure finite on compact sets and a measurable section of norm one almost
everywhere, the fibre inner product with a compactly supported continuous section is integrable. -/
theorem integrable_inner_compactlySupportedSections [SecondCountableTopology B] {μ : Measure B}
    [IsFiniteMeasureOnCompacts μ] {η : ∀ x, E x}
    (hηm : Measurable fun x ↦ TotalSpace.mk' F x (η x)) (hη : ∀ᵐ x ∂μ, ‖η x‖ = 1)
    (X : compactlySupportedSections F E) :
    Integrable (fun x ↦ ⟪η x, (X : ∀ x, E x) x⟫) μ := by
  have hX := X.property
  refine Integrable.mono' (hX.1.norm_bundle_of_continuousFiberNorm.integrable_of_hasCompactSupport
    hX.2) (measurable_inner_section hηm hX.1.measurable).aestronglyMeasurable ?_
  filter_upwards [hη] with x hx
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (by rw [hx, one_mul])

omit [IsContinuousRiemannianBundle F E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ H]
  [ChartedSpace H B] [T2Space B] [BorelSpace B] [MeasurableSpace (TotalSpace F E)]
  [BorelSpace (TotalSpace F E)] in
/-- On a set of finite measure with the open-set formula, some section of norm at most one
supported there has `L X` within `δ` of the measure. -/
private theorem exists_le_apply_add {μ : Measure B} {W : Set B} (hW : μ W = supOn L W)
    (hfin : μ W < ∞) {δ : ℝ} (hδ : 0 < δ) :
    ∃ X : compactlySupportedSections F E, tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ W ∧
      (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) ∧ (μ W).toReal ≤ L X + δ := by
  by_cases h : (μ W).toReal ≤ δ
  · exact ⟨0, by simp, by simp, by simpa using h⟩
  · rw [not_le] at h
    have hlt : ENNReal.ofReal ((μ W).toReal - δ) < supOn L W := by
      rw [← hW]
      conv_rhs => rw [← ENNReal.ofReal_toReal hfin.ne]
      exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith, by linarith⟩
    simp only [supOn, lt_iSup_iff] at hlt
    obtain ⟨X, hXW, hX, hXL⟩ := hlt
    refine ⟨X, hXW, hX, ?_⟩
    have := (ENNReal.ofReal_lt_ofReal_iff'.1 hXL).1
    linarith

variable [SecondCountableTopology B] {μ : Measure B} {η : ∀ x, E x} {V : ℕ → Set B}

omit [FiniteDimensional ℝ H] [ChartedSpace H B] [IsContinuousRiemannianBundle F E]
  [FiniteDimensional ℝ F] [SecondCountableTopology B] [BorelSpace (TotalSpace F E)]
  [BorelSpace B] in
/-- A measure that is finite on the compact subsets of each set of an open cover is finite on
compact sets. -/
private theorem isFiniteMeasureOnCompacts_of_isRepOn (hVo : ∀ n, IsOpen (V n))
    (hVu : ⋃ n, V n = univ) (hrep : ∀ n, IsRepOn L (V n) μ η) : IsFiniteMeasureOnCompacts μ := by
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hVo (hVu ▸ subset_univ K)
  obtain ⟨K', hK'c, hK'V, rfl⟩ := hK.finite_compact_cover t V (fun i _ ↦ hVo i) ht
  exact (measure_biUnion_finset_le t K').trans_lt (ENNReal.sum_lt_top.2 fun i _ ↦
    (hrep i).finite _ (hK'c i) (hK'V i))

omit [FiniteDimensional ℝ H] [ChartedSpace H B] in
/-- A pair that represents `L` on each set of an open cover represents `L`: a partition of unity
subordinate to the cover splits each section into finitely many sections supported in the sets of
the cover. -/
private theorem apply_eq_integral_of_isRepOn [LocallyCompactSpace B] [IsFiniteMeasureOnCompacts μ]
    (hVo : ∀ n, IsOpen (V n)) (hVu : ⋃ n, V n = univ) (hrep : ∀ n, IsRepOn L (V n) μ η)
    (X : compactlySupportedSections F E) : L X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ := by
  classical
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hVo (hVu ▸ subset_rfl)
  let Y (i : ℕ) : compactlySupportedSections F E :=
    ⟨fun x ↦ ρ i x • (X : ∀ x, E x) x,
      smul_mem_compactlySupportedSections (ρ i).continuous X.property⟩
  set t := (ρ.locallyFinite.finite_nonempty_inter_compact X.property.2).toFinset
  have hXY : X = ∑ i ∈ t, Y i := by
    refine Subtype.ext (funext fun x ↦ ?_)
    simp only [Submodule.coe_sum, Finset.sum_apply, Y, ← Finset.sum_smul]
    by_cases hx : x ∈ tsupport fun x ↦ ‖(X : ∀ x, E x) x‖
    · rw [sum_partitionOfUnity_eq_one ρ X.property.2 hx, one_smul]
    · rw [eq_zero_of_notMem_tsupport_norm hx, smul_zero]
  calc L X = ∑ i ∈ t, L (Y i) := by rw [← map_sum, ← hXY]
    _ = ∑ i ∈ t, ∫ x, ⟪η x, (Y i : ∀ x, E x) x⟫ ∂μ := Finset.sum_congr rfl fun i _ ↦
      (hrep i).rep _ ((tsupport_norm_smul_subset_left _ _).trans (hρ i))
    _ = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ := by
      rw [← integral_finsetSum _ fun i _ ↦
        integrable_inner_compactlySupportedSections (hrep 0).meas (hrep 0).norm (Y i)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      conv_rhs => rw [hXY]
      simp only [Submodule.coe_sum, Finset.sum_apply, inner_sum]

omit [FiniteDimensional ℝ H] [ChartedSpace H B] [IsContinuousRiemannianBundle F E]
  [FiniteDimensional ℝ F] [SecondCountableTopology B] [MeasurableSpace (TotalSpace F E)]
  [BorelSpace (TotalSpace F E)] [T2Space B] [BorelSpace B] in
/-- A representing pair bounds `L` on the sections of norm at most one supported in `W` by
`μ W`. -/
private theorem supOn_le_of_apply_eq_integral (hη : ∀ᵐ x ∂μ, ‖η x‖ = 1)
    (hrep : ∀ X : compactlySupportedSections F E, L X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ)
    {W : Set B} (hW : MeasurableSet W) : supOn L W ≤ μ W := by
  refine iSup₂_le fun X hXW ↦ iSup_le fun hX ↦ ?_
  rw [hrep X, ← lintegral_indicator_one hW]
  refine (Real.ofReal_le_eNorm _).trans ((eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_mono_ae ?_))
  filter_upwards [hη] with x hx
  by_cases hxW : x ∈ W
  · rw [indicator_of_mem hxW, Pi.one_apply, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_one]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hx, one_mul]; exact hX x)
  · simp [eq_zero_of_notMem_tsupport_norm fun h ↦ hxW (hXW h)]

omit [FiniteDimensional ℝ H] [ChartedSpace H B] [T2Space B] in
/-- The loss in replacing the unit section `η` by a section `X` of norm at most one, weighted by a
cutoff `a ≤ 1` vanishing off `S`, is at most the loss `μ S - L X` on all of `S`. -/
private theorem integral_sub_apply_smul_le [IsFiniteMeasureOnCompacts μ]
    (hηm : Measurable fun x ↦ TotalSpace.mk' F x (η x)) (hη : ∀ᵐ x ∂μ, ‖η x‖ = 1)
    (hrep : ∀ X : compactlySupportedSections F E, L X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ)
    {S : Set B} (hSfin : μ S < ∞) {a : B → ℝ} (ha : Continuous a)
    (hac : HasCompactSupport a) (ha1 : ∀ x, a x ≤ 1)
    (haS : ∀ x ∉ S, a x = 0) (X : compactlySupportedSections F E)
    (hXS : tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ S) (hX : ∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) :
    ∫ x, a x ∂μ - L ⟨_, smul_mem_compactlySupportedSections ha X.property⟩ ≤ μ.real S - L X := by
  have hint := integrable_inner_compactlySupportedSections hηm hη
  have hZ := hint ⟨_, smul_mem_compactlySupportedSections ha X.property⟩
  simp only [inner_smul_right] at hZ
  have hint_a : Integrable a μ := ha.integrable_of_hasCompactSupport hac
  have hfin : IntegrableOn (fun _ ↦ (1 : ℝ)) S μ := integrableOn_const hSfin.ne
  rw [hrep, hrep X, ← integral_restrict_of_tsupport_subset hXS]
  simp only [inner_smul_right]
  rw [← integral_sub hint_a hZ, ← setIntegral_eq_integral_of_ae_compl_eq_zero (s := S)
    (ae_of_all _ fun x hx ↦ by rw [haS x hx, zero_mul, sub_zero]),
    show μ.real S = ∫ _ in S, (1 : ℝ) ∂μ by rw [setIntegral_const, smul_eq_mul, mul_one],
    ← integral_sub hfin (hint X).integrableOn]
  refine setIntegral_mono_ae_restrict (hint_a.sub hZ).integrableOn
    (hfin.sub (hint X).integrableOn) ?_
  filter_upwards [ae_restrict_of_ae hη] with x hx
  have hin : ⟪η x, (X : ∀ x, E x) x⟫ ≤ 1 :=
    (real_inner_le_norm _ _).trans (by rw [hx, one_mul]; exact hX x)
  nlinarith [ha1 x]

omit [FiniteDimensional ℝ H] [ChartedSpace H B] [MeasurableSpace (TotalSpace F E)]
  [BorelSpace (TotalSpace F E)] [IsContinuousRiemannianBundle F E] [FiniteDimensional ℝ F]
  [SecondCountableTopology B] [T2Space B] [MeasurableSpace B] [BorelSpace B] in
/-- A sum `∑ aᵢ • Xᵢ` of sections of norm at most one, with nonnegative weights of sum at most one,
has norm at most one, and is supported in the union of the supports of the `Xᵢ`. -/
private theorem norm_le_one_and_tsupport_subset_of_sum (t : Finset ℕ) {a : ℕ → B → ℝ}
    (ha : ∀ i, Continuous (a i)) (ha0 : ∀ i x, 0 ≤ a i x) (ha1 : ∀ x, ∑ i ∈ t, a i x ≤ 1)
    (X : ℕ → compactlySupportedSections F E) (hX : ∀ i x, ‖(X i : ∀ x, E x) x‖ ≤ 1) :
    let Y : compactlySupportedSections F E :=
      ∑ i ∈ t, ⟨_, smul_mem_compactlySupportedSections (ha i) (X i).property⟩
    (∀ x, ‖(Y : ∀ x, E x) x‖ ≤ 1) ∧
      tsupport (fun x ↦ ‖(Y : ∀ x, E x) x‖) ⊆ ⋃ i ∈ t, tsupport fun x ↦ ‖(X i : ∀ x, E x) x‖ := by
  intro Y
  have hYx (x : B) : (Y : ∀ x, E x) x = ∑ i ∈ t, a i x • (X i : ∀ x, E x) x := by
    simp only [Y, Submodule.coe_sum, Finset.sum_apply]
  refine ⟨fun x ↦ ?_, closure_minimal (fun x hx ↦ ?_)
    (isClosed_biUnion_finset fun i _ ↦ isClosed_tsupport _)⟩
  · rw [hYx]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans (ha1 x))
    rw [norm_smul, Real.norm_of_nonneg (ha0 i x)]
    exact mul_le_of_le_one_right (ha0 i x) (hX i x)
  · rw [mem_support, hYx, norm_ne_zero_iff] at hx
    obtain ⟨i, hi, hix⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    refine mem_iUnion₂.2 ⟨i, hi, subset_tsupport _ ?_⟩
    rw [mem_support, norm_ne_zero_iff]
    exact right_ne_zero_of_smul hix

omit [MeasurableSpace (TotalSpace F E)] [BorelSpace (TotalSpace F E)] [FiniteDimensional ℝ H]
  [ChartedSpace H B] [IsContinuousRiemannianBundle F E] [FiniteDimensional ℝ F] [T2Space B]
  [SecondCountableTopology B] in
/-- A function `χ` with values in `[0, 1]` that is one on `K` has integral at least `μ K`. -/
private theorem toReal_measure_le_integral [IsFiniteMeasureOnCompacts μ] [T2Space B] {K : Set B}
    (hK : IsCompact K) {χ : B → ℝ} (hχ : Integrable χ μ) (hχK : EqOn χ 1 K)
    (hχ0 : ∀ x, 0 ≤ χ x) : (μ K).toReal ≤ ∫ x, χ x ∂μ := by
  rw [← measureReal_def, ← integral_indicator_one hK.measurableSet]
  refine integral_mono ((integrable_indicator_iff hK.measurableSet).2
    (integrableOn_const hK.measure_lt_top.ne)) hχ fun x ↦ ?_
  by_cases hx : x ∈ K
  · simp [indicator_of_mem hx, hχK hx]
  · simp [indicator_of_notMem hx, hχ0 x]

omit [MeasurableSpace (TotalSpace F E)] [BorelSpace (TotalSpace F E)] [FiniteDimensional ℝ H]
  [ChartedSpace H B] [IsContinuousRiemannianBundle F E] [FiniteDimensional ℝ F] [BorelSpace B]
  [SecondCountableTopology B] [MeasurableSpace B] in
/-- A cutoff of a compact set `K` inside an open set `W`: a continuous `χ` with values in
`[0, 1]`, equal to one on `K`, supported in a compact `C`, with an open `W'` between `C` and `W`
of compact closure. -/
private theorem exists_cutoff [LocallyCompactSpace B] {W K : Set B} (hW : IsOpen W)
    (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ (C W' : Set B) (χ : C(B, ℝ)), IsCompact C ∧ IsOpen W' ∧ C ⊆ W' ∧
      IsCompact (closure W') ∧ closure W' ⊆ W ∧ EqOn χ 1 K ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ C := by
  obtain ⟨V₁, hV₁o, hKV₁, hV₁W, hV₁c⟩ := exists_open_between_and_isCompact_closure hK hW hKW
  obtain ⟨W', hW'o, hV₁W', hW'W, hW'c⟩ := exists_open_between_and_isCompact_closure hV₁c hW hV₁W
  obtain ⟨χ, hχK, hχV, hχc, hχ01⟩ := exists_continuous_one_zero_of_isCompact hK
    hV₁o.isClosed_compl (disjoint_compl_right_iff_subset.2 hKV₁)
  exact ⟨closure V₁, W', χ, hV₁c, hW'o, hV₁W', hW'c, hW'W, hχK, hχ01, hχc,
    closure_mono fun x hx ↦ by_contra fun h ↦ hx (hχV h)⟩

omit [FiniteDimensional ℝ H] [ChartedSpace H B] in
/-- The open-set formula, inequality `μ K ≤ sup`: a cutoff `χ` of `K` is split by a partition of
unity into finitely many pieces supported in sets of the cover, on each of which a nearly optimal
section exists by the local formula. -/
private theorem measure_le_supOn [LocallyCompactSpace B] [IsFiniteMeasureOnCompacts μ]
    (hVo : ∀ n, IsOpen (V n)) (hVu : ⋃ n, V n = univ) (hrep : ∀ n, IsRepOn L (V n) μ η)
    (hsup : ∀ n W, IsOpen W → W ⊆ V n → μ W = supOn L W)
    (hrepX : ∀ X : compactlySupportedSections F E, L X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ)
    {W K : Set B} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) : μ K ≤ supOn L W := by
  classical
  obtain ⟨C, W', χ, hCc, hW'o, hCW', hW'c, hW'W, hχK, hχ01, hχc, hχC⟩ := exists_cutoff hW hK hKW
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hVo (hVu ▸ subset_rfl)
  set t := (ρ.locallyFinite.finite_nonempty_inter_compact hCc).toFinset
  have hSfin (i : ℕ) : μ (W' ∩ V i) < ∞ :=
    (measure_mono (inter_subset_left.trans subset_closure)).trans_lt hW'c.measure_lt_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set δ : ℝ := ε / (t.card + 1)
  choose X hXS hX1 hXL using fun i ↦ exists_le_apply_add (hsup i (W' ∩ V i)
    (hW'o.inter (hVo i)) inter_subset_right) (hSfin i) (δ := δ) (by positivity)
  set a : ℕ → B → ℝ := fun i x ↦ χ x * ρ i x
  have ha (i : ℕ) : Continuous (a i) := χ.continuous.mul (ρ i).continuous
  have ha0 (i : ℕ) (x : B) : 0 ≤ a i x := mul_nonneg (hχ01 x).1 (ρ.nonneg i x)
  have ha1 (i : ℕ) (x : B) : a i x ≤ 1 := by
    nlinarith [(hχ01 x).1, (hχ01 x).2, ρ.nonneg i x, ρ.le_one i x]
  have hsa (x : B) : ∑ i ∈ t, a i x = χ x := by
    simp only [a, ← Finset.mul_sum]
    by_cases hx : x ∈ C
    · rw [sum_partitionOfUnity_eq_one ρ hCc hx, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχC h), zero_mul]
  have haS (i : ℕ) (x : B) (hx : x ∉ W' ∩ V i) : a i x = 0 := by
    by_contra h
    have hx' := subset_tsupport _ (show x ∈ support (a i) from h)
    exact hx ⟨hCW' (hχC (tsupport_mul_subset_left hx')), hρ i (tsupport_mul_subset_right hx')⟩
  obtain ⟨hY1, hYW⟩ := norm_le_one_and_tsupport_subset_of_sum t ha ha0
    (fun x ↦ (hsa x).trans_le (hχ01 x).2) X hX1
  set Y : compactlySupportedSections F E :=
    ∑ i ∈ t, ⟨_, smul_mem_compactlySupportedSections (ha i) (X i).property⟩
  have hLY : (μ K).toReal - ε ≤ L Y := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ t) ↦ (integral_sub_apply_smul_le (hrep 0).meas
      (hrep 0).norm hrepX (hSfin i) (ha i) hχc.mul_right (ha1 i) (haS i) (X i) (hXS i)
      (hX1 i)).trans (by rw [measureReal_def]; linarith [hXL i] :
        μ.real (W' ∩ V i) - L (X i) ≤ δ)
    rw [Finset.sum_sub_distrib, ← integral_finsetSum _ fun i _ ↦
      (ha i).integrable_of_hasCompactSupport hχc.mul_right, Finset.sum_const, nsmul_eq_mul,
      ← map_sum] at hsum
    simp only [hsa] at hsum
    have hcard : (t.card : ℝ) * δ ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [NNReal.coe_nonneg ε]
    linarith [toReal_measure_le_integral (μ := μ) hK
      (χ.continuous.integrable_of_hasCompactSupport hχc) hχK fun x ↦ (hχ01 x).1]
  calc μ K = ENNReal.ofReal (μ K).toReal := (ENNReal.ofReal_toReal hK.measure_lt_top.ne).symm
    _ ≤ ENNReal.ofReal (L Y) + ε := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
    _ ≤ supOn L W + ε := by
      gcongr
      exact le_iSup₂_of_le Y (hYW.trans (iUnion₂_subset fun i _ ↦ (hXS i).trans
        (inter_subset_left.trans (subset_closure.trans hW'W)))) (le_iSup_of_le hY1 le_rfl)

include H in
/-- **The Riesz representation theorem for sections of a Riemannian vector bundle.** Let `E` be a
continuous Riemannian vector bundle of finite rank over a Hausdorff, second-countable manifold `B`
modelled on a finite-dimensional space. A linear functional `L` on the compactly supported
continuous sections of `E` that is bounded above on the sections of norm at most one supported in
each compact set is integration against a measure `μ`, finite on compact sets, with a measurable
section `η` of norm one `μ`-almost everywhere: `L X = ∫ ⟪η x, X x⟫ dμ(x)`. On each open set `W`,
`μ W` is the supremum of `L X` over the sections `X` of norm at most one supported in `W`. -/
theorem exists_apply_eq_integral_inner_section
    (hL : ∀ K : Set B, IsCompact K → ∃ C : ℝ, ∀ X : compactlySupportedSections F E,
      tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ K → (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) → L X ≤ C) :
    ∃ (μ : Measure B) (η : ∀ x, E x), IsFiniteMeasureOnCompacts μ ∧
      (Measurable fun x ↦ TotalSpace.mk' F x (η x)) ∧ (∀ᵐ x ∂μ, ‖η x‖ = 1) ∧
      (∀ X : compactlySupportedSections F E, L X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ) ∧
      ∀ W : Set B, IsOpen W → μ W =
        ⨆ (X : compactlySupportedSections F E) (_ : tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ W)
          (_ : ∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1), ENNReal.ofReal (L X) := by
  rcases isEmpty_or_nonempty B with hB | hB
  · have hX (X : compactlySupportedSections F E) : X = 0 :=
      Subtype.ext (funext fun x ↦ isEmptyElim x)
    refine ⟨0, fun _ ↦ 0, inferInstance, Subsingleton.measurable, by simp, fun X ↦ ?_,
      fun W _ ↦ ?_⟩
    · simp [hX X]
    · simp [hX]
  have : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace H B
  obtain ⟨μ, η, V, hVo, hVu, hrep, hsup⟩ := exists_glued (H := H) hL
  have := isFiniteMeasureOnCompacts_of_isRepOn hVo hVu hrep
  have hrepX := apply_eq_integral_of_isRepOn hVo hVu hrep
  refine ⟨μ, η, this, (hrep 0).meas, (hrep 0).norm, hrepX, fun W hW ↦ le_antisymm ?_
    (supOn_le_of_apply_eq_integral (hrep 0).norm hrepX hW.measurableSet)⟩
  rw [hW.measure_eq_iSup_isCompact μ]
  exact iSup₂_le fun K hKW ↦ iSup_le fun hK ↦ measure_le_supOn hVo hVu hrep hsup hrepX hW hK hKW

omit [FiniteDimensional ℝ H] [ChartedSpace H B] [MeasurableSpace (TotalSpace F E)]
  [BorelSpace (TotalSpace F E)] [IsContinuousRiemannianBundle F E] [FiniteDimensional ℝ F]
  [SecondCountableTopology B] in
/-- A functional represented by a measure finite on compact sets and a section of norm one almost
everywhere is bounded on the sections of norm at most one supported in each compact set. -/
theorem exists_le_of_apply_eq_integral_inner_section {μ : Measure B} [IsFiniteMeasureOnCompacts μ]
    {η : ∀ x, E x} (hη : ∀ᵐ x ∂μ, ‖η x‖ = 1)
    (h : ∀ X : compactlySupportedSections F E, L X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ)
    (K : Set B) (hK : IsCompact K) :
    ∃ C : ℝ, ∀ X : compactlySupportedSections F E,
      tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ K → (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) → L X ≤ C := by
  refine ⟨∫ x, K.indicator (1 : B → ℝ) x ∂μ, fun X hXK hX ↦ ?_⟩
  rw [h X]
  refine (le_abs_self _).trans (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le
    ((integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)) ?_)
  filter_upwards [hη] with x hx
  by_cases hxK : x ∈ K
  · rw [indicator_of_mem hxK, Pi.one_apply, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hx, one_mul]; exact hX x)
  · rw [indicator_of_notMem hxK, eq_zero_of_notMem_tsupport_norm fun h ↦ hxK (hXK h),
      inner_zero_right, norm_zero]

include H in
/-- **Uniqueness in the Riesz representation theorem for sections.** Two measures finite on
compact sets, with measurable sections of norm one almost everywhere, that represent the same
functional on the compactly supported continuous sections are equal, and the sections agree almost
everywhere. -/
theorem measure_eq_and_ae_eq_of_apply_eq_integral_inner_section {μ₁ μ₂ : Measure B}
    [IsFiniteMeasureOnCompacts μ₁] [IsFiniteMeasureOnCompacts μ₂] {η₁ η₂ : ∀ x, E x}
    (hη₁m : Measurable fun x ↦ TotalSpace.mk' F x (η₁ x))
    (hη₂m : Measurable fun x ↦ TotalSpace.mk' F x (η₂ x))
    (hη₁ : ∀ᵐ x ∂μ₁, ‖η₁ x‖ = 1) (hη₂ : ∀ᵐ x ∂μ₂, ‖η₂ x‖ = 1)
    (h₁ : ∀ X : compactlySupportedSections F E, L X = ∫ x, ⟪η₁ x, (X : ∀ x, E x) x⟫ ∂μ₁)
    (h₂ : ∀ X : compactlySupportedSections F E, L X = ∫ x, ⟪η₂ x, (X : ∀ x, E x) x⟫ ∂μ₂) :
    μ₁ = μ₂ ∧ ∀ᵐ x ∂μ₁, η₁ x = η₂ x := by
  classical
  rcases isEmpty_or_nonempty B with hB | hB
  · exact ⟨Subsingleton.elim _ _, ae_of_all _ fun x ↦ isEmptyElim x⟩
  have hL := exists_le_of_apply_eq_integral_inner_section hη₁ h₁
  choose U hUo hxU _ huniq using exists_nhds_isRepOn (H := H) hL
  obtain ⟨s, hs⟩ := exists_seq_iUnion_eq_univ hUo hxU
  have hrepOn {μ : Measure B} [IsFiniteMeasureOnCompacts μ] {η : ∀ x, E x}
      (hηm : Measurable fun x ↦ TotalSpace.mk' F x (η x)) (hη : ∀ᵐ x ∂μ, ‖η x‖ = 1)
      (h : ∀ X : compactlySupportedSections F E, L X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ)
      (W : Set B) : IsRepOn L W μ η :=
    ⟨fun K hK _ ↦ hK.measure_lt_top, hηm, hη, fun X _ ↦ h X⟩
  have key (n : ℕ) := huniq (s n) _ (hUo _) subset_rfl μ₁ μ₂ η₁ η₂
    (hrepOn hη₁m hη₁ h₁ _) (hrepOn hη₂m hη₂ h₂ _)
  refine ⟨(Measure.ext_iff_of_iUnion_eq_univ hs).2 fun n ↦ (key n).1, ?_⟩
  rw [← Measure.restrict_univ (μ := μ₁), ← hs]
  exact (ae_restrict_iUnion_iff _ _).2 fun n ↦ (key n).2

end Global

end TauCeti
