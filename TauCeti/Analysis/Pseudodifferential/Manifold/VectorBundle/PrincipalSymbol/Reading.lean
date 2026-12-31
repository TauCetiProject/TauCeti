/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
public import TauCeti.Topology.VectorBundle.Trivialization
public import Mathlib.Analysis.Distribution.TestFunction
import TauCeti.Topology.VectorBundle.FrameReading

/-!
# Readings of families of linear maps of fibres in a chart and frames

Let `M` be a manifold modelled on `ℝⁿ` and `E`, `F` complex vector bundles over `M` with model
fibres `V` and `W`. A family `s(x, ξ) : E_x → F_x` of linear maps indexed by covectors `ξ ∈ T*ₓM`,
such as the principal symbol of a pseudodifferential operator `Γ(E) → Γ(F)`, is read in a chart `c`
and trivializations `t`, `t'` of `E`, `F` as the function
`(y, u) ↦ t'_{c⁻¹ y} ∘ s(c⁻¹ y, ⟪u, ·⟫ ∘ dc) ∘ t⁻¹_{c⁻¹ y}` of a position `y` and a frequency `u`
in `ℝⁿ`, with values in the linear maps `V → W`
(`Bundle.Trivialization.chartFrameReading`). It is built from the readings
`Bundle.Trivialization.frameReading` of linear maps of fibres in frames.

## Main definitions

* `Bundle.Trivialization.chartFrameReading`: the reading of a family of linear maps of fibres
  indexed by covectors in a chart and frames.
* `Bundle.Trivialization.chartFrameDomain`: the positions over the base sets of two trivializations
  and the nonzero frequencies, in a chart, where readings are meaningful.

## Main results

* `Bundle.Trivialization.chartFrameReading_add`, `Bundle.Trivialization.chartFrameReading_neg`,
  `Bundle.Trivialization.chartFrameReading_sub`,
  `Bundle.Trivialization.chartFrameReading_const_smul`,
  `Bundle.Trivialization.chartFrameReading_comp`: readings are linear in the family and turn
  compositions into compositions.
* `Bundle.Trivialization.chartFrameReading_smul`: the readings of a positively homogeneous family
  are positively homogeneous in the frequency.
* `Bundle.Trivialization.chartFrameReading_eq_of_forall_ne_zero`: families that agree at nonzero
  covectors have the same readings at nonzero frequencies.
-/

public section

noncomputable section

open Bundle TauCeti
open scoped Manifold Distributions

/-! ### The domain of the readings -/

namespace Bundle.Trivialization

section Domain

variable {n : ℕ} {M V W : Type*} [TopologicalSpace M] [TopologicalSpace V] [TopologicalSpace W]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] {F : M → Type*}
  [TopologicalSpace (TotalSpace W F)]

/-- The domain of the readings in a chart `c` of `M` and trivializations `t`, `t'` of `E`, `F`: the
pairs `(y, u)` of a position `y` in the target of `c` with `c⁻¹ y` in the base sets of `t` and `t'`,
and a frequency `u ≠ 0`. -/
def chartFrameDomain (t : Trivialization V (π V E)) (t' : Trivialization W (π W F))
    (c : OpenPartialHomeomorph M (CoordinateSpace n)) :
    Set (CoordinateSpace n × CoordinateSpace n) :=
  (c.target ∩ c.symm ⁻¹' (t.baseSet ∩ t'.baseSet)) ×ˢ {u | u ≠ 0}

variable {t : Trivialization V (π V E)} {t' : Trivialization W (π W F)}
  {c : OpenPartialHomeomorph M (CoordinateSpace n)}

@[simp]
theorem mem_chartFrameDomain {z : CoordinateSpace n × CoordinateSpace n} :
    z ∈ t.chartFrameDomain t' c ↔
      (z.1 ∈ c.target ∧ c.symm z.1 ∈ t.baseSet ∧ c.symm z.1 ∈ t'.baseSet) ∧ z.2 ≠ 0 :=
  Iff.rfl

variable (t t' c) in
theorem isOpen_chartFrameDomain : IsOpen (t.chartFrameDomain t' c) :=
  (c.isOpen_inter_preimage_symm (t.open_baseSet.inter t'.open_baseSet)).prod isOpen_ne

/-- The positions over the support of a chart cutoff `θ` and the unit frequencies lie in the domain
of the readings when the image of the support lies in the base sets. -/
theorem tsupport_prod_sphere_subset_chartFrameDomain {θ : 𝓓(⟨c.target, c.open_target⟩, ℝ)}
    (hθ : c.symm '' tsupport θ ⊆ t.baseSet ∩ t'.baseSet) :
    tsupport θ ×ˢ Metric.sphere (0 : CoordinateSpace n) 1 ⊆ t.chartFrameDomain t' c :=
  fun z hz ↦ ⟨⟨θ.tsupport_subset hz.1, hθ (Set.mem_image_of_mem _ hz.1)⟩,
    ne_zero_of_mem_unit_sphere ⟨z.2, hz.2⟩⟩

end Domain

end Bundle.Trivialization

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  {m : ℝ}

namespace Bundle.Trivialization

variable (t : Trivialization V (π V E)) [t.IsLinear ℂ] (t' : Trivialization W (π W F))
  [t'.IsLinear ℂ]

/-- The reading of a family `s(x, ξ) : E_x → F_x` of linear maps indexed by covectors in a chart `c`
and the frames of `t`, `t'`, as a function of a position `y` and a frequency `u` in `ℝⁿ`: the
reading of `s` at the point `c⁻¹ y` and the covector `⟪u, ·⟫ ∘ dc`. -/
def chartFrameReading (c : OpenPartialHomeomorph M (CoordinateSpace n))
    (s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (z : CoordinateSpace n × CoordinateSpace n) : V →L[ℂ] W :=
  t.frameReading ℂ t' (c.symm z.1)
    (s (c.symm z.1) ((innerSL ℝ z.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c (c.symm z.1))))

variable {c : OpenPartialHomeomorph M (CoordinateSpace n)}

/-- The chart reading at `(y, u)` is the reading of `s` at the point `c⁻¹ y` and the covector
`⟪u, ·⟫ ∘ dc`. -/
theorem chartFrameReading_apply
    (s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (z : CoordinateSpace n × CoordinateSpace n) :
    t.chartFrameReading t' c s z = t.frameReading ℂ t' (c.symm z.1)
      (s (c.symm z.1) ((innerSL ℝ z.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c (c.symm z.1)))) :=
  (rfl)

/-- At a point of the chart source, the chart reading is the reading of `s` at that point. -/
theorem chartFrameReading_of_mem
    (s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x) {x : M}
    (hx : x ∈ c.source) (η : CoordinateSpace n) :
    t.chartFrameReading t' c s (c x, η) = t.frameReading ℂ t' x
      (s x ((innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x))) :=
  congrArg (fun x' ↦ t.frameReading ℂ t' x'
    (s x' ((innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x')))) (c.left_inv hx)

/-- The chart reading of a positively homogeneous family of degree `m` is positively homogeneous of
degree `m` in the frequency. -/
theorem chartFrameReading_smul
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : ∀ x ξ (r : ℝ), 0 < r → s x (r • ξ) = ((r ^ m : ℝ) : ℂ) • s x ξ)
    (y u : CoordinateSpace n) {r : ℝ} (hr : 0 < r) :
    t.chartFrameReading t' c s (y, r • u) =
      ((r ^ m : ℝ) : ℂ) • t.chartFrameReading t' c s (y, u) := by
  rw [chartFrameReading_apply, chartFrameReading_apply, map_smul, ContinuousLinearMap.smul_comp,
    hs _ _ _ hr, map_smul]

/-- Families that agree at nonzero covectors have the same readings at nonzero frequencies over the
chart target. -/
theorem chartFrameReading_eq_of_forall_ne_zero
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M)
    {s s' : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hss' : ∀ x ξ, ξ ≠ 0 → s x ξ = s' x ξ) {y : CoordinateSpace n} (hy : y ∈ c.target)
    {u : CoordinateSpace n} (hu : u ≠ 0) :
    t.chartFrameReading t' c s (y, u) = t.chartFrameReading t' c s' (y, u) := by
  rw [chartFrameReading_apply, chartFrameReading_apply, hss']
  rwa [Ne, innerSL_comp_mvfderiv_eq_zero_iff hc (c.map_target hy)]

variable (c) in
/-- The chart reading of the zero family is zero. -/
@[simp]
theorem chartFrameReading_zero (z : CoordinateSpace n × CoordinateSpace n) :
    t.chartFrameReading t' c
      (0 : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x) z = 0 := by
  rw [chartFrameReading_apply]
  exact map_zero (t.frameReading ℂ t' _)

variable (c) in
/-- The chart reading of a sum of families is the sum of the chart readings. -/
@[simp]
theorem chartFrameReading_add
    (s s' : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (z : CoordinateSpace n × CoordinateSpace n) :
    t.chartFrameReading t' c (s + s') z =
      t.chartFrameReading t' c s z + t.chartFrameReading t' c s' z := by
  simp only [chartFrameReading_apply]
  exact map_add (t.frameReading ℂ t' _) _ _

variable (c) in
/-- The chart reading of the negative of a family is the negative of the chart reading. -/
@[simp]
theorem chartFrameReading_neg
    (s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (z : CoordinateSpace n × CoordinateSpace n) :
    t.chartFrameReading t' c (-s) z = -t.chartFrameReading t' c s z := by
  simp only [chartFrameReading_apply]
  exact map_neg (t.frameReading ℂ t' _) _

variable (c) in
/-- The chart reading of a difference of families is the difference of the chart readings. -/
@[simp]
theorem chartFrameReading_sub
    (s s' : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (z : CoordinateSpace n × CoordinateSpace n) :
    t.chartFrameReading t' c (s - s') z =
      t.chartFrameReading t' c s z - t.chartFrameReading t' c s' z := by
  simp only [chartFrameReading_apply]
  exact map_sub (t.frameReading ℂ t' _) _ _

variable (c) in
/-- The chart reading of a complex multiple of a family is the multiple of the chart reading. -/
@[simp]
theorem chartFrameReading_const_smul (a : ℂ)
    (s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (z : CoordinateSpace n × CoordinateSpace n) :
    t.chartFrameReading t' c (a • s) z = a • t.chartFrameReading t' c s z := by
  simp only [chartFrameReading_apply]
  exact map_smul (t.frameReading ℂ t' _) _ _

/-- Over the base set of the trivialization of the middle bundle, the chart reading of a composition
of families of linear maps is the composition of the chart readings. -/
theorem chartFrameReading_comp [FiniteDimensional ℂ W]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
    [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G]
    (t'' : Trivialization U (π U G)) [t''.IsLinear ℂ]
    (s' : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → F x →ₗ[ℂ] G x)
    (s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    {z : CoordinateSpace n × CoordinateSpace n} (hz : c.symm z.1 ∈ t'.baseSet) :
    t.chartFrameReading t'' c (fun x ξ ↦ s' x ξ ∘ₗ s x ξ) z =
      t'.chartFrameReading t'' c s' z ∘L t.chartFrameReading t' c s z := by
  simp only [chartFrameReading_apply]
  exact t.frameReading_comp ℂ t' t'' hz _ _

end Bundle.Trivialization
