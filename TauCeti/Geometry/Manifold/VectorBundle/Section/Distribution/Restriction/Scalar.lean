/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.SubtypeVal
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ChartFamily
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Restriction

/-!
# Scalar tests and preferred charts of an open subset

Let `U` be an open subset of a manifold `M` modelled on a finite-dimensional real inner product
space. This file compares the preferred charts and the scalar test densities of `U` with those of
`M`, as needed to read the restriction of a scalar distribution to `U` in charts.

If `M` has no boundary, the preferred chart `c_α` of `U` at a point `α` is the restriction to `U` of
the preferred chart of `M` at `α` (`TauCeti.BundleDistribution.scalarDensityChart_opens`). The
tests of the trivial line bundle over `U`, with values in the densities, extend by zero to tests on
`M` (`TauCeti.BundleDistribution.scalarTestExtensionCLM`). Since the preferred frames of the two
density lines agree, the test density `φ |dc_α|` on `U` of a test function `φ` on the target of the
chart of `U` extends to the test density `φ |dc_α|` on `M`
(`TauCeti.BundleDistribution.scalarTestExtensionCLM_chartDensityCLM`).

## Main declarations

* `TauCeti.BundleDistribution.scalarDensityChart_opens`: the preferred charts of an open subset.
* `TauCeti.BundleDistribution.scalarTestExtensionCLM`: extension by zero of the tests of the trivial
  line bundle over `U`, with values in the densities.
* `TauCeti.BundleDistribution.scalarTestExtensionCLM_chartDensityCLM`: extension by zero of the test
  densities of the preferred charts.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions on manifolds and their restrictions).
-/

public section

noncomputable section

open Bundle Set Function TopologicalSpace Distribution ContinuousLinearMap
open scoped Manifold ContDiff Distributions Topology

namespace TauCeti.BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {U : Opens M}

/-! ### The preferred charts of an open subset -/

section Chart

variable [I.Boundaryless]

/-- The preferred chart of an open subset `U` at `α` is the restriction to `U` of the preferred
chart of `M` at `α`. -/
theorem scalarDensityChart_opens (α : U) :
    scalarDensityChart I α = (scalarDensityChart I (α : M)).subtypeRestr ⟨α⟩ := by
  refine OpenPartialHomeomorph.ext _ _ (fun x ↦ ?_) (fun z ↦ ?_) ?_
  · rw [OpenPartialHomeomorph.subtypeRestr_coe]
    simp [extChartAt, Opens.chartAt_eq, Set.domRestrict_apply]
  · rw [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.coe_trans_symm]
    simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]
  · rw [OpenPartialHomeomorph.subtypeRestr_source, baseSetChart_source, baseSetChart_source,
      baseSet_trivializationAt_dualDensity, baseSet_trivializationAt_dualDensity]
    simp [Opens.chartAt_eq]

/-- The domain of the preferred chart of `U` at `α` is the part in `U` of that of `M`. -/
theorem mem_scalarDensityChart_opens_source {α x : U} :
    x ∈ (scalarDensityChart I α).source ↔ (x : M) ∈ (scalarDensityChart I (α : M)).source := by
  rw [scalarDensityChart_opens, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage]

/-- The preferred charts of `U` and of `M` at `α` have the same values on `U`. -/
theorem scalarDensityChart_opens_apply (α x : U) :
    scalarDensityChart I α x = scalarDensityChart I (α : M) (x : M) := by
  rw [scalarDensityChart_opens, OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply]

/-- The target of the preferred chart of `U` at `α` lies in that of the chart of `M`. -/
theorem scalarDensityChart_opens_target_le (α : U) :
    (⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩ : Opens E) ≤
      ⟨(scalarDensityChart I (α : M)).target, (scalarDensityChart I (α : M)).open_target⟩ := by
  rw [scalarDensityChart_opens]
  exact (scalarDensityChart I (α : M)).subtypeRestr_target_subset ⟨α⟩

/-- On the target of the preferred chart of `U` at `α`, its inverse is that of the chart of `M`. -/
theorem scalarDensityChart_opens_symm_apply {α : U} {z : E}
    (hz : z ∈ (scalarDensityChart I α).target) :
    (((scalarDensityChart I α).symm z : U) : M) = (scalarDensityChart I (α : M)).symm z := by
  rw [scalarDensityChart_opens] at hz ⊢
  exact (scalarDensityChart I (α : M)).subtypeRestr_symm_apply ⟨α⟩ hz

/-- A point of the domain of the preferred chart of `M` at `α`, which that chart sends into the
target of the preferred chart of `U`, lies in `U`. -/
theorem mem_of_scalarDensityChart_mem_opens_target {α : U} {x : M}
    (hx : x ∈ (scalarDensityChart I (α : M)).source)
    (h : scalarDensityChart I (α : M) x ∈ (scalarDensityChart I α).target) : x ∈ U := by
  rw [← (scalarDensityChart I (α : M)).left_inv hx, ← scalarDensityChart_opens_symm_apply h]
  exact Subtype.property _

end Chart

/-! ### Extension of scalar tests by zero -/

section Ext

variable [T2Space M]

variable (I U) in
/-- **Extension of scalar tests by zero.** The tests of the trivial line bundle over an open subset
`U`, with values in the densities of `U`, extended by zero to tests on `M`. This is
`TauCeti.BundleDistribution.testExtensionCLM` for the trivial line bundle over `M`, whose pullback
to `U` is identified with the trivial line bundle over `U`. -/
def scalarTestExtensionCLM :
    DualDensityTest I U ℝ (Trivial U ℝ) →L[ℝ] DualDensityTest I M ℝ (Trivial M ℝ) :=
  testExtensionCLM (I := I) (F := ℝ) (V := Trivial M ℝ) ∘L
    BundleTest.precompCLM (V := (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ (Trivial M ℝ))
      (W := Trivial U ℝ) (Pullback.contMDiff_dual_comp
        (ContMDiffMap.subtypeVal (n := ∞) (I := I) U)
        (contMDiff_id_endomorphism (V := Trivial M ℝ)))

/-- On the open subset, extension by zero keeps the values of a test. -/
@[simp]
theorem scalarTestExtensionCLM_apply_of_mem (φ : DualDensityTest I U ℝ (Trivial U ℝ)) (x : U) :
    scalarTestExtensionCLM I U φ (x : M) = φ x := by
  rw [scalarTestExtensionCLM, ContinuousLinearMap.comp_apply]
  refine (testExtensionCLM_apply_of_mem (I := I) (F := ℝ) (V := Trivial M ℝ) _ x).trans
    ((DensityBundle.openHomEquiv_apply (V := Trivial M ℝ) x _).trans ?_)
  exact (BundleTest.precompCLM_apply _ φ x).trans (ContinuousLinearMap.comp_id _)

/-- Outside the open subset, the extension by zero of a test vanishes. -/
@[simp]
theorem scalarTestExtensionCLM_apply_of_notMem (φ : DualDensityTest I U ℝ (Trivial U ℝ)) {x : M}
    (hx : x ∉ U) : scalarTestExtensionCLM I U φ x = 0 := by
  rw [scalarTestExtensionCLM, ContinuousLinearMap.comp_apply]
  exact testExtensionCLM_apply_of_notMem (I := I) (F := ℝ) (V := Trivial M ℝ) _ hx

omit [T2Space M] in
/-- Over the chart domain at `α`, the preferred frames at `α` of the scalar dual densities of `U`
and of `M` give the same coordinates. -/
-- The functional `ℓ` on the fibre at `x` over `U` is used directly as one on the fibre over `M`:
-- `Trivial U ℝ x` and `Trivial M ℝ x` are both `ℝ`, and the density lines of `U` and of `M` at `x`
-- agree by definition, their tangent spaces both being `E`. The statement does not go through
-- `DensityBundle.openHomEquiv`, whose value at `ℓ` is `ℓ` (`DensityBundle.openHomEquiv_apply`),
-- because `scalarTestExtensionCLM_apply_of_mem` identifies the fibres in the same way and
-- `scalarTestExtensionCLM_chartDensityCLM` rewrites with this form.
private theorem trivializationAt_scalarDualDensity_eq (α x : U)
    (hx : (x : M) ∈ (chartAt H (α : M)).source) (ℓ : Trivial U ℝ x →L[ℝ] DensityBundle I U x) :
    (trivializationAt (ℝ →L[ℝ] ℝ) (fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) (α : M)
        ⟨(x : M), ℓ⟩).2 =
      (trivializationAt (ℝ →L[ℝ] ℝ) (fun x : U ↦ Trivial U ℝ x →L[ℝ] DensityBundle I U x) α
        ⟨x, ℓ⟩).2 := by
  -- `ℓ'` is `ℓ`, read on the fibre at `x` of the pullback to `U` of `Trivial M ℝ`, which is the
  -- fibre `ℝ` of `Trivial U ℝ` by definition; `openHomEquiv` is stated for that pullback.
  let ℓ' : DensityBundle.openHomBundle (I := I) (V := Trivial M ℝ) x := ℓ
  have h := DensityBundle.openHomEquiv_trivializationAt_eq (I := I) (F := ℝ) (V := Trivial M ℝ) α
    hx (mem_univ _) ℓ'
  rw [DensityBundle.openHomEquiv_apply] at h
  refine h.trans ?_
  rw [hom_trivializationAt_apply, hom_trivializationAt_apply]
  ext
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  -- The frames of the two trivial line bundles agree, both being the constant function `1`.
  refine congrArg (fun v ↦ (trivializationAt ℝ (DensityBundle I U) α).continuousLinearMapAt ℝ x
    (ℓ v)) ?_
  have hM : (trivializationAt ℝ (Trivial M ℝ) (α : M)).symmL ℝ (x : M) 1 = (1 : ℝ) :=
    congr($(Trivial.symmL_trivialization (𝕜 := ℝ) M ℝ (x : M)) 1)
  have hU : (trivializationAt ℝ (Trivial U ℝ) α).symmL ℝ x 1 = (1 : ℝ) :=
    congr($(Trivial.symmL_trivialization (𝕜 := ℝ) U ℝ x) 1)
  exact ((Trivialization.pullback_symmL_apply (trivializationAt ℝ (Trivial M ℝ) (α : M))
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) _ _).trans hM).trans hU.symm

omit [T2Space M] in
/-- Over the chart domain at `α`, the preferred frames at `α` of the scalar dual densities of `U`
and of `M` agree. -/
-- The two sides lie in the fibres at `x` over `U` and over `M`, which agree by definition; as in
-- `trivializationAt_scalarDualDensity_eq`, they are compared without `DensityBundle.openHomEquiv`
-- so that `scalarTestExtensionCLM_chartDensityCLM` can rewrite with the equation.
private theorem symmL_scalarDualDensity_eq (α x : U) (hx : (x : M) ∈ (chartAt H (α : M)).source)
    (L : ℝ →L[ℝ] ℝ) :
    (trivializationAt (ℝ →L[ℝ] ℝ) (fun x : U ↦ Trivial U ℝ x →L[ℝ] DensityBundle I U x) α).symmL
        ℝ x L =
      (trivializationAt (ℝ →L[ℝ] ℝ)
        (fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) (α : M)).symmL ℝ (x : M) L := by
  have hxM : (x : M) ∈ (trivializationAt (ℝ →L[ℝ] ℝ)
      (fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) (α : M)).baseSet := by
    rw [baseSet_trivializationAt_dualDensity]
    exact ⟨hx, mem_univ _⟩
  have hxU : x ∈ (trivializationAt (ℝ →L[ℝ] ℝ)
      (fun x : U ↦ Trivial U ℝ x →L[ℝ] DensityBundle I U x) α).baseSet := by
    rw [baseSet_trivializationAt_dualDensity, Opens.chartAt_eq]
    exact ⟨by simpa using hx, mem_univ _⟩
  have h := trivializationAt_scalarDualDensity_eq (I := I) α x hx
    ((trivializationAt (ℝ →L[ℝ] ℝ)
      (fun x : U ↦ Trivial U ℝ x →L[ℝ] DensityBundle I U x) α).symmL ℝ x L)
  rw [Trivialization.symmL_apply _ hxU, Trivialization.apply_mk_symm _ hxU] at h
  refine ((trivializationAt (ℝ →L[ℝ] ℝ) (fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x)
    (α : M)).symmL_continuousLinearMapAt hxM _).symm.trans (congrArg _ ?_)
  rw [Trivialization.symmL_apply _ hxU, Trivialization.continuousLinearMapAt_apply]
  exact (Trivialization.linearMapAt_apply _ _).trans ((ite_eq_left hxM).trans h)

/-- **Test densities of an open subset.** For a test function `φ` on an open subset of the target of
the preferred chart of `U` at `α`, the test density `φ |dc_α|` on `U` extends by zero to the test
density `φ |dc_α|` on `M`. -/
theorem scalarTestExtensionCLM_chartDensityCLM [I.Boundaryless] (α : U) {W : Opens E}
    (hW : W ≤ ⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩)
    (φ : 𝓓(W, ℝ)) :
    scalarTestExtensionCLM I U (chartDensityCLM I W α φ) = chartDensityCLM I W (α : M) φ := by
  have hWM : W ≤ ⟨(scalarDensityChart I (α : M)).target,
      (scalarDensityChart I (α : M)).open_target⟩ :=
    hW.trans (scalarDensityChart_opens_target_le α)
  refine BundleTest.ext fun x ↦ ?_
  by_cases hx : x ∈ U
  · lift x to U using hx
    rw [scalarTestExtensionCLM_apply_of_mem]
    by_cases hxs : x ∈ (scalarDensityChart I α).source
    · have hxs' := mem_scalarDensityChart_opens_source.1 hxs
      rw [chartDensityCLM_apply_of_mem hW _ hxs, chartDensityCLM_apply_of_mem hWM _ hxs',
        symmL_scalarDualDensity_eq α x (by simpa [baseSetChart_source] using hxs'),
        scalarDensityChart_opens_apply]
    · rw [chartDensityCLM_apply_of_notMem _ hxs, chartDensityCLM_apply_of_notMem _
        (mt mem_scalarDensityChart_opens_source.2 hxs)]
      -- The fibres of the scalar dual densities of `U` and of `M` at `x` agree by definition, and
      -- so do their zeros.
      rfl
  · rw [scalarTestExtensionCLM_apply_of_notMem _ hx]
    by_cases hxs : x ∈ (scalarDensityChart I (α : M)).source
    · -- `c_α x` lies outside the target of the chart of `U`, whose points come from `U`.
      have hcx : scalarDensityChart I (α : M) x ∉ tsupport φ := fun h ↦
        hx (mem_of_scalarDensityChart_mem_opens_target hxs (hW (φ.tsupport_subset h)))
      rw [chartDensityCLM_apply_of_mem hWM _ hxs, image_eq_zero_of_notMem_tsupport hcx, zero_smul,
        map_zero]
    · rw [chartDensityCLM_apply_of_notMem _ hxs]

end Ext

end TauCeti.BundleDistribution
