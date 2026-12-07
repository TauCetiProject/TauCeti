/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.ExtDeriv
public import TauCeti.Analysis.Distribution.TestFunction.IntegrationCurrent
public import TauCeti.Geometry.Manifold.Current.Boundary
import TauCeti.Analysis.Distribution.Constancy.Current
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.OpensModelSpace

/-!
# Test forms on an open subset of a Euclidean space

Let `Ω` be a nonempty open subset of a finite-dimensional real normed space `E`, regarded as a
manifold modelled on `E`. Its tangent spaces are `E`, and in the standard frame a test `k`-form on
`Ω` is a compactly supported smooth map with values in the alternating `k`-forms on `E`, that is a
native test function `Ω → E [⋀^Fin k]→L[ℝ] ℝ`. This file proves that this identification is an
isomorphism of topological vector spaces (`TauCeti.TestForm.testFunctionEquiv`): the test topology
of the manifold test forms (`TauCeti.TestForm`) is the inductive-limit topology of the Euclidean
test functions. It keeps the values: a test form `s` and the test function `φ` it corresponds to
satisfy `φ y = formEquiv s ⟨y, hy⟩` for `y ∈ Ω` (`TauCeti.TestForm.testFunctionEquiv_apply`),
so the two have the same support.

This is the chart comparison through which the Euclidean theory of currents on open subsets of `E`
(in `TauCeti.Analysis.Distribution`), for instance the constancy theorem, applies to currents on
manifolds, chart by chart. The identification is the inverse of the extension of test functions
through the global chart `Ω ↪ E` and the standard frame of the bundle of alternating forms
(`Bundle.Trivialization.chartTestCLE`). That frame reads a form as itself
(`TauCeti.trivializationAt_opens_model_space_continuousAlternatingMap_apply_snd`), since all the
charts of `Ω` are one and the same restriction of the identity. The identification commutes with
the exterior derivative (`TauCeti.TestForm.testFunctionEquiv_extDerivCLM`), so through it the
Euclidean constancy theorem applies to top-degree currents on `Ω` with zero boundary
(`TauCeti.Current.existsUnique_apply_eq_mul_integrationCurrent_of_boundaryCLM_eq_zero`).

## Main definitions

* `TauCeti.TestForm.testFunctionEquiv`: test `k`-forms on an open subset `Ω` of `E` are the test
  functions on `Ω` with values in `E [⋀^Fin k]→L[ℝ] ℝ`, as topological vector spaces.

## Main results

* `TauCeti.TestForm.testFunctionEquiv_apply`, `TauCeti.TestForm.testFunctionEquiv_apply_of_notMem`,
  `TauCeti.TestForm.formEquiv_testFunctionEquiv_symm_apply`: the identification keeps the values.
* `TauCeti.TestForm.testFunctionEquiv_extDerivCLM`: it commutes with the exterior derivative.
* `TauCeti.Current.existsUnique_apply_eq_mul_integrationCurrent_of_boundaryCLM_eq_zero`: the
  constancy theorem for top-degree currents on a connected open subset of `E`.

## References

* G. de Rham, *Variétés différentiables*, Hermann, 1955, Chapter III (currents on manifolds,
  read in charts as currents on open subsets of `ℝⁿ`).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §6.3 (distributions on
  manifolds through their local representatives).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped Manifold ContDiff Distributions Topology

namespace TauCeti.TestForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (Ω : Opens E) [Nonempty Ω] {k : ℕ}

/-- The inclusion of `Ω` in `E`, as a chart of `Ω` defined everywhere. -/
local notation "ι" => Ω.openPartialHomeomorphSubtypeCoe inferInstance

/-- The standard frame of the bundle of alternating forms on `Ω`. -/
local notation "frame" => trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
  (fun y : Ω ↦ TangentSpace 𝓘(ℝ, E) y [⋀^Fin k]→L[ℝ] ℝ) (Classical.arbitrary Ω)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nonempty Ω] in
/-- The inverse of the inclusion of `Ω` in `E` sends a point of `Ω` to itself. -/
private theorem subtypeCoe_symm_apply (h : Nonempty Ω) {y : E} (hy : y ∈ Ω) :
    (Ω.openPartialHomeomorphSubtypeCoe h).symm y = ⟨y, hy⟩ :=
  (Ω.openPartialHomeomorphSubtypeCoe h).left_inv (mem_univ (⟨y, hy⟩ : Ω))

omit [FiniteDimensional ℝ E] [Nonempty Ω] in
private theorem contMDiffOn_subtypeCoe (h : Nonempty Ω) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Ω.openPartialHomeomorphSubtypeCoe h)
      (Ω.openPartialHomeomorphSubtypeCoe h).source :=
  contMDiff_subtypeVal.contMDiffOn

omit [FiniteDimensional ℝ E] [Nonempty Ω] in
private theorem contMDiffOn_subtypeCoe_symm (h : Nonempty Ω) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Ω.openPartialHomeomorphSubtypeCoe h).symm
      (Ω.openPartialHomeomorphSubtypeCoe h).target := by
  obtain ⟨x⟩ := h
  -- The inverse of the inclusion is the inverse of any extended chart of `Ω`.
  refine (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) x).congr_mono (fun z hz ↦ ?_) ?_
  · rw [Opens.openPartialHomeomorphSubtypeCoe_target] at hz
    rw [Opens.extChartAt_opens_model_space_symm_apply x hz, subtypeCoe_symm_apply Ω _ hz]
  · rw [Opens.openPartialHomeomorphSubtypeCoe_target, Opens.extChartAt_opens_target]

omit [FiniteDimensional ℝ E] in
/-- The standard frame is defined on all of `Ω`. -/
private theorem mem_frame_baseSet (x : Ω) : x ∈ (frame).baseSet := by
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_baseSet]
  exact ⟨Manifold.mem_trivializationAt_opens_model_space_baseSet _ x, by simp⟩

omit [FiniteDimensional ℝ E] in
private theorem source_subtypeCoe_subset_baseSet : (ι).source ⊆ (frame).baseSet :=
  fun x _ ↦ mem_frame_baseSet Ω x

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nonempty Ω] in
/-- The target of the inclusion of `Ω` in `E`, as an open set, is `Ω`. -/
private theorem target_subtypeCoe (h : Nonempty Ω) :
    (⟨(Ω.openPartialHomeomorphSubtypeCoe h).target,
      (Ω.openPartialHomeomorphSubtypeCoe h).open_target⟩ : Opens E) = Ω :=
  Opens.ext (Opens.openPartialHomeomorphSubtypeCoe_target Ω h)

variable (k) in
/-- **Test forms on an open subset of a Euclidean space are test functions.** On a nonempty open
subset `Ω` of a finite-dimensional real normed space `E`, regarded as a manifold modelled on `E`,
reading a test `k`-form in the standard frame identifies it with a native test function on `Ω`
with values in the alternating `k`-forms on `E`. The identification is an isomorphism of
topological vector spaces and keeps the values (`TauCeti.TestForm.testFunctionEquiv_apply`). -/
def testFunctionEquiv :
    TestForm 𝓘(ℝ, E) Ω k ≃L[ℝ] 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) :=
  formEquiv.trans <|
    ((frame).chartTestCLE (contMDiffOn_subtypeCoe Ω inferInstance)
      (contMDiffOn_subtypeCoe_symm Ω inferInstance)
      (source_subtypeCoe_subset_baseSet Ω)
      (Opens.openPartialHomeomorphSubtypeCoe_source Ω inferInstance)).symm.trans <|
    -- The chart target is `Ω` only up to a proof, so the test functions are transported by the
    -- inclusions of `Ω` in itself.
    .ofContinuousLinearMap (TestFunction.monoCLM ℝ) (TestFunction.monoCLM ℝ)
      (ContinuousLinearMap.ext fun φ ↦ TestFunction.ext fun y ↦ by
        simp [TestFunction.coe_monoCLM_of_le le_rfl (target_subtypeCoe Ω inferInstance).le,
          TestFunction.coe_monoCLM_of_le le_rfl (target_subtypeCoe Ω inferInstance).ge])
      (ContinuousLinearMap.ext fun φ ↦ TestFunction.ext fun y ↦ by
        simp [TestFunction.coe_monoCLM_of_le le_rfl (target_subtypeCoe Ω inferInstance).le,
          TestFunction.coe_monoCLM_of_le le_rfl (target_subtypeCoe Ω inferInstance).ge])

/-- **The identification keeps the values.** At a point `y` of `Ω`, the test function of a test
form `s` takes the value of the form of `s` at `y`. -/
theorem testFunctionEquiv_apply (s : TestForm 𝓘(ℝ, E) Ω k) {y : E} (hy : y ∈ Ω) :
    testFunctionEquiv Ω k s y = formEquiv s ⟨y, hy⟩ := by
  have hy' : y ∈ (ι).target := by rwa [Opens.openPartialHomeomorphSubtypeCoe_target]
  rw [testFunctionEquiv, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap,
    TestFunction.coe_monoCLM_of_le le_rfl (target_subtypeCoe Ω inferInstance).le,
    Bundle.Trivialization.chartTestCLE_symm_apply _ _ _ _ _ _ hy',
    subtypeCoe_symm_apply Ω inferInstance hy]
  -- The standard frame reads a form as itself.
  exact (Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _
    (mem_frame_baseSet Ω _) _).trans
    (trivializationAt_opens_model_space_continuousAlternatingMap_apply_snd _ _ _)

/-- The test function of a test form vanishes outside `Ω`. -/
theorem testFunctionEquiv_apply_of_notMem (s : TestForm 𝓘(ℝ, E) Ω k) {y : E} (hy : y ∉ Ω) :
    testFunctionEquiv Ω k s y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hy ((testFunctionEquiv Ω k s).tsupport_subset h)

/-- The form of the test form of a test function `φ` on `Ω` is `φ`. -/
@[simp]
theorem formEquiv_testFunctionEquiv_symm_apply (φ : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ)) (x : Ω) :
    formEquiv ((testFunctionEquiv Ω k).symm φ) x = φ x := by
  rw [← testFunctionEquiv_apply Ω _ x.property, ContinuousLinearEquiv.apply_symm_apply]

/-- **The identification commutes with the exterior derivative.** The test function of the
exterior derivative of a test form is the exterior derivative of its test function. -/
theorem testFunctionEquiv_extDerivCLM (s : TestForm 𝓘(ℝ, E) Ω k) :
    testFunctionEquiv Ω (k + 1) (extDerivCLM s) =
      TestFunction.extDerivCLM (testFunctionEquiv Ω k s) := by
  ext y : 1
  by_cases hy : y ∈ Ω
  · rw [testFunctionEquiv_apply Ω _ hy, formEquiv_extDerivCLM_apply,
      TestFunction.extDerivCLM_apply]
    exact (mextDeriv_opens_eq_extDeriv (fun x ↦ (testFunctionEquiv_apply Ω s x.property).symm)
      ⟨y, hy⟩)
  · rw [testFunctionEquiv_apply_of_notMem Ω _ hy]
    exact (image_eq_zero_of_notMem_tsupport fun h ↦
      hy ((TestFunction.extDerivCLM (testFunctionEquiv Ω k s)).tsupport_subset h)).symm

end TauCeti.TestForm

namespace TauCeti.Current

open TestForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (Ω : Opens E) [Nonempty Ω] {k : ℕ}

/-- **The constancy theorem on an open subset of a Euclidean space.** On a connected open subset
`Ω` of an oriented real vector space `E` of dimension `k + 1`, regarded as a manifold, a
top-degree current `T` with zero boundary is a unique real multiple of the oriented integration
current `[[Ω]]` (`Orientation.integrationCurrent`), read on test forms through their test
functions: `T s = c [[Ω]] (φ_s)`, where `φ_s` is the test function of `s`
(`TauCeti.TestForm.testFunctionEquiv`). -/
theorem existsUnique_apply_eq_mul_integrationCurrent_of_boundaryCLM_eq_zero
    (o : Orientation ℝ E (Fin (k + 1))) (hE : Module.finrank ℝ E = k + 1)
    (hΩ : IsConnected (Ω : Set E)) {T : Current 𝓘(ℝ, E) Ω (k + 1)} (hT : boundaryCLM T = 0) :
    ∃! c : ℝ, ∀ s : TestForm 𝓘(ℝ, E) Ω (k + 1),
      T s = c * o.integrationCurrent Ω (testFunctionEquiv Ω (k + 1) s) := by
  set e := testFunctionEquiv (E := E) Ω (k + 1)
  -- `T`, read on Euclidean test forms.
  let T' : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    { toFun := fun φ ↦ T (e.symm φ)
      map_add' := fun φ ψ ↦ by simp
      map_smul' := fun a φ ↦ by simp
      cont := (map_continuous T).comp e.symm.continuous }
  -- It has zero boundary, since the identification commutes with the exterior derivative.
  have hT' : T' ∘L TestFunction.extDerivCLM = 0 := by
    ext φ
    have h : e.symm (TestFunction.extDerivCLM φ) =
        extDerivCLM ((testFunctionEquiv Ω k).symm φ) :=
      e.symm_apply_eq.2 (by
        rw [testFunctionEquiv_extDerivCLM, ContinuousLinearEquiv.apply_symm_apply])
    simpa [T', h] using congr($hT ((testFunctionEquiv Ω k).symm φ))
  refine (existsUnique_congr fun c ↦ ⟨fun h s ↦ ?_, fun h ↦ ?_⟩).1
    (o.existsUnique_eq_smul_integrationCurrent_of_comp_extDerivCLM_eq_zero hE hΩ hT')
  · simpa [T'] using congr($h (e s))
  · ext φ
    simpa [T'] using h (e.symm φ)

end TauCeti.Current
