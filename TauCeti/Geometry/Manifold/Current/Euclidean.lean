/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.ExtDeriv
public import TauCeti.Analysis.Distribution.TestFunction.IntegrationCurrent
public import TauCeti.Geometry.Manifold.Current.Boundary
public import TauCeti.Analysis.Distribution.Mass.Measure
public import TauCeti.Analysis.Distribution.Mass.Normal
public import TauCeti.Geometry.Manifold.Current.Measure
public import TauCeti.Geometry.Manifold.Current.Normal
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Analysis.Distribution.Constancy.Current
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Test forms and currents on an open subset of a Euclidean space

Let `Ω` be a nonempty open subset of a finite-dimensional real normed space `E`, regarded as a
manifold modelled on `E`. Its tangent spaces are `E`, and in the standard frame a test `k`-form on
`Ω` is a compactly supported smooth map with values in the alternating `k`-forms on `E`, that is a
native test function `Ω → E [⋀^Fin k]→L[ℝ] ℝ`. This file proves that this identification is an
isomorphism of topological vector spaces (`TauCeti.TestForm.testFunctionEquiv`): the test topology
of the manifold test forms (`TauCeti.TestForm`) is the inductive-limit topology of the Euclidean
test functions. It keeps the values: a test form `s` and the test function `φ` it corresponds to
satisfy `φ y = formEquiv s ⟨y, hy⟩` for `y ∈ Ω` (`TauCeti.TestForm.testFunctionEquiv_apply`),
so the two have the same support.

Through this comparison the Euclidean theory of currents on open subsets of `E` (in
`TauCeti.Analysis.Distribution`), for instance the constancy theorem, applies to currents on `Ω`
regarded as a manifold. Carrying it to the charts of a general manifold is a later step that this
comparison is meant to support; this file does not localize currents on a general manifold. The
identification is the inverse of the extension of test functions through the global chart
`Ω ↪ E` (`PartialDiffeomorph.subtypeVal`) and the standard frame of the bundle of alternating forms
(`Bundle.Trivialization.chartTestCLE`). That frame reads a form as itself
(`TauCeti.trivializationAt_opens_model_space_continuousAlternatingMap_apply_snd`), since all the
charts of `Ω` are one and the same restriction of the identity. The identification commutes with
the exterior derivative (`TauCeti.TestForm.testFunctionEquiv_extDerivCLM`), so through it the
Euclidean constancy theorem applies to top-degree currents on `Ω` with zero boundary
(`TauCeti.Current.existsUnique_apply_eq_mul_integrationCurrent_of_boundaryCLM_eq_zero`).

The induced linear equivalence `TauCeti.Current.euclideanEquiv` identifies manifold currents
with distributional currents and commutes with boundary. With the inherited Euclidean metric,
it preserves local and total mass, mass measures, local normality and normality. Vanishing and
support correspond under the inclusion of `Ω` into `E`.

## Main definitions

* `TauCeti.TestForm.testFunctionEquiv`: test `k`-forms on an open subset `Ω` of `E` are the test
  functions on `Ω` with values in `E [⋀^Fin k]→L[ℝ] ℝ`, as topological vector spaces.
* `TauCeti.Current.euclideanEquiv`: manifold currents on `Ω` are distributional currents.

## Main results

* `TauCeti.TestForm.testFunctionEquiv_apply`, `TauCeti.TestForm.testFunctionEquiv_apply_of_notMem`,
  `TauCeti.TestForm.formEquiv_testFunctionEquiv_symm_apply`: the identification keeps the values.
* `TauCeti.TestForm.testFunctionEquiv_extDerivCLM`: it commutes with the exterior derivative.
* `TauCeti.Current.existsUnique_apply_eq_mul_integrationCurrent_of_boundaryCLM_eq_zero`: the
  constancy theorem for top-degree currents on a connected open subset of `E`.
* `TauCeti.Current.localMass_euclideanEquiv`, `TauCeti.Current.mass_euclideanEquiv`,
  `TauCeti.Current.massMeasure_euclideanEquiv`: local mass, total mass and mass measures agree.
* `TauCeti.Current.isNormal_euclideanEquiv_iff`: the current identification preserves normality.
* `TauCeti.Current.preimage_dsupport_euclideanEquiv`: distributional support pulls back to
  manifold-current support.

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

/-- The inclusion of `Ω` in `E`, as a smooth chart of `Ω` defined everywhere. -/
local notation "ι" => PartialDiffeomorph.subtypeVal 𝓘(ℝ, E) ∞ Ω inferInstance

/-- The standard frame of the bundle of alternating forms on `Ω`. -/
local notation "frame" => trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
  (fun y : Ω ↦ TangentSpace 𝓘(ℝ, E) y [⋀^Fin k]→L[ℝ] ℝ) (Classical.arbitrary Ω)

variable (k) in
/-- **Test forms on an open subset of a Euclidean space are test functions.** On a nonempty open
subset `Ω` of a finite-dimensional real normed space `E`, regarded as a manifold modelled on `E`,
reading a test `k`-form in the standard frame identifies it with a native test function on `Ω`
with values in the alternating `k`-forms on `E`. The identification is an isomorphism of
topological vector spaces and keeps the values (`TauCeti.TestForm.testFunctionEquiv_apply`). -/
def testFunctionEquiv :
    TestForm 𝓘(ℝ, E) Ω k ≃L[ℝ] 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) :=
  formEquiv.trans <|
    ((frame).chartTestCLE (c := (ι).toOpenPartialHomeomorph) (ι).contMDiffOn_toFun
      (ι).contMDiffOn_invFun
      (fun x _ ↦ mem_trivializationAt_opens_model_space_continuousAlternatingMap_baseSet _ x)
      (PartialDiffeomorph.subtypeVal_source Ω inferInstance)).symm.trans <|
    -- The chart target is `Ω` only up to a proof.
    TestFunction.congrCLE ℝ (Opens.ext (PartialDiffeomorph.subtypeVal_target Ω inferInstance))

/-- **The identification keeps the values.** At a point `y` of `Ω`, the test function of a test
form `s` takes the value of the form of `s` at `y`. -/
@[simp]
theorem testFunctionEquiv_apply (s : TestForm 𝓘(ℝ, E) Ω k) {y : E} (hy : y ∈ Ω) :
    testFunctionEquiv Ω k s y = formEquiv s ⟨y, hy⟩ := by
  have hy' : y ∈ (ι).target := by rwa [PartialDiffeomorph.subtypeVal_target]
  rw [testFunctionEquiv, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
    TestFunction.coe_congrCLE]
  refine (Bundle.Trivialization.chartTestCLE_symm_apply _ _ _ _ _ _ hy').trans ?_
  have hsymm : (ι).toOpenPartialHomeomorph.symm y = ⟨y, hy⟩ :=
    PartialDiffeomorph.subtypeVal_symm_apply Ω inferInstance hy
  rw [hsymm]
  -- The standard frame reads a form as itself.
  exact (Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) frame
    (mem_trivializationAt_opens_model_space_continuousAlternatingMap_baseSet _ _) _).trans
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
@[simp]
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

/-- **The inverse identification commutes with the exterior derivative.** The test form of the
exterior derivative of a test function is the exterior derivative of its test form. -/
@[simp]
theorem testFunctionEquiv_symm_extDerivCLM (φ : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ)) :
    (testFunctionEquiv Ω (k + 1)).symm (TestFunction.extDerivCLM φ) =
      extDerivCLM ((testFunctionEquiv Ω k).symm φ) :=
  (ContinuousLinearEquiv.symm_apply_eq _).2 <| by
    rw [testFunctionEquiv_extDerivCLM, ContinuousLinearEquiv.apply_symm_apply]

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
  let T' : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ := T ∘L (e.symm : _ →L[ℝ] _)
  have hT'_apply (φ) : T' φ = T (e.symm φ) := rfl
  -- It has zero boundary, since the identification commutes with the exterior derivative.
  have hT' : T' ∘L TestFunction.extDerivCLM = 0 := by
    ext φ
    simpa [hT'_apply, e] using
      congr($hT ((testFunctionEquiv Ω k).symm φ))
  refine (existsUnique_congr fun c ↦ ⟨fun h s ↦ ?_, fun h ↦ ?_⟩).1
    (o.existsUnique_eq_smul_integrationCurrent_of_comp_extDerivCLM_eq_zero hE hΩ hT')
  · simpa [hT'_apply] using congr($h (e s))
  · ext φ
    simpa [hT'_apply] using h (e.symm φ)

end TauCeti.Current

/-! ## Comparison of Euclidean and manifold current mass -/

open Bundle MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Manifold TauCeti Topology

namespace TauCeti.TestForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (Ω : Opens E) [Nonempty Ω] {k : ℕ}

/-- The Euclidean support is the image of the pointwise support of the manifold test form. -/
theorem image_support_testFunctionEquiv (s : TestForm 𝓘(ℝ, E) Ω k) :
    Subtype.val '' {x | s x ≠ 0} = Function.support (testFunctionEquiv Ω k s) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Function.mem_support, testFunctionEquiv_apply Ω s x.property]
    exact fun h ↦ hx (formEquiv_apply_eq_zero_iff.1 h)
  · intro hy
    have hΩ : y ∈ Ω := (testFunctionEquiv Ω k s).tsupport_subset (subset_tsupport _ hy)
    refine ⟨⟨y, hΩ⟩, ?_, rfl⟩
    refine fun h ↦ hy ?_
    rw [testFunctionEquiv_apply Ω s hΩ]
    exact formEquiv_apply_eq_zero_iff.2 h

/-- The closed support of a manifold test form maps exactly to its Euclidean closed support. -/
theorem image_tsupport_testFunctionEquiv (s : TestForm 𝓘(ℝ, E) Ω k) :
    Subtype.val '' closure {x | s x ≠ 0} = tsupport (testFunctionEquiv Ω k s) := by
  simpa only [image_support_testFunctionEquiv, tsupport] using
    image_closure_of_isCompact s.isCompact_tsupport continuous_subtypeVal.continuousOn

/-- A Euclidean support bound is equivalent to the corresponding manifold support bound. -/
theorem tsupport_testFunctionEquiv_subset_iff (s : TestForm 𝓘(ℝ, E) Ω k) (U : Set E) :
    tsupport (testFunctionEquiv Ω k s) ⊆ U ↔
      closure {x | s x ≠ 0} ⊆ Subtype.val ⁻¹' U := by
  rw [← image_tsupport_testFunctionEquiv, image_subset_iff]

/-- The inverse identification transports Euclidean support bounds to the open subtype. -/
theorem tsupport_testFunctionEquiv_symm_subset_iff
    (φ : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ)) (U : Set E) :
    closure {x | (testFunctionEquiv Ω k).symm φ x ≠ 0} ⊆ Subtype.val ⁻¹' U ↔
      tsupport φ ⊆ U := by
  rw [← tsupport_testFunctionEquiv_subset_iff, ContinuousLinearEquiv.apply_symm_apply]

end TauCeti.TestForm

namespace TauCeti.TestForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (Ω : Opens E) [Nonempty Ω] {k : ℕ}

/-- With the inherited Euclidean metric, a test form's comass equals its coordinate norm. -/
theorem norm_formEquiv_eq_norm_testFunctionEquiv (s : TestForm 𝓘(ℝ, E) Ω k) (x : Ω) :
    ‖formEquiv s x‖ = ‖testFunctionEquiv Ω k s x‖ := by
  apply le_antisymm
  · apply ContinuousAlternatingMap.opNorm_le_bound _
      (norm_nonneg (testFunctionEquiv Ω k s x))
    intro m
    have hb := (testFunctionEquiv Ω k s x).le_opNorm (fun i ↦ (m i : E))
    rw [← testFunctionEquiv_apply Ω s x.property]
    apply hb.trans_eq
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact (TauCeti.Manifold.norm_tangentSpace_open_vectorSpace Ω x (m i)).symm
  · apply ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg (formEquiv s x))
    intro m
    have hb := (formEquiv s x).le_opNorm (fun i ↦ (m i : TangentSpace 𝓘(ℝ, E) x))
    rw [testFunctionEquiv_apply Ω s x.property]
    apply hb.trans_eq
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact TauCeti.Manifold.norm_tangentSpace_open_vectorSpace Ω x (m i)

end TauCeti.TestForm

namespace TauCeti.Current

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (Ω : Opens E) [Nonempty Ω] (k : ℕ)

/-- Manifold currents on a Euclidean open set, identified with distributional currents. -/
def euclideanEquiv : Current 𝓘(ℝ, E) Ω k ≃ₗ[ℝ]
    (𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) :=
  (ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℝ) ℝ
    {s : Set (TestForm 𝓘(ℝ, E) Ω k) | IsCompact s}).symm.trans
      ((TestForm.testFunctionEquiv Ω k).arrowCongrEquivₛₗ (.refl ℝ ℝ))

end TauCeti.Current

namespace TauCeti.Current

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (Ω : Opens E) [Nonempty Ω] {k : ℕ}

/-- The current identification acts by the inverse of the native test-form equivalence. -/
@[simp] theorem euclideanEquiv_apply (T : Current 𝓘(ℝ, E) Ω k)
    (φ : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ)) :
    euclideanEquiv Ω k T φ = T ((TestForm.testFunctionEquiv Ω k).symm φ) := (rfl)

/-- The inverse current identification acts by the native test-form equivalence. -/
@[simp] theorem euclideanEquiv_symm_apply (D : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (s : TestForm 𝓘(ℝ, E) Ω k) :
    (euclideanEquiv Ω k).symm D s = D (TestForm.testFunctionEquiv Ω k s) := (rfl)

/-- The current identification commutes with the boundary. -/
@[simp] theorem euclideanEquiv_boundaryCLM (T : Current 𝓘(ℝ, E) Ω (k + 1)) :
    euclideanEquiv Ω k (boundaryCLM T) =
      euclideanEquiv Ω (k + 1) T ∘L TestFunction.extDerivCLM := by
  ext φ
  simp [euclideanEquiv_apply, boundaryCLM_apply]

end TauCeti.Current

namespace TauCeti.Current

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (Ω : Opens E) [Nonempty Ω] {k : ℕ}

/-- Local mass agrees on every ambient set, with the inherited Euclidean metric. -/
@[simp] theorem localMass_euclideanEquiv (T : Current 𝓘(ℝ, E) Ω k) (U : Set E) :
    Distribution.localMass (euclideanEquiv Ω k T) U =
      localMass T (Subtype.val ⁻¹' U) := by
  apply le_antisymm
  · refine Distribution.localMass_le_iff.2 fun φ hφ hφn ↦ ?_
    rw [euclideanEquiv_apply]
    refine eNorm_apply_le_localMass (s := (TestForm.testFunctionEquiv Ω k).symm φ) ?_ ?_
    · exact (TestForm.tsupport_testFunctionEquiv_symm_subset_iff Ω φ U).2 hφ
    · intro x
      rw [TestForm.norm_formEquiv_eq_norm_testFunctionEquiv,
        ContinuousLinearEquiv.apply_symm_apply]
      exact hφn x
  · refine localMass_le_iff.2 fun s hs hsn ↦ ?_
    have he : euclideanEquiv Ω k T (TestForm.testFunctionEquiv Ω k s) = T s := by
      simp
    rw [← he]
    apply Distribution.enorm_le_localMass
    · exact (TestForm.tsupport_testFunctionEquiv_subset_iff Ω s U).2 hs
    · intro y
      by_cases hy : y ∈ Ω
      · exact (TestForm.norm_formEquiv_eq_norm_testFunctionEquiv Ω s ⟨y, hy⟩).ge.trans
          (hsn ⟨y, hy⟩)
      · rw [TestForm.testFunctionEquiv_apply_of_notMem Ω s hy, norm_zero]
        exact zero_le_one

/-- The current identification preserves total mass, including infinite mass. -/
@[simp] theorem mass_euclideanEquiv (T : Current 𝓘(ℝ, E) Ω k) :
    Distribution.mass (euclideanEquiv Ω k T) = mass T := by
  rw [← Distribution.localMass_univ, localMass_euclideanEquiv, preimage_univ, localMass_univ]
end TauCeti.Current

namespace TauCeti.Current

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (Ω : Opens E) [Nonempty Ω] {k : ℕ}

/-- Local finiteness of mass is preserved and reflected by the current identification. -/
@[simp] theorem hasLocallyFiniteMass_euclideanEquiv_iff (T : Current 𝓘(ℝ, E) Ω k) :
    Distribution.HasLocallyFiniteMass (euclideanEquiv Ω k T) ↔ HasLocallyFiniteMass T := by
  rw [Distribution.hasLocallyFiniteMass_iff_localMass_ne_top,
    hasLocallyFiniteMass_iff_localMass_ne_top]
  constructor
  · intro h K hK
    have hb := h (Subtype.val '' K) (hK.image continuous_subtypeVal)
      (by rintro _ ⟨x, _, rfl⟩; exact x.property)
    rwa [localMass_euclideanEquiv, preimage_image_eq _ Subtype.val_injective] at hb
  · intro h K hK hKΩ
    rw [localMass_euclideanEquiv]
    exact h _ (Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKΩ))

/-- The current identification preserves and reflects local normality in every degree. -/
@[simp] theorem isLocallyNormal_euclideanEquiv_iff (T : Current 𝓘(ℝ, E) Ω k) :
    Distribution.IsLocallyNormal (euclideanEquiv Ω k T) ↔ IsLocallyNormal T := by
  cases k with
  | zero =>
    rw [Distribution.isLocallyNormal_finZero_iff, isLocallyNormal_finZero_iff,
      hasLocallyFiniteMass_euclideanEquiv_iff]
  | succ k =>
    rw [Distribution.isLocallyNormal_succ_iff, isLocallyNormal_succ_iff,
      ← euclideanEquiv_boundaryCLM,
      hasLocallyFiniteMass_euclideanEquiv_iff, hasLocallyFiniteMass_euclideanEquiv_iff]

/-- The current identification preserves and reflects normality in every degree. -/
@[simp] theorem isNormal_euclideanEquiv_iff (T : Current 𝓘(ℝ, E) Ω k) :
    Distribution.IsNormal (euclideanEquiv Ω k T) ↔ IsNormal T := by
  cases k with
  | zero =>
    rw [Distribution.isNormal_finZero_iff, isNormal_finZero_iff, mass_euclideanEquiv]
  | succ k =>
    rw [Distribution.isNormal_succ_iff, isNormal_succ_iff,
      ← euclideanEquiv_boundaryCLM, mass_euclideanEquiv, mass_euclideanEquiv]

variable [MeasurableSpace E] [BorelSpace E]
/-- The Euclidean and manifold mass measures on the open subtype agree. -/
@[simp] theorem massMeasure_euclideanEquiv (T : Current 𝓘(ℝ, E) Ω k) :
    Distribution.massMeasure (euclideanEquiv Ω k T) = massMeasure T := by
  by_cases hT : HasLocallyFiniteMass T
  · have hD := (hasLocallyFiniteMass_euclideanEquiv_iff Ω T).2 hT
    apply eq_massMeasure_of_isOpen T hT
    intro U hU
    have hU' : IsOpen (Subtype.val '' U : Set E) :=
      (Ω.isOpen.isOpenMap_subtypeVal) _ hU
    have he := Distribution.massMeasure_preimage_coe hD hU'
    rw [localMass_euclideanEquiv, preimage_image_eq _ Subtype.val_injective] at he
    simpa only [preimage_image_eq _ Subtype.val_injective] using he
  · rw [massMeasure_of_not_hasLocallyFiniteMass hT,
      Distribution.massMeasure_of_not_hasLocallyFiniteMass]
    exact fun h ↦ hT ((hasLocallyFiniteMass_euclideanEquiv_iff Ω T).1 h)
end TauCeti.Current

namespace TauCeti.Current

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (Ω : Opens E) [Nonempty Ω] {k : ℕ}

/-- Vanishing on an ambient set is equivalent to vanishing on its preimage in the open subtype. -/
@[simp] theorem isVanishingOn_euclideanEquiv_iff (T : Current 𝓘(ℝ, E) Ω k) (U : Set E) :
    Distribution.IsVanishingOn (euclideanEquiv Ω k T) U ↔
      BundleTest.IsVanishingOn T (Subtype.val ⁻¹' U) := by
  rw [BundleTest.isVanishingOn_iff]
  constructor
  · intro h s hs
    have hb := h (TestForm.testFunctionEquiv Ω k s)
      ((TestForm.tsupport_testFunctionEquiv_subset_iff Ω s U).2 hs)
    simpa only [euclideanEquiv_apply, ContinuousLinearEquiv.symm_apply_apply] using hb
  · intro h φ hφ
    rw [euclideanEquiv_apply]
    exact h _ ((TestForm.tsupport_testFunctionEquiv_symm_subset_iff Ω φ U).2 hφ)

/-- The distributional support pulls back to the native manifold-current support. -/
@[simp] theorem preimage_dsupport_euclideanEquiv (T : Current 𝓘(ℝ, E) Ω k) :
    Subtype.val ⁻¹' Distribution.dsupport (euclideanEquiv Ω k T) = BundleTest.dsupport T := by
  ext x
  apply not_iff_not.mp
  rw [mem_preimage, Distribution.notMem_dsupport_iff, BundleTest.notMem_dsupport_iff]
  constructor
  · rintro ⟨U, hT, hU, hx⟩
    exact ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtypeVal, hx,
      (isVanishingOn_euclideanEquiv_iff Ω T U).1 hT⟩
  · rintro ⟨U, hU, hx, hT⟩
    refine ⟨Subtype.val '' U, ?_, Ω.isOpen.isOpenMap_subtypeVal _ hU, ⟨x, hx, rfl⟩⟩
    apply (isVanishingOn_euclideanEquiv_iff Ω T _).2
    simpa only [preimage_image_eq _ Subtype.val_injective] using hT
end TauCeti.Current
