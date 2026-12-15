/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ModelChange
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution

/-!
# Bundle tests under a linear change of model

Let `I` be a model with corners on a normed space `E` over a nontrivially normed field `𝕜` and
`e : E ≃L[𝕜] E'` a continuous linear equivalence. The model `I.transContinuousLinearEquiv e` reads
the same charts of a manifold `M` in `E'` instead of `E`, so the identity of `M` is a
diffeomorphism between the two models
(`ContinuousLinearEquiv.toTransContinuousLinearEquiv`). This is how a product `M × N` of
manifolds modelled on inner product spaces is given a model on the Euclidean product
`WithLp 2 (E × E')` (`ModelWithCorners.prodWithLp`), whose cotangent vectors are read through an
inner product.

A `C^n` vector bundle for `I` is a `C^n` vector bundle for `I.transContinuousLinearEquiv e`
(`ContMDiffVectorBundle.transContinuousLinearEquiv`, in
`TauCeti.Geometry.Manifold.VectorBundle.ModelChange`). This file transports sections and tests
along this change of model:

* a `C^n` section for the new model is a `C^n` section for `I`
  (`ContMDiffSection.ofTransContinuousLinearEquiv`), and conversely
  (`ContMDiffSection.toTransContinuousLinearEquiv`). Over `ℝ`, `ofTransContinuousLinearEquiv` is
  continuous for the frame topologies
  (`ContMDiffSection.continuous_ofTransContinuousLinearEquiv_frameTopology`): its frame
  coefficients for `I` are those for the new model composed with the identity of the frame domain,
  a smooth map between the two models;
* consequently, over `ℝ`, a bundle test for the new model is a bundle test for `I`, as a continuous
  linear map for the test topologies (`TauCeti.BundleTest.ofTransContinuousLinearEquivCLM`).
  Functionals on the bundle tests for `I` thereby become functionals on the bundle tests for the
  new model.
-/

public noncomputable section

open Bundle Set TopologicalSpace
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

section NontriviallyNormedField

variable {𝕜 E E' H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  (e : E ≃L[𝕜] E') {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] {n : ℕ∞ω}

namespace ContMDiffSection

/-- A `C^n` section for the model `I.transContinuousLinearEquiv e` is a `C^n` section for `I`,
with the same values. -/
def ofTransContinuousLinearEquiv :
    Cₛ^n⟮I.transContinuousLinearEquiv e; F, V⟯ →ₗ[𝕜] Cₛ^n⟮I; F, V⟯ where
  toFun s := ⟨s, fun x ↦ (Bundle.contMDiffAt_section_iff x).2 <|
    e.contMDiffAt_transContinuousLinearEquiv_left.1
      ((Bundle.contMDiffAt_section_iff x).1 (s.contMDiff x))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem ofTransContinuousLinearEquiv_apply (s : Cₛ^n⟮I.transContinuousLinearEquiv e; F, V⟯)
    (x : M) : ofTransContinuousLinearEquiv e s x = s x :=
  (rfl)

@[simp]
theorem tsupport_ofTransContinuousLinearEquiv (s : Cₛ^n⟮I.transContinuousLinearEquiv e; F, V⟯) :
    (ofTransContinuousLinearEquiv e s).tsupport = s.tsupport := by
  simp only [tsupport_def, ofTransContinuousLinearEquiv_apply]

/-- A `C^n` section for `I` is a `C^n` section for the model `I.transContinuousLinearEquiv e`, with
the same values. -/
def toTransContinuousLinearEquiv :
    Cₛ^n⟮I; F, V⟯ →ₗ[𝕜] Cₛ^n⟮I.transContinuousLinearEquiv e; F, V⟯ where
  toFun s := ⟨s, fun x ↦ (Bundle.contMDiffAt_section_iff x).2 <|
    e.contMDiffAt_transContinuousLinearEquiv_left.2
      ((Bundle.contMDiffAt_section_iff x).1 (s.contMDiff x))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem toTransContinuousLinearEquiv_apply (s : Cₛ^n⟮I; F, V⟯) (x : M) :
    toTransContinuousLinearEquiv e s x = s x :=
  (rfl)

end ContMDiffSection

end NontriviallyNormedField

variable {E E' H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} (e : E ≃L[ℝ] E')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] {n : ℕ∞ω}

namespace ContMDiffSection

variable [ContMDiffVectorBundle n F V I] [IsManifold I n M] [LocallyCompactSpace E]
  [LocallyCompactSpace E']
  {ι : Type*} (t : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (t i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (t i).baseSet)

/-- Reading sections for the model `I.transContinuousLinearEquiv e` as sections for `I` is
continuous for the frame topologies of the same frames: in each frame, the coefficients for `I`
are those for the new model composed with the identity of the frame domain, a smooth map from the
model `I` to the new model. -/
theorem continuous_ofTransContinuousLinearEquiv_frameTopology :
    let _ := frameTopology (I := I.transContinuousLinearEquiv e) (n := n) t U hU
    let _ := frameTopology (I := I) (n := n) t U hU
    Continuous (ofTransContinuousLinearEquiv (I := I) (n := n) (F := F) (V := V) e) := by
  let _ := frameTopology (I := I.transContinuousLinearEquiv e) (n := n) t U hU
  let _ := frameTopology (I := I) (n := n) t U hU
  refine (continuous_frameTopology_iff_frameCoordinates t U hU).2 fun i ↦ ?_
  let j : C^n⟮I, U i; I.transContinuousLinearEquiv e, U i⟯ :=
    ⟨id, (e.contMDiff_transContinuousLinearEquiv_right).2 contMDiff_id⟩
  refine (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
    ((continuous_frameCoordinates t U hU i).prodMk (continuous_const (y := j)))).congr fun s ↦ ?_
  ext x
  simp only [Function.comp_apply, ContMDiffMap.comp_apply,
    Bundle.Trivialization.frameCoordinates_apply, ofTransContinuousLinearEquiv_apply]
  -- `j` is the identity of the frame domain.
  simp only [j, ContMDiffMap.coeFn_mk, id_eq]

end ContMDiffSection

namespace TauCeti.BundleTest

open ContMDiffSection

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M]

/-- The linear map underlying `TauCeti.BundleTest.ofTransContinuousLinearEquivCLM`. -/
private def ofTransContinuousLinearEquivₗ :
    BundleTest (I.transContinuousLinearEquiv e) F V →ₗ[ℝ] BundleTest I F V :=
  (ofCompactlySupported I F V).toLinearMap ∘ₗ
    ((ContMDiffSection.ofTransContinuousLinearEquiv (n := ∞) e).restrict fun _ hs ↦ by
      rw [ContMDiffSection.mem_compactlySupported, tsupport_ofTransContinuousLinearEquiv]
      exact ContMDiffSection.mem_compactlySupported.1 hs) ∘ₗ
      (ofCompactlySupported (I.transContinuousLinearEquiv e) F V).symm.toLinearMap

/-- A bundle test for the model `I.transContinuousLinearEquiv e` is a bundle test for `I`, with the
same values, as a continuous linear map for the test topologies. -/
def ofTransContinuousLinearEquivCLM :
    BundleTest (I.transContinuousLinearEquiv e) F V →L[ℝ] BundleTest I F V where
  toLinearMap := ofTransContinuousLinearEquivₗ e
  cont := by
    let := frameTopology (I := I.transContinuousLinearEquiv e) (n := ∞)
      (fun x : M ↦ trivializationAt F V x)
      (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) fun _ ↦ subset_rfl
    let := frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x)
      (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) fun _ ↦ subset_rfl
    refine (continuous_iff_continuous_comp (ofTransContinuousLinearEquivₗ e)).2 fun K ↦ ?_
    have hP := ContMDiffSection.continuous_ofTransContinuousLinearEquiv_frameTopology (I := I)
      (n := ∞) e
      (fun x : M ↦ trivializationAt F V x)
      (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) fun _ ↦ subset_rfl
    -- It sends the stage of tests supported in `K` into the stage of tests supported in `K`.
    exact ((BundleTest.continuous_ofSupportedIn (I := I) (F := F) (V := V) K).comp
      ((hP.comp continuous_subtypeVal).subtype_mk fun s ↦ by
        rw [Function.comp_apply, ContMDiffSection.mem_supportedIn,
          tsupport_ofTransContinuousLinearEquiv, ← ContMDiffSection.mem_supportedIn]
        exact s.property)).congr
        fun _ ↦ BundleTest.ext fun _ ↦ by
          simp [ofTransContinuousLinearEquivₗ, LinearMap.restrict_apply]

@[simp]
theorem ofTransContinuousLinearEquivCLM_apply (s : BundleTest (I.transContinuousLinearEquiv e) F V)
    (x : M) : ofTransContinuousLinearEquivCLM e s x = s x := by
  simp [ofTransContinuousLinearEquivCLM, ofTransContinuousLinearEquivₗ, LinearMap.restrict_apply]

end TauCeti.BundleTest
