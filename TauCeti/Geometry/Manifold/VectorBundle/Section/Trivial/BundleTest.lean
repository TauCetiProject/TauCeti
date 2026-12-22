/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial.Topology

/-!
# Smooth maps as bundle tests of the trivial bundle

The bundle tests `TauCeti.BundleTest I F (Bundle.Trivial M F)` of the trivial bundle with fibre `F`
are the compactly supported smooth maps `M → F`. On a compact manifold every smooth map has compact
support, so they are all the smooth maps `M → F`
(`TauCeti.BundleTest.contMDiffMapEquiv`). Through this identification, operators on the smooth
maps `M → F`, such as pseudodifferential operators on a compact manifold, act on bundle tests, and
by transposition on the functionals on bundle tests, which include the distributions on `M`.

For a locally compact model space, the identification is continuous in both directions for the
weak Whitney topology on smooth maps (`TauCeti.BundleTest.continuous_contMDiffMapEquiv`,
`TauCeti.BundleTest.continuous_contMDiffMapEquiv_symm`): both are checked on the fixed-support
stages of the test topology, whose frame topology maps continuously to the weak Whitney topology
of smooth maps and back. On a compact manifold, reading bundle tests as continuous maps is
continuous for the sup norm on `C(M, F)`
(`TauCeti.BundleTest.toContinuousMapCLM`).
Composed with `ContinuousLinearMap.continuousMapIntegralCLM`, the sup-norm reading makes the
pairings `s ↦ ∫ x, B (s x) (g x) ∂μ` of tests with integrable weights continuous.
Postcomposition with a continuous linear map of the fibres acts continuously on bundle tests
(`TauCeti.BundleTest.postcompCLM`), for instance the inclusion of real tests into complex ones.

On any manifold, bundle tests of the trivial bundle are continuous maps
(`TauCeti.BundleTest.continuous`), and every smooth compactly supported map is one
(`TauCeti.BundleTest.ofHasCompactSupport`).

## Main declarations

* `TauCeti.BundleTest.ofHasCompactSupport`: a smooth compactly supported map `M → F` as a bundle
  test of the trivial bundle, keeping the values.
* `TauCeti.BundleTest.contMDiffMapEquiv`: on a compact manifold, the real-linear identification of
  the bundle tests of the trivial bundle with fibre `F` with the smooth maps `M → F`, which keeps
  the values (`TauCeti.BundleTest.contMDiffMapEquiv_apply`,
  `TauCeti.BundleTest.contMDiffMapEquiv_symm_apply`).
* `TauCeti.BundleTest.continuous_contMDiffMapEquiv`,
  `TauCeti.BundleTest.continuous_contMDiffMapEquiv_symm`: the identification is continuous in both
  directions.
* `TauCeti.BundleTest.toContinuousMapCLM`: on a compact manifold, bundle tests as continuous
  maps, a continuous linear map into `C(M, F)`.
* `TauCeti.BundleTest.postcompCLM`: postcomposition of bundle tests with a continuous linear map
  `F →L[ℝ] F'`.
-/

public noncomputable section

open Bundle ContMDiffSection
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace TauCeti.BundleTest

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

variable (I M F) in
/-- **Smooth maps on a compact manifold are bundle tests.** On a compact manifold `M`, the bundle
tests of the trivial bundle with fibre `F`, its compactly supported smooth sections, are exactly
the smooth maps `M → F`, keeping the values: the identification of smooth sections of the trivial
bundle with smooth maps (`ContMDiffSection.trivialEquiv`), restricted to compactly supported
sections. -/
def contMDiffMapEquiv : BundleTest I F (Bundle.Trivial M F) ≃ₗ[ℝ] C^∞⟮I, M; 𝓘(ℝ, F), F⟯ where
  toFun s := trivialEquiv ((ofCompactlySupported I F _).symm s).val
  invFun f := ofCompactlySupported I F _
    ⟨trivialEquiv.symm f, by simp [compactlySupported_eq_top]⟩
  map_add' _ _ := ContMDiffMap.ext fun _ ↦ by simp
  map_smul' _ _ := ContMDiffMap.ext fun _ ↦ by simp
  left_inv _ := BundleTest.ext fun _ ↦ by simp
  right_inv _ := ContMDiffMap.ext fun _ ↦ by simp

@[simp]
theorem contMDiffMapEquiv_apply (s : BundleTest I F (Bundle.Trivial M F)) (x : M) :
    contMDiffMapEquiv I M F s x = s x :=
  trivialEquiv_apply _ x

@[simp]
theorem contMDiffMapEquiv_symm_apply (f : C^∞⟮I, M; 𝓘(ℝ, F), F⟯) (x : M) :
    (contMDiffMapEquiv I M F).symm f x = f x :=
  trivialEquiv_symm_apply f x

section HasCompactSupport

omit [CompactSpace M] in
/-- On any manifold, a bundle test of the trivial bundle with fibre `F` is continuous as a map
`M → F`. -/
@[fun_prop]
protected theorem continuous (s : BundleTest I F (Bundle.Trivial M F)) : Continuous fun x ↦ s x :=
  (trivialEquiv ((ofCompactlySupported I F _).symm s).val).contMDiff.continuous.congr
    fun x ↦ by simp

omit [CompactSpace M] in
variable (I) in
/-- On any manifold, a smooth compactly supported map `f : M → F` as a bundle test of the trivial
bundle with fibre `F`, keeping the values (`TauCeti.BundleTest.ofHasCompactSupport_apply`). -/
def ofHasCompactSupport (f : C^∞⟮I, M; 𝓘(ℝ, F), F⟯) (hf : HasCompactSupport f) :
    BundleTest I F (Bundle.Trivial M F) :=
  ofCompactlySupported I F _
    ⟨trivialEquiv.symm f, mem_compactlySupported.2 <|
      hf.of_isClosed_subset (ContMDiffSection.isClosed_tsupport _) <| by
        rw [tsupport_def]
        exact closure_mono fun x hx ↦ by simpa using hx⟩

omit [CompactSpace M] in
@[simp]
theorem ofHasCompactSupport_apply (f : C^∞⟮I, M; 𝓘(ℝ, F), F⟯) (hf : HasCompactSupport f)
    (x : M) : ofHasCompactSupport I f hf x = f x := by
  simp [ofHasCompactSupport]

end HasCompactSupport

section Topology

/-- Reading bundle tests of the trivial bundle as continuous maps, as a linear map. -/
private def toContinuousMapₗ : BundleTest I F (Bundle.Trivial M F) →ₗ[ℝ] C(M, F) where
  toFun s := ContinuousMap.ofClass (contMDiffMapEquiv I M F s)
  map_add' s t := ContinuousMap.ext fun x ↦ by simp
  map_smul' a s := ContinuousMap.ext fun x ↦ by simp

variable [IsManifold I ∞ M] [LocallyCompactSpace E]

/-- On a compact manifold, reading a smooth map `M → F` as a bundle test is continuous for the
weak Whitney topology on smooth maps. -/
theorem continuous_contMDiffMapEquiv_symm : Continuous (contMDiffMapEquiv I M F).symm := by
  let := frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F (Bundle.Trivial M F) x)
    (fun x ↦ ⟨_, (trivializationAt F (Bundle.Trivial M F) x).open_baseSet⟩) fun _ ↦ subset_rfl
  refine ((continuous_ofSupportedIn (I := I) (F := F) (V := Bundle.Trivial M F) ⊤).comp
    (continuous_trivialEquiv_symm_frameTopology.subtype_mk fun f ↦
      mem_supportedIn.2 (by simp))).congr fun f ↦ BundleTest.ext fun x ↦ ?_
  simp only [contMDiffMapEquiv_symm_apply, Function.comp_apply, coe_ofCompactlySupported,
    ofSupportedIn_apply, trivialEquiv_symm_apply]

/-- On a compact manifold, reading a bundle test of the trivial bundle as a smooth map `M → F` is
continuous for the weak Whitney topology on smooth maps. -/
theorem continuous_contMDiffMapEquiv : Continuous (contMDiffMapEquiv I M F) := by
  let := frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F (Bundle.Trivial M F) x)
    (fun x ↦ ⟨_, (trivializationAt F (Bundle.Trivial M F) x).open_baseSet⟩) fun _ ↦ subset_rfl
  refine (continuous_iff_continuous_comp (contMDiffMapEquiv I M F).toLinearMap).2 fun K ↦
    (continuous_trivialEquiv_frameTopology.comp continuous_subtypeVal).congr fun s ↦
      ContMDiffMap.ext fun x ↦ ?_
  simp [ofSupportedIn_apply]

variable (I M F) in
/-- On a compact manifold, the bundle tests of the trivial bundle with fibre `F` are continuous
maps `M → F`, continuously for the sup norm on `C(M, F)`. -/
def toContinuousMapCLM : BundleTest I F (Bundle.Trivial M F) →L[ℝ] C(M, F) where
  toLinearMap := toContinuousMapₗ
  cont := by
    refine (ContMDiffMap.forgetManifoldWeakWhitney.continuous.comp
      (continuous_contMDiffMapEquiv (I := I) (M := M) (F := F))).congr fun s ↦
        ContinuousMap.ext fun x ↦ ?_
    exact ContMDiffMap.forgetManifoldWeakWhitney_apply (contMDiffMapEquiv I M F s) x

@[simp]
theorem toContinuousMapCLM_apply (s : BundleTest I F (Bundle.Trivial M F)) (x : M) :
    toContinuousMapCLM I M F s x = s x :=
  contMDiffMapEquiv_apply s x

end Topology

section Postcomp

/-- `L` as a smooth map, typed as `ContMDiffMap.comp` expects: Mathlib's coercion unfolds to an
anonymous subtype constructor, which the `ContMDiffMap` lemmas do not match. -/
private def smoothMap (L : F →L[ℝ] F') : C^∞⟮𝓘(ℝ, F), F; 𝓘(ℝ, F'), F'⟯ := L

private theorem smoothMap_apply (L : F →L[ℝ] F') (v : F) : smoothMap L v = L v :=
  (rfl)

/-- Postcomposition of bundle tests of trivial bundles with `L : F →L[ℝ] F'`. -/
private def postcompFun (L : F →L[ℝ] F') (s : BundleTest I F (Bundle.Trivial M F)) :
    BundleTest I F' (Bundle.Trivial M F') :=
  (contMDiffMapEquiv I M F').symm ((smoothMap L).comp (contMDiffMapEquiv I M F s))

private theorem postcompFun_apply (L : F →L[ℝ] F') (s : BundleTest I F (Bundle.Trivial M F))
    (x : M) : postcompFun L s x = L (s x) := by
  rw [postcompFun, contMDiffMapEquiv_symm_apply, ContMDiffMap.comp_apply, smoothMap_apply,
    contMDiffMapEquiv_apply]

/-- Postcomposition of bundle tests of trivial bundles with `L : F →L[ℝ] F'`, as a linear map. -/
private def postcompₗ (L : F →L[ℝ] F') :
    BundleTest I F (Bundle.Trivial M F) →ₗ[ℝ] BundleTest I F' (Bundle.Trivial M F') where
  toFun := postcompFun L
  map_add' s t := BundleTest.ext fun x ↦ by simp [postcompFun_apply]
  map_smul' a s := BundleTest.ext fun x ↦ by simp [postcompFun_apply]

private theorem postcompₗ_apply (L : F →L[ℝ] F') (s : BundleTest I F (Bundle.Trivial M F))
    (x : M) : postcompₗ L s x = L (s x) :=
  postcompFun_apply L s x

variable [IsManifold I ∞ M] [LocallyCompactSpace E]

variable (I M) in
/-- On a compact manifold, postcomposition `s ↦ L ∘ s` of the bundle tests of the trivial bundle
with fibre `F` with a continuous linear map `L : F →L[ℝ] F'`, as a continuous linear map to the
bundle tests of the trivial bundle with fibre `F'`. -/
def postcompCLM (L : F →L[ℝ] F') :
    BundleTest I F (Bundle.Trivial M F) →L[ℝ] BundleTest I F' (Bundle.Trivial M F') where
  toLinearMap := postcompₗ L
  cont := continuous_contMDiffMapEquiv_symm.comp
    ((ContMDiffMap.continuous_postcomp_manifoldWeakWhitney (smoothMap L)).comp
      continuous_contMDiffMapEquiv)

@[simp]
theorem postcompCLM_apply (L : F →L[ℝ] F') (s : BundleTest I F (Bundle.Trivial M F)) (x : M) :
    postcompCLM I M L s x = L (s x) :=
  postcompₗ_apply L s x

end Postcomp

end TauCeti.BundleTest
