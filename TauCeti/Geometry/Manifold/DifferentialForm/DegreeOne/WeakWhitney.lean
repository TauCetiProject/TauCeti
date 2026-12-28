/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.LocalFamily

/-!
# The weak Whitney topology on smooth one-forms

A smooth one-form `α` on a manifold `M` with values in a normed space `F` is a smooth function
`v ↦ α v` on the tangent bundle `TM`, linear on the fibres
(`TauCeti.SmoothForm.tangentBundleMap`). The **weak Whitney topology** on smooth one-forms
(`TauCeti.SmoothForm.weakWhitneyTopology`) is the topology induced by the weak Whitney topology on
smooth functions `TM → F`: a family of one-forms converges when the functions on `TM` converge with
all their coordinate derivatives, uniformly on compact sets. Since the functions are linear on the
fibres, this is uniform convergence on compact subsets of `M` of all derivatives of the coefficients
of the forms, the `C^∞` topology.

For a finite-dimensional `M` the value `α v` is jointly continuous in `α` and `v`
(`TauCeti.SmoothForm.continuous_eval_weakWhitney`), and pullback along a smooth map is continuous
(`TauCeti.SmoothForm.continuous_mpullback_weakWhitney`), because it is composition with the tangent
map.

Like the weak Whitney topology on maps, this topology is not a global instance: it is available
after `open scoped TauCeti.ManifoldWeakWhitney`.

## Main definitions

* `TauCeti.SmoothForm.tangentBundleMap`: a smooth one-form as a smooth function on the tangent
  bundle.
* `TauCeti.SmoothForm.weakWhitneyTopology`: the weak Whitney topology on smooth one-forms.

## Main results

* `TauCeti.SmoothForm.isEmbedding_tangentBundleMap`: one-forms are a subspace of the smooth
  functions on the tangent bundle.
* `TauCeti.SmoothForm.continuous_eval_weakWhitney`: joint continuity of evaluation.
* `TauCeti.SmoothForm.continuous_sub_weakWhitney`: subtraction is continuous.
* `TauCeti.SmoothForm.continuous_mpullback_weakWhitney`: pullback is continuous.
* `TauCeti.SmoothForm.tendsto_weakWhitney_of_eventually_contMDiffAt`: convergence of one-forms given
  near every point by a jointly smooth family.

## References

* M. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 2, §1 (the weak topology on smooth maps).
-/

public section

noncomputable section

open Bundle Function Topology
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace TauCeti.SmoothForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth one-form as a smooth function on the tangent bundle, `v ↦ α v`. -/
def tangentBundleMap (α : SmoothForm I M F 1) : C^∞⟮I.tangent, TangentBundle I M; 𝓘(ℝ, F), F⟯ where
  val v := α.val v.proj ![v.snd]
  property := by
    have h := ContMDiff.clm_bundle_apply (E₂ := Trivial M F)
      (v := fun v : TangentBundle I M ↦ v.snd)
      ((degreeOneEquiv α).contMDiff.comp (contMDiff_proj (TangentSpace I))) contMDiff_id
    exact fun v ↦ ((contMDiffAt_totalSpace_iff.1 (h v)).2).congr_of_eventuallyEq
      (.of_forall fun w ↦ (degreeOneEquiv_apply_apply_vec α w.proj w.snd).symm)

@[simp]
theorem tangentBundleMap_apply (α : SmoothForm I M F 1) (v : TangentBundle I M) :
    tangentBundleMap α v = α.val v.proj ![v.snd] :=
  (rfl)

/-- The function on the tangent bundle of a difference of one-forms is the difference of the
functions. -/
@[simp]
theorem tangentBundleMap_sub (α β : SmoothForm I M F 1) :
    tangentBundleMap (α - β) = tangentBundleMap α - tangentBundleMap β :=
  ContMDiffMap.ext fun _ ↦ rfl

/-- A smooth one-form is determined by its function on the tangent bundle. -/
theorem tangentBundleMap_injective :
    Injective (tangentBundleMap : SmoothForm I M F 1 → _) := fun α β h ↦ by
  refine degreeOneEquiv.injective (ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_)
  simpa using DFunLike.congr_fun h (⟨x, v⟩ : TangentBundle I M)

/-- The function on the tangent bundle of a pullback `f^*α` is that of `α` composed with the tangent
map of `f`. -/
theorem tangentBundleMap_mpullback {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' ∞ M'] {f : M → M'} (hf : ContMDiff I I' ∞ f) (α : SmoothForm I' M' F 1) :
    tangentBundleMap (mpullback f hf α) =
      (tangentBundleMap α).comp ⟨tangentMap I I' f, hf.contMDiff_tangentMap (by simp)⟩ :=
  ContMDiffMap.ext fun v ↦ mpullback_apply_one f hf α v.proj v.snd

/-- The **weak Whitney topology** on smooth one-forms: the topology induced by the weak Whitney
topology on the smooth functions `v ↦ α v` on the tangent bundle. It is a scoped instance in the
namespace `TauCeti.ManifoldWeakWhitney`. -/
@[instance_reducible]
def weakWhitneyTopology : TopologicalSpace (SmoothForm I M F 1) :=
  .induced tangentBundleMap inferInstance

scoped[TauCeti.ManifoldWeakWhitney] attribute [instance 1100]
  TauCeti.SmoothForm.weakWhitneyTopology

/-- Smooth one-forms are a subspace of the smooth functions on the tangent bundle. -/
theorem isEmbedding_tangentBundleMap :
    IsEmbedding (tangentBundleMap : SmoothForm I M F 1 → _) :=
  ⟨⟨rfl⟩, tangentBundleMap_injective⟩

/-- The weak Whitney topology on smooth one-forms is Hausdorff. -/
theorem t2Space_weakWhitney : T2Space (SmoothForm I M F 1) :=
  isEmbedding_tangentBundleMap.t2Space

scoped[TauCeti.ManifoldWeakWhitney] attribute [instance]
  TauCeti.SmoothForm.t2Space_weakWhitney

/-- **Evaluation of one-forms is jointly continuous** in the form and the tangent vector. -/
theorem continuous_eval_weakWhitney [LocallyCompactSpace E] :
    Continuous fun q : SmoothForm I M F 1 × TangentBundle I M ↦ q.1.val q.2.proj ![q.2.snd] :=
  ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp
    (isEmbedding_tangentBundleMap.continuous.prodMap continuous_id)

/-- **Subtraction of one-forms is jointly continuous.** -/
theorem continuous_sub_weakWhitney :
    Continuous fun p : SmoothForm I M F 1 × SmoothForm I M F 1 ↦ p.1 - p.2 := by
  refine isEmbedding_tangentBundleMap.isInducing.continuous_iff.2 ?_
  simp only [comp_def, tangentBundleMap_sub]
  exact ContMDiffMap.continuous_sub_manifoldWeakWhitney.comp
    (isEmbedding_tangentBundleMap.continuous.prodMap isEmbedding_tangentBundleMap.continuous)

/-- **Pullback of one-forms along a smooth map is continuous**: it is composition with the tangent
map. -/
theorem continuous_mpullback_weakWhitney {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' ∞ M'] [LocallyCompactSpace E] [LocallyCompactSpace E']
    {f : M → M'} (hf : ContMDiff I I' ∞ f) :
    Continuous (mpullback f hf : SmoothForm I' M' F 1 → SmoothForm I M F 1) := by
  refine isEmbedding_tangentBundleMap.isInducing.continuous_iff.2 ?_
  simp only [comp_def, tangentBundleMap_mpullback]
  exact ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
    (isEmbedding_tangentBundleMap.continuous.prodMk continuous_const)

open Filter in
/-- **Convergence of one-forms given by local smooth families.** Let `c : X → P` tend to `p₀` along
`l`. Suppose that every point `x₀` of `M` has a neighbourhood `W` on which the one-forms `s a`, for
`a` eventually along `l`, are the members `f (c a)`, and `s₀` is the member `f p₀`, of a family `f`
of forms which is jointly smooth near `(p₀, x₀)`. Then `s a` tends to `s₀` along `l`. -/
theorem tendsto_weakWhitney_of_eventually_contMDiffAt [LocallyCompactSpace E]
    {E' H' P : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P]
    {X : Type*} {l : Filter X} {s : X → SmoothForm I M F 1} {s₀ : SmoothForm I M F 1}
    {c : X → P} {p₀ : P} (hc : Tendsto c l (𝓝 p₀))
    (h : ∀ x₀ : M, ∃ f : P → RoughForm I M F 1,
      (∀ᶠ z in 𝓝 (p₀, x₀), ContMDiffAt (I'.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) ∞
        (fun z : P × M ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F)
          (E := fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M F x) z.2 (f z.1 z.2)) z) ∧
      ∃ W ∈ 𝓝 x₀, (∀ x ∈ W, s₀.val x = f p₀ x) ∧ ∀ᶠ a in l, ∀ x ∈ W, (s a).val x = f (c a) x) :
    Tendsto s l (𝓝 s₀) := by
  refine isEmbedding_tangentBundleMap.isInducing.tendsto_nhds_iff.2 <|
    ContMDiffMap.tendsto_manifoldWeakWhitney_of_eventually_contMDiffAt (I' := I') hc fun v₀ ↦ ?_
  obtain ⟨f, hf, W, hW, hW₀, hWl⟩ := h v₀.proj
  have hπ : Continuous (TotalSpace.proj : TangentBundle I M → M) :=
    (contMDiff_proj (n := ∞) (IB := I) (TangentSpace I)).continuous
  refine ⟨fun p v ↦ f p v.proj ![v.snd], ?_, _, hπ.continuousAt.preimage_mem_nhds hW,
    fun v hv ↦ ?_, hWl.mono fun a ha v hv ↦ ?_⟩
  · -- The value on tangent vectors of a jointly smooth family of forms is jointly smooth.
    have hlim : ContinuousAt (fun z : P × TangentBundle I M ↦ (z.1, z.2.proj)) (p₀, v₀) :=
      (continuous_fst.prodMk (hπ.comp continuous_snd)).continuousAt
    filter_upwards [hlim.eventually hf] with z hz
    have hb : ContMDiffAt (I'.prod I.tangent) (I'.prod I) ∞
        (fun z : P × TangentBundle I M ↦ (z.1, z.2.proj)) z :=
      contMDiffAt_fst.prodMk ((contMDiff_proj (TangentSpace I) _).comp z contMDiffAt_snd)
    have hL : ContMDiffAt (I'.prod I.tangent) (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
        (fun z : P × TangentBundle I M ↦ TotalSpace.mk' (E →L[ℝ] F)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M F x) z.2.proj
          ((f z.1).evalL z.2.proj)) z :=
      (contMDiffAt_sectionAlong_ofSubsingleton_iff (V := Trivial M F)
        (b := fun z : P × TangentBundle I M ↦ z.2.proj)
        (α := fun z ↦ (f z.1).evalL z.2.proj)).1 <|
          (hz.comp z hb).congr_of_eventuallyEq (.of_forall fun w ↦ by simp)
    have h := hL.clm_bundle_apply (E₂ := Trivial M F)
      (v := fun z : P × TangentBundle I M ↦ z.2.snd) contMDiffAt_snd
    exact ((contMDiffAt_totalSpace_iff.1 h).2).congr_of_eventuallyEq
      (.of_forall fun w ↦ by simp [Function.uncurry_def])
  · simp [hW₀ _ hv]
  · simp [ha _ hv]

end TauCeti.SmoothForm
