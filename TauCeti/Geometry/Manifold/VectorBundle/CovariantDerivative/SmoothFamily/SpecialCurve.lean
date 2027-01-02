/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SmoothFamily
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.SectionTopology
import TauCeti.Analysis.Calculus.SpecialCurve
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Existence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SmoothFamily.Finite
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompletelyMetrizable
import TauCeti.Geometry.Manifold.VectorBundle.Section.SmoothCurve

/-!
# Continuity in metrics and connections is tested on smooth one-parameter families

Let `M` be a compact manifold without boundary and `V → M` a smooth vector bundle of finite rank.
Let `g_y` be Riemannian metrics on `M`, `h_y` metrics on `V` and `∇^y` connections on `V` that
depend on a parameter `y` in a topological space `Y` and are continuous at `y₀` in the `C^∞`
topology: the metrics as sections of the bundles of symmetric bilinear forms, and the connections in
the sense that `∇^y_X σ` is continuous in `y` at `y₀` for all smooth `X` and `σ`. This file shows
that the continuity at `y₀` of any function `f` on `Y` can be tested on *smooth* families of metrics
and connections indexed by the real line
(`TauCeti.Manifold.continuousAt_of_forall_smoothFamily`). It is enough that
`f (k (τⱼ)) → f y₀` whenever `τⱼ → 0` and

`g_s = (1 - θ_s) g_{y₀} + θ_s g_{k s}`, `h_s = (1 - θ_s) h_{y₀} + θ_s h_{k s}`,
`∇^s = (1 - θ_s) ∇^{y₀} + θ_s ∇^{k s}`

are jointly smooth in `s ∈ ℝ` and the point of `M`, for points `k s` of `Y` and weights
`θ_s ∈ [0, 1]` with `θ_0 = 0` and `θ_{τⱼ} = 1`. These families take the values of the given data at
`y₀` and `k (τⱼ)` at the times `0` and `τⱼ`. Every condition on the data that is preserved by convex
combinations, such as the invariance of `h` under a complex structure or the complex linearity of
`∇`, holds at all times.

So a theorem on quantities determined by a metric and a connection that is known when these vary
smoothly with a real parameter extends to families that are only continuous in a parameter from any
topological space. No formula for the quantity in terms of `g`, `h` and `∇` is needed. For
quantities determined by the metrics alone there is the same statement without connections
(`TauCeti.Manifold.continuousAt_of_forall_smoothMetricFamily`).

The proof applies the special curve lemma in the form `TauCeti.continuousAt_of_forall_curve` to the
product of the spaces of sections in which `g_y`, `h_y` and finitely many of the sections `∇^y_X σ`
lie. Over a compact manifold these spaces are metrizable, curves in them that are differentiable to
all orders are jointly smooth (`ContMDiffSection.contMDiff_totalSpace_of_tendsto_slope`), and
finitely many pairs `(X, σ)` determine whether a family of connections is smooth
(`TauCeti.Manifold.exists_forall_isSmoothConnectionFamily_iff`).

## Main results

* `TauCeti.Manifold.continuousAt_of_forall_smoothMetricFamily`: continuity in metrics on `M` and on
  a bundle is tested on smooth one-parameter families.
* `TauCeti.Manifold.continuousAt_of_forall_smoothFamily`: continuity in metrics and connections is
  tested on smooth one-parameter families.

## References

* A. Kriegl and P. W. Michor, *The Convenient Setting of Global Analysis*, Mathematical Surveys
  and Monographs 53, AMS, 1997, §2.8 (the special curve lemma).
-/

public section

open Bundle CovariantDerivative Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
/-- If the symmetric sections of convex combinations of metrics form a curve that is differentiable
to all orders in the `C^∞` topology, then the metrics are jointly smooth. -/
private theorem contMDiff_convexCombination_inner {ι : Type*}
    (e : ι → Trivialization (symmetricBilinearMaps ℝ F ℝ)
      (π (symmetricBilinearMaps ℝ F ℝ) (fun x ↦ symmetricBilinearMaps ℝ (V x) ℝ)))
    [∀ i, MemTrivializationAtlas (e i)]
    (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) (hcover : ∀ x, ∃ i, x ∈ U i)
    {h₀ : ContMDiffRiemannianMetric I ∞ F V} {h : ℝ → ContMDiffRiemannianMetric I ∞ F V}
    {θ : ℝ → unitInterval}
    {c : ℕ → ℝ → Cₛ^∞⟮I; symmetricBilinearMaps ℝ F ℝ, fun x ↦ symmetricBilinearMaps ℝ (V x) ℝ⟯}
    (hc₀ : ∀ s, c 0 s = AffineMap.lineMap h₀.toSymmetricSection (h s).toSymmetricSection (θ s : ℝ))
    (hc : letI := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
      ∀ j t, Tendsto (slope (c j) t) (𝓝[≠] t) (𝓝 (c (j + 1) t))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      fun q : ℝ × M ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun x ↦ V x →L[ℝ] V x →L[ℝ] ℝ) q.2
        ((h₀.convexCombination (h q.1) (θ q.1)).inner q.2) := by
  have h' (s : ℝ) : c 0 s = (h₀.convexCombination (h s) (θ s)).toSymmetricSection := by
    rw [hc₀, ContMDiffRiemannianMetric.toSymmetricSection_convexCombination,
      AffineMap.lineMap_apply_module]
  have := contMDiff_symmetricBilinearMaps_iff.1
    (ContMDiffSection.contMDiff_totalSpace_of_tendsto_slope e U hU hcover hc)
  simpa only [h', ContMDiffRiemannianMetric.coe_toSymmetricSection_apply] using this

/-- **Continuity in metrics and connections is tested on smooth one-parameter families.** On a
compact manifold `M` without boundary, let the Riemannian metrics `g y` on `M`, the metrics `h y` on
a bundle `V` and the connections `cov y` on `V` be continuous in `y` at `y₀`, in the `C^∞` topology
of covering families of smooth frames. Then a function `f` of `y` is continuous at `y₀` if
`f (k (τⱼ)) → f y₀` for all times `τⱼ → 0`, points `k s` and weights `θ s ∈ [0, 1]`, `s ∈ ℝ`, with
`θ 0 = 0` and `θ (τⱼ) = 1`, such that the convex combinations of the data at `y₀` and at `k s` with
the weights `1 - θ s` and `θ s` are jointly smooth in `s` and the point of `M`. -/
theorem continuousAt_of_forall_smoothFamily [CompactSpace M] [T2Space M]
    {Y : Type*} [TopologicalSpace Y] {y₀ : Y}
    {g : Y → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    {h : Y → ContMDiffRiemannianMetric I ∞ F V}
    {cov : Y → CovariantDerivative I F V} [∀ y, ContMDiffCovariantDerivative (cov y) ∞]
    {ι₁ : Type*} (e₁ : ι₁ → Trivialization (symmetricBilinearMaps ℝ E ℝ)
      (π (symmetricBilinearMaps ℝ E ℝ)
        (fun x : M ↦ symmetricBilinearMaps ℝ (TangentSpace I x) ℝ)))
    [∀ i, MemTrivializationAtlas (e₁ i)]
    (U₁ : ι₁ → Opens M) (hU₁ : ∀ i, (U₁ i : Set M) ⊆ (e₁ i).baseSet) (hcover₁ : ∀ x, ∃ i, x ∈ U₁ i)
    {ι₂ : Type*} (e₂ : ι₂ → Trivialization (symmetricBilinearMaps ℝ F ℝ)
      (π (symmetricBilinearMaps ℝ F ℝ) (fun x ↦ symmetricBilinearMaps ℝ (V x) ℝ)))
    [∀ i, MemTrivializationAtlas (e₂ i)]
    (U₂ : ι₂ → Opens M) (hU₂ : ∀ i, (U₂ i : Set M) ⊆ (e₂ i).baseSet) (hcover₂ : ∀ x, ∃ i, x ∈ U₂ i)
    {ι₃ : Type*} (e₃ : ι₃ → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e₃ i)]
    (U₃ : ι₃ → Opens M) (hU₃ : ∀ i, (U₃ i : Set M) ⊆ (e₃ i).baseSet) (hcover₃ : ∀ x, ∃ i, x ∈ U₃ i)
    (hg : letI := ContMDiffRiemannianMetric.frameTopology I ∞ e₁ U₁ hU₁; ContinuousAt g y₀)
    (hh : letI := ContMDiffRiemannianMetric.frameTopology I ∞ e₂ U₂ hU₂; ContinuousAt h y₀)
    (hcov : letI := ContMDiffSection.frameTopology (I := I) (n := ∞) e₃ U₃ hU₃
      ∀ (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (σ : Cₛ^∞⟮I; F, V⟯),
        ContinuousAt (fun y ↦ (cov y).alongVectorField X σ) y₀)
    {W : Type*} [TopologicalSpace W] {f : Y → W}
    (hf : ∀ (τ : ℕ → ℝ) (k : ℝ → Y) (θ : ℝ → unitInterval), Tendsto τ atTop (𝓝 0) → θ 0 = 0 →
      (∀ j, θ (τ j) = 1) →
      ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) q.2
          (((g y₀).convexCombination (g (k q.1)) (θ q.1)).inner q.2)) →
      ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
          (E := fun x ↦ V x →L[ℝ] V x →L[ℝ] ℝ) q.2
          (((h y₀).convexCombination (h (k q.1)) (θ q.1)).inner q.2)) →
      IsSmoothConnectionFamily 𝓘(ℝ, ℝ)
        (fun s ↦ (cov (k s)).affineCombination (cov y₀) fun _ ↦ (θ s : ℝ)) →
      Tendsto (fun j ↦ f (k (τ j))) atTop (𝓝 (f y₀))) :
    ContinuousAt f y₀ := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let := ContMDiffSection.frameTopology (I := I) (n := ∞) e₁ U₁ hU₁
  have := ContMDiffSection.isTopologicalAddGroup_frameTopology (I := I) (n := ∞) e₁ U₁ hU₁
  have := ContMDiffSection.continuousSMul_frameTopology (I := I) (n := ∞) e₁ U₁ hU₁
  have := ContMDiffSection.metrizableSpace_frameTopology (I := I) (n := ∞) e₁ U₁ hU₁ hcover₁
  let := ContMDiffSection.frameTopology (I := I) (n := ∞) e₂ U₂ hU₂
  have := ContMDiffSection.isTopologicalAddGroup_frameTopology (I := I) (n := ∞) e₂ U₂ hU₂
  have := ContMDiffSection.continuousSMul_frameTopology (I := I) (n := ∞) e₂ U₂ hU₂
  have := ContMDiffSection.metrizableSpace_frameTopology (I := I) (n := ∞) e₂ U₂ hU₂ hcover₂
  let := ContMDiffSection.frameTopology (I := I) (n := ∞) e₃ U₃ hU₃
  have := ContMDiffSection.isTopologicalAddGroup_frameTopology (I := I) (n := ∞) e₃ U₃ hU₃
  have := ContMDiffSection.continuousSMul_frameTopology (I := I) (n := ∞) e₃ U₃ hU₃
  have := ContMDiffSection.metrizableSpace_frameTopology (I := I) (n := ∞) e₃ U₃ hU₃ hcover₃
  obtain ⟨N, K, X, w, hXw⟩ := exists_forall_isSmoothConnectionFamily_iff I 𝓘(ℝ, ℝ) ℝ F V
  -- The metrics and the sections `∇_{X_a} w_k` form a point of a product of spaces of sections.
  refine continuousAt_of_forall_curve
    (z := fun y ↦ ((g y).toSymmetricSection, (h y).toSymmetricSection,
      fun (a : Fin N) (k : Fin K) ↦ (cov y).alongVectorField (X a) (w k)))
    (ContinuousAt.prodMk ((ContMDiffRiemannianMetric.tendsto_frameTopology_iff e₁ U₁ hU₁).1 hg)
      (ContinuousAt.prodMk ((ContMDiffRiemannianMetric.tendsto_frameTopology_iff e₂ U₂ hU₂).1 hh)
        (continuousAt_pi.2 fun a ↦ continuousAt_pi.2 fun k ↦ hcov (X a) (w k))))
    fun τ k θ c hτ hθ₀ hθ₁ hc₀ hc ↦ hf τ k θ hτ hθ₀ hθ₁ ?_ ?_ ((hXw _).2 fun a b ↦ ?_)
  · refine contMDiff_convexCombination_inner e₁ U₁ hU₁ hcover₁ (h := fun s ↦ g (k s))
      (c := fun i s ↦ (c i s).1) (fun s ↦ by rw [hc₀, AffineMap.fst_lineMap]) fun i s ↦ ?_
    exact ((continuous_fst.tendsto _).comp (hc i s)).congr fun t ↦ by simp [slope]
  · refine contMDiff_convexCombination_inner e₂ U₂ hU₂ hcover₂ (h := fun s ↦ h (k s))
      (c := fun i s ↦ (c i s).2.1) (fun s ↦ by rw [hc₀]; simp [AffineMap.lineMap_apply])
      fun i s ↦ ?_
    exact (((continuous_fst.comp continuous_snd).tendsto _).comp (hc i s)).congr fun t ↦ by
      simp [slope]
  · refine (ContMDiffSection.contMDiff_totalSpace_of_tendsto_slope e₃ U₃ hU₃ hcover₃
      (c := fun i s ↦ (c i s).2.2 a b) fun i s ↦ ?_).congr fun q ↦ ?_
    · exact ((((continuous_apply_apply a b).comp
        (continuous_snd.comp continuous_snd)).tendsto _).comp (hc i s)).congr fun t ↦ by
          simp [slope]
    · rw [hc₀, AffineMap.lineMap_apply_module, add_comm]
      simp

/-- **Continuity in metrics is tested on smooth one-parameter families.** On a compact manifold `M`
without boundary, let the Riemannian metrics `g y` on `M` and the metrics `h y` on a bundle `V` be
continuous in `y` at `y₀`, in the `C^∞` topology of covering families of smooth frames. Then a
function `f` of `y` is continuous at `y₀` if `f (k (τⱼ)) → f y₀` for all times `τⱼ → 0`, points
`k s` and weights `θ s ∈ [0, 1]`, `s ∈ ℝ`, with `θ 0 = 0` and `θ (τⱼ) = 1`, such that the convex
combinations of the metrics at `y₀` and at `k s` with the weights `1 - θ s` and `θ s` are jointly
smooth in `s` and the point of `M`. -/
theorem continuousAt_of_forall_smoothMetricFamily [CompactSpace M] [T2Space M]
    {Y : Type*} [TopologicalSpace Y] {y₀ : Y}
    {g : Y → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    {h : Y → ContMDiffRiemannianMetric I ∞ F V}
    {ι₁ : Type*} (e₁ : ι₁ → Trivialization (symmetricBilinearMaps ℝ E ℝ)
      (π (symmetricBilinearMaps ℝ E ℝ)
        (fun x : M ↦ symmetricBilinearMaps ℝ (TangentSpace I x) ℝ)))
    [∀ i, MemTrivializationAtlas (e₁ i)]
    (U₁ : ι₁ → Opens M) (hU₁ : ∀ i, (U₁ i : Set M) ⊆ (e₁ i).baseSet) (hcover₁ : ∀ x, ∃ i, x ∈ U₁ i)
    {ι₂ : Type*} (e₂ : ι₂ → Trivialization (symmetricBilinearMaps ℝ F ℝ)
      (π (symmetricBilinearMaps ℝ F ℝ) (fun x ↦ symmetricBilinearMaps ℝ (V x) ℝ)))
    [∀ i, MemTrivializationAtlas (e₂ i)]
    (U₂ : ι₂ → Opens M) (hU₂ : ∀ i, (U₂ i : Set M) ⊆ (e₂ i).baseSet) (hcover₂ : ∀ x, ∃ i, x ∈ U₂ i)
    (hg : letI := ContMDiffRiemannianMetric.frameTopology I ∞ e₁ U₁ hU₁; ContinuousAt g y₀)
    (hh : letI := ContMDiffRiemannianMetric.frameTopology I ∞ e₂ U₂ hU₂; ContinuousAt h y₀)
    {W : Type*} [TopologicalSpace W] {f : Y → W}
    (hf : ∀ (τ : ℕ → ℝ) (k : ℝ → Y) (θ : ℝ → unitInterval), Tendsto τ atTop (𝓝 0) → θ 0 = 0 →
      (∀ j, θ (τ j) = 1) →
      ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) q.2
          (((g y₀).convexCombination (g (k q.1)) (θ q.1)).inner q.2)) →
      ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
          (E := fun x ↦ V x →L[ℝ] V x →L[ℝ] ℝ) q.2
          (((h y₀).convexCombination (h (k q.1)) (θ q.1)).inner q.2)) →
      Tendsto (fun j ↦ f (k (τ j))) atTop (𝓝 (f y₀))) :
    ContinuousAt f y₀ := by
  -- Add a connection that does not depend on `y`.
  obtain ⟨cov, _⟩ := exists_contMDiffCovariantDerivative (I := I) (F := F) (V := V) (n := ⊤)
    (k := ∞) (by simp)
  have (_ : Y) : ContMDiffCovariantDerivative cov ∞ := ‹_›
  let U₃ (x : M) : Opens M :=
    ⟨(trivializationAt F V x).baseSet, (trivializationAt F V x).open_baseSet⟩
  let := ContMDiffSection.frameTopology (I := I) (n := ∞) (trivializationAt F V) U₃
    fun _ ↦ subset_rfl
  exact continuousAt_of_forall_smoothFamily (cov := fun _ ↦ cov) e₁ U₁ hU₁ hcover₁ e₂ U₂ hU₂ hcover₂
    (trivializationAt F V) U₃ (fun _ ↦ subset_rfl)
    (fun x ↦ ⟨x, FiberBundle.mem_baseSet_trivializationAt' x⟩) hg hh
    (fun _ _ ↦ continuousAt_const)
    fun τ k θ hτ hθ₀ hθ₁ hg' hh' _ ↦ hf τ k θ hτ hθ₀ hθ₁ hg' hh'

end TauCeti.Manifold
