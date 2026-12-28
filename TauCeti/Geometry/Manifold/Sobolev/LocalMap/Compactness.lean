/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.LocalMap.WeakDeriv.Basic
public import TauCeti.Topology.ContinuousMap.Ascoli.Exhaustion
public import TauCeti.Topology.VectorBundle.Riemannian.Basic
import TauCeti.Analysis.Sobolev.Local.Morrey.Equicontinuity
import TauCeti.Geometry.Manifold.MFDeriv.Chart.TangentHom
import TauCeti.Geometry.Manifold.Riemannian.DerivativeBound
import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
import TauCeti.Geometry.Manifold.Sobolev.LocalMap.WeakDeriv.Calculus
import TauCeti.Topology.UniformSpace.Equicontinuity

/-!
# Locally uniform compactness of manifold-valued Sobolev maps

Weak differential bounds in source charts on a surface give equicontinuity on compact sets,
provided the maps have a common compact image there. A smooth Euclidean map injective on the
compact image has bounded differential on it. Apply the local Morrey estimate in Euclidean
space and use the uniformly continuous inverse on the compact image.

On a compact part of a target chart, the `Lᵖ` norm of a tangent-space homomorphism read in a source
chart and in that target chart is bounded by a constant times the `Lᵖ` norm of its Riemannian norm
read in the source chart (`IsCompact.exists_forall_eLpNorm_chartTangentHom_le`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  American Mathematical Society, Theorem 4.1.1 and Theorem B.4.2 with Remark B.4.3.
-/

public section

open Bundle Filter Function IsManifold MeasureTheory Metric Set TopologicalSpace Topology Uniformity
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace TauCeti

section ChartNorm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  {X : Type*} [TopologicalSpace X] [ChartedSpace F X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]

/-- **From Riemannian norms to a target chart.** Let `K` be a compact subset of the target of the
extended chart at `y`. There is a constant `C`, the same for all exponents `p`, such that the
following holds for every source chart `q`, every tangent-space homomorphism `du` along a map `u`
and every measure `μ`. If `du` read in `q` and in the chart at `y` is a.e. strongly measurable for
`μ`, and `u ∘ q.symm` takes almost all points into the part of the chart at `y` over `K`, then the
`Lᵖ(μ)` norm of this reading is at most `C` times that of the Riemannian norm of `du` read in `q`.

Measurability is needed because `eLpNorm` is `∞` on functions that are not a.e. strongly
measurable. -/
theorem _root_.IsCompact.exists_forall_eLpNorm_chartTangentHom_le {K : Set E} (hK : IsCompact K)
    (y : M) (hKe : K ⊆ (extChartAt I y).target) :
    ∃ C : ℝ≥0, ∀ (p : ℝ≥0∞) (q : OpenPartialHomeomorph X F) (u : X → M)
      (du : ∀ x, TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace I (u x)) (μ : Measure F),
      AEStronglyMeasurable (chartTangentHom 𝓘(ℝ, F) I q (chartAt H y) u du) μ →
      (∀ᵐ z ∂μ, u (q.symm z) ∈ (extChartAt I y).source ∩ extChartAt I y ⁻¹' K) →
      eLpNorm (chartTangentHom 𝓘(ℝ, F) I q (chartAt H y) u du) p μ ≤
        C * eLpNorm (fun z ↦ ‖q.sourceChartTangentHom u du z‖) p μ := by
  obtain ⟨C, hC0, hC⟩ := hK.exists_pos_forall_norm_mvfderiv_extChartAt_le y hKe
  refine ⟨C.toNNReal, fun p q u du μ hmeas hμ ↦ ?_⟩
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas (hμ.mono fun z hz ↦ ?_) p
  rw [chartTangentHom_eq_mvfderiv_comp_sourceChartTangentHom, ← extChartAt]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hC _ hz) (Real.le_norm_self _) (norm_nonneg _) hC0.le)

end ChartNorm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

variable {M : Type*} [UniformSpace M] [ChartedSpace H M]
  [I.Boundaryless] [IsManifold I ∞ M] {G : StructureGroupoid ℂ}

variable [FiniteDimensional ℝ E] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Equicontinuity in a source chart.** A family of weakly differentiable maps into a smooth
manifold is equicontinuous on a planar chart domain where its images stay in a common compact
set and the Riemannian norms of its weak differentials have a uniform `Lᵖ` bound, for `p > 2`. -/
theorem equicontinuousOn_sourceChart_of_hasWeakMFDerivOnGroupoid
    {ι : Type*} {u : ι → X → M}
    {du : ∀ i x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace I (u i x)}
    {s : ι → Set X} (hs : ∀ i, IsOpen (s i))
    (hu : ∀ i, HasWeakMFDerivOnGroupoid G 𝓘(ℝ, ℂ) I (u i) (du i) (s i))
    {q : OpenPartialHomeomorph X ℂ} (hq : q ∈ G.maximalAtlas X)
    {Ω : Opens ℂ} (hΩq : (Ω : Set ℂ) ⊆ q.target) (hΩ : ∀ i, MapsTo q.symm Ω (s i))
    {K : Set M} (hK : IsCompact K) (hKmap : ∀ i, MapsTo (u i ∘ q.symm) Ω K)
    {p : ℝ≥0∞} (hp : 2 < p) {B : ℝ≥0}
    (hB : ∀ i, eLpNorm (fun z ↦ ‖q.sourceChartTangentHom (u i) (du i) z‖)
      p (volume.restrict Ω) ≤ B) :
    EquicontinuousOn (fun i ↦ u i ∘ q.symm) Ω := by
  obtain ⟨d, f, hf, hfi, -⟩ := hK.exists_contMDiff_injOn_injective_mfderiv_euclidean (I := I)
  obtain ⟨C, hC0, hC⟩ := hK.exists_pos_bound_norm_mvfderiv
    fun x _ ↦ (hf.of_le (by simp)).contMDiffAt
  lift C to ℝ≥0 using hC0.le
  let D (i : ι) (z : ℂ) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (mvfderiv I f (u i (q.symm z))).comp (q.sourceChartTangentHom (u i) (du i) z)
  have hD (i : ι) : HasWeakFDerivOn volume Ω (f ∘ (u i ∘ q.symm)) (D i) :=
    (hu i).hasWeakFDerivOn_comp_sourceChart (hs i) hq hΩq (hΩ i) hf (by simp)
  have hc (i : ι) : ContinuousOn (f ∘ (u i ∘ q.symm)) Ω :=
    hf.continuous.comp_continuousOn ((hu i).continuousOn.comp
      (q.continuousOn_symm.mono hΩq) (hΩ i))
  have hMeas (i : ι) : AEStronglyMeasurable (D i) (volume.restrict Ω) :=
    (hD i).locallyIntegrableOn_deriv.aestronglyMeasurable
  have hBound (i : ι) : eLpNorm (D i) p (volume.restrict Ω) ≤ ((C * B : ℝ≥0) : ℝ≥0∞) := by
    have hle : ∀ᵐ z ∂volume.restrict Ω, ‖D i z‖ ≤
        (C : ℝ) * ‖‖q.sourceChartTangentHom (u i) (du i) z‖‖ := by
      filter_upwards [self_mem_ae_restrict Ω.isOpen.measurableSet] with z hz
      rw [Real.norm_of_nonneg (norm_nonneg (q.sourceChartTangentHom (u i) (du i) z))]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hC _ (hKmap i hz)) (norm_nonneg _))
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hMeas i) hle p).trans ?_
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (hB i) zero_le
  exact (equicontinuousOn_of_hasWeakFDerivOn_eLpNorm_le hp hc hD hBound).of_injOn_comp
    hK hf.continuous.continuousOn hfi hKmap

/-- Near a fixed point, put both compact image and weak gradient bounds on the same tail. -/
private theorem exists_nhds_eventually_equicontinuousOn_of_hasWeakMFDerivOnGroupoid
    {u : ℕ → X → M}
    {du : ∀ n x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace I (u n x)}
    {U : ℕ → Set X} (hOpen : ∀ n, IsOpen (U n))
    (hu : ∀ n, HasWeakMFDerivOnGroupoid G 𝓘(ℝ, ℂ) I (u n) (du n) (U n))
    (hU : ∀ Q : Set X, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ U n)
    (hImage : ∀ Q : Set X, IsCompact Q →
      ∃ K : Set M, IsCompact K ∧ ∀ᶠ n in atTop, MapsTo (u n) Q K)
    {p : ℝ≥0∞} (hp : 2 < p) (x : X) (hq : chartAt ℂ x ∈ G.maximalAtlas X)
    (hGrad : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) →
      closure (W : Set ℂ) ⊆ (chartAt ℂ x).target → ∃ B : ℝ≥0, ∀ᶠ n in atTop,
        eLpNorm (fun z ↦ ‖(chartAt ℂ x).sourceChartTangentHom (u n) (du n) z‖)
          p (volume.restrict W) ≤ B) :
    ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
      (∃ N : ℕ, EquicontinuousOn (fun n ↦ u (N + n)) O) ∧
      (∃ K : Set M, IsCompact K ∧ ∀ᶠ n in atTop, MapsTo (u n) O K) := by
  let q := chartAt ℂ x
  have hx : x ∈ q.source := mem_chart_source ℂ x
  obtain ⟨r, hr, hrq⟩ := Metric.mem_nhds_iff.1 (q.open_target.mem_nhds (q.map_source hx))
  let W : Opens ℂ := ⟨ball (q x) (r / 2), isOpen_ball⟩
  have hWclosed : closure (W : Set ℂ) ⊆ closedBall (q x) (r / 2) :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  have hWc : IsCompact (closure (W : Set ℂ)) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hWclosed
  have hWq : closure (W : Set ℂ) ⊆ q.target :=
    (hWclosed.trans (closedBall_subset_ball (half_lt_self hr))).trans hrq
  let Q : Set X := q.symm '' closure (W : Set ℂ)
  let O : Set X := q.source ∩ q ⁻¹' (W : Set ℂ)
  have hQ : IsCompact Q := hWc.image_of_continuousOn (q.continuousOn_symm.mono hWq)
  have hO : O ⊆ Q := fun y hy ↦ ⟨q y, subset_closure hy.2, q.left_inv hy.1⟩
  have hqQ : MapsTo q.symm W Q := fun z hz ↦ ⟨z, subset_closure hz, rfl⟩
  obtain ⟨K, hK, hKmap⟩ := hImage Q hQ
  obtain ⟨B, hB⟩ := hGrad W hWc hWq
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hU Q hQ).and (hKmap.and hB))
  have hh (n : ℕ) := hN (N + n) (Nat.le_add_right N n)
  have he : EquicontinuousOn (fun n ↦ u (N + n) ∘ q.symm) W :=
    equicontinuousOn_sourceChart_of_hasWeakMFDerivOnGroupoid
      (fun n ↦ hOpen (N + n)) (fun n ↦ hu (N + n)) hq (subset_closure.trans hWq)
      (fun n _ hz ↦ (hh n).1 (hqQ hz)) hK (fun n ↦ (hh n).2.1.comp hqQ) hp (fun n ↦ (hh n).2.2)
  exact ⟨O, q.continuousOn.isOpen_inter_preimage q.open_source W.isOpen,
    ⟨hx, mem_ball_self (half_pos hr)⟩, ⟨N, q.equicontinuousOn_source_inter_preimage he⟩,
    ⟨K, hK, hKmap.mono fun _ hn ↦ hn.mono_left hO⟩⟩

/-- **Locally uniform compactness from weak gradient bounds.** Let the open domains `U n` of a
sequence of maps from a second-countable surface eventually contain each compact subset. Assume
that on each compact subset the images eventually lie in a common compact subset of the target.
If the `Lᵖ` norms of the weak differentials in source charts are eventually bounded on relatively
compact chart domains, for `p > 2`, a single subsequence converges locally uniformly to a
continuous, manifold-valued limit. The weak differentials and the chart bounds can be tested in
the source groupoid, and the gradient norm uses a continuous Riemannian metric in the target.

This is the `C⁰` step of McDuff–Salamon, Theorem 4.1.1 and Theorem B.4.2 with Remark B.4.3,
for manifold targets and varying domains. -/
theorem exists_subseq_tendstoLocallyUniformly_of_hasWeakMFDerivOnGroupoid
    [SecondCountableTopology X] [HasGroupoid X G] [(𝓤 M).IsCountablyGenerated]
    {u : ℕ → X → M}
    {du : ∀ n x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace I (u n x)}
    {U : ℕ → Set X} (hOpen : ∀ n, IsOpen (U n))
    (hu : ∀ n, HasWeakMFDerivOnGroupoid G 𝓘(ℝ, ℂ) I (u n) (du n) (U n))
    (hU : ∀ Q : Set X, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ U n)
    (hImage : ∀ Q : Set X, IsCompact Q →
      ∃ K : Set M, IsCompact K ∧ ∀ᶠ n in atTop, MapsTo (u n) Q K)
    {p : ℝ≥0∞} (hp : 2 < p)
    (hGrad : ∀ (x : X) (W : Opens ℂ), IsCompact (closure (W : Set ℂ)) →
      closure (W : Set ℂ) ⊆ (chartAt ℂ x).target → ∃ B : ℝ≥0, ∀ᶠ n in atTop,
        eLpNorm (fun z ↦ ‖(chartAt ℂ x).sourceChartTangentHom (u n) (du n) z‖)
          p (volume.restrict W) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → M, Continuous v ∧
      TendstoLocallyUniformly (fun n ↦ u (φ n)) v atTop := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · exact ⟨id, strictMono_id, u 0, continuous_iff_continuousAt.2 isEmptyElim,
      tendstoLocallyUniformly_iff_forall_tendsto.2 isEmptyElim⟩
  choose O hO hOx he hK using fun x : X ↦
    exists_nhds_eventually_equicontinuousOn_of_hasWeakMFDerivOnGroupoid hOpen hu hU hImage hp x
      (StructureGroupoid.chart_mem_maximalAtlas G x) (hGrad x)
  obtain ⟨S, hSc, hcover⟩ := countable_cover_nhds (f := O) fun x ↦ (hO x).mem_nhds (hOx x)
  have hxCover : x₀ ∈ ⋃ x ∈ S, O x := by rw [hcover]; exact mem_univ _
  obtain ⟨_, hxS, -⟩ := mem_iUnion₂.1 hxCover
  obtain ⟨a, rfl⟩ := hSc.exists_eq_range ⟨_, hxS⟩
  have hcover' : ⋃ n, O (a n) = univ := by simpa only [biUnion_range] using hcover
  simpa only [hcover', continuousOn_univ, tendstoLocallyUniformlyOn_univ] using
    exists_strictMono_tendstoLocallyUniformlyOn_iUnion_of_eventually_equicontinuousOn
      (fun n ↦ hO (a n)) (fun n ↦ he (a n)) (by
        intro x hx
        obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        obtain ⟨K, hKc, hKu⟩ := hK (a j)
        exact ⟨K, hKc, hKu.mono fun _ hn ↦ hn hj⟩)

end TauCeti
