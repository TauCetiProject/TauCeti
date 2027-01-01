/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.TimeDependent
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.NegGradientFlow
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.SectionTopology
import TauCeti.Analysis.Calculus.DisplacementIsotopy.Steering
import TauCeti.Analysis.Distribution.TestFunction.Banach
import TauCeti.Dynamics.Flow.Variational
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Dynamics.Flow.TimeDependent.Cutoff
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow.Graph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Metric
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithGradient
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorField.Chart.PartialDiffeomorph
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Steering a negative gradient flow across a thin slab by the metric

Let `f` be a `C^(k+1)` function on a compact boundaryless manifold, with `k ≥ 1`, and let `g` be a
`C^k` Riemannian metric. Near a point where `df ≠ 0` there are *level-adapted* charts: `C^(k+1)`
partial diffeomorphisms `Φ = (τ, z)` onto an open subset of `ℝ × V` with `τ = c - f`
(`ContMDiffOn.exists_partialDiffeomorph_fst_eq_sub`). In such a chart the negative gradient field
`X` of `f` has first component `a = -df(X) > 0`, so it is `a • (1, B)` for a `C^k` time-dependent
field `B` on `V`, and its orbits are, up to a change of time, the graphs of the solutions of
`z' = B(τ, z)`. The time `τ` is the drop of `f`.

This file changes `B` by changing the metric. If `d` is a `C^k` map to `V` supported in a compact
subset of the target of `Φ` consisting of regular points, the field `X'` which reads
`a • (1, B + d)` in the chart, and is `X` elsewhere, is of class `C^k` and satisfies
`df(X') = df(X)`, since `(0, d)` is tangent to the levels of `f`. So it is the negative gradient of
`f` for a `C^k` metric, which equals `g` where `d` vanishes. The metric is as near to `g` as desired
in the compact derivative topology of order `k` when the derivatives of `d` of order at most `k` are
small (`PartialDiffeomorph.exists_pos_forall_exists_mem_frameTopology_inner_eq_neg_mvfderiv`): the
maps `d` form a Banach space, on which evaluation is jointly `C^k`, so the metrics form a jointly
`C^k` family over it. Hence small changes of the solutions of `z' = B(τ, z)` are realized by the
negative gradient flows of nearby metrics
(`PartialDiffeomorph.exists_forall_exists_mem_frameTopology_negGradientFlow_eq`).

Combined with the steering theorem for time-dependent flows,
`TauCeti.exists_timeDependentFlow_range_fderiv_comp_sup_range_fderiv_eq_top`, this gives local
transversality across thin slabs `c - τ₁ ≤ f ≤ c - τ₀`. Fix a level-adapted chart and a point
`(τ₀, z₀)` of its target corresponding to a regular point of `f`. For every `τ₁ > τ₀` close enough
to `τ₀`, and compact pieces of two immersed `C^k` submanifolds read in the chart, one of the upper
level contained in a small ball around `z₀` and one of the lower level, a metric as near to `g` as
desired, and equal to `g` outside a compact subset of the open slab, has a negative gradient flow
carrying the first to a submanifold transverse to the second
(`PartialDiffeomorph.exists_mem_frameTopology_range_fderiv_sup_range_fderiv_eq_top`).

No derivative is lost: `f` is only `C^(k+1)`, the metrics are `C^k`, and the topology on them is
that of all `k` derivatives. For smooth `f`, transversality of whole stable and unstable sets is
proved in `TauCeti.Geometry.Manifold.Morse.GradientFlow.Residual`.

## Main results

* `PartialDiffeomorph.exists_pos_forall_exists_mem_frameTopology_inner_eq_neg_mvfderiv`: a small
  compactly supported change of the normalized negative gradient field in a level-adapted chart is
  realized by a nearby metric.
* `PartialDiffeomorph.exists_forall_exists_mem_frameTopology_negGradientFlow_eq`: so is the
  resulting change of the orbits.
* `PartialDiffeomorph.exists_mem_frameTopology_range_fderiv_sup_range_fderiv_eq_top`:
  near a regular point, in a level-adapted chart, transversality across a sufficiently thin slab
  for a nearby metric, of compact pieces of immersed submanifolds of the two levels, the upper one
  lying in a small neighbourhood of the point.

## References

* S. Smale, *On gradient dynamical systems*, Annals of Mathematics **74** (1961), 199–206.
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Section 2.2.
-/

public section

open Bundle Filter Function Metric Set TauCeti TauCeti.Manifold TopologicalSpace Topology
open scoped ContDiff Manifold NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : M → ℝ} {c : ℝ}

variable {k : ℕ}

omit [FiniteDimensional ℝ E] in
/-- In a level-adapted chart, the first component of a tangent vector `u` is `-df(u)`. -/
private theorem PartialDiffeomorph.fst_mfderiv_eq_neg_mvfderiv {n : ℕ∞ω}
    (Φ : PartialDiffeomorph I 𝓘(ℝ, ℝ × V) M (ℝ × V) n) (hn : n ≠ 0)
    (hΦ : ∀ y ∈ Φ.source, (Φ y).1 = c - f y) {x : M} (hx : x ∈ Φ.source) (u : TangentSpace I x) :
    (mfderiv I 𝓘(ℝ, ℝ × V) Φ x u : ℝ × V).1 = -mvfderiv I f x u := by
  have h1 := (Φ.mdifferentiableAt hn hx).mvfderiv_fst_apply u
  have h2 : (fun y ↦ (Φ y).1) =ᶠ[𝓝 x] fun y ↦ c - f y := by
    filter_upwards [Φ.open_source.mem_nhds hx] with y hy
    exact hΦ y hy
  rw [h2.mvfderiv_eq, mvfderiv_const_sub, neg_apply] at h1
  -- The tangent space of `ℝ × V` is `ℝ × V`, so `mvfderiv` of `Φ` is its `mfderiv`.
  exact h1.symm

omit [FiniteDimensional ℝ E] in
/-- **The Banach family of changes along the levels.** Adding `-df(X) • (0, d)` to a `C^k` field `X`
in a level-adapted chart, for the `C^k` maps `d` supported in a compact subset `K` of its target,
gives a jointly `C^k` family of fields `Y d` with `df(Y d) = df(X)`. -/
private theorem PartialDiffeomorph.exists_contMDiff_family_add_smul [T2Space M] [IsManifold I 1 M]
    (Φ : PartialDiffeomorph I 𝓘(ℝ, ℝ × V) M (ℝ × V) (k + 1))
    (hΦ : ∀ y ∈ Φ.source, (Φ y).1 = c - f y) (hf : ContMDiff I 𝓘(ℝ) (k + 1) f)
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent k (T% X))
    (K : Compacts (ℝ × V)) (hKΦ : (K : Set (ℝ × V)) ⊆ Φ.target) :
    ∃ Y : NormedContDiffMapSupportedIn (ℝ × V) V k K → (x : M) → TangentSpace I x,
      ContMDiff (𝓘(ℝ, NormedContDiffMapSupportedIn (ℝ × V) V k K).prod I) I.tangent k
        (fun z : NormedContDiffMapSupportedIn (ℝ × V) V k K × M ↦
          (⟨z.2, Y z.1 z.2⟩ : TangentBundle I M)) ∧
      (∀ d x, mvfderiv I f x (Y d x) = mvfderiv I f x (X x)) ∧
      (∀ d x, (x ∈ Φ.source → d (Φ x) = 0) → Y d x = X x) ∧
      ∀ d, ∀ x ∈ Φ.source, (mfderiv I 𝓘(ℝ, ℝ × V) Φ x (Y d x) : ℝ × V) =
        (mfderiv I 𝓘(ℝ, ℝ × V) Φ x (X x) : ℝ × V) + (-mvfderiv I f x (X x)) • (0, d (Φ x)) := by
  have hk : ((k : ℕ∞ω) + 1) ≠ 0 := by simp
  -- Transplant the vertical fields `(0, d)` to `M`, jointly in `d`.
  have hw : ContMDiff (𝓘(ℝ, NormedContDiffMapSupportedIn (ℝ × V) V k K).prod 𝓘(ℝ, ℝ × V))
      𝓘(ℝ, ℝ × V) k (uncurry fun (d : NormedContDiffMapSupportedIn (ℝ × V) V k K) (q : ℝ × V) ↦
        ((0 : ℝ), d q)) :=
    contMDiff_const.prodMk_space (NormedContDiffMapSupportedIn.contDiff_eval.contMDiff.comp
      (contMDiff_fst.prodMk_space contMDiff_snd))
  obtain ⟨W, hW, hWK, hWΦ⟩ := Φ.exists_contMDiff_family_mfderiv_apply_eq le_rfl hw K.isCompact hKΦ
    fun d q hq ↦ by simp [d.zero_on_compl hq]
  have hW0 (d) (x : M) (hd : x ∈ Φ.source → d (Φ x) = 0) : W d x = 0 := by
    by_cases hx : x ∈ Φ.source
    · apply (Φ.isInvertible_mfderiv hk hx).injective
      rw [hWΦ d x hx, map_zero, hd hx]
      -- The tangent space of `ℝ × V` is `ℝ × V`, with zero vector `(0, 0)`.
      rfl
    · exact hWK d x fun ⟨q, hq, hqx⟩ ↦ hx (hqx ▸ Φ.map_target (hKΦ hq))
  have hfW (d) (x : M) : mvfderiv I f x (W d x) = 0 := by
    by_cases hx : x ∈ Φ.source
    · have h := Φ.fst_mfderiv_eq_neg_mvfderiv hk hΦ hx (W d x)
      rw [hWΦ d x hx] at h
      exact neg_eq_zero.1 h.symm
    · rw [hW0 d x fun h ↦ absurd h hx, map_zero]
  have ha : ContMDiff I 𝓘(ℝ) k (fun x ↦ -mvfderiv I f x (X x)) :=
    ((hf.contMDiff_mvfderiv_apply (m := k) le_rfl).comp hX).neg
  refine ⟨fun d x ↦ X x + (-mvfderiv I f x (X x)) • W d x,
    (hX.comp contMDiff_snd).add_sectionAlong ((ha.comp contMDiff_snd).smul_totalSpace hW),
    fun d x ↦ by simp only [map_add, map_smul, hfW, smul_zero, add_zero],
    fun d x hd ↦ by simp only [hW0 d x hd, smul_zero, add_zero], fun d x hx ↦ ?_⟩
  simp only [map_add, map_smul, hWΦ d x hx]
  -- The operations of the tangent space of `ℝ × V` are those of `ℝ × V`.
  rfl

/-- **Small changes of a negative gradient field along the levels are realized by nearby metrics.**
Let `X` be the negative gradient of the `C^(k+1)` function `f` for the `C^k` metric `g`, let `Φ` be
a level-adapted chart, `(Φ y).1 = c - f y`, and let `K` be a compact subset of its target
corresponding to regular points of `f`. Let `𝒲` be a neighbourhood of `g` in the compact derivative
topology of order `k`. Every `C^k` map `d` to `V` supported in `K`, with derivatives of order at
most `k` small enough, is realized by a metric `g' ∈ 𝒲`: the negative gradient `X'` of `f` for `g'`
is of class `C^k`, it reads `Φ_* X - df(X) • (0, d)` in the chart, and `g'` equals `g` at the points
where `d` vanishes and outside the source of `Φ`. -/
theorem PartialDiffeomorph.exists_pos_forall_exists_mem_frameTopology_inner_eq_neg_mvfderiv
    [T2Space M] [IsManifold I 1 M] [IsManifold I k M]
    [ContMDiffVectorBundle k E (fun x : M ↦ TangentSpace I x) I] {ι : Type*}
    (e : ι → Trivialization (symmetricBilinearMaps ℝ E ℝ)
      (π (symmetricBilinearMaps ℝ E ℝ)
        (fun x : M ↦ symmetricBilinearMaps ℝ (TangentSpace I x) ℝ)))
    [∀ i, MemTrivializationAtlas (e i)]
    (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
    (Φ : PartialDiffeomorph I 𝓘(ℝ, ℝ × V) M (ℝ × V) (k + 1))
    (hΦ : ∀ y ∈ Φ.source, (Φ y).1 = c - f y)
    (hf : ContMDiff I 𝓘(ℝ) (k + 1) f)
    {g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)}
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent k (T% X))
    (hgX : ∀ y v, g.inner y (X y) v = -mvfderiv I f y v)
    {K : Set (ℝ × V)} (hK : IsCompact K) (hKΦ : K ⊆ Φ.target)
    (hfX : ∀ q ∈ K, mvfderiv I f (Φ.symm q) (X (Φ.symm q)) < 0)
    {𝒲 : Set (ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))}
    (h𝒲 : 𝒲 ∈ @nhds _ (Bundle.ContMDiffRiemannianMetric.frameTopology I k e U hU) g) :
    ∃ ε > 0, ∀ d : ℝ × V → V, ContDiff ℝ k d → support d ⊆ K →
      (∀ j ≤ k, ∀ q, ‖iteratedFDeriv ℝ j d q‖ ≤ ε) →
      ∃ g' ∈ 𝒲, ∃ X' : (x : M) → TangentSpace I x, ContMDiff I I.tangent k (T% X') ∧
        (∀ y v, g'.inner y (X' y) v = -mvfderiv I f y v) ∧
        (∀ x, (x ∈ Φ.source → d (Φ x) = 0) → g'.inner x = g.inner x) ∧
        ∀ x ∈ Φ.source, (mfderiv I 𝓘(ℝ, ℝ × V) Φ x (X' x) : ℝ × V) =
          (mfderiv I 𝓘(ℝ, ℝ × V) Φ x (X x) : ℝ × V) +
            (-mvfderiv I f x (X x)) • (0, d (Φ x)) := by
  obtain ⟨Y, hY, hfY, hYX, hYΦ⟩ := Φ.exists_contMDiff_family_add_smul hΦ hf hX ⟨K, hK⟩ hKΦ
  have hev := g.eventually_exists_mem_frameTopology_inner_eq_neg_mvfderiv
    e U hU hf hgX hY (p₀ := 0) (funext fun x ↦ hYX 0 x fun _ ↦ rfl)
    (hK.image_of_continuousOn (Φ.symm.contMDiffOn.continuousOn.mono hKΦ)).isClosed
    (fun d x hx ↦ hYX d x fun hxs ↦ d.zero_on_compl fun h ↦ hx ⟨Φ x, h, Φ.left_inv hxs⟩)
    (.of_forall fun d ↦ by
      rintro _ ⟨q, hq, rfl⟩
      rw [hfY]
      exact hfX q hq) h𝒲
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨ε / 2, by positivity, fun d hd hdK hdε ↦ ?_⟩
  let d' : NormedContDiffMapSupportedIn (ℝ × V) V k ⟨K, hK⟩ :=
    .ofContDiffMapSupportedIn (.of_support_subset hd hdK)
  have hd' : ⇑d' = d := NormedContDiffMapSupportedIn.coe_ofContDiffMapSupportedIn _
  obtain ⟨g', hg', hg'X, hg'Y⟩ := hball d' <| by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt ((d'.norm_le_iff (by positivity)).2 fun j hj q _ ↦ ?_) (half_lt_self hε)
    rw [hd']
    exact hdε j hj q
  refine ⟨g', hg', Y d', hY.comp (contMDiff_const.prodMk contMDiff_id), hg'Y,
    fun x hx ↦ hg'X x (hYX d' x (by rwa [hd'])), fun x hx ↦ ?_⟩
  rw [hYΦ d' x hx, hd']

omit [FiniteDimensional ℝ E] in
/-- **The normalized field in a level-adapted chart.** Over the points where `df(X) < 0`, which form
an open set, the field `X` reads `-df(X) • (1, B)` for a `C^k` map `B`. -/
private theorem PartialDiffeomorph.exists_contDiffOn_mfderiv_eq_smul [IsManifold I 1 M]
    (Φ : PartialDiffeomorph I 𝓘(ℝ, ℝ × V) M (ℝ × V) (k + 1))
    (hΦ : ∀ y ∈ Φ.source, (Φ y).1 = c - f y) (hf : ContMDiff I 𝓘(ℝ) (k + 1) f)
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent k (T% X)) :
    IsOpen (Φ.target ∩ Φ.symm ⁻¹' {y | mvfderiv I f y (X y) < 0}) ∧
    ∃ B : ℝ × V → V,
      ContDiffOn ℝ k B (Φ.target ∩ Φ.symm ⁻¹' {y | mvfderiv I f y (X y) < 0}) ∧
      ∀ q ∈ Φ.target ∩ Φ.symm ⁻¹' {y | mvfderiv I f y (X y) < 0},
        (mfderiv I 𝓘(ℝ, ℝ × V) Φ (Φ.symm q) (X (Φ.symm q)) : ℝ × V) =
          (-mvfderiv I f (Φ.symm q) (X (Φ.symm q))) • (1, B q) := by
  have hk : ((k : ℕ∞ω) + 1) ≠ 0 := by simp
  have ha : ContMDiff I 𝓘(ℝ) k (fun y ↦ mvfderiv I f y (X y)) :=
    (hf.contMDiff_mvfderiv_apply (m := k) le_rfl).comp hX
  have hsymm : ContMDiffOn 𝓘(ℝ, ℝ × V) I k Φ.symm Φ.target :=
    Φ.symm.contMDiffOn.of_le le_self_add
  have ha' : ContDiffOn ℝ k (fun q ↦ mvfderiv I f (Φ.symm q) (X (Φ.symm q))) Φ.target :=
    (ha.comp_contMDiffOn hsymm).contDiffOn
  let S (q : ℝ × V) : ℝ × V := mfderiv I 𝓘(ℝ, ℝ × V) Φ (Φ.symm q) (X (Φ.symm q))
  have hS : ContDiffOn ℝ k S Φ.target := by
    intro q hq
    have h := ContMDiffWithinAt.mfderiv_apply_sectionAlong (hX.comp_contMDiffOn hsymm q hq)
      (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds (Φ.map_target hq))) le_rfl
    exact contMDiffWithinAt_iff_contDiffWithinAt.1
      (by simpa using (Bundle.contMDiffWithinAt_totalSpace_iff.1 h).2)
  refine ⟨ha'.continuousOn.isOpen_inter_preimage Φ.open_target isOpen_Iio,
    fun q ↦ (-mvfderiv I f (Φ.symm q) (X (Φ.symm q)))⁻¹ • (S q).2, ?_, fun q hq ↦ ?_⟩
  · exact ((ha'.mono inter_subset_left).neg.inv fun q hq ↦ (neg_pos.2 hq.2).ne').smul
      (contDiff_snd.comp_contDiffOn (hS.mono inter_subset_left))
  · -- Read the tangent vector in `ℝ × V`, with its componentwise scalar multiplication.
    change S q = (-mvfderiv I f (Φ.symm q) (X (Φ.symm q))) • ((1 : ℝ), _)
    rw [Prod.smul_mk, smul_eq_mul, mul_one, smul_inv_smul₀ (neg_pos.2 hq.2).ne']
    exact Prod.ext (Φ.fst_mfderiv_eq_neg_mvfderiv hk hΦ (Φ.map_target hq.1) (X (Φ.symm q))) rfl

section Steering

variable [I.Boundaryless] [CompactSpace M] [T2Space M] [IsManifold I 2 M] [IsManifold I k M]
  [IsManifold I (k + 1) M] [ContMDiffVectorBundle k E (fun x : M ↦ TangentSpace I x) I] {ι : Type*}
  (e : ι → Trivialization (symmetricBilinearMaps ℝ E ℝ)
    (π (symmetricBilinearMaps ℝ E ℝ)
      (fun x : M ↦ symmetricBilinearMaps ℝ (TangentSpace I x) ℝ)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  (Φ : PartialDiffeomorph I 𝓘(ℝ, ℝ × V) M (ℝ × V) (k + 1))
  (hΦ : ∀ y ∈ Φ.source, (Φ y).1 = c - f y)
  (hk : 1 ≤ k) (hf : ContMDiff I 𝓘(ℝ) (k + 1) f)
  (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))

include hΦ in
/-- **Steering in a level-adapted chart is steering by the metric.** Let `f` be `C^(k+1)`, `g` a
`C^k` metric, `Φ` a level-adapted chart, `(Φ y).1 = c - f y`, and `(τ₀, z₀)` a point of its target
corresponding to a regular point of `f`. There are a closed ball around `(τ₀, z₀)` in the target and
a `C^k` time-dependent field `v` on `V`, with the following properties.
* The solutions of `v` starting near `z₀` at time `τ₀` stay in the ball for a short time.
* For every neighbourhood `𝒲` of `g` in the compact derivative topology of order `k`, every field
  `v'` with `v' - v` supported in the ball and small with its derivatives of order at most `k` is
  realized by a metric `g' ∈ 𝒲`: as long as a solution of `v'` starting at `z` at time `τ₀` stays in
  the ball, its graph is traced, in the chart, by the orbit of the negative gradient flow of `f`
  for `g'`. The metric `g'` equals `g` where `v' = v` and outside the source of `Φ`.

For `v' = v` this says that the graphs of the solutions of `v` in the ball are traced by the orbits
of the negative gradient flow for `g` itself. -/
theorem PartialDiffeomorph.exists_forall_exists_mem_frameTopology_negGradientFlow_eq
    [FiniteDimensional ℝ V] {τ₀ : ℝ} {z₀ : V}
    (hq : (τ₀, z₀) ∈ Φ.target) (hreg : mvfderiv I f (Φ.symm (τ₀, z₀)) ≠ 0) :
    ∃ r > 0, closedBall (τ₀, z₀) r ⊆ Φ.target ∧
    ∃ (v : ℝ → V → V) (C : ℝ≥0) (hv : LipschitzWith C (timeDependentSuspension v)),
      ContDiff ℝ k (fun p : ℝ × V ↦ v p.1 p.2) ∧
      (∃ δ > 0, ∀ z ∈ ball z₀ δ, ∀ t ∈ Icc τ₀ (τ₀ + δ),
        (t, timeDependentFlow v hv τ₀ t z) ∈ ball (τ₀, z₀) r) ∧
      ∀ 𝒲 ∈ @nhds _ (Bundle.ContMDiffRiemannianMetric.frameTopology I k e U hU) g, ∃ ε > 0,
        ∀ (v' : ℝ → V → V) (C' : ℝ≥0) (hv' : LipschitzWith C' (timeDependentSuspension v')),
          ContDiff ℝ k (fun p : ℝ × V ↦ v' p.1 p.2 - v p.1 p.2) →
          (support fun p : ℝ × V ↦ v' p.1 p.2 - v p.1 p.2) ⊆ closedBall (τ₀, z₀) r →
          (∀ j ≤ k, ∀ p, ‖iteratedFDeriv ℝ j (fun p : ℝ × V ↦ v' p.1 p.2 - v p.1 p.2) p‖ ≤ ε) →
          ∃ g' ∈ 𝒲,
            (∀ x, (x ∈ Φ.source → v' (Φ x).1 (Φ x).2 = v (Φ x).1 (Φ x).2) →
              g'.inner x = g.inner x) ∧
            ∀ z, ∀ τ₁ > τ₀,
              (∀ t ∈ Icc τ₀ τ₁, (t, timeDependentFlow v' hv' τ₀ t z) ∈ closedBall (τ₀, z₀) r) →
              ∃ T > 0, g'.negGradientFlow (by exact_mod_cast hk)
                  (hf.of_le (by exact_mod_cast Nat.succ_le_succ hk)) T (Φ.symm (τ₀, z)) =
                Φ.symm (τ₁, timeDependentFlow v' hv' τ₀ τ₁ z) := by
  have := FiniteDimensional.completeSpace ℝ V
  have hk1 : (1 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have hf₂ : ContMDiff I 𝓘(ℝ) 2 f := hf.of_le (by exact_mod_cast Nat.succ_le_succ hk)
  have : IsManifold I 1 M := .of_le (n := 2) one_le_two
  obtain ⟨X, hX, hgX⟩ : ∃ X : (x : M) → TangentSpace I x, ContMDiff I I.tangent k (T% X) ∧
      ∀ y v, g.inner y (X y) v = -mvfderiv I f y v := by
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    exact ⟨_, contMDiff_neg_mgradient (n := k) hf, g.inner_neg_mgradient_apply f⟩
  obtain ⟨hN, B, hB, hXB⟩ := Φ.exists_contDiffOn_mfderiv_eq_smul hΦ hf hX
  obtain ⟨r, hr, hrN, v, C, hv, hvs, hvB, hδ⟩ :=
    exists_contDiff_eqOn_closedBall_timeDependentFlow_mem_ball hk hN hB
      ⟨hq, g.mvfderiv_lt_zero_of_inner_eq_neg_mvfderiv (hgX _) hreg⟩
  refine ⟨r, hr, fun q hq ↦ (hrN hq).1, v, C, hv, hvs, hδ, fun 𝒲 h𝒲 ↦ ?_⟩
  obtain ⟨ε, hε, hreal⟩ :=
    Φ.exists_pos_forall_exists_mem_frameTopology_inner_eq_neg_mvfderiv e U hU hΦ hf hX hgX
    (isCompact_closedBall (τ₀, z₀) r) (fun q hq ↦ (hrN hq).1) (fun q hq ↦ (hrN hq).2) h𝒲
  refine ⟨ε, hε, fun v' C' hv' hd hdK hdε ↦ ?_⟩
  obtain ⟨g', hg', X', hX', hgX', hg'g, hX'X⟩ := hreal _ hd hdK hdε
  refine ⟨g', hg', fun x hx ↦ hg'g x fun h ↦ sub_eq_zero.2 (hx h), fun z τ₁ hτ hz ↦ ?_⟩
  have hX'₁ := hX'.of_le hk1
  rw [g'.negGradientFlow_eq_globalFlow_of_inner_eq hk1 hf₂ hX'₁
    (isCompleteVectorField_of_compactSpace hX'₁) hgX']
  have ha : Continuous fun y ↦ -mvfderiv I f y (X y) :=
    ((hf.contMDiff_mvfderiv_apply (m := k) le_rfl).comp hX).continuous.neg
  have hζ (t : ℝ) := hasDerivAt_timeDependentFlow v' hv' τ₀ t z
  have h := Φ.exists_globalFlow_symm_eq (by simp) hX'₁
    (isCompleteVectorField_of_compactSpace hX'₁) hτ (fun t _ ↦ hζ t)
    (fun t ht ↦ (hrN (hz t ht)).1)
    (h := fun t ↦ -mvfderiv I f (Φ.symm (t, timeDependentFlow v' hv' τ₀ t z))
      (X (Φ.symm (t, timeDependentFlow v' hv' τ₀ t z))))
    (ha.comp_continuousOn (Φ.symm.contMDiffOn.continuousOn.comp
      (continuous_id.prodMk (continuous_iff_continuousAt.2 fun t ↦
        (hζ t).continuousAt)).continuousOn fun t ht ↦ (hrN (hz t ht)).1))
    (fun t ht ↦ neg_pos.2 (hrN (hz t ht)).2) fun t ht ↦ ?_
  · simpa only [timeDependentFlow_self] using h
  · set q : ℝ × V := (t, timeDependentFlow v' hv' τ₀ t z)
    have hqN := hrN (hz t ht)
    have hΦq : Φ (Φ.symm q) = q := Φ.right_inv hqN.1
    have hsum (s : ℝ) : s • ((1 : ℝ), B q) + s • ((0 : ℝ), v' (Φ (Φ.symm q)).1 (Φ (Φ.symm q)).2 -
        v (Φ (Φ.symm q)).1 (Φ (Φ.symm q)).2) = s • ((1 : ℝ), v' q.1 q.2) := by
      rw [hΦq, show v q.1 q.2 = B q from hvB (hz t ht), ← smul_add]
      simp
    exact (hX'X (Φ.symm q) (Φ.map_target hqN.1)).trans
      ((congrArg (· + _) (hXB q hqN)).trans (hsum _))

include hΦ in
/-- **Transversality across a thin slab by a small change of the metric.** Let `f` be `C^(k+1)`, `g`
a `C^k` metric, `Φ` a level-adapted chart, `(Φ y).1 = c - f y`, and `(τ₀, z₀)` a point of its target
corresponding to a regular point of `f`. For every `τ₁ > τ₀` near `τ₀` the following holds. Let `a`
and `b` be `C^k` maps to `V`, immersive on the compact sets `K` and `L`, and let `a` map `K` near
`z₀`. As near to `g` as desired in the compact derivative topology of order `k`, there is a metric
`g'`, equal to `g` outside a compact subset of the open slab `c - τ₁ < f < c - τ₀` in the source of
`Φ`, whose negative gradient flow carries the point `(τ₀, z)` of the upper level, for `z` near
`a K`, to the point `(τ₁, ψ z)` of the lower level, for a `C^k` map `ψ` such that `ψ ∘ a` is
transverse to `b` at all pairs of points of `K` and `L` with the same image. -/
theorem PartialDiffeomorph.exists_mem_frameTopology_range_fderiv_sup_range_fderiv_eq_top
    [FiniteDimensional ℝ V] {τ₀ : ℝ} {z₀ : V}
    (hq : (τ₀, z₀) ∈ Φ.target) (hreg : mvfderiv I f (Φ.symm (τ₀, z₀)) ≠ 0) :
    ∃ δ > 0, ∀ τ₁ ∈ Ioc τ₀ (τ₀ + δ),
      ∀ {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
        [NormedSpace ℝ B] {a : A → V} {b : B → V} {O K : Set A} {O' L : Set B},
        IsCompact K → IsOpen O → K ⊆ O → IsCompact L → IsOpen O' → L ⊆ O' →
        ContDiffOn ℝ k a O → ContDiffOn ℝ k b O' →
        (∀ x ∈ K, Injective (fderiv ℝ a x)) → (∀ y ∈ L, Injective (fderiv ℝ b y)) →
        MapsTo a K (ball z₀ δ) →
        ∀ 𝒲 ∈ @nhds _ (Bundle.ContMDiffRiemannianMetric.frameTopology I k e U hU) g,
        ∃ g' ∈ 𝒲, ∃ ψ : V → V, ContDiff ℝ k ψ ∧
          (∃ C ⊆ Φ.source ∩ f ⁻¹' Ioo (c - τ₁) (c - τ₀), IsCompact C ∧
            ∀ x ∉ C, g'.inner x = g.inner x) ∧
          (∀ x ∈ K, ∀ᶠ z in 𝓝 (a x), (τ₀, z) ∈ Φ.target ∧ (τ₁, ψ z) ∈ Φ.target ∧
            ∃ T > 0, g'.negGradientFlow (by exact_mod_cast hk)
              (hf.of_le (by exact_mod_cast Nat.succ_le_succ hk)) T (Φ.symm (τ₀, z)) =
                Φ.symm (τ₁, ψ z)) ∧
          ∀ x ∈ K, ∀ y ∈ L, ψ (a x) = b y →
            (fderiv ℝ (ψ ∘ a) x).range ⊔ (fderiv ℝ b y).range = ⊤ := by
  have := FiniteDimensional.completeSpace ℝ V
  obtain ⟨r, -, hrΦ, v, C, hv, hvs, ⟨δ, hδ, hvδ⟩, hreal⟩ :=
    Φ.exists_forall_exists_mem_frameTopology_negGradientFlow_eq e U hU hΦ hk hf g hq hreg
  refine ⟨δ, hδ, fun τ₁ hτ₁ A B _ _ _ _ a b O K O' L hK hO hKO hL hO' hLO' ha hb hai hbi haδ 𝒲 h𝒲 ↦
    ?_⟩
  obtain ⟨ε, hε, hreal⟩ := hreal 𝒲 h𝒲
  obtain ⟨v', C', hv', hv's, hdc, hdK, hdε, hv'K, htrans⟩ :=
    exists_timeDependentFlow_range_fderiv_comp_sup_range_fderiv_eq_top (n := (k : ℕ∞)) (m := k)
      hv (by exact_mod_cast hk) le_rfl (by exact_mod_cast hvs) hτ₁.1 hK hL hO hKO hO' hLO'
      (by exact_mod_cast ha) (by exact_mod_cast hb) hai hbi (isOpen_ball (x := (τ₀, z₀)) (ε := r))
      (fun x hx t ht ↦ hvδ _ (haδ hx) t ⟨ht.1, ht.2.trans hτ₁.2⟩) hε
  have hv's' : ContDiff ℝ k fun p : ℝ × V ↦ v' p.1 p.2 := by exact_mod_cast hv's
  have hdr : (tsupport fun p : ℝ × V ↦ v' p.1 p.2 - v p.1 p.2) ⊆ closedBall (τ₀, z₀) r :=
    fun p hp ↦ ball_subset_closedBall (hdK hp).1
  obtain ⟨g', hg', hg'g, hflow⟩ := hreal v' C' hv' (hv's'.sub hvs)
    ((subset_tsupport _).trans hdr) hdε
  refine ⟨g', hg', timeDependentFlow v' hv' τ₀ τ₁, ?_,
    ⟨Φ.symm '' tsupport fun p : ℝ × V ↦ v' p.1 p.2 - v p.1 p.2, ?_,
      hdc.isCompact.image_of_continuousOn (Φ.symm.contMDiffOn.continuousOn.mono
        (hdr.trans hrΦ)), fun x hx ↦ hg'g x fun hxΦ ↦ sub_eq_zero.1 ?_⟩, fun x hx ↦ ?_, htrans⟩
  · exact_mod_cast contDiff_timeDependentFlow_apply hv' hv's τ₀ τ₁
  · rintro _ ⟨q, hq, rfl⟩
    have hqΦ := hrΦ (hdr hq)
    have hfq : f (Φ.symm q) = c - q.1 := by
      have h : c - f (Φ.symm q) = q.1 :=
        (hΦ _ (Φ.map_target hqΦ)).symm.trans (congrArg Prod.fst (Φ.right_inv hqΦ))
      linarith
    have hq1 : q.1 ∈ Ioo τ₀ τ₁ := (hdK hq).2.1
    exact ⟨Φ.map_target hqΦ, by rw [mem_preimage, hfq]; constructor <;> linarith [hq1.1, hq1.2]⟩
  · exact image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × V ↦ v' p.1 p.2 - v p.1 p.2)
      fun h ↦ hx ⟨Φ x, h, Φ.left_inv hxΦ⟩
  · filter_upwards [(isOpen_setOf_forall_timeDependentFlow_mem hv' isOpen_ball
      isCompact_Icc τ₀).mem_nhds (hv'K x hx)] with z hz
    have hz' (t : ℝ) (ht : t ∈ Icc τ₀ τ₁) := ball_subset_closedBall (hz t ht)
    refine ⟨?_, hrΦ (hz' τ₁ (right_mem_Icc.2 hτ₁.1.le)), hflow z τ₁ hτ₁.1 hz'⟩
    simpa using hrΦ (hz' τ₀ (left_mem_Icc.2 hτ₁.1.le))

end Steering
