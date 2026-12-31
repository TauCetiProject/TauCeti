/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.TimeDependent
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.NegGradientFlow
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.SectionTopology
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.DisplacementIsotopy.Steering
import TauCeti.Analysis.Distribution.TestFunction.Banach
import TauCeti.Dynamics.Flow.Variational
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.IntegralCurve.Reparam
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.NormalForm.Submersion
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Metric
import TauCeti.Geometry.Manifold.Submersion.FibredChart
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
(`ContMDiff.exists_partialDiffeomorph_fst_eq_sub`). In such a chart the negative gradient field `X`
of `f` has first component `a = -df(X) > 0`, so it is `a • (1, B)` for a `C^k` time-dependent field
`B` on `V`, and its orbits are, up to a change of time, the graphs of the solutions of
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
`TauCeti.exists_timeDependentFlow_range_fderiv_comp_sup_range_fderiv_eq_top`, this gives
transversality across thin slabs `c - τ₁ ≤ f ≤ c - τ₀`: given compact pieces of two immersed `C^k`
submanifolds, one of the upper level and one of the lower level, a metric as near to `g` as
desired, and equal to `g` outside a compact subset of the open slab, has a negative gradient flow
carrying the first to a submanifold transverse to the second
(`PartialDiffeomorph.exists_mem_frameTopology_range_fderiv_sup_range_fderiv_eq_top`).

No derivative is lost: `f` is only `C^(k+1)`, the metrics are `C^k`, and the topology on them is
that of all `k` derivatives. For smooth `f`, transversality of whole stable and unstable sets is
proved in `TauCeti.Geometry.Manifold.Morse.GradientFlow.Residual`.

## Main results

* `ContMDiff.exists_partialDiffeomorph_fst_eq_sub`: level-adapted charts at regular points.
* `PartialDiffeomorph.exists_pos_forall_exists_mem_frameTopology_inner_eq_neg_mvfderiv`: a small
  compactly supported change of the normalized negative gradient field in a level-adapted chart is
  realized by a nearby metric.
* `PartialDiffeomorph.exists_forall_exists_mem_frameTopology_negGradientFlow_eq`: so is the
  resulting change of the orbits.
* `PartialDiffeomorph.exists_mem_frameTopology_range_fderiv_sup_range_fderiv_eq_top`:
  transversality across a thin slab for a nearby metric.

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

/-- **Level-adapted charts.** Near a point `x` where `df ≠ 0`, a `C^n` function `f`, `1 ≤ n`, is up
to sign and a constant the first coordinate of a `C^n` partial diffeomorphism `Φ` onto an open
subset of `ℝ × V`: `(Φ y).1 = f x - f y`. Here `V` is any normed space of dimension `dim M - 1`. -/
theorem ContMDiff.exists_partialDiffeomorph_fst_eq_sub [I.Boundaryless] [FiniteDimensional ℝ V]
    {n : ℕ∞ω} [IsManifold I n M] (hf : ContMDiff I 𝓘(ℝ) n f) (hn : 1 ≤ n) {x : M}
    (hx : mvfderiv I f x ≠ 0) (hV : Module.finrank ℝ V + 1 = Module.finrank ℝ E) :
    ∃ Φ : PartialDiffeomorph I 𝓘(ℝ, ℝ × V) M (ℝ × V) n,
      x ∈ Φ.source ∧ ∀ y ∈ Φ.source, (Φ y).1 = f x - f y := by
  have hf' : ContMDiff I 𝓘(ℝ) n fun y ↦ f x - f y := contMDiff_const.sub hf
  let D : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) (fun y ↦ f x - f y) x
  have hD : D ≠ 0 := fun h ↦ hx (by
    ext u
    have h1 : mvfderiv I (fun y ↦ f x + -f y) x u = 0 := by
      simp only [← sub_eq_add_neg]
      exact congr($h u)
    rw [mvfderiv_const_add, mvfderiv_fun_neg] at h1
    exact neg_eq_zero.1 h1)
  have hsurj : Surjective D := LinearMap.surjective (f := D.toLinearMap) (by simpa using hD)
  have hker : Module.finrank ℝ D.ker = Module.finrank ℝ V := by
    have h := D.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self] at h
    exact Nat.add_left_cancel (h.trans (hV.symm.trans (add_comm _ _)))
  exact ((hf'.contMDiffOn (s := univ)).isSubmersionAtOfComplement_of_hasRightInverse_mfderiv
    isOpen_univ (mem_univ x) hn
    (ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hsurj)
    (ContinuousLinearEquiv.ofFinrankEq hker)).exists_partialDiffeomorph_fst_eq

variable {k : ℕ}

omit [FiniteDimensional ℝ E] in
/-- In a level-adapted chart, the first component of a tangent vector `u` is `-df(u)`. -/
private theorem PartialDiffeomorph.fst_mfderiv_eq_neg_mvfderiv {n : ℕ∞ω}
    (Φ : PartialDiffeomorph I 𝓘(ℝ, ℝ × V) M (ℝ × V) n) (hn : n ≠ 0)
    (hΦ : ∀ y ∈ Φ.source, (Φ y).1 = c - f y) {x : M} (hx : x ∈ Φ.source) (u : TangentSpace I x) :
    (mfderiv I 𝓘(ℝ, ℝ × V) Φ x u : ℝ × V).1 = -mvfderiv I f x u := by
  have h1 := (Φ.mdifferentiableAt hn hx).mvfderiv_fst_apply u
  have h2 : (fun y ↦ (Φ y).1) =ᶠ[𝓝 x] fun y ↦ c + -f y := by
    filter_upwards [Φ.open_source.mem_nhds hx] with y hy
    rw [hΦ y hy, sub_eq_add_neg]
  rw [h2.mvfderiv_eq, mvfderiv_const_add] at h1
  have h3 : mvfderiv I (fun y ↦ -f y) x u = -mvfderiv I f x u := by
    simp [mvfderiv_fun_neg]
  exact h1.symm.trans h3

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
  · refine Prod.ext ?_ ?_
    · exact (Φ.fst_mfderiv_eq_neg_mvfderiv hk hΦ (Φ.map_target hq.1) (X (Φ.symm q))).trans
        (mul_one _).symm
    · exact (smul_inv_smul₀ (neg_pos.2 hq.2).ne' (S q).2).symm

/-- **Cutting off a time-dependent field near a point.** A `C^k` field `B` on an open subset `N` of
`ℝ × V` agrees on a closed ball around `(τ₀, z₀) ∈ N` with a `C^k` field `v` on `ℝ × V` with
Lipschitz suspension, and the solutions of `v` starting near `z₀` at time `τ₀` stay in the open ball
for a short time. -/
private theorem exists_timeDependentFlow_mem_ball [FiniteDimensional ℝ V] (hk : 1 ≤ k)
    {N : Set (ℝ × V)} (hN : IsOpen N) {B : ℝ × V → V} (hB : ContDiffOn ℝ k B N) {τ₀ : ℝ} {z₀ : V}
    (hq : (τ₀, z₀) ∈ N) :
    ∃ r > 0, closedBall (τ₀, z₀) r ⊆ N ∧ ∃ (v : ℝ → V → V) (C : ℝ≥0)
      (hv : LipschitzWith C (timeDependentSuspension v)),
      ContDiff ℝ k (fun p : ℝ × V ↦ v p.1 p.2) ∧
      (∀ p ∈ closedBall (τ₀, z₀) r, v p.1 p.2 = B p) ∧
      ∃ δ > 0, ∀ z ∈ ball z₀ δ, ∀ t ∈ Icc τ₀ (τ₀ + δ),
        (t, timeDependentFlow v hv τ₀ t z) ∈ ball (τ₀, z₀) r := by
  have := FiniteDimensional.completeSpace ℝ V
  obtain ⟨r, hr, hrN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hN.mem_nhds hq)
  obtain ⟨χ, hχ, -, hχ1, hχc, hχN⟩ :=
    (isCompact_closedBall (τ₀, z₀) r).exists_contDiff_cutoff_eventuallyEq_one hN hrN
  have hs : ContDiff ℝ k fun p ↦ χ p • B p := by
    refine contDiff_iff_contDiffAt.2 fun p ↦ ?_
    by_cases hp : p ∈ tsupport χ
    · exact (hχ.of_le (by simp)).contDiffAt.smul (hB.contDiffAt (hN.mem_nhds (hχN hp)))
    · refine contDiffAt_const (c := (0 : V)) |>.congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hp] with y hy
      simp [hy]
  let v (t : ℝ) (z : V) : V := χ (t, z) • B (t, z)
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hχc.smul_right (f' := B)) hs
    (by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hk))
  have hv : LipschitzWith C (timeDependentSuspension v) := lipschitzWith_timeDependentSuspension hC
  have hc : Continuous fun p : ℝ × V ↦ (p.1, timeDependentFlow v hv τ₀ p.1 p.2) :=
    continuous_fst.prodMk ((continuous_timeDependentFlow v hv).comp
      (by fun_prop : Continuous fun p : ℝ × V ↦ ((τ₀, p.1), p.2)))
  obtain ⟨δ, hδ, hδr⟩ := Metric.isOpen_iff.1
    ((isOpen_ball (x := (τ₀, z₀)) (ε := r)).preimage hc) (τ₀, z₀) (by simp [hr])
  refine ⟨r, hr, hrN, v, C, hv, hs, fun p hp ↦ by simp [v, (hχ1 p hp).self_of_nhds], δ / 2,
    half_pos hδ, fun z hz t ht ↦ hδr (a := (t, z)) ?_⟩
  rw [← ball_prod_same]
  refine ⟨?_, ball_subset_ball (half_le_self hδ.le) hz⟩
  rw [mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1, ht.2]

/-- **Graphs in a chart are orbits up to a change of time.** Suppose that along the graph
`t ↦ (t, ζ t)`, `τ₀ ≤ t ≤ τ₁`, of a curve in the target of `Φ`, the complete field `X` reads
`h t • (1, ζ' t)` for a continuous `h > 0`. Then the flow of `X` takes the point with coordinates
`(τ₀, ζ τ₀)` to the point with coordinates `(τ₁, ζ τ₁)` in some positive time. -/
private theorem PartialDiffeomorph.exists_globalFlow_symm_eq [T2Space M] [IsManifold I 1 M]
    [I.Boundaryless] {n : ℕ∞ω}
    (Φ : PartialDiffeomorph I 𝓘(ℝ, ℝ × V) M (ℝ × V) n) (hn : n ≠ 0)
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent 1 (T% X))
    (hc : IsCompleteVectorField X) {ζ u : ℝ → V} {h : ℝ → ℝ} {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁)
    (hζ : ∀ t ∈ Icc τ₀ τ₁, HasDerivAt ζ (u t) t) (hmem : ∀ t ∈ Icc τ₀ τ₁, (t, ζ t) ∈ Φ.target)
    (hh : ContinuousOn h (Icc τ₀ τ₁)) (hpos : ∀ t ∈ Icc τ₀ τ₁, 0 < h t)
    (hXu : ∀ t ∈ Icc τ₀ τ₁, (mfderiv I 𝓘(ℝ, ℝ × V) Φ (Φ.symm (t, ζ t)) (X (Φ.symm (t, ζ t))) :
      ℝ × V) = h t • (1, u t)) :
    ∃ T > 0, globalFlow X hX hc T (Φ.symm (τ₀, ζ τ₀)) = Φ.symm (τ₁, ζ τ₁) := by
  let γ (t : ℝ) : M := Φ.symm (t, ζ t)
  -- Along `γ`, the field `X` is the multiple `h` of a field of which `γ` is an integral curve.
  let b (y : M) : ℝ := (mfderiv I 𝓘(ℝ, ℝ × V) Φ y (X y) : ℝ × V).1
  let X₁ (y : M) : TangentSpace I y := (b y)⁻¹ • X y
  have hX₁ (t : ℝ) (ht : t ∈ Icc τ₀ τ₁) : X₁ (γ t) = (h t)⁻¹ • X (γ t) := by
    have hb : b (γ t) = h t := (congrArg Prod.fst (hXu t ht)).trans (mul_one _)
    simp only [X₁, hb]
  have hXsymm (t : ℝ) (ht : t ∈ Icc τ₀ τ₁) :
      X₁ (γ t) = mfderiv 𝓘(ℝ, ℝ × V) I Φ.symm (t, ζ t) ((1 : ℝ), u t) := by
    have h1 : X (γ t) = mfderiv 𝓘(ℝ, ℝ × V) I Φ.symm (t, ζ t) (h t • ((1 : ℝ), u t)) :=
      (Φ.isInvertible_mfderiv hn (Φ.map_target (hmem t ht))).injective
        ((hXu t ht).trans (Φ.mfderiv_apply_mfderiv_symm_apply hn (hmem t ht) _).symm)
    rw [hX₁ t ht, inv_smul_eq_iff₀ (hpos t ht).ne', h1]
    exact map_smul _ _ _
  have hγ : IsMIntegralCurveOn γ X₁ (Icc τ₀ τ₁) := fun t ht ↦ by
    have hd := ((Φ.symm.mdifferentiableAt hn (hmem t ht)).hasMFDerivAt.comp t
      ((hasDerivAt_id t).prodMk (hζ t ht)).hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt
        (s := Icc τ₀ τ₁)
    have heq : (1 : ℝ →L[ℝ] ℝ).smulRight (X₁ (γ t)) =
        mfderiv 𝓘(ℝ, ℝ × V) I Φ.symm (t, ζ t) ∘L .toSpanSingleton ℝ ((1 : ℝ), u t) := by
      refine ContinuousLinearMap.ext_ring ?_
      rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul, hXsymm t ht,
        ContinuousLinearMap.comp_apply]
      exact congrArg (mfderiv 𝓘(ℝ, ℝ × V) I Φ.symm (t, ζ t))
        ((ContinuousLinearMap.toSpanSingleton_apply _ _ _).trans (one_smul ℝ _)).symm
    rw [heq]
    exact hd
  obtain ⟨T, hT, ψ, hψ0, hψT, hψ⟩ := hγ.exists_isMIntegralCurveOn_comp_Icc hτ hh hpos
    (Y := X) fun t ht ↦ by rw [hX₁ t ht, smul_inv_smul₀ (hpos t ht).ne']
  have h := eqOn_globalFlow_of_isMIntegralCurveOn hX hc hψ isPreconnected_Icc
    (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le)
  simp only [comp_apply, hψ0, hψT] at h
  exact ⟨T, hT, h.symm⟩

omit [FiniteDimensional ℝ E] in
/-- A field `X` with `g (X, ·) = -df` satisfies `df(X) < 0` where `df ≠ 0`. -/
private theorem mvfderiv_lt_zero_of_inner_eq_neg_mvfderiv [IsManifold I 1 M] {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) {y : M}
    {u : TangentSpace I y} (hu : ∀ v, g.inner y u v = -mvfderiv I f y v)
    (hy : mvfderiv I f y ≠ 0) : mvfderiv I f y u < 0 := by
  rw [← neg_pos, ← hu]
  refine g.pos _ _ fun h ↦ hy (ContinuousLinearMap.ext fun v ↦ ?_)
  have h1 := hu v
  rw [h, map_zero, zero_apply] at h1
  exact neg_eq_zero.1 h1.symm

section Steering

variable [I.Boundaryless] [CompactSpace M] [T2Space M] [IsManifold I ∞ M] {ι : Type*}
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
  have : IsManifold I ((k : ℕ∞ω) + 1) M := .of_le (n := ∞) (by exact_mod_cast le_top)
  obtain ⟨X, hX, hgX⟩ : ∃ X : (x : M) → TangentSpace I x, ContMDiff I I.tangent k (T% X) ∧
      ∀ y v, g.inner y (X y) v = -mvfderiv I f y v := by
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    exact ⟨_, contMDiff_neg_mgradient (n := k) hf, g.inner_neg_mgradient_apply f⟩
  obtain ⟨hN, B, hB, hXB⟩ := Φ.exists_contDiffOn_mfderiv_eq_smul hΦ hf hX
  obtain ⟨r, hr, hrN, v, C, hv, hvs, hvB, hδ⟩ := exists_timeDependentFlow_mem_ball hk hN hB
    ⟨hq, mvfderiv_lt_zero_of_inner_eq_neg_mvfderiv g (hgX _) hreg⟩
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
      rw [hΦq, hvB q (hz t ht), ← smul_add]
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
