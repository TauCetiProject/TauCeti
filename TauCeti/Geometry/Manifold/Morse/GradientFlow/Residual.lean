/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.GradientFlow.GDelta
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.Flow.Parametric
import TauCeti.Geometry.Manifold.Flow.Transverse.StableSet
import TauCeti.Geometry.Manifold.Morse.GradientFlow.Immersion
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Metric
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartSectionTopology
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.FixedLocus
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Smoothing
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithGradient

/-!
# Morse–Smale metrics are residual

Let `f` be a Morse function on a compact boundaryless manifold `M`. A Riemannian metric `g` is
*Morse–Smale* for `f` if the unstable and stable manifolds of the critical points, for the negative
gradient flow `Bundle.ContMDiffRiemannianMetric.negGradientFlow` of `f`, meet transversally
(`Flow.HasTransverseStableSets`). This file proves that generic metrics are Morse–Smale:

* among the smooth metrics, the Morse–Smale ones are residual in the topology of `C^k` convergence,
  for every `1 ≤ k ≤ ∞`;
* among the `C^k` metrics, `1 ≤ k < ∞`, they are residual in the `C^k` topology. More precisely
  they are the intersection of countably many sets of metrics, each of them dense in the `C^k`
  topology and open already in the `C¹` topology.

No metric is singled out: the metrics are not required to have a special form near the critical
points of `f`, so neither are the gradient fields.

## The proof

That the Morse–Smale metrics form a `Gδ` set is
`Bundle.ContMDiffRiemannianMetric.isGδ_frameTopology_setOf_hasTransverseStableSets_negGradientFlow`;
the point here is density.

Fix critical points `p` and `q`. If `f p ≤ f q`, then the unstable manifold of `p` and the stable
manifold of `q` can meet only at `p = q`, where they are complementary. Otherwise there is a regular
value `c` between `f q` and `f p`. The stable and unstable manifolds of a smooth metric are immersed
Euclidean spaces, and parametric transversality for a finite-dimensional family of vector fields
supported near the level `c` gives arbitrarily small smooth perturbations of the field `-grad_g f`
for which the two manifolds are transverse
(`TauCeti.exists_frequently_span_unstableSet_sup_span_stableSet_eq_top`). A small perturbation of
`-grad_g f` which is supported away from the critical points is `-grad_{g'} f` for a metric `g'`
near `g` (`Bundle.ContMDiffRiemannianMetric.eventually_exists_mem_inner_add_eq_neg_mvfderiv`). So
the metrics which are transverse for the pair `(p, q)` are dense in the `C^∞` topology.

These sets of metrics are contained in countably many open sets whose intersection consists of the
Morse–Smale metrics. As the smooth metrics form a Baire space, the Morse–Smale metrics are dense
among them, for the `C^∞` topology and hence for the coarser ones. Finally, smooth metrics are dense
among the `C^k` metrics.

## Main results

All in the namespace `Bundle.ContMDiffRiemannianMetric`.

* `eventually_exists_mem_inner_add_eq_neg_mvfderiv`: small perturbations of a negative gradient
  field, supported away from the critical points, are negative gradient fields of nearby metrics.
* `exists_mem_span_negGradientFlow_eq_top_inner_eq_of_notMem`: metrics transverse for one pair of
  critical points, equal to a given metric away from one level and as near to it as desired.
* `dense_chartCkTopology_setOf_hasTransverseStableSets_negGradientFlow` and
  `mem_residual_chartCkTopology_setOf_hasTransverseStableSets_negGradientFlow`: Morse–Smale metrics
  are dense, and residual, among the smooth metrics.
* `dense_frameTopology_setOf_hasTransverseStableSets_negGradientFlow` and
  `mem_residual_frameTopology_setOf_hasTransverseStableSets_negGradientFlow`: they are dense, and
  residual, among the `C^k` metrics.
* `exists_isOpen_dense_hasTransverseStableSets_negGradientFlow_iff`: among the `C^k` metrics, they
  are a countable intersection of `C¹`-open and `C^k`-dense sets.

## References

* S. Smale, *On gradient dynamical systems*, Annals of Mathematics **74** (1961), 199–206.
* J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*, Springer, 1982, Chapter 3.
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Section 2.2.
* M. Schwarz, *Morse Homology*, Progress in Mathematics 111, Birkhäuser, 1993, Section 2.3.
-/

public section

open Bundle Filter Function Set Topology TauCeti TauCeti.Manifold TopologicalSpace
open scoped ContDiff Manifold TauCeti.MetricCInfty

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {f : M → ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The negative gradient of `f` does not vanish at the regular points of `f`. -/
private theorem ne_zero_of_inner_eq_neg_mvfderiv
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {y : M}
    {u : TangentSpace I y} (hu : ∀ v, g.inner y u v = -mvfderiv I f y v)
    (hy : y ∉ criticalPoints I f) : u ≠ 0 := by
  rintro rfl
  refine hy (mem_criticalPoints.2 (ContinuousLinearMap.ext fun v ↦ ?_))
  simpa using (hu v).symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- If `f` decreases along the smooth field `X` on a compact set, it decreases there along `X + W·w`
for all small `w`. -/
private theorem eventually_forall_mvfderiv_add_lt_zero (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    {W : (x : M) → Λ →L[ℝ] TangentSpace I x}
    (hW : ∀ w, ContMDiff I I.tangent ∞ (T% fun x ↦ W x w)) {K : Set M} (hK : IsCompact K)
    (hfX : ∀ y ∈ K, mvfderiv I f y (X y) < 0) :
    ∀ᶠ w in 𝓝 0, ∀ y ∈ K, mvfderiv I f y (X y + W y w) < 0 := by
  have hcont : Continuous fun z : Λ × M ↦ mvfderiv I f z.2 (X z.2 + W z.2 z.1) :=
    (hf.contMDiff_mvfderiv_apply (m := ∞) (by simp)).continuous.comp
      (hX.add_clm_apply_param hW).continuous
  exact hK.eventually_forall_of_forall_eventually fun y hy ↦
    hcont.continuousAt.eventually_lt continuousAt_const <| by simpa using hfX y hy

/-- **Small perturbations of a negative gradient field are negative gradient fields of nearby
metrics.** Let `X` be a smooth vector field which is the negative gradient of `f` for `g`, and let
`W · w` be smooth fields depending linearly on `w` in a finite-dimensional space, which vanish
outside a compact set `K` containing no critical point of `f`. For small `w`, the field `X + W · w`
is the negative gradient of `f` for a metric which is as near to `g` as desired in the `C^∞`
topology, and equal to `g` outside `K`. -/
theorem eventually_exists_mem_inner_add_eq_neg_mvfderiv [T2Space M]
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X)) (hgX : ∀ y v, g.inner y (X y) v = -mvfderiv I f y v)
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    {W : (x : M) → Λ →L[ℝ] TangentSpace I x}
    (hW : ∀ w, ContMDiff I I.tangent ∞ (T% fun x ↦ W x w)) {K : Set M} (hK : IsCompact K)
    (hKf : Disjoint K (criticalPoints I f)) (hWK : ∀ x ∉ K, W x = 0)
    {𝒲 : Set (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))} (h𝒲 : 𝒲 ∈ 𝓝 g) :
    ∀ᶠ w in 𝓝 0, ∃ g' ∈ 𝒲, (∀ x ∉ K, g'.inner x = g.inner x) ∧
      ∀ y v, g'.inner y (X y + W y w) v = -mvfderiv I f y v := by
  have hV := hX.add_clm_apply_param hW
  have hWx {x : M} (hx : x ∉ K) (w : Λ) : X x + W x w = X x := by
    rw [hWK x hx]
    exact add_zero (X x)
  have hU : IsOpen (criticalPoints I f)ᶜ :=
    (isClosed_criticalPoints (hf.of_le (by simp))).isOpen_compl
  have hKU : K ⊆ (criticalPoints I f)ᶜ := hKf.subset_compl_right
  -- The function `f` decreases along `X` at the regular points, hence along `X + W · w`.
  have hneg (y : M) (hy : y ∈ (criticalPoints I f)ᶜ) : mvfderiv I f y (X y) < 0 := by
    have h := g.pos y (X y) (g.ne_zero_of_inner_eq_neg_mvfderiv (hgX y) hy)
    rwa [hgX, neg_pos] at h
  obtain ⟨O, hO, hOo, h0O⟩ := eventually_nhds_iff.1 <|
    eventually_forall_mvfderiv_add_lt_zero hf hX hW hK fun y hy ↦ hneg y (hKU hy)
  let P : Opens Λ := ⟨O, hOo⟩
  have hα := ((hf.of_le (n := ∞) (m := ∞ + 1)
    (by simp)).contMDiff_totalSpaceMk_mvfderiv.neg_section).contMDiffOn (s := (criticalPoints I f)ᶜ)
  have hVP (w : P) : ContMDiff I I.tangent ∞ (T% fun x ↦ X x + W x w) :=
    ContMDiff.apply_param (v := fun w x ↦ X x + W x w) hV (w : Λ)
  have hpos (w : P) (y : M) (hy : y ∈ (criticalPoints I f)ᶜ) :
      0 < (-mvfderiv I f) y (X y + W y w) := by
    refine neg_pos.2 ?_
    by_cases hyK : y ∈ K
    · exact hO w w.property y hyK
    · rw [hWx hyK]
      exact hneg y hy
  have hgV (w : P) (y : M) (hy : y ∉ K) (v : TangentSpace I y) :
      g.inner y (X y + W y w) v = (-mvfderiv I f) y v := by
    rw [hWx hy, hgX, Pi.neg_apply, neg_apply]
  let G (w : P) := g.withGradientOn (-mvfderiv I f) (fun x ↦ X x + W x w) hU hK.isClosed hKU hα
    (hVP w).contMDiffOn (hpos w) fun y hy ↦ hgV w y hy.2
  have hG : Continuous G := continuous_chartCInftyTopology_of_contMDiff (I' := 𝓘(ℝ, Λ))
    (contMDiff_withGradientOn_family
      ((hV.comp (contMDiff_subtypeVal.prodMap contMDiff_id)).contMDiffOn)
      (fun w ↦ (hVP w).contMDiffOn) hpos fun w y hy ↦ hgV w y hy.2)
  have hG₀ : G ⟨0, h0O⟩ = g := by
    ext y v w
    by_cases hy : y ∈ K
    · rw [withGradientOn_inner_of_mem (b := y) (hKU hy),
        ContinuousLinearMap.withGradient_eq_self fun z ↦ by
          rw [map_zero, add_zero, hgX, Pi.neg_apply, neg_apply]]
    · rw [withGradientOn_inner_of_notMem hy]
  have hev : ∀ᶠ w : P in 𝓝 ⟨0, h0O⟩, G w ∈ 𝒲 := hG.continuousAt.eventually_mem (hG₀ ▸ h𝒲)
  rw [nhds_subtype_eq_comap, eventually_comap] at hev
  filter_upwards [hev, hOo.mem_nhds h0O] with w hw hwO
  refine ⟨G ⟨w, hwO⟩, hw ⟨w, hwO⟩ rfl, fun x hx ↦ withGradientOn_inner_of_notMem hx, fun y v ↦ ?_⟩
  by_cases hy : y ∈ K
  · rw [withGradientOn_inner_apply_left_self (b := y) (hKU hy), Pi.neg_apply, neg_apply]
  · rw [withGradientOn_inner_of_notMem hy]
    exact hgV ⟨w, hwO⟩ y hy v

variable [CompactSpace M] [T2Space M]

/-- **Metrics transverse for one pair of critical points, near a given metric.** Let `p` and `q` be
nondegenerate critical points of the smooth function `f` on a compact boundaryless manifold, and `c`
a regular value of `f` with `f q < c < f p`. In every neighbourhood of a smooth metric `g` for the
`C^∞` topology there is a metric, equal to `g` at the points whose value is not near `c`, for whose
negative gradient flow the unstable set of `p` and the stable set of `q` are transverse. -/
theorem exists_mem_span_negGradientFlow_eq_top_inner_eq_of_notMem
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {p q : M}
    (hp : IsManifoldNondegenerateCriticalPoint I f p)
    (hq : IsManifoldNondegenerateCriticalPoint I f q) {c : ℝ} (hqc : f q < c) (hcp : c < f p)
    (hc : ∀ y, f y = c → y ∉ criticalPoints I f) {V : Set ℝ} (hV : V ∈ 𝓝 c)
    {𝒲 : Set (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))} (h𝒲 : 𝒲 ∈ 𝓝 g) :
    ∃ g' ∈ 𝒲, (∀ x, f x ∉ V → g'.inner x = g.inner x) ∧
      let φ := g'.negGradientFlow (by simp) (hf.of_le (by simp))
      ∀ y ∈ φ.unstableSet p, y ∈ φ.stableSet q →
        Submodule.span ℝ (mtangentConeAt I (φ.unstableSet p) y) ⊔
          Submodule.span ℝ (mtangentConeAt I (φ.stableSet q) y) = ⊤ := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  have : IsManifold I ((⊤ : ℕ∞) + 1) M := this
  have hf' : ContMDiff I 𝓘(ℝ) (∞ + 1) f := hf.of_le (by simp)
  have hf₂ : ContMDiff I 𝓘(ℝ) 2 f := hf.of_le (by simp)
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by simp
  obtain ⟨X, hX, hgX⟩ : ∃ X : (x : M) → TangentSpace I x, ContMDiff I I.tangent ∞ (T% X) ∧
      ∀ y v, g.inner y (X y) v = -mvfderiv I f y v := by
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    exact ⟨_, contMDiff_neg_mgradient (n := ∞) hf', inner_neg_mgradient_apply g f⟩
  have hX₁ := hX.of_le h1
  have hcX := isCompleteVectorField_of_compactSpace hX₁
  have hflow := g.negGradientFlow_eq_globalFlow_of_inner_eq h1 hf₂ hX₁ hcX hgX
  obtain ⟨ιp, hιp, -, -, hrp⟩ := hp.exists_isImmersion_range_eq_unstableSet (n := ⊤) g le_top hf'
  obtain ⟨ιq, hιq, -, -, hrq⟩ := hq.exists_isImmersion_range_eq_stableSet (n := ⊤) g le_top hf'
  rw [hflow] at hrp hrq
  -- Perturb the negative gradient field near the level `c`, away from the critical points.
  have hN : f ⁻¹' V ∩ (criticalPoints I f)ᶜ ∈ 𝓝ˢ (f ⁻¹' {c}) :=
    mem_nhdsSet_iff_forall.2 fun y (hy : f y = c) ↦
      inter_mem (hf.continuous.continuousAt.preimage_mem_nhds (hy ▸ hV))
        ((isClosed_criticalPoints (hf.of_le h1)).isOpen_compl.mem_nhds (hc y hy))
  obtain ⟨n, W, hW, ⟨K, hKN, hK, hWK⟩, hfreq⟩ :=
    exists_frequently_span_unstableSet_sup_span_stableSet_eq_top hX hX₁ hcX hf.continuous
      (fun y t ht hy ↦ by
        rw [← hflow] at hy ⊢
        exact g.apply_negGradientFlow_lt h1 hf₂ ht hy)
      hιp.contMDiff hιq.contMDiff hrp hrq (sub_one_lt c) hqc hcp
      (fun y hy ↦ g.ne_zero_of_inner_eq_neg_mvfderiv (hgX y) (hc y hy)) hN
  obtain ⟨w, hw, g', hg', hg'K, hg'X⟩ := (hfreq.and_eventually
    (eventually_exists_mem_inner_add_eq_neg_mvfderiv hf hX hgX hW hK
      (disjoint_left.2 fun x hx ↦ (hKN hx).1.2) hWK h𝒲)).exists
  refine ⟨g', hg', fun x hx ↦ hg'K x fun h ↦ hx (hKN h).1.1, ?_⟩
  have hY : ContMDiff I I.tangent 1 (T% fun x ↦ X x + W x w) := hX₁.add_section ((hW w).of_le h1)
  rw [g'.negGradientFlow_eq_globalFlow_of_inner_eq h1 hf₂ hY
    (isCompleteVectorField_of_compactSpace hY) hg'X]
  exact hw hY _

/-- **Transversality for one pair of critical points is dense.** For critical points `p` and
`q` of a Morse function on a compact boundaryless manifold, the smooth metrics for which the
unstable set of `p` and the stable set of `q` are transverse are dense in the `C^∞` topology. -/
private theorem dense_setOf_span_negGradientFlow_eq_top (hf : IsMorse I f) {p q : M}
    (hp : p ∈ criticalPoints I f) (hq : q ∈ criticalPoints I f) :
    Dense {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) |
      let φ := g.negGradientFlow (by simp) (hf.contMDiff.of_le (by simp))
      ∀ y ∈ φ.unstableSet p, y ∈ φ.stableSet q →
        Submodule.span ℝ (mtangentConeAt I (φ.unstableSet p) y) ⊔
          Submodule.span ℝ (mtangentConeAt I (φ.stableSet q) y) = ⊤} := by
  have hf₂ : ContMDiff I 𝓘(ℝ) 2 f := hf.contMDiff.of_le (by simp)
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by simp
  have hnd {x : M} (hx : x ∈ criticalPoints I f) :=
    hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx
  rcases lt_or_ge (f q) (f p) with hqp | hpq
  · -- There is a regular value between `f q` and `f p`, as there are finitely many critical ones.
    obtain ⟨c, ⟨hqc, hcp⟩, hc⟩ :=
      (Ioo_infinite hqp).exists_notMem_finite (hf.finite_criticalPoints.image f)
    refine fun g ↦ mem_closure_iff_nhds.2 fun 𝒲 h𝒲 ↦ ?_
    obtain ⟨g', hg', -, h⟩ := exists_mem_span_negGradientFlow_eq_top_inner_eq_of_notMem g
      hf.contMDiff (hnd hp) (hnd hq) hqc hcp (fun y hy h ↦ hc ⟨y, h, hy⟩) univ_mem h𝒲
    exact ⟨g', hg', h⟩
  · -- An orbit from `p` to `q` is constant, and then `p = q`.
    have hfc := hf.contMDiff.continuous
    refine fun g ↦ subset_closure fun y hyp hyq ↦ ?_
    have hlt := fun y t ht hy ↦ g.apply_negGradientFlow_lt h1 hf₂ (x := y) (t := t) ht hy
    have hfix : ∀ t, g.negGradientFlow h1 hf₂ t y = y := by
      by_contra hne
      exact hpq.not_gt ((Flow.lt_of_mem_closure_stableSet hfc hlt
        (subset_closure hyq) hne).trans (Flow.lt_of_mem_closure_unstableSet hfc hlt
          (subset_closure hyp) hne))
    obtain rfl := Flow.eq_of_mem_unstableSet hfix hyp
    obtain rfl := Flow.eq_of_mem_stableSet hfix hyq
    open IsManifoldNondegenerateCriticalPoint in
    exact span_mtangentConeAt_unstableSet_sup_span_mtangentConeAt_stableSet_negGradientFlow_self
      g h1 hf₂ (hnd hp)

/-- **Morse–Smale metrics are dense among smooth metrics.** Let `f` be a Morse function on a
compact boundaryless manifold. The smooth metrics for which the unstable and stable sets of the
negative gradient flow of `f` meet transversally are dense in the topology of `C^k` convergence, for
every `k ≤ ∞`. -/
theorem dense_chartCkTopology_setOf_hasTransverseStableSets_negGradientFlow (k : ℕ∞)
    (hf : IsMorse I f) :
    letI := chartCkTopology (I := I) (M := M) k
    Dense {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) |
      (g.negGradientFlow (by simp) (hf.contMDiff.of_le (by simp))).HasTransverseStableSets
        I} := by
  -- It suffices to prove density for the finest of these topologies, which is a Baire topology.
  suffices h : Dense {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) |
      (g.negGradientFlow (by simp) (hf.contMDiff.of_le (by simp))).HasTransverseStableSets
        I} from
    fun g ↦ closure.mono (antitone_chartCkTopology (le_top : k ≤ ⊤)) (h g)
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  let e (x₀ : M) := trivializationAt (symmetricBilinearMaps ℝ E ℝ)
    (fun x : M ↦ symmetricBilinearMaps ℝ (TangentSpace I x) ℝ) x₀
  let U (x₀ : M) : Opens M := ⟨(e x₀).baseSet, (e x₀).open_baseSet⟩
  have : BaireSpace (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) := by
    have hcover (x : M) : ∃ i, x ∈ U i := ⟨x, mem_baseSet_trivializationAt _ _ x⟩
    rw [chartCInftyTopology_eq_frameTopology e U (fun _ ↦ subset_rfl) hcover]
    exact baireSpace_frameTopology e U (fun _ ↦ subset_rfl) hcover
  have hf₂ : ContMDiff I 𝓘(ℝ) 2 f := hf.contMDiff.of_le (by simp)
  have hnd {x : M} (hx : x ∈ criticalPoints I f) :=
    hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx
  have hfin := hf.finite_criticalPoints.countable
  choose! N hN using fun x (hx : x ∈ criticalPoints I f) ↦
    (hnd hx).exists_isCompact_criticalPoints_inter_subset
  refine dense_of_mem_residual ?_
  simp only [hasTransverseStableSets_negGradientFlow_iff hf₂ _ _ hN, ofPred_forall]
  refine (countable_bInter_mem hfin).2 fun p hp ↦
    (countable_bInter_mem hfin).2 fun q hq ↦ countable_iInter_mem.2 fun n ↦ ?_
  simp only [← ofPred_forall]
  refine residual_of_dense_open (isOpen_chartCkTopology_setOf_forall_span_negGradientFlow_eq_top
    hf₂ (k := ⊤) le_top (hnd hp) (hnd hq) (hN p hp).2.1 (hN q hq).2.1 (hN p hp).2.2
    (hN q hq).2.2 0 n) ((dense_setOf_span_negGradientFlow_eq_top hf hp hq).mono ?_)
  -- Points on the confined orbits lie in the unstable set of `p` and the stable set of `q`.
  intro g hg y hyp hyq
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by simp
  have hlt := fun y t ht hy ↦ g.apply_negGradientFlow_lt h1 hf₂ (x := y) (t := t) ht hy
  have hfix {x : M} (hx : x ∈ criticalPoints I f) (y : M) (hy : y ∈ N x)
      (h : ∀ t, g.negGradientFlow h1 hf₂ t y = y) : y = x :=
    (hN x hx).2.2 ⟨(g.forall_negGradientFlow_eq_self_iff h1 hf₂ y).1 h, hy⟩
  exact hg y (Flow.mem_unstableSet_of_eventually_mem hf₂.continuous hlt (hN p hp).2.1 (hfix hp)
    (eventually_atBot.2 ⟨0, hyp⟩)) (Flow.mem_stableSet_of_eventually_mem hf₂.continuous hlt
      (hN q hq).2.1 (hfix hq) (eventually_atTop.2 ⟨n, hyq⟩))

/-- **Morse–Smale metrics are residual among smooth metrics.** Let `f` be a Morse function on a
compact boundaryless manifold. The smooth metrics for which the unstable and stable sets of the
negative gradient flow of `f` meet transversally are residual in the topology of `C^k` convergence,
for every `k ≥ 1`, including `k = ∞`. -/
theorem mem_residual_chartCkTopology_setOf_hasTransverseStableSets_negGradientFlow {k : ℕ∞}
    (hk : 1 ≤ k) (hf : IsMorse I f) :
    letI := chartCkTopology (I := I) (M := M) k
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) |
      (g.negGradientFlow (by simp) (hf.contMDiff.of_le (by simp))).HasTransverseStableSets I} ∈
      residual _ :=
  let _ := chartCkTopology (I := I) (M := M) k
  residual_of_dense_Gδ
    (isGδ_chartCkTopology_setOf_hasTransverseStableSets_negGradientFlow _ hk
      fun _ hx ↦ hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx)
    (dense_chartCkTopology_setOf_hasTransverseStableSets_negGradientFlow k hf)

section FiniteOrder

variable {k : ℕ} {ι : Type*}
  (e : ι → Trivialization (symmetricBilinearMaps ℝ E ℝ)
    (π (symmetricBilinearMaps ℝ E ℝ)
      (fun x : M ↦ symmetricBilinearMaps ℝ (TangentSpace I x) ℝ)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) (hcover : ∀ x, ∃ i, x ∈ U i)
  (hk : 1 ≤ k) (hf : IsMorse I f)

include hcover

/-- **Morse–Smale metrics are dense among `C^k` metrics.** Let `f` be a Morse function on a compact
boundaryless manifold. The `C^k` metrics, `1 ≤ k < ∞`, for which the unstable and stable sets of the
negative gradient flow of `f` meet transversally are dense in the `C^k` topology. -/
theorem dense_frameTopology_setOf_hasTransverseStableSets_negGradientFlow :
    letI := frameTopology I k e U hU
    Dense {g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x) |
      (g.negGradientFlow (by exact_mod_cast hk)
        (hf.contMDiff.of_le (by simp))).HasTransverseStableSets I} := by
  let _ := frameTopology I k e U hU
  let _ := chartCkTopology (I := I) (M := M) k
  refine ((denseRange_ofLE_frameTopology (k := k) e U hU hcover).dense_image
    (continuous_ofLE_chartCkTopology le_rfl e U hU hcover)
    (dense_chartCkTopology_setOf_hasTransverseStableSets_negGradientFlow k hf)).mono ?_
  rintro _ ⟨g, hg, rfl⟩
  exact (congrArg (Flow.HasTransverseStableSets I)
    (g.negGradientFlow_ofLE _ (by exact_mod_cast hk) (by simp))).mpr hg

/-- **Morse–Smale metrics are residual among `C^k` metrics.** Let `f` be a Morse function on a
compact boundaryless manifold. The `C^k` metrics, `1 ≤ k < ∞`, for which the unstable and stable
sets of the negative gradient flow of `f` meet transversally are residual in the `C^k` topology. -/
theorem mem_residual_frameTopology_setOf_hasTransverseStableSets_negGradientFlow :
    letI := frameTopology I k e U hU
    {g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x) |
      (g.negGradientFlow (by exact_mod_cast hk)
        (hf.contMDiff.of_le (by simp))).HasTransverseStableSets I} ∈ residual _ :=
  let _ := frameTopology I k e U hU
  residual_of_dense_Gδ
    (isGδ_frameTopology_setOf_hasTransverseStableSets_negGradientFlow _ hk e U hU hcover
      fun _ hx ↦ hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx)
    (dense_frameTopology_setOf_hasTransverseStableSets_negGradientFlow e U hU hcover hk hf)

/-- **The Morse–Smale condition is a countable conjunction of `C¹`-open and `C^k`-dense
conditions.** Let `f` be a Morse function on a compact boundaryless manifold and `1 ≤ k < ∞`. There
are countably many sets `O n` of `C¹` metrics, open in the `C¹` topology, which contain a dense set
of `C^k` metrics for the `C^k` topology, such that the unstable and stable sets of the negative
gradient flow of `f` for a `C^k` metric `g` meet transversally if and only if `g` lies in every
`O n`. -/
theorem exists_isOpen_dense_hasTransverseStableSets_negGradientFlow_iff :
    ∃ O : ℕ → Set (ContMDiffRiemannianMetric I 1 E (fun x : M ↦ TangentSpace I x)),
      (∀ n, IsOpen[frameTopology I 1 e U hU] (O n)) ∧
      (∀ n, letI := frameTopology I k e U hU
        Dense {g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x) |
          g.ofLE (by exact_mod_cast hk) ∈ O n}) ∧
      ∀ g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x),
        (g.negGradientFlow (by exact_mod_cast hk)
          (hf.contMDiff.of_le (by simp))).HasTransverseStableSets I ↔
          ∀ n, g.ofLE (by exact_mod_cast hk) ∈ O n := by
  let _ := frameTopology I k e U hU
  let _ := frameTopology I 1 e U hU
  have hf₂ : ContMDiff I 𝓘(ℝ) 2 f := hf.contMDiff.of_le (by simp)
  have hG : IsGδ {g : ContMDiffRiemannianMetric I 1 E (fun x : M ↦ TangentSpace I x) |
      (g.negGradientFlow le_rfl hf₂).HasTransverseStableSets I} :=
    isGδ_frameTopology_setOf_hasTransverseStableSets_negGradientFlow hf₂ (k := 1) le_rfl
      e U hU hcover fun _ hx ↦ hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx
  obtain ⟨O, hO, hOeq⟩ := hG.eq_iInter_nat
  have h1 : (1 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have hiff (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)) :
      (g.negGradientFlow h1 hf₂).HasTransverseStableSets I ↔ ∀ n, g.ofLE h1 ∈ O n := by
    rw [← mem_iInter, ← hOeq, ← g.negGradientFlow_ofLE hf₂ le_rfl h1]
    rfl
  exact ⟨O, hO, fun n ↦ (dense_frameTopology_setOf_hasTransverseStableSets_negGradientFlow
    e U hU hcover hk hf).mono fun g hg ↦ (hiff g).1 hg n, hiff⟩

end FiniteOrder

end Bundle.ContMDiffRiemannianMetric
