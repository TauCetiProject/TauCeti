/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.Flow.StableTransversality
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.SectionTopology
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Descent
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ExponentialDichotomy
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Metric
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartSectionTopology
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.OpenCondition
import TauCeti.Geometry.Manifold.VectorField.HyperbolicZero.Transverse

/-!
# The metrics with transverse stable and unstable manifolds form a `Gδ` set

Let `f` be a `C²` function with nondegenerate critical points on a compact boundaryless manifold.
A `C¹` Riemannian metric `g` has a negative gradient flow
(`Bundle.ContMDiffRiemannianMetric.negGradientFlow`), and the pair `(f, g)` is *Morse–Smale* if the
unstable and stable manifolds of the critical points for this flow meet transversally
(`Flow.HasTransverseStableSets`). This file proves that the Morse–Smale metrics form a `Gδ` set:

* among the `C^k` metrics, `k ≥ 1`, with the topology of `C^k` convergence;
* among the smooth metrics, already with the topology of `C¹` convergence.

No special form of the metric near the critical points is assumed, and `f` need only be `C²`.
Only openness is treated here. Density of the Morse–Smale metrics is a separate statement, which
together with this one makes them residual.

The rest points of the flow are the critical points of `f`, whatever the metric. Choose for each of
them a compact neighbourhood `N p` containing no other critical point. By
`Flow.hasTransverseStableSets_iff` the flow is Morse–Smale if and only if, for all critical points
`p`, `q` and all `n : ℕ`, the unstable set of `p` and the stable set of `q` are transverse at the
points whose orbit lies in `N p` up to time `0` and in `N q` from time `n` on. There are countably
many such conditions, and each of them is open in the metric
(`Bundle.ContMDiffRiemannianMetric.isOpen_frameTopology_setOf_forall_span_negGradientFlow_eq_top`),
because the local stable and unstable manifolds depend `C¹` on the vector field
(`TauCeti.eventually_forall_span_unstableSet_sup_span_stableSet_eq_top`).

## Main declarations

* `Bundle.ContMDiffRiemannianMetric.negGradientFlow`: the negative gradient flow of a function on a
  compact manifold, for a given metric.
* `Bundle.ContMDiffRiemannianMetric.isOpen_frameTopology_setOf_forall_span_negGradientFlow_eq_top`:
  transversality along orbits confined near two critical points is open in the metric.
* `isGδ_frameTopology_setOf_hasTransverseStableSets_negGradientFlow` and
  `isGδ_chartCkTopology_setOf_hasTransverseStableSets_negGradientFlow` (in the namespace
  `Bundle.ContMDiffRiemannianMetric`): the `C^k` metrics, and the smooth metrics, for which `f` is
  Morse–Smale form a `Gδ` set.

## References

* S. Smale, *On gradient dynamical systems*, Annals of Mathematics **74** (1961), 199–206.
* J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*, Springer, 1982, Chapter 3.
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Section 2.2.
-/

public section

open Bundle Filter Set Topology TauCeti TauCeti.Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  {f : M → ℝ}

section Flow

variable [IsManifold I 2 M] {m n : ℕ∞ω}
  (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hn : 1 ≤ n)
  (hf : ContMDiff I 𝓘(ℝ) 2 f)

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
include hn hf in
private theorem contMDiff_neg_mgradient_one :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    ContMDiff I I.tangent 1 (fun y ↦ (⟨y, (-mgradient I f) y⟩ : TangentBundle I M)) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hn
  exact TauCeti.Manifold.contMDiff_neg_mgradient_one hf

/-- The flow of the negative gradient of a `C²` function `f`, for a Riemannian metric `g` of class
at least `C¹` on a compact manifold. -/
noncomputable def negGradientFlow : Flow ℝ M :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  globalFlow (-mgradient I f) (g.contMDiff_neg_mgradient_one hn hf)
    (isCompleteVectorField_of_compactSpace (g.contMDiff_neg_mgradient_one hn hf))

/-- The negative gradient flow of a metric is the global flow of its negative gradient field. -/
theorem negGradientFlow_eq_globalFlow :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    ∀ (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, (-mgradient I f) y⟩ : TangentBundle I M)))
      (hc : IsCompleteVectorField (-mgradient I f)),
      g.negGradientFlow hn hf = globalFlow (-mgradient I f) hv hc :=
  fun _ _ ↦ (rfl)

/-- Lowering the regularity of a metric does not change its negative gradient flow. -/
@[simp]
theorem negGradientFlow_ofLE (hm : 1 ≤ m) (hmn : m ≤ n) :
    (g.ofLE hmn).negGradientFlow hm hf = g.negGradientFlow (hm.trans hmn) hf := by
  ext t x
  rw [negGradientFlow, negGradientFlow, globalFlow_apply, globalFlow_apply]
  exact congrArg (fun r : RiemannianMetric (fun x : M ↦ TangentSpace I x) ↦
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨r⟩
    maximalIntegralCurve (-mgradient I f) x t) (g.toRiemannianMetric_ofLE hmn)

/-- The rest points of the negative gradient flow of `f` are the critical points of `f`. -/
theorem forall_negGradientFlow_eq_self_iff (x : M) :
    (∀ t, g.negGradientFlow hn hf t x = x) ↔ x ∈ criticalPoints I f := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [mem_criticalPoints, ← mgradient_eq_zero_iff, ← neg_eq_zero]
  exact forall_globalFlow_eq_self_iff _ _ x

/-- The function `f` decreases strictly along the nonconstant orbits of its negative gradient
flow. -/
theorem apply_negGradientFlow_lt {t : ℝ} {x : M} (ht : 0 < t)
    (hx : g.negGradientFlow hn hf t x ≠ x) : f (g.negGradientFlow hn hf t x) < f x := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact ContMDiff.apply_globalFlow_lt_of_smul_neg_mgradient _ _
    (fun _ _ ↦ ⟨1, zero_le_one, (one_smul ℝ _).symm⟩) ht hx

/-- The time maps of the negative gradient flow of a `C¹` metric are `C¹`. -/
theorem contMDiff_negGradientFlow_apply (t : ℝ) : ContMDiff I I 1 (g.negGradientFlow hn hf t) := by
  have : IsManifold I ((1 : ℕ∞) : ℕ∞ω) M := inferInstanceAs (IsManifold I 1 M)
  exact contMDiff_globalFlow_apply _ (n := 1) le_rfl (g.contMDiff_neg_mgradient_one hn hf) t

end Flow

/-- The condition that the unstable set of `p` and the stable set of `q` are transverse at the
orbits confined to `A` up to time `a` and to `B` from time `b` on, for the negative gradient flow,
is open along `C¹` families of metrics. -/
private theorem isOpen_setOf_forall_span_family [IsManifold I 2 M]
    (hf : ContMDiff I 𝓘(ℝ) 2 f) {p q : M}
    (hp : IsManifoldNondegenerateCriticalPoint I f p)
    (hq : IsManifoldNondegenerateCriticalPoint I f q) {A B : Set M} (hA : IsCompact A)
    (hB : IsCompact B) (hAp : criticalPoints I f ∩ A ⊆ {p}) (hBq : criticalPoints I f ∩ B ⊆ {q})
    (a b : ℝ) {g : ℝ → ContMDiffRiemannianMetric I 1 E (fun x : M ↦ TangentSpace I x)}
    (hg : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun z : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) z.2
        ((g z.1).inner z.2))) :
    IsOpen {s | let φ := (g s).negGradientFlow le_rfl hf
      ∀ y, (∀ t ≤ a, φ t y ∈ A) → (∀ t ≥ b, φ t y ∈ B) →
        Submodule.span ℝ (mtangentConeAt I (φ.unstableSet p) y) ⊔
          Submodule.span ℝ (mtangentConeAt I (φ.stableSet q) y) = ⊤} := by
  let V (s : ℝ) : (x : M) → TangentSpace I x :=
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g s).toRiemannianMetric⟩
    fun x ↦ (-mgradient I f) x
  have hV : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun z : ℝ × M ↦ (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)) := by
    simpa only [V, Pi.neg_apply, ← mgradient_neg] using
      contMDiff_mgradient_family (f := -f) hg (hf.neg.of_le (by norm_num))
  have hc (s : ℝ) : IsCompleteVectorField (V s) :=
    isCompleteVectorField_of_compactSpace ((g s).contMDiff_neg_mgradient_one le_rfl hf)
  have hzero {x : M} (hx : IsManifoldNondegenerateCriticalPoint I f x) (s : ℝ) : V s x = 0 := by
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g s).toRiemannianMetric⟩
    exact neg_eq_zero.2 <| mgradient_eq_zero_iff.2
      (isManifoldNondegenerateCriticalPoint_iff_criticalHessian.mp hx).2.1
  have hre {x : M} (hx : IsManifoldNondegenerateCriticalPoint I f x) (s : ℝ) (z : ℂ)
      (hz : Polynomial.aeval z (vectorFieldChartDerivative I (V s) x).charpoly = 0) :
      z.re ≠ 0 := by
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g s).toRiemannianMetric⟩
    have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
    exact hx.re_ne_zero_of_aeval_charpoly_neg_mgradient (mdifferentiableAt_mgradient (hf x)) hz
  refine isOpen_iff_mem_nhds.2 fun s₀ hs₀ ↦ ?_
  exact eventually_forall_span_unstableSet_sup_span_stableSet_eq_top hV hc
    (.of_forall (hzero hp)) (.of_forall (hzero hq)) (hre hp s₀) (hre hq s₀) hf.continuous
    (fun _ _ ht hy ↦ (g s₀).apply_negGradientFlow_lt le_rfl hf ht hy) hA hB
    (fun y hy h ↦ hAp ⟨((g s₀).forall_negGradientFlow_eq_self_iff le_rfl hf y).1 h, hy⟩)
    (fun y hy h ↦ hBq ⟨((g s₀).forall_negGradientFlow_eq_self_iff le_rfl hf y).1 h, hy⟩) hs₀

section Topology

variable (hf : ContMDiff I 𝓘(ℝ) 2 f)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- If the critical points of `f` are nondegenerate, each of them has a compact neighbourhood
containing no other. -/
private theorem exists_isCompact_criticalPoints_inter_subset [IsManifold I 1 M]
    (hnd : ∀ x ∈ criticalPoints I f, IsManifoldNondegenerateCriticalPoint I f x) (x : M) :
    ∃ N : Set M, x ∈ criticalPoints I f →
      N ∈ 𝓝 x ∧ IsCompact N ∧ criticalPoints I f ∩ N ⊆ {x} := by
  by_cases hx : x ∈ criticalPoints I f
  · have h := eventually_nhdsWithin_iff.1 (hnd x hx).eventually_notMem_criticalPoints
    obtain ⟨N, hN, hNs, hNc⟩ := local_compact_nhds h
    exact ⟨N, fun _ ↦ ⟨hN, hNc, fun y hy ↦ by_contra fun hne ↦ hNs hy.2 hne hy.1⟩⟩
  · exact ⟨∅, fun h ↦ (hx h).elim⟩

section FiniteOrder

variable {k : ℕ} [IsManifold I 2 M] [IsManifold I k M]
  [ContMDiffVectorBundle k E (fun x : M ↦ TangentSpace I x) I] (hk : 1 ≤ k) {ι : Type*}
  (e : ι → Trivialization (symmetricBilinearMaps ℝ E ℝ)
    (π (symmetricBilinearMaps ℝ E ℝ)
      (fun x : M ↦ symmetricBilinearMaps ℝ (TangentSpace I x) ℝ)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) (hcover : ∀ x, ∃ i, x ∈ U i)

include hcover in
/-- **Transversality on confined orbits is an open condition on the metric.** Let `f` be a `C²`
function on a compact manifold, `p` and `q` nondegenerate critical points of `f`, and `A` and `B`
compact sets containing no critical point other than `p` and `q`, respectively. The `C^k` metrics,
`k ≥ 1`, for which the unstable set of `p` and the stable set of `q` are transverse at every point
whose orbit lies in `A` up to time `a` and in `B` from time `b` on, form an open set in the `C^k`
topology. The hypothesis on the regularity of the tangent bundle holds on every smooth manifold. -/
theorem isOpen_frameTopology_setOf_forall_span_negGradientFlow_eq_top {p q : M}
    (hp : IsManifoldNondegenerateCriticalPoint I f p)
    (hq : IsManifoldNondegenerateCriticalPoint I f q) {A B : Set M} (hA : IsCompact A)
    (hB : IsCompact B) (hAp : criticalPoints I f ∩ A ⊆ {p}) (hBq : criticalPoints I f ∩ B ⊆ {q})
    (a b : ℝ) :
    IsOpen[frameTopology I k e U hU]
      {g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x) |
        let φ := g.negGradientFlow (by exact_mod_cast hk) hf
        ∀ y, (∀ t ≤ a, φ t y ∈ A) → (∀ t ≥ b, φ t y ∈ B) →
          Submodule.span ℝ (mtangentConeAt I (φ.unstableSet p) y) ⊔
            Submodule.span ℝ (mtangentConeAt I (φ.stableSet q) y) = ⊤} := by
  simpa only [negGradientFlow_ofLE] using isOpen_frameTopology_of_forall_isOpen hk e U hU hcover
    (P := fun g ↦ let φ := g.negGradientFlow le_rfl hf
      ∀ y, (∀ t ≤ a, φ t y ∈ A) → (∀ t ≥ b, φ t y ∈ B) →
        Submodule.span ℝ (mtangentConeAt I (φ.unstableSet p) y) ⊔
          Submodule.span ℝ (mtangentConeAt I (φ.stableSet q) y) = ⊤)
    fun _ hg ↦ isOpen_setOf_forall_span_family hf hp hq hA hB hAp hBq a b hg

include hcover in
/-- **The Morse–Smale metrics form a `Gδ` set, in finite regularity.** Let `f` be a `C²` function
with nondegenerate critical points on a compact manifold. The `C^k` metrics, `k ≥ 1`, for which the
unstable and stable sets of the negative gradient flow of `f` meet transversally form a `Gδ` set in
the `C^k` topology. -/
theorem isGδ_frameTopology_setOf_hasTransverseStableSets_negGradientFlow
    (hnd : ∀ x ∈ criticalPoints I f, IsManifoldNondegenerateCriticalPoint I f x) :
    letI := frameTopology I k e U hU
    IsGδ {g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x) |
      (g.negGradientFlow (by exact_mod_cast hk) hf).HasTransverseStableSets I} := by
  let := frameTopology I k e U hU
  have hfin : (criticalPoints I f).Finite := by
    simpa only [inter_univ] using
      finite_criticalPoints_inter_of_forall_isManifoldNondegenerateCriticalPoint
        (hf.of_le one_le_two) isCompact_univ fun x hx ↦ hnd x hx.1
  have : Countable (criticalPoints I f) := hfin.countable.to_subtype
  choose N hN using exists_isCompact_criticalPoints_inter_subset hnd
  convert IsGδ.iInter_of_isOpen fun i : criticalPoints I f × criticalPoints I f × ℕ ↦
    isOpen_frameTopology_setOf_forall_span_negGradientFlow_eq_top hf hk e U hU hcover
      (hnd _ i.1.property) (hnd _ i.2.1.property) (hN _ i.1.property).2.1
      (hN _ i.2.1.property).2.1 (hN _ i.1.property).2.2 (hN _ i.2.1.property).2.2 0 i.2.2 using 1
  ext g
  rw [mem_ofPred_eq, Flow.hasTransverseStableSets_iff (N := N)
    (g.contMDiff_negGradientFlow_apply _ hf) hf.continuous
    (fun _ _ ht hy ↦ g.apply_negGradientFlow_lt _ hf ht hy) fun p hp ↦ ?_]
  · simp only [forall_negGradientFlow_eq_self_iff, mem_iInter, Prod.forall, Subtype.forall,
      mem_ofPred_eq]
    exact ⟨fun h p hp q hq n y hyp hyq ↦ h p q hp hq n y hyp hyq,
      fun h p q hp hq n y hyp hyq ↦ h p hp q hq n y hyp hyq⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hN p ((g.forall_negGradientFlow_eq_self_iff _ hf p).1 hp)
    exact ⟨h₁, h₂, fun y hy hfix ↦
      h₃ ⟨(g.forall_negGradientFlow_eq_self_iff _ hf y).1 hfix, hy⟩⟩

end FiniteOrder

section Smooth

variable [IsManifold I ∞ M] {k : ℕ∞} (hk : 1 ≤ k)

include hk in
/-- **The smooth Morse–Smale metrics form a `Gδ` set.** Let `f` be a `C²` function with
nondegenerate critical points on a compact manifold. The smooth metrics for which the unstable and
stable sets of the negative gradient flow of `f` meet transversally form a `Gδ` set in the topology
of `C^k` convergence, for every `k ≥ 1`, including `k = ∞`. -/
theorem isGδ_chartCkTopology_setOf_hasTransverseStableSets_negGradientFlow
    (hnd : ∀ x ∈ criticalPoints I f, IsManifoldNondegenerateCriticalPoint I f x) :
    letI := chartCkTopology (I := I) (M := M) k
    IsGδ {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) |
      (g.negGradientFlow (by simp) hf).HasTransverseStableSets I} := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  let e (x₀ : M) := trivializationAt (symmetricBilinearMaps ℝ E ℝ)
    (fun x : M ↦ symmetricBilinearMaps ℝ (TangentSpace I x) ℝ) x₀
  let U (x₀ : M) : Opens M := ⟨(e x₀).baseSet, (e x₀).open_baseSet⟩
  have hU (x₀ : M) : (U x₀ : Set M) ⊆ (e x₀).baseSet := subset_rfl
  have hcover (x : M) : ∃ i, x ∈ U i := ⟨x, mem_baseSet_trivializationAt _ _ x⟩
  let := chartCkTopology (I := I) (M := M) k
  let := frameTopology I (1 : ℕ∞) e U hU
  have hle : Continuous fun g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) ↦
      g.ofLE (m := (1 : ℕ∞)) (by simp) := by
    rw [continuous_iff_le_induced, ← chartCkTopology_eq_induced_ofLE 1 e U hU hcover]
    exact antitone_chartCkTopology hk
  have h := (isGδ_frameTopology_setOf_hasTransverseStableSets_negGradientFlow hf (k := 1) le_rfl
    e U hU hcover hnd).preimage hle
  convert h using 1
  ext g
  exact iff_of_eq (congrArg (Flow.HasTransverseStableSets I)
    (g.negGradientFlow_ofLE hf le_rfl (by simp)).symm)

end Smooth

end Topology

end Bundle.ContMDiffRiemannianMetric
