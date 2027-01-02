/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2.Real

/-!
# Elliptic regularity of real operators on real sections

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, `V` a smooth real vector bundle over `M` with a smooth Riemannian metric `g`, and `P` a
real operator on the sections of `V` whose complexification `P_ℂ` is an elliptic classical
pseudodifferential operator of order `m ≥ 0`. Let `A` be the realization of `P_ℂ` in `L²(ℂ ⊗ V, μ)`
with domain `H^m(M; ℂ ⊗ V)` (`Bundle.ContMDiffRiemannianMetric.complexifiedRealization`), and `T_P`
the operator it induces on the real space `L²(V, μ)`
(`Bundle.ContMDiffRiemannianMetric.realRealization`). This file passes the elliptic regularity of
`A` to `T_P` and to weak solutions on real sections.

Sobolev regularity of a real section `w ∈ L²(V, μ)` is stated here as the membership of `1 ⊗ w` in
`H^s(M; ℂ ⊗ V)`. No comparison is made with the real Sobolev space `H^s(M; V)` of fixed points of
conjugation (`TauCeti.sectionChartRealSobolevSpace`). For `y` in the domain of `T_P` and `s ≥ 0`,
`1 ⊗ T_P y ∈ H^s(M; ℂ ⊗ V)` exactly when `1 ⊗ y ∈ H^(s + m)(M; ℂ ⊗ V)`
(`Bundle.ContMDiffRiemannianMetric.oneTmulLp_realRealization_mem_range_iff`), and if `T_P y` is the
class of a smooth section `f`, then `y` is the class of a smooth section `u` with `P u = f`
(`Bundle.ContMDiffRiemannianMetric.exists_toLp_eq_of_realRealization_eq_toLp`). The same holds for
weak solutions: if `P` and `Q` are formally adjoint, with `Q_ℂ` elliptic, and `u ∈ L²(V, μ)` is a
weak solution of `Q u = w`, `⟪u, P a⟫ = ⟪w, a⟫` for all smooth sections `a`, then
`1 ⊗ w ∈ H^s(M; ℂ ⊗ V)` exactly when `1 ⊗ u ∈ H^(s + m)(M; ℂ ⊗ V)`
(`TauCeti.oneTmulLp_mem_range_sectionChartSobolevToLpSection_iff_of_forall_inner_eq`), and `u` is
smooth with `Q u = w` when `w` is the class of a smooth section
(`TauCeti.exists_toLp_eq_of_forall_inner_eq`). These follow from elliptic regularity for the
realization of a complexified elliptic operator
(`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevRealization_apply_mem_range_iff`,
`TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_of_sectionChartSobolevRealization_eq_toLp`):
for a graph point `(y, T_P y)` of `T_P`, the pair `(1 ⊗ y, 1 ⊗ T_P y)` lies on the graph of `A`,
and for a weak solution `u` of `Q u = w`, the pair `(1 ⊗ u, 1 ⊗ w)` lies on the graph of the
realization of `Q_ℂ`.

## Main results

* `Bundle.ContMDiffRiemannianMetric.oneTmulLp_realRealization_mem_range_iff`,
  `TauCeti.oneTmulLp_mem_range_sectionChartSobolevToLpSection_iff_of_forall_inner_eq`: elliptic
  regularity of the realization on real sections,
  `1 ⊗ T_P y ∈ H^s(M; ℂ ⊗ V) ↔ 1 ⊗ y ∈ H^(s + m)(M; ℂ ⊗ V)`, and of weak solutions `u` of real
  equations `Q u = w`, `1 ⊗ w ∈ H^s(M; ℂ ⊗ V) ↔ 1 ⊗ u ∈ H^(s + m)(M; ℂ ⊗ V)`.
* `Bundle.ContMDiffRiemannianMetric.exists_toLp_eq_of_realRealization_eq_toLp`,
  `TauCeti.exists_toLp_eq_of_forall_inner_eq`: smooth right-hand sides give smooth solutions.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §8 (elliptic operators on a compact manifold as self-adjoint operators in `L²`).
-/

public noncomputable section

open Bundle ContMDiffSection MeasureTheory
open scoped ContDiff Manifold TensorProduct InnerProductSpace Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F V)
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization (Complexification F) (π (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x))
  [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ (Complexification F))
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
  {m : ℝ} (hm : 0 ≤ m)

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

-- Statements here install the Hermitian fibres of `g` on `ℂ ⊗ V`, and the smooth structure of
-- `ℂ ⊗ V` for the real structure they induce, with `letI`; this local tactic installs the same
-- instances at the start of a proof.
local macro "smooth_hermitian_fibres " g:term:max F:term:max V:term:max I:term:max : tactic =>
  `(tactic| (
    let := fun x ↦ ($g).complexificationNormedAddCommGroup x
    let := fun x ↦ ($g).complexificationInnerProductSpace x
    let := ($g).continuousFiberNorm_complexification
    let : NormedSpace ℝ (Complexification $F) := NormedSpace.complexToReal
    let := fun x ↦ (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] $V x)).toModule
    have : VectorBundle ℝ (Complexification $F) (fun x ↦ ℂ ⊗[ℝ] $V x) :=
      instVectorBundleRealComplexification $F $V
    have : ContMDiffVectorBundle ∞ (Complexification $F) (fun x ↦ ℂ ⊗[ℝ] $V x) $I :=
      instContMDiffVectorBundleComplexification))

/-- **Real smooth solutions from the realization of the complexification.** If `(1 ⊗ u, 1 ⊗ f)`,
for a real section `u ∈ L²(V, μ)` and a smooth section `f` of `V`, lies on the graph of the
realization of `P_ℂ`, an elliptic classical pseudodifferential operator of order `m ≥ 0`, then `u`
is the class of a smooth section `v` of `V` with `P v = f`. -/
private theorem exists_toLp_eq_of_mem_graph_complexifiedRealization
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    {u : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ}
    {f : Cₛ^∞⟮I₀; F, V⟯} :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    (g.oneTmulLp μ 2 u,
        g.oneTmulLp μ 2 (WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric f)) ∈
        (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).graph →
      ∃ v, P v = f ∧ WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric v = u := by
  smooth_hermitian_fibres g F V I₀
  intro hg
  rw [g.complexifiedRealization_eq hμ he ψ t ρ hρ b hψ hρψ P hm, g.oneTmulLp_toLp] at hg
  have hd := LinearPMap.mem_domain_of_mem_graph hg
  -- `1 ⊗ u` is the class of a smooth section `σ` of `ℂ ⊗ V` with `P_ℂ σ = 1 ⊗ f`.
  obtain ⟨σ, hPσ, hσ⟩ := hPe.exists_toLp_eq_of_sectionChartSobolevRealization_eq_toLp hμ he ψ t
    ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ hm hP ((LinearPMap.image_iff hd).2 hg).symm
  -- Its real part `v` has `P v = Re (P_ℂ σ) = f`, and its class is `u`.
  refine ⟨realPartLinearMap I₀ F ∞ V σ, ?_,
    g.toLp_realPartLinearMap_eq_of_toLp_eq_oneTmulLp hσ⟩
  rw [← realPartLinearMap_complexifyLinearMap, hPσ, realPartLinearMap_oneTmulLinearMap]

/-- **Elliptic regularity of the realization on real sections.** Let `P` be a real operator whose
complexification `P_ℂ` is an elliptic classical pseudodifferential operator of order `m ≥ 0`, and
`T` its realization on the real space `L²(V, μ)`. For `y` in the domain of `T` and `s ≥ 0`,
`1 ⊗ T y ∈ H^s(M; ℂ ⊗ V)` if and only if `1 ⊗ y ∈ H^(s + m)(M; ℂ ⊗ V)`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.oneTmulLp_realRealization_mem_range_iff
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P)) {s : ℝ} (hs : 0 ≤ s)
    (y : (g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm).domain) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    letI (x : M) : Module ℝ (ℂ ⊗[ℝ] V x) :=
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
      instVectorBundleRealComplexification F V
    haveI : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) I₀ :=
      instContMDiffVectorBundleComplexification
    g.oneTmulLp μ 2 (g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm y) ∈
        Set.range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs) ↔
      g.oneTmulLp μ 2 (y : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ) ∈
        Set.range
          (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (add_nonneg hs hm)) := by
  smooth_hermitian_fibres g F V I₀
  -- `(1 ⊗ y, 1 ⊗ T y)` lies on the graph of the realization of `P_ℂ`.
  have hg := (g.mem_graph_realRealization_iff hμ he ψ t ρ hρ b hψ hρψ P hm).1
    ((g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm).mem_graph y)
  rw [g.complexifiedRealization_eq hμ he ψ t ρ hρ b hψ hρψ P hm] at hg
  have hd := LinearPMap.mem_domain_of_mem_graph hg
  rw [(LinearPMap.image_iff hd).2 hg]
  exact hPe.sectionChartSobolevRealization_apply_mem_range_iff hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ
    b hψ hρψ hm hP hs ⟨_, hd⟩

/-- **Smooth right-hand sides give smooth solutions on real sections.** Let `P` be a real operator
whose complexification is an elliptic classical pseudodifferential operator of order `m ≥ 0`. If
its realization on the real space `L²(V, μ)` sends `y` to the class of a smooth section `f` of `V`,
then `y` is the class of a smooth section `u` of `V` with `P u = f`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.exists_toLp_eq_of_realRealization_eq_toLp
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    {y : (g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm).domain} {f : Cₛ^∞⟮I₀; F, V⟯}
    (hy : g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm y =
      WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric f) :
    ∃ u, P u = f ∧ WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric u = y := by
  have hg := (g.mem_graph_realRealization_iff hμ he ψ t ρ hρ b hψ hρψ P hm).1
    ((g.realRealization hμ he ψ t ρ hρ b hψ hρψ P hm).mem_graph y)
  rw [hy] at hg
  exact exists_toLp_eq_of_mem_graph_complexifiedRealization hμ g he ψ t ρ hρ b hψ hρψ hm hP hPe hg

/-- **Elliptic regularity of weak solutions on real sections.** Let `P` and `Q` be real operators
on the sections of `V`, formally adjoint to each other for `μ` and `g`, such that the
complexification `Q_ℂ` is an elliptic classical pseudodifferential operator of order `m ≥ 0`
(then so is `P_ℂ`), and let `u` be a weak
solution in `L²(V, μ)` of `Q u = w`: `⟪u, P a⟫ = ⟪w, a⟫` for every smooth section `a` of `V`. For
`s ≥ 0`, `1 ⊗ w ∈ H^s(M; ℂ ⊗ V)` if and only if `1 ⊗ u ∈ H^(s + m)(M; ℂ ⊗ V)`. The space
`L²(V, μ)` may be taken for any continuous metric `G` equal to `g`. -/
theorem oneTmulLp_mem_range_sectionChartSobolevToLpSection_iff_of_forall_inner_eq
    {G : ContinuousRiemannianMetric F V} (hG : G = g.toContinuousRiemannianMetric)
    {Q : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯}
    (hQ : complexifyLinearMap Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQe : IsSectionClassicalElliptic m (complexifyLinearMap Q))
    (hPQ : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {s : ℝ} (hs : 0 ≤ s) {u w : LpSection ℝ F (WithFiberMetric G) 2 μ}
    (huw : ∀ a, ⟪u, WithFiberMetric.toLp μ 2 G (P a)⟫_ℝ = ⟪w, WithFiberMetric.toLp μ 2 G a⟫_ℝ) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    letI (x : M) : Module ℝ (ℂ ⊗[ℝ] V x) :=
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
      instVectorBundleRealComplexification F V
    haveI : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) I₀ :=
      instContMDiffVectorBundleComplexification
    g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG w) ∈
        Set.range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs) ↔
      g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG u) ∈
        Set.range
          (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (add_nonneg hs hm)) := by
  smooth_hermitian_fibres g F V I₀
  -- `(1 ⊗ u, 1 ⊗ w)` lies on the graph of the realization of `Q_ℂ`.
  have hg := (mem_graph_complexifiedRealization_iff_forall_inner_eq hμ g he ψ t ρ hρ b hψ hρψ hm hG
    hQ hQe hPQ).2 huw
  rw [g.complexifiedRealization_eq hμ he ψ t ρ hρ b hψ hρψ Q hm] at hg
  have hd := LinearPMap.mem_domain_of_mem_graph hg
  rw [(LinearPMap.image_iff hd).2 hg]
  exact hQe.sectionChartSobolevRealization_apply_mem_range_iff hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ
    b hψ hρψ hm hQ hs ⟨_, hd⟩

include hμ hm in
/-- **Weak solutions of real elliptic equations with smooth right-hand sides are smooth.** Let `P`
and `Q` be real operators on the sections of `V`, formally adjoint to each other for `μ` and `g`,
such that the complexification `Q_ℂ` is an elliptic classical pseudodifferential operator of order
`m ≥ 0`. If `u ∈ L²(V, μ)` is a weak solution of `Q u = f` for a smooth section `f` of `V`,
`⟪u, P a⟫ = ⟪f, a⟫` for every smooth section `a` of `V`, then `u` is the class of a smooth section
`v` of `V` with `Q v = f`. The space `L²(V, μ)` may be taken for any continuous metric `G` equal to
`g`. -/
theorem exists_toLp_eq_of_forall_inner_eq
    {G : ContinuousRiemannianMetric F V} (hG : G = g.toContinuousRiemannianMetric)
    {Q : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯}
    (hQ : complexifyLinearMap Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQe : IsSectionClassicalElliptic m (complexifyLinearMap Q))
    (hPQ : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {u : LpSection ℝ F (WithFiberMetric G) 2 μ} {f : Cₛ^∞⟮I₀; F, V⟯}
    (huf : ∀ a, ⟪u, WithFiberMetric.toLp μ 2 G (P a)⟫_ℝ =
      ⟪WithFiberMetric.toLp μ 2 G f, WithFiberMetric.toLp μ 2 G a⟫_ℝ) :
    ∃ v, Q v = f ∧ WithFiberMetric.toLp μ 2 G v = u := by
  subst hG
  smooth_hermitian_fibres g F V I₀
  -- Chart and frame data of `ℂ ⊗ V`, defining the realization of `Q_ℂ`, on whose graph
  -- `(1 ⊗ u, 1 ⊗ f)` lies.
  obtain ⟨N, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := Complexification F) (V := fun x ↦ ℂ ⊗[ℝ] V x)
  have hc (i : Fin N) := IsManifold.chart_mem_maximalAtlas (I := I₀) (n := ∞) (c i)
  have hg := (mem_graph_complexifiedRealization_iff_forall_inner_eq hμ g hc ψ _ ρ hρ
    (Module.finBasis ℂ _) hψ hρψ hm rfl hQ hQe hPQ).2 huf
  simp only [WithFiberMetric.lpSectionCongr_refl, LinearIsometryEquiv.coe_refl, id_eq] at hg
  exact exists_toLp_eq_of_mem_graph_complexifiedRealization hμ g hc ψ _ ρ hρ _ hψ hρψ hm hQ hQe hg

end TauCeti
