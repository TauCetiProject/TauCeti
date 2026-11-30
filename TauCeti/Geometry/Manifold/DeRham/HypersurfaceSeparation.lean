/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.TwoSided
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.NormalCollar.Smooth
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.NormalCollar.CrossingPeriod
import TauCeti.Geometry.Manifold.LocallyFlat.Separation
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Quotient
import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.NormalCollar.Basic

/-!
# Separation by compact two-sided hypersurfaces

If the complement of a compact connected two-sided hypersurface were connected, a loop could
cross its normal collar and return without another crossing. The period on that loop contradicts
the vanishing of the first de Rham cohomology of the ambient manifold.
-/

public section

open Bundle Manifold Set Topology
open scoped ContDiff Manifold

namespace TauCeti

private theorem IsBicollar.exists_components_of_not_isPreconnected_compl {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] [ConnectedSpace M] [PreconnectedSpace N]
    [LocallyConnectedSpace N] {f : M → N} {b : M × ℝ → N}
    (hb : IsBicollar f b) (hclosed : IsClosed (range f)) (hsep : ¬ IsPreconnected (range f)ᶜ) :
    ∃ A B : Set N, IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧
      A ∪ B = (range f)ᶜ ∧ closure A = A ∪ range f ∧ closure B = B ∪ range f := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  let D := (range f)ᶜ
  let A := connectedComponentIn D (b (x, 1))
  let B := connectedComponentIn D (b (x, -1))
  have hne : A ≠ B := fun he ↦ hsep ((hb.isPreconnected_compl_range_iff x).2 he)
  have hdisj : Disjoint A B :=
    Set.disjoint_left.2 fun _ ha hb' ↦ hne
      ((connectedComponentIn_eq ha).trans (connectedComponentIn_eq hb').symm)
  have hp := hb.apply_mem_compl_range x (t := 1) one_ne_zero
  have hm := hb.apply_mem_compl_range x (t := -1) (neg_ne_zero.2 one_ne_zero)
  exact ⟨A, B, hclosed.isOpen_compl.connectedComponentIn, hclosed.isOpen_compl.connectedComponentIn,
    isConnected_connectedComponentIn_iff.2 hp, isConnected_connectedComponentIn_iff.2 hm,
    hdisj, (hb.compl_range_eq_union_connectedComponentIn x).symm,
    hb.closure_connectedComponentIn_compl_range_apply x one_ne_zero,
    hb.closure_connectedComponentIn_compl_range_apply x (neg_ne_zero.2 one_ne_zero)⟩

namespace SmoothEmbedding

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [I.Boundaryless] [J.Boundaryless] [T2Space N] [SecondCountableTopology N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]

omit [I.Boundaryless] [J.Boundaryless] [T2Space N] [SecondCountableTopology N]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)] in
/-- A smooth unit normal field gives a smooth unit section of the intrinsic normal bundle. -/
private theorem exists_intrinsicUnitSection (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ ℝ = Module.finrank ℝ V - Module.finrank ℝ E)
    (hν : IsTwoSidedHypersurface I J ∞ f) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    let F := fun x ↦ f.isImmersion.NormalSpace x hn
    letI : RiemannianBundle F := ⟨f.normalRiemannianMetric hn⟩
    ∃ u : (x : M) → F x,
      ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ (fun x ↦ TotalSpace.mk' ℝ x (u x)) ∧
        ∀ x, ‖u x‖ = 1 := by
  intro hn F
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : IsManifold J (∞ + 1) N := by simpa using (inferInstance : IsManifold J ∞ N)
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let : RiemannianBundle F := ⟨f.normalRiemannianMetric hn⟩
  let : ∀ x, NormedAddCommGroup (F x) := fun _ ↦ inferInstance
  let : ∀ x, InnerProductSpace ℝ (F x) := fun _ ↦ inferInstance
  obtain ⟨ν, hνcont, hνunit⟩ := isTwoSidedHypersurface_iff.mp hν
  let p (x : M) : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)) := ⟨x, ν x⟩
  have hp : ContMDiff I (I.prod 𝓘(ℝ, V)) ∞ p := by
    intro x
    refine contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_id, ?_⟩
    simpa only [p, trivializationAt, FiberBundle.pullback_trivializationAt',
      Trivialization.pullback_apply, Pullback.lift_proj, Pullback.lift] using
      (contMDiffAt_totalSpace_iff.mp (hνcont x)).2
  let u (x : M) : F x := f.isImmersion.normalClass x hn (ν x)
  refine ⟨u, ?_, fun x ↦ ?_⟩
  · have heq : (fun x ↦ TotalSpace.mk' ℝ x (u x)) =
        f.normalQuotientMap (K := ℝ) hn ∘ p :=
      funext fun x ↦ (f.normalQuotientMap_apply hn (p x)).symm
    rw [heq]
    exact (f.contMDiff_normalQuotientMap (m := ∞) hn (by simp) hdim).comp hp
  · have hrep : f.normalRepresentative x hn (u x) = ν x :=
      (f.normalRepresentative_normalClass_eq_starProjection_orthogonalNormalSpace x hn _).trans
        (Submodule.starProjection_eq_self_iff.mpr (hνunit x).2)
    have hsq : ‖u x‖ ^ 2 = ‖ν x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      change (f.normalRiemannianMetric hn).inner x (u x) (u x) = _
      rw [f.normalRiemannianMetric_inner, hrep]
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans (hνunit x).1

/-- A compact connected two-sided smooth embedded hypersurface in a preconnected Riemannian
manifold with trivial first de Rham cohomology separates it into two open connected components,
each with closure equal to the component together with the hypersurface. -/
theorem separates_of_subsingleton_deRhamCohomology_one [CompactSpace M] [ConnectedSpace M]
    [PreconnectedSpace N] (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ E + 1)
    (hν : IsTwoSidedHypersurface I J ∞ f) (hH : Subsingleton (deRhamCohomology J N 1)) :
    ∃ A B : Set N, IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧
      A ∪ B = (range f)ᶜ ∧ closure A = A ∪ range f ∧ closure B = B ∪ range f := by
  have hline : Module.finrank ℝ ℝ = Module.finrank ℝ V - Module.finrank ℝ E := by
    rw [hdim, Nat.add_sub_cancel_left, Module.finrank_self]
  let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let := f.normalSpaceFiberBundle hn hline
  let := f.normalSpaceVectorBundle hn hline
  obtain ⟨u, hu, hu1⟩ := f.exists_intrinsicUnitSection hline hν
  obtain ⟨ε, hε, c, hc, -, hc0⟩ :=
    f.exists_partialDiffeomorph_normalCollar hline (Module.finrank_self ℝ) u hu hu1
  obtain ⟨_, -, hb⟩ :=
    f.exists_isBicollar_normalCollar hline (Module.finrank_self ℝ) u hu.continuous hu1
  have hclosed : IsClosed (range f) := (isCompact_range f.contMDiff.continuous).isClosed
  have : LocallyPathConnectedSpace G := J.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace N := ChartedSpace.locallyPathConnectedSpace G N
  apply hb.exists_components_of_not_isPreconnected_compl hclosed
  intro h
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hre : r < ε := half_lt_self hε
  have hpos : (x, r) ∈ c.source := by rw [hc]; exact ⟨mem_univ _, by linarith, hre⟩
  have hneg : (x, -r) ∈ c.source := by rw [hc]; exact ⟨mem_univ _, neg_lt_neg hre, by linarith⟩
  have hside {t : ℝ} (ht : t ≠ 0) (hts : (x, t) ∈ c.source) : c (x, t) ∉ range f := by
    intro hft
    have hz := (NormalCollar.mem_range_iff (c := c.toOpenPartialHomeomorph) (by simpa using hc)
      (fun y ↦ by simpa using hc0 y) (y := c (x, t)) (c.map_source hts)).1 hft
    have ht' : NormalCollar.coordinate c.toOpenPartialHomeomorph (c (x, t)) = t :=
      NormalCollar.coordinate_apply (p := (x, t)) (by simpa using hts)
    exact ht (ht'.symm.trans hz)
  have hp := hside hr.ne' hpos
  have hm := hside (neg_ne_zero.2 hr.ne') hneg
  have hpath := (hclosed.isOpen_compl.isConnected_iff_isPathConnected).1 ⟨⟨_, hp⟩, h⟩
  exact NormalCollar.not_joinedIn_compl_of_subsingleton_deRhamCohomology_one hc hc0 hr hre x hH
    (hpath.joinedIn _ hp _ hm)

end SmoothEmbedding

end TauCeti
