/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ModelWithCorners.ProdWithLp
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.ModelChange
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Bundle.Product
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Bundle.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.TensorProduct.Cone

/-!
# External tensor products of distributional sections of vector bundles

Let `M` and `N` be boundaryless Hausdorff `σ`-compact manifolds modelled on finite-dimensional real
inner product spaces, with `M × N` given the Euclidean product model `I.prodWithLp J`, and let
`V → M` and `W → N` be smooth real vector bundles of finite rank. The **external tensor product**
of a distributional section `S` of `V` and a distributional section `T` of `W` is the
distributional section `S ⊠ T` of the external tensor product bundle `V ⊠ W`
(`TauCeti.ExternalTensor`), whose fibre over `(x, y)` is `V x ⊗ W y`
(`TauCeti.BundleDistribution.bundleTensorProduct`). It is the product of distributions

`S ⊠ T = (S ⊗ 1) (1 ⊗ T)`,

where `S ⊗ 1 = π₁^* S` and `1 ⊗ T = π₂^* T` are the pullbacks along the two projections
(`TauCeti.fstWithLp`, `TauCeti.sndWithLp`, `TauCeti.BundleDistribution.bundlePullback`), and the
product is that of distributional sections of the two pullback bundles
(`TauCeti.BundleDistribution.bundleProduct`), whose tensor product is `V ⊠ W`. For distributions on
open sets of Euclidean spaces this formula is the identity `u ⊗ v = (u ⊗ 1) (1 ⊗ v)`, whose two
factors have wave front sets in complementary directions. It is the counterpart for distributional
sections of the tensor product `TauCeti.BundleDistribution.tensorProduct` of scalar distributions,
which is defined chart by chart. It differs from `TauCeti.BundleTest.externalTensorProduct`, which
pairs functionals on the tests of `V` and of `W` into a functional on the tests of `V ⊠ W`: the
tests of a distributional section of `V ⊠ W` are the `V ⊠ W`-dual densities on `M × N` instead.

No hypothesis is needed. The projections are submersions, so every distribution pulls back along
them (`TauCeti.BundleDistribution.comp_mfderiv_fstWithLp_ne_zero`). A covector of the wave front
set of `S ⊗ 1` vanishes on `T N`, and one of `1 ⊗ T` vanishes on `T M`, so no covector of the
first is opposite to one of the second
(`TauCeti.BundleDistribution.noOppositeCovectors_bundlePullback_fstWithLp_sndWithLp`), and the
product is defined.

The external tensor product is characterized by its contractions with tensor products of covector
fields (`TauCeti.BundleDistribution.eq_bundleTensorProduct_iff`): for covector fields `ε` of `V`
and `φ` of `W`,

`⟨S ⊠ T, π₁^* ε ⊗ π₂^* φ⟩ = (π₁^* ⟨S, ε⟩) (π₂^* ⟨T, φ⟩)`

(`TauCeti.BundleDistribution.mapCLM_bundleTensorCovector_bundleTensorProduct`). Its wave front set
obeys Hörmander's bound in the fixed cone `Γ₁ ⊠ Γ₂` (`TauCeti.BundleDistribution.tensorCone`):

`WF(S ⊠ T) ⊆ WF(S) ⊠ WF(T)`

(`TauCeti.BundleDistribution.waveFrontSet_bundleTensorProduct_subset`), where the cone `Γ₁ ⊠ Γ₂`
consists of the nonzero covectors `ζ` at `(x, y)` whose restriction to `T_x M` is `0` or in `Γ₁`,
and whose restriction to `T_y N` is `0` or in `Γ₂`. The bound follows from the bounds for the
pullbacks, which lie in the cones `Γ₁ ⊠ ∅` and `∅ ⊠ Γ₂`
(`TauCeti.BundleDistribution.covectorPullback_fstWithLp_subset_tensorCone`,
`TauCeti.BundleDistribution.covectorPullback_sndWithLp_subset_tensorCone`), and from the bound for
products, since the sums of covectors of these two cones lie in `Γ₁ ⊠ Γ₂`
(`TauCeti.BundleDistribution.productCone_tensorCone_subset`).

## Main declarations

* `TauCeti.BundleDistribution.bundleTensorProduct`: the external tensor product `S ⊠ T`.
* `TauCeti.BundleDistribution.mapCLM_bundleTensorCovector_bundleTensorProduct`,
  `TauCeti.BundleDistribution.eq_bundleTensorProduct_iff`: its contractions with tensor products
  of covector fields, which characterize it.
* `TauCeti.BundleDistribution.add_bundleTensorProduct`,
  `TauCeti.BundleDistribution.bundleTensorProduct_add`,
  `TauCeti.BundleDistribution.smul_bundleTensorProduct`,
  `TauCeti.BundleDistribution.bundleTensorProduct_smul`: bilinearity.
* `TauCeti.BundleDistribution.waveFrontSet_bundleTensorProduct_subset`,
  `TauCeti.BundleDistribution.waveFrontSet_bundleTensorProduct_subset_tensorCone`: its wave front
  set lies in `WF(S) ⊠ WF(T)`, hence in `Γ₁ ⊠ Γ₂` when `WF(S) ⊆ Γ₁` and `WF(T) ⊆ Γ₂`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.9 (the wave front set of a tensor product), Theorem 8.2.10 (the
  product of distributions) and §8.2 (wave front sets on manifolds and for vector bundles).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, Theorem 4.6 (the tensor product of distributions).
-/

public section

noncomputable section

open Bundle Set WithLp
open scoped Manifold ContDiff TensorProduct

namespace TauCeti.BundleDistribution

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-! ### Cones of the pullbacks along the projections -/

section Cone

variable {Γ₁ : Set (CotangentBundle I M)} {Γ₂ : Set (CotangentBundle J N)}

/-- A covector `η ∘ D π₁` pulled back along the first projection restricts to `η` on `T_x M`. -/
private theorem comp_mfderiv_fstWithLp_comp_inlL2 (q : M × N) (η : TangentSpace I q.1 →L[ℝ] ℝ) :
    (η ∘L mfderiv (I.prodWithLp J) I (fstWithLp I M J N) q) ∘L inlL2 ℝ E E' = η := by
  rw [mfderiv_fstWithLp]
  exact (ContinuousLinearMap.comp_assoc η _ _).trans
    ((congrArg (η ∘L ·) (fstL_comp_inlL2 ℝ E E')).trans (ContinuousLinearMap.comp_id η))

/-- A covector `η ∘ D π₁` pulled back along the first projection vanishes on `T_y N`. -/
private theorem comp_mfderiv_fstWithLp_comp_inrL2 (q : M × N) (η : TangentSpace I q.1 →L[ℝ] ℝ) :
    (η ∘L mfderiv (I.prodWithLp J) I (fstWithLp I M J N) q) ∘L inrL2 ℝ E E' = 0 := by
  rw [mfderiv_fstWithLp]
  exact (ContinuousLinearMap.comp_assoc η _ _).trans
    ((congrArg (η ∘L ·) (fstL_comp_inrL2 ℝ E E')).trans (ContinuousLinearMap.comp_zero η))

/-- A covector `η ∘ D π₂` pulled back along the second projection vanishes on `T_x M`. -/
private theorem comp_mfderiv_sndWithLp_comp_inlL2 (q : M × N) (η : TangentSpace J q.2 →L[ℝ] ℝ) :
    (η ∘L mfderiv (I.prodWithLp J) J (sndWithLp I M J N) q) ∘L inlL2 ℝ E E' = 0 := by
  rw [mfderiv_sndWithLp]
  exact (ContinuousLinearMap.comp_assoc η _ _).trans
    ((congrArg (η ∘L ·) (sndL_comp_inlL2 ℝ E E')).trans (ContinuousLinearMap.comp_zero η))

/-- A covector `η ∘ D π₂` pulled back along the second projection restricts to `η` on `T_y N`. -/
private theorem comp_mfderiv_sndWithLp_comp_inrL2 (q : M × N) (η : TangentSpace J q.2 →L[ℝ] ℝ) :
    (η ∘L mfderiv (I.prodWithLp J) J (sndWithLp I M J N) q) ∘L inrL2 ℝ E E' = η := by
  rw [mfderiv_sndWithLp]
  exact (ContinuousLinearMap.comp_assoc η _ _).trans
    ((congrArg (η ∘L ·) (sndL_comp_inrL2 ℝ E E')).trans (ContinuousLinearMap.comp_id η))

/-- **Covectors pulled back along the first projection.** The pullback along `π₁ : M × N → M` of
a cone `Γ₁` of nonzero covectors lies in the cone `Γ₁ ⊠ ∅`: a covector `η ∘ D π₁` restricts to `η`
on `T_x M` and to `0` on `T_y N`. -/
theorem covectorPullback_fstWithLp_subset_tensorCone (hΓ₁0 : ∀ p ∈ Γ₁, p.snd ≠ 0) :
    (fstWithLp I M J N).covectorPullback Γ₁ ⊆ tensorCone Γ₁ (∅ : Set (CotangentBundle J N)) := by
  intro p hp
  obtain ⟨η, hη, hηp⟩ := ContMDiffMap.mem_covectorPullback.1 hp
  have hl : p.snd ∘L inlL2 ℝ E E' = η := hηp ▸ comp_mfderiv_fstWithLp_comp_inlL2 p.proj η
  have hr : p.snd ∘L inrL2 ℝ E E' = 0 := hηp ▸ comp_mfderiv_fstWithLp_comp_inrL2 p.proj η
  refine mem_tensorCone.2 ⟨fun h0 ↦ hΓ₁0 _ hη (hl.symm.trans (by
    rw [h0]
    exact ContinuousLinearMap.zero_comp _)), Or.inr ?_, Or.inl hr⟩
  rw [hl]
  exact hη

/-- **Covectors pulled back along the second projection.** The pullback along `π₂ : M × N → N`
of a cone `Γ₂` of nonzero covectors lies in the cone `∅ ⊠ Γ₂`: a covector `η ∘ D π₂` restricts to
`0` on `T_x M` and to `η` on `T_y N`. -/
theorem covectorPullback_sndWithLp_subset_tensorCone (hΓ₂0 : ∀ p ∈ Γ₂, p.snd ≠ 0) :
    (sndWithLp I M J N).covectorPullback Γ₂ ⊆ tensorCone (∅ : Set (CotangentBundle I M)) Γ₂ := by
  intro p hp
  obtain ⟨η, hη, hηp⟩ := ContMDiffMap.mem_covectorPullback.1 hp
  have hl : p.snd ∘L inlL2 ℝ E E' = 0 := hηp ▸ comp_mfderiv_sndWithLp_comp_inlL2 p.proj η
  have hr : p.snd ∘L inrL2 ℝ E E' = η := hηp ▸ comp_mfderiv_sndWithLp_comp_inrL2 p.proj η
  refine mem_tensorCone.2 ⟨fun h0 ↦ hΓ₂0 _ hη (hr.symm.trans (by
    rw [h0]
    exact ContinuousLinearMap.zero_comp _)), Or.inl hl, Or.inr ?_⟩
  rw [hr]
  exact hη

/-- **Cones pull back along the first projection.** No nonzero covector `η` at `x` is conormal
to `π₁ : M × N → M`, since `η ∘ D π₁` restricts to `η` on `T_x M`. For the wave front set of a
distributional section this is the hypothesis of `TauCeti.BundleDistribution.bundlePullback` along
`π₁`, which therefore applies to every distributional section. -/
theorem comp_mfderiv_fstWithLp_ne_zero (hΓ₁0 : ∀ p ∈ Γ₁, p.snd ≠ 0) :
    ∀ p ∈ Γ₁, ∀ q : M × N, fstWithLp I M J N q = p.proj →
      p.snd ∘L mfderiv (I.prodWithLp J) I (fstWithLp I M J N) q ≠ 0 := fun p hp q _ h0 ↦
  hΓ₁0 p hp <| (comp_mfderiv_fstWithLp_comp_inlL2 (J := J) q p.snd).symm.trans
    ((congrArg (· ∘L inlL2 ℝ E E') h0).trans (ContinuousLinearMap.zero_comp _))

/-- **Cones pull back along the second projection.** No nonzero covector `η` at `y` is conormal
to `π₂ : M × N → N`, since `η ∘ D π₂` restricts to `η` on `T_y N`. -/
theorem comp_mfderiv_sndWithLp_ne_zero (hΓ₂0 : ∀ p ∈ Γ₂, p.snd ≠ 0) :
    ∀ p ∈ Γ₂, ∀ q : M × N, sndWithLp I M J N q = p.proj →
      p.snd ∘L mfderiv (I.prodWithLp J) J (sndWithLp I M J N) q ≠ 0 := fun p hp q _ h0 ↦
  hΓ₂0 p hp <| (comp_mfderiv_sndWithLp_comp_inrL2 (I := I) q p.snd).symm.trans
    ((congrArg (· ∘L inrL2 ℝ E E') h0).trans (ContinuousLinearMap.zero_comp _))

/-- No covector of the cone `Γ₁ ⊠ ∅` is opposite to a covector of the cone `∅ ⊠ Γ₂`: a covector of
the first vanishes on `T_y N`, the opposite of one of the second on `T_x M`, so a covector of both
would vanish. -/
theorem neg_notMem_tensorCone_of_mem_tensorCone {p : CotangentBundle (I.prodWithLp J) (M × N)}
    (hp : p ∈ tensorCone Γ₁ (∅ : Set (CotangentBundle J N))) :
    TotalSpace.mk p.proj (-p.snd) ∉ tensorCone (∅ : Set (CotangentBundle I M)) Γ₂ := by
  intro hn
  obtain ⟨-, hl, -⟩ := mem_tensorCone.1 hn
  obtain ⟨h0, -, hr⟩ := mem_tensorCone.1 hp
  have hl' : p.snd ∘L inlL2 ℝ E E' = 0 :=
    neg_eq_zero.1 ((ContinuousLinearMap.neg_comp _ _).symm.trans
      (hl.resolve_right (notMem_empty _)))
  exact h0 (ContinuousLinearMap.ext_inlL2_inrL2
    (hl'.trans (ContinuousLinearMap.zero_comp _).symm)
    ((hr.resolve_right (notMem_empty _)).trans (ContinuousLinearMap.zero_comp _).symm))

/-- **Sums of covectors of the cones of `S ⊗ 1` and `1 ⊗ T`.** The sums `ξ + η` of covectors `ξ`
of `Γ₁ ⊠ ∅` or `0` and `η` of `∅ ⊠ Γ₂` or `0` at the same point, when nonzero, lie in
`Γ₁ ⊠ Γ₂`. -/
theorem productCone_tensorCone_subset :
    productCone (tensorCone Γ₁ (∅ : Set (CotangentBundle J N)))
      (tensorCone (∅ : Set (CotangentBundle I M)) Γ₂) ⊆ tensorCone Γ₁ Γ₂ := by
  intro p hp
  obtain ⟨hζ0, ξ, η, hξ, hη, hsum⟩ := mem_productCone.1 hp
  -- Restricted to `T_x M`, the covector `η` vanishes; restricted to `T_y N`, so does `ξ`.
  have hηl : η ∘L inlL2 ℝ E E' = 0 := by
    rcases hη with rfl | hη
    · exact ContinuousLinearMap.zero_comp _
    · exact (mem_tensorCone.1 hη).2.1.resolve_right (notMem_empty _)
  have hξr : ξ ∘L inrL2 ℝ E E' = 0 := by
    rcases hξ with rfl | hξ
    · exact ContinuousLinearMap.zero_comp _
    · exact (mem_tensorCone.1 hξ).2.2.resolve_right (notMem_empty _)
  have hl : (ξ + η) ∘L inlL2 ℝ E E' = ξ ∘L inlL2 ℝ E E' :=
    ((ContinuousLinearMap.add_comp ξ η _).trans (congrArg (ξ ∘L inlL2 ℝ E E' + ·) hηl)).trans
      (add_zero _)
  have hr : (ξ + η) ∘L inrL2 ℝ E E' = η ∘L inrL2 ℝ E E' :=
    ((ContinuousLinearMap.add_comp ξ η _).trans (congrArg (· + η ∘L inrL2 ℝ E E') hξr)).trans
      (zero_add _)
  refine mem_tensorCone.2 ⟨hζ0, ?_, ?_⟩
  · rw [← hsum, hl]
    rcases hξ with rfl | hξ
    · exact Or.inl (ContinuousLinearMap.zero_comp _)
    · exact (mem_tensorCone.1 hξ).2.1
  · rw [← hsum, hr]
    rcases hη with rfl | hη
    · exact Or.inl (ContinuousLinearMap.zero_comp _)
    · exact (mem_tensorCone.1 hη).2.2

end Cone

/-! ### The external tensor product -/

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [J.Boundaryless] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]

omit [FiniteDimensional ℝ E'] [I.Boundaryless] [SigmaCompactSpace M] [J.Boundaryless]
  [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- **Every distributional section pulls back along the first projection**: the covectors of its
wave front set are nonzero, so none is conormal to `π₁ : M × N → M`
(`TauCeti.BundleDistribution.comp_mfderiv_fstWithLp_ne_zero`). This is the hypothesis of
`TauCeti.BundleDistribution.bundlePullback` along `π₁`. -/
theorem comp_mfderiv_fstWithLp_ne_zero_of_mem_waveFrontSet {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G] {U : M → Type*} [∀ x, AddCommGroup (U x)]
    [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
    [TopologicalSpace (TotalSpace G U)] [FiberBundle G U] [VectorBundle ℝ G U]
    [ContMDiffVectorBundle ∞ G U I] (S : BundleDistribution I M G U) :
    ∀ p ∈ BundleTest.waveFrontSet I S, ∀ q : M × N, fstWithLp I M J N q = p.proj →
      p.snd ∘L mfderiv (I.prodWithLp J) I (fstWithLp I M J N) q ≠ 0 :=
  comp_mfderiv_fstWithLp_ne_zero fun _ hp ↦ (BundleTest.mem_waveFrontSet_iff.1 hp).1

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [J.Boundaryless] [SigmaCompactSpace N] in
/-- **Every distributional section pulls back along the second projection**: the covectors of its
wave front set are nonzero, so none is conormal to `π₂ : M × N → N`. This is the hypothesis of
`TauCeti.BundleDistribution.bundlePullback` along `π₂`. -/
theorem comp_mfderiv_sndWithLp_ne_zero_of_mem_waveFrontSet {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G] {U : N → Type*} [∀ y, AddCommGroup (U y)]
    [∀ y, Module ℝ (U y)] [∀ y, TopologicalSpace (U y)]
    [TopologicalSpace (TotalSpace G U)] [FiberBundle G U] [VectorBundle ℝ G U]
    [ContMDiffVectorBundle ∞ G U J] (T : BundleDistribution J N G U) :
    ∀ p ∈ BundleTest.waveFrontSet J T, ∀ q : M × N, sndWithLp I M J N q = p.proj →
      p.snd ∘L mfderiv (I.prodWithLp J) J (sndWithLp I M J N) q ≠ 0 :=
  comp_mfderiv_sndWithLp_ne_zero fun _ hp ↦ (BundleTest.mem_waveFrontSet_iff.1 hp).1

/-- The fibres `V x ⊗ W y` of the tensor product of the pullbacks of `V` and `W` along the two
projections, which are by definition those of `V ⊠ W`, carry their module topology, as those of
`TauCeti.ExternalTensor` do. This is the topology on the fibres of the bundle of the product of
`S ⊗ 1` and `1 ⊗ T`. -/
instance (p : M × N) : TopologicalSpace ((ContinuousMap.ofClass (fstWithLp I M J N) *ᵖ V) p ⊗[ℝ]
    (ContinuousMap.ofClass (sndWithLp I M J N) *ᵖ W) p) :=
  moduleTopology ℝ _

instance (p : M × N) : IsModuleTopology ℝ ((ContinuousMap.ofClass (fstWithLp I M J N) *ᵖ V) p ⊗[ℝ]
    (ContinuousMap.ofClass (sndWithLp I M J N) *ᵖ W) p) :=
  ⟨rfl⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']

/-- The wave front set of the pullback `S ⊗ 1` of a distributional section of `V` along the first
projection lies in `WF(S) ⊠ ∅`. -/
theorem waveFrontSet_bundlePullback_fstWithLp_subset (S : BundleDistribution I M F V) :
    BundleTest.waveFrontSet (I.prodWithLp J)
        (S.bundlePullback (fstWithLp I M J N)
          (comp_mfderiv_fstWithLp_ne_zero_of_mem_waveFrontSet S)) ⊆
      tensorCone (BundleTest.waveFrontSet I S) (∅ : Set (CotangentBundle J N)) :=
  fun _ hp ↦ covectorPullback_fstWithLp_subset_tensorCone
    (fun _ hp ↦ (BundleTest.mem_waveFrontSet_iff.1 hp).1)
    (ContMDiffMap.mem_covectorPullback.2 (waveFrontSet_bundlePullback_subset _ _ hp))

/-- The wave front set of the pullback `1 ⊗ T` of a distributional section of `W` along the second
projection lies in `∅ ⊠ WF(T)`. -/
theorem waveFrontSet_bundlePullback_sndWithLp_subset (T : BundleDistribution J N F' W) :
    BundleTest.waveFrontSet (I.prodWithLp J)
        (T.bundlePullback (sndWithLp I M J N)
          (comp_mfderiv_sndWithLp_ne_zero_of_mem_waveFrontSet T)) ⊆
      tensorCone (∅ : Set (CotangentBundle I M)) (BundleTest.waveFrontSet J T) :=
  fun _ hp ↦ covectorPullback_sndWithLp_subset_tensorCone
    (fun _ hp ↦ (BundleTest.mem_waveFrontSet_iff.1 hp).1)
    (ContMDiffMap.mem_covectorPullback.2 (waveFrontSet_bundlePullback_subset _ _ hp))

/-- **`S ⊗ 1` and `1 ⊗ T` can be multiplied.** No covector of the wave front set of the pullback of
`S` along the first projection is opposite to a covector of the wave front set of the pullback of
`T` along the second. -/
theorem noOppositeCovectors_bundlePullback_fstWithLp_sndWithLp (S : BundleDistribution I M F V)
    (T : BundleDistribution J N F' W) :
    NoOppositeCovectors (S.bundlePullback (fstWithLp I M J N)
          (comp_mfderiv_fstWithLp_ne_zero_of_mem_waveFrontSet S))
      (T.bundlePullback (sndWithLp I M J N)
          (comp_mfderiv_sndWithLp_ne_zero_of_mem_waveFrontSet T)) :=
  noOppositeCovectors_iff.2 fun _ _ hξ hη ↦ neg_notMem_tensorCone_of_mem_tensorCone
    (waveFrontSet_bundlePullback_fstWithLp_subset S hξ)
    (waveFrontSet_bundlePullback_sndWithLp_subset T hη)

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
/-- **Scalar `u ⊗ 1` and `1 ⊗ v` can be multiplied.** No covector of the wave front set of the
pullback of a scalar distribution `u` on `M` along the first projection is opposite to a covector
of the wave front set of the pullback of a scalar distribution `v` on `N` along the second. -/
theorem noOppositeCovectors_pullback_fstWithLp_sndWithLp
    (u : BundleDistribution I M ℝ (Trivial M ℝ)) (v : BundleDistribution J N ℝ (Trivial N ℝ)) :
    NoOppositeCovectors (u.pullback (fstWithLp I M J N)
        (comp_mfderiv_fstWithLp_ne_zero_of_mem_waveFrontSet u))
      (v.pullback (sndWithLp I M J N)
        (comp_mfderiv_sndWithLp_ne_zero_of_mem_waveFrontSet v)) :=
  noOppositeCovectors_iff.2 fun _ _ hξ hη ↦ neg_notMem_tensorCone_of_mem_tensorCone
    (covectorPullback_fstWithLp_subset_tensorCone (fun _ hp ↦
      (BundleTest.mem_waveFrontSet_iff.1 hp).1) (waveFrontSet_pullback_subset _ hξ))
    (covectorPullback_sndWithLp_subset_tensorCone (fun _ hp ↦
      (BundleTest.mem_waveFrontSet_iff.1 hp).1) (waveFrontSet_pullback_subset _ hη))

variable (S : BundleDistribution I M F V) (T : BundleDistribution J N F' W)

/-- **The external tensor product of distributional sections** (Hörmander I, Theorem 8.2.9, for
distributional sections of vector bundles). For a distributional section `S` of `V` over `M` and
`T` of `W` over `N`, `S ⊠ T` is the distributional section of the external tensor product bundle
`V ⊠ W` over `M × N` given by the product `(S ⊗ 1) (1 ⊗ T)` of the pullbacks of `S` and `T` along
the two projections. Its contraction with `π₁^* ε ⊗ π₂^* φ`, for covector fields `ε` of `V` and
`φ` of `W`, is `(π₁^* ⟨S, ε⟩) (π₂^* ⟨T, φ⟩)`
(`TauCeti.BundleDistribution.mapCLM_bundleTensorCovector_bundleTensorProduct`). -/
-- The body is exposed: `S ⊠ T` and the product of the pullbacks are distributional sections of the
-- same bundle only up to unfolding `TauCeti.ExternalTensor`, so no equation between them can be
-- stated, and results about the product, such as its continuity in the normal topology, transfer
-- to `S ⊠ T` by unfolding.
@[expose] def bundleTensorProduct :
    BundleDistribution (I.prodWithLp J) (M × N) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) :=
  -- The bundle `V ⊠ W` is by definition the tensor product of the pullbacks of `V` and `W` along
  -- the projections, which is the bundle of this product. The ascription elaborates the product on
  -- its own, with the pullback bundles along `π₁` and `π₂`, before it is read as a distributional
  -- section of `V ⊠ W`.
  ((S.bundlePullback (fstWithLp I M J N)
      (comp_mfderiv_fstWithLp_ne_zero_of_mem_waveFrontSet S)).bundleProduct
    (T.bundlePullback (sndWithLp I M J N) (comp_mfderiv_sndWithLp_ne_zero_of_mem_waveFrontSet T))
    (noOppositeCovectors_bundlePullback_fstWithLp_sndWithLp S T) :
      BundleDistribution (I.prodWithLp J) (M × N) (ProjectiveTensor ℝ F F')
        fun p ↦ (ContinuousMap.ofClass (fstWithLp I M J N) *ᵖ V) p ⊗[ℝ]
          (ContinuousMap.ofClass (sndWithLp I M J N) *ᵖ W) p)

/-- **The external tensor product contracted with a tensor product of covector fields.** For
smooth covector fields `ε` of `V` and `φ` of `W`, the contraction of `S ⊠ T` with the covector field
`π₁^* ε ⊗ π₂^* φ : v ⊗ w ↦ ε(v) φ(w)` of `V ⊠ W` is the product `(π₁^* ⟨S, ε⟩) (π₂^* ⟨T, φ⟩)` of
the pullbacks of the contractions `⟨S, ε⟩` and `⟨T, φ⟩` along the two projections. -/
-- Not `@[simp]`: simp rewrites the `ContinuousMap.ofClass` coercions inside the covector field on
-- the left-hand side, so the simpNF linter rejects it.
theorem mapCLM_bundleTensorCovector_bundleTensorProduct {ε : ∀ x, V x →L[ℝ] Trivial M ℝ x}
    {φ : ∀ y, W y →L[ℝ] Trivial N ℝ y}
    (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x)))
    (hφ : ContMDiff J (J.prod 𝓘(ℝ, F' →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F' →L[ℝ] ℝ) (E := fun y ↦ W y →L[ℝ] Trivial N ℝ y) y (φ y))) :
    mapCLM (contMDiff_bundleTensorCovector (V := ContinuousMap.ofClass (fstWithLp I M J N) *ᵖ V)
          (W := ContinuousMap.ofClass (sndWithLp I M J N) *ᵖ W)
          (Pullback.contMDiff_dual_comp (fstWithLp I M J N) hε)
          (Pullback.contMDiff_dual_comp (sndWithLp I M J N) hφ)) (S.bundleTensorProduct T) =
      ((mapCLM hε S).pullback (fstWithLp I M J N)
          (comp_mfderiv_fstWithLp_ne_zero_of_mem_waveFrontSet _)).product
        ((mapCLM hφ T).pullback (sndWithLp I M J N)
          (comp_mfderiv_sndWithLp_ne_zero_of_mem_waveFrontSet _))
        (noOppositeCovectors_pullback_fstWithLp_sndWithLp _ _) := by
  have h := mapCLM_bundleTensorCovector_bundleProduct
    (noOppositeCovectors_bundlePullback_fstWithLp_sndWithLp S T)
    (Pullback.contMDiff_dual_comp (fstWithLp I M J N) hε)
    (Pullback.contMDiff_dual_comp (sndWithLp I M J N) hφ)
  -- `S ⊠ T` is by definition the product of the pullbacks, read in `V ⊠ W`; the contraction of
  -- each pullback is the pullback of the contraction.
  refine h.trans ?_
  congr 1
  · exact mapCLM_bundlePullback _ _ hε
  · exact mapCLM_bundlePullback _ _ hφ

/-- **Characterization of the external tensor product.** A distributional section `R` of `V ⊠ W`
is `S ⊠ T` exactly when, for all smooth covector fields `α` and `β` of the pullbacks of `V` and
`W` along the two projections, its contraction with `α ⊗ β` is the product of the contractions
`⟨S ⊗ 1, α⟩` and `⟨1 ⊗ T, β⟩`. -/
theorem eq_bundleTensorProduct_iff
    {R : BundleDistribution (I.prodWithLp J) (M × N) (ProjectiveTensor ℝ F F')
      (ExternalTensor ℝ V W)} :
    R = S.bundleTensorProduct T ↔
      ∀ (α : ∀ p, (ContinuousMap.ofClass (fstWithLp I M J N) *ᵖ V) p →L[ℝ] Trivial (M × N) ℝ p)
        (β : ∀ p, (ContinuousMap.ofClass (sndWithLp I M J N) *ᵖ W) p →L[ℝ] Trivial (M × N) ℝ p)
        (hα : ContMDiff (I.prodWithLp J) ((I.prodWithLp J).prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
          (fun p ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
            (E := fun p ↦ (ContinuousMap.ofClass (fstWithLp I M J N) *ᵖ V) p →L[ℝ]
              Trivial (M × N) ℝ p) p (α p)))
        (hβ : ContMDiff (I.prodWithLp J) ((I.prodWithLp J).prod 𝓘(ℝ, F' →L[ℝ] ℝ)) ∞
          (fun p ↦ TotalSpace.mk' (F' →L[ℝ] ℝ)
            (E := fun p ↦ (ContinuousMap.ofClass (sndWithLp I M J N) *ᵖ W) p →L[ℝ]
              Trivial (M × N) ℝ p) p (β p))),
        mapCLM (contMDiff_bundleTensorCovector hα hβ) R =
          (mapCLM hα (S.bundlePullback (fstWithLp I M J N)
              (comp_mfderiv_fstWithLp_ne_zero_of_mem_waveFrontSet S))).product
            (mapCLM hβ (T.bundlePullback (sndWithLp I M J N)
              (comp_mfderiv_sndWithLp_ne_zero_of_mem_waveFrontSet T)))
            ((noOppositeCovectors_bundlePullback_fstWithLp_sndWithLp S T).mapCLM_mapCLM hα hβ) :=
  -- `S ⊠ T` is by definition the product of the pullbacks, read in `V ⊠ W`.
  eq_bundleProduct_iff _

/-! ### Bilinearity -/

/-- The external tensor product is additive in the first factor. -/
@[simp]
theorem add_bundleTensorProduct (S' : BundleDistribution I M F V) :
    (S + S').bundleTensorProduct T = S.bundleTensorProduct T + S'.bundleTensorProduct T := by
  refine Eq.trans ?_ (bundleProduct_add_left
    (noOppositeCovectors_bundlePullback_fstWithLp_sndWithLp S T)
    (noOppositeCovectors_bundlePullback_fstWithLp_sndWithLp S' T))
  -- `S ⊠ T` is by definition the product of the pullbacks, and pulling back is additive.
  rw [bundleTensorProduct]
  congr 1
  exact bundlePullback_add (fstWithLp I M J N)
    (comp_mfderiv_fstWithLp_ne_zero_of_mem_waveFrontSet S)
    (comp_mfderiv_fstWithLp_ne_zero_of_mem_waveFrontSet S')

/-- The external tensor product is additive in the second factor. -/
@[simp]
theorem bundleTensorProduct_add (T' : BundleDistribution J N F' W) :
    S.bundleTensorProduct (T + T') = S.bundleTensorProduct T + S.bundleTensorProduct T' := by
  refine Eq.trans ?_ (bundleProduct_add_right
    (noOppositeCovectors_bundlePullback_fstWithLp_sndWithLp S T)
    (noOppositeCovectors_bundlePullback_fstWithLp_sndWithLp S T'))
  -- `S ⊠ T` is by definition the product of the pullbacks, and pulling back is additive.
  rw [bundleTensorProduct]
  congr 1
  exact bundlePullback_add (sndWithLp I M J N)
    (comp_mfderiv_sndWithLp_ne_zero_of_mem_waveFrontSet T)
    (comp_mfderiv_sndWithLp_ne_zero_of_mem_waveFrontSet T')

/-- The external tensor product is homogeneous in the first factor. -/
@[simp]
theorem smul_bundleTensorProduct (a : ℝ) :
    (a • S).bundleTensorProduct T = a • S.bundleTensorProduct T := by
  refine Eq.trans ?_ (bundleProduct_smul_left
    (noOppositeCovectors_bundlePullback_fstWithLp_sndWithLp S T) a)
  -- `S ⊠ T` is by definition the product of the pullbacks, and pulling back is homogeneous.
  rw [bundleTensorProduct]
  congr 1
  exact bundlePullback_smul (fstWithLp I M J N) a
    (comp_mfderiv_fstWithLp_ne_zero_of_mem_waveFrontSet S)

/-- The external tensor product is homogeneous in the second factor. -/
@[simp]
theorem bundleTensorProduct_smul (a : ℝ) :
    S.bundleTensorProduct (a • T) = a • S.bundleTensorProduct T := by
  refine Eq.trans ?_ (bundleProduct_smul_right
    (noOppositeCovectors_bundlePullback_fstWithLp_sndWithLp S T) a)
  -- `S ⊠ T` is by definition the product of the pullbacks, and pulling back is homogeneous.
  rw [bundleTensorProduct]
  congr 1
  exact bundlePullback_smul (sndWithLp I M J N) a
    (comp_mfderiv_sndWithLp_ne_zero_of_mem_waveFrontSet T)

/-! ### The wave front set -/

/-- **The wave front set of an external tensor product** (Hörmander I, Theorem 8.2.9). The wave
front set of `S ⊠ T` lies in the cone `WF(S) ⊠ WF(T)` of the nonzero covectors `ζ` at points
`(x, y)` whose restriction to `T_x M` is `0` or a covector of `WF(S)` at `x`, and whose restriction
to `T_y N` is `0` or a covector of `WF(T)` at `y`. -/
theorem waveFrontSet_bundleTensorProduct_subset :
    BundleTest.waveFrontSet (I.prodWithLp J) (S.bundleTensorProduct T) ⊆
      tensorCone (BundleTest.waveFrontSet I S) (BundleTest.waveFrontSet J T) :=
  (waveFrontSet_bundleProduct_subset_productCone _
    (waveFrontSet_bundlePullback_fstWithLp_subset S)
    (waveFrontSet_bundlePullback_sndWithLp_subset T)).trans productCone_tensorCone_subset

variable {S T} in
/-- **The wave front set of an external tensor product in a fixed cone.** If `WF(S) ⊆ Γ₁` and
`WF(T) ⊆ Γ₂`, then the wave front set of `S ⊠ T` lies in the cone `Γ₁ ⊠ Γ₂`, which does not depend
on `S` and `T`. -/
theorem waveFrontSet_bundleTensorProduct_subset_tensorCone {Γ₁ : Set (CotangentBundle I M)}
    {Γ₂ : Set (CotangentBundle J N)} (hS : BundleTest.waveFrontSet I S ⊆ Γ₁)
    (hT : BundleTest.waveFrontSet J T ⊆ Γ₂) :
    BundleTest.waveFrontSet (I.prodWithLp J) (S.bundleTensorProduct T) ⊆ tensorCone Γ₁ Γ₂ :=
  (waveFrontSet_bundleTensorProduct_subset S T).trans (tensorCone_mono hS hT)

end TauCeti.BundleDistribution
