/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.Support
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.Operator
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.Transpose

/-!
# Proper support of operators and of their Schwartz kernels

Let `A : Γ_c(W) → Γ_c(V)` be a continuous linear map between the bundle tests of vector bundles
`W → N` and `V → M`, and `K_A` its Schwartz kernel (`ContinuousLinearMap.sectionSchwartzKernel`), a
functional on the bundle tests over `M × N`. The operator `A` is **properly supported** when

* for every compact `L ⊆ N` there is a compact `L' ⊆ M` such that `A t` is supported in `L'`
  whenever `t` is supported in `L`, and
* for every compact `K ⊆ M` there is a compact `K' ⊆ N` such that `A t` vanishes on `K` whenever
  `t` vanishes near `K'`,

as for `TauCeti.IsSectionProperlySupported`. The kernel `K_A` has **proper support** when its
support meets every `M × L` and every `K × N`, for `L ⊆ N` and `K ⊆ M` compact, in a compact set.
This file proves that each half of the first condition is equivalent to the corresponding half of
the second (Hörmander I, §5.2; Hörmander III, Definition 18.1.21):

* `ContinuousLinearMap.forall_isCompact_dsupport_sectionSchwartzKernel_inter_univ_prod_iff`: the
  support of `K_A` meets every `M × L` in a compact set exactly when `A` sends the tests supported
  in each compact `L` to tests supported in a fixed compact set;
* `ContinuousLinearMap.forall_isCompact_dsupport_sectionSchwartzKernel_inter_prod_univ_iff`: the
  support of `K_A` meets every `K × N` in a compact set exactly when the values of `A t` on each
  compact `K` only depend on `t` near a fixed compact set.

From the operator to the kernel, the key fact is that the kernel vanishes on `O₁ × O₂`, for open
sets `O₁ ⊆ M` and `O₂ ⊆ N`, as soon as `A t` vanishes on `O₁` for every test `t` supported in `O₂`
(`ContinuousLinearMap.disjoint_prod_dsupport_sectionSchwartzKernel`). For the first condition take
`O₁ = M \ L'` and `O₂` the interior of a compact neighbourhood of `L`; for the second, `O₁` the
interior of a compact neighbourhood of `K` and `O₂ = N \ K'`. These directions hold for every
finite-dimensional model.

From the kernel to the operator, the support of `A t` lies in the set of points `x` with
`(x, y) ∈ supp K_A` for some `y ∈ supp t`
(`ContinuousLinearMap.tsupport_apply_subset_image_fst_dsupport_sectionSchwartzKernel`): the
support of the distributional section of `A t` satisfies this bound
(`TauCeti.BundleTest.dsupport_subset_image_fst_of_forall_eq_externalTensor`), and it is the
support of `A t` because `A t` is continuous
(`TauCeti.BundleDistribution.dsupport_ofSection`). This uses a model with an inner product, as
`ℝⁿ` has.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (the support of `K u` and properly supported kernels).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Definition 18.1.21 (properly supported operators).
-/

public section

noncomputable section

open Bundle Set Filter Topology TauCeti TauCeti.BundleTest
open scoped ContDiff Manifold

namespace ContinuousLinearMap

section ToKernel

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]
  (A : BundleTest J F' W →L[ℝ] BundleTest I F V)

/-- **Operators with compactly supported outputs have kernels with proper support over `N`.** If
for every compact `L ⊆ N` there is a compact `L' ⊆ M` containing the supports of the images of all
tests supported in `L`, then the support of the Schwartz kernel of `A` meets each `M × L`, for
`L ⊆ N` compact, in a compact set. -/
theorem isCompact_dsupport_sectionSchwartzKernel_inter_univ_prod
    (hA : ∀ L : Set N, IsCompact L → ∃ L' : Set M, IsCompact L' ∧
      ∀ t : BundleTest J F' W, closure {y | t y ≠ 0} ⊆ L → closure {x | A t x ≠ 0} ⊆ L')
    {L : Set N} (hL : IsCompact L) :
    IsCompact (dsupport A.sectionSchwartzKernel ∩ univ ×ˢ L) := by
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
  obtain ⟨L₁, hL₁, hLL₁⟩ := exists_compact_superset hL
  obtain ⟨L', hL', hA'⟩ := hA L₁ hL₁
  -- The kernel vanishes on `L'ᶜ × interior L₁`.
  have hdisj := A.disjoint_prod_dsupport_sectionSchwartzKernel hL'.isClosed.isOpen_compl
    isOpen_interior fun t ht x hx ↦ not_not.1 fun h ↦
      hx (hA' t (ht.trans interior_subset) (subset_closure h))
  refine (hL'.prod hL).of_isClosed_subset
    ((isClosed_dsupport _).inter (isClosed_univ.prod hL.isClosed)) fun p hp ↦ ⟨?_, hp.2.2⟩
  by_contra hpL'
  exact disjoint_left.1 hdisj ⟨hpL', hLL₁ hp.2.2⟩ hp.1

/-- **Operators of finite propagation have kernels with proper support over `M`.** If for every
compact `K ⊆ M` there is a compact `K' ⊆ N` such that `A t` vanishes on `K` whenever `t` vanishes
near `K'`, then the support of the Schwartz kernel of `A` meets each `K × N`, for `K ⊆ M` compact,
in a compact set. -/
theorem isCompact_dsupport_sectionSchwartzKernel_inter_prod_univ
    (hA : ∀ K : Set M, IsCompact K → ∃ K' : Set N, IsCompact K' ∧
      ∀ t : BundleTest J F' W, (∀ᶠ y in 𝓝ˢ K', t y = 0) → ∀ x ∈ K, A t x = 0)
    {K : Set M} (hK : IsCompact K) :
    IsCompact (dsupport A.sectionSchwartzKernel ∩ K ×ˢ univ) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K₁, hK₁, hKK₁⟩ := exists_compact_superset hK
  obtain ⟨K', hK', hA'⟩ := hA K₁ hK₁
  -- The kernel vanishes on `interior K₁ × K'ᶜ`: a test supported in `K'ᶜ` vanishes near `K'`.
  have hdisj := A.disjoint_prod_dsupport_sectionSchwartzKernel isOpen_interior
    hK'.isClosed.isOpen_compl fun t ht x hx ↦ hA' t
      (mem_nhdsSet_iff_exists.2 ⟨(closure {y | t y ≠ 0})ᶜ, isClosed_closure.isOpen_compl,
        subset_compl_comm.1 ht, fun y hy ↦ not_not.1 fun h ↦ hy (subset_closure h)⟩)
      x (interior_subset hx)
  refine (hK.prod hK').of_isClosed_subset
    ((isClosed_dsupport _).inter (hK.isClosed.prod isClosed_univ)) fun p hp ↦ ⟨hp.2.1, ?_⟩
  by_contra hpK'
  exact disjoint_left.1 hdisj ⟨hKK₁ hp.2.1, hpK'⟩ hp.1

end ToKernel

section OfKernel

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]
  (A : BundleTest J F' W →L[ℝ] BundleTest I F V)

/-- **The support of the image of a test.** The support of `A t` lies in the set of points `x`
such that `(x, y)` lies in the support of the Schwartz kernel of `A` for some `y` in the support
of `t`. -/
theorem tsupport_apply_subset_image_fst_dsupport_sectionSchwartzKernel (t : BundleTest J F' W) :
    closure {x | A t x ≠ 0} ⊆
      Prod.fst '' (dsupport A.sectionSchwartzKernel ∩ univ ×ˢ closure {y | t y ≠ 0}) := by
  rw [← BundleDistribution.dsupport_ofSection (I := I) (A t).contMDiff.continuous]
  exact dsupport_subset_image_fst_of_forall_eq_externalTensor fun φ ↦
    (sectionSchwartzKernel_externalTensor A φ t).symm

/-- **Proper support over `N`.** The support of the Schwartz kernel of `A` meets every `M × L`, for
`L ⊆ N` compact, in a compact set exactly when for every compact `L ⊆ N` there is a compact
`L' ⊆ M` containing the supports of the images of all tests supported in `L`. -/
theorem forall_isCompact_dsupport_sectionSchwartzKernel_inter_univ_prod_iff :
    (∀ L : Set N, IsCompact L → IsCompact (dsupport A.sectionSchwartzKernel ∩ univ ×ˢ L)) ↔
      ∀ L : Set N, IsCompact L → ∃ L' : Set M, IsCompact L' ∧
        ∀ t : BundleTest J F' W, closure {y | t y ≠ 0} ⊆ L → closure {x | A t x ≠ 0} ⊆ L' := by
  refine ⟨fun hK L hL ↦ ⟨_, (hK L hL).image continuous_fst, fun t ht ↦ ?_⟩,
    fun hA _ hL ↦ A.isCompact_dsupport_sectionSchwartzKernel_inter_univ_prod hA hL⟩
  exact (A.tsupport_apply_subset_image_fst_dsupport_sectionSchwartzKernel t).trans
    (image_mono (inter_subset_inter_right _ (prod_mono subset_rfl ht)))

/-- **Proper support over `M`.** The support of the Schwartz kernel of `A` meets every `K × N`, for
`K ⊆ M` compact, in a compact set exactly when for every compact `K ⊆ M` there is a compact
`K' ⊆ N` such that `A t` vanishes on `K` whenever `t` vanishes near `K'`. -/
theorem forall_isCompact_dsupport_sectionSchwartzKernel_inter_prod_univ_iff :
    (∀ K : Set M, IsCompact K → IsCompact (dsupport A.sectionSchwartzKernel ∩ K ×ˢ univ)) ↔
      ∀ K : Set M, IsCompact K → ∃ K' : Set N, IsCompact K' ∧
        ∀ t : BundleTest J F' W, (∀ᶠ y in 𝓝ˢ K', t y = 0) → ∀ x ∈ K, A t x = 0 := by
  refine ⟨fun hK K hK' ↦ ⟨_, (hK K hK').image continuous_snd, fun t ht x hx ↦ ?_⟩,
    fun hA _ hK ↦ A.isCompact_dsupport_sectionSchwartzKernel_inter_prod_univ hA hK⟩
  -- If `A t x ≠ 0`, some `(x, y)` in the support of the kernel has `y` in the support of `t`,
  -- but then `y` lies over `K`, near which `t` vanishes.
  by_contra hAt
  obtain ⟨O, hO, hKO, htO⟩ := mem_nhdsSet_iff_exists.1 ht
  obtain ⟨p, ⟨hpK, -, hpt⟩, rfl⟩ :=
    A.tsupport_apply_subset_image_fst_dsupport_sectionSchwartzKernel t (subset_closure hAt)
  have hsub : closure {y | t y ≠ 0} ⊆ Oᶜ :=
    closure_minimal (fun y hy hyO ↦ hy (htO hyO)) hO.isClosed_compl
  exact hsub hpt (hKO ⟨p, ⟨hpK, hx, mem_univ _⟩, rfl⟩)

end OfKernel

end ContinuousLinearMap
