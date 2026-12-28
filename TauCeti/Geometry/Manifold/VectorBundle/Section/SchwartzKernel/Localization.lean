/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.KernelOperator
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Restriction and proper support of operators with a Schwartz kernel on vector bundles

Let `M` and `N` be boundaryless Hausdorff `σ`-compact smooth manifolds with finite-dimensional
models and `V → M`, `W → N` finite-rank smooth real vector bundles. A distributional section `K` of
`V ⊠ Hom(W, |Λ|_N)` over `M × N` is the Schwartz kernel of the operator
`A_K = TauCeti.BundleDistribution.sectionKernelOperator K` from the tests of `W` to the
distributional sections of `V`, with `⟨A_K s, φ⟩ = K (φ ⊗ s)`. This file shows that the support of
`K` is read off from `A_K`, and with it the restrictions of `K` to open products and the two halves
of proper support (Hörmander I, §5.2; Hörmander III, Definition 18.1.21):

* **Cut-offs.** Multiplying `K` by `(x, y) ↦ f x * g y` cuts off the operator to
  `s ↦ f · A_K (g s)`
  (`TauCeti.BundleDistribution.sectionKernelOperator_smulLeftDualCLM_mulProd_apply`), since
  `(f ⊗ g) (φ ⊗ s) = (f φ) ⊗ (g s)` (`TauCeti.BundleTest.smulLeftCLM_mulProd_dualDensityProd`).
  For an operator `A` between bundle tests, the kernel of `s ↦ f · A (g s)` is `(f ⊗ g) K_A`
  (`ContinuousLinearMap.sectionSchwartzKernelDistribution_smulLeftCLM_comp_comp_smulLeftCLM`).
* **Restriction.** For open `O₁ ⊆ M` and `O₂ ⊆ N`, `K` vanishes on `O₁ × O₂` exactly when `A_K s`
  vanishes on `O₁` for every test `s` supported in `O₂`
  (`TauCeti.BundleDistribution.isVanishingOn_prod_iff_isVanishingOn_sectionKernelOperator`,
  `TauCeti.BundleDistribution.disjoint_prod_dsupport_iff_isVanishingOn_sectionKernelOperator`).
  So two kernels agree on the tests supported in `O₁ × O₂` exactly when their operators agree
  there (`TauCeti.BundleDistribution.forall_eq_iff_forall_sectionKernelOperator_apply_eq`), and a
  pair `(x, y)` lies outside the support of `K` exactly when the operator vanishes near `x` on the
  tests supported near `y`
  (`TauCeti.BundleDistribution.notMem_dsupport_iff_isVanishingOn_sectionKernelOperator`).
* **Proper support.** The support of `K` meets every `M × L`, `L ⊆ N` compact, in a compact set
  exactly when the outputs of the tests supported in each compact `L` lie in a fixed compact set
  (`forall_isCompact_dsupport_inter_univ_prod_iff_dsupport_sectionKernelOperator_subset`), and
  it meets every `K₀ × N`, `K₀ ⊆ M` compact, in a compact set exactly when the outputs vanish on
  each compact `K₀` for the tests vanishing near a fixed compact set
  (`forall_isCompact_dsupport_inter_prod_univ_iff_disjoint_dsupport_sectionKernelOperator`), both
  in `TauCeti.BundleDistribution`.

## The argument

From the kernel to the operator these follow from the support bound
`TauCeti.BundleDistribution.dsupport_sectionKernelOperator_subset`. From the operator to the kernel,
take cutoffs `f` equal to `1` near `x` and supported in `O₁`, and `g` equal to `1` near `y` and
supported in `O₂`. The kernel `(f ⊗ g) K` vanishes on every product `φ ⊗ s`, because
`⟨A_K (g s), f φ⟩ = 0`, so it is zero (`TauCeti.BundleTest.ext_dualDensityProd`), and `K` agrees
with it near `(x, y)`. These are the statements of `SchwartzKernel/Restriction.lean` and
`SchwartzKernel/ProperSupport.lean` for operators between bundle tests, for operators with values in
distributional sections.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (the restriction of a kernel to an open set, the support of `K u` and
  properly supported kernels).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Definition 18.1.21 (properly supported operators).
-/

public section

noncomputable section

open Bundle Set Filter Topology
open scoped Manifold ContDiff TensorProduct CompactConvergenceCLM

open TauCeti TauCeti.DensityBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W J]

local notation "PK" => ProjectiveTensor ℝ F (G →L[ℝ] ℝ)

namespace TauCeti.BundleDistribution

open BundleTest

/-- **The kernel of a cut-off operator.** Multiplying the Schwartz kernel `K` by
`(x, y) ↦ f x * g y` cuts off the operator with kernel `K` to `s ↦ f · A_K (g s)`. -/
theorem sectionKernelOperator_smulLeftDualCLM_mulProd_apply
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) (f : C^∞⟮I, M; ℝ⟯)
    (g : C^∞⟮J, N; ℝ⟯) (s : BundleTest J G W) :
    sectionKernelOperator (smulLeftDualCLM (f.mulProd g) K) s =
      smulLeftDualCLM f (sectionKernelOperator K (smulLeftCLM g s)) := by
  ext φ
  simp [smulLeftCLM_mulProd_dualDensityProd]

/-! ### Restriction to open products -/

variable [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [J.Boundaryless]
  [SigmaCompactSpace N] [T2Space N]

/-- **The kernel of a cut-off operator between bundle tests.** The Schwartz kernel of
`s ↦ f · A (g s)`, for smooth functions `f` and `g`, is the kernel of `A` multiplied by
`(x, y) ↦ f x * g y`. -/
theorem
    _root_.ContinuousLinearMap.sectionSchwartzKernelDistribution_smulLeftCLM_comp_comp_smulLeftCLM
    [MeasurableSpace E] [BorelSpace E] (A : BundleTest J G W →L[ℝ] BundleTest I F V)
    (f : C^∞⟮I, M; ℝ⟯) (g : C^∞⟮J, N; ℝ⟯) :
    (smulLeftCLM f ∘L A ∘L smulLeftCLM g).sectionSchwartzKernelDistribution =
      smulLeftDualCLM (f.mulProd g) A.sectionSchwartzKernelDistribution := by
  -- Transport `ContinuousLinearMap.sectionSchwartzKernel_smulLeftCLM_comp_comp_smulLeftCLM`.
  ext Φ
  rw [smulLeftDualCLM_apply, ContinuousLinearMap.sectionSchwartzKernelDistribution_apply,
    ContinuousLinearMap.sectionSchwartzKernelDistribution_apply,
    ContinuousLinearMap.sectionSchwartzKernel_smulLeftCLM_comp_comp_smulLeftCLM,
    ContinuousLinearMap.comp_apply]
  congr 1
  ext p
  simp [smulLeftCLM_apply, dualDensityExternalTensorEquiv_symm_apply]

/-- **The kernel vanishes where the operator does.** If, for open sets `O₁ ⊆ M` and `O₂ ⊆ N`, the
operator with Schwartz kernel `K` sends every test supported in `O₂` to a distributional section
vanishing on `O₁`, then the support of `K` misses `O₁ × O₂`. -/
theorem disjoint_prod_dsupport_of_isVanishingOn_sectionKernelOperator
    {K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)} {O₁ : Set M} {O₂ : Set N}
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (hK : ∀ s : BundleTest J G W, closure {y | s y ≠ 0} ⊆ O₂ →
      IsVanishingOn (sectionKernelOperator K s) O₁) :
    Disjoint (O₁ ×ˢ O₂) (dsupport K) := by
  refine disjoint_left.2 fun p hp hpK ↦ ?_
  -- Cutoffs `f` equal to `1` near `p.1` and supported in `O₁`, and `g` likewise for `p.2`, `O₂`.
  obtain ⟨f, hf1, hfO⟩ : ∃ f : C^∞⟮I, M; ℝ⟯, (∀ᶠ x in 𝓝 p.1, f x = 1) ∧ tsupport f ⊆ O₁ := by
    obtain ⟨f, hf, hf1, -, hfO, -⟩ :=
      isCompact_singleton.exists_contMDiff_one_nhds_tsupport_subset I hO₁
        (singleton_subset_iff.2 hp.1)
    exact ⟨⟨f, hf⟩, by rwa [nhdsSet_singleton] at hf1, hfO⟩
  obtain ⟨g, hg1, hgO⟩ : ∃ g : C^∞⟮J, N; ℝ⟯, (∀ᶠ y in 𝓝 p.2, g y = 1) ∧ tsupport g ⊆ O₂ := by
    obtain ⟨g, hg, hg1, -, hgO, -⟩ :=
      isCompact_singleton.exists_contMDiff_one_nhds_tsupport_subset J hO₂
        (singleton_subset_iff.2 hp.2)
    exact ⟨⟨g, hg⟩, by rwa [nhdsSet_singleton] at hg1, hgO⟩
  -- The cut-off kernel `(f ⊗ g) K` vanishes on every product `φ ⊗ s`, hence is zero.
  have hfgK : smulLeftDualCLM (f.mulProd g) K = 0 := by
    refine (ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm.injective
      (ext_dualDensityProd fun φ s ↦ ?_)
    have h : sectionKernelOperator (smulLeftDualCLM (f.mulProd g) K) s φ = 0 := by
      rw [sectionKernelOperator_smulLeftDualCLM_mulProd_apply, smulLeftDualCLM_apply]
      exact isVanishingOn_iff.1 (hK _ ((tsupport_smulLeftCLM_subset g s).trans
        (inter_subset_left.trans hgO))) _ ((tsupport_smulLeftCLM_subset f φ).trans
          (inter_subset_left.trans hfO))
    simpa using h
  -- Near `p`, where `f ⊗ g = 1`, the kernel `K` agrees with `(f ⊗ g) K`.
  refine notMem_dsupport_iff.2 ⟨interior {q | f q.1 = 1 ∧ g q.2 = 1}, isOpen_interior,
    mem_interior_iff_mem_nhds.2 (prod_mem_nhds hf1 hg1), isVanishingOn_iff.2 fun Φ hΦ ↦ ?_⟩ hpK
  have hΦ' : smulLeftCLM (f.mulProd g) Φ = Φ :=
    smulLeftCLM_eq_self_of_forall_ne_zero fun q hq ↦ by
      obtain ⟨h₁, h₂⟩ := interior_subset (hΦ (subset_closure hq))
      simp [ContMDiffMap.mulProd_apply, h₁, h₂]
  rw [← hΦ', ← smulLeftDualCLM_apply, hfgK, _root_.zero_apply]

/-- **Restriction of a Schwartz kernel to an open product.** For open sets `O₁ ⊆ M` and
`O₂ ⊆ N`, the kernel `K` vanishes on `O₁ × O₂` exactly when the operator with kernel `K` sends every
test supported in `O₂` to a distributional section vanishing on `O₁`. -/
theorem isVanishingOn_prod_iff_isVanishingOn_sectionKernelOperator
    {K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)} {O₁ : Set M} {O₂ : Set N}
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) :
    IsVanishingOn K (O₁ ×ˢ O₂) ↔ ∀ s : BundleTest J G W, closure {y | s y ≠ 0} ⊆ O₂ →
      IsVanishingOn (sectionKernelOperator K s) O₁ := by
  refine ⟨fun hK s hs ↦ isVanishingOn_iff.2 fun φ hφ ↦ ?_, fun hK ↦
    (isVanishingOn_iff_disjoint_dsupport K (hO₁.prod hO₂)).2
      (disjoint_prod_dsupport_of_isVanishingOn_sectionKernelOperator hO₁ hO₂ hK)⟩
  rw [sectionKernelOperator_apply]
  exact isVanishingOn_iff.1 hK _ ((tsupport_dualDensityProd_subset φ s).trans (prod_mono hφ hs))

/-- **The support of a Schwartz kernel on an open product.** For open sets `O₁ ⊆ M` and `O₂ ⊆ N`,
the support of the kernel `K` misses `O₁ × O₂` exactly when the operator with kernel `K` sends every
test supported in `O₂` to a distributional section vanishing on `O₁`. -/
theorem disjoint_prod_dsupport_iff_isVanishingOn_sectionKernelOperator
    {K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)} {O₁ : Set M} {O₂ : Set N}
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) :
    Disjoint (O₁ ×ˢ O₂) (dsupport K) ↔ ∀ s : BundleTest J G W, closure {y | s y ≠ 0} ⊆ O₂ →
      IsVanishingOn (sectionKernelOperator K s) O₁ :=
  (isVanishingOn_iff_disjoint_dsupport K (hO₁.prod hO₂)).symm.trans
    (isVanishingOn_prod_iff_isVanishingOn_sectionKernelOperator hO₁ hO₂)

/-- **The support of a Schwartz kernel.** A pair `(x, y)` lies outside the support of the kernel `K`
exactly when there are neighbourhoods `O₁` of `x` and `O₂` of `y` such that the operator with
kernel `K` sends every test supported in `O₂` to a distributional section vanishing on `O₁`. -/
theorem notMem_dsupport_iff_isVanishingOn_sectionKernelOperator
    {K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)} {x : M} {y : N} :
    (x, y) ∉ dsupport K ↔ ∃ O₁ ∈ 𝓝 x, ∃ O₂ ∈ 𝓝 y, ∀ s : BundleTest J G W,
      closure {y | s y ≠ 0} ⊆ O₂ → IsVanishingOn (sectionKernelOperator K s) O₁ := by
  constructor
  · intro hp
    obtain ⟨O₁, O₂, hO₁, hO₂, hxO₁, hyO₂, hO⟩ :=
      isOpen_prod_iff.1 (isClosed_dsupport K).isOpen_compl x y hp
    exact ⟨O₁, hO₁.mem_nhds hxO₁, O₂, hO₂.mem_nhds hyO₂,
      (disjoint_prod_dsupport_iff_isVanishingOn_sectionKernelOperator hO₁ hO₂).1
        (subset_compl_iff_disjoint_right.1 hO)⟩
  · rintro ⟨O₁, hO₁, O₂, hO₂, hK⟩
    refine disjoint_left.1 (disjoint_prod_dsupport_of_isVanishingOn_sectionKernelOperator
      isOpen_interior isOpen_interior fun s hs ↦ (hK s (hs.trans interior_subset)).mono
        interior_subset)
      ⟨mem_interior_iff_mem_nhds.2 hO₁, mem_interior_iff_mem_nhds.2 hO₂⟩

/-- **The restriction of a Schwartz kernel to an open product is determined by the restriction of
its operator, and conversely.** For open sets `O₁ ⊆ M` and `O₂ ⊆ N`, the kernels `K` and `K'` agree
on the tests supported in `O₁ × O₂` exactly when `⟨A_K s, φ⟩ = ⟨A_K' s, φ⟩` for all tests `s`
supported in `O₂` and dual-density tests `φ` supported in `O₁`. -/
theorem forall_eq_iff_forall_sectionKernelOperator_apply_eq
    {K K' : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)} {O₁ : Set M}
    {O₂ : Set N} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) :
    (∀ Φ : DualDensityTest (I.prod J) (M × N) PK (KernelCoeff J V W),
        closure {p | Φ p ≠ 0} ⊆ O₁ ×ˢ O₂ → K Φ = K' Φ) ↔
      ∀ s : BundleTest J G W, closure {y | s y ≠ 0} ⊆ O₂ →
        ∀ φ : DualDensityTest I M F V, closure {x | φ x ≠ 0} ⊆ O₁ →
          sectionKernelOperator K s φ = sectionKernelOperator K' s φ := by
  have h := isVanishingOn_prod_iff_isVanishingOn_sectionKernelOperator (K := K - K') hO₁ hO₂
  simp only [isVanishingOn_iff, _root_.sub_apply, sub_eq_zero,
    sectionKernelOperator_apply] at h
  simpa only [sectionKernelOperator_apply] using h

/-! ### Proper support -/

/-- **Proper support over `N`.** The support of the Schwartz kernel `K` meets every `M × L`, for
`L ⊆ N` compact, in a compact set exactly when for every compact `L ⊆ N` there is a compact
`L' ⊆ M` containing the supports of the images under the operator with kernel `K` of all tests
supported in `L`. -/
theorem forall_isCompact_dsupport_inter_univ_prod_iff_dsupport_sectionKernelOperator_subset
    {K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)} :
    (∀ L : Set N, IsCompact L → IsCompact (dsupport K ∩ univ ×ˢ L)) ↔
      ∀ L : Set N, IsCompact L → ∃ L' : Set M, IsCompact L' ∧ ∀ s : BundleTest J G W,
        closure {y | s y ≠ 0} ⊆ L → dsupport (sectionKernelOperator K s) ⊆ L' := by
  refine ⟨fun hK L hL ↦ ⟨_, (hK L hL).image continuous_fst, fun s hs ↦
    (dsupport_sectionKernelOperator_subset K s).trans
      (image_mono (inter_subset_inter_right _ (prod_mono subset_rfl hs)))⟩,
    fun hA L hL ↦ ?_⟩
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
  obtain ⟨L₁, hL₁, hLL₁⟩ := exists_compact_superset hL
  obtain ⟨L', hL', hA'⟩ := hA L₁ hL₁
  -- The kernel vanishes on `L'ᶜ × interior L₁`.
  have hdisj := disjoint_prod_dsupport_of_isVanishingOn_sectionKernelOperator
    hL'.isClosed.isOpen_compl isOpen_interior fun s hs ↦
      (isVanishingOn_iff_disjoint_dsupport _ hL'.isClosed.isOpen_compl).2
        (disjoint_compl_left_iff_subset.2 (hA' s (hs.trans interior_subset)))
  refine (hL'.prod hL).of_isClosed_subset
    ((isClosed_dsupport _).inter (isClosed_univ.prod hL.isClosed)) fun p hp ↦ ⟨?_, hp.2.2⟩
  by_contra hpL'
  exact disjoint_left.1 hdisj ⟨hpL', hLL₁ hp.2.2⟩ hp.1

/-- **Proper support over `M`.** The support of the Schwartz kernel `K` meets every `K₀ × N`, for
`K₀ ⊆ M` compact, in a compact set exactly when for every compact `K₀ ⊆ M` there is a compact
`K' ⊆ N` such that the operator with kernel `K` sends every test vanishing near `K'` to a
distributional section whose support misses `K₀`. -/
theorem forall_isCompact_dsupport_inter_prod_univ_iff_disjoint_dsupport_sectionKernelOperator
    {K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)} :
    (∀ K₀ : Set M, IsCompact K₀ → IsCompact (dsupport K ∩ K₀ ×ˢ univ)) ↔
      ∀ K₀ : Set M, IsCompact K₀ → ∃ K' : Set N, IsCompact K' ∧ ∀ s : BundleTest J G W,
        (∀ᶠ y in 𝓝ˢ K', s y = 0) → Disjoint K₀ (dsupport (sectionKernelOperator K s)) := by
  constructor
  · refine fun hK K₀ hK₀ ↦ ⟨_, (hK K₀ hK₀).image continuous_snd, fun s hs ↦
      disjoint_left.2 fun x hx hxs ↦ ?_⟩
    -- A point `x` of the support of the output comes from some `(x, y)` in the support of `K`
    -- with `y` in the support of `s`, but then `y` lies over `K₀`, near which `s` vanishes.
    obtain ⟨O, hO, hKO, hsO⟩ := mem_nhdsSet_iff_exists.1 hs
    obtain ⟨p, ⟨hpK, -, hps⟩, rfl⟩ := dsupport_sectionKernelOperator_subset K s hxs
    have hsub : closure {y | s y ≠ 0} ⊆ Oᶜ :=
      closure_minimal (fun y hy hyO ↦ hy (hsO hyO)) hO.isClosed_compl
    exact hsub hps (hKO ⟨p, ⟨hpK, hx, mem_univ _⟩, rfl⟩)
  · intro hA K₀ hK₀
    have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    obtain ⟨K₁, hK₁, hKK₁⟩ := exists_compact_superset hK₀
    obtain ⟨K', hK', hA'⟩ := hA K₁ hK₁
    -- The kernel vanishes on `interior K₁ × K'ᶜ`: a test supported in `K'ᶜ` vanishes near `K'`.
    have hdisj := disjoint_prod_dsupport_of_isVanishingOn_sectionKernelOperator isOpen_interior
      hK'.isClosed.isOpen_compl fun s hs ↦
        (isVanishingOn_iff_disjoint_dsupport _ isOpen_interior).2 <|
          (hA' s (mem_nhdsSet_iff_exists.2 ⟨(closure {y | s y ≠ 0})ᶜ,
            isClosed_closure.isOpen_compl, subset_compl_comm.1 hs,
            fun y hy ↦ not_not.1 fun h ↦ hy (subset_closure h)⟩)).mono_left interior_subset
    refine (hK₀.prod hK').of_isClosed_subset
      ((isClosed_dsupport _).inter (hK₀.isClosed.prod isClosed_univ)) fun p hp ↦ ⟨hp.2.1, ?_⟩
    by_contra hpK'
    exact disjoint_left.1 hdisj ⟨hKK₁ hp.2.1, hpK'⟩ hp.1

end TauCeti.BundleDistribution
