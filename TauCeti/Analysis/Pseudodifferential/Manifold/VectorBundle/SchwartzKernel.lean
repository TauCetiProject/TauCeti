/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Distribution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Smoothing
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.BundleDistribution
import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.ProperSupport
import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.Restriction

/-!
# The Schwartz kernel of a pseudodifferential operator between vector bundles

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, let `E`, `F` be smooth complex vector bundles
over `M` with finite-dimensional model fibres `V` and `W`, and let `P : Γ(E) → Γ(F)` be a
classical pseudodifferential operator of order `m`
(`TauCeti.sectionClassicalPseudodifferentialOperators`). It acts continuously on the bundle tests
(`TauCeti.BundleTest.sectionPseudodifferentialCLM`), and each output `P s` is a distributional
section of `F` (`TauCeti.BundleDistribution.ofSection`), a functional on the tests `φ` of the
`F`-dual densities `Hom(F, |Λ|)`. By the Schwartz kernel theorem with coefficients in vector
bundles, `P` has a distribution kernel that needs no choice of measure: the Schwartz kernel
(`ContinuousLinearMap.sectionSchwartzKernel`) of its action on bundle tests, the continuous linear
map `K_P` on the bundle tests of the external tensor product `Hom(F, |Λ|) ⊠ E` over `M × M`
(`TauCeti.BundleTest.sectionPseudodifferentialKernel`), such that

`K_P (φ ⊠ s) = ∫ φ (P s)`

for every dual-density test `φ` of `F` and every bundle test `s` of `E`
(`TauCeti.BundleTest.sectionPseudodifferentialKernel_externalTensor`). These values determine `K_P`
(`TauCeti.BundleTest.eq_sectionPseudodifferentialKernel_iff`), `K_P` does not depend on the order
at which `P` is taken (`TauCeti.BundleTest.sectionPseudodifferentialKernel_congr`), and `K_P` is
real-linear in `P`. Formally `P s (x) = ∫ K_P(x, y) s(y)`.

Through `|Λ_{M×M}| ≅ |Λ_M| ⊠ |Λ_M|` this is the kernel with coefficients in `F ⊠ (E* ⊗ |Λ|)` of
Hörmander, §6.3: the distributional section `K_P` of `F ⊠ Hom(E, |Λ|)` over `M × M`
(`TauCeti.BundleTest.sectionPseudodifferentialKernelDistribution`) with

`K_P (φ ⊗ s) = ∫ φ (P s)`

on the products `φ ⊗ s` of a dual-density test `φ` of `F` and a test `s` of `E`
(`TauCeti.BundleTest.sectionPseudodifferentialKernelDistribution_dualDensityProd`), which determine
it (`TauCeti.BundleTest.eq_sectionPseudodifferentialKernelDistribution_iff`). Both kernels are read
from each other through the isomorphism of the two spaces of kernel tests
(`TauCeti.BundleTest.dualDensityExternalTensorEquiv`), which preserves supports, so they have the
same support (`TauCeti.BundleTest.dsupport_sectionPseudodifferentialKernelDistribution`). So the
support statements below hold for both kernels, and so does the description off the diagonal
(`TauCeti.BundleTest.exists_sectionPseudodifferentialKernelDistribution_eq_of_ne`).

The kernel is singular only along the diagonal, in the following sense.

* **Off the diagonal.** Each pair `(x, y)` with `x ≠ y` has a neighbourhood `U` on which `K_P`
  is the kernel of an operator of order `-∞`: there is `Q` of order `-∞` with `K_P Φ = K_Q Φ` for
  every test `Φ` supported in `U`
  (`TauCeti.BundleTest.exists_sectionPseudodifferentialKernel_eq_of_ne`). Near `(x, y)` the kernel
  of any continuous operator is the kernel of `f₁ P g₁`, for smooth cutoffs `f₁` and `g₁` with
  disjoint supports (`ContinuousLinearMap.exists_sectionSchwartzKernel_eq_of_ne`), and
  `Q = f₁ P g₁` has order `-∞` by pseudolocality
  (`TauCeti.smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators`). On a compact
  manifold of positive dimension, with a measure of smooth nonvanishing chart densities, the
  operators of order `-∞` are the integral operators with smooth kernels
  (`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_iff_exists_forall_apply_eq_integral`).
* **Local operators.** For a local operator `P`, such as a differential operator or the
  identity, the operator `f₁ P g₁` is zero, so `K_P` is supported on the diagonal
  (`TauCeti.BundleTest.dsupport_sectionPseudodifferentialKernel_subset_diagonal`). The kernel of
  the identity is the delta section along the diagonal, `K (φ ⊠ s) = ∫ φ (s)`
  (`TauCeti.BundleTest.sectionPseudodifferentialKernel_id_externalTensor`,
  `TauCeti.BundleTest.dsupport_sectionPseudodifferentialKernel_id_subset_diagonal`).

**Cutoffs and restriction to open sets.** The kernel of `f P g`, for smooth real functions `f` and
`g`, is `K_P` multiplied by `(x, y) ↦ f x * g y`
(`TauCeti.BundleTest.sectionPseudodifferentialKernel_smul_comp_smul`). For open sets `O₁` and `O₂`
of `M`, the restriction of `K_P` to `O₁ × O₂` and the restriction of `P` to the sections
supported in `O₂`, read on `O₁`, determine each other: `K_P` vanishes on `O₁ × O₂` exactly when
`P s` vanishes on `O₁` for every compactly supported section `s` supported in `O₂`
(`TauCeti.BundleTest.disjoint_prod_dsupport_sectionPseudodifferentialKernel_iff`), and the kernels
of `P` and `Q` agree on `O₁ × O₂` exactly when `P s` and `Q s` agree on `O₁` for all such `s`
(`TauCeti.BundleTest.forall_sectionPseudodifferentialKernel_eq_iff`).

Since `P` is properly supported (`TauCeti.IsSectionProperlySupported`), its kernel has proper
support: the support of `K_P` meets each `M × L` and each `L × M`, for `L ⊆ M` compact, in a compact
set (`TauCeti.BundleTest.isCompact_dsupport_sectionPseudodifferentialKernel_inter_univ_prod`,
`TauCeti.BundleTest.isCompact_dsupport_sectionPseudodifferentialKernel_inter_prod_univ`). These are
the two halves of the comparison between proper support of an operator on bundle tests and of its
kernel (`ContinuousLinearMap.forall_isCompact_dsupport_sectionSchwartzKernel_inter_univ_prod_iff`,
`ContinuousLinearMap.forall_isCompact_dsupport_sectionSchwartzKernel_inter_prod_univ_iff`).

This is the bundle form of `TauCeti.BundleTest.pseudodifferentialKernel` for operators on scalar
functions, which is taken relative to a measure.

## Main declarations

* `TauCeti.BundleTest.sectionPseudodifferentialKernel`: the Schwartz kernel of `P`.
* `TauCeti.BundleTest.sectionPseudodifferentialKernel_externalTensor`,
  `TauCeti.BundleTest.eq_sectionPseudodifferentialKernel_iff`: its values on external tensor
  products, which determine it; it is independent of the order
  (`TauCeti.BundleTest.sectionPseudodifferentialKernel_congr`) and additive and real-homogeneous
  in the operator (`TauCeti.BundleTest.sectionPseudodifferentialKernel_add`,
  `TauCeti.BundleTest.sectionPseudodifferentialKernel_zero`,
  `TauCeti.BundleTest.sectionPseudodifferentialKernel_ofReal_smul`).
* `TauCeti.BundleTest.sectionPseudodifferentialKernelDistribution`: the Schwartz kernel of `P` as
  a distributional section of `F ⊠ Hom(E, |Λ|)`, with its values
  `TauCeti.BundleTest.sectionPseudodifferentialKernelDistribution_dualDensityProd` on products,
  which determine it (`TauCeti.BundleTest.eq_sectionPseudodifferentialKernelDistribution_iff`),
  its real-linearity in the operator
  (`TauCeti.BundleTest.sectionPseudodifferentialKernelDistribution_add`,
  `TauCeti.BundleTest.sectionPseudodifferentialKernelDistribution_zero`,
  `TauCeti.BundleTest.sectionPseudodifferentialKernelDistribution_ofReal_smul`),
  and its support `TauCeti.BundleTest.dsupport_sectionPseudodifferentialKernelDistribution`.
* `TauCeti.BundleTest.exists_sectionPseudodifferentialKernel_eq_of_ne`,
  `TauCeti.BundleTest.exists_sectionPseudodifferentialKernelDistribution_eq_of_ne`: off the
  diagonal, the kernel is the kernel of an operator of order `-∞`.
* `TauCeti.BundleTest.dsupport_sectionPseudodifferentialKernel_subset_diagonal`: the kernel of a
  local operator is supported on the diagonal.
* `TauCeti.BundleTest.sectionPseudodifferentialKernel_id_externalTensor`: the kernel of the
  identity.
* `TauCeti.BundleTest.isCompact_dsupport_sectionPseudodifferentialKernel_inter_univ_prod`,
  `TauCeti.BundleTest.isCompact_dsupport_sectionPseudodifferentialKernel_inter_prod_univ`: the
  kernel has proper support.
* `TauCeti.BundleTest.sectionPseudodifferentialKernel_smul_comp_smul`: the kernel of a cut-off
  operator.
* `TauCeti.BundleTest.disjoint_prod_dsupport_sectionPseudodifferentialKernel_iff`,
  `TauCeti.BundleTest.forall_sectionPseudodifferentialKernel_eq_iff`: the restriction of the
  kernel to `O₁ × O₂` and the restriction of the operator determine each other.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 and §6.3 (the Schwartz kernel theorem, with coefficients in vector bundles
  and densities).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (pseudolocality, and the kernel of a pseudodifferential operator is smooth off the
  diagonal).
-/

public section

noncomputable section

open Bundle Set Filter Topology ContMDiffSection
open scoped ContDiff Manifold

namespace TauCeti.BundleTest

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {m : ℝ}

/-- The **Schwartz kernel** of a classical pseudodifferential operator `P : Γ(E) → Γ(F)` between
vector bundles: the Schwartz kernel (`ContinuousLinearMap.sectionSchwartzKernel`) of its action on
bundle tests, the continuous linear map on the bundle tests of `Hom(F, |Λ|) ⊠ E` over `M × M`
taking the value `∫ φ (P s)` on `φ ⊠ s`
(`TauCeti.BundleTest.sectionPseudodifferentialKernel_externalTensor`). Formally
`P s (x) = ∫ K_P(x, y) s(y)`. -/
def sectionPseudodifferentialKernel (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    BundleTest (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n))
      (ProjectiveTensor ℝ (W →L[ℝ] ℝ) V)
      (ExternalTensor ℝ (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) E) →L[ℝ]
        ℝ :=
  (sectionPseudodifferentialCLM P hP).sectionSchwartzKernel

/-- The Schwartz kernel of `P` is the Schwartz kernel of its action on bundle tests, so the API of
`ContinuousLinearMap.sectionSchwartzKernel` applies to it. -/
theorem sectionPseudodifferentialKernel_eq_sectionSchwartzKernel
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    sectionPseudodifferentialKernel hP =
      (sectionPseudodifferentialCLM P hP).sectionSchwartzKernel :=
  (rfl)

/-- The defining property of the Schwartz kernel of `P`: on `φ ⊠ s` it is the distributional
section `P s` evaluated on `φ`. -/
@[simp]
theorem sectionPseudodifferentialKernel_externalTensor
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F)
    (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    sectionPseudodifferentialKernel hP (φ.externalTensor s) =
      BundleDistribution.ofSection _ W (⇑(sectionPseudodifferentialCLM P hP s)) φ :=
  (sectionPseudodifferentialCLM P hP).sectionSchwartzKernel_externalTensor φ s

/-- A continuous linear map on the tests of `Hom(F, |Λ|) ⊠ E` is the Schwartz kernel of `P`
exactly when it takes the value `∫ φ (P s)` on every `φ ⊠ s`. -/
theorem eq_sectionPseudodifferentialKernel_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {K : BundleTest (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n))
      (ProjectiveTensor ℝ (W →L[ℝ] ℝ) V)
      (ExternalTensor ℝ (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) E) →L[ℝ]
        ℝ} :
    K = sectionPseudodifferentialKernel hP ↔ ∀ φ s, K (φ.externalTensor s) =
      BundleDistribution.ofSection _ W (⇑(sectionPseudodifferentialCLM P hP s)) φ :=
  ContinuousLinearMap.eq_sectionSchwartzKernel_iff

/-- The Schwartz kernel of `P` does not depend on the order `m` at which `P` is taken: kernels of
equal operators taken at different orders are equal. -/
theorem sectionPseudodifferentialKernel_congr {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m') (h : P = Q) :
    sectionPseudodifferentialKernel hP = sectionPseudodifferentialKernel hQ := by
  subst h
  rw [sectionPseudodifferentialKernel_eq_sectionSchwartzKernel,
    sectionPseudodifferentialKernel_eq_sectionSchwartzKernel]
  congr 1
  ext
  simp

/-- The Schwartz kernel is additive in the operator, at any orders. -/
theorem sectionPseudodifferentialKernel_add {m' m'' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hPQ : P + Q ∈ sectionClassicalPseudodifferentialOperators m'') :
    sectionPseudodifferentialKernel hPQ =
      sectionPseudodifferentialKernel hP + sectionPseudodifferentialKernel hQ := by
  simp only [sectionPseudodifferentialKernel_eq_sectionSchwartzKernel,
    sectionPseudodifferentialCLM_add hP hQ hPQ, ContinuousLinearMap.sectionSchwartzKernel_add]

/-- The Schwartz kernel of the zero operator is zero. -/
@[simp]
theorem sectionPseudodifferentialKernel_zero
    (h : (0 : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) ∈
      sectionClassicalPseudodifferentialOperators m := zero_mem _) :
    sectionPseudodifferentialKernel h = 0 := by
  rw [sectionPseudodifferentialKernel_eq_sectionSchwartzKernel, sectionPseudodifferentialCLM_zero,
    ContinuousLinearMap.sectionSchwartzKernel_zero]

/-- The Schwartz kernel is homogeneous in the operator, for real scalars, at any orders. -/
theorem sectionPseudodifferentialKernel_ofReal_smul (c : ℝ) {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hcP : (c : ℂ) • P ∈ sectionClassicalPseudodifferentialOperators m') :
    sectionPseudodifferentialKernel hcP = c • sectionPseudodifferentialKernel hP := by
  simp only [sectionPseudodifferentialKernel_eq_sectionSchwartzKernel,
    sectionPseudodifferentialCLM_ofReal_smul c hP hcP,
    ContinuousLinearMap.sectionSchwartzKernel_smul]

/-! ### The diagonal -/

/-- **The kernel off the diagonal.** Every pair `(x, y)` with `x ≠ y` has a neighbourhood `U` on
which the Schwartz kernel of `P` is the kernel of an operator `Q` of order `-∞`: `K_P Φ = K_Q Φ`
for every test `Φ` supported in `U`. -/
theorem exists_sectionPseudodifferentialKernel_eq_of_ne
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {x y : M} (hxy : x ≠ y) :
    ∃ U ∈ 𝓝 (x, y), ∃ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (hQ : Q ∈ sectionSmoothingPseudodifferentialOperators),
      ∀ Φ : BundleTest (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n))
          (ProjectiveTensor ℝ (W →L[ℝ] ℝ) V)
          (ExternalTensor ℝ (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) E),
        closure {p | Φ p ≠ 0} ⊆ U → sectionPseudodifferentialKernel hP Φ =
          sectionPseudodifferentialKernel
            (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hQ m) Φ := by
  obtain ⟨f₁, g₁, hfg, U, hU, hK⟩ :=
    (sectionPseudodifferentialCLM P hP).exists_sectionSchwartzKernel_eq_of_ne hxy
  -- By pseudolocality `Q = f₁ P g₁` has order `-∞`.
  have hQ : ContMDiffMap.ofReal f₁ • (P ∘ₗ (ContMDiffMap.ofReal g₁ • LinearMap.id)) ∈
      sectionSmoothingPseudodifferentialOperators :=
    smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators hP (by
      rwa [ContMDiffMap.tsupport_ofReal, ContMDiffMap.tsupport_ofReal])
  refine ⟨U, hU, _, hQ, fun Φ hΦ ↦ ?_⟩
  rw [sectionPseudodifferentialKernel_eq_sectionSchwartzKernel, hK Φ hΦ,
    sectionPseudodifferentialKernel_eq_sectionSchwartzKernel,
    sectionPseudodifferentialCLM_smul_comp_smul hP]

/-- **The kernel of a local operator is supported on the diagonal.** If `P` is local, as
differential operators are, so that `P s` vanishes near every point near which `s` vanishes, then
the Schwartz kernel of `P` vanishes on the tests supported off the diagonal of `M × M`. -/
theorem dsupport_sectionPseudodifferentialKernel_subset_diagonal
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hloc : ∀ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M), (∀ᶠ y in 𝓝 x, s y = 0) →
      P s x = 0) :
    dsupport (sectionPseudodifferentialKernel hP) ⊆ diagonal M :=
  (sectionPseudodifferentialCLM P hP).dsupport_sectionSchwartzKernel_subset_diagonal
    fun s x hs ↦ by
      rw [sectionPseudodifferentialCLM_apply]
      exact hloc _ x (hs.mono fun y hy ↦ by simpa using hy)

/-- **The kernel of the identity** is the delta section along the diagonal: on `φ ⊠ s` it is the
pairing `∫ φ (s)` of `φ` with the values of `s` on the diagonal. -/
theorem sectionPseudodifferentialKernel_id_externalTensor
    (h : (LinearMap.id : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators 0 :=
      id_mem_sectionClassicalPseudodifferentialOperators)
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E)
    (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    sectionPseudodifferentialKernel h (φ.externalTensor s) =
      BundleDistribution.ofSection _ V (⇑s) φ := by
  rw [sectionPseudodifferentialKernel_externalTensor, sectionPseudodifferentialCLM_id,
    ContinuousLinearMap.id_apply]

/-- The kernel of the identity is supported on the diagonal. -/
theorem dsupport_sectionPseudodifferentialKernel_id_subset_diagonal
    (h : (LinearMap.id : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators 0 :=
      id_mem_sectionClassicalPseudodifferentialOperators) :
    dsupport (sectionPseudodifferentialKernel h) ⊆ diagonal M :=
  dsupport_sectionPseudodifferentialKernel_subset_diagonal h fun _ _ hs ↦ hs.self_of_nhds

/-! ### Cutoffs and restriction to open sets -/

/-- **The kernel of a cut-off operator.** The Schwartz kernel of `f P g`, for smooth real functions
`f` and `g`, is the kernel of `P` multiplied by `(x, y) ↦ f x * g y`:
`K_{f P g}(x, y) = f(x) K_P(x, y) g(y)`. -/
theorem sectionPseudodifferentialKernel_smul_comp_smul
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : ContMDiffMap.ofReal f • (P ∘ₗ (ContMDiffMap.ofReal g • LinearMap.id)) ∈
      sectionClassicalPseudodifferentialOperators m') :
    sectionPseudodifferentialKernel hQ =
      sectionPseudodifferentialKernel hP ∘L smulLeftCLM (F := ProjectiveTensor ℝ (W →L[ℝ] ℝ) V)
        (V := ExternalTensor ℝ (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) E)
        (f.mulProd g) := by
  rw [sectionPseudodifferentialKernel_eq_sectionSchwartzKernel,
    sectionPseudodifferentialCLM_smul_comp_smul hP,
    ContinuousLinearMap.sectionSchwartzKernel_smulLeftCLM_comp_comp_smulLeftCLM,
    sectionPseudodifferentialKernel_eq_sectionSchwartzKernel]

omit [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)] in
/-- The compactly supported sections supported in a set `O` are the sections underlying the bundle
tests supported in `O`, and `P` acts on them as on bundle tests. -/
private theorem forall_sectionPseudodifferentialCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {O : Set M}
    {p : (x : M) → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → F x → Prop} :
    (∀ t : BundleTest 𝓘(ℝ, CoordinateSpace n) V E, closure {y | t y ≠ 0} ⊆ O →
      ∀ x, p x ((ofCompactlySupported _ V E).symm t).val (sectionPseudodifferentialCLM P hP t x)) ↔
      ∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, IsCompact s.tsupport → s.tsupport ⊆ O →
        ∀ x, p x s (P s x) := by
  refine ⟨fun h s hs hsO x ↦ ?_, fun h t ht x ↦ ?_⟩
  · -- The bundle test of `s` has `s` as its underlying section.
    have h' := h (ofCompactlySupported _ V E ⟨s, ContMDiffSection.mem_compactlySupported.2 hs⟩)
      (by simpa [ContMDiffSection.tsupport_def] using hsO) x
    rwa [sectionPseudodifferentialCLM_apply, LinearEquiv.symm_apply_apply] at h'
  · rw [sectionPseudodifferentialCLM_apply]
    exact h _ (ContMDiffSection.mem_compactlySupported.1
      ((ofCompactlySupported _ V E).symm t).property) (by rwa [ContMDiffSection.tsupport_def]) x

/-- **The kernel vanishes on `O₁ × O₂` exactly when the restriction of the operator does.** For
open sets `O₁` and `O₂` of `M`, the support of the Schwartz kernel of `P` misses `O₁ × O₂` exactly
when `P s` vanishes on `O₁` for every compactly supported section `s` supported in `O₂`. -/
theorem disjoint_prod_dsupport_sectionPseudodifferentialKernel_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {O₁ O₂ : Set M} (hO₁ : IsOpen O₁)
    (hO₂ : IsOpen O₂) :
    Disjoint (O₁ ×ˢ O₂) (dsupport (sectionPseudodifferentialKernel hP)) ↔
      ∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, IsCompact s.tsupport → s.tsupport ⊆ O₂ →
        ∀ x ∈ O₁, P s x = 0 := by
  rw [sectionPseudodifferentialKernel_eq_sectionSchwartzKernel,
    ContinuousLinearMap.disjoint_prod_dsupport_sectionSchwartzKernel_iff _ hO₁ hO₂]
  exact forall_sectionPseudodifferentialCLM_iff hP (p := fun x _ v ↦ x ∈ O₁ → v = 0)

/-- **The restriction of the kernel to `O₁ × O₂` is determined by the restriction of the
operator, and conversely.** For open sets `O₁` and `O₂` of `M`, the Schwartz kernels of `P` and
`Q`, taken at any orders, agree on the tests supported in `O₁ × O₂` exactly when `P s` and `Q s`
agree on `O₁` for every compactly supported section `s` supported in `O₂`. -/
theorem forall_sectionPseudodifferentialKernel_eq_iff {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m') {O₁ O₂ : Set M} (hO₁ : IsOpen O₁)
    (hO₂ : IsOpen O₂) :
    (∀ Φ : BundleTest (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n))
        (ProjectiveTensor ℝ (W →L[ℝ] ℝ) V)
        (ExternalTensor ℝ (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) E),
        closure {p | Φ p ≠ 0} ⊆ O₁ ×ˢ O₂ →
          sectionPseudodifferentialKernel hP Φ = sectionPseudodifferentialKernel hQ Φ) ↔
      ∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, IsCompact s.tsupport → s.tsupport ⊆ O₂ →
        ∀ x ∈ O₁, P s x = Q s x := by
  rw [sectionPseudodifferentialKernel_eq_sectionSchwartzKernel,
    sectionPseudodifferentialKernel_eq_sectionSchwartzKernel,
    ContinuousLinearMap.forall_sectionSchwartzKernel_eq_iff _ _ hO₁ hO₂]
  refine Iff.trans (forall_congr' fun t ↦ forall_congr' fun _ ↦ forall_congr' fun x ↦ ?_)
    (forall_sectionPseudodifferentialCLM_iff hP (p := fun x s v ↦ x ∈ O₁ → v = Q s x))
  rw [sectionPseudodifferentialCLM_apply hQ]

/-! ### Proper support -/

/-- **The kernel of a pseudodifferential operator has proper support over the second factor.**
The support of the Schwartz kernel of `P` meets each `M × L`, for `L ⊆ M` compact, in a compact
set. -/
theorem isCompact_dsupport_sectionPseudodifferentialKernel_inter_univ_prod
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {L : Set M} (hL : IsCompact L) :
    IsCompact (dsupport (sectionPseudodifferentialKernel hP) ∩ univ ×ˢ L) := by
  have hP' := isSectionProperlySupported_iff.1
    (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1
  refine ContinuousLinearMap.isCompact_dsupport_sectionSchwartzKernel_inter_univ_prod _
    (fun L hL ↦ ?_) hL
  obtain ⟨L', hL', hPL', -⟩ := hP' L hL
  refine ⟨L', hL', fun t ht ↦ ?_⟩
  -- The coercion of a bundle test `t` to a section elaborates to
  -- `((ofCompactlySupported _ V E).symm t).val`, so `ht` is a support bound for that section.
  have := hPL' ((ofCompactlySupported _ V E).symm t).val (by rwa [ContMDiffSection.tsupport_def])
  simpa [ContMDiffSection.tsupport_def] using this

/-- **The kernel of a pseudodifferential operator has proper support over the first factor.** The
support of the Schwartz kernel of `P` meets each `K × M`, for `K ⊆ M` compact, in a compact set. -/
theorem isCompact_dsupport_sectionPseudodifferentialKernel_inter_prod_univ
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {K : Set M} (hK : IsCompact K) :
    IsCompact (dsupport (sectionPseudodifferentialKernel hP) ∩ K ×ˢ univ) := by
  have hP' := isSectionProperlySupported_iff.1
    (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1
  refine ContinuousLinearMap.isCompact_dsupport_sectionSchwartzKernel_inter_prod_univ _
    (fun K hK ↦ ?_) hK
  obtain ⟨K', hK', -, hPK'⟩ := hP' K hK
  refine ⟨K', hK', fun t ht x hx ↦ ?_⟩
  rw [sectionPseudodifferentialCLM_apply]
  -- `t y` elaborates to `((ofCompactlySupported _ V E).symm t).val y`, the section in `hPK'`.
  exact hPK' _ ht x hx

/-! ### The kernel as a distributional section -/

/-- The **Schwartz kernel** of a classical pseudodifferential operator `P : Γ(E) → Γ(F)` as a
distributional section of `F ⊠ Hom(E, |Λ|)` over `M × M`, the kernel with coefficients in
`F ⊠ (E* ⊗ |Λ|)` of Hörmander, §6.3: it takes the value `∫ φ (P s)` on the product `φ ⊗ s` of a
dual-density test `φ` of `F` and a test `s` of `E`
(`TauCeti.BundleTest.sectionPseudodifferentialKernelDistribution_dualDensityProd`). It is the kernel
`TauCeti.BundleTest.sectionPseudodifferentialKernel`, read on the isomorphic tests of the
`F ⊠ Hom(E, |Λ|)`-dual densities. -/
def sectionPseudodifferentialKernelDistribution
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    BundleDistribution (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) (M × M)
      (ProjectiveTensor ℝ W (V →L[ℝ] ℝ)) (DensityBundle.KernelCoeff 𝓘(ℝ, CoordinateSpace n) F E) :=
  (sectionPseudodifferentialCLM P hP).sectionSchwartzKernelDistribution

/-- The kernel of `P` as a distributional section is the kernel of its action on bundle tests, so
the API of `ContinuousLinearMap.sectionSchwartzKernelDistribution` applies to it. -/
theorem sectionPseudodifferentialKernelDistribution_eq_sectionSchwartzKernelDistribution
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    sectionPseudodifferentialKernelDistribution hP =
      (sectionPseudodifferentialCLM P hP).sectionSchwartzKernelDistribution :=
  (rfl)

/-- The kernel of `P` as a distributional section is its Schwartz kernel on the tests of
`Hom(F, |Λ|) ⊠ E`, read through `TauCeti.BundleTest.dualDensityExternalTensorEquiv`. -/
theorem sectionPseudodifferentialKernelDistribution_apply
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (Φ : DualDensityTest (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) (M × M)
      (ProjectiveTensor ℝ W (V →L[ℝ] ℝ))
      (DensityBundle.KernelCoeff 𝓘(ℝ, CoordinateSpace n) F E)) :
    sectionPseudodifferentialKernelDistribution hP Φ = sectionPseudodifferentialKernel hP
      ((dualDensityExternalTensorEquiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) W F V
        E).symm Φ) :=
  ContinuousLinearMap.sectionSchwartzKernelDistribution_apply _ Φ

/-- The defining property of the kernel of `P` as a distributional section: on the product `φ ⊗ s`
it is the distributional section `P s` evaluated on `φ`. -/
@[simp]
theorem sectionPseudodifferentialKernelDistribution_dualDensityProd
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F)
    (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    sectionPseudodifferentialKernelDistribution hP (φ.dualDensityProd s) =
      BundleDistribution.ofSection _ W (⇑(sectionPseudodifferentialCLM P hP s)) φ :=
  ContinuousLinearMap.sectionSchwartzKernelDistribution_dualDensityProd _ φ s

/-- A distributional section of `F ⊠ Hom(E, |Λ|)` is the kernel of `P` exactly when it takes the
value `∫ φ (P s)` on every product `φ ⊗ s`. -/
theorem eq_sectionPseudodifferentialKernelDistribution_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {K : BundleDistribution (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) (M × M)
      (ProjectiveTensor ℝ W (V →L[ℝ] ℝ))
      (DensityBundle.KernelCoeff 𝓘(ℝ, CoordinateSpace n) F E)} :
    K = sectionPseudodifferentialKernelDistribution hP ↔ ∀ φ s, K (φ.dualDensityProd s) =
      BundleDistribution.ofSection _ W (⇑(sectionPseudodifferentialCLM P hP s)) φ :=
  ContinuousLinearMap.eq_sectionSchwartzKernelDistribution_iff

/-- The kernel of `P` as a distributional section does not depend on the order `m` at which `P`
is taken. -/
theorem sectionPseudodifferentialKernelDistribution_congr {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m') (h : P = Q) :
    sectionPseudodifferentialKernelDistribution hP =
      sectionPseudodifferentialKernelDistribution hQ := by
  subst h
  rw [sectionPseudodifferentialKernelDistribution_eq_sectionSchwartzKernelDistribution,
    sectionPseudodifferentialKernelDistribution_eq_sectionSchwartzKernelDistribution]
  congr 1
  ext
  simp

/-- The kernel of `P` as a distributional section is additive in the operator, at any orders. -/
theorem sectionPseudodifferentialKernelDistribution_add {m' m'' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hPQ : P + Q ∈ sectionClassicalPseudodifferentialOperators m'') :
    sectionPseudodifferentialKernelDistribution hPQ =
      sectionPseudodifferentialKernelDistribution hP +
        sectionPseudodifferentialKernelDistribution hQ := by
  simp only [sectionPseudodifferentialKernelDistribution_eq_sectionSchwartzKernelDistribution,
    sectionPseudodifferentialCLM_add hP hQ hPQ,
    ContinuousLinearMap.sectionSchwartzKernelDistribution_add]

/-- The kernel of the zero operator as a distributional section is zero. -/
@[simp]
theorem sectionPseudodifferentialKernelDistribution_zero
    (h : (0 : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) ∈
      sectionClassicalPseudodifferentialOperators m := zero_mem _) :
    sectionPseudodifferentialKernelDistribution h = 0 := by
  rw [sectionPseudodifferentialKernelDistribution_eq_sectionSchwartzKernelDistribution,
    sectionPseudodifferentialCLM_zero, ContinuousLinearMap.sectionSchwartzKernelDistribution_zero]

/-- The kernel of `P` as a distributional section is homogeneous in the operator, for real
scalars, at any orders. -/
theorem sectionPseudodifferentialKernelDistribution_ofReal_smul (c : ℝ) {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hcP : (c : ℂ) • P ∈ sectionClassicalPseudodifferentialOperators m') :
    sectionPseudodifferentialKernelDistribution hcP =
      c • sectionPseudodifferentialKernelDistribution hP := by
  simp only [sectionPseudodifferentialKernelDistribution_eq_sectionSchwartzKernelDistribution,
    sectionPseudodifferentialCLM_ofReal_smul c hP hcP,
    ContinuousLinearMap.sectionSchwartzKernelDistribution_smul]

/-- The kernel of `P` as a distributional section has the support of its Schwartz kernel on the
tests of `Hom(F, |Λ|) ⊠ E`. So it is supported on the diagonal when `P` is local
(`TauCeti.BundleTest.dsupport_sectionPseudodifferentialKernel_subset_diagonal`) and has proper
support (`TauCeti.BundleTest.isCompact_dsupport_sectionPseudodifferentialKernel_inter_univ_prod`,
`TauCeti.BundleTest.isCompact_dsupport_sectionPseudodifferentialKernel_inter_prod_univ`). -/
@[simp]
theorem dsupport_sectionPseudodifferentialKernelDistribution
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    dsupport (sectionPseudodifferentialKernelDistribution hP) =
      dsupport (sectionPseudodifferentialKernel hP) :=
  ContinuousLinearMap.dsupport_sectionSchwartzKernelDistribution _

/-- **The kernel off the diagonal**, as a distributional section. Each pair `(x, y)` with `x ≠ y`
has a neighbourhood `U` on which the kernel of `P` is the kernel of an operator `Q` of order `-∞`:
`K_P Φ = K_Q Φ` for every test `Φ` of the `F ⊠ Hom(E, |Λ|)`-dual densities supported in `U`. -/
theorem exists_sectionPseudodifferentialKernelDistribution_eq_of_ne
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {x y : M} (hxy : x ≠ y) :
    ∃ U ∈ 𝓝 (x, y), ∃ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (hQ : Q ∈ sectionSmoothingPseudodifferentialOperators),
      ∀ Φ : DualDensityTest (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) (M × M)
          (ProjectiveTensor ℝ W (V →L[ℝ] ℝ))
          (DensityBundle.KernelCoeff 𝓘(ℝ, CoordinateSpace n) F E),
        closure {p | Φ p ≠ 0} ⊆ U → sectionPseudodifferentialKernelDistribution hP Φ =
          sectionPseudodifferentialKernelDistribution
            (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hQ m) Φ := by
  obtain ⟨U, hU, Q, hQ, hK⟩ := exists_sectionPseudodifferentialKernel_eq_of_ne hP hxy
  refine ⟨U, hU, Q, hQ, fun Φ hΦ ↦ ?_⟩
  rw [sectionPseudodifferentialKernelDistribution_apply,
    sectionPseudodifferentialKernelDistribution_apply]
  exact hK _ (by rwa [tsupport_dualDensityExternalTensorEquiv_symm])

end TauCeti.BundleTest
