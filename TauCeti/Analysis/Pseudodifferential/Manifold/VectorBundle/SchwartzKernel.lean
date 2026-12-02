/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Distribution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Smoothing
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Support
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.DoubleDual

/-!
# The Schwartz kernel of a pseudodifferential operator between vector bundles

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, let `E`, `F` be smooth complex vector bundles
over `M` with finite-dimensional model fibres `V` and `W`, and let `P : Γ(E) → Γ(F)` be a
classical pseudodifferential operator of order `m`
(`TauCeti.sectionClassicalPseudodifferentialOperators`). It acts continuously on the bundle tests
(`TauCeti.BundleTest.sectionPseudodifferentialCLM`), and each output `P s` is a distributional
section of `F` (`TauCeti.BundleDistribution.ofSection`), a functional on the tests `φ` of the
`F`-dual densities `Hom(F, |Λ|)`. By the Schwartz kernel theorem with coefficients in vector
bundles, `P` has a distribution kernel that needs no choice of measure: the continuous linear map
`K_P` on the bundle tests of the external tensor product `Hom(F, |Λ|) ⊠ E` over `M × M`
(`TauCeti.BundleTest.sectionPseudodifferentialKernel`), such that

`K_P (φ ⊠ s) = ∫ φ (P s)`

for every dual-density test `φ` of `F` and every bundle test `s` of `E`, the integral of the
compactly supported density `x ↦ φ x (P s x)`
(`TauCeti.BundleTest.sectionPseudodifferentialKernel_externalTensor`,
`TauCeti.BundleTest.sectionPseudodifferentialKernel_externalTensor_eq_integralDensity`). These
values determine `K_P` (`TauCeti.BundleTest.eq_sectionPseudodifferentialKernel_iff`), and `K_P` is
real-linear in `P`. Formally `P s (x) = ∫ K_P(x, y) s(y)`. Through `|Λ_{M×M}| ≅ |Λ_M| ⊠ |Λ_M|`
this corresponds to the kernel with coefficients in `F ⊠ (E* ⊗ |Λ|)` of Hörmander, §6.3; that
correspondence is not formalized here.

The kernel is singular only along the diagonal, in the following sense.

* **Off the diagonal.** Each pair `(x, y)` with `x ≠ y` has a neighbourhood `U` on which `K_P`
  is the kernel of an operator of order `-∞`: there is `Q` of order `-∞` with `K_P Φ = K_Q Φ` for
  every test `Φ` supported in `U`
  (`TauCeti.BundleTest.exists_sectionPseudodifferentialKernel_eq_of_ne`). Choose smooth cutoffs
  `f`, `g` equal to `1` near `x` and `y`, and `f₁`, `g₁` equal to `1` on their supports, with
  `f₁` and `g₁` supported in disjoint sets. Then `Q = f₁ P g₁` has order `-∞` by pseudolocality
  (`TauCeti.smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators`), and `f P g = f Q g`,
  so `K_P` and `K_Q` agree on the tests `(f ⊗ g) Φ`
  (`TauCeti.BundleTest.sectionPseudodifferentialKernel_comp_smulLeftCLM_mulProd`); every test
  supported where `f ⊗ g = 1` is of this form. On a compact manifold of positive dimension, with
  a measure of smooth nonvanishing chart densities, the operators of order `-∞` are the integral
  operators with smooth kernels
  (`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_iff_exists_forall_apply_eq_integral`).
* **Local operators.** For a local operator `P`, such as a differential operator or the
  identity, the operator `f₁ P g₁` is zero, so `K_P` is supported on the diagonal
  (`TauCeti.BundleTest.dsupport_sectionPseudodifferentialKernel_subset_diagonal`). The kernel of
  the identity is the delta section along the diagonal, `K (φ ⊠ s) = ∫ φ (s)`
  (`TauCeti.BundleTest.sectionPseudodifferentialKernel_id_externalTensor`,
  `TauCeti.BundleTest.dsupport_sectionPseudodifferentialKernel_id_subset_diagonal`).

This is the bundle form of `TauCeti.BundleTest.pseudodifferentialKernel` for operators on scalar
functions, which is taken relative to a measure.

## Main declarations

* `TauCeti.BundleTest.sectionPseudodifferentialKernel`: the Schwartz kernel of `P`.
* `TauCeti.BundleTest.sectionPseudodifferentialKernel_externalTensor`,
  `TauCeti.BundleTest.sectionPseudodifferentialKernel_externalTensor_eq_integralDensity`,
  `TauCeti.BundleTest.eq_sectionPseudodifferentialKernel_iff`: its values on external tensor
  products, which determine it; it is additive and real-homogeneous in the operator
  (`TauCeti.BundleTest.sectionPseudodifferentialKernel_add`,
  `TauCeti.BundleTest.sectionPseudodifferentialKernel_zero`,
  `TauCeti.BundleTest.sectionPseudodifferentialKernel_ofReal_smul`).
* `TauCeti.BundleTest.sectionPseudodifferentialKernel_comp_smulLeftCLM_mulProd`: the kernel near
  a product of cutoffs depends only on the operator cut off around them.
* `TauCeti.BundleTest.exists_sectionPseudodifferentialKernel_eq_of_ne`: off the diagonal, the
  kernel is the kernel of an operator of order `-∞`.
* `TauCeti.BundleTest.dsupport_sectionPseudodifferentialKernel_subset_diagonal`: the kernel of a
  local operator is supported on the diagonal.
* `TauCeti.BundleTest.sectionPseudodifferentialKernel_id_externalTensor`: the kernel of the
  identity.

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

/-- The pairing `(φ, s) ↦ ∫ φ (P s)` of the dual-density tests of `F` with the bundle tests of
`E`, as a bilinear map. -/
private def sectionPseudodifferentialPairing
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F →ₗ[ℝ]
      BundleTest 𝓘(ℝ, CoordinateSpace n) V E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun φ s ↦ BundleDistribution.ofSection _ W (⇑(sectionPseudodifferentialCLM P hP s)) φ)
    (fun _ _ _ ↦ map_add _ _ _) (fun _ _ _ ↦ map_smul _ _ _)
    (fun φ s s' ↦ by
      rw [map_add, BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm _ φ,
        BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm
          (sectionPseudodifferentialCLM P hP s) φ,
        BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm
          (sectionPseudodifferentialCLM P hP s') φ,
        map_add, map_add])
    (fun a φ s ↦ by
      rw [map_smul, BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm _ φ,
        BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm
          (sectionPseudodifferentialCLM P hP s) φ,
        map_smul, map_smul])

/-- The pairing `∫ φ (P s)` has a kernel. -/
private theorem existsUnique_sectionPseudodifferentialKernel
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃! K : BundleTest (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n))
        (ProjectiveTensor ℝ (W →L[ℝ] ℝ) V)
        (ExternalTensor ℝ (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) E) →L[ℝ]
          ℝ,
      ∀ φ s, K (φ.externalTensor s) = sectionPseudodifferentialPairing hP φ s :=
  LinearMap.existsUnique_schwartzKernel_externalTensor_of_continuous _
    (fun _ ↦ map_continuous (BundleDistribution.ofSection _ W _))
    (fun φ ↦ (continuous_ofSection_apply φ).comp (sectionPseudodifferentialCLM P hP).continuous)

/-- The **Schwartz kernel** of a classical pseudodifferential operator `P : Γ(E) → Γ(F)` between
vector bundles: the continuous linear map on the bundle tests of `Hom(F, |Λ|) ⊠ E` over `M × M`
taking the value `∫ φ (P s)` on `φ ⊠ s`
(`TauCeti.BundleTest.sectionPseudodifferentialKernel_externalTensor`). Formally
`P s (x) = ∫ K_P(x, y) s(y)`. -/
def sectionPseudodifferentialKernel (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    BundleTest (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n))
      (ProjectiveTensor ℝ (W →L[ℝ] ℝ) V)
      (ExternalTensor ℝ (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) E) →L[ℝ]
        ℝ :=
  (existsUnique_sectionPseudodifferentialKernel hP).exists.choose

/-- The defining property of the Schwartz kernel of `P`: on `φ ⊠ s` it is the distributional
section `P s` evaluated on `φ`. -/
@[simp]
theorem sectionPseudodifferentialKernel_externalTensor
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F)
    (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    sectionPseudodifferentialKernel hP (φ.externalTensor s) =
      BundleDistribution.ofSection _ W (⇑(sectionPseudodifferentialCLM P hP s)) φ :=
  (existsUnique_sectionPseudodifferentialKernel hP).exists.choose_spec φ s

/-- The Schwartz kernel of `P` on `φ ⊠ s` is the integral of the density `x ↦ φ x (P s x)`. -/
theorem sectionPseudodifferentialKernel_externalTensor_eq_integralDensity
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F)
    (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    sectionPseudodifferentialKernel hP (φ.externalTensor s) =
      integralDensity fun x ↦ φ x (sectionPseudodifferentialCLM P hP s x) := by
  rw [sectionPseudodifferentialKernel_externalTensor, BundleDistribution.ofSection_apply
    ((sectionPseudodifferentialCLM P hP s).contMDiff.continuous.locallyIntegrableSection _)]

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
  ⟨by rintro rfl; exact sectionPseudodifferentialKernel_externalTensor hP, fun h ↦
    ext_externalTensor fun φ s ↦
      (h φ s).trans (sectionPseudodifferentialKernel_externalTensor hP φ s).symm⟩

/-- The Schwartz kernel is additive in the operator. -/
theorem sectionPseudodifferentialKernel_add
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : P + Q ∈ sectionClassicalPseudodifferentialOperators m := add_mem hP hQ) :
    sectionPseudodifferentialKernel hPQ =
      sectionPseudodifferentialKernel hP + sectionPseudodifferentialKernel hQ :=
  ((eq_sectionPseudodifferentialKernel_iff hPQ).2 fun φ s ↦ by
    rw [_root_.add_apply, sectionPseudodifferentialKernel_externalTensor,
      sectionPseudodifferentialKernel_externalTensor, sectionPseudodifferentialCLM_add hP hQ hPQ,
      _root_.add_apply,
      BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm (_ + _) φ,
      BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm
        (sectionPseudodifferentialCLM P hP s) φ,
      BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm
        (sectionPseudodifferentialCLM Q hQ s) φ,
      map_add, map_add]).symm

/-- The Schwartz kernel of the zero operator is zero. -/
@[simp]
theorem sectionPseudodifferentialKernel_zero
    (h : (0 : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) ∈
      sectionClassicalPseudodifferentialOperators m := zero_mem _) :
    sectionPseudodifferentialKernel h = 0 :=
  ((eq_sectionPseudodifferentialKernel_iff h).2 fun φ s ↦ by
    have h0 : sectionPseudodifferentialCLM 0 h s = 0 := BundleTest.ext fun x ↦ by simp
    rw [h0, BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm 0 φ, map_zero,
    map_zero,
      _root_.zero_apply]).symm

/-- The Schwartz kernel is homogeneous in the operator, for real scalars. -/
theorem sectionPseudodifferentialKernel_ofReal_smul (c : ℝ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hcP : (c : ℂ) • P ∈ sectionClassicalPseudodifferentialOperators m :=
      Submodule.smul_mem _ _ hP) :
    sectionPseudodifferentialKernel hcP = c • sectionPseudodifferentialKernel hP :=
  ((eq_sectionPseudodifferentialKernel_iff hcP).2 fun φ s ↦ by
    have hc : sectionPseudodifferentialCLM ((c : ℂ) • P) hcP s =
        c • sectionPseudodifferentialCLM P hP s :=
      BundleTest.ext fun x ↦ by
        rw [BundleTest.smul_apply, sectionPseudodifferentialCLM_apply,
          sectionPseudodifferentialCLM_apply, LinearMap.smul_apply]
        -- Constant complex scalars act on sections pointwise.
        exact (RCLike.real_smul_eq_coe_smul (K := ℂ) c _).symm
    rw [_root_.smul_apply, sectionPseudodifferentialKernel_externalTensor, hc,
      BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm (c • _) φ,
      BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm
        (sectionPseudodifferentialCLM P hP s) φ,
      map_smul, map_smul]).symm

/-! ### Localization and the diagonal -/

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℂ V] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)] in
/-- Multiplying by `g₁` does not change a test supported where `g₁ = 1`. -/
private theorem ofReal_smul_val_smulLeftCLM {g g₁ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    (hgg₁ : ∀ z ∈ tsupport g, g₁ z = 1) (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    ContMDiffMap.ofReal g₁ • ((ofCompactlySupported _ V E).symm (smulLeftCLM g s)).val =
      ((ofCompactlySupported _ V E).symm (smulLeftCLM g s)).val :=
  ContMDiffSection.ext fun z ↦ by
    rw [smul_apply_of_normedAlgebra, ContMDiffMap.ofReal_apply]
    by_cases hz : g z = 0
    · simp [smulLeftCLM_apply, hz]
    · simp [hgg₁ z (subset_tsupport _ hz)]

/-- **Localizing the kernel.** If `f₁ = 1` on the support of `f` and `g₁ = 1` on the support of
`g`, then `f P g = f Q g` for the cut-off operator `Q = f₁ P g₁`, so the kernels of `P` and `Q`
agree on the tests `(f ⊗ g) Φ`. -/
theorem sectionPseudodifferentialKernel_comp_smulLeftCLM_mulProd
    {f f₁ g g₁ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : ContMDiffMap.ofReal f₁ • (P ∘ₗ (ContMDiffMap.ofReal g₁ • LinearMap.id)) ∈
      sectionClassicalPseudodifferentialOperators m :=
      smul_mem_sectionClassicalPseudodifferentialOperators
        (comp_smul_mem_sectionClassicalPseudodifferentialOperators hP _) _)
    (hff₁ : ∀ z ∈ tsupport f, f₁ z = 1) (hgg₁ : ∀ z ∈ tsupport g, g₁ z = 1) :
    sectionPseudodifferentialKernel hP ∘L smulLeftCLM (F := ProjectiveTensor ℝ (W →L[ℝ] ℝ) V)
        (V := ExternalTensor ℝ (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) E)
        (f.mulProd g) =
      sectionPseudodifferentialKernel hQ ∘L smulLeftCLM (F := ProjectiveTensor ℝ (W →L[ℝ] ℝ) V)
        (V := ExternalTensor ℝ (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) E)
        (f.mulProd g) := by
  refine ext_externalTensor fun φ s ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, smulLeftCLM_mulProd_externalTensor,
    sectionPseudodifferentialKernel_externalTensor_eq_integralDensity]
  congr 1
  funext z
  rw [sectionPseudodifferentialCLM_apply, sectionPseudodifferentialCLM_apply, smulLeftCLM_apply]
  by_cases hz : f z = 0
  · simp [hz]
  · simp [ofReal_smul_val_smulLeftCLM hgg₁, hff₁ z (subset_tsupport _ hz)]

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
  obtain ⟨O₁, O₂, hO₁, hO₂, hxO₁, hyO₂, hO⟩ := t2_separation hxy
  obtain ⟨f, f₁, hf, hff₁, hf₁⟩ := isCompact_singleton.exists_nested_contMDiffMap_cutoffs
    𝓘(ℝ, CoordinateSpace n) hO₁ (singleton_subset_iff.2 hxO₁)
  obtain ⟨g, g₁, hg, hgg₁, hg₁⟩ := isCompact_singleton.exists_nested_contMDiffMap_cutoffs
    𝓘(ℝ, CoordinateSpace n) hO₂ (singleton_subset_iff.2 hyO₂)
  rw [nhdsSet_singleton] at hf hg
  -- By pseudolocality `Q = f₁ P g₁` has order `-∞`.
  have hQS : ContMDiffMap.ofReal f₁ • (P ∘ₗ (ContMDiffMap.ofReal g₁ • LinearMap.id)) ∈
      sectionSmoothingPseudodifferentialOperators :=
    smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators hP (by
      rw [ContMDiffMap.tsupport_ofReal, ContMDiffMap.tsupport_ofReal]
      exact hO.mono hf₁ hg₁)
  have hPQ := sectionPseudodifferentialKernel_comp_smulLeftCLM_mulProd hP
    (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hQS m) hff₁ hgg₁
  refine ⟨{p | f p.1 = 1 ∧ g p.2 = 1}, prod_mem_nhds hf hg, _, hQS, fun Φ hΦ ↦ ?_⟩
  -- On tests supported where `f ⊗ g = 1`, multiplication by `f ⊗ g` is the identity.
  have hΦ' : smulLeftCLM (f.mulProd g) Φ = Φ := BundleTest.ext fun p ↦ by
    by_cases hp : Φ p = 0
    · simp [hp]
    · obtain ⟨h₁, h₂⟩ := hΦ (subset_closure hp)
      simp [h₁, h₂]
  rw [← hΦ', ← ContinuousLinearMap.comp_apply, hPQ, ContinuousLinearMap.comp_apply]

/-- **The kernel of a local operator is supported on the diagonal.** If `P` is local, as
differential operators are, so that `P s` vanishes near every point near which `s` vanishes, then
the Schwartz kernel of `P` vanishes on the tests supported off the diagonal of `M × M`. -/
theorem dsupport_sectionPseudodifferentialKernel_subset_diagonal
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hloc : ∀ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M), (∀ᶠ y in 𝓝 x, s y = 0) →
      P s x = 0) :
    dsupport (sectionPseudodifferentialKernel hP) ⊆ diagonal M := by
  rintro ⟨x, y⟩ hp
  by_contra hxy
  rw [mem_diagonal_iff] at hxy
  obtain ⟨O₁, O₂, hO₁, hO₂, hxO₁, hyO₂, hO⟩ := t2_separation hxy
  obtain ⟨f, f₁, hf, hff₁, hf₁⟩ := isCompact_singleton.exists_nested_contMDiffMap_cutoffs
    𝓘(ℝ, CoordinateSpace n) hO₁ (singleton_subset_iff.2 hxO₁)
  obtain ⟨g, g₁, hg, hgg₁, hg₁⟩ := isCompact_singleton.exists_nested_contMDiffMap_cutoffs
    𝓘(ℝ, CoordinateSpace n) hO₂ (singleton_subset_iff.2 hyO₂)
  rw [nhdsSet_singleton] at hf hg
  -- The cut-off operator `f₁ P g₁` is zero, since `f₁` and `g₁` have disjoint supports.
  have hQ0 : ContMDiffMap.ofReal f₁ • (P ∘ₗ (ContMDiffMap.ofReal g₁ • LinearMap.id)) = 0 := by
    refine LinearMap.ext fun s ↦ ContMDiffSection.ext fun z ↦ ?_
    rw [LinearMap.smul_apply, smul_apply_of_normedAlgebra, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply, ContMDiffSection.coe_zero,
      Pi.zero_apply, ContMDiffMap.ofReal_apply]
    by_cases hz : z ∈ tsupport f₁
    · refine (congrArg _ (hloc _ z ?_)).trans (smul_zero _)
      have hzg : z ∉ tsupport g₁ := fun hzg ↦ hO.ne_of_mem (hf₁ hz) (hg₁ hzg) rfl
      filter_upwards [(_root_.isClosed_tsupport _).isOpen_compl.mem_nhds hzg] with w hw
      simp [image_eq_zero_of_notMem_tsupport hw]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hPQ := sectionPseudodifferentialKernel_comp_smulLeftCLM_mulProd hP
    (hQ0 ▸ zero_mem _ : ContMDiffMap.ofReal f₁ • (P ∘ₗ (ContMDiffMap.ofReal g₁ • LinearMap.id)) ∈
      sectionClassicalPseudodifferentialOperators m) hff₁ hgg₁
  refine notMem_dsupport_iff.2 ⟨interior {q : M × M | f q.1 = 1 ∧ g q.2 = 1}, isOpen_interior,
    mem_interior_iff_mem_nhds.2 (prod_mem_nhds hf hg), isVanishingOn_iff.2 fun Φ hΦ ↦ ?_⟩ hp
  have hΦ' : smulLeftCLM (f.mulProd g) Φ = Φ := BundleTest.ext fun q ↦ by
    by_cases hq : Φ q = 0
    · simp [hq]
    · obtain ⟨h₁, h₂⟩ := interior_subset (hΦ (subset_closure hq))
      simp [h₁, h₂]
  rw [← hΦ', ← ContinuousLinearMap.comp_apply, hPQ, ContinuousLinearMap.comp_apply]
  simp [hQ0]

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

end TauCeti.BundleTest
