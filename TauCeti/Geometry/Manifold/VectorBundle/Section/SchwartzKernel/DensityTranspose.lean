/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.DoubleDual.Line
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.Operator
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.Transpose
import TauCeti.Analysis.Normed.Module.TensorProduct.Map

/-!
# The Schwartz kernel of a density transpose

Let `M` and `N` be boundaryless Hausdorff `σ`-compact smooth manifolds with finite-dimensional
models, with density lines `|Λ|_M` and `|Λ|_N`, and let `V → M` and `W → N` be finite-rank smooth
real vector bundles. A continuous linear map `A : Γ_c(W) → Γ_c(V)` between bundle tests has a
Schwartz kernel `K_A` on the tests of `Hom(V, |Λ|_M) ⊠ W` over `M × N`, with
`K_A (φ ⊠ t) = ∫ φ (A t)` (`ContinuousLinearMap.sectionSchwartzKernel`). A **density transpose**
of `A` is a continuous linear map `B : Γ_c(Hom(V, |Λ|_M)) → Γ_c(Hom(W, |Λ|_N))` between the
dual-density tests with

`∫ φ (A t) = ∫ (B φ) (t)`

for every dual-density test `φ` of `V` and every test `t` of `W`. It is the operator through which
`A` acts on distributional sections. Its kernel `K_B` lives on the tests of
`Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ Hom(V, |Λ|_M)` over `N × M`.

**Transposing an operator swaps the two variables of its kernel, with dual and density
coefficients** (`ContinuousLinearMap.sectionSchwartzKernel_apply_eq_transposeKernel`): read
through evaluation `W ≅ Hom(Hom(W, |Λ|_N), |Λ|_N)` on the first factor, `K_B` is the transposed
kernel `K_Aᵗ` on the tests of `W ⊠ Hom(V, |Λ|_M)` (`TauCeti.BundleTest.transposeKernel`), with
`K_Aᵗ (t ⊠ φ) = K_A (φ ⊠ t)`. Since the identification is an isomorphism, this determines each
kernel from the other. Indeed, on a product test
`ψ ⊠ φ`, with `ψ` a test of `Hom(Hom(W, |Λ|_N), |Λ|_N)` corresponding to the test `t` of `W`,
`K_B (ψ ⊠ φ) = ∫ ψ (B φ) = ∫ (B φ) (t) = ∫ φ (A t) = K_A (φ ⊠ t)`, and product tests determine
kernels.

The identification of kernel tests is the transport along the first factor of the external tensor
product: fibrewise linear equivalences `φ y : A y ≃ W y` that read as a constant map in the
preferred frames induce an isomorphism `φ ⊗ id` of the bundle tests of `A ⊠ X` and `W ⊠ X`
(`TauCeti.BundleTest.externalTensorCongrLeftCLE`), and a continuous linear map on the tests of
`A ⊠ X` is determined by its values on external tensor products
(`TauCeti.BundleTest.apply_eq_apply_externalTensorCongrLeftCLE`). For the inverse of evaluation
`TauCeti.bundleLineDoubleDualEquiv`, which reads as the inverse of
`NormedSpace.inclusionInDoubleDual` in frames, this is
`TauCeti.BundleTest.doubleDualExternalTensorEquiv`; on external tensor products it is
`TauCeti.DualDensityTest.doubleDualEquiv` on the first factor.

## Main declarations

* `TauCeti.ExternalTensor.congrLeft`: the fibrewise isomorphism `φ ⊗ id : A ⊠ X ≅ W ⊠ X`.
* `TauCeti.BundleTest.externalTensorCongrLeftCLE`: its action on bundle tests, with
  `TauCeti.BundleTest.externalTensorCongrLeftCLE_externalTensor` on external tensor products.
* `TauCeti.BundleTest.doubleDualExternalTensorEquiv`: the tests of
  `Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ X` and of `W ⊠ X` are isomorphic topological vector spaces.
* `ContinuousLinearMap.sectionSchwartzKernel_apply_eq_transposeKernel`: the kernel of a density
  transpose is the transposed kernel.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (the kernel of the transpose) and §6.3 (kernels of operators between
  sections of vector bundles, with values in densities).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff TensorProduct

namespace TauCeti

section Fibre

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {A W : N → Type*} [∀ y, AddCommGroup (A y)] [∀ y, Module ℝ (A y)]
  [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)]
  {X : M → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℝ (X x)] (φ : ∀ y, A y ≃ₗ[ℝ] W y)

variable (X) in
/-- The fibre over `p` of the isomorphism `φ ⊗ id : A ⊠ X ≅ W ⊠ X` of external tensor products
induced by fibrewise linear equivalences `φ y : A y ≃ W y`. -/
def ExternalTensor.congrLeft (p : N × M) :
    ExternalTensor ℝ A X p ≃ₗ[ℝ] ExternalTensor ℝ W X p :=
  TensorProduct.congr (φ p.1) (LinearEquiv.refl ℝ (X p.2))

/-- `φ ⊗ id` sends a pure tensor `a ⊗ v` to `φ a ⊗ v`. -/
@[simp]
theorem ExternalTensor.congrLeft_tmul {p : N × M} (a : A p.1) (v : X p.2) :
    ExternalTensor.congrLeft X φ p (a ⊗ₜ[ℝ] v : ExternalTensor ℝ A X p) =
      (φ p.1 a ⊗ₜ[ℝ] v : ExternalTensor ℝ W X p) :=
  (rfl)

/-- The inverse of `φ ⊗ id` sends a pure tensor `w ⊗ v` to `φ⁻¹ w ⊗ v`. -/
@[simp]
theorem ExternalTensor.congrLeft_symm_tmul {p : N × M} (w : W p.1) (v : X p.2) :
    (ExternalTensor.congrLeft X φ p).symm (w ⊗ₜ[ℝ] v : ExternalTensor ℝ W X p) =
      ((φ p.1).symm w ⊗ₜ[ℝ] v : ExternalTensor ℝ A X p) :=
  (rfl)

end Fibre

namespace BundleTest

section CongrLeft

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]
  {FA : Type*} [NormedAddCommGroup FA] [NormedSpace ℝ FA] [FiniteDimensional ℝ FA]
  {A : N → Type*} [∀ y, AddCommGroup (A y)] [∀ y, Module ℝ (A y)] [∀ y, TopologicalSpace (A y)]
  [TopologicalSpace (TotalSpace FA A)] [FiberBundle FA A] [VectorBundle ℝ FA A]
  [ContMDiffVectorBundle ∞ FA A J]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {X : M → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℝ (X x)] [∀ x, TopologicalSpace (X x)]
  [TopologicalSpace (TotalSpace G X)] [FiberBundle G X] [VectorBundle ℝ G X]
  [ContMDiffVectorBundle ∞ G X I]
  (φ : ∀ y, A y ≃ₗ[ℝ] W y) (C : FA ≃L[ℝ] F')
  (hφ : ∀ a y, y ∈ (trivializationAt FA A a).baseSet ∩ (trivializationAt F' W a).baseSet →
    ∀ u, (trivializationAt F' W a ⟨y, φ y u⟩).2 = C (trivializationAt FA A a ⟨y, u⟩).2)

local notation "PA" => ProjectiveTensor ℝ FA G
local notation "PW" => ProjectiveTensor ℝ F' G

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The preferred frames at `p₀` of an external tensor product `B ⊠ X` read a pure tensor
`b ⊗ v` as the pure tensor of the readings of `b` and `v`. -/
private theorem trivializationAt_externalTensor_tmul {FB : Type*} [NormedAddCommGroup FB]
    [NormedSpace ℝ FB] [FiniteDimensional ℝ FB] {B : N → Type*} [∀ y, AddCommGroup (B y)]
    [∀ y, Module ℝ (B y)] [∀ y, TopologicalSpace (B y)] [TopologicalSpace (TotalSpace FB B)]
    [FiberBundle FB B] [VectorBundle ℝ FB B] {p₀ p : N × M}
    (hp : p ∈ (trivializationAt (ProjectiveTensor ℝ FB G) (ExternalTensor ℝ B X) p₀).baseSet)
    (b : B p.1) (v : X p.2) :
    (trivializationAt (ProjectiveTensor ℝ FB G) (ExternalTensor ℝ B X) p₀
        ⟨p, (b ⊗ₜ[ℝ] v : ExternalTensor ℝ B X p)⟩).2 =
      ProjectiveTensor.mk ((trivializationAt FB B p₀.1 ⟨p.1, b⟩).2 ⊗ₜ[ℝ]
        (trivializationAt G X p₀.2 ⟨p.2, v⟩).2) := by
  rw [ExternalTensor.trivializationAt_eq, Trivialization.baseSet_externalTensor] at hp
  rw [ExternalTensor.trivializationAt_eq, Trivialization.externalTensor_apply_mk_tmul hp]

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [ContMDiffVectorBundle ∞ FA A J]
  [ContMDiffVectorBundle ∞ F' W J] [ContMDiffVectorBundle ∞ G X I] in
include hφ in
/-- In the preferred frames at `p₀`, the fibre maps `φ ⊗ id` of `A ⊠ X → W ⊠ X` read as the
constant map `C ⊗ id`. -/
private theorem congrLeft_inFrame {p₀ p : N × M}
    (hp : p ∈ (trivializationAt PA (ExternalTensor ℝ A X) p₀).baseSet ∩
      (trivializationAt PW (ExternalTensor ℝ W X) p₀).baseSet)
    (u : ExternalTensor ℝ A X p) :
    (trivializationAt PW (ExternalTensor ℝ W X) p₀
        ⟨p, ExternalTensor.congrLeft X φ p u⟩).2 =
      ProjectiveTensor.mapL C.toContinuousLinearMap (ContinuousLinearMap.id ℝ G)
        (trivializationAt PA (ExternalTensor ℝ A X) p₀ ⟨p, u⟩).2 := by
  have h : (trivializationAt PW (ExternalTensor ℝ W X) p₀).linearMapAt ℝ p ∘ₗ
        (ExternalTensor.congrLeft X φ p).toLinearMap =
      (ProjectiveTensor.mapL C.toContinuousLinearMap (ContinuousLinearMap.id ℝ G)).toLinearMap ∘ₗ
        (trivializationAt PA (ExternalTensor ℝ A X) p₀).linearMapAt ℝ p := by
    refine TensorProduct.ext' fun (b : A p.1) (v : X p.2) ↦ ?_
    have hA := hp.1
    have hW := hp.2
    rw [ExternalTensor.trivializationAt_eq, Trivialization.baseSet_externalTensor] at hA hW
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ContinuousLinearMap.coe_coe,
      Trivialization.coe_linearMapAt_of_mem _ hp.1, Trivialization.coe_linearMapAt_of_mem _ hp.2]
    -- The fibres of `A ⊠ X` and `W ⊠ X` are tensor products of pullback fibres, which are
    -- `A p.1`, `W p.1` and `X p.2` by definition.
    rw [show ExternalTensor.congrLeft X φ p (b ⊗ₜ[ℝ] v) =
        (φ p.1 b ⊗ₜ[ℝ] v : ExternalTensor ℝ W X p) from rfl,
      trivializationAt_externalTensor_tmul hp.2, trivializationAt_externalTensor_tmul hp.1,
      ProjectiveTensor.mapL_tmul, hφ p₀.1 p.1 ⟨hA.1, hW.1⟩]
    -- `C` and `C.toContinuousLinearMap` agree as functions.
    rfl
  simpa [Trivialization.coe_linearMapAt_of_mem _ hp.1, Trivialization.coe_linearMapAt_of_mem _ hp.2]
    using LinearMap.congr_fun h u

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [ContMDiffVectorBundle ∞ FA A J]
  [ContMDiffVectorBundle ∞ F' W J] [ContMDiffVectorBundle ∞ G X I] in
include hφ in
/-- In the preferred frames at `p₀`, the inverse fibre maps `φ⁻¹ ⊗ id` of `W ⊠ X → A ⊠ X` read
as the constant map `C⁻¹ ⊗ id`. -/
private theorem congrLeft_symm_inFrame {p₀ p : N × M}
    (hp : p ∈ (trivializationAt PW (ExternalTensor ℝ W X) p₀).baseSet ∩
      (trivializationAt PA (ExternalTensor ℝ A X) p₀).baseSet)
    (u : ExternalTensor ℝ W X p) :
    (trivializationAt PA (ExternalTensor ℝ A X) p₀
        ⟨p, (ExternalTensor.congrLeft X φ p).symm u⟩).2 =
      ProjectiveTensor.mapL C.symm.toContinuousLinearMap (ContinuousLinearMap.id ℝ G)
        (trivializationAt PW (ExternalTensor ℝ W X) p₀ ⟨p, u⟩).2 := by
  have h := congrLeft_inFrame φ C hφ ⟨hp.2, hp.1⟩ ((ExternalTensor.congrLeft X φ p).symm u)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h, ← ContinuousLinearMap.comp_apply, ← ProjectiveTensor.mapL_comp]
  simp

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ M] [IsManifold J ∞ N]
  [ContMDiffVectorBundle ∞ FA A J] [ContMDiffVectorBundle ∞ F' W J]
  [ContMDiffVectorBundle ∞ G X I] in
include hφ in
/-- The fibre maps `φ ⊗ id` form a smooth map of total spaces `A ⊠ X → W ⊠ X`. -/
private theorem contMDiff_congrLeft :
    ContMDiff ((J.prod I).prod 𝓘(ℝ, PA)) ((J.prod I).prod 𝓘(ℝ, PW)) ∞
      (fun q : TotalSpace PA (ExternalTensor ℝ A X) ↦
        TotalSpace.mk' PW (E := ExternalTensor ℝ W X) q.proj
          (ExternalTensor.congrLeft X φ q.proj q.snd)) :=
  contMDiff_bundleMap_of_constant_coordinates (fun p ↦ ExternalTensor.congrLeft X φ p)
    (ProjectiveTensor.mapL C.toContinuousLinearMap (ContinuousLinearMap.id ℝ G))
    fun _ _ hp u ↦ congrLeft_inFrame φ C hφ hp u

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ M] [IsManifold J ∞ N]
  [ContMDiffVectorBundle ∞ FA A J] [ContMDiffVectorBundle ∞ F' W J]
  [ContMDiffVectorBundle ∞ G X I] in
include hφ in
/-- The inverse fibre maps `φ⁻¹ ⊗ id` form a smooth map of total spaces `W ⊠ X → A ⊠ X`. -/
private theorem contMDiff_congrLeft_symm :
    ContMDiff ((J.prod I).prod 𝓘(ℝ, PW)) ((J.prod I).prod 𝓘(ℝ, PA)) ∞
      (fun q : TotalSpace PW (ExternalTensor ℝ W X) ↦
        TotalSpace.mk' PA (E := ExternalTensor ℝ A X) q.proj
          ((ExternalTensor.congrLeft X φ q.proj).symm q.snd)) :=
  contMDiff_bundleMap_of_constant_coordinates (fun p ↦ (ExternalTensor.congrLeft X φ p).symm)
    (ProjectiveTensor.mapL C.symm.toContinuousLinearMap (ContinuousLinearMap.id ℝ G))
    fun _ _ hp u ↦ congrLeft_symm_inFrame φ C hφ hp u

variable (X) in
include hφ in
/-- **Transport of kernel tests along the first factor.** Fibrewise linear equivalences
`φ y : A y ≃ W y` which read as a constant map `C` in the preferred frames induce an isomorphism
of topological vector spaces between the bundle tests of `A ⊠ X` and of `W ⊠ X` over `N × M`: a
test `s` goes to `p ↦ (φ ⊗ id) (s p)` (`TauCeti.BundleTest.externalTensorCongrLeftCLE_apply`). -/
def externalTensorCongrLeftCLE :
    BundleTest (J.prod I) PA (ExternalTensor ℝ A X) ≃L[ℝ]
      BundleTest (J.prod I) PW (ExternalTensor ℝ W X) :=
  BundleTest.mapCLE (I := J.prod I)
    (fun a ↦ trivializationAt PA (ExternalTensor ℝ A X) a)
    (fun a ↦ trivializationAt PW (ExternalTensor ℝ W X) a)
    (fun a ↦ ⟨(trivializationAt PA (ExternalTensor ℝ A X) a).baseSet ∩
        (trivializationAt PW (ExternalTensor ℝ W X) a).baseSet,
      (trivializationAt PA (ExternalTensor ℝ A X) a).open_baseSet.inter
        (trivializationAt PW (ExternalTensor ℝ W X) a).open_baseSet⟩)
    (fun _ ↦ Set.inter_subset_left) (fun _ ↦ Set.inter_subset_right)
    (fun p ↦ ⟨p, mem_baseSet_trivializationAt _ _ p, mem_baseSet_trivializationAt _ _ p⟩)
    (fun p ↦ ExternalTensor.congrLeft X φ p) (contMDiff_congrLeft φ C hφ)
    (contMDiff_congrLeft_symm φ C hφ)
    (fun _ ↦ ContMDiffMap.const
      (ProjectiveTensor.mapL C.toContinuousLinearMap (ContinuousLinearMap.id ℝ G)))
    (fun _ ↦ ContMDiffMap.const
      (ProjectiveTensor.mapL C.symm.toContinuousLinearMap (ContinuousLinearMap.id ℝ G)))
    (fun _ s x ↦ by
      simp only [Trivialization.frameCoordinates_apply, ContMDiffSection.mapEquiv_apply]
      exact congrLeft_inFrame φ C hφ x.property _)
    (fun _ s x ↦ by
      simp only [Trivialization.frameCoordinates_apply, ContMDiffSection.mapEquiv_symm,
        ContMDiffSection.mapEquiv_apply]
      exact congrLeft_symm_inFrame φ C hφ ⟨x.property.2, x.property.1⟩ _)

/-- A kernel test goes to the test of the values `(φ ⊗ id) (s p)`. -/
@[simp]
theorem externalTensorCongrLeftCLE_apply (s : BundleTest (J.prod I) PA (ExternalTensor ℝ A X))
    (p : N × M) :
    externalTensorCongrLeftCLE X φ C hφ s p = ExternalTensor.congrLeft X φ p (s p) :=
  BundleTest.mapCLE_apply ..

/-- The inverse transport sends a test to the test of the values `(φ⁻¹ ⊗ id) (s p)`. -/
@[simp]
theorem externalTensorCongrLeftCLE_symm_apply
    (s : BundleTest (J.prod I) PW (ExternalTensor ℝ W X)) (p : N × M) :
    (externalTensorCongrLeftCLE X φ C hφ).symm s p = (ExternalTensor.congrLeft X φ p).symm (s p) :=
  BundleTest.mapCLE_symm_apply ..

/-- The transport of an external tensor product `s ⊠ t` is `φ s ⊠ t`, where `φ s` is the test
`y ↦ φ y (s y)` of `W` (`TauCeti.BundleTest.mapCLM`). -/
theorem externalTensorCongrLeftCLE_externalTensor [∀ y, IsTopologicalAddGroup (A y)]
    [∀ y, ContinuousSMul ℝ (A y)] [∀ y, IsTopologicalAddGroup (W y)]
    [∀ y, ContinuousSMul ℝ (W y)] [∀ x, IsTopologicalAddGroup (X x)]
    [∀ x, ContinuousSMul ℝ (X x)] (s : BundleTest J FA A) (t : BundleTest I G X) :
    externalTensorCongrLeftCLE X φ C hφ (s.externalTensor t) =
      (mapCLM (fun y ↦ (φ y).toLinearMap)
        (contMDiff_bundleMap_of_constant_coordinates (fun y ↦ φ y) C.toContinuousLinearMap hφ)
          s).externalTensor t := by
  ext p
  rw [externalTensorCongrLeftCLE_apply, externalTensor_apply, externalTensor_apply, mapCLM_apply]
  -- `ExternalTensor.congrLeft_tmul`, up to the pullback fibres `(fst *ᵖ A) p = A p.1`, which do
  -- not unify syntactically with the fibres in that lemma.
  rfl

/-- **Kernels transported along the first factor.** A continuous linear map `K` on the tests of
`A ⊠ X` is `K'` read through `φ ⊗ id` as soon as `K (s ⊠ t) = K' (φ s ⊠ t)` for all tests `s` of
`A` and `t` of `X`: external tensor products determine kernels
(`TauCeti.BundleTest.ext_externalTensor`). -/
theorem apply_eq_apply_externalTensorCongrLeftCLE [J.Boundaryless] [T2Space N]
    [SigmaCompactSpace N] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [∀ y, IsTopologicalAddGroup (A y)] [∀ y, ContinuousSMul ℝ (A y)]
    [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
    [∀ x, IsTopologicalAddGroup (X x)] [∀ x, ContinuousSMul ℝ (X x)]
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [T2Space Y]
    {K : BundleTest (J.prod I) PA (ExternalTensor ℝ A X) →L[ℝ] Y}
    {K' : BundleTest (J.prod I) PW (ExternalTensor ℝ W X) →L[ℝ] Y}
    (h : ∀ s t, K (s.externalTensor t) = K' ((mapCLM (fun y ↦ (φ y).toLinearMap)
      (contMDiff_bundleMap_of_constant_coordinates (fun y ↦ φ y) C.toContinuousLinearMap hφ)
        s).externalTensor t))
    (Φ : BundleTest (J.prod I) PA (ExternalTensor ℝ A X)) :
    K Φ = K' (externalTensorCongrLeftCLE X φ C hφ Φ) := by
  have hK : K = K' ∘L (externalTensorCongrLeftCLE X φ C hφ).toContinuousLinearMap :=
    ext_externalTensor fun s t ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        externalTensorCongrLeftCLE_externalTensor, h]
  rw [hK, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

end CongrLeft

section DensityTranspose

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]

section

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {X : M → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℝ (X x)] [∀ x, TopologicalSpace (X x)]
  [TopologicalSpace (TotalSpace G X)] [FiberBundle G X] [VectorBundle ℝ G X]
  [ContMDiffVectorBundle ∞ G X I]

variable (I J F' W X) in
/-- **Kernel tests of a dual-density operator.** The bundle tests of
`Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ X` and of `W ⊠ X` over `N × M` are isomorphic topological vector
spaces, through the inverse of evaluation `W ≅ Hom(Hom(W, |Λ|_N), |Λ|_N)`
(`TauCeti.bundleLineDoubleDualEquiv`) on the first factor. On external tensor products it is
`TauCeti.DualDensityTest.doubleDualEquiv` on the first factor
(`TauCeti.BundleTest.doubleDualExternalTensorEquiv_externalTensor`).

Its type is left to elaboration: instance search does not find the bundle structure of the external
tensor product `Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ X`, which the generic transport
`TauCeti.BundleTest.externalTensorCongrLeftCLE` supplies. -/
def doubleDualExternalTensorEquiv :=
  externalTensorCongrLeftCLE (I := I) (J := J) (FA := (F' →L[ℝ] ℝ) →L[ℝ] ℝ) (F' := F')
    (A := fun y ↦ (W y →L[ℝ] DensityBundle J N y) →L[ℝ] DensityBundle J N y) (W := W)
    (G := G) X
    (fun y ↦ (bundleLineDoubleDualEquiv (F := F') W (DensityBundle J N) y).symm.toLinearEquiv)
    (inclusionInDoubleDualEquiv ℝ F').symm fun a y hy u ↦ by
      have hD := hy.1
      rw [hom_trivializationAt_baseSet, hom_trivializationAt_baseSet] at hD
      have h := (trivializationAt F' W a).bundleLineDoubleDualEquiv_symm_inFrame
        (trivializationAt ℝ (DensityBundle J N) a) ⟨hy.2, hD.2⟩ u
      rw [← inclusionInDoubleDualEquiv_apply] at h
      exact (ContinuousLinearEquiv.eq_symm_apply _).2 h

variable [∀ x, IsTopologicalAddGroup (X x)] [∀ x, ContinuousSMul ℝ (X x)]

/-- On an external tensor product `ψ ⊠ t`, the identification of kernel tests is
`TauCeti.DualDensityTest.doubleDualEquiv` on the first factor. -/
@[simp]
theorem doubleDualExternalTensorEquiv_externalTensor
    (ψ : DualDensityTest J N (F' →L[ℝ] ℝ) fun y ↦ W y →L[ℝ] DensityBundle J N y)
    (t : BundleTest I G X) :
    doubleDualExternalTensorEquiv I J F' W X (ψ.externalTensor t) =
      (DualDensityTest.doubleDualEquiv ψ).externalTensor t := by
  unfold doubleDualExternalTensorEquiv
  rw [externalTensorCongrLeftCLE_externalTensor]
  congr 1
  ext y
  rw [mapCLM_apply, DualDensityTest.doubleDualEquiv_apply]
  -- Both sides apply the inverse of `bundleLineDoubleDualEquiv`, as a linear and as a continuous
  -- linear equivalence.
  rfl

end

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] [T2Space N] [SigmaCompactSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- **The kernel of a density transpose is the transposed kernel.** Let
`A : Γ_c(W) → Γ_c(V)` be a continuous linear map between bundle tests over `N` and `M`, and
`B : Γ_c(Hom(V, |Λ|_M)) → Γ_c(Hom(W, |Λ|_N))` a density transpose of it, `∫ φ (A t) = ∫ (B φ) (t)`
for all dual-density tests `φ` of `V` and tests `t` of `W`. The Schwartz kernel of `B` lives on
the tests of `Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ Hom(V, |Λ|_M)` over `N × M`. Read on the tests of
`W ⊠ Hom(V, |Λ|_M)` through evaluation `W ≅ Hom(Hom(W, |Λ|_N), |Λ|_N)`
(`TauCeti.BundleTest.doubleDualExternalTensorEquiv`), it is the transposed kernel of `A`: the
kernel of `A` with its two variables swapped (`TauCeti.BundleTest.transposeKernel`). -/
theorem _root_.ContinuousLinearMap.sectionSchwartzKernel_apply_eq_transposeKernel
    (A : BundleTest J F' W →L[ℝ] BundleTest I F V)
    (B : DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W)
    (hAB : ∀ φ t, integralDensity (fun x ↦ φ x (A t x)) = integralDensity fun y ↦ B φ y (t y)) :
    ∀ Φ, B.sectionSchwartzKernel Φ = transposeKernel A.sectionSchwartzKernel
      (doubleDualExternalTensorEquiv I J F' W (fun x ↦ V x →L[ℝ] DensityBundle I M x) Φ) := by
  unfold doubleDualExternalTensorEquiv
  refine apply_eq_apply_externalTensorCongrLeftCLE _ _ _ fun ψ φ ↦ ?_
  rw [transposeKernel_externalTensor,
    ContinuousLinearMap.sectionSchwartzKernel_externalTensor_eq_integralDensity,
    ContinuousLinearMap.sectionSchwartzKernel_externalTensor_eq_integralDensity, hAB]
  congr 1
  funext y
  rw [mapCLM_apply]
  -- `ψ y` evaluates a density-valued functional `ℓ` at the vector `ev⁻¹ (ψ y)` of `W y`.
  exact (apply_bundleLineDoubleDualEquiv_symm (F := F') W (DensityBundle J N) y (ψ y) (B φ y)).symm

end DensityTranspose

end BundleTest

end TauCeti
