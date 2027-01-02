/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Pullback.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundlePushforward.ExternalTensor
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ExternalTensor.Complex

/-!
# Pushforward of external tensor products of densities with values in complex bundles

Let `f : M → X` and `g : N → Y` be smooth maps of real manifolds and `V → X`, `W → Y` smooth complex
vector bundles of finite rank. Real functionals `S` on the tests of a complex bundle over `M` and
`T` on those of a complex bundle over `N` have a complex external tensor product `S ⊠_ℂ T`
(`TauCeti.BundleTest.externalTensorProductComplex`), a real functional on the tests of the bundle
over `M × N` with fibres the tensor products over `ℂ`. For dual bundles these functionals are the
distribution densities with values in complex vector bundles.

**Pushforward commutes with the complex external tensor product.** If `f` is proper on the support
of `S` and `g` on that of `T`, then `f × g` is proper on the support of `S ⊠_ℂ T`
(`TauCeti.BundleTest.IsProperOnSupport.externalTensorProductComplex`). For functionals on the tests
of `f*V` and `g*W`,

`(f × g)_* (S ⊠_ℂ T) = f_* S ⊠_ℂ g_* T`

(`TauCeti.BundleTest.Pullback.pushforward_externalTensorProductComplex`), and for functionals on the
tests of complex bundles `V₀` over `M` and `W₀` over `N`, pushed forward through smooth families of
complex-linear maps `ϕ x : V (f x) → V₀ x` and `ψ y : W (g y) → W₀ y`,

`(f × g)_*^(ϕ ⊗ ψ) (S ⊠_ℂ T) = f_*^ϕ S ⊠_ℂ g_*^ψ T`

(`TauCeti.BundleTest.Pullback.mapPushforward_externalTensorProductComplex`).

The proof reduces to the external tensor product over `ℝ`
(`TauCeti.BundleTest.Pullback.mapPushforward_externalTensorProduct`). The functional `S ⊠_ℂ T` is
twice the transpose of `S ⊠ T` by the map `σ (v ⊗ w) = (v ⊗ w - (i v) ⊗ (i w)) / 2` from the complex
to the real tensor product, and `σ ∘ (ϕ ⊗[ℂ] ψ) = (ϕ ⊗[ℝ] ψ) ∘ σ` since `ϕ` and `ψ` are
complex-linear.

## Main declarations

* `TauCeti.BundleTest.Pullback.mapPushforward_externalTensorProductComplex`:
  `(f × g)_*^(ϕ ⊗ ψ) (S ⊠_ℂ T) = f_*^ϕ S ⊠_ℂ g_*^ψ T`.
* `TauCeti.BundleTest.Pullback.pushforward_externalTensorProductComplex`:
  `(f × g)_* (S ⊠_ℂ T) = f_* S ⊠_ℂ g_* T`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.1 (tensor products of distributions), §6.3 (distributions and densities on
  manifolds, with values in complex vector bundles) and §8.2 (pushforward).
* C. Brouder, N. V. Dang and F. Hélein, *Continuity of the fundamental operations on
  distributions having a specified wave front set (with a counter example by Semyon Alesker)*,
  Studia Math. 232 (2016), arXiv:1409.7662v2, §§3–4 (pushforward and tensor products of
  distributions).
-/

public section

open Bundle
open scoped ContDiff Manifold CompactConvergenceCLM TensorProduct

namespace TauCeti.BundleTest

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {V₀ : M → Type*} [∀ x, AddCommGroup (V₀ x)] [∀ x, Module ℝ (V₀ x)] [∀ x, Module ℂ (V₀ x)]
  [∀ x, IsScalarTower ℝ ℂ (V₀ x)] [∀ x, TopologicalSpace (V₀ x)]
  [∀ x, IsTopologicalAddGroup (V₀ x)] [∀ x, ContinuousSMul ℝ (V₀ x)]
  [TopologicalSpace (TotalSpace G V₀)] [FiberBundle G V₀] [VectorBundle ℝ G V₀]
  [VectorBundle ℂ G V₀] [ContMDiffVectorBundle ∞ G V₀ I]
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  {W₀ : N → Type*} [∀ y, AddCommGroup (W₀ y)] [∀ y, Module ℝ (W₀ y)] [∀ y, Module ℂ (W₀ y)]
  [∀ y, IsScalarTower ℝ ℂ (W₀ y)] [∀ y, TopologicalSpace (W₀ y)]
  [∀ y, IsTopologicalAddGroup (W₀ y)] [∀ y, ContinuousSMul ℝ (W₀ y)]
  [TopologicalSpace (TotalSpace G' W₀)] [FiberBundle G' W₀] [VectorBundle ℝ G' W₀]
  [VectorBundle ℂ G' W₀] [ContMDiffVectorBundle ∞ G' W₀ J]

/-- If `f` is proper on the support of `S` and `g` on that of `T`, then `f × g` is proper on the
support of the complex external tensor product `S ⊠_ℂ T`. -/
theorem IsProperOnSupport.externalTensorProductComplex {X Y : Type*} [TopologicalSpace X]
    [T2Space X] [TopologicalSpace Y] [T2Space Y] {f : M → X} {g : N → Y} (hf : Continuous f)
    (hg : Continuous g) {S : BundleTest I G V₀ →L_c[ℝ] ℝ} {T : BundleTest J G' W₀ →L_c[ℝ] ℝ}
    (hS : IsProperOnSupport ⇑S f) (hT : IsProperOnSupport ⇑T g) :
    IsProperOnSupport ⇑(BundleTest.externalTensorProductComplex S T) (Prod.map f g) :=
  hS.prodMap hT (dsupport_externalTensorProductComplex S T).subset hf hg

namespace Pullback

variable {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [IX.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X] [T2Space X]
  [SigmaCompactSpace X]
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY} [IY.Boundaryless]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY ∞ Y] [T2Space Y]
  [SigmaCompactSpace Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V IX]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {W : Y → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, Module ℂ (W y)]
  [∀ y, IsScalarTower ℝ ℂ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [VectorBundle ℂ F' W] [ContMDiffVectorBundle ∞ F' W IY]
  {f : C^∞⟮I, M; IX, X⟯} {g : C^∞⟮J, N; IY, Y⟯}

/-- **Pushforward through bundle morphisms commutes with the complex external tensor product.** Let
`f` be proper on the support of `S` and `g` on that of `T`, for real functionals `S` and `T` on the
tests of complex bundles `V₀` over `M` and `W₀` over `N`. For smooth families of complex-linear maps
`ϕ x : V (f x) → V₀ x` and `ψ y : W (g y) → W₀ y`, pushing `S ⊠_ℂ T` forward along `f × g` through
`ϕ x ⊗ ψ y` gives `f_*^ϕ S ⊠_ℂ g_*^ψ T`. -/
theorem mapPushforward_externalTensorProductComplex
    {ϕ : ∀ x, V (f x) →ₗ[ℂ] V₀ x} {ψ : ∀ y, W (g y) →ₗ[ℂ] W₀ y}
    (hϕ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
      (fun p : TotalSpace F (ContinuousMap.ofClass f *ᵖ V) ↦
        (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace G V₀)))
    (hψ : ContMDiff (J.prod 𝓘(ℝ, F')) (J.prod 𝓘(ℝ, G')) ∞
      (fun p : TotalSpace F' (ContinuousMap.ofClass g *ᵖ W) ↦
        (⟨p.proj, ψ p.proj p.snd⟩ : TotalSpace G' W₀)))
    {S : BundleTest I G V₀ →L_c[ℝ] ℝ} {T : BundleTest J G' W₀ →L_c[ℝ] ℝ}
    (hS : IsProperOnSupport ⇑S f) (hT : IsProperOnSupport ⇑T g) :
    mapPushforward (f := f.prodMap g) (V := ExternalTensor ℂ V W) (U := ExternalTensor ℂ V₀ W₀)
        (fun z ↦ (TensorProduct.map (ϕ z.1) (ψ z.2)).restrictScalars ℝ)
        (ExternalTensor.contMDiff_totalSpace_map_pullbackProdMap_complex f g hϕ hψ)
        (BundleTest.externalTensorProductComplex S T)
        (hS.externalTensorProductComplex f.contMDiff.continuous g.contMDiff.continuous hT) =
      BundleTest.externalTensorProductComplex
        (mapPushforward (fun x ↦ (ϕ x).restrictScalars ℝ) hϕ S hS)
        (mapPushforward (fun y ↦ (ψ y).restrictScalars ℝ) hψ T hT) := by
  simp only [externalTensorProductComplex_eq_smul_precomp, externalTensorOfComplexCLM_eq_mapCLM]
  have hST := hS.externalTensorProduct hT
  -- The fibres of `(f × g)*(V ⊠ W)` are `V (f x) ⊗[ℂ] W (g y)` only by definition, so the equations
  -- for pushforwards out of this bundle are composed as terms.
  refine (mapPushforward_smul _ _ (hST.mono
    (dsupport_precompCompactConvergenceCLM_mapCLM_subset _ _ _)) (2 : ℝ)).trans
      (congrArg ((2 : ℝ) • ·) ?_)
  refine (mapPushforward_precompCompactConvergenceCLM_mapCLM _ _ _ _ hST).trans ?_
  refine Eq.trans ?_ (congrArg _ (mapPushforward_externalTensorProduct
    (ϕ := fun x ↦ (ϕ x).restrictScalars ℝ) (ψ := fun y ↦ (ψ y).restrictScalars ℝ) hϕ hψ hS hT))
  exact (precompCompactConvergenceCLM_mapCLM_mapPushforward _ _ _ (fun z v ↦
    externalTensorOfComplex_map (p := (f z.1, g z.2)) (q := z) (ϕ z.1) (ψ z.2) v) hST).symm

/-- **Pushforward commutes with the complex external tensor product.** If `f` is proper on the
support of `S` and `g` on that of `T`, for real functionals `S` on the tests of `f*V` and `T` on
those of `g*W`, then `(f × g)_* (S ⊠_ℂ T) = f_* S ⊠_ℂ g_* T`. Here `S ⊠_ℂ T` is a functional on the
tests of `f*V ⊠ g*W`, and it is pushed forward to the tests of `V ⊠ W` through the identity maps of
the fibres `V (f x) ⊗[ℂ] W (g y)` shared by `(f × g)*(V ⊠ W)` and `f*V ⊠ g*W`. -/
theorem pushforward_externalTensorProductComplex
    {S : BundleTest I F (ContinuousMap.ofClass f *ᵖ V) →L_c[ℝ] ℝ}
    {T : BundleTest J F' (ContinuousMap.ofClass g *ᵖ W) →L_c[ℝ] ℝ}
    (hS : IsProperOnSupport ⇑S f) (hT : IsProperOnSupport ⇑T g) :
    mapPushforward (f := f.prodMap g) (V := ExternalTensor ℂ V W)
        (U := ExternalTensor ℂ (ContinuousMap.ofClass f *ᵖ V) (ContinuousMap.ofClass g *ᵖ W))
        (fun _ ↦ LinearMap.id)
        (ExternalTensor.contMDiff_totalSpace_pullbackProdMap_complex f g)
        (BundleTest.externalTensorProductComplex S T)
        (hS.externalTensorProductComplex f.contMDiff.continuous g.contMDiff.continuous hT) =
      BundleTest.externalTensorProductComplex (pushforward S hS) (pushforward T hT) := by
  have h := mapPushforward_externalTensorProductComplex (V₀ := ContinuousMap.ofClass f *ᵖ V)
    (W₀ := ContinuousMap.ofClass g *ᵖ W) (ϕ := fun _ ↦ LinearMap.id) (ψ := fun _ ↦ LinearMap.id)
    contMDiff_id contMDiff_id hS hT
  -- In `h` the real pushforwards are through `LinearMap.id.restrictScalars ℝ`, which is the real
  -- identity by `rfl` (`LinearMap.restrictScalars_id`).
  refine Eq.trans ?_ (h.trans (congrArg₂ _ (mapPushforward_linearMapId_eq_pushforward hS)
    (mapPushforward_linearMapId_eq_pushforward hT)))
  congr 1
  -- What remains is that the families of fibre maps `id` and `id ⊗ id` agree. The fibres of
  -- `(f × g)*(V ⊠ W)` and `f*V ⊠ g*W` are both `V (f x) ⊗[ℂ] W (g y)` only by definition, so
  -- `TensorProduct.map_id` is applied as a term.
  exact funext fun _ ↦ LinearMap.ext fun z ↦ (DFunLike.congr_fun TensorProduct.map_id z).symm

end Pullback

end TauCeti.BundleTest
