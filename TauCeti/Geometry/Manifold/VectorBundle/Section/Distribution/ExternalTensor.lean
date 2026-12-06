/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Support
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel

/-!
# External tensor products of functionals on bundle tests

Let `V → M` and `W → N` be finite-rank smooth real vector bundles over boundaryless Hausdorff
`σ`-compact manifolds with finite-dimensional models. A continuous linear functional on the bundle
tests of `V`, the compactly supported smooth sections, with values in a complete normed `ℝ`-algebra
`A`, is a distribution paired with `V`-valued tests; for `V` the bundle of `E`-dual densities these
are the distributional sections of `E` (`TauCeti.BundleDistribution`). The **external tensor
product** of a functional `S` on the tests of `V` and a functional `T` on the tests of `W` is the
functional `S ⊠ T` on the tests of the external tensor product bundle `V ⊠ W` over `M × N`
(`TauCeti.ExternalTensor`) determined by its values on external tensor products of tests,

`(S ⊠ T) (s ⊠ t) = S s * T t`

(`TauCeti.BundleTest.externalTensorProduct`,
`TauCeti.BundleTest.externalTensorProduct_externalTensor`). It exists and is unique by the
Schwartz kernel theorem with coefficients in vector bundles
(`LinearMap.existsUnique_schwartzKernel_externalTensor_of_continuous`), applied to the separately
continuous bilinear map `(s, t) ↦ S s * T t`; uniqueness gives the characterization
`TauCeti.BundleTest.eq_externalTensorProduct_iff`. It is the counterpart, with coefficients in
vector bundles, of the tensor product of distribution densities
(`TauCeti.BundleTest.tensorProduct`), whose tests are scalar.

From the characterization:

* the external tensor product is bilinear (`TauCeti.BundleTest.add_externalTensorProduct`,
  `TauCeti.BundleTest.smul_externalTensorProduct`, …);
* multiplying `S ⊠ T` by `(x, y) ↦ f x * g y` multiplies `S` by `f` and `T` by `g`
  (`TauCeti.BundleTest.smulLeftDualCLM_mulProd_externalTensorProduct`);
* the external tensor product of point masses `δ_x ℓ` and `δ_y ℓ'` is the point mass at `(x, y)`
  with the map `v ⊗ w ↦ ℓ v * ℓ' w` on the fibre `V x ⊗ W y`
  (`TauCeti.BundleTest.externalTensorProduct_delta`, `TauCeti.ExternalTensor.liftMul`);
* the support of `S ⊠ T` lies in `supp S × supp T`
  (`TauCeti.BundleTest.dsupport_externalTensorProduct_subset`), with equality when `A` has no
  zero divisors (`TauCeti.BundleTest.dsupport_externalTensorProduct`).

The wave front set of `S ⊠ T` is bounded in
`TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.ExternalTensor`.

## Main declarations

* `TauCeti.BundleTest.externalTensorProduct`: the external tensor product `S ⊠ T`.
* `TauCeti.BundleTest.externalTensorProduct_externalTensor`: `(S ⊠ T) (s ⊠ t) = S s * T t`.
* `TauCeti.BundleTest.eq_externalTensorProduct_iff`: the external tensor product is the only
  functional with these values.
* `TauCeti.BundleTest.dsupport_externalTensorProduct_subset`,
  `TauCeti.BundleTest.dsupport_externalTensorProduct`: its support.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 5.1.1 (the tensor product of distributions) and §6.3 (distributions with
  values in vector bundles).
* C. Brouder, N. V. Dang and F. Hélein, *Continuity of the fundamental operations on
  distributions having a specified wave front set (with a counter example by Semyon Alesker)*,
  Studia Math. 232 (2016), arXiv:1409.7662v2, Theorem 4.6 (tensor products of distributions).
-/

public noncomputable section

open Bundle Set Filter Function
open scoped ContDiff Manifold Topology CompactConvergenceCLM TensorProduct

namespace TauCeti.BundleTest

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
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
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-! ### Definition and characterization -/

/-- The bilinear map `(s, t) ↦ S s * T t` on bundle tests. -/
private def mulPairing (S : BundleTest I F V →L_c[ℝ] A) (T : BundleTest J F' W →L_c[ℝ] A) :
    BundleTest I F V →ₗ[ℝ] BundleTest J F' W →ₗ[ℝ] A :=
  (LinearMap.mul ℝ A).compl₁₂ (S : BundleTest I F V →ₗ[ℝ] A) (T : BundleTest J F' W →ₗ[ℝ] A)

private theorem existsUnique_externalTensorProduct (S : BundleTest I F V →L_c[ℝ] A)
    (T : BundleTest J F' W →L_c[ℝ] A) :
    ∃! K : BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) →L[ℝ] A,
      ∀ s t, K (s.externalTensor t) = S s * T t :=
  LinearMap.existsUnique_schwartzKernel_externalTensor_of_continuous (mulPairing S T)
    (fun _ ↦ S.continuous.mul continuous_const) fun _ ↦ continuous_const.mul T.continuous

/-- The **external tensor product** `S ⊠ T` of a functional `S` on the bundle tests of `V` over
`M` and a functional `T` on the bundle tests of `W` over `N`, with values in a complete normed
algebra `A`: the functional on the bundle tests of `V ⊠ W` over `M × N` with
`(S ⊠ T) (s ⊠ t) = S s * T t` (`TauCeti.BundleTest.externalTensorProduct_externalTensor`), which
determines it (`TauCeti.BundleTest.eq_externalTensorProduct_iff`). -/
def externalTensorProduct (S : BundleTest I F V →L_c[ℝ] A) (T : BundleTest J F' W →L_c[ℝ] A) :
    BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) →L_c[ℝ] A :=
  (existsUnique_externalTensorProduct S T).exists.choose

/-- The external tensor product `S ⊠ T` pairs with an external tensor product of bundle tests as
`(S ⊠ T) (s ⊠ t) = S s * T t`. -/
@[simp]
theorem externalTensorProduct_externalTensor (S : BundleTest I F V →L_c[ℝ] A)
    (T : BundleTest J F' W →L_c[ℝ] A) (s : BundleTest I F V) (t : BundleTest J F' W) :
    externalTensorProduct S T (s.externalTensor t) = S s * T t :=
  (existsUnique_externalTensorProduct S T).exists.choose_spec s t

/-- **Uniqueness of the external tensor product.** A functional on the bundle tests of `V ⊠ W` is
`S ⊠ T` exactly when it pairs with every external tensor product `s ⊠ t` as `S s * T t`. -/
theorem eq_externalTensorProduct_iff {S : BundleTest I F V →L_c[ℝ] A}
    {T : BundleTest J F' W →L_c[ℝ] A}
    {K : BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) →L_c[ℝ] A} :
    K = externalTensorProduct S T ↔ ∀ s t, K (s.externalTensor t) = S s * T t :=
  ⟨fun h ↦ h ▸ externalTensorProduct_externalTensor S T, fun h ↦ ext_externalTensor fun s t ↦
    (h s t).trans (externalTensorProduct_externalTensor S T s t).symm⟩

/-! ### Bilinearity -/

section Bilinear

variable (S S' : BundleTest I F V →L_c[ℝ] A) (T T' : BundleTest J F' W →L_c[ℝ] A)

/-- The external tensor product with the zero functional on the left vanishes. -/
@[simp]
theorem zero_externalTensorProduct :
    externalTensorProduct (0 : BundleTest I F V →L_c[ℝ] A) T = 0 :=
  (eq_externalTensorProduct_iff.2 fun s t ↦ by simp).symm

/-- The external tensor product with the zero functional on the right vanishes. -/
@[simp]
theorem externalTensorProduct_zero :
    externalTensorProduct S (0 : BundleTest J F' W →L_c[ℝ] A) = 0 :=
  (eq_externalTensorProduct_iff.2 fun s t ↦ by simp).symm

/-- The external tensor product is additive in its first factor. -/
@[simp]
theorem add_externalTensorProduct :
    externalTensorProduct (S + S') T = externalTensorProduct S T + externalTensorProduct S' T :=
  (eq_externalTensorProduct_iff.2 fun s t ↦ by simp [add_mul]).symm

/-- The external tensor product is additive in its second factor. -/
@[simp]
theorem externalTensorProduct_add :
    externalTensorProduct S (T + T') = externalTensorProduct S T + externalTensorProduct S T' :=
  (eq_externalTensorProduct_iff.2 fun s t ↦ by simp [mul_add]).symm

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 A] [SMulCommClass ℝ 𝕜 A] (c : 𝕜)

/-- The external tensor product is homogeneous in its first factor. -/
@[simp]
theorem smul_externalTensorProduct :
    externalTensorProduct (c • S) T = c • externalTensorProduct S T :=
  (eq_externalTensorProduct_iff.2 fun s t ↦ by simp).symm

/-- The external tensor product is homogeneous in its second factor. -/
@[simp]
theorem externalTensorProduct_smul :
    externalTensorProduct S (c • T) = c • externalTensorProduct S T :=
  (eq_externalTensorProduct_iff.2 fun s t ↦ by simp).symm

end Bilinear

/-! ### Products with smooth functions and point masses -/

/-- Multiplying `S ⊠ T` by the smooth function `(x, y) ↦ f x * g y` multiplies `S` by `f` and `T`
by `g`. -/
theorem smulLeftDualCLM_mulProd_externalTensorProduct (f : C^∞⟮I, M; ℝ⟯) (g : C^∞⟮J, N; ℝ⟯)
    (S : BundleTest I F V →L_c[ℝ] A) (T : BundleTest J F' W →L_c[ℝ] A) :
    smulLeftDualCLM (f.mulProd g) (externalTensorProduct S T) =
      externalTensorProduct (smulLeftDualCLM f S) (smulLeftDualCLM g T) :=
  eq_externalTensorProduct_iff.2 fun s t ↦ by
    rw [smulLeftDualCLM_apply, smulLeftCLM_mulProd_externalTensor,
      externalTensorProduct_externalTensor, smulLeftDualCLM_apply, smulLeftDualCLM_apply]

/-- **The external tensor product of point masses** is the point mass at the pair of points:
`δ_x ℓ ⊠ δ_y ℓ' = δ_(x, y) (v ⊗ w ↦ ℓ v * ℓ' w)`. -/
@[simp]
theorem externalTensorProduct_delta (x : M) (y : N) (ℓ : V x →L[ℝ] A) (ℓ' : W y →L[ℝ] A) :
    externalTensorProduct (delta (I := I) (F := F) x ℓ) (delta (I := J) (F := F') y ℓ') =
      delta (I := I.prod J) (F := ProjectiveTensor ℝ F F') (x, y)
        (ExternalTensor.liftMul ℓ ℓ') :=
  (eq_externalTensorProduct_iff.2 fun s t ↦ by
    rw [delta_apply, externalTensor_apply, delta_apply, delta_apply]
    exact ExternalTensor.liftMul_tmul ℓ ℓ' (s x) (t y)).symm

/-! ### Supports -/

/-- `S ⊠ T` agrees with `ρ S ⊠ σ T` on the tests on whose support `ρ x * σ y = 1`. -/
private theorem externalTensorProduct_apply_eq_of_eqOn (S : BundleTest I F V →L_c[ℝ] A)
    (T : BundleTest J F' W →L_c[ℝ] A) {ρ : C^∞⟮I, M; ℝ⟯} {σ : C^∞⟮J, N; ℝ⟯}
    {Φ : BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W)}
    (h : ∀ z ∈ closure {z | Φ z ≠ 0}, ρ z.1 * σ z.2 = 1) :
    externalTensorProduct S T Φ =
      externalTensorProduct (smulLeftDualCLM ρ S) (smulLeftDualCLM σ T) Φ := by
  rw [← smulLeftDualCLM_mulProd_externalTensorProduct, smulLeftDualCLM_apply]
  congr 1
  refine BundleTest.ext fun z ↦ ?_
  rw [smulLeftCLM_apply, ContMDiffMap.mulProd_apply]
  by_cases hz : z ∈ closure {z | Φ z ≠ 0}
  · rw [h z hz, one_smul]
  · simp [Bundle.apply_eq_zero_of_notMem_closure hz]

/-- `S ⊠ T` vanishes on the tests supported off `supp S × N`. -/
private theorem isVanishingOn_externalTensorProduct_of_left (S : BundleTest I F V →L_c[ℝ] A)
    (T : BundleTest J F' W →L_c[ℝ] A) :
    IsVanishingOn (externalTensorProduct S T) ((dsupport S)ᶜ ×ˢ univ) := by
  refine isVanishingOn_iff.2 fun Φ hΦ ↦ ?_
  obtain ⟨ρ, hρ1, hρS⟩ := exists_eventually_eq_one_smulLeftDualCLM_eq_zero S
    (Φ.isCompact_tsupport.image continuous_fst) (image_subset_iff.2 fun _ hz ↦ (hΦ hz).1)
  rw [externalTensorProduct_apply_eq_of_eqOn S T (ρ := ρ) (σ := 1) fun z hz ↦ by
    simp [hρ1.self_of_nhdsSet _ (mem_image_of_mem _ hz)]]
  simp [hρS]

/-- `S ⊠ T` vanishes on the tests supported off `M × supp T`. -/
private theorem isVanishingOn_externalTensorProduct_of_right (S : BundleTest I F V →L_c[ℝ] A)
    (T : BundleTest J F' W →L_c[ℝ] A) :
    IsVanishingOn (externalTensorProduct S T) (univ ×ˢ (dsupport T)ᶜ) := by
  refine isVanishingOn_iff.2 fun Φ hΦ ↦ ?_
  obtain ⟨σ, hσ1, hσT⟩ := exists_eventually_eq_one_smulLeftDualCLM_eq_zero T
    (Φ.isCompact_tsupport.image continuous_snd) (image_subset_iff.2 fun _ hz ↦ (hΦ hz).2)
  rw [externalTensorProduct_apply_eq_of_eqOn S T (ρ := 1) (σ := σ) fun z hz ↦ by
    simp [hσ1.self_of_nhdsSet _ (mem_image_of_mem _ hz)]]
  simp [hσT]

/-- **The support of an external tensor product** lies in the product of the supports:
`supp (S ⊠ T) ⊆ supp S × supp T`. -/
theorem dsupport_externalTensorProduct_subset (S : BundleTest I F V →L_c[ℝ] A)
    (T : BundleTest J F' W →L_c[ℝ] A) :
    dsupport (externalTensorProduct S T) ⊆ dsupport S ×ˢ dsupport T := by
  intro z hz
  by_contra h
  rcases not_and_or.1 h with h | h
  · exact notMem_dsupport_iff.2 ⟨_, (isClosed_dsupport S).isOpen_compl.prod isOpen_univ,
      ⟨h, mem_univ _⟩, isVanishingOn_externalTensorProduct_of_left S T⟩ hz
  · exact notMem_dsupport_iff.2 ⟨_, isOpen_univ.prod (isClosed_dsupport T).isOpen_compl,
      ⟨mem_univ _, h⟩, isVanishingOn_externalTensorProduct_of_right S T⟩ hz

/-- **The support of an external tensor product** is the product of the supports,
`supp (S ⊠ T) = supp S × supp T`, when `A` has no zero divisors. -/
theorem dsupport_externalTensorProduct [NoZeroDivisors A] (S : BundleTest I F V →L_c[ℝ] A)
    (T : BundleTest J F' W →L_c[ℝ] A) :
    dsupport (externalTensorProduct S T) = dsupport S ×ˢ dsupport T := by
  refine (dsupport_externalTensorProduct_subset S T).antisymm fun z hz ↦ ?_
  by_contra hzST
  obtain ⟨U, hU, hzU, hSTU⟩ := notMem_dsupport_iff.1 hzST
  obtain ⟨U₁, U₂, hU₁, hU₂, hzU₁, hzU₂, hU₁₂⟩ := isOpen_prod_iff.1 hU z.1 z.2 hzU
  -- Tests supported in `U₁` and in `U₂` on which `S` and `T` do not vanish.
  obtain ⟨s, hsU, hs⟩ :
      ∃ s : BundleTest I F V, closure {x | s x ≠ 0} ⊆ U₁ ∧ S s ≠ 0 := by
    by_contra! h
    exact notMem_dsupport_iff.2 ⟨U₁, hU₁, hzU₁, isVanishingOn_iff.2 h⟩ hz.1
  obtain ⟨t, htU, ht⟩ :
      ∃ t : BundleTest J F' W, closure {y | t y ≠ 0} ⊆ U₂ ∧ T t ≠ 0 := by
    by_contra! h
    exact notMem_dsupport_iff.2 ⟨U₂, hU₂, hzU₂, isVanishingOn_iff.2 h⟩ hz.2
  have h := isVanishingOn_iff.1 hSTU (s.externalTensor t)
    ((tsupport_externalTensor_subset s t).trans ((prod_mono hsU htU).trans hU₁₂))
  rw [externalTensorProduct_externalTensor] at h
  exact mul_ne_zero hs ht h

end TauCeti.BundleTest
