/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExternalTensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# The rough Laplacian of an external tensor product

Let `M` and `N` be Riemannian manifolds, and give `M × N` the product metric and its Levi-Civita
connection. For smooth connections `∇^V` on `V → M` and `∇^W` on `W → N`, the external product
connection `∇^V ⊠ ∇^W` on `V ⊠ W` (`CovariantDerivative.externalTensor`) has a second covariant
derivative which, on vectors tangent to one factor, only sees that factor: on the pure tensor
`s ⊠ t : (x, y) ↦ s x ⊗ t y` of smooth sections,

`∇²(s ⊠ t)((u, 0), (w, 0)) = ∇²s(u, w) ⊗ t y`, `∇²(s ⊠ t)((0, u), (0, w)) = s x ⊗ ∇²t(u, w)`

(`CovariantDerivative.secondCovariantDerivative_externalTensor_prod_mk_zero`,
`CovariantDerivative.secondCovariantDerivative_externalTensor_prod_zero_mk`). Tracing over an
orthonormal basis of `T(M × N)` made of orthonormal bases of the two factors, the rough Laplacian
`∇*∇ = -tr ∇²` of `V ⊠ W` splits as `∇*∇ ⊗ 1 + 1 ⊗ ∇*∇`:

`∇*∇(s ⊠ t) = (∇*∇ s) ⊠ t + s ⊠ (∇*∇ t)`

(`CovariantDerivative.roughLaplacian_externalTensor_tmul`). For trivial line bundles with flat
connections this is the splitting `Δ_{M × N} = Δ_M ⊗ 1 + 1 ⊗ Δ_N` of the Laplace–Beltrami operator
(`TauCeti.Manifold.laplaceBeltrami_prod_mul`), whose proof this follows. In particular, pure
tensors of eigensections of the two rough Laplacians are eigensections of the rough Laplacian of
`V ⊠ W`, with the sum of the eigenvalues
(`CovariantDerivative.roughLaplacian_externalTensor_tmul_of_eq_smul`).

## Main results

* `CovariantDerivative.secondCovariantDerivative_externalTensor_prod_mk_zero`,
  `CovariantDerivative.secondCovariantDerivative_externalTensor_prod_zero_mk`: the second covariant
  derivative of `s ⊠ t` on vectors tangent to one factor.
* `CovariantDerivative.roughLaplacian_externalTensor_tmul`: the rough Laplacian of `s ⊠ t`.
* `CovariantDerivative.roughLaplacian_externalTensor_tmul_of_eq_smul`: pure tensors of
  eigensections are eigensections, with the sum of the eigenvalues.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 4
  (the second covariant derivative and the connection Laplacian) and Chapter 5 (the Levi-Civita
  connection of a product metric).
-/

public section

open Bundle TauCeti TauCeti.Manifold
open scoped Manifold ContDiff TensorProduct TauCeti

noncomputable section

namespace CovariantDerivative

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 EM (fun x : M ↦ TangentSpace I x)]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 EN (fun y : N ↦ TangentSpace J y)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W J]
  (covV : CovariantDerivative I F V) (covW : CovariantDerivative J G W)
  [ContMDiffCovariantDerivative covV ∞] [ContMDiffCovariantDerivative covW ∞]
  {s : Π x : M, V x} {t : Π y : N, W y}

/-- **The second covariant derivative of an external tensor product, on vectors tangent to the
first factor**, is the second covariant derivative of the first factor:
`∇²(s ⊠ t)((u, 0), (w, 0)) = ∇²s(u, w) ⊗ t y`. -/
theorem secondCovariantDerivative_externalTensor_prod_mk_zero (hs : CMDiff ∞ (T% s))
    (ht : CMDiff ∞ (T% t)) (p : M × N) (u w : TangentSpace I p.1) :
    (covV.externalTensor covW).secondCovariantDerivative (leviCivitaConnection (I.prod J) (M × N))
        (fun q ↦ (s q.1 ⊗ₜ[ℝ] t q.2 : ExternalTensor ℝ V W q)) p
        ((u, 0) : TangentSpace I p.1 × TangentSpace J p.2)
        ((w, 0) : TangentSpace I p.1 × TangentSpace J p.2) =
      (covV.secondCovariantDerivative (leviCivitaConnection I M) s p.1 u w ⊗ₜ[ℝ] t p.2 :
        ExternalTensor ℝ V W p) := by
  set σ : Π q : M × N, ExternalTensor ℝ V W q := fun q ↦ s q.1 ⊗ₜ[ℝ] t q.2
  have hσ : ContMDiff (I.prod J) ((I.prod J).prod 𝓘(ℝ, ProjectiveTensor ℝ F G)) ∞
      (fun q ↦ TotalSpace.mk' (ProjectiveTensor ℝ F G) (E := ExternalTensor ℝ V W) q (σ q)) := by
    simpa using (ContMDiffSection.externalTensor (⟨s, hs⟩ : Cₛ^∞⟮I; F, V⟯)
      (⟨t, ht⟩ : Cₛ^∞⟮J; G, W⟯)).contMDiff
  obtain ⟨X, -, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I EM ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I EM ∞ w
  set Z : Π y : N, TangentSpace J y := fun _ ↦ 0
  have hZ : CMDiff ∞ (T% Z) := contMDiff_zeroSection ℝ (TangentSpace J : N → Type _)
  have hsd (x : M) : MDiffAt (T% s) x := (hs x).mdifferentiableAt (by simp)
  have htd (y : N) : MDiffAt (T% t) y := (ht y).mdifferentiableAt (by simp)
  -- A field `(Y', 0)` is, at each point, the pair of its values.
  have hpair (Y' : Π x : M, TangentSpace I x) (q : M × N) :
      prodVectorField Y' Z q = ((Y' q.1, 0) : TangentSpace I q.1 × TangentSpace J q.2) :=
    Prod.ext (prodVectorField_fst Y' Z q) (prodVectorField_snd Y' Z q)
  -- Along `(Y', 0)`, the external product connection only differentiates the first factor.
  have hcov (Y' : Π x : M, TangentSpace I x) (q : M × N) :
      covV.externalTensor covW σ q (prodVectorField Y' Z q) =
        (covV s q.1 (Y' q.1) ⊗ₜ[ℝ] t q.2 : ExternalTensor ℝ V W q) := by
    rw [hpair]
    refine (externalTensor_tmul_apply covV covW (hsd q.1) (htd q.2) _ _).trans ?_
    rw [map_zero, TensorProduct.tmul_zero, add_zero]
    -- The two sides differ only in how the fibre `V q.1` of the pullback is presented.
    rfl
  have hs₁ : CMDiff ∞ (T% (fun x ↦ covV s x (Y x))) := covV.contMDiff_apply hY (by simpa using hs)
  have hcov₁ : covV.externalTensor covW (fun q ↦ covV.externalTensor covW σ q
      (prodVectorField Y Z q)) p (prodVectorField X Z p) =
        covV (fun x ↦ covV s x (Y x)) p.1 (X p.1) ⊗ₜ[ℝ] t p.2 := by
    rw [show (fun q ↦ covV.externalTensor covW σ q (prodVectorField Y Z q)) =
        fun q ↦ (covV s q.1 (Y q.1) ⊗ₜ[ℝ] t q.2 : ExternalTensor ℝ V W q) from funext (hcov Y),
      hpair]
    refine (externalTensor_tmul_apply covV covW ((hs₁ p.1).mdifferentiableAt (by simp))
      (htd p.2) _ _).trans ?_
    rw [map_zero, TensorProduct.tmul_zero, add_zero]
  -- The Levi-Civita connection of the product differentiates `(Y, 0)` factor by factor.
  have hT : leviCivitaConnection (I.prod J) (M × N) (prodVectorField Y Z) p
      (prodVectorField X Z p) =
        prodVectorField (fun x ↦ leviCivitaConnection I M Y x (X x)) Z p := by
    rw [leviCivitaConnection_prodVectorField ((hY p.1).mdifferentiableAt (by simp))
      ((hZ p.2).mdifferentiableAt (by simp)), show Z = 0 from rfl, CovariantDerivative.zero]
    rfl
  rw [← hpair X p, ← hpair Y p,
    secondCovariantDerivative_apply _ _ hσ p (contMDiff_prodVectorField hY hZ), hcov₁, hT, hcov,
    secondCovariantDerivative_apply covV _ hs p.1 hY]
  exact (TensorProduct.sub_tmul _ _ _).symm

/-- **The second covariant derivative of an external tensor product, on vectors tangent to the
second factor**, is the second covariant derivative of the second factor:
`∇²(s ⊠ t)((0, u), (0, w)) = s x ⊗ ∇²t(u, w)`. -/
theorem secondCovariantDerivative_externalTensor_prod_zero_mk (hs : CMDiff ∞ (T% s))
    (ht : CMDiff ∞ (T% t)) (p : M × N) (u w : TangentSpace J p.2) :
    (covV.externalTensor covW).secondCovariantDerivative (leviCivitaConnection (I.prod J) (M × N))
        (fun q ↦ (s q.1 ⊗ₜ[ℝ] t q.2 : ExternalTensor ℝ V W q)) p
        ((0, u) : TangentSpace I p.1 × TangentSpace J p.2)
        ((0, w) : TangentSpace I p.1 × TangentSpace J p.2) =
      (s p.1 ⊗ₜ[ℝ] covW.secondCovariantDerivative (leviCivitaConnection J N) t p.2 u w :
        ExternalTensor ℝ V W p) := by
  set σ : Π q : M × N, ExternalTensor ℝ V W q := fun q ↦ s q.1 ⊗ₜ[ℝ] t q.2
  have hσ : ContMDiff (I.prod J) ((I.prod J).prod 𝓘(ℝ, ProjectiveTensor ℝ F G)) ∞
      (fun q ↦ TotalSpace.mk' (ProjectiveTensor ℝ F G) (E := ExternalTensor ℝ V W) q (σ q)) := by
    simpa using (ContMDiffSection.externalTensor (⟨s, hs⟩ : Cₛ^∞⟮I; F, V⟯)
      (⟨t, ht⟩ : Cₛ^∞⟮J; G, W⟯)).contMDiff
  obtain ⟨X, -, rfl⟩ := FiberBundle.exists_contMDiff_section_eq J EN ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq J EN ∞ w
  set Z : Π x : M, TangentSpace I x := fun _ ↦ 0
  have hZ : CMDiff ∞ (T% Z) := contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)
  have hsd (x : M) : MDiffAt (T% s) x := (hs x).mdifferentiableAt (by simp)
  have htd (y : N) : MDiffAt (T% t) y := (ht y).mdifferentiableAt (by simp)
  -- A field `(0, Y')` is, at each point, the pair of its values.
  have hpair (Y' : Π y : N, TangentSpace J y) (q : M × N) :
      prodVectorField Z Y' q = ((0, Y' q.2) : TangentSpace I q.1 × TangentSpace J q.2) :=
    Prod.ext (prodVectorField_fst Z Y' q) (prodVectorField_snd Z Y' q)
  -- Along `(0, Y')`, the external product connection only differentiates the second factor.
  have hcov (Y' : Π y : N, TangentSpace J y) (q : M × N) :
      covV.externalTensor covW σ q (prodVectorField Z Y' q) =
        (s q.1 ⊗ₜ[ℝ] covW t q.2 (Y' q.2) : ExternalTensor ℝ V W q) := by
    rw [hpair]
    refine (externalTensor_tmul_apply covV covW (hsd q.1) (htd q.2) _ _).trans ?_
    rw [map_zero, TensorProduct.zero_tmul, zero_add]
    -- The two sides differ only in how the fibre `W q.2` of the pullback is presented.
    rfl
  have ht₁ : CMDiff ∞ (T% (fun y ↦ covW t y (Y y))) := covW.contMDiff_apply hY (by simpa using ht)
  have hcov₁ : covV.externalTensor covW (fun q ↦ covV.externalTensor covW σ q
      (prodVectorField Z Y q)) p (prodVectorField Z X p) =
        s p.1 ⊗ₜ[ℝ] covW (fun y ↦ covW t y (Y y)) p.2 (X p.2) := by
    rw [show (fun q ↦ covV.externalTensor covW σ q (prodVectorField Z Y q)) =
        fun q ↦ (s q.1 ⊗ₜ[ℝ] covW t q.2 (Y q.2) : ExternalTensor ℝ V W q) from funext (hcov Y),
      hpair]
    refine (externalTensor_tmul_apply covV covW (hsd p.1)
      ((ht₁ p.2).mdifferentiableAt (by simp)) _ _).trans ?_
    rw [map_zero, TensorProduct.zero_tmul, zero_add]
  -- The Levi-Civita connection of the product differentiates `(0, Y)` factor by factor.
  have hT : leviCivitaConnection (I.prod J) (M × N) (prodVectorField Z Y) p
      (prodVectorField Z X p) =
        prodVectorField Z (fun y ↦ leviCivitaConnection J N Y y (X y)) p := by
    rw [leviCivitaConnection_prodVectorField ((hZ p.1).mdifferentiableAt (by simp))
      ((hY p.2).mdifferentiableAt (by simp)), show Z = 0 from rfl, CovariantDerivative.zero]
    rfl
  rw [← hpair X p, ← hpair Y p,
    secondCovariantDerivative_apply _ _ hσ p (contMDiff_prodVectorField hZ hY), hcov₁, hT, hcov,
    secondCovariantDerivative_apply covW _ ht p.2 hY]
  exact (TensorProduct.tmul_sub _ _ _).symm

/-- **The rough Laplacian of an external tensor product** splits as `∇*∇ ⊗ 1 + 1 ⊗ ∇*∇`: for smooth
sections `s` of `V` and `t` of `W`, `∇*∇(s ⊠ t) = (∇*∇ s) ⊠ t + s ⊠ (∇*∇ t)`. The rough Laplacians
are those of the external product connection and of the connections on `V` and `W`, each traced
with the Levi-Civita connection of its base, and `M × N` carries the product metric. -/
theorem roughLaplacian_externalTensor_tmul (hs : CMDiff ∞ (T% s)) (ht : CMDiff ∞ (T% t))
    (p : M × N) :
    (covV.externalTensor covW).roughLaplacian (leviCivitaConnection (I.prod J) (M × N))
        (fun q ↦ (s q.1 ⊗ₜ[ℝ] t q.2 : ExternalTensor ℝ V W q)) p =
      (covV.roughLaplacian (leviCivitaConnection I M) s p.1 ⊗ₜ[ℝ] t p.2 :
          ExternalTensor ℝ V W p) +
        (s p.1 ⊗ₜ[ℝ] covW.roughLaplacian (leviCivitaConnection J N) t p.2 :
          ExternalTensor ℝ V W p) := by
  -- Orthonormal bases of the factors combine into an orthonormal basis of the product, whose
  -- vectors lie in one factor each.
  let b₁ := stdOrthonormalBasis ℝ (TangentSpace I p.1)
  let b₂ := stdOrthonormalBasis ℝ (TangentSpace J p.2)
  rw [roughLaplacian_eq_sum _ _ _ p ((b₁.prod b₂).map (tangentSpaceProdLinearIsometryEquiv p).symm),
    roughLaplacian_eq_sum _ _ _ p.1 b₁, roughLaplacian_eq_sum _ _ _ p.2 b₂, Fintype.sum_sum_type]
  simp only [OrthonormalBasis.map_apply, tangentSpaceProdLinearIsometryEquiv_symm_apply,
    OrthonormalBasis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    LinearMap.inl_apply, LinearMap.inr_apply, tangentSpaceProdEquiv_symm_apply,
    secondCovariantDerivative_externalTensor_prod_mk_zero covV covW hs ht,
    secondCovariantDerivative_externalTensor_prod_zero_mk covV covW hs ht]
  -- The remaining identity is linear algebra in `V p.1 ⊗ W p.2`, which is the fibre of `V ⊠ W`
  -- at `p` up to unfolding the pullback fibres.
  have key (a : Fin (Module.finrank ℝ (TangentSpace I p.1)) → V p.1)
      (b : Fin (Module.finrank ℝ (TangentSpace J p.2)) → W p.2) :
      -(∑ i, a i ⊗ₜ[ℝ] t p.2 + ∑ j, s p.1 ⊗ₜ[ℝ] b j) =
        (-∑ i, a i) ⊗ₜ[ℝ] t p.2 + s p.1 ⊗ₜ[ℝ] (-∑ j, b j) := by
    rw [TensorProduct.neg_tmul, TensorProduct.tmul_neg, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, neg_add]
  exact key _ _

/-- **Pure tensors of eigensections** of the rough Laplacians of `V` and `W` are eigensections of
the rough Laplacian of `V ⊠ W`, with the sum of the eigenvalues: if `∇*∇ s = λ s` and
`∇*∇ t = μ t`, then `∇*∇(s ⊠ t) = (λ + μ) (s ⊠ t)`. -/
theorem roughLaplacian_externalTensor_tmul_of_eq_smul (hs : CMDiff ∞ (T% s))
    (ht : CMDiff ∞ (T% t)) {lam mu : ℝ} (p : M × N)
    (hseig : covV.roughLaplacian (leviCivitaConnection I M) s p.1 = lam • s p.1)
    (hteig : covW.roughLaplacian (leviCivitaConnection J N) t p.2 = mu • t p.2) :
    (covV.externalTensor covW).roughLaplacian (leviCivitaConnection (I.prod J) (M × N))
        (fun q ↦ (s q.1 ⊗ₜ[ℝ] t q.2 : ExternalTensor ℝ V W q)) p =
      (lam + mu) • (s p.1 ⊗ₜ[ℝ] t p.2 : ExternalTensor ℝ V W p) := by
  rw [roughLaplacian_externalTensor_tmul covV covW hs ht, hseig, hteig]
  -- The remaining identity is linear algebra in `V p.1 ⊗ W p.2`, which is the fibre of `V ⊠ W`
  -- at `p` up to unfolding the pullback fibres.
  have key : (lam • s p.1) ⊗ₜ[ℝ] t p.2 + s p.1 ⊗ₜ[ℝ] (mu • t p.2) =
      (lam + mu) • (s p.1 ⊗ₜ[ℝ] t p.2) := by
    rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', add_smul]
  exact key

end CovariantDerivative
