/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExternalTensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.DifferentialOperator
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The rough Laplacian of an external tensor product

Let `M` and `N` be Riemannian manifolds, give `M × N` the product metric, and let `∇¹` and `∇²` be
smooth connections on vector bundles `V` over `M` and `W` over `N`. This file proves that the rough
Laplacian of the external tensor product connection `∇¹ ⊠ ∇²` on `V ⊠ W`
(`CovariantDerivative.externalTensor`), for the Levi-Civita connection of the product metric, is
the sum of the rough Laplacians of the factors:

`∇*∇ (s ⊗ t) = (∇*∇ s) ⊗ t + s ⊗ (∇*∇ t)`

for smooth sections `s` of `V` and `t` of `W`
(`CovariantDerivative.roughLaplacian_externalTensor_tmul`). That is,
`∇*∇_{V ⊠ W} = ∇*∇_V ⊗ 1 + 1 ⊗ ∇*∇_W` on the sections `s ⊗ t`. In particular a product of
eigensections with eigenvalues `λ` and `μ` is an eigensection with eigenvalue `λ + μ`
(`CovariantDerivative.roughLaplacian_externalTensor_tmul_of_eq_smul`), and for smooth sections
`s ⊗ t` is a smooth eigensection
(`CovariantDerivative.smoothRoughLaplacian_externalTensor_of_eq_smul`).

The second covariant derivative of `s ⊗ t` on tangent vectors of one factor is the second
covariant derivative of that factor tensored with the other section
(`CovariantDerivative.secondCovariantDerivative_externalTensor_tmul_mk_zero`,
`CovariantDerivative.secondCovariantDerivative_externalTensor_tmul_zero_mk`): along `M`, the
connection `∇¹ ⊠ ∇²` differentiates only `s`
(`CovariantDerivative.externalTensor_tmul_apply_mk_zero`),
and the Levi-Civita connection of the product metric differentiates a field `(Y, 0)` along
`(v, 0)` as the Levi-Civita connection of `M`
(`TauCeti.Manifold.leviCivitaConnection_prodVectorField_mk_zero`). The rough Laplacian is the
trace in an orthonormal basis of `T(M × N)` made of orthonormal bases of the two factors. This is
the bundle analogue of the splitting of the Laplace–Beltrami operator of a product metric,
`TauCeti.Manifold.laplaceBeltrami_prod`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9
  (the external product of elliptic operators).
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 4
  (the second covariant derivative) and Chapter 5 (the Levi-Civita connection).
-/

public section

open Bundle FiberBundle TauCeti TauCeti.Manifold
open scoped ContDiff Manifold TensorProduct TauCeti

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)]
  [∀ y, TopologicalSpace (W y)] [∀ y, IsTopologicalAddGroup (W y)]
  [∀ y, ContinuousSMul ℝ (W y)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  {s : Π x : M, V x} {t : Π y : N, W y}

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 E' (fun y : N ↦ TangentSpace J y)]
  [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W J]
  (cov₁ : CovariantDerivative I F V) (cov₂ : CovariantDerivative J G W)
  [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]

/-- **The second covariant derivative of `s ⊗ t` along the first factor**, for the external tensor
product connection and the Levi-Civita connection of the product metric:
`∇²(s ⊗ t)((v, 0), (w, 0)) = ∇²s(v, w) ⊗ t`. -/
theorem secondCovariantDerivative_externalTensor_tmul_mk_zero (hs : CMDiff ∞ (T% s))
    (ht : CMDiff ∞ (T% t)) (p : M × N) (v w : TangentSpace I p.1) :
    (cov₁.externalTensor cov₂).secondCovariantDerivative
        (leviCivitaConnection (I.prod J) (M × N))
        (fun q ↦ (s q.1 ⊗ₜ[ℝ] t q.2 : ExternalTensor ℝ V W q)) p
        ((v, 0) : TangentSpace I p.1 × TangentSpace J p.2)
        ((w, 0) : TangentSpace I p.1 × TangentSpace J p.2) =
      (cov₁.secondCovariantDerivative (leviCivitaConnection I M) s p.1 v w ⊗ₜ[ℝ] t p.2 :
        ExternalTensor ℝ V W p) := by
  have hσ := ExternalTensor.contMDiff_totalSpace_tmul hs ht
  -- Extend `w` to a smooth field `Y` on `M`, and `(w, 0)` to the product field `(Y, 0)`.
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  let Z : Π y : N, TangentSpace J y := fun _ ↦ 0
  have hZ : CMDiff ∞ (T% Z) := contMDiff_zeroSection ℝ (TangentSpace J : N → Type _)
  have hYZ (q : M × N) :
      prodVectorField Y Z q = ((Y q.1, 0) : TangentSpace I q.1 × TangentSpace J q.2) :=
    Prod.ext (prodVectorField_fst Y Z q) (prodVectorField_snd Y Z q)
  have hs₁ : CMDiff ∞ (T% (fun x ↦ cov₁ s x (Y x))) := cov₁.contMDiff_apply hY (by simpa using hs)
  -- `∇²(s ⊗ t)((v, 0), (Y, 0)) = ∇_(v, 0) ∇_(Y, 0) (s ⊗ t) - ∇_{∇_(v, 0) (Y, 0)} (s ⊗ t)`, and
  -- along `(u, 0)` only `s` is differentiated.
  have hYZσ : (fun q ↦ cov₁.externalTensor cov₂
      (fun q ↦ (s q.1 ⊗ₜ[ℝ] t q.2 : ExternalTensor ℝ V W q)) q (prodVectorField Y Z q)) =
      fun q ↦ (cov₁ s q.1 (Y q.1) ⊗ₜ[ℝ] t q.2 : ExternalTensor ℝ V W q) :=
    funext fun q ↦ (congrArg (cov₁.externalTensor cov₂ _ q) (hYZ q)).trans
      (cov₁.externalTensor_tmul_apply_mk_zero cov₂ (hs.mdifferentiableAt (by simp))
        (ht.mdifferentiableAt (by simp)) _)
  -- The first term: `∇_(v, 0) ∇_(Y, 0) (s ⊗ t) = ∇_v ∇_Y s ⊗ t`.
  have h₁ : cov₁.externalTensor cov₂ (fun q ↦ cov₁.externalTensor cov₂
      (fun q ↦ (s q.1 ⊗ₜ[ℝ] t q.2 : ExternalTensor ℝ V W q)) q (prodVectorField Y Z q)) p
        ((v, 0) : TangentSpace I p.1 × TangentSpace J p.2) =
      (cov₁ (fun x ↦ cov₁ s x (Y x)) p.1 v ⊗ₜ[ℝ] t p.2 : ExternalTensor ℝ V W p) := by
    rw [hYZσ, cov₁.externalTensor_tmul_apply_mk_zero cov₂ (hs₁.mdifferentiableAt (by simp))
      (ht.mdifferentiableAt (by simp))]
  -- The correction term: `∇_{∇_(v, 0) (Y, 0)} (s ⊗ t) = ∇_{∇_v Y} s ⊗ t`.
  have h₂ : cov₁.externalTensor cov₂ (fun q ↦ (s q.1 ⊗ₜ[ℝ] t q.2 : ExternalTensor ℝ V W q)) p
        (leviCivitaConnection (I.prod J) (M × N) (prodVectorField Y Z) p
          ((v, 0) : TangentSpace I p.1 × TangentSpace J p.2)) =
      (cov₁ s p.1 (leviCivitaConnection I M Y p.1 v) ⊗ₜ[ℝ] t p.2 : ExternalTensor ℝ V W p) := by
    rw [leviCivitaConnection_prodVectorField_mk_zero (hY.mdifferentiableAt (by simp))
        (hZ.mdifferentiableAt (by simp)),
      cov₁.externalTensor_tmul_apply_mk_zero cov₂ (hs.mdifferentiableAt (by simp))
        (ht.mdifferentiableAt (by simp))]
  rw [← hYZ p, secondCovariantDerivative_apply _ _ hσ p (contMDiff_prodVectorField hY hZ)
      (((v, 0) : TangentSpace I p.1 × TangentSpace J p.2)), h₁, h₂,
    secondCovariantDerivative_apply cov₁ _ hs p.1 hY v, ExternalTensor.sub_tmul]

/-- **The second covariant derivative of `s ⊗ t` along the second factor**, for the external tensor
product connection and the Levi-Civita connection of the product metric:
`∇²(s ⊗ t)((0, v), (0, w)) = s ⊗ ∇²t(v, w)`. -/
theorem secondCovariantDerivative_externalTensor_tmul_zero_mk (hs : CMDiff ∞ (T% s))
    (ht : CMDiff ∞ (T% t)) (p : M × N) (v w : TangentSpace J p.2) :
    (cov₁.externalTensor cov₂).secondCovariantDerivative
        (leviCivitaConnection (I.prod J) (M × N))
        (fun q ↦ (s q.1 ⊗ₜ[ℝ] t q.2 : ExternalTensor ℝ V W q)) p
        ((0, v) : TangentSpace I p.1 × TangentSpace J p.2)
        ((0, w) : TangentSpace I p.1 × TangentSpace J p.2) =
      (s p.1 ⊗ₜ[ℝ] cov₂.secondCovariantDerivative (leviCivitaConnection J N) t p.2 v w :
        ExternalTensor ℝ V W p) := by
  have hσ := ExternalTensor.contMDiff_totalSpace_tmul hs ht
  -- Extend `w` to a smooth field `Y` on `N`, and `(0, w)` to the product field `(0, Y)`.
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq J E' ∞ w
  let Z : Π x : M, TangentSpace I x := fun _ ↦ 0
  have hZ : CMDiff ∞ (T% Z) := contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)
  have hZY (q : M × N) :
      prodVectorField Z Y q = ((0, Y q.2) : TangentSpace I q.1 × TangentSpace J q.2) :=
    Prod.ext (prodVectorField_fst Z Y q) (prodVectorField_snd Z Y q)
  have ht₁ : CMDiff ∞ (T% (fun y ↦ cov₂ t y (Y y))) := cov₂.contMDiff_apply hY (by simpa using ht)
  -- As in `secondCovariantDerivative_externalTensor_tmul_mk_zero`, now along `(0, u)` only `t` is
  -- differentiated.
  have hZYσ : (fun q ↦ cov₁.externalTensor cov₂
      (fun q ↦ (s q.1 ⊗ₜ[ℝ] t q.2 : ExternalTensor ℝ V W q)) q (prodVectorField Z Y q)) =
      fun q ↦ (s q.1 ⊗ₜ[ℝ] cov₂ t q.2 (Y q.2) : ExternalTensor ℝ V W q) :=
    funext fun q ↦ (congrArg (cov₁.externalTensor cov₂ _ q) (hZY q)).trans
      (cov₁.externalTensor_tmul_apply_zero_mk cov₂ (hs.mdifferentiableAt (by simp))
        (ht.mdifferentiableAt (by simp)) _)
  -- The first term: `∇_(0, v) ∇_(0, Y) (s ⊗ t) = s ⊗ ∇_v ∇_Y t`.
  have h₁ : cov₁.externalTensor cov₂ (fun q ↦ cov₁.externalTensor cov₂
      (fun q ↦ (s q.1 ⊗ₜ[ℝ] t q.2 : ExternalTensor ℝ V W q)) q (prodVectorField Z Y q)) p
        ((0, v) : TangentSpace I p.1 × TangentSpace J p.2) =
      (s p.1 ⊗ₜ[ℝ] cov₂ (fun y ↦ cov₂ t y (Y y)) p.2 v : ExternalTensor ℝ V W p) := by
    rw [hZYσ, cov₁.externalTensor_tmul_apply_zero_mk cov₂ (hs.mdifferentiableAt (by simp))
      (ht₁.mdifferentiableAt (by simp))]
  -- The correction term: `∇_{∇_(0, v) (0, Y)} (s ⊗ t) = s ⊗ ∇_{∇_v Y} t`.
  have h₂ : cov₁.externalTensor cov₂ (fun q ↦ (s q.1 ⊗ₜ[ℝ] t q.2 : ExternalTensor ℝ V W q)) p
        (leviCivitaConnection (I.prod J) (M × N) (prodVectorField Z Y) p
          ((0, v) : TangentSpace I p.1 × TangentSpace J p.2)) =
      (s p.1 ⊗ₜ[ℝ] cov₂ t p.2 (leviCivitaConnection J N Y p.2 v) : ExternalTensor ℝ V W p) := by
    rw [leviCivitaConnection_prodVectorField_zero_mk (hZ.mdifferentiableAt (by simp))
        (hY.mdifferentiableAt (by simp)),
      cov₁.externalTensor_tmul_apply_zero_mk cov₂ (hs.mdifferentiableAt (by simp))
        (ht.mdifferentiableAt (by simp))]
  rw [← hZY p, secondCovariantDerivative_apply _ _ hσ p (contMDiff_prodVectorField hZ hY)
      (((0, v) : TangentSpace I p.1 × TangentSpace J p.2)), h₁, h₂,
    secondCovariantDerivative_apply cov₂ _ ht p.2 hY v, ExternalTensor.tmul_sub]

/-- **The rough Laplacian of an external tensor product** is the sum of the rough Laplacians of the
factors: for the external tensor product connection on `V ⊠ W` and the Levi-Civita connection of
the product metric on `M × N`, `∇*∇ (s ⊗ t) = (∇*∇ s) ⊗ t + s ⊗ (∇*∇ t)` for smooth sections `s`
of `V` and `t` of `W`. -/
theorem roughLaplacian_externalTensor_tmul (hs : CMDiff ∞ (T% s)) (ht : CMDiff ∞ (T% t))
    (p : M × N) :
    (cov₁.externalTensor cov₂).roughLaplacian (leviCivitaConnection (I.prod J) (M × N))
        (fun q ↦ (s q.1 ⊗ₜ[ℝ] t q.2 : ExternalTensor ℝ V W q)) p =
      (cov₁.roughLaplacian (leviCivitaConnection I M) s p.1 ⊗ₜ[ℝ] t p.2 :
        ExternalTensor ℝ V W p) +
      (s p.1 ⊗ₜ[ℝ] cov₂.roughLaplacian (leviCivitaConnection J N) t p.2 :
        ExternalTensor ℝ V W p) := by
  -- Orthonormal bases of the factors combine into an orthonormal basis of the product, whose
  -- vectors lie in one factor each.
  let b₁ := stdOrthonormalBasis ℝ (TangentSpace I p.1)
  let b₂ := stdOrthonormalBasis ℝ (TangentSpace J p.2)
  rw [roughLaplacian_eq_sum _ _ _ p ((b₁.prod b₂).map (tangentSpaceProdLinearIsometryEquiv p).symm),
    Fintype.sum_sum_type]
  simp only [OrthonormalBasis.map_apply, tangentSpaceProdLinearIsometryEquiv_symm_apply,
    OrthonormalBasis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    LinearMap.inl_apply, LinearMap.inr_apply, tangentSpaceProdEquiv_symm_apply,
    secondCovariantDerivative_externalTensor_tmul_mk_zero cov₁ cov₂ hs ht,
    secondCovariantDerivative_externalTensor_tmul_zero_mk cov₁ cov₂ hs ht]
  rw [neg_add, roughLaplacian_eq_sum cov₁ (leviCivitaConnection I M) s p.1 b₁,
    roughLaplacian_eq_sum cov₂ (leviCivitaConnection J N) t p.2 b₂, ExternalTensor.neg_tmul,
    ExternalTensor.tmul_neg]
  rw [ExternalTensor.sum_tmul, ExternalTensor.tmul_sum]

/-- **Products of eigensections are eigensections**: if `∇*∇ s = λ s` at `p.1` and `∇*∇ t = μ t` at
`p.2`, then `∇*∇ (s ⊗ t) = (λ + μ) (s ⊗ t)` at `p`, for the external tensor product connection and
the Levi-Civita connection of the product metric. -/
theorem roughLaplacian_externalTensor_tmul_of_eq_smul (hs : CMDiff ∞ (T% s))
    (ht : CMDiff ∞ (T% t)) {p : M × N} {lam mu : ℝ}
    (hs' : cov₁.roughLaplacian (leviCivitaConnection I M) s p.1 = lam • s p.1)
    (ht' : cov₂.roughLaplacian (leviCivitaConnection J N) t p.2 = mu • t p.2) :
    (cov₁.externalTensor cov₂).roughLaplacian (leviCivitaConnection (I.prod J) (M × N))
        (fun q ↦ (s q.1 ⊗ₜ[ℝ] t q.2 : ExternalTensor ℝ V W q)) p =
      (lam + mu) • (s p.1 ⊗ₜ[ℝ] t p.2 : ExternalTensor ℝ V W p) := by
  rw [roughLaplacian_externalTensor_tmul cov₁ cov₂ hs ht p, hs', ht', add_smul,
    ExternalTensor.smul_tmul', ExternalTensor.tmul_smul]

end CovariantDerivative

/-! ### Smooth eigensections -/

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)]
  [∀ y, TopologicalSpace (W y)] [∀ y, IsTopologicalAddGroup (W y)]
  [∀ y, ContinuousSMul ℝ (W y)]
  [FiberBundle G W] [VectorBundle ℝ G W]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun y : N ↦ TangentSpace J y)]
  [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W J]
  (cov₁ : CovariantDerivative I F V) (cov₂ : CovariantDerivative J G W)
  [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]

/-- **Products of smooth eigensections are smooth eigensections**: if `∇*∇ s = λ s` and
`∇*∇ t = μ t` for smooth sections `s` of `V` and `t` of `W`, then `∇*∇ (s ⊗ t) = (λ + μ) (s ⊗ t)`
for the external tensor product connection on `V ⊠ W` and the Levi-Civita connection of the
product metric. -/
theorem smoothRoughLaplacian_externalTensor_of_eq_smul {s : Cₛ^∞⟮I; F, V⟯}
    {t : Cₛ^∞⟮J; G, W⟯} {lam mu : ℝ}
    (hs : cov₁.smoothRoughLaplacian (leviCivitaConnection I M) s = lam • s)
    (ht : cov₂.smoothRoughLaplacian (leviCivitaConnection J N) t = mu • t) :
    (cov₁.externalTensor cov₂).smoothRoughLaplacian (leviCivitaConnection (I.prod J) (M × N))
        (s.externalTensor t) = (lam + mu) • s.externalTensor t :=
  ContMDiffSection.ext fun p ↦ by
    have hs' := congr($hs p.1)
    have ht' := congr($ht p.2)
    simp only [smoothRoughLaplacian_apply, ContMDiffSection.coe_smul, Pi.smul_apply] at hs' ht'
    have hst : ⇑(s.externalTensor t) = fun q ↦ (s q.1 ⊗ₜ[ℝ] t q.2 : ExternalTensor ℝ V W q) :=
      funext (ContMDiffSection.externalTensor_apply s t)
    simpa [hst] using roughLaplacian_externalTensor_tmul_of_eq_smul cov₁ cov₂ s.contMDiff
      t.contMDiff hs' ht'

end CovariantDerivative
