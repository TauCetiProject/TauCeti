/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Basic

/-!
# Base change of the points with their Galois action

Let `A` be a Hopf algebra over `k`, with affine group `G = Spec A`, let `K` be a `k`-algebra and let
`τ : L →ₐ[k] M` be a homomorphism into a `K`-algebra `M`. A point of `G` over `L` gives a point of
`G_K = Spec (K ⊗[k] A)` over `M`. This is the coefficient map of the restriction maps
`H¹(k, G) → H¹(K, G_K)`.

## Main definitions

* `TauCeti.GaloisPoints.baseChange`: the homomorphism `G(L) → G_K(M)` along `τ`.

## Main results

* `TauCeti.GaloisPoints.baseChange_smul`: the homomorphism is equivariant for automorphisms that `τ`
  intertwines.
* `TauCeti.GaloisPoints.baseChange_comp_algEquiv`: the change of `τ` by an automorphism of `L`.
* `TauCeti.GaloisPoints.map_baseChange`: the homomorphism is natural in `G`.
-/

public section

open TensorProduct WithConv

namespace TauCeti.GaloisPoints

variable {k : Type*} (K : Type*) (A : Type*) {L M : Type*} [CommSemiring k] [CommSemiring K]
  [Algebra k K] [Semiring A] [_root_.HopfAlgebra k A] [CommSemiring L] [Algebra k L]
  [CommSemiring M] [Algebra k M] [Algebra K M] [IsScalarTower k K M]

/-- The homomorphism `G(L) → G_K(M)` for `G = Spec A` and `τ : L →ₐ[k] M`. -/
noncomputable def baseChange (τ : L →ₐ[k] M) :
    GaloisPoints k A L →ₜ* GaloisPoints K (K ⊗[k] A) M where
  toMonoidHom := (equiv K (K ⊗[k] A) M).toMonoidHom.comp <|
    AlgHom.baseChangePointsMulEquiv.toMonoidHom.comp <|
      (AlgHom.mapValue τ).comp (equiv k A L).symm.toMonoidHom
  continuous_toFun := continuous_of_discreteTopology

variable {A}

/-- The base change of a point `x` sends `c ⊗ a` to `c • τ (x a)`. -/
@[simp]
theorem equiv_symm_baseChange_tmul (τ : L →ₐ[k] M) (x : GaloisPoints k A L) (c : K) (a : A) :
    ((equiv K (K ⊗[k] A) M).symm (baseChange K A τ x)).ofConv (c ⊗ₜ a) =
      c • τ (((equiv k A L).symm x).ofConv a) := by
  have h : baseChange K A τ x = equiv K (K ⊗[k] A) M
      (AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue τ ((equiv k A L).symm x))) := rfl
  rw [h, MulEquiv.symm_apply_apply, AlgHom.baseChangePointsMulEquiv_apply_ofConv,
    AlgHom.liftEquiv_tmul, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]

/-- Two points of `G_K` are equal if they agree on the tensors `1 ⊗ a`. -/
theorem ext_one_tmul {x y : GaloisPoints K (K ⊗[k] A) M}
    (h : ∀ a : A, ((equiv K (K ⊗[k] A) M).symm x).ofConv (1 ⊗ₜ a) =
      ((equiv K (K ⊗[k] A) M).symm y).ofConv (1 ⊗ₜ a)) : x = y :=
  (equiv K (K ⊗[k] A) M).symm.injective <| WithConv.ext <|
    Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext h)

/-- The base change along `τ` is equivariant for automorphisms `σ` of `L` and `g` of `M` that `τ`
intertwines. -/
theorem baseChange_smul {τ : L →ₐ[k] M} {σ : L ≃ₐ[k] L} {g : M ≃ₐ[K] M}
    (h : ∀ x, g (τ x) = τ (σ x)) (x : GaloisPoints k A L) :
    baseChange K A τ (σ • x) = g • baseChange K A τ x :=
  ext_one_tmul K fun a ↦ by simp [h]

/-- The base change along `τ ∘ σ` is the base change along `τ` after the action of `σ`. -/
theorem baseChange_comp_algEquiv (τ : L →ₐ[k] M) (σ : L ≃ₐ[k] L) (x : GaloisPoints k A L) :
    baseChange K A (τ.comp (σ : L →ₐ[k] L)) x = baseChange K A τ (σ • x) :=
  ext_one_tmul K fun a ↦ by simp

/-- The base change is natural in the group. -/
theorem map_baseChange {B : Type*} [Semiring B] [_root_.HopfAlgebra k B] (φ : A →ₐc[k] B)
    (τ : L →ₐ[k] M) (x : GaloisPoints k B L) :
    map M (Bialgebra.TensorProduct.map (BialgHom.id K K) φ) (baseChange K B τ x) =
      baseChange K A τ (map L φ x) :=
  ext_one_tmul K fun a ↦ by simp

end TauCeti.GaloisPoints
