/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction

/-!
# Naturality of tensor duality

The canonical map `E* ⊗ F* → (E ⊗ F)*` commutes with precomposition in both variables.
In particular it transports the tensor product of transposed endomorphisms to the transpose
of their tensor product. This applies to grading operators as well as algebra actions.
Dually to a map `Δ : M → N₁ ⊗ N₂`, tensor duality gives the bilinear cup product
`a ∪ b = (a ⊗ b) ∘ Δ` of linear forms on `N₁` and on `N₂` (`LinearMap.cupProduct`), natural in
maps intertwining the diagonals (`LinearMap.cupProduct_comp_comp`).
Without any finiteness, the map is injective as soon as `F*` is free, in particular over a field
(`TensorProduct.dualDistrib_injective`). It is bijective when just the first module is
finite projective (`TensorProduct.dualDistrib_bijective_of_finite_projective_left`).
For finite projective modules it is Mathlib's equivalence
`TensorProduct.dualDistribEquiv`, and for linear isomorphisms `α` and `β` naturality reads:
pairing with dual factors transported by `α⁻¹` and `β⁻¹` is pairing after `(α ⊗ β)⁻¹`
(`TensorProduct.dualDistribEquiv_map_symm_dualMap_apply`).

For finite projective modules `L` and `M`, swapping the factors and identifying `L` with its
double dual gives the canonical isomorphism `L ⊗ M^* ≃ (M ⊗ L^*)^*`
(`TensorProduct.dualFlipEquiv`), which pairs `l ⊗ μ` with `m ⊗ θ` to `μ m * θ l`. It is natural
in both modules (`TensorProduct.dualFlipEquiv_congr`).
-/

public section

namespace LinearMap

open Module TensorProduct

variable {R E F E' F' : Type*} [CommSemiring R]
  [AddCommMonoid E] [Module R E] [AddCommMonoid F] [Module R F]
  [AddCommMonoid E'] [Module R E'] [AddCommMonoid F'] [Module R F']

/-- Tensor duality is contravariantly natural in both module variables. No finiteness or
projectivity is needed for the canonical map to intertwine precomposition. -/
theorem dualDistrib_comp_map_dualMap (f : E →ₗ[R] E') (g : F →ₗ[R] F') :
    dualDistrib R E F ∘ₗ map f.dualMap g.dualMap =
      (map f g).dualMap ∘ₗ dualDistrib R E' F' := by
  ext φ ψ e w
  simp

/-- **The cup product along `Δ`.** For a linear map `Δ : M → N₁ ⊗ N₂`, the `R`-bilinear product
of linear forms `a ∪ b = (a ⊗ b) ∘ Δ` on `N₁` and on `N₂`, a linear form on `M`, through the
evaluation `TensorProduct.dualDistrib` of `a ⊗ b` on tensors. Dual to a diagonal of chain
complexes, it is a cup product of cochains. -/
noncomputable def cupProduct {M N₁ N₂ : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N₁]
    [Module R N₁] [AddCommMonoid N₂] [Module R N₂] (Δ : M →ₗ[R] N₁ ⊗[R] N₂) :
    (N₁ →ₗ[R] R) →ₗ[R] (N₂ →ₗ[R] R) →ₗ[R] M →ₗ[R] R :=
  (TensorProduct.mk R _ _).compr₂ (Δ.dualMap ∘ₗ TensorProduct.dualDistrib R _ _)

/-- The cup product `a ∪ b` along `Δ` is `μ ∘ (a ⊗ b) ∘ Δ`, for the multiplication `μ` of `R`. -/
theorem cupProduct_apply {M N₁ N₂ : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N₁]
    [Module R N₁] [AddCommMonoid N₂] [Module R N₂] (Δ : M →ₗ[R] N₁ ⊗[R] N₂) (a : N₁ →ₗ[R] R)
    (b : N₂ →ₗ[R] R) :
    Δ.cupProduct a b = mul' R R ∘ₗ TensorProduct.map a b ∘ₗ Δ := by
  have h : TensorProduct.dualDistrib R _ _ (a ⊗ₜ b) = mul' R R ∘ₗ TensorProduct.map a b :=
    TensorProduct.ext' fun _ _ ↦ by simp
  rw [cupProduct, compr₂_apply, TensorProduct.mk_apply, comp_apply, h, dualMap_apply',
    comp_assoc]

/-- **The cup product with a linear form on the left.** For a linear form `ε` on `N₁`, the cup
product `ε ∪ b` along `Δ` is `b` composed with `(ε ⊗ 1) ∘ Δ : M → R ⊗ N₂ ≃ N₂`. In particular `ε`
is a left unit for the cup product when `(ε ⊗ 1) ∘ Δ` is the identity, a left counit law for
`Δ`. -/
theorem cupProduct_apply_eq_comp_lid_rTensor {M N₁ N₂ : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂] (Δ : M →ₗ[R] N₁ ⊗[R] N₂)
    (ε : N₁ →ₗ[R] R) (b : N₂ →ₗ[R] R) :
    Δ.cupProduct ε b = b ∘ₗ (TensorProduct.lid R N₂).toLinearMap ∘ₗ ε.rTensor N₂ ∘ₗ Δ := by
  have h : mul' R R ∘ₗ TensorProduct.map ε b =
      b ∘ₗ (TensorProduct.lid R N₂).toLinearMap ∘ₗ ε.rTensor N₂ :=
    TensorProduct.ext' fun _ _ ↦ by simp
  rw [cupProduct_apply, ← comp_assoc, h, comp_assoc, comp_assoc]

/-- **The cup product with a linear form on the right.** For a linear form `ε` on `N₂`, the cup
product `a ∪ ε` along `Δ` is `a` composed with `(1 ⊗ ε) ∘ Δ : M → N₁ ⊗ R ≃ N₁`. In particular `ε`
is a right unit for the cup product when `(1 ⊗ ε) ∘ Δ` is the identity, a right counit law for
`Δ`. -/
theorem cupProduct_apply_eq_comp_rid_lTensor {M N₁ N₂ : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂] (Δ : M →ₗ[R] N₁ ⊗[R] N₂)
    (a : N₁ →ₗ[R] R) (ε : N₂ →ₗ[R] R) :
    Δ.cupProduct a ε = a ∘ₗ (TensorProduct.rid R N₁).toLinearMap ∘ₗ ε.lTensor N₁ ∘ₗ Δ := by
  have h : mul' R R ∘ₗ TensorProduct.map a ε =
      a ∘ₗ (TensorProduct.rid R N₁).toLinearMap ∘ₗ ε.lTensor N₁ :=
    TensorProduct.ext' fun _ _ ↦ by simp [mul_comm]
  rw [cupProduct_apply, ← comp_assoc, h, comp_assoc, comp_assoc]

/-- **Naturality of the cup product.** If linear maps `g₀`, `g₁` and `g₂` intertwine two diagonals,
`(g₁ ⊗ g₂) ∘ Δ = Δ' ∘ g₀`, then the cup product along `Δ` of linear forms pulled back along `g₁`
and `g₂` is the pullback along `g₀` of their cup product along `Δ'`. -/
theorem cupProduct_comp_comp {M N₁ N₂ M' N₁' N₂' : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂] [AddCommMonoid M']
    [Module R M'] [AddCommMonoid N₁'] [Module R N₁'] [AddCommMonoid N₂'] [Module R N₂']
    {Δ : M →ₗ[R] N₁ ⊗[R] N₂} {Δ' : M' →ₗ[R] N₁' ⊗[R] N₂'} {g₀ : M →ₗ[R] M'} {g₁ : N₁ →ₗ[R] N₁'}
    {g₂ : N₂ →ₗ[R] N₂'} (h : TensorProduct.map g₁ g₂ ∘ₗ Δ = Δ' ∘ₗ g₀) (a : N₁' →ₗ[R] R)
    (b : N₂' →ₗ[R] R) :
    Δ.cupProduct (a ∘ₗ g₁) (b ∘ₗ g₂) = Δ'.cupProduct a b ∘ₗ g₀ := by
  rw [cupProduct_apply, cupProduct_apply, TensorProduct.map_comp, comp_assoc, comp_assoc, h,
    comp_assoc]

end LinearMap

namespace TensorProduct

open Module

section Naturality

variable {R E F E' F' : Type*} [CommSemiring R]
  [AddCommMonoid E] [Module R E] [AddCommMonoid F] [Module R F]
  [AddCommMonoid E'] [Module R E'] [AddCommMonoid F'] [Module R F']
  [Module.Finite R E] [Projective R E] [Module.Finite R F] [Projective R F]
  [Module.Finite R E'] [Projective R E'] [Module.Finite R F'] [Projective R F']

/-- Pairing through `dualDistribEquiv` with dual factors transported by the inverses of linear
isomorphisms `α` and `β` is pairing after the inverse of `α ⊗ β`. This is the pointwise form of
`LinearMap.dualDistrib_comp_map_dualMap` for `α⁻¹` and `β⁻¹`. -/
theorem dualDistribEquiv_map_symm_dualMap_apply (α : E ≃ₗ[R] E') (β : F ≃ₗ[R] F')
    (ψ : Dual R E ⊗[R] Dual R F) (t : E' ⊗[R] F') :
    dualDistribEquiv R E' F' (map α.symm.dualMap.toLinearMap β.symm.dualMap.toLinearMap ψ) t =
      dualDistribEquiv R E F ψ ((congr α β).symm.toLinearMap t) := by
  have hα : α.symm.dualMap.toLinearMap = α.symm.toLinearMap.dualMap := by ext; simp
  have hβ : β.symm.dualMap.toLinearMap = β.symm.toLinearMap.dualMap := by ext; simp
  simpa only [← toLinearMap_dualDistribEquiv, LinearEquiv.coe_toLinearMap, LinearMap.comp_apply,
    LinearMap.dualMap_apply, congr_symm, toLinearMap_congr, hα, hβ] using
    congr($(LinearMap.dualDistrib_comp_map_dualMap α.symm.toLinearMap β.symm.toLinearMap) ψ t)

end Naturality

section Injectivity

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The canonical tensor pairing identifies the tensor product of the duals with the dual of
the tensor product when only the first factor is finite projective. -/
theorem dualDistrib_bijective_of_finite_projective_left [Module.Finite R M] [Projective R M] :
    Function.Bijective (dualDistrib R M N) := by
  let e := dualTensorHomEquiv R M (Dual R N) ≪≫ₗ TensorProduct.lift.equiv (.id R) M N R
  have he : dualDistrib R M N = e.toLinearMap := by
    ext f g a b
    simp [e, dualDistrib_apply, dualTensorHomEquiv_tmul]
  rw [he]
  exact e.bijective

/-- Tensor duality `M^* ⊗ N^* → (M ⊗ N)^*` is injective when `N^*` is free, for instance over a
field, with no finiteness assumption on `M` or `N`. -/
theorem dualDistrib_injective [Module.Free R (Dual R N)] :
    Function.Injective (dualDistrib R M N) := by
  classical
  let 𝒞 := Module.Free.chooseBasis R (Dual R N)
  -- The coordinates of `t` in the basis `𝒞` of the right factor are read off from the
  -- functionals `n ↦ dualDistrib t (m ⊗ n)`.
  have key (t : Dual R M ⊗[R] Dual R N) (m : M) (j) :
      𝒞.repr (dualDistrib R M N t ∘ₗ TensorProduct.mk R M N m) j =
        equivFinsuppOfBasisRight 𝒞 t j m := by
    induction t using TensorProduct.inductionOn with
    | tmul f g =>
      have : dualDistrib R M N (f ⊗ₜ g) ∘ₗ TensorProduct.mk R M N m = f m • g := by
        ext n; simp
      simp [this, mul_comm]
    | add s t hs ht => simp [LinearMap.add_comp, hs, ht]
  intro s t h
  apply (equivFinsuppOfBasisRight 𝒞).injective
  ext j m
  rw [← key, ← key, h]

end Injectivity

section DualFlip

variable (R L M : Type*) [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
  [Module.Finite R L] [Projective R L] [Module.Finite R M] [Projective R M]

/-- The canonical isomorphism `L ⊗ M^* ≃ (M ⊗ L^*)^*` of finite projective modules, pairing
`l ⊗ μ` with `m ⊗ θ` to `μ m * θ l`. -/
noncomputable def dualFlipEquiv : L ⊗[R] Dual R M ≃ₗ[R] Dual R (M ⊗[R] Dual R L) :=
  TensorProduct.comm R L (Dual R M) ≪≫ₗ (evalEquiv R L).lTensor (Dual R M) ≪≫ₗ
    dualDistribEquiv R M (Dual R L)

variable {R L M}

/-- `TensorProduct.dualFlipEquiv` pairs `l ⊗ μ` with `m ⊗ θ` to `μ m * θ l`. -/
@[simp]
theorem dualFlipEquiv_tmul_tmul (l : L) (μ : Dual R M) (m : M) (θ : Dual R L) :
    dualFlipEquiv R L M (l ⊗ₜ μ) (m ⊗ₜ θ) = μ m * θ l := by
  simp [dualFlipEquiv, mul_comm]

/-- `TensorProduct.dualFlipEquiv` is natural in both modules: transporting `L ⊗ M^*` along linear
isomorphisms `eL : L ≃ L'` and `eM : M ≃ M'` corresponds to transporting `(M ⊗ L^*)^*` along the
inverse transpose of the induced isomorphism `M ⊗ L^* ≃ M' ⊗ L'^*`. -/
theorem dualFlipEquiv_congr {L' M' : Type*} [AddCommGroup L'] [Module R L'] [AddCommGroup M']
    [Module R M'] [Module.Finite R L'] [Projective R L'] [Module.Finite R M'] [Projective R M']
    (eL : L ≃ₗ[R] L') (eM : M ≃ₗ[R] M') (t : L ⊗[R] Dual R M) :
    dualFlipEquiv R L' M' (congr eL eM.symm.dualMap t) =
      (congr eM eL.symm.dualMap).symm.dualMap (dualFlipEquiv R L M t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul l μ =>
    refine TensorProduct.ext' fun m θ ↦ ?_
    simp [LinearEquiv.dualMap_symm]

end DualFlip

end TensorProduct
