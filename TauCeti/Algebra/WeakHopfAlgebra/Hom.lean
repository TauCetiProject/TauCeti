/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.Coalgebra.Convolution
public import TauCeti.Algebra.WeakBialgebra.Hom
public import TauCeti.Algebra.WeakHopfAlgebra.Basic

/-!
# Uniqueness of the antipode and morphisms of weak Hopf algebras

In the convolution semigroup of linear maps `A → A`, the antipode axioms of a weak Hopf algebra
read `id * S = ε_t`, `S * id = ε_s` and `S * id * S = S`. Associativity of convolution alone then
shows that these three equations determine `S`. Applying the same argument to the maps `φ ∘ S`
and `S ∘ φ` shows that every bialgebra morphism between weak Hopf algebras commutes with the
antipodes, so weak Hopf algebra morphisms are just bialgebra morphisms `A →ₐc[R] B`. Finally, a
weak Hopf structure transports along a bialgebra isomorphism.

## Main results

* `TauCeti.WeakHopfAlgebra.eq_antipode`: the antipode is the unique linear map satisfying the
  three antipode axioms.
* `TauCeti.WeakHopfAlgebra.map_antipode`: a bialgebra morphism between weak Hopf algebras
  commutes with the antipodes.
* `TauCeti.WeakHopfAlgebra.ofBialgEquiv`: a weak bialgebra isomorphic to a weak Hopf algebra is
  a weak Hopf algebra, with antipode `e ∘ S ∘ e⁻¹`.

## References

* [G. Böhm, F. Nill and K. Szlachányi, *Weak Hopf algebras I: Integral theory and
  C*-structure*, J. Algebra 221 (1999), §2]
* [P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor categories*, §7.23]
-/

public section

open Coalgebra TensorProduct WithConv

namespace TauCeti.WeakHopfAlgebra

open WeakBialgebra

/-- In a semigroup, `x` with `x f x = x` is determined by the products `x f` and `f x`. -/
private theorem eq_of_mul_mul_self {M : Type*} [Semigroup M] {f x y : M} (hx : x * f * x = x)
    (hy : y * f * y = y) (hl : x * f = y * f) (hr : f * x = f * y) : x = y :=
  calc x = y * (f * y) := by rw [← hr, ← mul_assoc, ← hl, hx]
    _ = y := by rw [← mul_assoc, hy]

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]

section Convolution

variable [WeakHopfAlgebra R A]

/-- The antipode axiom `a₁ S(a₂) = ε_t(a)` in the convolution semigroup: `id * S = ε_t`. -/
theorem id_mul_antipode :
    toConv LinearMap.id * toConv (antipode R (A := A)) = toConv (targetCounit R) :=
  congrArg toConv mul_antipode_lTensor_comul

/-- The antipode axiom `S(a₁) a₂ = ε_s(a)` in the convolution semigroup: `S * id = ε_s`. -/
theorem antipode_mul_id :
    toConv (antipode R (A := A)) * toConv LinearMap.id = toConv (sourceCounit R) :=
  congrArg toConv mul_antipode_rTensor_comul

/-- The antipode axiom `S(a₁) a₂ S(a₃) = S(a)` in the convolution semigroup: `S * id * S = S`. -/
theorem antipode_mul_id_mul_antipode :
    toConv (antipode R (A := A)) * toConv LinearMap.id * toConv (antipode R) =
      toConv (antipode R) :=
  congrArg toConv antipode_mul_mul_antipode

/-- The antipode of a weak Hopf algebra is the unique linear map `S` with `id * S = ε_t`,
`S * id = ε_s` and `S * id * S = S` in the convolution semigroup. -/
theorem eq_antipode {S : A →ₗ[R] A}
    (h₁ : toConv LinearMap.id * toConv S = toConv (targetCounit R))
    (h₂ : toConv S * toConv LinearMap.id = toConv (sourceCounit R))
    (h₃ : toConv S * toConv LinearMap.id * toConv S = toConv S) :
    S = antipode R :=
  toConv_injective <| eq_of_mul_mul_self h₃ antipode_mul_id_mul_antipode
    (h₂.trans antipode_mul_id.symm) (h₁.trans id_mul_antipode.symm)

end Convolution

section Distrib

variable [WeakBialgebra R A] [WeakBialgebra R B] {F : Type*} [FunLike F A B]
  [BialgHomClass F R A B]

/-- Postcomposition with an algebra morphism distributes over convolution. -/
private theorem toConv_comp_mul (φ : F) (f g : A →ₗ[R] A) :
    toConv ((φ : A →ₗ[R] B) ∘ₗ (toConv f * toConv g).ofConv) =
      toConv ((φ : A →ₗ[R] B) ∘ₗ f) * toConv ((φ : A →ₗ[R] B) ∘ₗ g) :=
  congrArg toConv
    (LinearMap.algHom_comp_convMul_distrib (AlgHom.ofClass φ) (toConv f) (toConv g))

/-- Precomposition with a coalgebra morphism distributes over convolution. -/
private theorem toConv_mul_comp (φ : F) (f g : B →ₗ[R] B) :
    toConv ((toConv f * toConv g).ofConv ∘ₗ (φ : A →ₗ[R] B)) =
      toConv (f ∘ₗ (φ : A →ₗ[R] B)) * toConv (g ∘ₗ (φ : A →ₗ[R] B)) :=
  congrArg toConv (LinearMap.convMul_comp_coalgHom_distrib (toConv f) (toConv g)
    (CoalgHom.ofClass φ))

end Distrib

section Hom

variable [WeakHopfAlgebra R A] [WeakHopfAlgebra R B] {F : Type*} [FunLike F A B]
  [BialgHomClass F R A B]

/-- A bialgebra morphism between weak Hopf algebras commutes with the antipodes, as a statement
about linear maps. -/
theorem coe_comp_antipode (φ : F) :
    (φ : A →ₗ[R] B) ∘ₗ antipode R = antipode R ∘ₗ (φ : A →ₗ[R] B) := by
  -- Both maps solve `x * φ * x = x`, with `x * φ = ε_s ∘ φ` and `φ * x = ε_t ∘ φ`.
  have hpost (g h : A →ₗ[R] A) := toConv_comp_mul (B := B) φ g h
  have hpre (g h : B →ₗ[R] B) := toConv_mul_comp (A := A) φ g h
  have hS := hpost (antipode R) LinearMap.id
  have hT := hpost LinearMap.id (antipode R)
  have hS' := hpre (antipode R) LinearMap.id
  have hT' := hpre LinearMap.id (antipode R)
  rw [LinearMap.comp_id] at hS hT
  rw [LinearMap.id_comp] at hS' hT'
  refine toConv_injective <| eq_of_mul_mul_self (f := toConv (φ : A →ₗ[R] B)) ?_ ?_ ?_ ?_
  · rw [← hS, ← hpost, toConv_ofConv, antipode_mul_id_mul_antipode, ofConv_toConv]
  · rw [← hS', ← hpre, toConv_ofConv, antipode_mul_id_mul_antipode, ofConv_toConv]
  · rw [← hS, ← hS', antipode_mul_id, antipode_mul_id, ofConv_toConv, ofConv_toConv,
      coe_comp_sourceCounit]
  · rw [← hT, ← hT', id_mul_antipode, id_mul_antipode, ofConv_toConv, ofConv_toConv,
      coe_comp_targetCounit]

/-- A bialgebra morphism between weak Hopf algebras commutes with the antipodes:
`φ(S(a)) = S(φ(a))`. -/
@[simp]
theorem map_antipode (φ : F) (a : A) : φ (antipode R a) = antipode R (φ a) :=
  LinearMap.congr_fun (coe_comp_antipode φ) a

end Hom

section Transport

variable [WeakHopfAlgebra R A] [WeakBialgebra R B]

/-- Conjugation by a bialgebra isomorphism is multiplicative for convolution. -/
private theorem toConv_conj_mul (e : A ≃ₐc[R] B) (f g : A →ₗ[R] A) :
    toConv (LinearMap.ofClass e ∘ₗ f ∘ₗ LinearMap.ofClass e.symm) *
        toConv (LinearMap.ofClass e ∘ₗ g ∘ₗ LinearMap.ofClass e.symm) =
      toConv (LinearMap.ofClass e ∘ₗ (toConv f * toConv g).ofConv ∘ₗ
        LinearMap.ofClass e.symm) := by
  have he : LinearMap.ofClass e.symm ∘ₗ LinearMap.ofClass e = LinearMap.id :=
    LinearMap.ext fun a ↦ e.symm_apply_apply a
  have key := toConv_mul_comp e (LinearMap.ofClass e ∘ₗ f ∘ₗ LinearMap.ofClass e.symm)
    (LinearMap.ofClass e ∘ₗ g ∘ₗ LinearMap.ofClass e.symm)
  simp only [LinearMap.comp_assoc, he, LinearMap.comp_id] at key
  rw [← toConv_comp_mul] at key
  refine WithConv.ext <| (LinearMap.cancel_right (g := LinearMap.ofClass e) e.surjective).1 ?_
  simpa only [LinearMap.comp_assoc, he, LinearMap.comp_id] using toConv_injective key

/-- A weak bialgebra isomorphic to a weak Hopf algebra `A` through `e : A ≃ₐc[R] B` is a weak
Hopf algebra, with antipode `e ∘ S ∘ e⁻¹`. -/
@[instance_reducible, expose]
def ofBialgEquiv (e : A ≃ₐc[R] B) : WeakHopfAlgebra R B :=
  have hid : LinearMap.ofClass e ∘ₗ LinearMap.id ∘ₗ LinearMap.ofClass e.symm = LinearMap.id :=
    LinearMap.ext fun b ↦ e.apply_symm_apply b
  have ht : LinearMap.ofClass e ∘ₗ targetCounit R ∘ₗ LinearMap.ofClass e.symm = targetCounit R :=
    LinearMap.ext fun b ↦ by simp
  have hs : LinearMap.ofClass e ∘ₗ sourceCounit R ∘ₗ LinearMap.ofClass e.symm = sourceCounit R :=
    LinearMap.ext fun b ↦ by simp
  { antipode := LinearMap.ofClass e ∘ₗ antipode R ∘ₗ LinearMap.ofClass e.symm
    mul_antipode_lTensor_comul := by
      have := toConv_conj_mul e LinearMap.id (antipode R)
      rw [hid, id_mul_antipode, ofConv_toConv, ht] at this
      exact congrArg ofConv this
    mul_antipode_rTensor_comul := by
      have := toConv_conj_mul e (antipode R) LinearMap.id
      rw [hid, antipode_mul_id, ofConv_toConv, hs] at this
      exact congrArg ofConv this
    antipode_mul_mul_antipode := by
      have h₁ := toConv_conj_mul e (antipode R) LinearMap.id
      have h₂ := toConv_conj_mul e (toConv (antipode R (A := A)) * toConv LinearMap.id).ofConv
        (antipode R)
      rw [hid] at h₁
      rw [← h₁, toConv_ofConv, antipode_mul_id_mul_antipode, ofConv_toConv] at h₂
      exact congrArg ofConv h₂ }

/-- The antipode transported along `e : A ≃ₐc[R] B` is `e ∘ S ∘ e⁻¹`. -/
theorem antipode_ofBialgEquiv (e : A ≃ₐc[R] B) :
    letI := ofBialgEquiv e
    antipode R (A := B) = LinearMap.ofClass e ∘ₗ antipode R ∘ₗ LinearMap.ofClass e.symm :=
  rfl

end Transport

end TauCeti.WeakHopfAlgebra
