/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Convolution
public import TauCeti.Algebra.WeakBialgebra.Hom
public import TauCeti.Algebra.WeakHopfAlgebra.Basic
import TauCeti.Algebra.Group.Basic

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
* `BialgEquiv.weakHopfAlgebra`: a weak bialgebra isomorphic to a weak Hopf algebra through
  `e : A ≃ₐc[R] B` is a weak Hopf algebra, with antipode `e⁻¹ ∘ S ∘ e`.

## References

* [G. Böhm, F. Nill and K. Szlachányi, *Weak Hopf algebras I: Integral theory and
  C*-structure*, J. Algebra 221 (1999), §2]
* [P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor categories*, §7.23]
-/

public section

open Coalgebra TensorProduct WithConv

namespace TauCeti.WeakHopfAlgebra

open WeakBialgebra

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]

section Convolution

variable [WeakHopfAlgebra R A]

/-- The antipode axiom `a₁ S(a₂) = ε_t(a)` in the convolution semigroup: `id * S = ε_t`. -/
@[simp]
theorem id_mul_antipode :
    toConv LinearMap.id * toConv (antipode R (A := A)) = toConv (targetCounit R) := by
  rw [LinearMap.convMul_def, ofConv_toConv, ofConv_toConv, ← LinearMap.lTensor_def,
    mul_antipode_lTensor_comul]

/-- The antipode axiom `S(a₁) a₂ = ε_s(a)` in the convolution semigroup: `S * id = ε_s`. -/
@[simp]
theorem antipode_mul_id :
    toConv (antipode R (A := A)) * toConv LinearMap.id = toConv (sourceCounit R) := by
  rw [LinearMap.convMul_def, ofConv_toConv, ofConv_toConv, ← LinearMap.rTensor_def,
    mul_antipode_rTensor_comul]

/-- The antipode axiom `S(a₁) a₂ S(a₃) = S(a)` in the convolution semigroup: `S * id * S = S`. -/
theorem antipode_mul_id_mul_antipode :
    toConv (antipode R (A := A)) * toConv LinearMap.id * toConv (antipode R) =
      toConv (antipode R) := by
  simp only [LinearMap.convMul_def]
  rw [← LinearMap.rTensor_def, antipode_mul_mul_antipode]

/-- The source counital map is a left unit for the antipode in the convolution semigroup:
`ε_s * S = S`. -/
@[simp]
theorem sourceCounit_mul_antipode :
    toConv (sourceCounit R) * toConv (antipode R (A := A)) = toConv (antipode R) := by
  rw [← antipode_mul_id, antipode_mul_id_mul_antipode]

/-- The target counital map is a right unit for the antipode in the convolution semigroup:
`S * ε_t = S`. -/
@[simp]
theorem antipode_mul_targetCounit :
    toConv (antipode R (A := A)) * toConv (targetCounit R) = toConv (antipode R) := by
  rw [← id_mul_antipode, ← mul_assoc, antipode_mul_id_mul_antipode]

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

section Hom

variable [WeakHopfAlgebra R A] [WeakHopfAlgebra R B] {F : Type*} [FunLike F A B]
  [BialgHomClass F R A B]

/-- A bialgebra morphism between weak Hopf algebras commutes with the antipodes, as a statement
about linear maps. -/
@[simp]
theorem coe_comp_antipode (φ : F) :
    (φ : A →ₗ[R] B) ∘ₗ antipode R = antipode R ∘ₗ (φ : A →ₗ[R] B) := by
  -- Both maps solve `x * φ * x = x`, with `x * φ = ε_s ∘ φ` and `φ * x = ε_t ∘ φ`. Postcomposing
  -- and precomposing with `φ` are algebra maps of convolution algebras.
  let P := (AlgHom.ofClass φ).convPostcomp (C := A)
  let Q := (CoalgHom.ofClass φ).convPrecomp (A := B)
  have hP (g : A →ₗ[R] A) : P (toConv g) = toConv ((φ : A →ₗ[R] B) ∘ₗ g) := rfl
  have hQ (g : B →ₗ[R] B) : Q (toConv g) = toConv (g ∘ₗ (φ : A →ₗ[R] B)) := rfl
  have hP₁ : P (toConv LinearMap.id) = toConv (φ : A →ₗ[R] B) := by rw [hP, LinearMap.comp_id]
  have hQ₁ : Q (toConv LinearMap.id) = toConv (φ : A →ₗ[R] B) := by rw [hQ, LinearMap.id_comp]
  refine toConv_injective <| eq_of_mul_mul_self (f := toConv (φ : A →ₗ[R] B)) ?_ ?_ ?_ ?_
  · rw [← hP, ← hP₁, ← map_mul, ← map_mul, antipode_mul_id_mul_antipode]
  · rw [← hQ, ← hQ₁, ← map_mul, ← map_mul, antipode_mul_id_mul_antipode]
  · calc toConv ((φ : A →ₗ[R] B) ∘ₗ antipode R) * toConv (φ : A →ₗ[R] B)
        = toConv ((φ : A →ₗ[R] B) ∘ₗ sourceCounit R) := by
          rw [← hP, ← hP₁, ← map_mul, antipode_mul_id, hP]
      _ = toConv (antipode R ∘ₗ (φ : A →ₗ[R] B)) * toConv (φ : A →ₗ[R] B) := by
          rw [← hQ, ← hQ₁, ← map_mul, antipode_mul_id, hQ, coe_comp_sourceCounit]
  · calc toConv (φ : A →ₗ[R] B) * toConv ((φ : A →ₗ[R] B) ∘ₗ antipode R)
        = toConv ((φ : A →ₗ[R] B) ∘ₗ targetCounit R) := by
          rw [← hP, ← hP₁, ← map_mul, id_mul_antipode, hP]
      _ = toConv (φ : A →ₗ[R] B) * toConv (antipode R ∘ₗ (φ : A →ₗ[R] B)) := by
          rw [← hQ, ← hQ₁, ← map_mul, id_mul_antipode, hQ, coe_comp_targetCounit]

/-- A bialgebra morphism between weak Hopf algebras commutes with the antipodes:
`φ(S(a)) = S(φ(a))`. -/
@[simp]
theorem map_antipode (φ : F) (a : A) : φ (antipode R a) = antipode R (φ a) :=
  LinearMap.congr_fun (coe_comp_antipode φ) a

end Hom

end TauCeti.WeakHopfAlgebra

namespace BialgEquiv

open TauCeti TauCeti.WeakBialgebra TauCeti.WeakHopfAlgebra

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [WeakBialgebra R A]
  [WeakHopfAlgebra R B]

/-- Transfer a weak Hopf algebra structure along an isomorphism of weak bialgebras
`e : A ≃ₐc[R] B`: the antipode of `A` is `e⁻¹ ∘ S ∘ e`. -/
@[instance_reducible, expose]
def weakHopfAlgebra (e : A ≃ₐc[R] B) : WeakHopfAlgebra R A :=
  -- Conjugation `f ↦ e⁻¹ ∘ f ∘ e`, the inverse of `CoalgEquiv.convCongr`, is an algebra map of
  -- convolution algebras. It fixes `id`, `ε_t` and `ε_s` (the counital maps commute with `e`) and
  -- sends `S` to the new antipode, so it carries the convolution form of each antipode axiom of
  -- `B` to the same axiom for `A`.
  have hid : (e.convCongr e.toAlgEquiv).symm (toConv LinearMap.id) = toConv LinearMap.id :=
    WithConv.ext <| LinearMap.ext fun a ↦ by simp [AlgEquiv.symm_apply_eq]
  have ht : (e.convCongr e.toAlgEquiv).symm (toConv (targetCounit R)) =
      toConv (targetCounit R) :=
    WithConv.ext <| LinearMap.ext fun a ↦ by simp [AlgEquiv.symm_apply_eq]
  have hs : (e.convCongr e.toAlgEquiv).symm (toConv (sourceCounit R)) =
      toConv (sourceCounit R) :=
    WithConv.ext <| LinearMap.ext fun a ↦ by simp [AlgEquiv.symm_apply_eq]
  have hS : (e.convCongr e.toAlgEquiv).symm (toConv (antipode R)) =
      toConv (LinearMap.ofClass e.symm ∘ₗ antipode R ∘ₗ LinearMap.ofClass e) :=
    WithConv.ext <| LinearMap.ext fun a ↦ by simp [AlgEquiv.symm_apply_eq]
  { antipode := LinearMap.ofClass e.symm ∘ₗ antipode R ∘ₗ LinearMap.ofClass e
    mul_antipode_lTensor_comul := by
      have h := map_mul ((e.convCongr e.toAlgEquiv).symm) (toConv LinearMap.id)
        (toConv (antipode R))
      rw [id_mul_antipode, ht, hid, hS, LinearMap.convMul_def, ofConv_toConv, ofConv_toConv,
        ← LinearMap.lTensor_def] at h
      exact (toConv_injective h).symm
    mul_antipode_rTensor_comul := by
      have h := map_mul ((e.convCongr e.toAlgEquiv).symm) (toConv (antipode R))
        (toConv LinearMap.id)
      rw [antipode_mul_id, hs, hid, hS, LinearMap.convMul_def, ofConv_toConv, ofConv_toConv,
        ← LinearMap.rTensor_def] at h
      exact (toConv_injective h).symm
    antipode_mul_mul_antipode := by
      have h := map_mul ((e.convCongr e.toAlgEquiv).symm)
        (toConv (antipode R) * toConv LinearMap.id) (toConv (antipode R))
      rw [antipode_mul_id_mul_antipode, map_mul, hS, hid, LinearMap.convMul_def,
        LinearMap.convMul_def, ofConv_toConv, ofConv_toConv, ofConv_toConv,
        ← LinearMap.rTensor_def] at h
      exact (toConv_injective h).symm }

/-- The antipode transferred along `e : A ≃ₐc[R] B` is `e⁻¹ ∘ S ∘ e`. -/
theorem antipode_weakHopfAlgebra (e : A ≃ₐc[R] B) :
    letI := e.weakHopfAlgebra
    antipode R (A := A) = LinearMap.ofClass e.symm ∘ₗ antipode R ∘ₗ LinearMap.ofClass e :=
  rfl

end BialgEquiv
