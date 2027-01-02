/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.AlgHom

/-!
# Transport of base-changed Hopf ideals along scalar equivalences

Given a `k`-algebra equivalence `e : K₁ ≃ₐ[k] K₂`, the base change
`TauCeti.CommHopfAlgCat.mapScalarsHopfIdeal` along `e` transports Hopf ideals of `K₁ ⊗[k] H` to Hopf
ideals of `K₂ ⊗[k] H`. This file shows that it is an order isomorphism. No `K₁`-algebra structure on
`K₂` is assumed, so this applies to an automorphism `σ : L ≃ₐ[k] L`, such as a Galois automorphism.

## Main declarations

* `TauCeti.CommHopfAlgCat.mem_mapScalarsHopfIdeal_algEquiv_iff`: membership in the transported Hopf
  ideal is tested by applying `e.symm ⊗ id`.
* `TauCeti.CommHopfAlgCat.map_mem_mapScalarsHopfIdeal_algEquiv_iff` and
  `TauCeti.CommHopfAlgCat.mapScalarsHopfIdeal_le_mapScalarsHopfIdeal_algEquiv_iff`: transport
  preserves and reflects membership and containment.
* `TauCeti.CommHopfAlgCat.mapScalarsHopfIdeal_algEquiv_trans` and
  `TauCeti.CommHopfAlgCat.mapScalarsHopfIdeal_algEquiv_mul`: transport is functorial.
* `TauCeti.CommHopfAlgCat.mapScalarsHopfIdealOrderIso`: transport of Hopf ideals along a
  `k`-algebra equivalence as an order isomorphism.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§1.d, 2.a.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §16.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v w x y

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{v} k}
  {K₁ : Type w} {K₂ : Type x} [CommRing K₁] [CommRing K₂] [Algebra k K₁] [Algebra k K₂]

/-- Membership in the transport of `I` along an equivalence `e` is tested by applying
`e.symm ⊗ id`. -/
@[simp]
theorem mem_mapScalarsHopfIdeal_algEquiv_iff (e : K₁ ≃ₐ[k] K₂)
    (I : HopfIdeal K₁ (K₁ ⊗[k] H)) (y : K₂ ⊗[k] H) :
    y ∈ mapScalarsHopfIdeal (e : K₁ →ₐ[k] K₂) I ↔
      Algebra.TensorProduct.map (e.symm : K₂ →ₐ[k] K₁) (AlgHom.id k H) y ∈ I := by
  let t : K₁ ⊗[k] H ≃ₐ[k] K₂ ⊗[k] H := Algebra.TensorProduct.congr e AlgEquiv.refl
  have ht : (Algebra.TensorProduct.map (e : K₁ →ₐ[k] K₂) (AlgHom.id k H) :
      K₁ ⊗[k] H →+* K₂ ⊗[k] H) = t.toRingEquiv := RingHom.ext fun x ↦ by
    simp [t]
  have hy : t.toRingEquiv.symm y =
      Algebra.TensorProduct.map (e.symm : K₂ →ₐ[k] K₁) (AlgHom.id k H) y := by
    refine t.toRingEquiv.symm_apply_eq.mpr (Eq.trans ?_ (RingHom.congr_fun ht _))
    simp [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
  rw [← HopfIdeal.mem_toIdeal, mapScalarsHopfIdeal_toIdeal, ht, ← hy, ← HopfIdeal.mem_toIdeal,
    Ideal.symm_apply_mem_of_equiv_iff]

/-- For an equivalence `e`, the image of `x` under `e ⊗ id` lies in the transport of `I` exactly
when `x` lies in `I`. The priority is higher than that of `mem_mapScalarsHopfIdeal_algEquiv_iff`,
which applies to the same goals. -/
@[simp high]
theorem map_mem_mapScalarsHopfIdeal_algEquiv_iff (e : K₁ ≃ₐ[k] K₂) (I : HopfIdeal K₁ (K₁ ⊗[k] H))
    (x : K₁ ⊗[k] H) :
    Algebra.TensorProduct.map (e : K₁ →ₐ[k] K₂) (AlgHom.id k H) x ∈
      mapScalarsHopfIdeal (e : K₁ →ₐ[k] K₂) I ↔ x ∈ I :=
  map_mem_mapScalarsHopfIdeal_iff (.of_bijective e.bijective)

/-- Transport along a composite equivalence is the composition of the transports. This is not a
`simp` lemma: `simp` combines the two transports by `mapScalarsHopfIdeal_mapScalarsHopfIdeal`. -/
theorem mapScalarsHopfIdeal_algEquiv_trans {K₃ : Type y} [CommRing K₃] [Algebra k K₃]
    (e₁ : K₁ ≃ₐ[k] K₂) (e₂ : K₂ ≃ₐ[k] K₃) (I : HopfIdeal K₁ (K₁ ⊗[k] H)) :
    mapScalarsHopfIdeal (e₁.trans e₂ : K₁ →ₐ[k] K₃) I =
      mapScalarsHopfIdeal (e₂ : K₂ →ₐ[k] K₃) (mapScalarsHopfIdeal (e₁ : K₁ →ₐ[k] K₂) I) := by
  rw [mapScalarsHopfIdeal_mapScalarsHopfIdeal]
  exact congrArg (mapScalarsHopfIdeal · I) (AlgHom.ext (AlgEquiv.trans_apply e₁ e₂))

/-- Transport along a product of automorphisms is the composition of the transports. This is not a
`simp` lemma, for the same reason as `mapScalarsHopfIdeal_algEquiv_trans`. -/
theorem mapScalarsHopfIdeal_algEquiv_mul (σ τ : K₁ ≃ₐ[k] K₁) (I : HopfIdeal K₁ (K₁ ⊗[k] H)) :
    mapScalarsHopfIdeal (σ * τ : K₁ ≃ₐ[k] K₁).toAlgHom I =
      mapScalarsHopfIdeal (σ : K₁ →ₐ[k] K₁) (mapScalarsHopfIdeal (τ : K₁ →ₐ[k] K₁) I) := by
  rw [AlgEquiv.aut_mul, mapScalarsHopfIdeal_algEquiv_trans]

/-- Transport of Hopf ideals along a `k`-algebra equivalence `e : K₁ ≃ₐ[k] K₂` as an order
isomorphism. -/
noncomputable def mapScalarsHopfIdealOrderIso (e : K₁ ≃ₐ[k] K₂) :
    HopfIdeal K₁ (K₁ ⊗[k] H) ≃o HopfIdeal K₂ (K₂ ⊗[k] H) :=
  Equiv.toOrderIso
    { toFun := mapScalarsHopfIdeal (e : K₁ →ₐ[k] K₂)
      invFun := mapScalarsHopfIdeal (e.symm : K₂ →ₐ[k] K₁)
      left_inv := fun I ↦ by simp
      right_inv := fun I ↦ by simp }
    (mapScalarsHopfIdeal_mono _) (mapScalarsHopfIdeal_mono _)

/-- Applying `mapScalarsHopfIdealOrderIso e` is base change along `e`. -/
@[simp]
theorem mapScalarsHopfIdealOrderIso_apply (e : K₁ ≃ₐ[k] K₂)
    (I : HopfIdeal K₁ (K₁ ⊗[k] H)) :
    mapScalarsHopfIdealOrderIso (H := H) e I = mapScalarsHopfIdeal (e : K₁ →ₐ[k] K₂) I :=
  (rfl)

/-- Transport along a `k`-algebra equivalence preserves and reflects containment of Hopf ideals. -/
@[simp]
theorem mapScalarsHopfIdeal_le_mapScalarsHopfIdeal_algEquiv_iff (e : K₁ ≃ₐ[k] K₂)
    (I J : HopfIdeal K₁ (K₁ ⊗[k] H)) :
    mapScalarsHopfIdeal (e : K₁ →ₐ[k] K₂) I ≤ mapScalarsHopfIdeal (e : K₁ →ₐ[k] K₂) J ↔ I ≤ J :=
  mapScalarsHopfIdeal_le_mapScalarsHopfIdeal_iff (.of_bijective e.bijective)

/-- The inverse of `mapScalarsHopfIdealOrderIso` is transport along `e.symm`. -/
@[simp]
theorem mapScalarsHopfIdealOrderIso_symm (e : K₁ ≃ₐ[k] K₂) :
    (mapScalarsHopfIdealOrderIso (H := H) e).symm = mapScalarsHopfIdealOrderIso e.symm :=
  (rfl)

/-- The order isomorphism induced by `AlgEquiv.refl` is `OrderIso.refl`. -/
@[simp]
theorem mapScalarsHopfIdealOrderIso_refl :
    mapScalarsHopfIdealOrderIso (H := H) (AlgEquiv.refl (R := k) (A₁ := K₁)) = OrderIso.refl _ :=
  OrderIso.ext (funext fun I ↦ by
    rw [mapScalarsHopfIdealOrderIso_apply, AlgEquiv.refl_toAlgHom, mapScalarsHopfIdeal_id,
      OrderIso.coe_refl, id_eq])

/-- The order isomorphism respects composition of algebra equivalences. -/
@[simp]
theorem mapScalarsHopfIdealOrderIso_trans {K₃ : Type y} [CommRing K₃] [Algebra k K₃]
    (e₁ : K₁ ≃ₐ[k] K₂) (e₂ : K₂ ≃ₐ[k] K₃) :
    mapScalarsHopfIdealOrderIso (H := H) (e₁.trans e₂) =
      (mapScalarsHopfIdealOrderIso e₁).trans (mapScalarsHopfIdealOrderIso e₂) :=
  OrderIso.ext (funext fun I ↦ by
    rw [OrderIso.trans_apply, mapScalarsHopfIdealOrderIso_apply, mapScalarsHopfIdealOrderIso_apply,
      mapScalarsHopfIdealOrderIso_apply, mapScalarsHopfIdeal_algEquiv_trans])

end TauCeti.CommHopfAlgCat
