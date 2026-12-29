/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import Mathlib.FieldTheory.Galois.Basic
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.Algebra.Algebra.Tower
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import TauCeti.FieldTheory.Galois.Trace

/-!
# The norm on the points of a commutative affine monoid

Let `T = Spec H` be a commutative affine monoid over a commutative semiring `R`, for instance a
commutative affine group, and let `L / K` be a finite Galois extension of fields over `R`. The
product of the conjugates of a point `t ∈ T(L)` under `Gal(L/K)` is invariant under `Gal(L/K)`, so
it comes from a unique point of `T(K)`, the norm of `t`. This file defines the norm `T(L) → T(K)` as
a homomorphism and proves its functoriality. For the multiplicative group it is the norm `Lˣ → Kˣ`
of fields.

## Main definitions

* `TauCeti.galoisNorm`: the norm `T(L) → T(K)`.

## Main results

* `TauCeti.mapValue_galoisNorm`: in `T(L)`, the norm of `t` is the product of the conjugates of `t`.
* `WithConv.galoisNorm_mapValue_toAlgHom`: the norm of a point `b` of `T(K)` is `b ^ [L : K]`.
* `WithConv.galoisNorm_self`: the norm of the extension `K / K` is the identity.
* `AlgEquiv.galoisNorm_mapValue_algEquiv`, `AlgEquiv.galoisNorm_mapValue_gal`: compatibility with
  isomorphisms of extensions, and invariance under `Gal(L/K)`.
* `WithConv.galoisNorm_galoisNorm`: transitivity in a tower of fields.
* `BialgHom.galoisNorm_mapDomain`: naturality in `T`.
-/

public section

open AlgHom WithConv

namespace TauCeti

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  (K : Type*) {L : Type*} [Field K] [Field L] [Algebra R K] [Algebra R L] [Algebra K L]
  [IsScalarTower R K L] [Coalgebra.IsCocomm R H] [FiniteDimensional K L] [IsGalois K L]

/-- The product of the Galois conjugates of a point comes from a point with values in `K`. -/
private theorem prod_mapValue_mem_mrange (t : WithConv (H →ₐ[R] L)) :
    ∏ γ : Gal(L/K), mapValue ((γ : L →ₐ[K] L).restrictScalars R) t ∈
      MonoidHom.mrange (mapValue (H := H) (IsScalarTower.toAlgHom R K L)) := by
  refine (mem_mrange_mapValue_toAlgHom_iff K).2 fun δ ↦ ?_
  rw [map_prod]
  refine Fintype.prod_equiv (Equiv.mulLeft δ) _ _ fun γ ↦ ?_
  rw [mapValue_mapValue]
  exact congrArg (mapValue · t) (AlgHom.ext fun x ↦ by simp)

/-- **The norm on the points of a commutative affine monoid.** For a commutative affine monoid
`T = Spec H`, for instance a commutative affine group, and a finite Galois extension `L / K`, the
norm `T(L) → T(K)` sends `t` to the product of its conjugates under `Gal(L/K)`; see
`TauCeti.mapValue_galoisNorm`. -/
noncomputable def galoisNorm : WithConv (H →ₐ[R] L) →* WithConv (H →ₐ[R] K) :=
  (MulEquiv.ofLeftInverse' (mapValue (H := H) (IsScalarTower.toAlgHom R K L))
      (Function.leftInverse_invFun
        (mapValue_injective (algebraMap K L).injective))).symm.toMonoidHom.comp
    ((∏ γ : Gal(L/K), mapValue (H := H) ((γ : L →ₐ[K] L).restrictScalars R)).codRestrict _
      fun t ↦ by rw [_root_.prod_apply]; exact prod_mapValue_mem_mrange K t)

/-- In `T(L)`, the norm of `t` is the product of the conjugates of `t`. -/
theorem mapValue_galoisNorm (t : WithConv (H →ₐ[R] L)) :
    mapValue (IsScalarTower.toAlgHom R K L) (galoisNorm K t) =
      ∏ γ : Gal(L/K), mapValue ((γ : L →ₐ[K] L).restrictScalars R) t := by
  rw [galoisNorm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← MonoidHom.coe_mrangeRestrict,
    ← MulEquiv.ofLeftInverse'_apply _ (Function.leftInverse_invFun
      (mapValue_injective (algebraMap K L).injective)), MulEquiv.apply_symm_apply,
    MonoidHom.codRestrict_apply, Subtype.coe_mk, _root_.prod_apply]

/-- The lemma `TauCeti.mapValue_galoisNorm` in the form for `simp`, which unfolds
`AlgHom.mapValue`. -/
@[simp]
theorem toConv_toAlgHom_comp_galoisNorm (t : WithConv (H →ₐ[R] L)) :
    toConv ((IsScalarTower.toAlgHom R K L).comp (galoisNorm K t).ofConv) =
      ∏ γ : Gal(L/K), toConv (((γ : L →ₐ[K] L).restrictScalars R).comp t.ofConv) := by
  simpa only [mapValue_apply] using mapValue_galoisNorm K t

variable {K}

/-- The norm of a point `b` with values in `K` is the power `b ^ [L : K]`. -/
theorem _root_.WithConv.galoisNorm_mapValue_toAlgHom (b : WithConv (H →ₐ[R] K)) :
    galoisNorm K (mapValue (IsScalarTower.toAlgHom R K L) b) = b ^ Module.finrank K L := by
  refine mapValue_injective (φ := IsScalarTower.toAlgHom R K L) (algebraMap K L).injective ?_
  rw [mapValue_galoisNorm, map_pow, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card,
    ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun γ _ ↦ (mem_mrange_mapValue_toAlgHom_iff K).1 ⟨b, rfl⟩ γ

/-- The lemma `WithConv.galoisNorm_mapValue_toAlgHom` in the form for `simp`, which unfolds
`AlgHom.mapValue`. -/
@[simp]
theorem _root_.AlgHom.galoisNorm_toConv_toAlgHom_comp (f : H →ₐ[R] K) :
    galoisNorm K (toConv ((IsScalarTower.toAlgHom R K L).comp f)) =
      toConv f ^ Module.finrank K L := by
  rw [← WithConv.galoisNorm_mapValue_toAlgHom (L := L), mapValue_apply, ofConv_toConv]

/-- The norm of the extension `K / K` is the identity. -/
@[simp]
theorem _root_.WithConv.galoisNorm_self (b : WithConv (H →ₐ[R] K)) : galoisNorm K b = b := by
  simpa only [TauCeti.IsScalarTower.toAlgHom_self, mapValue_id, MonoidHom.id_apply,
    Module.finrank_self, pow_one] using WithConv.galoisNorm_mapValue_toAlgHom (L := K) b

/-- **The norm is compatible with isomorphisms of extensions.** Let `σ : K ≃ K'` and `φ : L ≃ L'` be
compatible isomorphisms of Galois extensions `L / K` and `L' / K'`. The norm of `φ(t)` is the image
under `σ` of the norm of `t`. -/
theorem _root_.AlgEquiv.galoisNorm_mapValue_algEquiv {K' L' : Type*} [Field K'] [Field L']
    [Algebra R K'] [Algebra R L'] [Algebra K' L'] [IsScalarTower R K' L'] [FiniteDimensional K' L']
    [IsGalois K' L'] (σ : K ≃ₐ[R] K') (φ : L ≃ₐ[R] L')
    (h : ∀ x, φ (algebraMap K L x) = algebraMap K' L' (σ x)) (t : WithConv (H →ₐ[R] L)) :
    galoisNorm K' (mapValue (φ : L →ₐ[R] L') t) = mapValue (σ : K →ₐ[R] K') (galoisNorm K t) := by
  refine mapValue_injective (φ := IsScalarTower.toAlgHom R K' L') (algebraMap K' L').injective ?_
  have h' : (φ : L →ₐ[R] L').comp (IsScalarTower.toAlgHom R K L) =
    (IsScalarTower.toAlgHom R K' L').comp (σ : K →ₐ[R] K') := AlgHom.ext h
  rw [mapValue_galoisNorm, mapValue_mapValue, ← h', ← mapValue_mapValue, mapValue_galoisNorm,
    map_prod]
  refine (Fintype.prod_equiv (RingEquiv.algAutCongr σ.toRingEquiv φ.toRingEquiv h).toEquiv _ _
    fun γ ↦ ?_).symm
  rw [mapValue_mapValue, mapValue_mapValue]
  exact congrArg (mapValue · t) (AlgHom.ext fun x ↦ by simp)

/-- The norm is invariant under the Galois group. -/
theorem _root_.AlgEquiv.galoisNorm_mapValue_gal (γ : Gal(L/K)) (t : WithConv (H →ₐ[R] L)) :
    galoisNorm K (mapValue ((γ : L →ₐ[K] L).restrictScalars R) t) = galoisNorm K t := by
  rw [← AlgEquiv.toAlgHom_restrictScalars,
    AlgEquiv.galoisNorm_mapValue_algEquiv .refl (γ.restrictScalars R) γ.commutes,
    AlgEquiv.refl_toAlgHom, mapValue_id, MonoidHom.id_apply]

/-- The lemma `AlgEquiv.galoisNorm_mapValue_gal` in the form for `simp`, which unfolds
`AlgHom.mapValue`. -/
@[simp]
theorem _root_.AlgEquiv.galoisNorm_toConv_gal_comp (γ : Gal(L/K)) (f : H →ₐ[R] L) :
    galoisNorm K (toConv (((γ : L →ₐ[K] L).restrictScalars R).comp f)) =
      galoisNorm K (toConv f) := by
  rw [← AlgEquiv.galoisNorm_mapValue_gal γ (toConv f), mapValue_apply, ofConv_toConv]

/-- **Transitivity of the norm** in a tower `M / L / K` of finite Galois extensions. -/
@[simp]
theorem _root_.WithConv.galoisNorm_galoisNorm {M : Type*} [Field M] [Algebra R M] [Algebra K M]
    [Algebra L M] [IsScalarTower R K M] [IsScalarTower R L M] [IsScalarTower K L M]
    [FiniteDimensional K M] [FiniteDimensional L M] [IsGalois K M] [IsGalois L M]
    (t : WithConv (H →ₐ[R] M)) :
    galoisNorm K (galoisNorm L t) = galoisNorm K t := by
  classical
  refine mapValue_injective (φ := IsScalarTower.toAlgHom R K M) (algebraMap K M).injective ?_
  have h : IsScalarTower.toAlgHom R K M =
    (IsScalarTower.toAlgHom R L M).comp (IsScalarTower.toAlgHom R K L) :=
    AlgHom.ext fun x ↦ IsScalarTower.algebraMap_apply K L M x
  rw [mapValue_galoisNorm, h, ← mapValue_mapValue, mapValue_galoisNorm, map_prod,
    ← Finset.prod_fiberwise _ (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L)]
  refine Finset.prod_congr rfl fun γ _ ↦ ?_
  have h' : (IsScalarTower.toAlgHom R L M).comp ((γ : L →ₐ[K] L).restrictScalars R) =
      ((γ.liftNormal M : M →ₐ[K] M).restrictScalars R).comp (IsScalarTower.toAlgHom R L M) :=
    AlgHom.ext fun x ↦ (γ.liftNormal_commutes M x).symm
  rw [mapValue_mapValue, h', ← mapValue_mapValue, mapValue_galoisNorm, map_prod]
  refine .trans (Finset.prod_congr rfl fun τ _ ↦ ?_)
    (MonoidHom.prod_fiber_eq_prod_liftNormal_mul (AlgEquiv.restrictNormalHom L)
      (fun g x ↦ AlgEquiv.restrictNormal_commutes g L x) γ _).symm
  rw [mapValue_mapValue]
  exact congrArg (mapValue · t) (AlgHom.ext fun x ↦ by simp)

/-- **Naturality in `T`.** For a morphism `φ : H →ₐc[R] H'` of coordinate rings, that is, a
homomorphism of monoids from `Spec H'` to `Spec H`, the norm of the image of a point is the image of
its norm. -/
theorem _root_.BialgHom.galoisNorm_mapDomain {H' : Type*} [Semiring H'] [Bialgebra R H']
    [Coalgebra.IsCocomm R H'] (φ : H →ₐc[R] H') (t : WithConv (H' →ₐ[R] L)) :
    galoisNorm K (BialgHom.mapDomain φ t) = BialgHom.mapDomain φ (galoisNorm K t) := by
  refine mapValue_injective (φ := IsScalarTower.toAlgHom R K L) (algebraMap K L).injective ?_
  rw [mapValue_galoisNorm, ← BialgHom.mapDomain_mapValue_apply, mapValue_galoisNorm, map_prod]
  exact Finset.prod_congr rfl fun γ _ ↦ (BialgHom.mapDomain_mapValue_apply ..).symm

/-- The lemma `BialgHom.galoisNorm_mapDomain` in the form for `simp`, which unfolds
`BialgHom.mapDomain`. -/
@[simp]
theorem _root_.BialgHom.galoisNorm_toConv_comp {H' : Type*} [Semiring H'] [Bialgebra R H']
    [Coalgebra.IsCocomm R H'] (φ : H →ₐc[R] H') (f : H' →ₐ[R] L) :
    galoisNorm K (toConv (f.comp (φ : H →ₐ[R] H'))) =
      toConv ((galoisNorm K (toConv f)).ofConv.comp (φ : H →ₐ[R] H')) := by
  simpa only [BialgHom.mapDomain_apply, ofConv_toConv] using
    BialgHom.galoisNorm_mapDomain (K := K) φ (toConv f)

end TauCeti
