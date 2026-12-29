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
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Basic
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.GroupTheory.Coset.Fiber

/-!
# The norm on the points of a commutative affine group

Let `T = Spec H` be a commutative affine group over a commutative semiring `R`, and let `L / K` be a
finite Galois extension of fields over `R`. The product of the conjugates of a point `t ∈ T(L)`
under `Gal(L/K)` is invariant under `Gal(L/K)`, so it comes from a unique point of `T(K)`, the norm
of `t`. This file defines the norm `T(L) → T(K)` as a homomorphism and proves its functoriality. For
the multiplicative group it is the norm `Lˣ → Kˣ` of fields.

## Main definitions

* `AlgHom.galoisNorm`: the norm `T(L) → T(K)`.

## Main results

* `AlgHom.mapValue_galoisNorm`: in `T(L)`, the norm of `t` is the product of the conjugates of `t`.
* `AlgHom.galoisNorm_mapValue_toAlgHom`: the norm of a point `b` of `T(K)` is `b ^ [L : K]`.
* `AlgHom.galoisNorm_mapValue_algEquiv`, `AlgHom.galoisNorm_mapValue_gal`: compatibility with
  isomorphisms of extensions, and invariance under `Gal(L/K)`.
* `AlgHom.galoisNorm_galoisNorm`: transitivity in a tower of fields.
* `AlgHom.galoisNorm_mapDomain`: naturality in the group.
-/

public section

open WithConv

namespace AlgHom

variable {R H : Type*} [CommSemiring R] [Semiring H] [_root_.HopfAlgebra R H]
  (K : Type*) {L : Type*} [Field K] [Field L] [Algebra R K] [Algebra R L] [Algebra K L]
  [IsScalarTower R K L]

variable [Coalgebra.IsCocomm R H] [FiniteDimensional K L] [IsGalois K L]

/-- The product of the Galois conjugates of a point comes from a point with values in `K`. -/
private theorem prod_mapValue_mem_range (t : WithConv (H →ₐ[R] L)) :
    ∏ γ : Gal(L/K), mapValue ((γ : L →ₐ[K] L).restrictScalars R) t ∈
      (mapValue (H := H) (IsScalarTower.toAlgHom R K L)).range := by
  refine (mem_range_mapValue_toAlgHom_iff K).2 fun δ ↦ ?_
  rw [map_prod]
  refine Fintype.prod_equiv (Equiv.mulLeft δ) _ _ fun γ ↦ ?_
  rw [mapValue_mapValue]
  exact congrArg (mapValue · t) (AlgHom.ext fun x ↦ by simp)

/-- **The norm on the points of a commutative affine group.** For a commutative affine group
`T = Spec H` and a finite Galois extension `L / K`, the norm `T(L) → T(K)` sends `t` to the product
of its conjugates under `Gal(L/K)`; see `AlgHom.mapValue_galoisNorm`. -/
noncomputable def galoisNorm : WithConv (H →ₐ[R] L) →* WithConv (H →ₐ[R] K) :=
  (MonoidHom.ofInjective (f := mapValue (H := H) (IsScalarTower.toAlgHom R K L))
      (mapValue_injective (algebraMap K L).injective)).symm.toMonoidHom.comp
    { toFun t := ⟨_, prod_mapValue_mem_range K t⟩
      map_one' := Subtype.ext (Finset.prod_eq_one fun _ _ ↦ map_one _)
      map_mul' s t := Subtype.ext <|
        (Finset.prod_congr rfl fun _ _ ↦ map_mul _ s t).trans Finset.prod_mul_distrib }

/-- In `T(L)`, the norm of `t` is the product of the conjugates of `t`. -/
theorem mapValue_galoisNorm (t : WithConv (H →ₐ[R] L)) :
    mapValue (IsScalarTower.toAlgHom R K L) (galoisNorm K t) =
      ∏ γ : Gal(L/K), mapValue ((γ : L →ₐ[K] L).restrictScalars R) t := by
  rw [galoisNorm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MonoidHom.apply_ofInjective_symm (f := mapValue (H := H) (IsScalarTower.toAlgHom R K L)),
    MonoidHom.coe_mk, OneHom.coe_mk]

variable {K}

/-- The norm of a point `b` with values in `K` is the power `b ^ [L : K]`. -/
theorem galoisNorm_mapValue_toAlgHom (b : WithConv (H →ₐ[R] K)) :
    galoisNorm K (mapValue (IsScalarTower.toAlgHom R K L) b) = b ^ Module.finrank K L := by
  refine mapValue_injective (φ := IsScalarTower.toAlgHom R K L) (algebraMap K L).injective ?_
  rw [mapValue_galoisNorm, map_pow, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card,
    ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun γ _ ↦ (mem_range_mapValue_toAlgHom_iff K).1 ⟨b, rfl⟩ γ

/-- **The norm is compatible with isomorphisms of extensions.** Let `σ : K ≃ K'` and `φ : L ≃ L'` be
compatible isomorphisms of Galois extensions `L / K` and `L' / K'`. The norm of `φ(t)` is the image
under `σ` of the norm of `t`. -/
theorem galoisNorm_mapValue_algEquiv {K' L' : Type*} [Field K'] [Field L'] [Algebra R K']
    [Algebra R L'] [Algebra K' L'] [IsScalarTower R K' L'] [FiniteDimensional K' L']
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
theorem galoisNorm_mapValue_gal (γ : Gal(L/K)) (t : WithConv (H →ₐ[R] L)) :
    galoisNorm K (mapValue ((γ : L →ₐ[K] L).restrictScalars R) t) = galoisNorm K t := by
  rw [← AlgEquiv.toAlgHom_restrictScalars,
    galoisNorm_mapValue_algEquiv .refl (γ.restrictScalars R) γ.commutes, AlgEquiv.refl_toAlgHom,
    mapValue_id, MonoidHom.id_apply]

/-- **Transitivity of the norm** in a tower `M / L / K` of finite Galois extensions. -/
@[simp]
theorem galoisNorm_galoisNorm {M : Type*} [Field M] [Algebra R M] [Algebra K M] [Algebra L M]
    [IsScalarTower R K M] [IsScalarTower R L M] [IsScalarTower K L M] [FiniteDimensional K M]
    [FiniteDimensional L M] [IsGalois K M] [IsGalois L M] (t : WithConv (H →ₐ[R] M)) :
    galoisNorm K (galoisNorm L t) = galoisNorm K t := by
  classical
  refine mapValue_injective (φ := IsScalarTower.toAlgHom R K M) (algebraMap K M).injective ?_
  have h : IsScalarTower.toAlgHom R K M =
    (IsScalarTower.toAlgHom R L M).comp (IsScalarTower.toAlgHom R K L) :=
    AlgHom.ext fun x ↦ IsScalarTower.algebraMap_apply K L M x
  rw [mapValue_galoisNorm, h, ← mapValue_mapValue, mapValue_galoisNorm, map_prod,
    ← Fintype.prod_fiberwise (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L)]
  refine Finset.prod_congr rfl fun γ _ ↦ ?_
  obtain ⟨δ, hδ⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M γ
  have h' : (IsScalarTower.toAlgHom R L M).comp ((γ : L →ₐ[K] L).restrictScalars R) =
      ((δ : M →ₐ[K] M).restrictScalars R).comp (IsScalarTower.toAlgHom R L M) :=
    AlgHom.ext fun x ↦ by rw [← hδ]; exact AlgEquiv.restrictNormal_commutes δ L x
  rw [mapValue_mapValue, h', ← mapValue_mapValue, mapValue_galoisNorm, map_prod]
  refine Eq.trans ?_ (MonoidHom.prod_fiber_eq_prod_ker_mul_left _ hδ
    fun δ : Gal(M/K) ↦ mapValue ((δ : M →ₐ[K] M).restrictScalars R) t).symm
  let e := (AlgEquiv.restrictNormalHom L).kerEquivOfRestrictNormalHom (.refl Gal(M/K))
    (.id Gal(L/K)) Function.injective_id fun _ ↦ rfl
  have he (ε) (x : M) : e ε x = ε.val x := MonoidHom.kerEquivOfRestrictNormalHom_apply ..
  refine (Fintype.prod_equiv e.toEquiv _ _ fun ε ↦ ?_).symm
  rw [mapValue_mapValue]
  exact congrArg (mapValue · t) (AlgHom.ext fun x ↦ congrArg δ (he ε x).symm)

/-- **Naturality in the group.** For a morphism `φ : H →ₐc[R] H'` of coordinate rings, that is, a
homomorphism of groups from `Spec H'` to `Spec H`, the norm of the image of a point is the image of
its norm. -/
theorem galoisNorm_mapDomain {H' : Type*} [Semiring H'] [_root_.HopfAlgebra R H']
    [Coalgebra.IsCocomm R H'] (φ : H →ₐc[R] H') (t : WithConv (H' →ₐ[R] L)) :
    galoisNorm K (BialgHom.mapDomain φ t) = BialgHom.mapDomain φ (galoisNorm K t) := by
  refine mapValue_injective (φ := IsScalarTower.toAlgHom R K L) (algebraMap K L).injective ?_
  rw [mapValue_galoisNorm, ← BialgHom.mapDomain_mapValue_apply, mapValue_galoisNorm, map_prod]
  exact Finset.prod_congr rfl fun γ _ ↦ (BialgHom.mapDomain_mapValue_apply ..).symm

end AlgHom
