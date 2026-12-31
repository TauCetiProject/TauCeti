/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Extension of scalars of maps between scalar extensions along an algebra map

Let `M` and `N` be modules over a commutative semiring `R`, and let `g : S → S'` be a homomorphism
of `R`-algebras. An `S`-linear map `f : S ⊗[R] M → S ⊗[R] N` extends to the `S'`-linear map
`S' ⊗[R] M → S' ⊗[R] N` which sends `1 ⊗ m` to the image of `f (1 ⊗ m)` under `g ⊗ id`. So the
linear maps, and the linear equivalences, between the scalar extensions of `M` and `N` form functors
of the `R`-algebra `S`. Unlike `LinearEquiv.baseChangeOfTower`, the map `g` is not required to be
the structure map of an algebra, so these functors can be evaluated on every morphism of the
category of `R`-algebras.

## Main definitions

* `LinearMap.baseChangeAlgHom g f`: the extension of scalars of `f : S ⊗[R] M →ₗ[S] S ⊗[R] N` along
  `g : S →ₐ[R] S'`.
* `LinearEquiv.baseChangeAlgHom g e`: the same for a linear equivalence.

## Main results

* `LinearMap.baseChangeAlgHom_rTensor`: the extension commutes with the maps `g ⊗ id`.
* `LinearMap.baseChangeAlgHom_id_left`, `LinearMap.baseChangeAlgHom_baseChangeAlgHom`: functoriality
  in `g`.
* `LinearMap.baseChangeAlgHom_comp`, `LinearMap.baseChangeAlgHom_id`: functoriality in `f`.
* `LinearMap.baseChangeAlgHom_baseChange`: the extension of `h.baseChange S` is `h.baseChange S'`.
-/

public section

open TensorProduct

variable {R S S' S'' M N P : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [CommSemiring S'] [Algebra R S'] [CommSemiring S''] [Algebra R S''] [AddCommMonoid M]
  [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

namespace LinearMap

/-- The extension of scalars along a homomorphism `g : S → S'` of `R`-algebras of an `S`-linear map
`f : S ⊗[R] M → S ⊗[R] N`: the `S'`-linear map `S' ⊗[R] M → S' ⊗[R] N` which sends `1 ⊗ m` to the
image of `f (1 ⊗ m)` under `g ⊗ id`. -/
noncomputable def baseChangeAlgHom (g : S →ₐ[R] S') (f : S ⊗[R] M →ₗ[S] S ⊗[R] N) :
    S' ⊗[R] M →ₗ[S'] S' ⊗[R] N :=
  liftBaseChange S' (g.toLinearMap.rTensor N ∘ₗ f.restrictScalars R ∘ₗ TensorProduct.mk R S M 1)

@[simp]
theorem baseChangeAlgHom_tmul (g : S →ₐ[R] S') (f : S ⊗[R] M →ₗ[S] S ⊗[R] N) (s : S') (m : M) :
    baseChangeAlgHom g f (s ⊗ₜ[R] m) = s • g.toLinearMap.rTensor N (f (1 ⊗ₜ[R] m)) :=
  liftBaseChange_tmul ..

/-- The extension of scalars of `f` along `g` commutes with the maps `g ⊗ id`. -/
@[simp]
theorem baseChangeAlgHom_rTensor (g : S →ₐ[R] S') (f : S ⊗[R] M →ₗ[S] S ⊗[R] N)
    (x : S ⊗[R] M) :
    baseChangeAlgHom g f (g.toLinearMap.rTensor M x) = g.toLinearMap.rTensor N (f x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s m =>
    -- `s ⊗ m = s • (1 ⊗ m)`, and `g ⊗ id` is semilinear over `g`
    have h (y : S ⊗[R] N) : g.toLinearMap.rTensor N (s • y) = g s • g.toLinearMap.rTensor N y := by
      induction y with
      | add y y' hy hy' => simp only [smul_add, map_add, hy, hy']
      | tmul t n => simp [smul_tmul']
    rw [rTensor_tmul, AlgHom.toLinearMap_apply, baseChangeAlgHom_tmul, ← h, ← map_smul,
      smul_tmul', smul_eq_mul, mul_one]

@[simp]
theorem baseChangeAlgHom_id_left (f : S ⊗[R] M →ₗ[S] S ⊗[R] N) :
    baseChangeAlgHom (AlgHom.id R S) f = f :=
  (liftBaseChangeEquiv _).symm.injective <| LinearMap.ext fun m ↦ by simp [AlgHom.toLinearMap_id]

@[simp]
theorem baseChangeAlgHom_baseChangeAlgHom (g : S →ₐ[R] S') (g' : S' →ₐ[R] S'')
    (f : S ⊗[R] M →ₗ[S] S ⊗[R] N) :
    baseChangeAlgHom g' (baseChangeAlgHom g f) = baseChangeAlgHom (g'.comp g) f :=
  (liftBaseChangeEquiv _).symm.injective <| LinearMap.ext fun m ↦ by
    have h := baseChangeAlgHom_rTensor g f (1 ⊗ₜ[R] m)
    rw [rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at h
    rw [liftBaseChangeEquiv_symm_apply, liftBaseChangeEquiv_symm_apply, baseChangeAlgHom_tmul,
      one_smul, h, baseChangeAlgHom_tmul, one_smul, AlgHom.comp_toLinearMap,
      rTensor_comp_apply]

@[simp]
theorem baseChangeAlgHom_comp (g : S →ₐ[R] S') (f' : S ⊗[R] N →ₗ[S] S ⊗[R] P)
    (f : S ⊗[R] M →ₗ[S] S ⊗[R] N) :
    baseChangeAlgHom g (f' ∘ₗ f) = baseChangeAlgHom g f' ∘ₗ baseChangeAlgHom g f :=
  (liftBaseChangeEquiv _).symm.injective <| LinearMap.ext fun m ↦ by simp

@[simp]
theorem baseChangeAlgHom_id (g : S →ₐ[R] S') :
    baseChangeAlgHom g (LinearMap.id : S ⊗[R] M →ₗ[S] S ⊗[R] M) = LinearMap.id :=
  (liftBaseChangeEquiv _).symm.injective <| LinearMap.ext fun m ↦ by simp

/-- The extension of scalars along `g` of the scalar extension of an `R`-linear map `h` to `S` is
the scalar extension of `h` to `S'`. -/
@[simp]
theorem baseChangeAlgHom_baseChange (g : S →ₐ[R] S') (h : M →ₗ[R] N) :
    baseChangeAlgHom g (h.baseChange S) = h.baseChange S' :=
  (liftBaseChangeEquiv _).symm.injective <| LinearMap.ext fun m ↦ by simp

end LinearMap

namespace LinearEquiv

/-- The extension of scalars along a homomorphism `g : S → S'` of `R`-algebras of an `S`-linear
equivalence `S ⊗[R] M ≃ S ⊗[R] N`. -/
noncomputable def baseChangeAlgHom (g : S →ₐ[R] S') (e : S ⊗[R] M ≃ₗ[S] S ⊗[R] N) :
    S' ⊗[R] M ≃ₗ[S'] S' ⊗[R] N :=
  .ofLinearMap (e.toLinearMap.baseChangeAlgHom g) (e.symm.toLinearMap.baseChangeAlgHom g)
    (by rw [← LinearMap.baseChangeAlgHom_comp, LinearEquiv.comp_symm,
      LinearMap.baseChangeAlgHom_id])
    (by rw [← LinearMap.baseChangeAlgHom_comp, LinearEquiv.symm_comp,
      LinearMap.baseChangeAlgHom_id])

@[simp]
theorem coe_baseChangeAlgHom (g : S →ₐ[R] S') (e : S ⊗[R] M ≃ₗ[S] S ⊗[R] N) :
    (e.baseChangeAlgHom g : S' ⊗[R] M →ₗ[S'] S' ⊗[R] N) = e.toLinearMap.baseChangeAlgHom g :=
  (rfl)

@[simp]
theorem baseChangeAlgHom_apply (g : S →ₐ[R] S') (e : S ⊗[R] M ≃ₗ[S] S ⊗[R] N)
    (x : S' ⊗[R] M) : e.baseChangeAlgHom g x = e.toLinearMap.baseChangeAlgHom g x :=
  (rfl)

@[simp]
theorem baseChangeAlgHom_symm (g : S →ₐ[R] S') (e : S ⊗[R] M ≃ₗ[S] S ⊗[R] N) :
    (e.baseChangeAlgHom g).symm = e.symm.baseChangeAlgHom g :=
  (rfl)

@[simp]
theorem baseChangeAlgHom_refl (g : S →ₐ[R] S') :
    (LinearEquiv.refl S (S ⊗[R] M)).baseChangeAlgHom g = LinearEquiv.refl S' (S' ⊗[R] M) :=
  toLinearMap_injective <| LinearMap.baseChangeAlgHom_id g

@[simp]
theorem baseChangeAlgHom_trans (g : S →ₐ[R] S') (e : S ⊗[R] M ≃ₗ[S] S ⊗[R] N)
    (e' : S ⊗[R] N ≃ₗ[S] S ⊗[R] P) :
    (e.trans e').baseChangeAlgHom g = (e.baseChangeAlgHom g).trans (e'.baseChangeAlgHom g) :=
  toLinearMap_injective <| LinearMap.baseChangeAlgHom_comp g e'.toLinearMap e.toLinearMap

@[simp]
theorem baseChangeAlgHom_id_left (e : S ⊗[R] M ≃ₗ[S] S ⊗[R] N) :
    e.baseChangeAlgHom (AlgHom.id R S) = e :=
  toLinearMap_injective <| LinearMap.baseChangeAlgHom_id_left _

@[simp]
theorem baseChangeAlgHom_baseChangeAlgHom (g : S →ₐ[R] S') (g' : S' →ₐ[R] S'')
    (e : S ⊗[R] M ≃ₗ[S] S ⊗[R] N) :
    (e.baseChangeAlgHom g).baseChangeAlgHom g' = e.baseChangeAlgHom (g'.comp g) :=
  toLinearMap_injective <| LinearMap.baseChangeAlgHom_baseChangeAlgHom g g' _

@[simp]
theorem baseChangeAlgHom_baseChange (g : S →ₐ[R] S') (h : M ≃ₗ[R] N) :
    (h.baseChange R S _ _).baseChangeAlgHom g = h.baseChange R S' _ _ :=
  toLinearMap_injective <| LinearMap.baseChangeAlgHom_baseChange g h.toLinearMap

end LinearEquiv
