/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.TensorProduct.Galois

/-!
# Galois descent of linear maps

Let `L/K` be a finite Galois extension. An automorphism `σ` of `L` over `K` acts on
`L ⊗[K] V` by `σ ⊗ id`. An `L`-linear map `L ⊗[K] V →ₗ[L] L ⊗[K] W` commutes with all
these actions if and only if it is the base change of a `K`-linear map `V →ₗ[K] W`.
This map is unique.

## Main results

* `TauCeti.GaloisDescent.one_tmul_injective`: the map `w ↦ 1 ⊗ₜ w` is injective.
* `TauCeti.GaloisDescent.existsUnique_baseChange_eq_iff`: an `L`-linear map commutes with all
  `σ ⊗ id` if and only if it is the base change of a unique `K`-linear map.

## References

* N. Saavedra Rivano, *Catégories Tannakiennes*, Lecture Notes in Mathematics 265 (1972),
  Chapter III, 1.2 (Galois descent).
-/

public section

open scoped TensorProduct

namespace TauCeti.GaloisDescent

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The map `w ↦ 1 ⊗ₜ w` from `W` to `L ⊗[K] W` is injective. -/
theorem one_tmul_injective (w w' : W) (h : (1 : L) ⊗ₜ[K] w = 1 ⊗ₜ[K] w') : w = w' := by
  have hinj : Function.Injective (LinearMap.toSpanSingleton K L (1 : L)) := by
    intro a b hab
    apply (algebraMap K L).injective
    simpa [Algebra.smul_def] using hab
  obtain ⟨ell, hell⟩ :=
    LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hinj)
  have hell1 : ell 1 = 1 := by
    simpa using LinearMap.congr_fun hell 1
  let p : L ⊗[K] W →ₗ[K] W :=
    (TensorProduct.lid K W).toLinearMap ∘ₗ TensorProduct.map ell LinearMap.id
  have key : ∀ u : W, p ((1 : L) ⊗ₜ[K] u) = u := fun u => by
    simp [p, hell1]
  calc w = p ((1 : L) ⊗ₜ[K] w) := (key w).symm
    _ = p ((1 : L) ⊗ₜ[K] w') := by rw [h]
    _ = w' := key w'

/-- For a finite Galois extension `L/K`, an `L`-linear map `L ⊗[K] V →ₗ[L] L ⊗[K] W`
commutes with all maps `σ ⊗ id` if and only if it is the base change of a unique `K`-linear
map `V →ₗ[K] W`. -/
theorem existsUnique_baseChange_eq_iff [IsGalois K L]
    [FiniteDimensional K V] (F : L ⊗[K] V →ₗ[L] L ⊗[K] W) :
    (∀ (σ : L ≃ₐ[K] L) (x : L ⊗[K] V),
        F (TensorProduct.map σ.toLinearMap LinearMap.id x) =
          TensorProduct.map σ.toLinearMap LinearMap.id (F x)) ↔
      ∃! f : V →ₗ[K] W, f.baseChange L = F := by
  constructor
  · intro H
    let c := Module.finBasis K V
    have hw : ∀ i, ∃ w : W, (1 : L) ⊗ₜ[K] w = F ((1 : L) ⊗ₜ[K] c i) := fun i =>
      (tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq
        (k := K) (L := L) (A := W) (F ((1 : L) ⊗ₜ[K] c i))).mp fun σ => by
        rw [← H σ]
        simp
    choose w hw using hw
    refine ⟨c.constr K w, ?_, ?_⟩
    · refine (c.baseChange L).ext fun i => ?_
      rw [Module.Basis.baseChange_apply, LinearMap.baseChange_tmul, Module.Basis.constr_basis]
      exact hw i
    · intro f' hf'
      have hF : f'.baseChange L = F := hf'
      refine c.ext fun i => ?_
      rw [Module.Basis.constr_basis]
      refine one_tmul_injective (K := K) (L := L) _ _ ?_
      rw [hw i, ← hF, LinearMap.baseChange_tmul]
  · rintro ⟨f, hf, -⟩ σ x
    have hF : f.baseChange L = F := hf
    rw [← hF]
    refine TensorProduct.inductionOn (motive := fun y : L ⊗[K] V =>
      (f.baseChange L) (TensorProduct.map σ.toLinearMap LinearMap.id y) =
        TensorProduct.map σ.toLinearMap LinearMap.id ((f.baseChange L) y)) x ?_ ?_
    · intro a v
      simp [LinearMap.baseChange_tmul]
    · intro y z hy hz
      simp only [map_add, hy, hz]

end TauCeti.GaloisDescent
