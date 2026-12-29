/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Infinitesimal.BaseChange
public import TauCeti.RingTheory.Grassmannian.DualNumber

import TauCeti.Algebra.TrivSqZeroExt.TensorProduct
import TauCeti.LinearAlgebra.TensorProduct.Prod

/-!
# The tangent space of the Grassmannian at a point

Let `M` be a module over a commutative ring `R` and `N` a point of the Grassmannian of `M` with
values in an `R`-algebra `A`, that is, a submodule of `A ⊗[R] M` whose quotient `Q` is finite and
projective of constant rank `k`. The tangent space at `N` of the functor `A ↦ G(k, A ⊗[R] M; A)`
is the `A`-module of linear maps `N → Q`. The functor is infinitesimally linear, so its tangent
spaces carry an intrinsic module structure, and the identification is linear for it. It is
compatible with base change `A → B`.

## Main definitions

* `Module.Grassmannian.toFunctorObj`: a point of `G(k, A ⊗[R] M; A)` as a value of the functor.
* `Module.Grassmannian.tangentSpaceLinearEquiv`: the tangent space at `N` is `N →ₗ[A] Q`.

## Main results

* `Module.Grassmannian.isInfinitesimallyLinear_functor`: the Grassmannian functor is
  infinitesimally linear.
* `Module.Grassmannian.tangentSpaceLinearEquiv_symm_apply_val`: the tangent vector of a linear map
  `φ : N → Q` is the deformation `N.dualNumberLift φ` of `N` along `φ`.
* `Module.Grassmannian.tangentSpaceLinearEquiv_apply_eq_iff`: the linear map of a tangent vector
  sends `n` to the class of `v` if and only if `n + ε v` lies in the tangent vector.
* `Module.Grassmannian.tangentSpaceLinearEquiv_baseChange`: compatibility with `A → B`.

## References

* M. Demazure and P. Gabriel, *Groupes algébriques*, Tome I, Chapitre II, §4, for tangent spaces
  of functors.
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I* (1971), 9.7, for the
  Grassmannian of quotients.
-/

public section

universe u

open CategoryTheory Opposite TensorProduct TrivSqZeroExt _root_.CommAlgCat TauCeti
  TauCeti.FunctorOfPoints

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {k : ℕ}

/-- The Grassmannian functor is infinitesimally linear: a point over `A ⊕ (I × J)` is a pair of
points over `A ⊕ I` and `A ⊕ J` with the same reduction over `A`. -/
instance isInfinitesimallyLinear_functor :
    IsInfinitesimallyLinear (unopUnop (CommAlgCat.{u} R) ⋙ functor (R := R) (M := M) k) where
  isPullback A I J := by
    intros
    -- By definition (`functor_map`) the functor sends a map of algebras `f` to `map f`. The types
    -- given to `h₁`, `h₂` and `h` and the two uses of `change` below state equalities in this form.
    refine (Limits.Types.isPullback_iff _ _ _ _).mpr ⟨?_, ?_, ?_⟩
    · rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, ← op_comp, ← op_comp,
        sqZeroExtMap_fst, sqZeroExtMap_fst]
    · rintro (u : G(k, _; _)) (u' : G(k, _; _))
        ⟨(h₁ : map ((TrivSqZeroExt.map (.fst A I J)).restrictScalars R) u =
            map ((TrivSqZeroExt.map (.fst A I J)).restrictScalars R) u'),
          (h₂ : map ((TrivSqZeroExt.map (.snd A I J)).restrictScalars R) u =
            map ((TrivSqZeroExt.map (.snd A I J)).restrictScalars R) u')⟩
      have hfst (u : G(k, TrivSqZeroExt A (I × J) ⊗[R] M; TrivSqZeroExt A (I × J))) :
          map (fstHom R A (I × J)) u = map (fstHom R A I)
            (map ((TrivSqZeroExt.map (LinearMap.fst A I J)).restrictScalars R) u) := by
        rw [← map_comp]
        congr 1
        ext <;> simp
      obtain ⟨N, hu⟩ : ∃ N, map (fstHom R A (I × J)) u = N := ⟨_, rfl⟩
      have hu' : map (fstHom R A (I × J)) u' = N := by
        rw [← hu, hfst, hfst, h₁]
      obtain ⟨φ, rfl⟩ := exists_squareZeroLift_eq u hu
      obtain ⟨φ', rfl⟩ := exists_squareZeroLift_eq u' hu'
      rw [map_trivSqZeroExtMap_squareZeroLift, map_trivSqZeroExtMap_squareZeroLift,
        squareZeroLift_inj] at h₁ h₂
      refine congrArg _ <| LinearMap.ext fun n ↦ ?_
      have h₁n := LinearMap.congr_fun h₁ n
      have h₂n := LinearMap.congr_fun h₂ n
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at h₁n h₂n
      rw [← rTensor_inl_fst_add_inr_snd (φ n), h₁n, h₂n, rTensor_inl_fst_add_inr_snd]
    · rintro (u₁ : G(k, _; _)) (u₂ : G(k, _; _))
        (h : map (fstHom R A I) u₁ = map (fstHom R A J) u₂)
      obtain ⟨φ₁, h₁⟩ := exists_squareZeroLift_eq (N := map (fstHom R A I) u₁) u₁ rfl
      obtain ⟨φ₂, h₂⟩ := exists_squareZeroLift_eq (N := map (fstHom R A I) u₁) u₂ h.symm
      refine ⟨squareZeroLift _ ((LinearMap.inl A I J).rTensor _ ∘ₗ φ₁ +
        (LinearMap.inr A I J).rTensor _ ∘ₗ φ₂), ?_, ?_⟩
      · change map ((TrivSqZeroExt.map (.fst A I J)).restrictScalars R) _ = u₁
        rw [LinearMap.fst_eq_coprod, map_trivSqZeroExtMap_coprod_squareZeroLift]
        simpa using h₁
      · change map ((TrivSqZeroExt.map (.snd A I J)).restrictScalars R) _ = u₂
        rw [LinearMap.snd_eq_coprod, map_trivSqZeroExtMap_coprod_squareZeroLift]
        simpa using h₂

section TangentSpace

/-! In this section the values of the functor on `sqZeroExtMap`, `sqZeroExtFst` and
`dualNumberBaseChange` are identified with `map` by definition (`functor_map`). -/

variable {A : CommAlgCat.{u} R} (N : G(k, A ⊗[R] M; A))

/-- A point of `G(k, A ⊗[R] M; A)` as a value at `A` of the Grassmannian functor, in the form used
by `TauCeti.FunctorOfPoints.tangentSpace`. -/
abbrev toFunctorObj :
    (unopUnop (CommAlgCat.{u} R) ⋙ functor (R := R) (M := M) k).obj (op (op A)) := N

/-- The tangent vector at `N` given by a linear map `φ : N → (A ⊗[R] M) ⧸ N`: the deformation of `N`
along `φ`. In public statements this is `N.tangentSpaceLinearEquiv.symm φ`. -/
private noncomputable def tangentVector (φ : N.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N.toSubmodule) :
    tangentSpace _ N.toFunctorObj :=
  .mk (N.dualNumberLift φ) (map_fstHom_dualNumberLift φ)

private theorem tangentVector_val (φ : N.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N.toSubmodule) :
    (N.tangentVector φ).val = N.dualNumberLift φ :=
  tangentSpace.mk_val _ _

private theorem tangentVector_add (φ ψ : N.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N.toSubmodule) :
    N.tangentVector (φ + ψ) = N.tangentVector φ + N.tangentVector ψ := by
  ext1
  let e := (TensorProduct.lid A ((A ⊗[R] M) ⧸ N.toSubmodule)).symm.toLinearMap
  let u := N.squareZeroLift
    ((LinearMap.inl A A A).rTensor _ ∘ₗ e ∘ₗ φ + (LinearMap.inr A A A).rTensor _ ∘ₗ e ∘ₗ ψ)
  rw [tangentSpace.add_val_of_fst_snd u, tangentVector_val]
  · have h : N.dualNumberLift (φ + ψ) = N.squareZeroLift
        (LinearMap.id.rTensor _ ∘ₗ e ∘ₗ φ + LinearMap.id.rTensor _ ∘ₗ e ∘ₗ ψ) := by
      simp [dualNumberLift_eq_squareZeroLift, e, LinearMap.comp_add]
    exact h.trans (map_trivSqZeroExtMap_coprod_squareZeroLift _ _ _ _).symm
  · rw [LinearMap.fst_eq_coprod, tangentVector_val]
    refine (map_trivSqZeroExtMap_coprod_squareZeroLift _ _ _ _).trans ?_
    simp [dualNumberLift_eq_squareZeroLift, e]
  · rw [LinearMap.snd_eq_coprod, tangentVector_val]
    refine (map_trivSqZeroExtMap_coprod_squareZeroLift _ _ _ _).trans ?_
    simp [dualNumberLift_eq_squareZeroLift, e]

private theorem tangentVector_smul (a : A)
    (φ : N.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N.toSubmodule) :
    N.tangentVector (a • φ) = a • N.tangentVector φ := by
  ext1
  rw [tangentSpace.smul_val, tangentVector_val, tangentVector_val,
    dualNumberLift_eq_squareZeroLift, dualNumberLift_eq_squareZeroLift]
  refine Eq.trans ?_ (map_trivSqZeroExtMap_squareZeroLift _ _).symm
  congr 1
  ext
  simp

/-- The tangent space of the Grassmannian at `N` is the `A`-module of linear maps
`N → (A ⊗[R] M) ⧸ N`. -/
noncomputable def tangentSpaceLinearEquiv :
    tangentSpace _ N.toFunctorObj ≃ₗ[A]
      (N.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N.toSubmodule) :=
  .symm <| .ofBijective
    { toFun := N.tangentVector
      map_add' := N.tangentVector_add
      map_smul' := N.tangentVector_smul }
    ⟨fun φ ψ h ↦ dualNumberLift_injective <| (N.tangentVector_val φ).symm.trans <|
        (congrArg tangentSpace.val h).trans (N.tangentVector_val ψ),
      fun v ↦ (exists_dualNumberLift_eq v.val v.map_val).imp fun φ h ↦
        tangentSpace.ext ((N.tangentVector_val φ).trans h)⟩

/-- The tangent vector of a linear map `φ` is the deformation of `N` along `φ`. -/
@[simp]
theorem tangentSpaceLinearEquiv_symm_apply_val
    (φ : N.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N.toSubmodule) :
    (N.tangentSpaceLinearEquiv.symm φ).val =
      (N.dualNumberLift φ).toFunctorObj (A := A.sqZeroExt A) :=
  N.tangentVector_val φ

/-- A tangent vector is the deformation of `N` along its linear map. -/
@[simp]
theorem dualNumberLift_tangentSpaceLinearEquiv (v : tangentSpace _ N.toFunctorObj) :
    (N.dualNumberLift (N.tangentSpaceLinearEquiv v)).toFunctorObj (A := A.sqZeroExt A) =
      v.val := by
  rw [← tangentSpaceLinearEquiv_symm_apply_val, LinearEquiv.symm_apply_apply]

variable {N}

/-- The linear map of a tangent vector `u` sends `n` to the class of `v` if and only if `n + ε v`
lies in the submodule `u`. -/
theorem tangentSpaceLinearEquiv_apply_eq_iff {u : tangentSpace _ N.toFunctorObj}
    {n : N.toSubmodule} {v : A ⊗[R] M} :
    N.tangentSpaceLinearEquiv u n = N.toSubmodule.mkQ v ↔
      (inlAlgHom R A A).toLinearMap.rTensor M n + ((inrHom A A).restrictScalars R).rTensor M v ∈
        toSubmodule (R := DualNumber A) (M := DualNumber A ⊗[R] M) (k := k) u.val := by
  rw [← dualNumberLift_tangentSpaceLinearEquiv]
  exact ⟨fun h ↦ inl_add_inr_mem_dualNumberLift.mpr ⟨n.property, h⟩,
    fun h ↦ (inl_add_inr_mem_dualNumberLift.mp h).2⟩

/-- The linear map of the base change of `u` along `f : A → B` is the base change of the linear map
of `u`: if the latter sends `n` to the class of `v`, the former sends the image of `n` to the class
of the image of `v`. By `map_toSubmodule_eq_span` the images of the `n` span the base change of `N`,
so this determines the former. -/
theorem tangentSpaceLinearEquiv_baseChange {B : CommAlgCat.{u} R} (f : A ⟶ B)
    {u : tangentSpace _ N.toFunctorObj} {n : N.toSubmodule} {v : A ⊗[R] M}
    (h : N.tangentSpaceLinearEquiv u n = N.toSubmodule.mkQ v) :
    (map f.hom N).tangentSpaceLinearEquiv (tangentSpace.baseChange f u)
        ⟨_, rTensor_mem_map f.hom n.property⟩ =
      (map f.hom N).toSubmodule.mkQ (f.hom.toLinearMap.rTensor M v) := by
  have h' := rTensor_mem_map f.hom.dualNumberMap (tangentSpaceLinearEquiv_apply_eq_iff.mp h)
  rw [map_add, rTensor_rTensor_inlAlgHom _ f.hom.toLinearMap (by simp),
    rTensor_rTensor_inrHom _ f.hom.toLinearMap (fun a ↦ by ext <;> simp)] at h'
  -- by definition, base change of tangent vectors is `map` along `f.hom.dualNumberMap`
  have hu : (tangentSpace.baseChange f u).val = map f.hom.dualNumberMap u.val :=
    tangentSpace.baseChange_val f u
  exact tangentSpaceLinearEquiv_apply_eq_iff.mpr (hu ▸ h')

end TangentSpace

end Module.Grassmannian
