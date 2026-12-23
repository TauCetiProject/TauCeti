/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Projective.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.LocalRing.Module

/-!
# Determinants of products, transposes and composites on finite projective modules

The determinant `LinearMap.projectiveDet` of an endomorphism of a finite projective module is
computed through any splitting `π ∘ σ = id` off a free module of finite rank. Products of
splittings split products, and transposes of a splitting split the dual module, so:

* `LinearMap.projectiveDet_prodMap`: `det (f × g) = det f * det g`;
* `LinearMap.projectiveDet_dualMap`: `det fᵗ = det f`.

These extend `LinearMap.det_prodMap` and `LinearMap.det_dualMap` from free to projective modules.

For linear maps `f : M → N` and `g : N → M` between modules of equal rank at every prime, the
endomorphisms `g ∘ f` of `M` and `f ∘ g` of `N` have the same determinant
(`LinearMap.projectiveDet_comp_comm`). After localizing at a maximal ideal, `M` and `N` are free of
equal rank, and an isomorphism between them makes this the commutativity of `det` on endomorphisms.
Without equal ranks it fails: for `M = 0` and `N = R ≠ 0` the two determinants are `1` and `0`.
-/

public section

open Module

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Module.Finite R M] [Module.Projective R M]

/-- **The determinant of a product** of endomorphisms of finite projective modules is the product
of the determinants. -/
@[simp]
theorem projectiveDet_prodMap [Module.Finite R N] [Module.Projective R N] (f : Module.End R M)
    (g : Module.End R N) : projectiveDet (f.prodMap g) = projectiveDet f * projectiveDet g := by
  obtain ⟨n, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  obtain ⟨n', π', σ', -, -, h'⟩ := Module.Finite.exists_comp_eq_id_of_projective R N
  have hp : (π.prodMap π') ∘ₗ (σ.prodMap σ') = id := by
    rw [prodMap_comp, h, h', prodMap_id]
  rw [projectiveDet_eq_det_of_comp_eq_id _ _ hp, projectiveDet_eq_det_of_comp_eq_id π σ h,
    projectiveDet_eq_det_of_comp_eq_id π' σ' h', ← det_prodMap]
  refine congrArg LinearMap.det ?_
  ext <;> simp

/-- **The determinant of the transpose** of an endomorphism of a finite projective module is its
determinant. -/
@[simp]
theorem projectiveDet_dualMap (f : Module.End R M) : projectiveDet f.dualMap = projectiveDet f := by
  obtain ⟨n, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  have hd : σ.dualMap ∘ₗ π.dualMap = id := by
    ext φ x
    simpa using congrArg φ (LinearMap.congr_fun h x)
  rw [projectiveDet_eq_det_of_comp_eq_id _ _ hd, projectiveDet_eq_det_of_comp_eq_id π σ h,
    ← det_dualMap (σ ∘ₗ f ∘ₗ π + (1 - σ ∘ₗ π))]
  congr 1
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
  simp

open TensorProduct in
/-- **The determinants of `g ∘ f` and `f ∘ g` agree** for linear maps `f : M → N` and `g : N → M`
between finite projective modules of equal rank at every prime. -/
theorem projectiveDet_comp_comm [Module.Finite R N] [Module.Projective R N]
    (h : rankAtStalk (R := R) M = rankAtStalk N) (f : M →ₗ[R] N) (g : N →ₗ[R] M) :
    projectiveDet (g ∘ₗ f) = projectiveDet (f ∘ₗ g) := by
  refine Module.eq_of_localization_maximal (fun P _ ↦ Localization.AtPrime P)
    (fun P _ ↦ Algebra.linearMap R (Localization.AtPrime P)) _ _ fun P _ ↦ ?_
  let A := Localization.AtPrime P
  have : Module.Free A (A ⊗[R] M) := Module.free_of_flat_of_isLocalRing
  have : Module.Free A (A ⊗[R] N) := Module.free_of_flat_of_isLocalRing
  have hr : finrank A (A ⊗[R] M) = finrank A (A ⊗[R] N) := by
    simpa only [rankAtStalk_eq_finrank_tensorProduct] using congrFun h ⟨P, inferInstance⟩
  let e : (A ⊗[R] M) ≃ₗ[A] (A ⊗[R] N) := LinearEquiv.ofFinrankEq _ _ hr
  simp only [Algebra.linearMap_apply, ← projectiveDet_baseChange, baseChange_comp]
  -- Conjugating by `e` makes both factors endomorphisms of `A ⊗ M`.
  rw [← projectiveDet_conj (g.baseChange A ∘ₗ f.baseChange A) e]
  have h1 : (e : A ⊗[R] M →ₗ[A] A ⊗[R] N) ∘ₗ (g.baseChange A ∘ₗ f.baseChange A) ∘ₗ
      (e.symm : A ⊗[R] N →ₗ[A] A ⊗[R] M) =
      ((e : A ⊗[R] M →ₗ[A] A ⊗[R] N) ∘ₗ g.baseChange A) ∘ₗ
        (f.baseChange A ∘ₗ (e.symm : A ⊗[R] N →ₗ[A] A ⊗[R] M)) := by
    simp only [comp_assoc]
  have h2 : f.baseChange A ∘ₗ g.baseChange A =
      (f.baseChange A ∘ₗ (e.symm : A ⊗[R] N →ₗ[A] A ⊗[R] M)) ∘ₗ
        ((e : A ⊗[R] M →ₗ[A] A ⊗[R] N) ∘ₗ g.baseChange A) := by
    ext; simp
  rw [h1, h2, projectiveDet_comp, projectiveDet_comp, mul_comm]

end LinearMap
