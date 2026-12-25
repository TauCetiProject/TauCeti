/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Free
public import TauCeti.RingTheory.GradedAlgebra.Rescale

import TauCeti.Algebra.FreeAlgebra
import TauCeti.Algebra.Star.Free

/-!
# Diagonal rescaling of a free algebra

Scaling each generator by a scalar extends to an algebra endomorphism. For homogeneous
generators, rescaling by a character of the degrees is such a diagonal endomorphism.
-/

public section

noncomputable section

namespace FreeAlgebra

variable {R I : Type*} [CommSemiring R]

/-- The free algebra endomorphism sending each generator to its scalar multiple. -/
def diagScale (c : I → R) : FreeAlgebra R I →ₐ[R] FreeAlgebra R I :=
  lift R fun j => c j • ι R j

@[simp]
theorem diagScale_ι (c : I → R) (j : I) : diagScale c (ι R j) = c j • ι R j :=
  lift_ι_apply _ _

/-- A diagonal scaling fixes the image of the relabelling along `f` if its factors on the image of
`f` are `1`. -/
@[simp]
theorem diagScale_lift_ι_comp_of_eq_one {J : Type*} {f : J → I} {c : I → R}
    (hc : ∀ j, c (f j) = 1) (x : FreeAlgebra R J) :
    diagScale c (lift R (ι R ∘ f) x) = lift R (ι R ∘ f) x := by
  have h : (diagScale c).comp (lift R (ι R ∘ f)) = lift R (ι R ∘ f) := by
    ext j
    simp [hc]
  exact DFunLike.congr_fun h x

/-- When the free generators are homogeneous, rescaling by a character of the degrees
agrees with diagonal scaling by its values on the generator degrees. -/
theorem rescale_toAlgHom_eq_diagScale {G : Type*} [AddMonoid G] [DecidableEq G]
    (𝒯 : G → Submodule R (FreeAlgebra R I)) [GradedAlgebra 𝒯]
    {deg : I → G} (hι : ∀ i, ι R i ∈ 𝒯 (deg i)) (φ : AddChar G R) :
    (TauCeti.GradedAlgebra.rescale 𝒯 φ).toAlgHom = diagScale (fun j => φ (deg j)) := by
  ext j
  simp only [Function.comp_apply, diagScale_ι, GradedAlgHom.coe_toAlgHom,
    TauCeti.GradedAlgebra.rescale_of_mem _ _ (hι j)]

@[simp]
theorem diagScale_one : diagScale (1 : I → R) = AlgHom.id R (FreeAlgebra R I) := by
  ext; simp

theorem diagScale_comp_diagScale (c d : I → R) :
    (diagScale c).comp (diagScale d) = diagScale (c * d) := by
  ext; simp [smul_smul, mul_comm]

@[simp]
theorem diagScale_diagScale (c d : I → R) (x : FreeAlgebra R I) :
    diagScale c (diagScale d x) = diagScale (c * d) x :=
  DFunLike.congr_fun (diagScale_comp_diagScale c d) x

/-- Evaluating a diagonally scaled element is evaluating at the scaled images of the generators. -/
theorem lift_diagScale {A : Type*} [Semiring A] [Algebra R A] (c : I → R) (e : I → A)
    (x : FreeAlgebra R I) : lift R e (diagScale c x) = lift R (fun i => c i • e i) x := by
  simp [diagScale, hom_map_lift, Function.comp_def]

/-- Two diagonal scalings commute. -/
theorem diagScale_comm (c d : I → R) (x : FreeAlgebra R I) :
    diagScale c (diagScale d x) = diagScale d (diagScale c x) := by
  rw [diagScale_diagScale, diagScale_diagScale, mul_comm]

/-- A diagonal scaling does not change the constant term. -/
@[simp]
theorem algebraMapInv_diagScale (c : I → R) (x : FreeAlgebra R I) :
    algebraMapInv (diagScale c x) = algebraMapInv x :=
  DFunLike.congr_fun (show algebraMapInv.comp (diagScale c) = algebraMapInv by ext; simp) x

/-- A diagonal scaling multiplies a word by the product of the scalars of its letters. -/
theorem diagScale_list_prod (c : I → R) (u : List I) :
    diagScale c (u.map (ι R)).prod = (u.map c).prod • (u.map (ι R)).prod := by
  induction u with
  | nil => simp
  | cons j u ih => simp [ih, smul_smul, mul_comm]

/-- Diagonal scalings commute with word reversal. -/
theorem star_diagScale (c : I → R) (x : FreeAlgebra R I) :
    star (diagScale c x) = diagScale c (star x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 j => simp [Algebra.smul_def, Algebra.commutes]
  | mul x y hx hy => simp [hx, hy]
  | add x y hx hy => simp [hx, hy]

end FreeAlgebra

namespace TauCeti

open FreeAlgebra

variable {R I : Type*} [CommSemiring R]

/-- If `κ eᵢ = cᵢ eᵢ κ` for every `i`, then `κ x(e) = (c · x)(e) κ` for every `x` in the free
algebra, where `c · x` is the diagonal scaling `θⱼ ↦ cⱼ θⱼ`. -/
theorem mul_lift_eq_lift_diagScale_mul {A : Type*} [Semiring A] [Algebra R A] {e : I → A}
    {κ : A} (c : I → R) (hκ : ∀ i, κ * e i = c i • (e i * κ)) (x : FreeAlgebra R I) :
    κ * lift R e x = lift R e (diagScale c x) * κ := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.commutes]
  | grade1 i => simp [hκ i]
  | mul x y hx hy => rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, map_mul, map_mul, mul_assoc]
  | add x y hx hy => rw [map_add, mul_add, hx, hy, map_add, map_add, add_mul]

/-- If `eᵢ κ' = cᵢ κ' eᵢ` for every `i`, then `x(e) κ' = κ' (c · x)(e)` for every `x` in the free
algebra. -/
theorem lift_mul_eq_mul_lift_diagScale {A : Type*} [Semiring A] [Algebra R A] {e : I → A}
    {κ' : A} (c : I → R) (hκ' : ∀ i, e i * κ' = c i • (κ' * e i)) (x : FreeAlgebra R I) :
    lift R e x * κ' = κ' * lift R e (diagScale c x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.commutes]
  | grade1 i => simp [hκ' i]
  | mul x y hx hy => rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, map_mul, map_mul, mul_assoc]
  | add x y hx hy => rw [map_add, add_mul, hx, hy, map_add, map_add, mul_add]

end TauCeti
