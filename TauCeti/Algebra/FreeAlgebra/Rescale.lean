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

namespace TauCeti

open FreeAlgebra

variable {R I : Type*} [CommSemiring R]

/-- The free algebra endomorphism sending each generator to its scalar multiple. -/
def freeHalfScale (c : I → R) : FreeAlgebra R I →ₐ[R] FreeAlgebra R I :=
  lift R fun j => c j • ι R j

@[simp]
theorem freeHalfScale_ι (c : I → R) (j : I) : freeHalfScale c (ι R j) = c j • ι R j :=
  lift_ι_apply _ _

/-- When the free generators are homogeneous, rescaling by a character of the degrees
agrees with diagonal scaling by its values on the generator degrees. -/
theorem rescale_toAlgHom_eq_freeHalfScale {G : Type*} [AddMonoid G] [DecidableEq G]
    (𝒯 : G → Submodule R (FreeAlgebra R I)) [GradedAlgebra 𝒯]
    {deg : I → G} (hι : ∀ i, ι R i ∈ 𝒯 (deg i)) (φ : AddChar G R) :
    (GradedAlgebra.rescale 𝒯 φ).toAlgHom = freeHalfScale (fun j => φ (deg j)) := by
  ext j
  simp only [Function.comp_apply, freeHalfScale_ι, GradedAlgHom.coe_toAlgHom,
    GradedAlgebra.rescale_of_mem _ _ (hι j)]

@[simp]
theorem freeHalfScale_one : freeHalfScale (1 : I → R) = AlgHom.id R (FreeAlgebra R I) := by
  ext; simp

theorem freeHalfScale_comp_freeHalfScale (c d : I → R) :
    (freeHalfScale c).comp (freeHalfScale d) = freeHalfScale (c * d) := by
  ext; simp [smul_smul, mul_comm]

@[simp]
theorem freeHalfScale_freeHalfScale (c d : I → R) (x : FreeAlgebra R I) :
    freeHalfScale c (freeHalfScale d x) = freeHalfScale (c * d) x :=
  DFunLike.congr_fun (freeHalfScale_comp_freeHalfScale c d) x

/-- Two diagonal scalings commute. -/
theorem freeHalfScale_comm (c d : I → R) (x : FreeAlgebra R I) :
    freeHalfScale c (freeHalfScale d x) = freeHalfScale d (freeHalfScale c x) := by
  rw [freeHalfScale_freeHalfScale, freeHalfScale_freeHalfScale, mul_comm]

/-- A diagonal scaling does not change the constant term. -/
@[simp]
theorem algebraMapInv_freeHalfScale (c : I → R) (x : FreeAlgebra R I) :
    algebraMapInv (freeHalfScale c x) = algebraMapInv x :=
  DFunLike.congr_fun (show algebraMapInv.comp (freeHalfScale c) = algebraMapInv by ext; simp) x

/-- A diagonal scaling multiplies a word by the product of the scalars of its letters. -/
theorem freeHalfScale_list_prod (c : I → R) (u : List I) :
    freeHalfScale c (u.map (ι R)).prod = (u.map c).prod • (u.map (ι R)).prod := by
  induction u with
  | nil => simp
  | cons j u ih => simp [ih, smul_smul, mul_comm]

/-- Diagonal scalings commute with word reversal. -/
theorem star_freeHalfScale (c : I → R) (x : FreeAlgebra R I) :
    star (freeHalfScale c x) = freeHalfScale c (star x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 j => simp [Algebra.smul_def, Algebra.commutes]
  | mul x y hx hy => simp [hx, hy]
  | add x y hx hy => simp [hx, hy]

end TauCeti
