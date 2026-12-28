/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.AlgebraicGeometry.Limits.Affine.Basic

/-!
# Finite products of affine étale objects

Over an affine scheme `X`, finite products in `X.Etale` preserve affineness of the
underlying schemes. In particular, for a surjective étale map `U ⟶ X` with `U` affine,
every term of its Čech nerve is affine.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

universe u v

/-- A finite fibre product of affine étale schemes over an affine base is affine. -/
instance Etale.isAffine_pi_left {X : Scheme.{u}} [IsAffine X] {ι : Type v} [Finite ι]
    (V : ι → X.Etale) [∀ i, IsAffine (V i).left] : IsAffine (∏ᶜ V).left := by
  have (i : ι) : IsAffine ((Etale.forget X).obj (V i)).left := by
    rw [Etale.forget_obj_left]
    infer_instance
  simpa only [Etale.forget_obj_left] using
    IsAffine.of_isIso (X := ((Etale.forget X).obj (∏ᶜ V)).left)
      (PreservesProduct.iso (Etale.forget X) V).hom.left

end AlgebraicGeometry.Scheme
