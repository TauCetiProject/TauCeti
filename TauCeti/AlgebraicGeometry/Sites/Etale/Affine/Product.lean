/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Over.Basic
import TauCeti.AlgebraicGeometry.Limits.Affine.SpecIndexedTensorProduct

/-!
# Finite products of affine étale objects

The product of a finite family of affine étale objects over an affine base
is affine because the forgetful functor preserves finite products.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

universe u v

/-- A finite fibre product of affine étale schemes over an affine base is affine. -/
instance Etale.isAffine_pi_left {X : Scheme.{max u v}} [IsAffine X] {ι : Type v} [Finite ι]
    (V : ι → X.Etale) [∀ i, IsAffine (V i).left] : IsAffine (∏ᶜ V).left := by
  let F := Etale.forget X
  have (i : ι) : IsAffine (F.obj (V i)).left := inferInstanceAs (IsAffine (V i).left)
  exact IsAffine.of_isIso (X := (F.obj (∏ᶜ V)).left) (PreservesProduct.iso F V).hom.left

end AlgebraicGeometry.Scheme
