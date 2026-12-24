/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Open subschemes of affine schemes

General facts about the opens of an affine scheme, regarded as schemes. The whole space of an
affine scheme, as an open subscheme, is affine (`Scheme.Opens.isAffine_top`), so results about
affine or quasi-affine open subschemes apply to it by instance search.
-/

public section

universe u

namespace AlgebraicGeometry.Scheme.Opens

/-- The whole space of an affine scheme, as an open subscheme, is affine. -/
instance isAffine_top (X : Scheme.{u}) [IsAffine X] : IsAffine (⊤ : X.Opens).toScheme :=
  isAffineOpen_top X

end AlgebraicGeometry.Scheme.Opens
