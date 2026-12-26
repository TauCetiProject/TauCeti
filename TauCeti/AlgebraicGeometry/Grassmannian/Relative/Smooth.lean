/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Properties

import TauCeti.AlgebraicGeometry.Grassmannian.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

/-!
# Smoothness of the relative Grassmannian

Let `E` be a vector bundle on a scheme `X`. The relative Grassmannian `G(k, E)` of rank-`k`
quotients of `E` is smooth over `X`. If `E` has constant rank `n`, its relative dimension is
`k * (n - k)`.

## Main results

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.smooth_grassmannianToBase`: smoothness, for a
  vector bundle of arbitrary rank.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.smoothOfRelativeDimension_grassmannianToBase`:
  the relative dimension, for a vector bundle of constant rank.
-/

public section

universe u

open AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry Scheme.Modules

variable {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X) (k : ℕ)

/-- **The Grassmannian of a vector bundle is smooth** over the base scheme. -/
instance smooth_grassmannianToBase : Smooth (grassmannianToBase E.obj k) :=
  -- instance search does not find that `Smooth` is local on the target
  have := HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Smooth)
  (grassmannianToBase_iff E.obj k @Smooth).mpr fun U ↦
    have ⟨_, _⟩ := E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.mp E.property U U.property
    Module.Grassmannian.smooth_toSpec _ _ k

/-- **Relative dimension of the Grassmannian of a vector bundle.** If `E` has constant rank `n`,
then `G(k, E)` is smooth over the base scheme of relative dimension `k * (n - k)`. For `k > n` the
Grassmannian is empty. -/
theorem smoothOfRelativeDimension_grassmannianToBase {n : ℕ} (hE : ∀ x, E.rank x = n) :
    SmoothOfRelativeDimension (k * (n - k)) (grassmannianToBase E.obj k) :=
  (grassmannianToBase_iff E.obj k (@SmoothOfRelativeDimension _)).mpr fun U ↦
    have ⟨_, _⟩ := E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.mp E.property U U.property
    Module.Grassmannian.smoothOfRelativeDimension_toSpec k
      ((E.forall_rankAtStalk_sections_iff (P := (· = n))).mpr hE U)

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
