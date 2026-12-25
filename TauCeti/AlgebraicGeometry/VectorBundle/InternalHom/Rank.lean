/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank

/-!
# The rank of the internal Hom of two vector bundles

Let `E` and `F` be finite locally free sheaves on a scheme `X`. The isomorphism
`E^∨ ⊗ F ≅ 𝓗om(E, F)` shows that the rank of `𝓗om(E, F)` at each point is the product of the ranks
of `E` and `F`.

## Main results

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_ihom_apply`: the rank of `𝓗om(E, F)` at a
  point is the product of the ranks of `E` and `F`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X : Scheme.{u}}

/-- The rank of the internal Hom `𝓗om(E, F)` of finite locally free sheaves is, at each point, the
product of the ranks of `E` and `F`. -/
@[simp]
theorem rank_ihom_apply (E F : FiniteLocallyFreeSheaf X) (x : X) :
    ((ihom E).obj F).rank x = E.rank x * F.rank x := by
  rw [← rank_eq_of_iso ((ObjectProperty.ι _).mapIso (asIso ((dualTensorIhom E).app F))),
    ihom_obj_unit_eq_dual]
  simp

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
