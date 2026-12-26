/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Perfect.Colimits
public import TauCeti.Algebra.Category.CommAlgCat.TensorModule

/-!
# Tensor coefficients on perfect algebras

For a commutative ring `V`, an `V`-algebra `S` and a `V`-module `M`,
`TauCeti.perfectTensorCoeff M` is the coefficient functor `D ↦ D ⊗_V M` on perfect `S`-algebras,
the restriction of `CommAlgCat.tensorModule V M` to `TauCeti.CommAlgCat.PerfectFpAlgCat p S`.

## Provenance

Adapted from `New.Variety.almostCoeff` in `src/Lib/PadicComparison/Descent/AlmostDescent.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u

open CategoryTheory

namespace TauCeti

open TauCeti.CommAlgCat

variable {p : ℕ} {V S : Type u} [CommRing V] [CommRing S] [Algebra V S]

/-- The coefficient functor `D ↦ D ⊗_V M` on perfect algebras: the restriction of
`CommAlgCat.tensorModule V M` to perfect algebras. -/
noncomputable abbrev perfectTensorCoeff (M : ModuleCat.{u} V) :
    PerfectFpAlgCat.{u} p S ⥤ ModuleCat.{u} S :=
  ObjectProperty.ι _ ⋙ CommAlgCat.tensorModule V M

end TauCeti
