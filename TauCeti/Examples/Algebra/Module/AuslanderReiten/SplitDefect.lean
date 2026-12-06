/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Module.AuslanderReiten.Defect.Basic

/-!
# Tests: the defects of a split short exact sequence vanish

For the split sequence `0 → M → M × N → N → 0` of `A`-modules, given by `inl` and `snd`, the
contravariant defect `δ^*(X)` and the covariant defect `δ_*(Y)` vanish at every `X` and `Y`.
-/

namespace TauCeti

open LinearMap

variable (k : Type*) {A : Type*} [CommRing k] [Ring A] [Algebra k A]
  {M N : Type*} [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
  [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]

/-- The contravariant defect of a split sequence vanishes. -/
example (X : Type*) [AddCommGroup X] [Module A X] :
    Subsingleton (contravariantDefect k (snd A M N) X) :=
  subsingleton_contravariantDefect_of_comp_eq_id k (inr A M N) (snd_comp_inr A M N) X

/-- The covariant defect of a split sequence vanishes. -/
example (Y : Type*) [AddCommGroup Y] [Module A Y] [Module k Y] [IsScalarTower k A Y] :
    Subsingleton (covariantDefect k (inl A M N) Y) :=
  subsingleton_covariantDefect_of_comp_eq_id k (fst A M N) (fst_comp_inl A M N) Y

end TauCeti
