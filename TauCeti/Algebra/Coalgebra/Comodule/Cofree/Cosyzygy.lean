/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Adjunction
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# The cosyzygy of a comodule

The cokernel of the embedding into a cofree comodule gives the next object
for dimension shifting.

## Main definitions

* `TauCeti.ComoduleCat.cosyzygy` is the cokernel of the unit of the cofree adjunction.
* `TauCeti.ComoduleCat.cosyzygySequence` is the corresponding cokernel sequence.

## Main results

* `TauCeti.ComoduleCat.shortExact_cosyzygySequence` proves short exactness over a flat coalgebra.
-/

public section

open CategoryTheory Limits

universe u v w

namespace TauCeti.ComoduleCat

variable {R : Type u} [CommRing R] {H : Type v} [AddCommMonoid H] [Module R H] [Coalgebra R H]
variable (V : ComoduleCat.{u, v, max v w} R H)

/-- The cokernel `(V ⊗ H) / V` of the coaction `V → V ⊗ H`. -/
-- Expose the definition, because `cosyzygySequence` uses the projection to the cokernel.
@[expose]
noncomputable def cosyzygy : ComoduleCat.{u, v, max v w} R H :=
  cokernel ((cofreeAdjunction R H).unit.app V)

variable [Module.Flat R H]

/-- The sequence `0 → V → V ⊗ H → cosyzygy V → 0`. -/
noncomputable abbrev cosyzygySequence : ShortComplex (ComoduleCat.{u, v, max v w} R H) :=
  ShortComplex.cokernelSequence ((cofreeAdjunction R H).unit.app V)

/-- The sequence `0 → V → V ⊗ H → cosyzygy V → 0` is exact. -/
theorem shortExact_cosyzygySequence : (cosyzygySequence V).ShortExact :=
  cokernelSequence_shortExact ((cofreeAdjunction R H).unit.app V)

end TauCeti.ComoduleCat
