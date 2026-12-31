/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Section
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict.Injective

/-!
# Injective representations and a regular section

For an extension `1 → N → G → Q → 1` with a regular section over a semisimple base ring,
restriction to `N` preserves injective comodules. The proof applies
`preservesInjectiveObjects_corestrict_of_bijective` to `bijective_map_comp_antipode_comul`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.4.12 and I.6.5.
-/

public section
open CategoryTheory
section

universe u v y

namespace TauCeti.CommHopfAlgCat.IsShortExact

/-- **Restriction to a normal subgroup preserves injective representations if the quotient map has
a regular section and the base ring is semisimple (for example, a field).** -/
theorem preservesInjectiveObjects_corestrict {k : Type u} [CommRing k] [IsSemisimpleRing k]
    {Q G N : _root_.CommHopfAlgCat.{v} k} {p : Q ⟶ G} {i : G ⟶ N} (h : IsShortExact p i)
    (s : G →ₐ[k] Q) (hs : s.comp p.hom.toAlgHom = AlgHom.id k Q) :
    (ComoduleCat.corestrict.{u, v, v, max v y} i.hom.toCoalgHom).PreservesInjectiveObjects :=
  ComoduleCat.preservesInjectiveObjects_corestrict_of_bijective.{u, v, v, y}
    (h.bijective_map_comp_antipode_comul s hs)

end TauCeti.CommHopfAlgCat.IsShortExact

end
