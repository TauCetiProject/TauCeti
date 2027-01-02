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

Let `N` be the kernel of a homomorphism `G → Q` of affine groups with a regular section over a
semisimple base ring. Then restriction to `N` preserves injective comodules.

## Main results

* `CommHopfAlgCat.Hom.preservesInjectiveObjects_corestrict_of_kerOfSurjective_eq`: restriction to
  `N` preserves injective comodules.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.4.12 and I.6.5.
-/

public section

open CategoryTheory TauCeti TauCeti.CommHopfAlgCat

universe u v y

/-- **Restriction to the kernel of a homomorphism `G → Q` of affine groups preserves injective
representations if `G → Q` has a regular section and the base ring is semisimple (for example, a
field).** -/
theorem CommHopfAlgCat.Hom.preservesInjectiveObjects_corestrict_of_kerOfSurjective_eq
    {k : Type u} [CommRing k] [IsSemisimpleRing k] {Q G N : CommHopfAlgCat.{v} k}
    (i : G ⟶ N) {p : Q ⟶ G} {hi : Function.Surjective i.hom}
    (hker : HopfIdeal.kerOfSurjective i.hom hi = kernelHopfIdeal p)
    (s : G →ₐ[k] Q) (hs : s.comp p.hom.toAlgHom = AlgHom.id k Q) :
    (ComoduleCat.corestrict.{u, v, v, max v y} i.hom.toCoalgHom).PreservesInjectiveObjects :=
  ComoduleCat.preservesInjectiveObjects_corestrict_of_bijective.{u, v, v, y}
    (i.map_comp_antipode_comul_bijective hker s hs)
