/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Section
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Product

/-!
# Induction from the kernel of a quotient with a regular section

Let `N` be the kernel of a homomorphism `G → Q` of affine groups with a regular section. If the
coordinate algebra of `G` is flat, induction from `N` to `G` preserves epimorphisms.

## Main results

* `CommHopfAlgCat.Hom.preservesEpimorphisms_inducedFunctor_of_kerOfSurjective_eq`: induction from
  `N` to `G` preserves epimorphisms.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.5.13.
-/

public section

open CategoryTheory TauCeti TauCeti.CommHopfAlgCat

universe u v y

namespace CommHopfAlgCat.Hom

variable {R : Type u} [CommRing R] {Q G N : CommHopfAlgCat.{v} R}

/-- Let `N` be the kernel of a homomorphism `G → Q` of affine groups with a regular section `s`. If
the coordinate algebra of `G` is flat, induction from `N` to `G` preserves epimorphisms. -/
theorem preservesEpimorphisms_inducedFunctor_of_kerOfSurjective_eq [Module.Flat R G]
    (i : G ⟶ N) {p : Q ⟶ G} {hi : Function.Surjective i.hom}
    (hker : HopfIdeal.kerOfSurjective i.hom hi = kernelHopfIdeal p)
    (s : G →ₐ[R] Q) (hs : s.comp p.hom.toAlgHom = AlgHom.id R Q) :
    (ComoduleCat.inducedFunctor.{u, v, v, y} i.hom.toCoalgHom).PreservesEpimorphisms := by
  apply ComoduleCat.preservesEpimorphisms_inducedFunctor_of_bijective (g := s.toLinearMap)
  rw [← i.sectionProductAlgHom_toLinearMap, AlgHom.coe_toLinearMap]
  exact i.sectionProductAlgHom_bijective hker s hs

end CommHopfAlgCat.Hom
