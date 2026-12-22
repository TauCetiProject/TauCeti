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

For a flat coordinate algebra, the section gives product coordinates, so induction preserves
epimorphisms.
-/

public section

open CategoryTheory

universe u v y

namespace TauCeti

namespace CommHopfAlgCat.IsShortExact

variable {R : Type u} [CommRing R] {Q G N : _root_.CommHopfAlgCat.{v} R} {p : Q ⟶ G} {i : G ⟶ N}

/-- For a short exact sequence `1 → N → G → Q → 1` with `G` flat and a section of `G → Q`,
induction from `N` to `G` preserves epimorphisms. -/
theorem preservesEpimorphisms_inducedFunctor [Module.Flat R G]
    (h : IsShortExact p i) (s : G →ₐ[R] Q) (hs : s.comp p.hom.toAlgHom = AlgHom.id R Q) :
    (ComoduleCat.inducedFunctor.{u, v, v, y} i.hom.toCoalgHom).PreservesEpimorphisms := by
  apply ComoduleCat.preservesEpimorphisms_inducedFunctor_of_bijective (g := s.toLinearMap)
  rw [← sectionProductAlgHom_toLinearMap, AlgHom.coe_toLinearMap]
  exact h.sectionProductAlgHom_bijective s hs

end CommHopfAlgCat.IsShortExact

end TauCeti
