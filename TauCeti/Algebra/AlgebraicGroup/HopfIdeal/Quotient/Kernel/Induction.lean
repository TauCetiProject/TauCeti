/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Section
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Product
import TauCeti.Algebra.Bialgebra.Hom.Basic

/-!
# Induction from the kernel of a quotient with a regular section

For a flat coordinate algebra, the section gives product coordinates, so induction preserves
epimorphisms. Where the induction adjunction applies, this also gives exactness.
-/

public section

open CategoryTheory

universe u v y

namespace TauCeti

namespace CommHopfAlgCat.IsShortExact

variable {R : Type u} [CommRing R] {Q G N : _root_.CommHopfAlgCat.{v} R} {p : Q ⟶ G} {i : G ⟶ N}

/-- On underlying modules the product coordinates map is the comultiplication followed by
the tensor product of the kernel map and the section. -/
theorem sectionProductAlgHom_toLinearMap (i : G ⟶ N) (s : G →ₐ[R] Q) :
    (sectionProductAlgHom i s).toLinearMap = CoalgHom.mapComul i.hom.toCoalgHom s.toLinearMap := by
  rw [sectionProductAlgHom_def, AlgHom.comp_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq, Bialgebra.toLinearMap_comulAlgHom,
    AlgHom.toLinearMap_eq_coe i.hom.toAlgHom, BialgHom.toAlgHom_toLinearMap,
    CoalgHom.mapComul_def, BialgHom.toCoalgHom_toLinearMap]

/-- Induction preserves epimorphisms for a flat group with a section of the quotient map. This
holds for a split extension, and for a short exact sequence with finite constant quotient
and a chosen lift of each quotient element over the base. -/
theorem preservesEpimorphisms_inducedFunctor [Module.Flat R G]
    (h : IsShortExact p i) (s : G →ₐ[R] Q) (hs : s.comp p.hom.toAlgHom = AlgHom.id R Q) :
    (ComoduleCat.inducedFunctor.{u, v, v, y} i.hom.toCoalgHom).PreservesEpimorphisms := by
  apply ComoduleCat.preservesEpimorphisms_inducedFunctor_of_bijective (g := s.toLinearMap)
  rw [← sectionProductAlgHom_toLinearMap, AlgHom.coe_toLinearMap]
  exact h.sectionProductAlgHom_bijective s hs

end CommHopfAlgCat.IsShortExact

end TauCeti
