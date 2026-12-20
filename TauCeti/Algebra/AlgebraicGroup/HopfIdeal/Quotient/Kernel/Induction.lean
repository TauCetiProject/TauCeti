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

/-- Induction preserves epimorphisms for a flat group with a section of the quotient map. This
holds for a split extension, and for a short exact sequence with finite constant quotient
and a chosen lift of each quotient element over the base. -/
theorem preservesEpimorphisms_inducedFunctor [Module.Flat R G]
    (h : IsShortExact p i) (s : G →ₐ[R] Q) (hs : s.comp p.hom.toAlgHom = AlgHom.id R Q) :
    (ComoduleCat.inducedFunctor.{u, v, v, y} i.hom.toCoalgHom).PreservesEpimorphisms := by
  have hb := h.sectionProductAlgHom_bijective s hs
  have hb' : Function.Bijective ((sectionProductAlgHom i s).toLinearMap) := hb
  rw [sectionProductAlgHom_def, AlgHom.comp_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq, Bialgebra.toLinearMap_comulAlgHom] at hb'
  apply ComoduleCat.preservesEpimorphisms_inducedFunctor_of_bijective (g := s.toLinearMap)
  rw [AlgHom.toLinearMap_eq_coe i.hom.toAlgHom, BialgHom.toAlgHom_toLinearMap] at hb'
  rw [CoalgHom.mapComul_def, BialgHom.toCoalgHom_toLinearMap]
  exact hb'

end CommHopfAlgCat.IsShortExact

end TauCeti
