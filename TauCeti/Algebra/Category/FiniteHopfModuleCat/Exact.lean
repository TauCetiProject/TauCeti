/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Biproducts
public import TauCeti.Algebra.Category.FGModuleCat.Exact

/-!
# The native exact structure of finite-dimensional algebra modules

Finite-dimensional H-modules are extension closed in the native abelian H-module
category. The existing exact full-subcategory construction therefore supplies their
exact structure, with conflations detected by actual short exact H-module sequences.
The comparison to finitely generated H-modules keeps the objects and H-linear maps.

Only a field and an algebra are needed; no coproduct, antipode or semisimplicity
hypothesis enters this additive bridge. This supplies the exact-category input for
native finite-representation Grothendieck classes, without requiring short exact
sequences to split.
EGNO, Tensor Categories (2015), §1.5, printed page 5, discusses finite-dimensional
modules over an algebra as finite-length objects and defines their exact class relation.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.FiniteHopfModuleCat

universe u v

variable (k : Type u) [Field k] (H : Type v) [Ring H] [Algebra k H]

instance : (HopfModuleCat.isFinite k H).ContainsZero :=
  inferInstanceAs (((ModuleCat.isFG k).inverseImage
    (HopfModuleCat.forgetToModule k H)).ContainsZero)

instance : (HopfModuleCat.isFinite k H).IsClosedUnderIsomorphisms :=
  inferInstanceAs (((ModuleCat.isFG k).inverseImage
    (HopfModuleCat.forgetToModule k H)).IsClosedUnderIsomorphisms)

/-- Finite-dimensional native H-modules are extension closed in all H-modules. -/
theorem isExtensionClosed :
    (ExactStructure.abelian (HopfModuleCat k H)).IsExtensionClosed
      (HopfModuleCat.isFinite k H) :=
  (isExtensionClosed_finiteModules k).inverseImage
    (ExactStructure.isConflationExact_abelian (HopfModuleCat.forgetToModule k H))

instance : (HopfModuleCat.isFinite k H).IsClosedUnderBinaryProducts :=
  (isExtensionClosed k H).isClosedUnderBinaryProducts

/-- The exact structure of finite-dimensional H-modules, induced from native all modules. -/
def exactStructure : ExactStructure (FiniteHopfModuleCat k H) :=
  (ExactStructure.abelian (HopfModuleCat k H)).fullSubcategory
    (HopfModuleCat.isFinite k H) (isExtensionClosed k H)

/-- A native finite-module conflation is exactly an actual short exact H-module sequence. -/
@[simp]
theorem exactStructure_conflation_iff (S : ShortComplex (FiniteHopfModuleCat k H)) :
    (exactStructure k H).Conflation S ↔ (S.map (toHopfModuleCat k H)).ShortExact :=
  (ExactStructure.fullSubcategory_conflation_iff _ S).trans
    (ExactStructure.abelian_conflation _)

/-- Native exact linear maps with injective first and surjective second map give a conflation. -/
theorem conflation_of_exact (S : ShortComplex (FiniteHopfModuleCat k H))
    (hex : Function.Exact S.f.hom.hom S.g.hom.hom)
    (hi : Function.Injective S.f.hom.hom) (hs : Function.Surjective S.g.hom.hom) :
    (exactStructure k H).Conflation S :=
  (exactStructure_conflation_iff k H S).mpr (ModuleCat.shortComplex_shortExact _ hex hi hs)

/-- Native finite-module conflations are detected as short exact sequences of
finitely generated H-modules, with the same carrier universe. -/
theorem conflation_iff_toFGModuleCat_shortExact (S : ShortComplex (FiniteHopfModuleCat k H)) :
    (exactStructure k H).Conflation S ↔ (S.map (toFGModuleCat k H)).ShortExact := by
  let : (ObjectProperty.ιOfLE (isFinite_le_isFG k H)).Additive :=
    ObjectProperty.ιOfLE_additive _
  rw [← shortExact_map_isFG_ι_iff H]
  rw [← ShortComplex.map_comp]
  simpa only [toFGModuleCat_eq_ιOfLE] using
    (exactStructure_conflation_iff k H S).trans
      (ShortComplex.shortExact_iff_of_iso
        (S.mapNatIso (ObjectProperty.ιOfLECompιIso (isFinite_le_isFG k H)))).symm

/-- The comparison to finitely generated modules is exact for the existing induced
FG exact structure in the native carrier universe. -/
theorem isConflationExact_toFGModuleCat :
    (exactStructure k H).IsConflationExact
      ((ExactStructure.abelian (ModuleCat.{u} H)).fullSubcategory
        (ModuleCat.isFG H) (isExtensionClosed_finiteModules H)) (toFGModuleCat k H) := by
  let : (ModuleCat.isFG.{u} H).ContainsZero := ModuleCat.isFG_containsZero H
  let : (ModuleCat.isFG.{u} H).IsClosedUnderBinaryProducts :=
    ModuleCat.isFG_isClosedUnderBinaryProducts H
  simpa only [toFGModuleCat_eq_ιOfLE, exactStructure] using
    (ExactStructure.isConflationExact_ιOfLE
      (E := ExactStructure.abelian (HopfModuleCat k H))
      (P := HopfModuleCat.isFinite k H) (Q := ModuleCat.isFG.{u} H) (isExtensionClosed k H)
      (isExtensionClosed_finiteModules H) (isFinite_le_isFG k H))

end TauCeti.FiniteHopfModuleCat
