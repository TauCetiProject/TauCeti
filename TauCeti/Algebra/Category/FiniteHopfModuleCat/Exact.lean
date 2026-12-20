/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Biproducts
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.EssentiallySmall
public import TauCeti.Algebra.Category.FGModuleCat.Exact

/-!
# The native exact structure of finite-dimensional algebra modules

Finite-dimensional H-modules are extension closed in the native abelian H-module
category. The existing exact full-subcategory construction therefore supplies their
exact structure, with conflations detected by actual short exact H-module sequences.
The comparison to finitely generated H-modules keeps the objects and H-linear maps.

Only a field and an algebra are needed; no coproduct, antipode or semisimplicity
hypothesis enters this additive bridge. This supplies the exact-category input for
native finite-representation Grothendieck classes, without imposing split relations.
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

instance : PreservesFiniteLimits (HopfModuleCat.forgetToModule k H) :=
  inferInstanceAs (PreservesFiniteLimits (ModuleCat.restrictScalars.{u} (algebraMap k H)))

instance : PreservesFiniteColimits (HopfModuleCat.forgetToModule k H) :=
  inferInstanceAs (PreservesFiniteColimits (ModuleCat.restrictScalars.{u} (algebraMap k H)))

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

/-- Conflations are short exact also in the finite-module category itself. -/
theorem shortExact_of_conflation {S : ShortComplex (FiniteHopfModuleCat k H)}
    (hS : (exactStructure k H).Conflation S) : S.ShortExact := by
  have hk := (exactStructure k H).isKernelCokernelPair S hS
  let := hk.hasHomology
  exact hk.shortExact

/-- Native exact linear maps with injective first and surjective second map give a conflation. -/
theorem conflation_of_exact (S : ShortComplex (FiniteHopfModuleCat k H))
    (hex : Function.Exact S.f.hom.hom S.g.hom.hom)
    (hi : Function.Injective S.f.hom.hom) (hs : Function.Surjective S.g.hom.hom) :
    (exactStructure k H).Conflation S :=
  (exactStructure_conflation_iff k H S).mpr (ModuleCat.shortComplex_shortExact _ hex hi hs)

/-- Compare finite-dimensional native modules with finitely generated H-modules,
without changing carriers or the H-action. -/
@[expose]
def toFGModuleCat : FiniteHopfModuleCat k H ⥤ FGModuleCat.{u} H :=
  (ModuleCat.isFG H).lift (toHopfModuleCat k H) fun M ↦
    (ModuleCat.isFG_iff _).mpr (Module.Finite.of_restrictScalars_finite k H M)

instance : (toFGModuleCat k H).Additive where

/-- The comparison keeps the underlying native module object. -/
@[simp]
theorem toFGModuleCat_obj_obj (M : FiniteHopfModuleCat k H) :
    ((toFGModuleCat k H).obj M).obj = M.obj := rfl

/-- The comparison keeps the native H-linear map pointwise. -/
theorem toFGModuleCat_map_hom_apply {M N : FiniteHopfModuleCat k H} (f : M ⟶ N) (x : M) :
    ((toFGModuleCat k H).map f).hom.hom x = f.hom.hom x := rfl

/-- Native finite-module conflations are detected as short exact sequences of
finitely generated H-modules, with the same carrier universe. -/
theorem conflation_iff_toFGModuleCat_shortExact (S : ShortComplex (FiniteHopfModuleCat k H)) :
    (exactStructure k H).Conflation S ↔ (S.map (toFGModuleCat k H)).ShortExact := by
  rw [← shortExact_map_isFG_ι_iff H]
  rw [← ShortComplex.map_comp]
  exact exactStructure_conflation_iff k H S

/-- The comparison to finitely generated modules is exact for the existing induced
FG exact structure in the native carrier universe. -/
theorem isConflationExact_toFGModuleCat :
    (exactStructure k H).IsConflationExact
      ((ExactStructure.abelian (ModuleCat.{u} H)).fullSubcategory
        (ModuleCat.isFG H) (isExtensionClosed_finiteModules H)) (toFGModuleCat k H) where
  map_conflation {S} hS := by
    rw [ExactStructure.fullSubcategory_conflation_iff, ExactStructure.abelian_conflation]
    rw [← ShortComplex.map_comp]
    exact (exactStructure_conflation_iff k H S).mp hS

end TauCeti.FiniteHopfModuleCat
