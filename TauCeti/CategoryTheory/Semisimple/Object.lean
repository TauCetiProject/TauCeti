/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import TauCeti.CategoryTheory.Abelian.Length
public import TauCeti.CategoryTheory.Semisimple.Basic

import Mathlib.Data.ENat.BigOperators
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.Subobject.Modular
import TauCeti.CategoryTheory.Abelian.Subobject.Splitting
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import TauCeti.CategoryTheory.Subobject.Image
import TauCeti.CategoryTheory.Subobject.IndependentCoproduct
import TauCeti.Order.Atoms

/-!
# Semisimple objects of finite length

A semisimple object is a finite biproduct of simple objects, up to isomorphism. This is the
objectwise condition in `TauCeti.IsFiniteSemisimpleCategory`. In a category with finite
biproducts the property is closed under finite products and coproducts. In an abelian category
these objects have finite length, their subobjects split off, and subobjects and quotients are
semisimple.

The lattice criterion uses finite independent families of atoms in the modular lattice of
subobjects. In the converse direction, the descending chain condition suffices: a complemented
lattice with this condition already gives a finite decomposition. The corresponding criterion
for small coproducts is `TauCeti.complementedLattice_iff_exists_iso_sigma`.

See Wisbauer, *Foundations of Module and Ring Theory*, §§20.1–20.2, for the module case.
-/

public section

open CategoryTheory Limits
open scoped ZeroObject

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The property of being isomorphic to a finite biproduct of simple objects. -/
def IsSemisimpleObject : ObjectProperty C := fun X ↦
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → C) (_ : ∀ i, Simple (S i)) (_ : HasBiproduct S),
    Nonempty (X ≅ ⨁ S)

namespace IsSemisimpleObject

variable {X Y : C}

/-- A semisimple object admits a finite simple biproduct decomposition, and conversely. -/
theorem iff_exists_biproduct_simples : IsSemisimpleObject X ↔
    ∃ (ι : Type) (_ : Fintype ι) (S : ι → C) (_ : ∀ i, Simple (S i)) (_ : HasBiproduct S),
      Nonempty (X ≅ ⨁ S) :=
  (Iff.rfl)

instance : (IsSemisimpleObject (C := C)).IsClosedUnderIsomorphisms where
  of_iso e h := by
    obtain ⟨ι, hι, S, hS, hB, ⟨i⟩⟩ := iff_exists_biproduct_simples.mp h
    exact iff_exists_biproduct_simples.mpr ⟨ι, hι, S, hS, hB, ⟨e.symm ≪≫ i⟩⟩

/-- A zero object is semisimple, with the empty decomposition. -/
theorem _root_.CategoryTheory.Limits.IsZero.isSemisimpleObject (h : IsZero X) :
    IsSemisimpleObject X :=
  iff_exists_biproduct_simples.mpr
    (TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples_of_isZero h)

/-- A simple object is semisimple. -/
theorem of_simple (X : C) [Simple X] : IsSemisimpleObject X :=
  iff_exists_biproduct_simples.mpr
    (TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples_of_simple X)

instance [HasZeroObject C] : (IsSemisimpleObject (C := C)).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, (isZero_zero C).isSemisimpleObject⟩

/-- A binary biproduct of semisimple objects is semisimple. -/
theorem biprod [HasBinaryBiproduct X Y] (hX : IsSemisimpleObject X) (hY : IsSemisimpleObject Y) :
    IsSemisimpleObject (X ⊞ Y) :=
  iff_exists_biproduct_simples.mpr
    (TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples_biprod
      (iff_exists_biproduct_simples.mp hX) (iff_exists_biproduct_simples.mp hY))

/-- A finite biproduct of simple objects is semisimple. -/
theorem biproduct_simples {ι : Type*} [Finite ι] (S : ι → C) [HasBiproduct S]
    (hS : ∀ i, Simple (S i)) : IsSemisimpleObject (⨁ S) := by
  -- Reindex in the universe of the decomposition witness.
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let b := biproduct.bicone S
  have : HasBiproduct (S ∘ e.symm) :=
    HasBiproduct.mk ⟨b.whisker e.symm, (b.whiskerIsBilimitIff e.symm).symm (biproduct.isBilimit S)⟩
  exact iff_exists_biproduct_simples.mpr
    ⟨Fin n, inferInstance, S ∘ e.symm, fun i ↦ hS (e.symm i), inferInstance,
      ⟨(biproduct.whiskerEquiv (f := S ∘ e.symm) (g := S) e.symm fun _ ↦ Iso.refl _).symm⟩⟩

/-- A finite biproduct of semisimple objects is semisimple. -/
theorem biproduct {ι : Type*} [Finite ι] (S : ι → C) [HasBiproduct S]
    (h : ∀ i, IsSemisimpleObject (S i)) : IsSemisimpleObject (⨁ S) := by
  classical
  choose J hJ T hT hB hIso using fun i ↦ iff_exists_biproduct_simples.mp (h i)
  let : ∀ i, Fintype (J i) := hJ
  let : ∀ i, HasBiproduct (T i) := hB
  let e (i : ι) : S i ≅ ⨁ T i := (hIso i).some
  have : HasBiproduct fun i ↦ ⨁ T i := TauCeti.hasBiproduct_of_iso e
  exact IsSemisimpleObject.prop_of_iso (biproduct.mapIso e ≪≫ biproductBiproductIso J T).symm
    (biproduct_simples (fun i : Σ j, J j ↦ T i.1 i.2) fun i ↦ hT i.1 i.2)

instance [HasFiniteBiproducts C] : (IsSemisimpleObject (C := C)).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape _ _ := ⟨fun _ ⟨p⟩ ↦ IsSemisimpleObject.prop_of_iso
    (biproduct.isoProduct _ ≪≫ (HasLimit.isoOfNatIso Discrete.natIsoFunctor).symm ≪≫
      (p.isLimit.conePointUniqueUpToIso (limit.isLimit _)).symm)
    (biproduct _ fun j ↦ p.prop_diag_obj ⟨j⟩)⟩

instance [HasFiniteBiproducts C] :
    (IsSemisimpleObject (C := C)).IsClosedUnderFiniteCoproducts where
  isClosedUnderColimitsOfShape _ _ := ⟨fun _ ⟨p⟩ ↦ IsSemisimpleObject.prop_of_iso
    (biproduct.isoCoproduct _ ≪≫ (HasColimit.isoOfNatIso Discrete.natIsoFunctor).symm ≪≫
      (colimit.isColimit _).coconePointUniqueUpToIso p.isColimit)
    (biproduct _ fun j ↦ p.prop_diag_obj ⟨j⟩)⟩

end IsSemisimpleObject

end CategoryTheory

namespace TauCeti.IsFiniteSemisimpleCategory

/-- An abelian category is finite semisimple precisely when each of its objects is semisimple. -/
theorem iff_forall_isSemisimpleObject {C : Type u} [Category.{v} C] [Abelian C] :
    IsFiniteSemisimpleCategory C ↔ ∀ X : C, IsSemisimpleObject X :=
  ⟨fun h X ↦ IsSemisimpleObject.iff_exists_biproduct_simples.mpr (h.exists_biproduct_simples X),
    fun h ↦ ⟨fun X ↦ IsSemisimpleObject.iff_exists_biproduct_simples.mp (h X)⟩⟩

end TauCeti.IsFiniteSemisimpleCategory

namespace CategoryTheory.IsSemisimpleObject

open TauCeti Subobject

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : C}

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A semisimple object has finite length. -/
theorem length_ne_top (h : IsSemisimpleObject X) : length X ≠ ⊤ := by
  obtain ⟨ι, _, S, hS, _, ⟨e⟩⟩ := iff_exists_biproduct_simples.mp h
  rw [e.length_eq, length_biproduct, ENat.sum_ne_top]
  intro i _
  have : IsSimpleOrder (Subobject (S i)) := (simple_iff_subobject_isSimpleOrder _).mp (hS i)
  have h₁ : length (S i) = 1 := by
    apply WithBot.coe_injective
    rw [coe_length, Order.krullDim_of_isSimpleOrder, WithBot.coe_one]
  simp [h₁]

/-- A semisimple object satisfies the ascending chain condition on subobjects. -/
theorem isNoetherianObject (h : IsSemisimpleObject X) : IsNoetherianObject X :=
  isNoetherianObject_of_length_ne_top h.length_ne_top

/-- A semisimple object satisfies the descending chain condition on subobjects. -/
theorem isArtinianObject (h : IsSemisimpleObject X) : IsArtinianObject X :=
  isArtinianObject_of_length_ne_top h.length_ne_top

/-- The subobject lattice of a semisimple object is complemented. -/
theorem complementedLattice (h : IsSemisimpleObject X) : ComplementedLattice (Subobject X) := by
  classical
  obtain ⟨ι, _, S, hS, _, ⟨e⟩⟩ := iff_exists_biproduct_simples.mp h
  let N (i : ι) := Subobject.mk (biproduct.ι S i ≫ e.inv)
  have hN (i : ι) : IsAtom (N i) := by
    let := hS i
    exact (subobject_simple_iff_isAtom _).mp
      (Simple.of_iso (Subobject.underlyingIso (biproduct.ι S i ≫ e.inv)))
  have htop : Finset.univ.sup N = ⊤ := by
    have hL : IsLUB (Set.range fun i ↦ imageSubobject (biproduct.ι S i ≫ e.inv))
        (imageSubobject e.inv) := isLUB_imageSubobject_cofan (biproduct.isColimit S) e.inv
    have hN' : IsLUB (Set.range N) (Subobject.mk e.inv) := by
      simpa only [N, imageSubobject_mono] using hL
    rw [(Finset.isLUB_sup (s := Finset.univ) (f := N)).unique
      (by simpa only [Finset.coe_univ, Set.image_univ] using hN')]
    exact (isIso_iff_mk_eq_top e.inv).mp inferInstance
  refine ⟨fun T ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_isCompl_finset_sup_of_isAtom hN htop T
  exact ⟨s.sup N, hs⟩

/-- An Artinian object with complemented subobject lattice is semisimple. -/
theorem _root_.ComplementedLattice.isSemisimpleObject [IsArtinianObject X]
    (h : ComplementedLattice (Subobject X)) : IsSemisimpleObject X := by
  classical
  let : OrderBot (Subobject X) := (inferInstance : BoundedOrder (Subobject X)).toOrderBot
  obtain ⟨s, hatom, hind, hsup⟩ := exists_finset_isAtom_sup_eq (⊤ : Subobject X)
  let A (i : s) := (i.val : Subobject X)
  let S (i : s) := (A i : C)
  let f : (∐ S) ⟶ X := Sigma.desc fun i ↦ (A i).arrow
  have : Mono f := mono_sigmaDesc_of_supIndep_univ A (by
    simpa only [Finset.univ_eq_attach, A, id_eq] using hind.attach)
  have hL := isLUB_imageSubobject_sigmaDesc A
  rw [show Set.range A = ↑s from Subtype.range_coe] at hL
  have him : imageSubobject f = ⊤ := (hL.unique Finset.isLUB_sup_id).trans hsup
  have : Epi f := (imageSubobject_eq_top_iff_epi f).1 him
  have := isIso_of_mono_of_epi f
  exact IsSemisimpleObject.prop_of_iso (biproduct.isoCoproduct S ≪≫ asIso f)
    (biproduct_simples S fun i ↦ (subobject_simple_iff_isAtom (A i)).2 (hatom i i.property))

/-- For an Artinian object, semisimplicity is equivalent to complementedness of its subobjects. -/
theorem iff_complementedLattice [IsArtinianObject X] :
    IsSemisimpleObject X ↔ ComplementedLattice (Subobject X) :=
  ⟨complementedLattice, ComplementedLattice.isSemisimpleObject⟩

/-- Every monomorphism into a semisimple object splits. -/
theorem isSplitMono (h : IsSemisimpleObject X) (f : Y ⟶ X) [Mono f] : IsSplitMono f := by
  let := h.complementedLattice
  obtain ⟨T, hT⟩ := exists_isCompl (Subobject.mk f)
  exact Quiver.Hom.isSplitMono_of_isCompl_subobject f hT

/-- Every epimorphism out of a semisimple object splits. -/
theorem isSplitEpi (h : IsSemisimpleObject X) (p : X ⟶ Y) [Epi p] : IsSplitEpi p :=
  (TauCeti.kernelSequence_shortExact p).isSplitMono_f_iff_isSplitEpi_g.1
    (h.isSplitMono (kernel.ι p))

/-- The source of a monomorphism into a semisimple object is semisimple. -/
theorem of_mono (h : IsSemisimpleObject X) (f : Y ⟶ X) [Mono f] : IsSemisimpleObject Y := by
  let := h.complementedLattice
  let := h.isArtinianObject
  let := isArtinianObject_of_mono (Subobject.mk f).arrow
  have h' := (Subobject.subobjectOrderIso (Subobject.mk f)).complementedLattice_iff.mpr
    inferInstance
  exact IsSemisimpleObject.prop_of_iso (Subobject.underlyingIso f) h'.isSemisimpleObject

/-- The target of an epimorphism out of a semisimple object is semisimple. -/
theorem of_epi (h : IsSemisimpleObject X) (p : X ⟶ Y) [Epi p] : IsSemisimpleObject Y := by
  let := h.isSplitEpi p
  exact h.of_mono (section_ p)

instance : (IsSemisimpleObject (C := C)).IsClosedUnderSubobjects where
  prop_of_mono f _ h := h.of_mono f

instance : (IsSemisimpleObject (C := C)).IsClosedUnderQuotients where
  prop_of_epi f _ h := h.of_epi f

end CategoryTheory.IsSemisimpleObject
