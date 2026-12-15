/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import TauCeti.CategoryTheory.Abelian.Length
public import TauCeti.CategoryTheory.Semisimple.Basic

import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.Subobject.Modular
import TauCeti.CategoryTheory.Abelian.Subobject.Splitting
import TauCeti.CategoryTheory.Subobject.Image
import TauCeti.CategoryTheory.Subobject.IndependentCoproduct
import TauCeti.Order.Atoms

/-!
# Semisimple objects of finite length

A semisimple object is a finite biproduct of simple objects, up to isomorphism. This is the
objectwise condition in `TauCeti.IsFiniteSemisimpleCategory`. In an abelian category these objects
have finite length, their subobjects split off, and subobjects and quotients are semisimple.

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
theorem of_isZero (h : IsZero X) : IsSemisimpleObject X :=
  iff_exists_biproduct_simples.mpr
    (TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples_of_isZero h)

/-- A simple object is semisimple. -/
theorem of_simple (X : C) [Simple X] : IsSemisimpleObject X :=
  iff_exists_biproduct_simples.mpr
    (TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples_of_simple X)

instance [HasZeroObject C] : (IsSemisimpleObject (C := C)).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, of_isZero (isZero_zero C)⟩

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
  let U (i : ι) := ⨁ T i
  let d : Discrete.functor S ≅ Discrete.functor U := Discrete.natIso fun i ↦ e i.as
  -- Transport the outer bicone along the chosen simple decompositions.
  let b : Bicone U :=
    { pt := ⨁ S
      π := fun i ↦ biproduct.π S i ≫ (e i).hom
      ι := fun i ↦ (e i).inv ≫ biproduct.ι S i
      ι_π := fun i j ↦ by
        rcases eq_or_ne i j with rfl | hij
        · simp
        · simp [hij, biproduct.ι_π_ne_assoc S hij] }
  have hb : b.IsBilimit :=
    ⟨IsLimit.ofIsoLimit ((IsLimit.postcomposeHomEquiv d _).symm (biproduct.isLimit S))
        (Cone.ext (Iso.refl _) (fun _ ↦ by simp [b, d])),
      IsColimit.ofIsoColimit ((IsColimit.precomposeInvEquiv d _).symm (biproduct.isColimit S))
        (Cocone.ext (Iso.refl _) (fun _ ↦ by simp [b, d]))⟩
  have : HasBiproduct U := HasBiproduct.mk ⟨b, hb⟩
  exact IsSemisimpleObject.prop_of_iso
    ((biproduct.uniqueUpToIso U hb).trans (biproductBiproductIso J T)).symm
    (biproduct_simples (fun i : Σ j, J j ↦ T i.1 i.2) fun i ↦ hT i.1 i.2)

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

private theorem length_biproduct_simples_ne_top {ι : Type} [Finite ι]
    (S : ι → C) (hS : ∀ i, Simple (S i)) : length (⨁ S) ≠ ⊤ := by
  classical
  let := Fintype.ofFinite ι
  refine Fintype.induction_empty_option
    (P := fun J _ ↦ ∀ S : J → C, (∀ i, Simple (S i)) → length (⨁ S) ≠ ⊤) ?_ ?_ ?_ ι S hS
  · intro α β _ e ih S hS
    let : Fintype α := Fintype.ofEquiv β e.symm
    let i := biproduct.whiskerEquiv (f := S ∘ e) (g := S) e fun _ ↦ Iso.refl _
    exact i.length_eq ▸ ih (S ∘ e) (fun j ↦ hS (e j))
  · intro S _
    rw [length_eq_zero_iff.mpr (isZero_biproduct_of_isEmpty S)]
    simp
  · intro α _ ih S hS
    have : IsSimpleOrder (Subobject (S none)) := (simple_iff_subobject_isSimpleOrder _).mp (hS none)
    have h₁ : length (S none) = 1 := by
      apply WithBot.coe_injective
      rw [coe_length, Order.krullDim_of_isSimpleOrder, WithBot.coe_one]
    rw [(biproductOptionIso S).length_eq, length_biprod, h₁]
    exact ne_of_lt (ENat.add_lt_top.mpr
      ⟨by simp, lt_top_iff_ne_top.mpr (ih _ fun j ↦ hS (some j))⟩)

/-- A semisimple object has finite length. -/
theorem length_ne_top (h : IsSemisimpleObject X) : length X ≠ ⊤ := by
  obtain ⟨ι, _, S, hS, _, ⟨e⟩⟩ := iff_exists_biproduct_simples.mp h
  -- The length bound is independent of the choice of the biproduct.
  exact e.length_eq.symm ▸ length_biproduct_simples_ne_top S hS

private theorem finiteDimensionalOrder_subobject (h : IsSemisimpleObject X) :
    FiniteDimensionalOrder (Subobject X) := by
  refine Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr ⟨by simp, ?_⟩
  rw [← coe_length]
  exact fun heq ↦ h.length_ne_top (WithBot.coe_eq_top.mp heq)

/-- A semisimple object satisfies the ascending chain condition on subobjects. -/
theorem isNoetherianObject (h : IsSemisimpleObject X) : IsNoetherianObject X := by
  let := finiteDimensionalOrder_subobject h
  exact (CategoryTheory.isNoetherianObject.is_iff X).mpr
    (FiniteDimensionalOrder.wellFoundedGT (Subobject X))

/-- A semisimple object satisfies the descending chain condition on subobjects. -/
theorem isArtinianObject (h : IsSemisimpleObject X) : IsArtinianObject X := by
  let := finiteDimensionalOrder_subobject h
  exact (CategoryTheory.isArtinianObject.is_iff X).mpr
    (FiniteDimensionalOrder.wellFoundedLT (Subobject X))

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
theorem of_complementedLattice [IsArtinianObject X] (h : ComplementedLattice (Subobject X)) :
    IsSemisimpleObject X := by
  classical
  let : OrderBot (Subobject X) := (inferInstance : BoundedOrder (Subobject X)).toOrderBot
  obtain ⟨s, hatom, hind, hsup⟩ := exists_finset_isAtom_sup_eq (⊤ : Subobject X)
  let A (i : s) := (i.val : Subobject X)
  let S (i : s) := (A i : C)
  let f : (∐ S) ⟶ X := Sigma.desc fun i ↦ (A i).arrow
  have : Mono f := mono_sigmaDesc_of_supIndep_univ A (by
    simpa only [Finset.univ_eq_attach, A, id_eq] using hind.attach)
  have htop : Finset.univ.sup A = ⊤ := calc
    _ = s.attach.sup (fun i ↦ id (i : Subobject X)) := by
      simp only [Finset.univ_eq_attach, A, id_eq]
    _ = s.sup id := Finset.sup_attach s id
    _ = ⊤ := hsup
  have hL := isLUB_imageSubobject_sigmaDesc A
  have him : imageSubobject f = ⊤ := by
    rw [← htop]
    exact hL.unique (by
      simpa only [Finset.coe_univ, Set.image_univ] using
        (Finset.isLUB_sup (s := Finset.univ) (f := A)))
  have : Epi f := (imageSubobject_eq_top_iff_epi f).1 him
  have := isIso_of_mono_of_epi f
  exact IsSemisimpleObject.prop_of_iso (biproduct.isoCoproduct S ≪≫ asIso f)
    (biproduct_simples S fun i ↦ (subobject_simple_iff_isAtom (A i)).2 (hatom i i.property))

/-- For an Artinian object, semisimplicity is equivalent to complementedness of its subobjects. -/
theorem iff_complementedLattice [IsArtinianObject X] :
    IsSemisimpleObject X ↔ ComplementedLattice (Subobject X) :=
  ⟨complementedLattice, of_complementedLattice⟩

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
  exact IsSemisimpleObject.prop_of_iso (Subobject.underlyingIso f) (of_complementedLattice h')

/-- The target of an epimorphism out of a semisimple object is semisimple. -/
theorem of_epi (h : IsSemisimpleObject X) (p : X ⟶ Y) [Epi p] : IsSemisimpleObject Y := by
  let := h.isSplitEpi p
  exact h.of_mono (section_ p)

instance : (IsSemisimpleObject (C := C)).IsClosedUnderSubobjects where
  prop_of_mono f _ h := h.of_mono f

instance : (IsSemisimpleObject (C := C)).IsClosedUnderQuotients where
  prop_of_epi f _ h := h.of_epi f

end CategoryTheory.IsSemisimpleObject
