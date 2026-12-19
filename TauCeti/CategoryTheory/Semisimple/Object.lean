/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import TauCeti.CategoryTheory.Abelian.Length
public import TauCeti.CategoryTheory.Semisimple.Basic

import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.Subobject.Modular
import TauCeti.CategoryTheory.Abelian.Subobject.Splitting
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import TauCeti.CategoryTheory.Subobject.Image
import TauCeti.CategoryTheory.Subobject.IndependentCoproduct
import TauCeti.Order.Atoms

/-!
# Semisimple objects

A semisimple object (`CategoryTheory.IsSemisimpleObject`) is isomorphic to the biproduct of a
finite family of simple objects. The biproduct of a finite family of semisimple objects is
semisimple, so in a category with finite biproducts the property is closed under finite products
and coproducts. In an abelian category a semisimple object has finite length, each of its
subobjects is a direct summand, and its subobjects and quotients are semisimple.

An Artinian object, in particular an object of finite length, is semisimple exactly when its
lattice of subobjects is complemented
(`CategoryTheory.IsSemisimpleObject.iff_complementedLattice`). The corresponding criterion for
small coproducts of simple objects is `TauCeti.complementedLattice_iff_exists_iso_sigma`.

See Wisbauer, *Foundations of Module and Ring Theory*, §§20.1–20.2, for the module case.
-/

public section

open CategoryTheory Limits

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

namespace IsSemisimpleObject

/-- A finite biproduct of simple objects is semisimple. -/
private theorem biproduct_simples {ι : Type*} [Finite ι] (S : ι → C) [HasBiproduct S]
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
    ((biproduct.isLimit _).conePointsIsoOfNatIso p.isLimit Discrete.natIsoFunctor.symm)
    (biproduct _ fun j ↦ p.prop_diag_obj ⟨j⟩)⟩

instance [HasFiniteBiproducts C] :
    (IsSemisimpleObject (C := C)).IsClosedUnderFiniteCoproducts where
  isClosedUnderColimitsOfShape _ _ := ⟨fun _ ⟨p⟩ ↦ IsSemisimpleObject.prop_of_iso
    ((biproduct.isColimit _).coconePointsIsoOfNatIso p.isColimit Discrete.natIsoFunctor.symm)
    (biproduct _ fun j ↦ p.prop_diag_obj ⟨j⟩)⟩

end IsSemisimpleObject

end CategoryTheory

namespace CategoryTheory.IsSemisimpleObject

open TauCeti Subobject

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : C}

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A semisimple object has finite length. -/
theorem length_ne_top (h : IsSemisimpleObject X) : length X ≠ ⊤ := by
  obtain ⟨ι, _, S, hS, _, ⟨e⟩⟩ := h.exists_biproduct_simples
  simp [e.length_eq]

/-- A semisimple object satisfies the ascending chain condition on subobjects. -/
theorem isNoetherianObject (h : IsSemisimpleObject X) : IsNoetherianObject X :=
  isNoetherianObject_of_length_ne_top h.length_ne_top

/-- A semisimple object satisfies the descending chain condition on subobjects. -/
theorem isArtinianObject (h : IsSemisimpleObject X) : IsArtinianObject X :=
  isArtinianObject_of_length_ne_top h.length_ne_top

/-- The subobject lattice of a semisimple object is complemented. -/
theorem complementedLattice (h : IsSemisimpleObject X) : ComplementedLattice (Subobject X) := by
  classical
  obtain ⟨ι, _, S, hS, _, ⟨e⟩⟩ := h.exists_biproduct_simples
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
  obtain ⟨s, hatom, hind, hsup⟩ := exists_finset_isAtom_sup_eq (⊤ : Subobject X)
  let A (i : s) := (i.val : Subobject X)
  let S (i : s) := (A i : C)
  let f : (∐ S) ⟶ X := Sigma.desc fun i ↦ (A i).arrow
  have : Mono f := mono_sigmaDesc_of_supIndep_univ A (by
    simpa only [Finset.univ_eq_attach, A, id_eq] using hind.attach)
  have hL := isLUB_imageSubobject_sigmaDesc A
  simp only [A, Subtype.range_coe_subtype, Finset.setOfPred_mem] at hL
  have him : imageSubobject f = ⊤ := (hL.unique Finset.isLUB_sup_id).trans hsup
  have : Epi f := (imageSubobject_eq_top_iff_epi f).1 him
  have := isIso_of_mono_of_epi f
  have (i : s) : Simple (S i) := (subobject_simple_iff_isAtom (A i)).2 (hatom i i.property)
  exact IsSemisimpleObject.prop_of_iso (biproduct.isoCoproduct S ≪≫ asIso f)
    (biproduct S fun i ↦ of_simple (S i))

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
