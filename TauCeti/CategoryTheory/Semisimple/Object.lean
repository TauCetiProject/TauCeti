/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Length
public import TauCeti.CategoryTheory.Abelian.SubquotientHull
public import TauCeti.CategoryTheory.Semisimple.Basic

import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.Subobject.Modular
import TauCeti.CategoryTheory.Abelian.Subobject.Splitting
import TauCeti.CategoryTheory.Simple.Biproduct
import TauCeti.CategoryTheory.Subobject.Image
import TauCeti.CategoryTheory.Subobject.IndependentCoproduct
import TauCeti.Order.Atoms

/-!
# Semisimple objects

A semisimple object (`CategoryTheory.IsSemisimpleObject`) is isomorphic to the biproduct of a
finite family of simple objects. In a preadditive category with kernels, a morphism `X ⟶ Z` between
semisimple objects is determined by its composites with the morphisms `Z ⟶ X`
(`CategoryTheory.IsSemisimpleObject.hom_ext_of_forall_comp_eq`). The other results are for abelian
categories, where a semisimple object has finite length, each of its subobjects is a direct summand,
and its subobjects and quotients are semisimple.

An Artinian object, in particular an object of finite length, is semisimple exactly when its
lattice of subobjects is complemented
(`CategoryTheory.IsSemisimpleObject.iff_complementedLattice`). The corresponding criterion for
small coproducts of simple objects is `TauCeti.complementedLattice_iff_exists_iso_sigma`. It
assumes that `Subobject X` is compactly generated and that the category is locally small and
well-powered, with small coproducts, wide pullbacks and exact filtered colimits.

The simple subquotients of finite sums of copies of a semisimple object `X` are its simple
subobjects (`CategoryTheory.IsSemisimpleObject.subquotientHull_iff_exists_ne_zero`). Up to
isomorphism there are only finitely many of them
(`CategoryTheory.IsSemisimpleObject.finite_setOf_subquotientHull`).

## References

The proof that an Artinian object with complemented subobject lattice is semisimple follows
`TauCeti.exists_isIso_sigmaDesc_of_sSup_atoms_eq_top`, with a finite family of simple subobjects
in place of a small one.

* B. Mitchell, *Rings with several objects*, §4, p. 19, for semisimple objects defined by coproduct
  decompositions.
* R. Wisbauer, *Foundations of Module and Ring Theory*, §§20.1–20.2, for the module case.
-/

public section

universe v u

namespace CategoryTheory.IsSemisimpleObject

open Limits TauCeti Subobject

section Preadditive

variable {C : Type*} [Category* C] [Preadditive C] [HasKernels C] {X Z : C}

/-- A morphism `X ⟶ Z` of semisimple objects is determined by its composites with the morphisms
`Z ⟶ X`. -/
theorem hom_ext_of_forall_comp_eq (hX : IsSemisimpleObject X) (hZ : IsSemisimpleObject Z)
    {a b : X ⟶ Z} (h : ∀ m : Z ⟶ X, a ≫ m = b ≫ m) : a = b := by
  rw [← sub_eq_zero]
  by_contra hab
  -- Some nonzero `p : S ⟶ X` from a simple object makes `p ≫ (a - b)` admit a retraction.
  obtain ⟨S, _, p, hp, _⟩ := exists_simple_isSplitMono_comp_of_ne_zero hX hZ hab
  refine hp ?_
  calc
    p = (p ≫ (a - b)) ≫ retraction (p ≫ (a - b)) ≫ p := by
      rw [← Category.assoc, IsSplitMono.id, Category.id_comp]
    _ = p ≫ (a - b) ≫ retraction (p ≫ (a - b)) ≫ p := Category.assoc _ _ _
    _ = 0 := by rw [Preadditive.sub_comp, h, sub_self, comp_zero]

end Preadditive

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : C}

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A semisimple object has finite length. -/
theorem length_ne_top (h : IsSemisimpleObject X) : length X ≠ ⊤ := by
  obtain ⟨ι, _, S, hS, _, ⟨e⟩⟩ := iff_exists_biproduct_simples.mp h
  have hlen (i : ι) : length (S i) = 1 := length_eq_one_iff.2 (hS i)
  simp [e.length_eq, hlen]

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
    have := hS i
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
  exact of_iso_biproduct (S := S) inferInstance (biproduct.isoCoproduct S ≪≫ asIso f).symm

/-- For an Artinian object, semisimplicity is equivalent to complementedness of its subobjects. -/
theorem iff_complementedLattice [IsArtinianObject X] :
    IsSemisimpleObject X ↔ ComplementedLattice (Subobject X) :=
  ⟨complementedLattice, ComplementedLattice.isSemisimpleObject⟩

/-- Every monomorphism into a semisimple object splits. -/
theorem isSplitMono (h : IsSemisimpleObject X) (f : Y ⟶ X) [Mono f] : IsSplitMono f := by
  have := h.complementedLattice
  obtain ⟨T, hT⟩ := exists_isCompl (Subobject.mk f)
  exact Quiver.Hom.isSplitMono_of_isCompl_subobject f hT

/-- Every epimorphism out of a semisimple object splits. -/
theorem isSplitEpi (h : IsSemisimpleObject X) (p : X ⟶ Y) [Epi p] : IsSplitEpi p :=
  (TauCeti.kernelSequence_shortExact p).isSplitMono_f_iff_isSplitEpi_g.1
    (h.isSplitMono (kernel.ι p))

/-- The source of a monomorphism into a semisimple object is semisimple. -/
theorem of_mono (h : IsSemisimpleObject X) (f : Y ⟶ X) [Mono f] : IsSemisimpleObject Y := by
  have := h.complementedLattice
  have := h.isArtinianObject
  have := isArtinianObject_of_mono (Subobject.mk f).arrow
  have h' := (Subobject.subobjectOrderIso (Subobject.mk f)).complementedLattice_iff.mpr
    inferInstance
  exact IsSemisimpleObject.prop_of_iso (Subobject.underlyingIso f) h'.isSemisimpleObject

/-- The target of an epimorphism out of a semisimple object is semisimple. -/
theorem of_epi (h : IsSemisimpleObject X) (p : X ⟶ Y) [Epi p] : IsSemisimpleObject Y := by
  have := h.isSplitEpi p
  exact h.of_mono (section_ p)

instance : (IsSemisimpleObject (C := C)).IsClosedUnderSubobjects where
  prop_of_mono f _ h := h.of_mono f

instance : (IsSemisimpleObject (C := C)).IsClosedUnderQuotients where
  prop_of_epi f _ h := h.of_epi f

/-- **Simple members of the hull of a semisimple object.** A simple object is a subquotient of a
finite sum of copies of a semisimple object `X` exactly when it maps nontrivially to `X`, that is,
when it is a subobject of `X`. -/
theorem subquotientHull_iff_exists_ne_zero (h : IsSemisimpleObject X) [Simple Y] :
    subquotientHull X Y ↔ ∃ f : Y ⟶ X, f ≠ 0 := by
  constructor
  · intro hY
    obtain ⟨ι, _, Z, i, p, _, _⟩ := subquotientHull_iff.1 hY
    -- The epimorphism `p` out of the semisimple object `Z` gives a nonzero morphism `s : Y ⟶ Z`,
    -- and some component of `s ≫ i` is nonzero.
    have hZ : IsSemisimpleObject Z := (IsSemisimpleObject.biproduct _ fun _ ↦ h).of_mono i
    have hp : p ≠ 0 := fun hp ↦ Simple.not_isZero Y (IsZero.of_epi_eq_zero p hp)
    obtain ⟨s, hs⟩ := (exists_nonzero_from_simple_iff_exists_nonzero_to_simple hZ).2 ⟨p, hp⟩
    by_contra! h0
    refine hs ((cancel_mono i).1 (biproduct.hom_ext _ _ fun j ↦ ?_))
    rw [h0 ((s ≫ i) ≫ biproduct.π _ j), zero_comp, zero_comp]
  · rintro ⟨f, hf⟩
    have := mono_of_ne_zero_from_simple hf
    exact (subquotientHull X).prop_of_mono f subquotientHull_self

/-- The hull of a semisimple object contains only finitely many members of a family of pairwise
nonisomorphic simple objects. -/
theorem finite_setOf_subquotientHull (h : IsSemisimpleObject X) {ι : Type*} {S : ι → C}
    [∀ i, Simple (S i)] (hS : ∀ {i j}, (S i ≅ S j) → i = j) :
    {i | subquotientHull X (S i)}.Finite := by
  obtain ⟨κ, _, A, _, _, ⟨e⟩⟩ := iff_exists_biproduct_simples.1 h
  -- Every member in the hull is isomorphic to a summand of `X`, and a summand is isomorphic to at
  -- most one member.
  refine (Set.finite_iUnion fun k ↦ Set.Subsingleton.finite (s := {i | Nonempty (S i ≅ A k)})
    fun i ⟨a⟩ j ⟨b⟩ ↦ hS (a ≪≫ b.symm)).subset fun i hi ↦ Set.mem_iUnion.2 ?_
  obtain ⟨f, hf⟩ := h.subquotientHull_iff_exists_ne_zero.1 hi
  obtain ⟨k, _⟩ := exists_isIso_comp_π_of_ne_zero (f := f ≫ e.hom) (by simpa using hf)
  exact ⟨k, ⟨asIso ((f ≫ e.hom) ≫ biproduct.π A k)⟩⟩

end CategoryTheory.IsSemisimpleObject
