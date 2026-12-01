/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.Order.CompactlyGenerated.Basic

import TauCeti.CategoryTheory.Abelian.ImageSubobject
import TauCeti.CategoryTheory.Abelian.Subobject.Modular
import TauCeti.CategoryTheory.Subobject.Image
import TauCeti.CategoryTheory.Subobject.IndependentCoproduct
import TauCeti.CategoryTheory.Subobject.Limits

/-!
# Semisimple objects in abelian categories

With exact filtered colimits, an object with a compactly generated subobject lattice is a
coproduct of simple objects if and only if its subobject lattice is complemented. A
supremum-independent family of subobjects embeds as a coproduct, by exactness of the
filtered colimit of finite subsums.

When every subobject lattice is compactly generated, it suffices to test complementedness
on a separating family of objects.

See B. Mitchell, *Rings with several objects*, §4, p. 19, for semisimple objects defined
by coproduct decompositions. The ring-module criterion is in R. Wisbauer,
*Foundations of Module and Ring Theory*, §§20.1–20.2.
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory.Subobject

variable {D : Type u} [Category.{v} D] {X : D}
variable [LocallySmall.{w} D] [WellPowered.{w} D] [HasCoproducts.{w} D]

/-- Every map from a coproduct of simple objects factors through the supremum of the simple
subobjects of its target. -/
theorem sSup_atoms_factors_of_sigma [Preadditive D] [HasZeroObject D] [HasKernels D] [HasImages D]
    {ι : Type w} (A : ι → D) (hA : ∀ i, Simple (A i))
    (f : (∐ A) ⟶ X) : (SupSet.sSup {T : Subobject X | IsAtom T}).Factors f := by
  let S := SupSet.sSup {T : Subobject X | IsAtom T}
  have h₁ (i : ι) : imageSubobject (Sigma.ι A i ≫ f) ≤ S := by
    let := hA i
    by_cases hi : Sigma.ι A i ≫ f = 0
    · simp [hi]
    · exact _root_.le_sSup (isAtom_imageSubobject_of_ne_zero _ hi)
  let g : (∐ A) ⟶ S := Sigma.desc (fun i ↦ S.factorThru (Sigma.ι A i ≫ f)
    ((imageSubobject_le_iff_factors _ _).1 (h₁ i)))
  have hg : g ≫ S.arrow = f := Sigma.hom_ext _ _ (fun i ↦ by simp [g])
  exact hg ▸ factors_comp_arrow g

variable [Abelian D] [HasWidePullbacks.{w} D]

/-- An epimorphic image of a small coproduct of simple objects has a complemented subobject
lattice whenever its subobjects are compactly generated. -/
theorem complementedLattice_of_epi_sigma [IsCompactlyGenerated (Subobject X)]
    {ι : Type w} (A : ι → D) (hA : ∀ i, Simple (A i)) (f : (∐ A) ⟶ X) [Epi f] :
    ComplementedLattice (Subobject X) := by
  apply complementedLattice_of_sSup_atoms_eq_top
  let S := SupSet.sSup {T : Subobject X | IsAtom T}
  have hEpi : Epi S.arrow := epi_of_epi_fac
    (S.factorThru_arrow f (sSup_atoms_factors_of_sigma A hA f))
  exact (mk_arrow S).symm.trans ((epi_iff_mk_eq_top S.arrow).1 hEpi)

/-- In an abelian category with compactly generated subobject lattices, it suffices to test
complementedness on a separating family of objects. -/
theorem _root_.CategoryTheory.ObjectProperty.IsSeparating.forall_complementedLattice_subobject_iff
    [∀ X : D, IsCompactlyGenerated (Subobject X)] {P : ObjectProperty D} (hP : P.IsSeparating) :
    (∀ X : D, ComplementedLattice (Subobject X)) ↔
      (∀ G : D, P G → ComplementedLattice (Subobject G)) := by
  refine ⟨fun h G _ ↦ h G, fun h X ↦ ?_⟩
  apply complementedLattice_of_sSup_atoms_eq_top
  let S := SupSet.sSup {T : Subobject X | IsAtom T}
  have hS : Epi S.arrow := by
    constructor
    intro Y f g hfg
    apply hP f g
    intro G hG k
    let := h G hG
    let atoms : Set (Subobject G) := {T | IsAtom T}
    let σ := smallCoproductDesc atoms
    have hσ : Epi σ := (imageSubobject_eq_top_iff_epi _).1
      (sSup_atoms_eq_top (α := Subobject G))
    have hfac : S.Factors k := (S.factors_comp_iff_of_epi σ k).1
      (sSup_atoms_factors_of_sigma _ (fun i ↦ (subobject_simple_iff_isAtom _).2
        ((symm_apply_mem_iff_mem_image _ _ _).2 i.property)) (σ ≫ k))
    rw [← S.factorThru_arrow k hfac, Category.assoc, hfg, ← Category.assoc]
  exact (mk_arrow S).symm.trans ((epi_iff_mk_eq_top S.arrow).1 hS)

variable [HasFilteredColimitsOfSize.{w, w} D] [AB5OfSize.{w, w} D]

/-- If simple subobjects have supremum top, the ambient object has a small coproduct
decomposition into simple subobjects. -/
theorem exists_isIso_sigmaDesc_of_sSup_atoms_eq_top [IsCompactlyGenerated (Subobject X)]
    (h : sSup {S : Subobject X | IsAtom S} = ⊤) :
    ∃ (ι : Type w) (A : ι → Subobject X), (∀ i, Simple (A i : D)) ∧
      IsIso (Sigma.desc fun i ↦ (A i).arrow) := by
  obtain ⟨s, hind, hsup, hatom⟩ := exists_sSupIndep_of_sSup_atoms_eq_top h
  let e := (equivShrink.{w} s).symm
  let A (i : Shrink.{w} s) := (e i).val
  have hind' : iSupIndep A := ((sSupIndep_iff s).mp hind).comp e.injective
  have hrange : Set.range A = s :=
    (e.surjective.range_comp Subtype.val).trans Subtype.range_coe
  let f := Sigma.desc fun i ↦ (A i).arrow
  have hf : Mono f := mono_sigmaDesc_of_forall_supIndep A fun s ↦ hind'.supIndep' s
  have htop : imageSubobject f = ⊤ :=
    ((isLUB_imageSubobject_sigmaDesc A).unique (isLUB_sSup _)).trans
      ((congrArg SupSet.sSup hrange).trans hsup)
  have hiso : IsIso f := (isIso_iff_mk_eq_top f).2 ((imageSubobject_mono f).symm.trans htop)
  exact ⟨_, A, fun i ↦ (subobject_simple_iff_isAtom (A i)).2 (hatom (e i).property), hiso⟩

/-- An object with compactly generated subobjects has a complemented subobject lattice if and
only if it is a small coproduct of simple objects. -/
theorem complementedLattice_iff_exists_iso_sigma (X : D) [IsCompactlyGenerated (Subobject X)] :
    ComplementedLattice (Subobject X) ↔
      ∃ (ι : Type w) (A : ι → D), (∀ i, Simple (A i)) ∧ Nonempty (X ≅ ∐ A) := by
  constructor
  · intro h
    obtain ⟨ι, A, hA, hIso⟩ := exists_isIso_sigmaDesc_of_sSup_atoms_eq_top
      (X := X) sSup_atoms_eq_top
    exact ⟨ι, fun i ↦ (A i : D), hA, ⟨(asIso (Sigma.desc fun i ↦ (A i).arrow)).symm⟩⟩
  · rintro ⟨ι, A, hA, ⟨e⟩⟩
    exact complementedLattice_of_epi_sigma A hA e.inv

end CategoryTheory.Subobject
