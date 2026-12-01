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

import TauCeti.CategoryTheory.Abelian.Subobject.Modular
import TauCeti.CategoryTheory.Subobject.IndependentCoproduct
import TauCeti.CategoryTheory.Subobject.Limits

/-!
# Semisimple objects in abelian categories

With exact filtered colimits, an object with a compactly generated subobject lattice is a
coproduct of simple objects if and only if its subobject lattice is complemented. A
supremum-independent family of subobjects embeds as a coproduct, by exactness of the
filtered colimit of finite subsums.

If, on a separating family, every subobject containing all simple subobjects is the whole
object, then the same holds for every object: pulling such a subobject back along a map from a
member of the family gives a subobject containing all its simple subobjects. When every
subobject lattice is compactly generated, it follows that complementedness can be tested on a
separating family of objects.

See B. Mitchell, *Rings with several objects*, §4, p. 19, for semisimple objects defined
by coproduct decompositions. The ring-module criterion is in R. Wisbauer,
*Foundations of Module and Ring Theory*, §§20.1–20.2.
-/

public section

open CategoryTheory Limits

universe w v u

namespace TauCeti

open CategoryTheory.Subobject

variable {D : Type u} [Category.{v} D] {X : D}

/-- Suppose that on a separating family every subobject containing all simple subobjects is the
whole object. Then the same holds for every object. -/
theorem _root_.CategoryTheory.ObjectProperty.IsSeparating.eq_top_of_forall_isAtom_le
    [Preadditive D] [HasZeroObject D] [HasKernels D] [HasImages D] [HasPullbacks D] [Balanced D]
    {P : ObjectProperty D} (hP : P.IsSeparating)
    (hG : ∀ G : D, P G → ∀ Q : Subobject G, (∀ A : Subobject G, IsAtom A → A ≤ Q) → Q = ⊤)
    (T : Subobject X) (hT : ∀ A : Subobject X, IsAtom A → A ≤ T) : T = ⊤ := by
  refine eq_of_le_of_isDetecting hP.isDetecting T ⊤ le_top fun G hG' k _ ↦ ?_
  have htop : (Subobject.pullback k).obj T = ⊤ := hG G hG' _ fun A hA ↦ by
    refine (existsPullbackAdj k).gc.le_iff_le.1 ?_
    rw [exists_eq_imageSubobject]
    by_cases hA0 : A.arrow ≫ k = 0
    · simp [hA0]
    · let := (subobject_simple_iff_isAtom A).2 hA
      exact hT _ ((isAtom_imageSubobject_iff_ne_zero_from_simple _).2 hA0)
  simpa using (pullback_factors_iff k T (𝟙 G)).1 (htop ▸ top_factors (𝟙 G))

variable [LocallySmall.{w} D] [WellPowered.{w} D] [HasCoproducts.{w} D]

/-- Every map from a coproduct of simple objects factors through the supremum of the simple
subobjects of its target. -/
theorem sSup_atoms_factors_of_sigma_simples [Preadditive D] [HasZeroObject D] [HasKernels D]
    [HasImages D] {ι : Type w} (A : ι → D) (hA : ∀ i, Simple (A i)) (f : (∐ A) ⟶ X) :
    (SupSet.sSup {T : Subobject X | IsAtom T}).Factors f := by
  let S := SupSet.sSup {T : Subobject X | IsAtom T}
  have h₁ (i : ι) : imageSubobject (Sigma.ι A i ≫ f) ≤ S := by
    let := hA i
    by_cases hi : Sigma.ι A i ≫ f = 0
    · simp [hi]
    · exact _root_.le_sSup ((isAtom_imageSubobject_iff_ne_zero_from_simple _).2 hi)
  let g : (∐ A) ⟶ S := Sigma.desc (fun i ↦ S.factorThru (Sigma.ι A i ≫ f)
    ((imageSubobject_le_iff_factors _ _).1 (h₁ i)))
  have hg : g ≫ S.arrow = f := Sigma.hom_ext _ _ (fun i ↦ by simp [g])
  exact hg ▸ factors_comp_arrow g

variable [Abelian D] [HasWidePullbacks.{w} D]

/-- An epimorphic image of a small coproduct of simple objects has a complemented subobject
lattice whenever its subobjects are compactly generated. -/
theorem complementedLattice_of_epi_sigma_simples [IsCompactlyGenerated (Subobject X)]
    {ι : Type w} (A : ι → D) (hA : ∀ i, Simple (A i)) (f : (∐ A) ⟶ X) [Epi f] :
    ComplementedLattice (Subobject X) := by
  apply complementedLattice_of_sSup_atoms_eq_top
  let S := SupSet.sSup {T : Subobject X | IsAtom T}
  have hEpi : Epi S.arrow := epi_of_epi_fac
    (S.factorThru_arrow f (sSup_atoms_factors_of_sigma_simples A hA f))
  exact (mk_arrow S).symm.trans ((epi_iff_mk_eq_top S.arrow).1 hEpi)

/-- In an abelian category with compactly generated subobject lattices, it suffices to test
complementedness on a separating family of objects. -/
theorem _root_.CategoryTheory.ObjectProperty.IsSeparating.forall_complementedLattice_subobject_iff
    [∀ X : D, IsCompactlyGenerated (Subobject X)] {P : ObjectProperty D} (hP : P.IsSeparating) :
    (∀ X : D, ComplementedLattice (Subobject X)) ↔
      (∀ G : D, P G → ComplementedLattice (Subobject G)) := by
  refine ⟨fun h G _ ↦ h G, fun h X ↦ complementedLattice_of_sSup_atoms_eq_top ?_⟩
  refine hP.eq_top_of_forall_isAtom_le (fun G hG Q hQ ↦ ?_) _ fun A hA ↦ _root_.le_sSup hA
  let := h G hG
  exact eq_top_iff.2 (sSup_atoms_eq_top.symm.le.trans (sSup_le hQ))

variable [HasFilteredColimitsOfSize.{w, w} D] [AB5OfSize.{w, w} D]

/-- If simple subobjects have supremum top, the ambient object has a small coproduct
decomposition into simple subobjects. -/
theorem exists_isIso_sigmaDesc_of_sSup_atoms_eq_top [IsCompactlyGenerated (Subobject X)]
    (h : SupSet.sSup {S : Subobject X | IsAtom S} = ⊤) :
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
    exact complementedLattice_of_epi_sigma_simples A hA e.inv

end TauCeti
