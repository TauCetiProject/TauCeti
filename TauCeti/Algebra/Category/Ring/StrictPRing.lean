/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.RingTheory.WittVector.MapEquiv
public import TauCeti.RingTheory.WittVector.PerfectQuotient

import Mathlib.RingTheory.WittVector.Complete
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.WittVector.Defs
import TauCeti.RingTheory.WittVector.Teichmuller.Coeff

/-!
# Strict `p`-rings and perfect rings of characteristic `p`

A strict `p`-ring is a `p`-torsion-free, `p`-adically complete ring `A` whose reduction `A ⧸ (p)` is
perfect. Reduction modulo `p` is an equivalence from the category of strict `p`-rings to the
category of perfect rings in which `p = 0`, with inverse `R ↦ W(R)` (Bhatt and Scholze,
Corollary 2.31). Both categories are full subcategories of `CommRingCat`, and both contain the zero
ring.

## Main declarations

* `CommRingCat.isStrictPRing`, `CommRingCat.isPerfectOfCharP`: the two properties of rings.
* `CommRingCat.strictPRingReduction`: the functor `A ↦ A ⧸ (p)`.
* `CommRingCat.strictPRingWittVector`: the functor `R ↦ W(R)`.
* `CommRingCat.strictPRingEquivalence`: the equivalence given by `A ↦ A ⧸ (p)`.
* `CommRingCat.strictPRingEquivalenceInverseIso`: its inverse is `R ↦ W(R)`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Corollary 2.31.
-/

public section

noncomputable section

open CategoryTheory Ideal

universe u

namespace CommRingCat

variable (p : ℕ)

/-- The **strict `p`-rings**: the rings `A` in which `p` is a nonzerodivisor, which are `p`-adically
complete, and for which `A ⧸ (p)` is perfect. The zero ring is included. -/
def isStrictPRing : ObjectProperty CommRingCat.{u} := fun A ↦
  IsRegular (p : A) ∧ IsAdicComplete (span {(p : A)}) A ∧ PerfectRing (A ⧸ span {(p : A)}) p

/-- The perfect rings of characteristic `p`: the rings in which `p = 0` and the `p`-th power map is
bijective. The zero ring is included. -/
def isPerfectOfCharP : ObjectProperty CommRingCat.{u} := fun R ↦ (p : R) = 0 ∧ PerfectRing R p

variable {p}

/-- The defining conditions of a strict `p`-ring. -/
theorem isStrictPRing_iff {A : CommRingCat.{u}} : isStrictPRing p A ↔
    IsRegular (p : A) ∧ IsAdicComplete (span {(p : A)}) A ∧
      PerfectRing (A ⧸ span {(p : A)}) p :=
  Iff.rfl

/-- The defining conditions of a perfect ring of characteristic `p`. -/
theorem isPerfectOfCharP_iff {R : CommRingCat.{u}} :
    isPerfectOfCharP p R ↔ (p : R) = 0 ∧ PerfectRing R p :=
  Iff.rfl

/-- The reduction of a strict `p`-ring is a perfect ring of characteristic `p`. -/
theorem isPerfectOfCharP_quotient {A : CommRingCat.{u}} (hA : isStrictPRing p A) :
    isPerfectOfCharP p (of (A ⧸ span {(p : A)})) :=
  ⟨(map_natCast (Ideal.Quotient.mk _) p).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton_self _)), hA.2.2⟩

variable (p) in
/-- Reduction modulo `p`, `A ↦ A ⧸ (p)`, from strict `p`-rings to perfect rings of
characteristic `p`. -/
@[expose, simps! obj_obj]
def strictPRingReduction :
    (isStrictPRing.{u} p).FullSubcategory ⥤ (isPerfectOfCharP.{u} p).FullSubcategory where
  obj A := ⟨of (A.obj ⧸ span {(p : A.obj)}), isPerfectOfCharP_quotient A.property⟩
  map {A B} f := ObjectProperty.homMk <| ofHom <|
    quotientMap (span {(p : B.obj)}) f.hom.hom <| (span_singleton_le_iff_mem _).2 <| by simp
  map_id A := by
    ext x
    simp
  map_comp f g := by
    ext x
    simp

/-- The reduction of a homomorphism is computed on representatives. -/
@[simp]
theorem strictPRingReduction_map_mk {A B : (isStrictPRing.{u} p).FullSubcategory} (f : A ⟶ B)
    (a : A.obj) : ((strictPRingReduction p).map f).hom.hom (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (f.hom.hom a) :=
  rfl

variable [hp : Fact p.Prime]

section WittVector

variable {R : Type u} [CommRing R]

/-- For a perfect ring `R` with `p = 0`, possibly zero, the kernel of `W(R) → R` is `(p)`. -/
private theorem ker_constantCoeff_eq_span (h : (p : R) = 0) [PerfectRing R p] :
    RingHom.ker (WittVector.constantCoeff (p := p) (R := R)) = span {(p : WittVector p R)} := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  · have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).2 h
    exact WittVector.ker_constantCoeff

variable (p R) in
/-- For a perfect ring `R` with `p = 0`, possibly zero, `W(R) ⧸ (p) ≃+* R` by the zeroth Witt
coordinate. For `R` nonzero this is `WittVector.quotientPEquiv`. -/
private def wittVectorQuotientEquiv (h : (p : R) = 0) [PerfectRing R p] :
    WittVector p R ⧸ span {(p : WittVector p R)} ≃+* R :=
  (quotEquivOfEq (ker_constantCoeff_eq_span h).symm).trans
    (RingHom.quotientKerEquivOfSurjective (WittVector.constantCoeff_surjective p))

private theorem wittVectorQuotientEquiv_mk (h : (p : R) = 0) [PerfectRing R p]
    (x : WittVector p R) :
    wittVectorQuotientEquiv p R h (Ideal.Quotient.mk _ x) = x.coeff 0 :=
  (rfl)

/-- The ring `W(R)` of Witt vectors of a perfect ring `R` of characteristic `p` is a strict
`p`-ring. -/
theorem isStrictPRing_wittVector {R : CommRingCat.{u}} (hR : isPerfectOfCharP p R) :
    isStrictPRing p (of (WittVector p R)) := by
  have := hR.2
  have hquot := (wittVectorQuotientEquiv p R hR.1).symm.toMulEquiv.perfectRing p
  cases subsingleton_or_nontrivial R
  · exact ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      inferInstance, hquot⟩
  · have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).2 hR.1
    exact ⟨WittVector.isRegular_natCast, inferInstance, hquot⟩

variable (p) in
/-- Witt vectors, `R ↦ W(R)`, from perfect rings of characteristic `p` to strict `p`-rings. -/
@[expose, simps! obj_obj]
def strictPRingWittVector :
    (isPerfectOfCharP.{u} p).FullSubcategory ⥤ (isStrictPRing.{u} p).FullSubcategory where
  obj R := ⟨of (WittVector p R.obj), isStrictPRing_wittVector R.property⟩
  map f := ObjectProperty.homMk (ofHom (WittVector.map f.hom.hom))
  map_id R := by ext x : 3; exact congr($(WittVector.map_id R.obj) x)
  map_comp f g := by ext x : 3; exact congr($(WittVector.map_comp f.hom.hom g.hom.hom) x)

/-- `strictPRingWittVector` acts on homomorphisms by applying them to the Witt coordinates. -/
@[simp]
theorem strictPRingWittVector_map_hom_hom {R S : (isPerfectOfCharP.{u} p).FullSubcategory}
    (f : R ⟶ S) :
    ((strictPRingWittVector p).map f).hom.hom = WittVector.map (p := p) f.hom.hom :=
  rfl

variable (p) in
/-- The zeroth Witt coordinate identifies `W(R) ⧸ (p)` with `R`, naturally in the perfect ring `R`
of characteristic `p`. -/
def strictPRingWittVectorCompReductionIso :
    strictPRingWittVector.{u} p ⋙ strictPRingReduction p ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun R ↦ ObjectProperty.isoMk _ <|
      have := R.property.2
      (wittVectorQuotientEquiv p R.obj R.property.1).toCommRingCatIso)
    fun {R S} f ↦ by
      have := R.property.2
      have := S.property.2
      ext x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact (wittVectorQuotientEquiv_mk S.property.1 _).trans <|
        (WittVector.map_coeff f.hom.hom x 0).trans <|
          congrArg f.hom.hom (wittVectorQuotientEquiv_mk R.property.1 x).symm

/-- `strictPRingWittVectorCompReductionIso` is the zeroth Witt coordinate. -/
theorem strictPRingWittVectorCompReductionIso_hom_app_mk
    (R : (isPerfectOfCharP.{u} p).FullSubcategory) (x : WittVector p R.obj) :
    ((strictPRingWittVectorCompReductionIso p).hom.app R).hom.hom (Ideal.Quotient.mk _ x) =
      x.coeff 0 :=
  have := R.property.2
  wittVectorQuotientEquiv_mk R.property.1 x

end WittVector

/-- A homomorphism of strict `p`-rings is determined by its reduction. -/
instance faithful_strictPRingReduction : (strictPRingReduction.{u} p).Faithful where
  map_injective {A B} f g h := by
    obtain ⟨hA, _, _⟩ := A.property
    obtain ⟨_, _, _⟩ := B.property
    ext1; ext1
    refine (TauCeti.WittVector.existsUnique_comp_mk_eq hA
      ((strictPRingReduction p).map f).hom.hom).unique
      (RingHom.ext fun a ↦ (strictPRingReduction_map_mk f a).symm) (RingHom.ext fun a ↦ ?_)
    rw [h]
    exact (strictPRingReduction_map_mk g a).symm

/-- Homomorphisms between reductions of strict `p`-rings lift. -/
instance full_strictPRingReduction : (strictPRingReduction.{u} p).Full where
  map_surjective {A B} φ := by
    obtain ⟨hA, _, _⟩ := A.property
    obtain ⟨_, _, _⟩ := B.property
    obtain ⟨f, hf, -⟩ := TauCeti.WittVector.existsUnique_comp_mk_eq hA φ.hom.hom
    refine ⟨ObjectProperty.homMk (ofHom f), ?_⟩
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (strictPRingReduction_map_mk _ x).trans congr($hf x)

/-- Every perfect ring `R` of characteristic `p` is the reduction of `W(R)`. -/
instance essSurj_strictPRingReduction : (strictPRingReduction.{u} p).EssSurj where
  mem_essImage R := ⟨_, ⟨(strictPRingWittVectorCompReductionIso p).app R⟩⟩

instance isEquivalence_strictPRingReduction : (strictPRingReduction.{u} p).IsEquivalence where

variable (p) in
/-- **Strict `p`-rings are equivalent to perfect rings of characteristic `p`** by reduction modulo
`p` (Bhatt and Scholze, Corollary 2.31). The inverse is `R ↦ W(R)`
(`CommRingCat.strictPRingEquivalenceInverseIso`). -/
@[expose, simps! functor]
def strictPRingEquivalence :
    (isStrictPRing.{u} p).FullSubcategory ≌ (isPerfectOfCharP.{u} p).FullSubcategory :=
  (strictPRingReduction p).asEquivalence

variable (p) in
/-- The inverse of `strictPRingEquivalence` is `R ↦ W(R)`. -/
def strictPRingEquivalenceInverseIso :
    (strictPRingEquivalence.{u} p).inverse ≅ strictPRingWittVector p :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (strictPRingWittVectorCompReductionIso p).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (strictPRingEquivalence p).unitIso.symm ≪≫ Functor.rightUnitor _

end CommRingCat
