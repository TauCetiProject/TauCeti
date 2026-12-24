/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.Algebra.Category.Ring.WittVector
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.WittVector.PerfectQuotient

import Mathlib.RingTheory.WittVector.Complete
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.WittVector.Defs
import TauCeti.RingTheory.WittVector.Quotient
import TauCeti.RingTheory.WittVector.Teichmuller.Coeff

/-!
# Strict `p`-rings and perfect rings of characteristic `p`

A strict `p`-ring is a `p`-torsion-free, `p`-adically complete ring `A` whose reduction `A ⧸ (p)` is
perfect. Reduction modulo `p` is an equivalence from the category of strict `p`-rings to the
category of perfect rings in which `p = 0`, with inverse `R ↦ W(R)`. This is the classical theory of
strict `p`-rings (Serre, Chapter II, §§5–6), which Bhatt and Scholze use for perfect `δ`-rings in
Corollary 2.31. Both categories are full subcategories of `CommRingCat`, and both contain the zero
ring.

## Main declarations

* `CommRingCat.isStrictPRing`, `CommRingCat.isPerfectFpAlgebra`: the two properties of rings.
* `CommRingCat.strictPRingReduction`: the functor `A ↦ A ⧸ (p)`.
* `CommRingCat.strictPRingWittVector`: the functor `R ↦ W(R)`, the restriction of
  `CommRingCat.wittVector`.
* `CommRingCat.strictPRingWittVectorCompReductionIso`,
  `CommRingCat.strictPRingReductionCompWittVectorIso`: the natural isomorphisms `W(R) ⧸ (p) ≅ R`
  and `W(A ⧸ (p)) ≅ A`, both described by the zeroth Witt coordinate.
* `CommRingCat.strictPRingEquivalence`: the equivalence given by `A ↦ A ⧸ (p)`, with inverse
  `R ↦ W(R)`.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter II,
  §5 (strict `p`-rings, and Proposition 10 on lifting homomorphisms of residue rings) and §6
  (Witt vectors).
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
def isPerfectFpAlgebra : ObjectProperty CommRingCat.{u} := fun R ↦ PerfectRing R p ∧ (p : R) = 0

variable {p}

/-- The defining conditions of a strict `p`-ring. -/
theorem isStrictPRing_iff {A : CommRingCat.{u}} : isStrictPRing p A ↔
    IsRegular (p : A) ∧ IsAdicComplete (span {(p : A)}) A ∧
      PerfectRing (A ⧸ span {(p : A)}) p :=
  Iff.rfl

/-- The defining conditions of a perfect ring of characteristic `p`. -/
theorem isPerfectFpAlgebra_iff {R : CommRingCat.{u}} :
    isPerfectFpAlgebra p R ↔ PerfectRing R p ∧ (p : R) = 0 :=
  Iff.rfl

/-- The reduction of a strict `p`-ring is a perfect ring of characteristic `p`. -/
theorem isPerfectFpAlgebra_quotient {A : CommRingCat.{u}} (hA : isStrictPRing p A) :
    isPerfectFpAlgebra p (of (A ⧸ span {(p : A)})) :=
  ⟨hA.2.2, (map_natCast (Ideal.Quotient.mk _) p).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton_self _))⟩

variable (p) in
/-- Reduction modulo `p`, `A ↦ A ⧸ (p)`, from strict `p`-rings to perfect rings of
characteristic `p`. -/
@[expose, simps! obj_obj]
def strictPRingReduction :
    (isStrictPRing.{u} p).FullSubcategory ⥤ (isPerfectFpAlgebra.{u} p).FullSubcategory where
  obj A := ⟨of (A.obj ⧸ span {(p : A.obj)}), isPerfectFpAlgebra_quotient A.property⟩
  map f := ObjectProperty.homMk <| ofHom <| ModP.map p f.hom.hom
  map_id _ := ObjectProperty.hom_ext _ <| hom_ext <| ModP.map_id p
  map_comp f g := ObjectProperty.hom_ext _ <| hom_ext <| ModP.map_comp p g.hom.hom f.hom.hom

/-- The reduction of a homomorphism is computed on representatives. -/
@[simp]
theorem strictPRingReduction_map_mk {A B : (isStrictPRing.{u} p).FullSubcategory} (f : A ⟶ B)
    (a : A.obj) : ((strictPRingReduction p).map f).hom.hom (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (f.hom.hom a) :=
  ModP.map_mk p f.hom.hom a

variable [hp : Fact p.Prime]

section WittVector

/-- The ring `W(R)` of Witt vectors of a perfect ring `R` of characteristic `p` is a strict
`p`-ring. -/
theorem isStrictPRing_wittVector {R : CommRingCat.{u}} (hR : isPerfectFpAlgebra p R) :
    isStrictPRing p (of (WittVector p R)) := by
  have := hR.1
  have hquot := (WittVector.quotientPEquivOfNatCastEqZero hR.2).symm.toMulEquiv.perfectRing p
  cases subsingleton_or_nontrivial R
  · exact ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      inferInstance, hquot⟩
  · have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).2 hR.2
    exact ⟨WittVector.isRegular_natCast, inferInstance, hquot⟩

variable (p) in
/-- Witt vectors, `R ↦ W(R)`, from perfect rings of characteristic `p` to strict `p`-rings: the
restriction of the functor `CommRingCat.wittVector`. -/
@[expose, simps! obj_obj]
def strictPRingWittVector :
    (isPerfectFpAlgebra.{u} p).FullSubcategory ⥤ (isStrictPRing.{u} p).FullSubcategory :=
  (isStrictPRing p).lift ((isPerfectFpAlgebra p).ι ⋙ wittVector p) fun R ↦
    isStrictPRing_wittVector R.property

/-- `strictPRingWittVector` acts on homomorphisms by applying them to the Witt coordinates. -/
@[simp]
theorem strictPRingWittVector_map_hom_hom {R S : (isPerfectFpAlgebra.{u} p).FullSubcategory}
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
      have := R.property.1
      (WittVector.quotientPEquivOfNatCastEqZero R.property.2).toCommRingCatIso)
    fun {R S} f ↦ by
      have := R.property.1
      have := S.property.1
      ext x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact (congrArg (WittVector.quotientPEquivOfNatCastEqZero S.property.2)
        (ModP.map_mk p (WittVector.map f.hom.hom) x)).trans <|
          (WittVector.quotientPEquivOfNatCastEqZero_mk S.property.2 _).trans <|
            (WittVector.map_coeff f.hom.hom x 0).trans <|
              congrArg f.hom.hom (WittVector.quotientPEquivOfNatCastEqZero_mk R.property.2 x).symm

/-- `strictPRingWittVectorCompReductionIso` is the zeroth Witt coordinate. The source and target are
given explicitly so that the left side is in `simp` normal form. -/
@[simp]
theorem strictPRingWittVectorCompReductionIso_hom_app_mk
    (R : (isPerfectFpAlgebra.{u} p).FullSubcategory) (x : WittVector p R.obj) :
    Hom.hom (R := ((strictPRingReduction p).obj ((strictPRingWittVector p).obj R)).obj)
      (S := R.obj) ((strictPRingWittVectorCompReductionIso p).hom.app R).hom
      (Ideal.Quotient.mk _ x) = x.coeff 0 :=
  have := R.property.1
  WittVector.quotientPEquivOfNatCastEqZero_mk R.property.2 x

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

variable (p) in
/-- A strict `p`-ring `A` is the ring of Witt vectors of its reduction: the isomorphism
`W(A ⧸ (p)) ≅ A`, natural in `A`, which reduces modulo `p` to
`CommRingCat.strictPRingWittVectorCompReductionIso` for `R = A ⧸ (p)`. -/
def strictPRingReductionCompWittVectorIso :
    strictPRingReduction.{u} p ⋙ strictPRingWittVector p ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun A ↦ (strictPRingReduction p).preimageIso
      ((strictPRingWittVectorCompReductionIso p).app ((strictPRingReduction p).obj A)))
    fun f ↦ (strictPRingReduction p).map_injective <| by
      simpa using (strictPRingWittVectorCompReductionIso p).hom.naturality
        ((strictPRingReduction p).map f)

/-- The image in `A ⧸ (p)` of the element of `A` corresponding to a Witt vector is its zeroth
coordinate. The source and target are given explicitly so that the left side is in `simp` normal
form. -/
@[simp]
theorem mk_strictPRingReductionCompWittVectorIso_hom_app
    (A : (isStrictPRing.{u} p).FullSubcategory) (x : WittVector p (A.obj ⧸ span {(p : A.obj)})) :
    Ideal.Quotient.mk (span {(p : A.obj)})
      (Hom.hom (R := ((strictPRingWittVector p).obj ((strictPRingReduction p).obj A)).obj)
        (S := A.obj) ((strictPRingReductionCompWittVectorIso p).hom.app A).hom x) = x.coeff 0 := by
  have h : (strictPRingReduction p).map ((strictPRingReductionCompWittVectorIso p).hom.app A) =
      (strictPRingWittVectorCompReductionIso p).hom.app ((strictPRingReduction p).obj A) := by
    simp [strictPRingReductionCompWittVectorIso]
  exact (strictPRingReduction_map_mk
    ((strictPRingReductionCompWittVectorIso p).hom.app A) x).symm.trans <|
    congr(($h).hom.hom (Ideal.Quotient.mk _ x)).trans <|
      strictPRingWittVectorCompReductionIso_hom_app_mk ((strictPRingReduction p).obj A) x

/-- The zeroth coordinate of the Witt vector corresponding to `a : A` is the class of `a` in
`A ⧸ (p)`. The source and target are given explicitly so that the left side is in `simp` normal
form. -/
@[simp]
theorem coeff_zero_strictPRingReductionCompWittVectorIso_inv_app
    (A : (isStrictPRing.{u} p).FullSubcategory) (a : A.obj) :
    WittVector.coeff (p := p) (R := A.obj ⧸ span {(p : A.obj)})
      (Hom.hom (R := A.obj)
        (S := ((strictPRingWittVector p).obj ((strictPRingReduction p).obj A)).obj)
        ((strictPRingReductionCompWittVectorIso p).inv.app A).hom a) 0 = Ideal.Quotient.mk _ a :=
  (mk_strictPRingReductionCompWittVectorIso_hom_app A _).symm.trans
    congr(Ideal.Quotient.mk (span {(p : A.obj)})
      (($((strictPRingReductionCompWittVectorIso p).inv_hom_id_app A)).hom.hom a))

variable (p) in
/-- **Strict `p`-rings are equivalent to perfect rings of characteristic `p`** by reduction modulo
`p`, with inverse `R ↦ W(R)` (Serre, *Local Fields*, Chapter II, §§5–6). The unit and counit are the
isomorphisms `A ≅ W(A ⧸ (p))` and `W(R) ⧸ (p) ≅ R` above. The body is exposed because the statements
about the unit and counit need `functor` and `inverse` to unfold to these two functors. -/
@[expose, simps]
def strictPRingEquivalence :
    (isStrictPRing.{u} p).FullSubcategory ≌ (isPerfectFpAlgebra.{u} p).FullSubcategory where
  functor := strictPRingReduction p
  inverse := strictPRingWittVector p
  unitIso := (strictPRingReductionCompWittVectorIso p).symm
  counitIso := strictPRingWittVectorCompReductionIso p
  functor_unitIso_comp A := by simp [strictPRingReductionCompWittVectorIso]

instance isEquivalence_strictPRingReduction : (strictPRingReduction.{u} p).IsEquivalence :=
  (strictPRingEquivalence p).isEquivalence_functor

instance isEquivalence_strictPRingWittVector : (strictPRingWittVector.{u} p).IsEquivalence :=
  (strictPRingEquivalence p).isEquivalence_inverse

end CommRingCat
