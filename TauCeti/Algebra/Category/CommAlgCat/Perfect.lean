/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.Category.CommAlgCat.Quotient
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.Perfect.Colimit
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.Localization
import TauCeti.RingTheory.Perfect.TensorProduct

/-!
# Perfect algebras of characteristic `p`

Let `p` be a prime and `R` a commutative ring. This file defines the property
`CommAlgCat.isPerfectFpAlgebra p` of the commutative `R`-algebras in which `p = 0` and `x ↦ x ^ p`
is bijective, and studies the full subcategory `TauCeti.CommAlgCat.PerfectFpAlgCat p R` of these
algebras. It is closed under localization at an element, under quotients by radical ideals and
under tensor products, and restriction of scalars along `R → S` takes perfect `S`-algebras to
perfect `R`-algebras. For a perfect `R`-algebra `S`, a perfect `S`-algebra is the same as a perfect
`R`-algebra `T` with a map `S → T`. The inclusion into all commutative `R`-algebras has a left
adjoint, the *perfection* `A ↦ colim (A ⧸ p → A ⧸ p → ⋯)` along `x ↦ x ^ p`; neither `R` nor `A` has
to have characteristic `p`.

## Main definitions

* `CommAlgCat.isPerfectFpAlgebra p`: the `R`-algebras in which `p = 0` and `x ↦ x ^ p` is
  bijective, including the zero ring.
* `TauCeti.CommAlgCat.PerfectFpAlgCat p R`: the category of perfect `R`-algebras of characteristic
  `p`.
* `TauCeti.CommAlgCat.PerfectFpAlgCat.residueField A m`: the residue field of a perfect algebra at a
  maximal ideal.
* `TauCeti.CommAlgCat.perfectRestrictScalars f`: restriction of scalars between these categories.
* `TauCeti.CommAlgCat.perfectStructureMap T`: the structure map `S → T` of a perfect `S`-algebra
  `T`, as a map of perfect `R`-algebras.
* `TauCeti.CommAlgCat.perfection p R`: the perfection functor, and
  `TauCeti.CommAlgCat.perfectionAdjunction p R`, its adjunction with the inclusion.
* `TauCeti.CommAlgCat.perfectionRingEquiv p A`: the underlying ring of the perfection of `A` is the
  colimit perfection of `A ⧸ p`.

## Main results

* `CommAlgCat.isPerfectFpAlgebra.isReduced`: perfect `R`-algebras of characteristic `p` are reduced.
* `CommAlgCat.isPerfectFpAlgebra.localizationAway`, `CommAlgCat.isPerfectFpAlgebra.quotient`,
  `CommAlgCat.isPerfectFpAlgebra.tensorProduct`: closure under principal localizations, quotients by
  radical ideals and tensor products.
* `TauCeti.CommAlgCat.exists_iso_perfectRestrictScalars_obj`,
  `TauCeti.CommAlgCat.exists_perfectRestrictScalars_map_eq`: every map `S → B` of perfect
  `R`-algebras is the structure map of a perfect `S`-algebra, and the maps of perfect `R`-algebras
  which commute with the structure maps are the maps of `S`-algebras.
* `TauCeti.CommAlgCat.perfectionRingEquiv_unit_app_hom_apply`,
  `TauCeti.CommAlgCat.perfectionRingEquiv_map_hom_hom_apply`: the canonical map from `A` to its
  perfection, and the action of the perfection on maps, in terms of colimit perfections.
-/

public section

open CategoryTheory TensorProduct

universe w v u

namespace CommAlgCat

variable (p : ℕ) {R : Type u} [CommRing R]

/-- The perfect commutative `R`-algebras of characteristic `p`: those in which `p = 0` and
`x ↦ x ^ p` is bijective. The zero ring is included. -/
def isPerfectFpAlgebra : ObjectProperty (CommAlgCat.{w} R) :=
  fun S ↦ PerfectRing S p ∧ (p : S) = 0

variable {p}

/-- Unfolds `CommAlgCat.isPerfectFpAlgebra`. -/
theorem isPerfectFpAlgebra_iff {S : CommAlgCat.{w} R} :
    isPerfectFpAlgebra p S ↔ PerfectRing S p ∧ (p : S) = 0 :=
  Iff.rfl

/-- Over a base ring of characteristic `p`, only the bijectivity of `x ↦ x ^ p` has to be
checked. -/
theorem isPerfectFpAlgebra_iff_perfectRing [CharP R p] {S : CommAlgCat.{w} R} :
    isPerfectFpAlgebra p S ↔ PerfectRing S p := by
  refine isPerfectFpAlgebra_iff.trans (and_iff_left ?_)
  rw [← map_natCast (algebraMap R S), CharP.cast_eq_zero, map_zero]

/-- A perfect `R`-algebra of characteristic `p` is reduced. -/
theorem isPerfectFpAlgebra.isReduced {S : CommAlgCat.{w} R} (hS : isPerfectFpAlgebra p S) :
    IsReduced S :=
  have := hS.1
  TauCeti.isReduced_of_perfectRing_of_natCast_eq_zero hS.2

/-! ### Closure properties -/

/-- A perfect `R`-algebra of characteristic `p` is a perfect ring. -/
theorem isPerfectFpAlgebra.perfectRing {A : CommAlgCat.{w} R} (hA : isPerfectFpAlgebra p A) :
    PerfectRing A p :=
  (isPerfectFpAlgebra_iff.1 hA).1

/-- The number `p` vanishes in a perfect `R`-algebra of characteristic `p`. -/
theorem isPerfectFpAlgebra.natCast_eq_zero {A : CommAlgCat.{w} R} (hA : isPerfectFpAlgebra p A) :
    (p : A) = 0 :=
  (isPerfectFpAlgebra_iff.1 hA).2

/-- Being perfect of characteristic `p` depends only on the underlying ring. -/
@[simp]
theorem isPerfectFpAlgebra_restrictScalarsObj_iff {S : Type v} [CommRing S] (f : R →+* S)
    {A : CommAlgCat.{w} S} :
    isPerfectFpAlgebra p (restrictScalarsObj f A) ↔ isPerfectFpAlgebra p A :=
  isPerfectFpAlgebra_iff.trans (isPerfectFpAlgebra_iff (S := A)).symm

section Prime

variable [Fact p.Prime] {A : CommAlgCat.{w} R}

/-- A principal localization of a perfect `R`-algebra of characteristic `p` is perfect. -/
theorem isPerfectFpAlgebra.localizationAway (hA : isPerfectFpAlgebra p A) (a : A) :
    isPerfectFpAlgebra p (of R (Localization.Away a)) := by
  have h0 : (p : Localization.Away a) = 0 := by
    rw [← map_natCast (algebraMap A (Localization.Away a)), hA.natCast_eq_zero, map_zero]
  refine isPerfectFpAlgebra_iff.2 ⟨?_, h0⟩
  have := hA.perfectRing
  rcases subsingleton_or_nontrivial A with _ | _
  · have := (algebraMap A (Localization.Away a)).codomain_trivial
    exact .of_subsingleton _ p
  · have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hA.natCast_eq_zero
    exact IsLocalization.perfectRing p (Submonoid.powers a) (Localization.Away a)

/-- The quotient of a perfect `R`-algebra of characteristic `p` by a radical ideal is perfect. -/
theorem isPerfectFpAlgebra.quotient (hA : isPerfectFpAlgebra p A) {I : Ideal A}
    (hI : I.IsRadical) : isPerfectFpAlgebra p (of R (A ⧸ I)) :=
  have := hA.perfectRing
  isPerfectFpAlgebra_iff.2 ⟨hI.perfectRing_quotient_of_natCast_eq_zero hA.natCast_eq_zero, by
    rw [← map_natCast (Ideal.Quotient.mk I), hA.natCast_eq_zero, map_zero]⟩

/-- The tensor product of two perfect algebras over a perfect ring of characteristic `p` is
perfect. -/
theorem isPerfectFpAlgebra.tensorProduct (hA : isPerfectFpAlgebra p A) (B C : Type w) [CommRing B]
    [CommRing C] [Algebra R B] [Algebra A B] [Algebra A C] [IsScalarTower R A B]
    (hB : PerfectRing B p) (hC : PerfectRing C p) :
    isPerfectFpAlgebra p (of R (B ⊗[A] C)) := by
  have h0 : (p : B ⊗[A] C) = 0 := by
    rw [← map_natCast (algebraMap A (B ⊗[A] C)), hA.natCast_eq_zero, map_zero]
  refine isPerfectFpAlgebra_iff.2 ⟨?_, h0⟩
  rcases subsingleton_or_nontrivial (B ⊗[A] C) with _ | _
  · exact .of_subsingleton _ p
  have := hA.perfectRing
  have hp {T : Type w} [CommRing T] (g : T →+* B ⊗[A] C) (h : (p : T) = 0) : CharP T p :=
    have := g.domain_nontrivial
    (CharP.charP_iff_prime_eq_zero Fact.out).2 h
  have := hp (algebraMap A _) hA.natCast_eq_zero
  have := hp Algebra.TensorProduct.includeLeftRingHom
    (by rw [← map_natCast (algebraMap A B), hA.natCast_eq_zero, map_zero])
  have := hp (Algebra.TensorProduct.includeRight : C →ₐ[A] B ⊗[A] C).toRingHom
    (by rw [← map_natCast (algebraMap A C), hA.natCast_eq_zero, map_zero])
  exact Algebra.TensorProduct.perfectRing p

end Prime

end CommAlgCat

namespace TauCeti.CommAlgCat

open _root_.CommAlgCat

variable (p : ℕ) (R : Type u) [CommRing R]

/-- The category of perfect commutative `R`-algebras of characteristic `p`, as a full subcategory of
the commutative `R`-algebras. The zero ring is included. -/
abbrev PerfectFpAlgCat : Type _ :=
  (isPerfectFpAlgebra.{w} (R := R) p).FullSubcategory

variable {p R}

/-! ### Residue fields -/

namespace PerfectFpAlgCat

variable [Fact p.Prime] (A : PerfectFpAlgCat.{w} p R) (m : Ideal A.obj) [hm : m.IsMaximal]

/-- The residue field `A ⧸ m` of a perfect algebra `A` at a maximal ideal `m`, as a perfect
algebra. -/
abbrev residueField : PerfectFpAlgCat.{w} p R :=
  ⟨of R (A.obj ⧸ m), A.property.quotient hm.isPrime.isRadical⟩

/-- The quotient map from a perfect algebra to its residue field at a maximal ideal. -/
abbrev toResidueField : A ⟶ A.residueField m :=
  ObjectProperty.homMk (quotientMk m)

/-- The residue field at a maximal ideal is a field. -/
theorem isField_residueField : IsField (A.residueField m).obj :=
  (Ideal.Quotient.maximal_ideal_iff_isField_quotient m).1 hm

variable {A m}

/-- An ideal generates the unit ideal of the residue field at `m` exactly when it is not contained
in `m`. -/
theorem map_toResidueField_eq_top_iff {I : Ideal A.obj} :
    I.map ((A.toResidueField m).hom.hom : A.obj →+* (A.residueField m).obj) = ⊤ ↔ ¬ I ≤ m := by
  have hmk : ((A.toResidueField m).hom.hom : A.obj →+* A.obj ⧸ m) = Ideal.Quotient.mk m :=
    congrArg (AlgHom.toRingHom (R := R)) (hom_quotientMk (R := R) m)
  rw [hmk, Ideal.map_mk_eq_top_iff, sup_comm]
  exact ⟨fun h hle ↦ hm.ne_top ((sup_eq_left.2 hle).symm.trans h),
    fun h ↦ hm.out.2 _ (left_lt_sup.2 h)⟩

/-- An ideal of a perfect algebra which generates the unit ideal of every residue field is the unit
ideal. -/
theorem eq_top_of_forall_map_toResidueField_eq_top {I : Ideal A.obj}
    (h : ∀ (m : Ideal A.obj) [m.IsMaximal],
      I.map ((A.toResidueField m).hom.hom : A.obj →+* (A.residueField m).obj) = ⊤) : I = ⊤ := by
  by_contra hI
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal I hI
  exact map_toResidueField_eq_top_iff.1 (h m) hle

end PerfectFpAlgCat

/-! ### Restriction of scalars -/

/-- Restriction of scalars along `f : R →+* S`, from perfect `S`-algebras to perfect `R`-algebras of
characteristic `p`. -/
noncomputable abbrev perfectRestrictScalars {S : Type v} [CommRing S] (f : R →+* S) :
    PerfectFpAlgCat.{w} p S ⥤ PerfectFpAlgCat.{w} p R :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ restrictScalars f) fun A ↦
    (isPerfectFpAlgebra_restrictScalarsObj_iff f).2 A.property

section StructureMap

variable {S : PerfectFpAlgCat.{w} p R}

/-- The structure map `S → T` of a perfect algebra `T` over a perfect `R`-algebra `S`, as a map of
perfect `R`-algebras. -/
noncomputable def perfectStructureMap (T : PerfectFpAlgCat.{w} p S.obj) :
    S ⟶ (perfectRestrictScalars (algebraMap R S.obj)).obj T :=
  letI := Algebra.compHom T.obj (algebraMap R S.obj)
  haveI : IsScalarTower R S.obj T.obj := .of_algebraMap_eq' rfl
  -- `R` acts on the restriction of `T` through `R → S`, by definition of `restrictScalarsObj`.
  ObjectProperty.homMk (show S.obj ⟶ restrictScalarsObj (algebraMap R S.obj) T.obj from
    ofHom (IsScalarTower.toAlgHom R S.obj T.obj))

/-- The structure map acts as the algebra map. -/
@[simp]
theorem perfectStructureMap_hom_hom_apply (T : PerfectFpAlgCat.{w} p S.obj) (s : S.obj) :
    dsimp% (perfectStructureMap T).hom.hom s = algebraMap S.obj T.obj s :=
  (rfl)

/-- Structure maps are natural. -/
@[reassoc]
theorem perfectStructureMap_comp_map {T T' : PerfectFpAlgCat.{w} p S.obj} (φ : T ⟶ T') :
    perfectStructureMap T ≫ (perfectRestrictScalars (algebraMap R S.obj)).map φ =
      perfectStructureMap T' := by
  ext s
  exact (congrArg φ.hom.hom (perfectStructureMap_hom_hom_apply T s)).trans
    ((φ.hom.hom.commutes s).trans (perfectStructureMap_hom_hom_apply T' s).symm)

variable (S) in
/-- A perfect `R`-algebra `S` of characteristic `p`, as a perfect algebra over itself. -/
abbrev PerfectFpAlgCat.self : PerfectFpAlgCat.{w} p S.obj :=
  ⟨of S.obj S.obj, isPerfectFpAlgebra_iff.2 ⟨S.property.perfectRing, S.property.natCast_eq_zero⟩⟩

variable (S) in
/-- The structure map `S → S` of `S` as an algebra over itself is an isomorphism. -/
instance isIso_perfectStructureMap_self : IsIso (perfectStructureMap (PerfectFpAlgCat.self S)) := by
  let T := (perfectRestrictScalars (algebraMap R S.obj)).obj (PerfectFpAlgCat.self S)
  let f : S.obj →ₐ[R] T.obj := (perfectStructureMap (PerfectFpAlgCat.self S)).hom.hom
  have hf : ⇑f = id := funext fun s ↦
    (perfectStructureMap_hom_hom_apply (PerfectFpAlgCat.self S) s).trans
      (Algebra.algebraMap_self_apply s)
  have h : (perfectStructureMap (PerfectFpAlgCat.self S)).hom =
      (isoMk (AlgEquiv.ofBijective f (hf ▸ Function.bijective_id))).hom := by
    ext s
    simp [f]
  exact (ObjectProperty.isIso_hom_iff _).1 (h ▸ Iso.isIso_hom _)

/-- Every map `S ⟶ B` of perfect `R`-algebras is, up to an isomorphism of `B`, the structure map of
a perfect `S`-algebra. -/
theorem exists_iso_perfectRestrictScalars_obj {B : PerfectFpAlgCat.{w} p R} (φ : S ⟶ B) :
    ∃ (T : PerfectFpAlgCat.{w} p S.obj)
      (e : B ≅ (perfectRestrictScalars (algebraMap R S.obj)).obj T),
      φ ≫ e.hom = perfectStructureMap T := by
  let := (φ.hom.hom : S.obj →+* B.obj).toAlgebra
  let e := isoRestrictScalarsObjOfHom (algebraMap R S.obj) B.obj (φ.hom.hom : S.obj →+* B.obj)
    φ.hom.hom.comp_algebraMap
  refine ⟨⟨of S.obj B.obj, isPerfectFpAlgebra_iff.2
      ⟨B.property.perfectRing, B.property.natCast_eq_zero⟩⟩,
    (ObjectProperty.fullyFaithfulι _).preimageIso e, ?_⟩
  ext s
  exact isoRestrictScalarsObjOfHom_hom_hom_apply _ _ _ _ _

/-- A map of perfect `R`-algebras between perfect `S`-algebras which is compatible with the
structure maps is a map of `S`-algebras. -/
theorem exists_perfectRestrictScalars_map_eq {T T' : PerfectFpAlgCat.{w} p S.obj}
    (ψ : (perfectRestrictScalars (algebraMap R S.obj)).obj T ⟶
      (perfectRestrictScalars (algebraMap R S.obj)).obj T')
    (h : perfectStructureMap T ≫ ψ = perfectStructureMap T') :
    ∃ χ : T ⟶ T', (perfectRestrictScalars (algebraMap R S.obj)).map χ = ψ := by
  -- Restriction of scalars does not change the underlying ring.
  let g : T.obj →+* T'.obj := ψ.hom.hom.toRingHom
  have hg (s : S.obj) : g (algebraMap S.obj T.obj s) = algebraMap S.obj T'.obj s :=
    (congrArg ψ.hom.hom (perfectStructureMap_hom_hom_apply T s)).symm.trans <|
      (congrArg (fun χ ↦ χ.hom.hom s) h).trans (perfectStructureMap_hom_hom_apply T' s)
  exact ⟨ObjectProperty.homMk (ofHom { g with commutes' := hg }), rfl⟩

instance {S : Type v} [CommRing S] (f : R →+* S) :
    (perfectRestrictScalars.{w} (p := p) f).Faithful where
  map_injective {A B φ ψ} h := by
    ext a
    exact congr($(h).hom.hom a)

end StructureMap

/-! ### Perfection -/

section Perfection

/-- `p` vanishes in `A ⧸ p`. -/
private theorem natCast_quotient_eq_zero (A : CommAlgCat.{w} R) :
    (p : A ⧸ Ideal.span {(p : A)}) = 0 := by
  simpa using Ideal.Quotient.mk_singleton_self (p : A)

variable [Fact p.Prime]

variable (p) in
/-- The canonical ring map from `A` to the colimit perfection of `A ⧸ p`. -/
private noncomputable def perfectionRingHom (A : CommAlgCat.{w} R) :
    A →+* ColimitPerfection _ p (natCast_quotient_eq_zero (p := p) A) :=
  (ColimitPerfection.of _ p _).comp (Ideal.Quotient.mk _)

variable (p) in
/-- The perfection of `A`, as a perfect `R`-algebra. -/
private noncomputable def perfectionObj (A : CommAlgCat.{w} R) : PerfectFpAlgCat.{w} p R :=
  letI := ((perfectionRingHom p A).comp (algebraMap R A)).toAlgebra
  ⟨of R (ColimitPerfection _ p (natCast_quotient_eq_zero (p := p) A)),
    isPerfectFpAlgebra_iff.2
      ⟨ColimitPerfection.perfectRing _ _ _, ColimitPerfection.natCast_eq_zero⟩⟩

variable (p) in
/-- The canonical map from `A` to its perfection. -/
private noncomputable def toPerfectionObj (A : CommAlgCat.{w} R) : A ⟶ (perfectionObj p A).obj :=
  letI := ((perfectionRingHom p A).comp (algebraMap R A)).toAlgebra
  ofHom { perfectionRingHom p A with commutes' _ := rfl }

/-- Maps from the perfection of `A` to a perfect algebra are maps from `A`. -/
private noncomputable def perfectionHomEquiv (A : CommAlgCat.{w} R) (T : PerfectFpAlgCat.{w} p R) :
    (perfectionObj p A ⟶ T) ≃ (A ⟶ T.obj) where
  toFun g := toPerfectionObj p A ≫ g.hom
  invFun g :=
    letI := ((perfectionRingHom p A).comp (algebraMap R A)).toAlgebra
    haveI := T.property.perfectRing
    ObjectProperty.homMk <| ofHom
      { ColimitPerfection.lift (natCast_quotient_eq_zero A)
          (Ideal.Quotient.lift (Ideal.span {(p : A)}) (g.hom : A →+* T.obj) fun a ha ↦ by
            obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
            simp [T.property.natCast_eq_zero]) with
        commutes' r := (ColimitPerfection.lift_of _ _).trans (g.hom.commutes r) }
  left_inv g := by
    have := T.property.perfectRing
    ext1; ext1
    refine AlgHom.ext (RingHom.congr_fun (ColimitPerfection.hom_ext
      (Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦ ?_))))
    exact ColimitPerfection.lift_of _ _
  right_inv g := by
    have := T.property.perfectRing
    ext a
    exact ColimitPerfection.lift_of _ _

variable (p R) in
/-- **The perfection** of an `R`-algebra `A`: the colimit of `A ⧸ p` along `x ↦ x ^ p`, a perfect
`R`-algebra of characteristic `p`. -/
noncomputable def perfection : CommAlgCat.{w} R ⥤ PerfectFpAlgCat.{w} p R :=
  Adjunction.leftAdjointOfEquiv (G := (isPerfectFpAlgebra.{w} (R := R) p).ι) perfectionHomEquiv
    fun A _ _ g h ↦ (Category.assoc (toPerfectionObj p A) h.hom g.hom).symm

variable (p R) in
/-- Perfection is left adjoint to the inclusion of the perfect `R`-algebras of characteristic `p`
into all `R`-algebras. -/
noncomputable def perfectionAdjunction :
    perfection.{w} p R ⊣ (isPerfectFpAlgebra.{w} (R := R) p).ι :=
  Adjunction.adjunctionOfEquivLeft (G := (isPerfectFpAlgebra.{w} (R := R) p).ι) perfectionHomEquiv _

/-- The perfect `R`-algebras of characteristic `p` form a reflective subcategory of the
`R`-algebras, with reflector the perfection. -/
noncomputable instance : Reflective (isPerfectFpAlgebra.{w} (R := R) p).ι where
  L := perfection p R
  adj := perfectionAdjunction p R

variable (p) in
/-- The ring underlying the perfection of an `R`-algebra `A` is the colimit perfection of
`A ⧸ p`. -/
noncomputable def perfectionRingEquiv (A : CommAlgCat.{w} R) :
    ((perfection p R).obj A).obj ≃+* ColimitPerfection (A ⧸ Ideal.span {(p : A)}) p
      (by simpa using Ideal.Quotient.mk_singleton_self (p : A)) :=
  -- By definition `perfection p R` sends `A` to `perfectionObj p A`.
  RingEquiv.refl (perfectionObj p A).obj

/-- The canonical map from `A` to its perfection is the quotient map `A → A ⧸ p` followed by the map
to the colimit perfection. -/
@[simp]
theorem perfectionRingEquiv_unit_app_hom_apply (A : CommAlgCat.{w} R) (a : A) :
    dsimp% perfectionRingEquiv p A (((perfectionAdjunction p R).unit.app A).hom a) =
      ColimitPerfection.of _ p _ (Ideal.Quotient.mk _ a) := by
  have h : (perfectionAdjunction p R).unit.app A = toPerfectionObj p A :=
    (Adjunction.adjunctionOfEquivLeft_unit_app
      (G := (isPerfectFpAlgebra.{w} (R := R) p).ι) perfectionHomEquiv _ A).trans
        (Category.comp_id (toPerfectionObj p A))
  rw [h]
  -- `perfectionRingEquiv p A` is the identity and `toPerfectionObj p A` is defined by this formula.
  rfl

/-- The inverse of `perfectionRingEquiv p A` sends the image of `a : A` in the colimit perfection of
`A ⧸ p` to its image in the perfection of `A`. -/
@[simp]
theorem perfectionRingEquiv_symm_of_mk (A : CommAlgCat.{w} R) (a : A) :
    (perfectionRingEquiv p A).symm (ColimitPerfection.of _ p _ (Ideal.Quotient.mk _ a)) =
      dsimp% ((perfectionAdjunction p R).unit.app A).hom a :=
  (RingEquiv.symm_apply_eq _).2 (perfectionRingEquiv_unit_app_hom_apply A a).symm

/-- The perfection of `φ : A ⟶ B` is the map of colimit perfections induced by `A ⧸ p → B ⧸ p`. -/
@[simp]
theorem perfectionRingEquiv_map_hom_hom_apply {A B : CommAlgCat.{w} R} (φ : A ⟶ B)
    (x : ((perfection p R).obj A).obj) :
    perfectionRingEquiv p B (((perfection p R).map φ).hom.hom x) =
      ColimitPerfection.map _ _ (Ideal.quotientMap _ (φ.hom : A →+* B) Ideal.span_natCast_le_comap)
        (perfectionRingEquiv p A x) := by
  obtain ⟨x, rfl⟩ := (perfectionRingEquiv p A).symm.surjective x
  rw [RingEquiv.apply_symm_apply]
  -- Two ring maps to a perfect ring agree once they agree on `A`.
  refine RingHom.congr_fun (ColimitPerfection.hom_ext
    (g₁ := (perfectionRingEquiv p B).toRingHom.comp
      (((perfection p R).map φ).hom.hom.toRingHom.comp (perfectionRingEquiv p A).symm.toRingHom))
    (Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦ ?_))) x
  have h : ((perfection p R).map φ).hom.hom (((perfectionAdjunction p R).unit.app A).hom a) =
      ((perfectionAdjunction p R).unit.app B).hom (φ.hom a) :=
    congr($((perfectionAdjunction p R).unit_naturality φ).hom a)
  simp [h]

end Perfection

end TauCeti.CommAlgCat
