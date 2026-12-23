/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import TauCeti.Algebra.Category.CommAlgCat.WittVector
import TauCeti.RingTheory.Perfect.Colimit
import TauCeti.RingTheory.Perfect.Localization
import TauCeti.RingTheory.Perfect.TensorProduct

/-!
# Perfect algebras of characteristic `p`

Let `p` be a prime and `R` a commutative ring. This file studies the full subcategory
`CommAlgCat.PerfectFpAlgCat p R` of the commutative `R`-algebras in which `p = 0` and `x ↦ x ^ p` is
bijective. It is closed under localization at an element, under quotients by radical ideals and
under tensor products, and restriction of scalars along `R → S` takes perfect `S`-algebras to
perfect `R`-algebras. For a perfect `R`-algebra `S`, a perfect `S`-algebra is the same as a perfect
`R`-algebra `T` with a map `S → T`. The inclusion into all commutative `R`-algebras has a left
adjoint, the *perfection* `A ↦ colim (A ⧸ p → A ⧸ p → ⋯)` along `x ↦ x ^ p`; neither `R` nor `A` has
to have characteristic `p`.

## Main definitions

* `CommAlgCat.PerfectFpAlgCat p R`: the category of perfect `R`-algebras of characteristic `p`.
* `CommAlgCat.PerfectFpAlgCat.residueField A m`: the residue field of a perfect algebra at a maximal
  ideal.
* `CommAlgCat.perfectRestrictScalars f`: restriction of scalars between these categories.
* `CommAlgCat.perfectStructureMap T`: the structure map `S → T` of a perfect `S`-algebra `T`, as a
  map of perfect `R`-algebras.
* `CommAlgCat.perfection p R`: the perfection functor, and `CommAlgCat.perfectionAdjunction p R`,
  its adjunction with the inclusion.

## Main results

* `CommAlgCat.isPerfectFpAlgebra.localizationAway`, `CommAlgCat.isPerfectFpAlgebra.quotient`,
  `CommAlgCat.isPerfectFpAlgebra.tensorProduct`: closure under principal localizations, quotients by
  radical ideals and tensor products.
* `CommAlgCat.exists_iso_perfectRestrictScalars_obj`,
  `CommAlgCat.exists_perfectRestrictScalars_map_eq`: every map `S → B` of perfect `R`-algebras is
  the structure map of a perfect `S`-algebra, and the maps of perfect `R`-algebras which commute
  with the structure maps are the maps of `S`-algebras.
-/

public section

open CategoryTheory TensorProduct

universe w v u

namespace CommAlgCat

variable (p : ℕ) (R : Type u) [CommRing R]

/-- The category of perfect commutative `R`-algebras of characteristic `p`, as a full subcategory of
the commutative `R`-algebras. The zero ring is included. -/
abbrev PerfectFpAlgCat : Type _ :=
  (isPerfectFpAlgebra.{w} (R := R) p).FullSubcategory

variable {p R}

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

variable {S : PerfectFpAlgCat.{u} p R}

/-- The structure map `S → T` of a perfect algebra `T` over a perfect `R`-algebra `S`, as a map of
perfect `R`-algebras. -/
noncomputable def perfectStructureMap (T : PerfectFpAlgCat.{u} p S.obj) :
    S ⟶ (perfectRestrictScalars (algebraMap R S.obj)).obj T :=
  letI := Algebra.compHom T.obj (algebraMap R S.obj)
  haveI : IsScalarTower R S.obj T.obj := .of_algebraMap_eq' rfl
  -- `R` acts on the restriction of `T` through `R → S`, by definition of `restrictScalarsObj`.
  ObjectProperty.homMk (show S.obj ⟶ restrictScalarsObj (algebraMap R S.obj) T.obj from
    ofHom (IsScalarTower.toAlgHom R S.obj T.obj))

/-- The structure map acts as the algebra map. -/
theorem perfectStructureMap_hom_hom_apply (T : PerfectFpAlgCat.{u} p S.obj) (s : S.obj) :
    (perfectStructureMap T).hom.hom s = algebraMap S.obj T.obj s :=
  (rfl)

/-- Structure maps are natural. -/
@[reassoc]
theorem perfectStructureMap_comp_map {T T' : PerfectFpAlgCat.{u} p S.obj} (φ : T ⟶ T') :
    perfectStructureMap T ≫ (perfectRestrictScalars (algebraMap R S.obj)).map φ =
      perfectStructureMap T' := by
  ext s
  exact (congrArg φ.hom.hom (perfectStructureMap_hom_hom_apply T s)).trans
    ((φ.hom.hom.commutes s).trans (perfectStructureMap_hom_hom_apply T' s).symm)

variable (S) in
/-- A perfect `R`-algebra `S` of characteristic `p`, as a perfect algebra over itself. -/
abbrev PerfectFpAlgCat.self : PerfectFpAlgCat.{u} p S.obj :=
  ⟨of S.obj S.obj, isPerfectFpAlgebra_iff.2 ⟨S.property.perfectRing, S.property.natCast_eq_zero⟩⟩

variable (S) in
/-- The structure map `S → S` of `S` as an algebra over itself is an isomorphism. -/
instance isIso_perfectStructureMap_self : IsIso (perfectStructureMap (PerfectFpAlgCat.self S)) := by
  refine (ObjectProperty.isIso_hom_iff _).1 ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  exact (funext (perfectStructureMap_hom_hom_apply (PerfectFpAlgCat.self S)) :
    ⇑(ConcreteCategory.hom (perfectStructureMap (PerfectFpAlgCat.self S)).hom) = id) ▸
      Function.bijective_id

/-- Every map `S ⟶ B` of perfect `R`-algebras is, up to an isomorphism of `B`, the structure map of
a perfect `S`-algebra. -/
theorem exists_iso_perfectRestrictScalars_obj {B : PerfectFpAlgCat.{u} p R} (φ : S ⟶ B) :
    ∃ (T : PerfectFpAlgCat.{u} p S.obj)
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
theorem exists_perfectRestrictScalars_map_eq {T T' : PerfectFpAlgCat.{u} p S.obj}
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
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

variable [Fact p.Prime]

variable (p) in
/-- The canonical ring map from `A` to the colimit perfection of `A ⧸ p`. -/
private noncomputable def perfectionRingHom (A : CommAlgCat.{w} R) :
    A →+* TauCeti.ColimitPerfection _ p (natCast_quotient_eq_zero (p := p) A) :=
  (TauCeti.ColimitPerfection.of _ p _).comp (Ideal.Quotient.mk _)

variable (p) in
/-- The perfection of `A`, as a perfect `R`-algebra. -/
private noncomputable def perfectionObj (A : CommAlgCat.{w} R) : PerfectFpAlgCat.{w} p R :=
  letI := ((perfectionRingHom p A).comp (algebraMap R A)).toAlgebra
  ⟨of R (TauCeti.ColimitPerfection _ p (natCast_quotient_eq_zero (p := p) A)),
    isPerfectFpAlgebra_iff.2
      ⟨TauCeti.ColimitPerfection.perfectRing _ _ _, TauCeti.ColimitPerfection.natCast_eq_zero⟩⟩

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
      { TauCeti.ColimitPerfection.lift (natCast_quotient_eq_zero A)
          (Ideal.Quotient.lift (Ideal.span {(p : A)}) (g.hom : A →+* T.obj) fun a ha ↦ by
            obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
            simp [T.property.natCast_eq_zero]) with
        commutes' r := (TauCeti.ColimitPerfection.lift_of _ _).trans (g.hom.commutes r) }
  left_inv g := by
    have := T.property.perfectRing
    ext1; ext1
    refine AlgHom.ext (RingHom.congr_fun (TauCeti.ColimitPerfection.hom_ext
      (Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦ ?_))))
    exact TauCeti.ColimitPerfection.lift_of _ _
  right_inv g := by
    have := T.property.perfectRing
    ext a
    exact TauCeti.ColimitPerfection.lift_of _ _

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

end Perfection

end CommAlgCat
