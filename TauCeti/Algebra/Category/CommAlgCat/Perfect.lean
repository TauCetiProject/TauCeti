/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.Category.CommAlgCat.Away.Basic
public import TauCeti.Algebra.Category.CommAlgCat.Quotient
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.Ideal.Quotient.Defs
public import TauCeti.RingTheory.Perfect.Colimit
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Category.Ring.Perfect
import TauCeti.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.IsPRadical.Basic
import TauCeti.RingTheory.Perfect.Localization
import TauCeti.RingTheory.Perfect.PerfectClosure

/-!
# Perfect algebras of characteristic `p`

Let `p` be a prime and `R` a commutative ring. This file defines the property
`CommAlgCat.isPerfectFpAlgebra p` of the commutative `R`-algebras in which `p = 0` and `x ↦ x ^ p`
is bijective, and studies the full subcategory `TauCeti.CommAlgCat.PerfectFpAlgCat p R` of these
algebras. It is closed under localization at an element, under quotients by radical ideals and
under tensor products over a perfect algebra `A` of characteristic `p`, and restriction of scalars
along `R → S` takes perfect `S`-algebras to perfect `R`-algebras. For a perfect `R`-algebra `S`, a
perfect `S`-algebra is the same as a perfect `R`-algebra `T` with a map `S → T`. The inclusion into
all commutative `R`-algebras has a left adjoint, the *perfection* `A ↦ colim (A ⧸ p → A ⧸ p → ⋯)`
along `x ↦ x ^ p`; neither `R` nor `A` has to have characteristic `p`.

## Main definitions

* `CommAlgCat.isPerfectFpAlgebra p`: the `R`-algebras in which `p = 0` and `x ↦ x ^ p` is
  bijective, including the zero ring.
* `TauCeti.CommAlgCat.PerfectFpAlgCat p R`: the category of perfect `R`-algebras of characteristic
  `p`.
* `TauCeti.CommAlgCat.PerfectFpAlgCat.residueField A m`: the residue field of a perfect algebra at a
  maximal ideal.
* `TauCeti.CommAlgCat.PerfectFpAlgCat.away A a`: the principal localization of a perfect algebra.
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
  radical ideals and tensor products over a perfect algebra of characteristic `p`.
* `TauCeti.CommAlgCat.PerfectFpAlgCat.exists_eq_mk_of_isField`: an object whose ring is a field
  comes from a type with a `Field` instance.
* `TauCeti.CommAlgCat.PerfectFpAlgCat.exists_isField_ker_eq`: every prime ideal of a perfect algebra
  is the kernel of a map to a perfect field.
* `TauCeti.CommAlgCat.PerfectFpAlgCat.exists_isField_comp_eq_comp`: two perfect extension fields of
  a perfect field have a common perfect extension field.
* `TauCeti.CommAlgCat.PerfectFpAlgCat.exists_isField_isPullback`: two perfect subfields of a perfect
  algebra have a perfect field as their intersection.
* `TauCeti.CommAlgCat.PerfectFpAlgCat.existsUnique_toAway_comp_eq_iff`: a map out of a perfect
  algebra `A` factors through its localization at `a`, uniquely, exactly when it inverts `a`.
* `TauCeti.CommAlgCat.exists_iso_perfectRestrictScalars_obj`,
  `TauCeti.CommAlgCat.exists_perfectRestrictScalars_map_eq`: every map `S → B` of perfect
  `R`-algebras is the structure map of a perfect `S`-algebra, and the maps of perfect `R`-algebras
  which commute with the structure maps are the maps of `S`-algebras.
* `TauCeti.CommAlgCat.perfectionRingEquiv_unit_app_hom_apply`,
  `TauCeti.CommAlgCat.perfectionRingEquiv_map_hom_hom_apply`: the canonical map from `A` to its
  perfection, and the action of the perfection on maps, in terms of colimit perfections.
* `TauCeti.CommAlgCat.isDomain_perfection_obj`: the perfection of `A` is a domain if `p`
  generates a prime ideal of `A`.
* `TauCeti.CommAlgCat.connectedSpace_primeSpectrum_perfection_obj_iff`: the spectrum of the
  perfection of `A` is connected exactly when the locus `p = 0` in the spectrum of `A` is.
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

variable (R) in
/-- A perfect ring of characteristic `p` which is an `R`-algebra is a perfect `R`-algebra of
characteristic `p`. -/
theorem isPerfectFpAlgebra_of_perfectRing (S : Type w) [CommRing S] [Algebra R S] [CharP S p]
    [PerfectRing S p] : isPerfectFpAlgebra p (CommAlgCat.of R S) :=
  isPerfectFpAlgebra_iff.2 ⟨‹_›, CharP.cast_eq_zero S p⟩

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

/-- The objects of the category of perfect `R`-algebras of characteristic `p` are reduced. -/
instance (S : (isPerfectFpAlgebra.{w} (R := R) p).FullSubcategory) : IsReduced S.obj :=
  S.property.isReduced

/-! ### Closure properties -/

/-- A perfect `R`-algebra of characteristic `p` is a perfect ring. -/
theorem isPerfectFpAlgebra.perfectRing {A : CommAlgCat.{w} R} (hA : isPerfectFpAlgebra p A) :
    PerfectRing A p :=
  (isPerfectFpAlgebra_iff.1 hA).1

/-- The objects of the category of perfect `R`-algebras of characteristic `p` are perfect rings. -/
instance (S : (isPerfectFpAlgebra.{w} (R := R) p).FullSubcategory) : PerfectRing S.obj p :=
  S.property.perfectRing

/-- The number `p` vanishes in a perfect `R`-algebra of characteristic `p`. -/
theorem isPerfectFpAlgebra.natCast_eq_zero {A : CommAlgCat.{w} R} (hA : isPerfectFpAlgebra p A) :
    (p : A) = 0 :=
  (isPerfectFpAlgebra_iff.1 hA).2

/-- A nonzero perfect algebra in which `p = 0` has characteristic `p`. -/
theorem isPerfectFpAlgebra.charP_of_nontrivial [Fact p.Prime] {A : CommAlgCat.{w} R} [Nontrivial A]
    (hA : isPerfectFpAlgebra p A) : CharP A p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 hA.natCast_eq_zero

/-- A field `k` over which there is a nonzero perfect algebra with `p = 0` has
characteristic `p`. -/
theorem isPerfectFpAlgebra.charP_base [Fact p.Prime] {k : Type*} [Field k] {A : CommAlgCat.{w} k}
    [Nontrivial A] (hA : isPerfectFpAlgebra p A) : CharP k p :=
  (RingHom.charP_iff _ (algebraMap k A).injective p).2 hA.charP_of_nontrivial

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
  · have : CharP A p := hA.charP_of_nontrivial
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
  have hp (T : Type w) [CommRing T] [Algebra A T] : (p : T) = 0 := by
    rw [← map_natCast (algebraMap A T), hA.natCast_eq_zero, map_zero]
  exact isPerfectFpAlgebra_iff.2 <| TauCeti.isPerfectFpAlgebra_iff.1 <|
    TauCeti.isPerfectFpAlgebra.tensorProduct (A := A)
      (TauCeti.isPerfectFpAlgebra_iff.2 ⟨hA.perfectRing, hA.natCast_eq_zero⟩)
      (TauCeti.isPerfectFpAlgebra_iff.2 ⟨hB, hp B⟩) (TauCeti.isPerfectFpAlgebra_iff.2 ⟨hC, hp C⟩)

end Prime

end CommAlgCat

namespace TauCeti.CommAlgCat

open _root_.CommAlgCat

variable (p : ℕ) (R : Type u) [CommRing R]

/-- The category of perfect commutative `R`-algebras of characteristic `p`, as a full subcategory of
the commutative `R`-algebras. The zero ring is included. -/
abbrev PerfectFpAlgCat : Type _ :=
  (CommAlgCat.isPerfectFpAlgebra.{w} (R := R) p).FullSubcategory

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
  rw [hmk, Ideal.map_mk_eq_top_iff_not_le]

/-- Every object of `PerfectFpAlgCat p R` whose underlying ring is a field in the sense of `IsField`
is the object defined by a type `F` with a `Field` instance, which is a perfect field of
characteristic `p` and an `R`-algebra. This makes results about such types `F` available for `K`. -/
theorem exists_eq_mk_of_isField {K : PerfectFpAlgCat.{w} p R} (hK : IsField K.obj) :
    ∃ (F : Type w) (_ : Field F) (_ : CharP F p) (_ : PerfectRing F p) (_ : Algebra R F)
      (hF : isPerfectFpAlgebra p (of R F)), K = ⟨of R F, hF⟩ := by
  have := hK.nontrivial
  -- The ring underlying `hK.toField` is the given one, so both sides have the same components.
  exact ⟨K.obj, hK.toField, K.property.charP_of_nontrivial, K.property.perfectRing,
    inferInstanceAs (Algebra R K.obj), K.property, rfl⟩

/-- Every prime ideal of a perfect algebra `A` is the kernel of a map from `A` to a perfect field.
-/
theorem exists_isField_ker_eq (A : PerfectFpAlgCat.{w} p R) (P : Ideal A.obj) [P.IsPrime] :
    ∃ (K : PerfectFpAlgCat.{w} p R) (_ : IsField K.obj) (φ : A ⟶ K),
      RingHom.ker (φ.hom.hom : A.obj →+* K.obj) = P := by
  obtain ⟨K, _, _, _, φ, hφ⟩ := P.exists_ringHom_perfectField_ker_eq A.property.natCast_eq_zero
  let := (φ.comp (algebraMap R A.obj)).toAlgebra
  exact ⟨⟨of R K, _root_.CommAlgCat.isPerfectFpAlgebra_iff.2 ⟨‹_›, CharP.cast_eq_zero K p⟩⟩,
    Field.toIsField K, ObjectProperty.homMk (ofHom { φ with commutes' := fun _ ↦ rfl }), hφ⟩

/-- **Amalgamation of perfect fields.** Two perfect extension fields `L` and `M` of a perfect field
`K` have a common perfect extension field in which the two embeddings of `K` agree. -/
theorem exists_isField_comp_eq_comp {K L M : PerfectFpAlgCat.{w} p R}
    (hK : IsField K.obj) (hL : IsField L.obj) (hM : IsField M.obj) (f : K ⟶ L) (g : K ⟶ M) :
    ∃ (E : PerfectFpAlgCat.{w} p R) (_ : IsField E.obj) (f' : L ⟶ E) (g' : M ⟶ E),
      f ≫ f' = g ≫ g' := by
  -- Take a residue field of the tensor product, which is a perfect ring.
  let := hK.toField
  let := (f.hom.hom : K.obj →+* L.obj).toAlgebra
  let := (g.hom.hom : K.obj →+* M.obj).toAlgebra
  have : IsScalarTower R K.obj L.obj := .of_algebraMap_eq' f.hom.hom.comp_algebraMap.symm
  have : IsScalarTower R K.obj M.obj := .of_algebraMap_eq' g.hom.hom.comp_algebraMap.symm
  have := hL.nontrivial
  have := hM.nontrivial
  let T : PerfectFpAlgCat.{w} p R := ⟨of R (L.obj ⊗[K.obj] M.obj),
    K.property.tensorProduct L.obj M.obj L.property.perfectRing M.property.perfectRing⟩
  have : Nontrivial T.obj := inferInstanceAs (Nontrivial (L.obj ⊗[K.obj] M.obj))
  obtain ⟨m, _⟩ := Ideal.exists_maximal T.obj
  let i : L ⟶ T := ObjectProperty.homMk (ofHom Algebra.TensorProduct.includeLeft)
  let j : M ⟶ T := ObjectProperty.homMk
    (ofHom ((Algebra.TensorProduct.includeRight (R := K.obj)).restrictScalars R))
  have hij : f ≫ i = g ≫ j := by
    ext x
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul x
  exact ⟨T.residueField m, T.isField_residueField m, i ≫ T.toResidueField m,
    j ≫ T.toResidueField m, by rw [← Category.assoc, hij, Category.assoc]⟩

omit [Fact p.Prime] in
/-- A map `φ : A ⟶ B` of perfect algebras factors through an injective map `ι : C ⟶ B` if its image
is contained in the image of `ι`. -/
theorem exists_comp_eq_of_injective {A B C : PerfectFpAlgCat.{w} p R} {ι : C ⟶ B}
    (hι : Function.Injective ι.hom.hom) {φ : A ⟶ B} (h : ∀ a, ∃ c, ι.hom.hom c = φ.hom.hom a) :
    ∃ χ : A ⟶ C, χ ≫ ι = φ := by
  obtain ⟨χ, hχ⟩ := (AlgHom.range_comp_left_of_injective ι.hom.hom hι).ge h
  exact ⟨ObjectProperty.homMk (ofHom χ), ObjectProperty.hom_ext _ (CommAlgCat.hom_ext hχ)⟩

omit [Fact p.Prime] in
/-- A map from a perfect field to a nonzero perfect algebra is injective. -/
theorem injective_hom_hom_of_isField {K A : PerfectFpAlgCat.{w} p R} (hK : IsField K.obj)
    [Nontrivial A.obj] (φ : K ⟶ A) : Function.Injective φ.hom.hom :=
  let := hK.toField
  (φ.hom.hom : K.obj →+* A.obj).injective

omit [Fact p.Prime] in
/-- **Intersections of perfect fields.** Two perfect fields `K` and `L` with maps to a nonzero
perfect algebra `M` have a pullback over `M` which is a perfect field, the intersection of `K` and
`L` in `M`. Its elements are the pairs of elements of `K` and `L` with the same image in `M`. -/
theorem exists_isField_isPullback {K L M : PerfectFpAlgCat.{w} p R} (hK : IsField K.obj)
    (hL : IsField L.obj) [Nontrivial M.obj] (φ : K ⟶ M) (ψ : L ⟶ M) :
    ∃ (K₀ : PerfectFpAlgCat.{w} p R) (_ : IsField K₀.obj) (α : K₀ ⟶ K) (β : K₀ ⟶ L),
      IsPullback α β φ ψ ∧ ∀ a b, φ.hom.hom a = ψ.hom.hom b ↔
        ∃ c, α.hom.hom c = a ∧ β.hom.hom c = b := by
  let := hK.toField
  let := hL.toField
  have hψ := injective_hom_hom_of_isField hL ψ
  -- The elements of `K` whose image in `M` comes from `L`.
  let E : Subalgebra R K.obj := ψ.hom.hom.range.comap φ.hom.hom
  obtain ⟨β, hβ⟩ : φ.hom.hom.comp E.val ∈
      Set.range (fun x : E →ₐ[R] L.obj ↦ ψ.hom.hom.comp x) :=
    (AlgHom.range_comp_left_of_injective ψ.hom.hom hψ).ge fun a ↦ a.property
  replace hβ (a : E) : ψ.hom.hom (β a) = φ.hom.hom a := DFunLike.congr_fun hβ a
  have hE (a : K.obj) (b : L.obj) : φ.hom.hom a = ψ.hom.hom b ↔ ∃ c : E, E.val c = a ∧ β c = b := by
    refine ⟨fun hab ↦ ⟨⟨a, b, hab.symm⟩, rfl, hψ ((hβ _).trans hab)⟩, ?_⟩
    rintro ⟨c, rfl, rfl⟩
    exact (hβ c).symm
  have := K.property.perfectRing
  have := L.property.perfectRing
  have : PerfectRing E p := .of_forall_eq_iff (α := (E.val : E →* K.obj)) (β := (β : E →* L.obj))
    (φ := (φ.hom.hom : K.obj →* M.obj)) (ψ := (ψ.hom.hom : L.obj →* M.obj))
    Subtype.val_injective M.property.perfectRing.bijective_frobenius.1 hE
  let K₀ : PerfectFpAlgCat.{w} p R := ⟨of R E, CommAlgCat.isPerfectFpAlgebra_iff.2
    ⟨this, Subtype.ext (by simpa using K.property.natCast_eq_zero)⟩⟩
  have hK₀ : IsField K₀.obj :=
    { exists_pair_ne := ⟨0, 1, zero_ne_one⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {a} ha ↦ by
        have ha : (a : K.obj) ≠ 0 := fun h ↦ ha (Subtype.ext h)
        have hβa : β a ≠ 0 := fun h ↦ ha <|
          injective_hom_hom_of_isField hK φ (by rw [← hβ, h, map_zero, map_zero])
        obtain ⟨c, hc, -⟩ := (hE (a : K.obj)⁻¹ (β a)⁻¹).1 <|
          left_inv_eq_right_inv (a := φ.hom.hom a)
            (by rw [← map_mul, inv_mul_cancel₀ ha, map_one])
            (by rw [← hβ, ← map_mul, mul_inv_cancel₀ hβa, map_one])
        exact ⟨c, Subtype.ext ((congrArg _ hc).trans (mul_inv_cancel₀ ha))⟩ }
  let α : K₀ ⟶ K := ObjectProperty.homMk (ofHom E.val)
  have hα : Function.Injective α.hom.hom := Subtype.val_injective
  have hw : α ≫ φ = ObjectProperty.homMk (ofHom β) ≫ ψ := by
    ext a
    exact (hβ a).symm
  have : Mono α := ConcreteCategory.mono_of_injective _ hα
  have : Mono ψ := ConcreteCategory.mono_of_injective _ hψ
  have H (s : Limits.PullbackCone φ ψ) : ∃ χ : s.pt ⟶ K₀, χ ≫ α = s.fst :=
    exists_comp_eq_of_injective hα fun a ↦
      ⟨⟨s.fst.hom.hom a, s.snd.hom.hom a, congr($(s.condition.symm).hom.hom a)⟩, rfl⟩
  choose χ hχ using H
  exact ⟨K₀, hK₀, α, _, .of_isLimit' ⟨hw⟩ <| Limits.PullbackCone.IsLimit.mk _ χ hχ
    (fun s ↦ by rw [← cancel_mono ψ, Category.assoc, ← hw, reassoc_of% hχ, s.condition])
    fun s m hm _ ↦ by rw [← cancel_mono α, hm, hχ], hE⟩

end PerfectFpAlgCat

/-! ### Principal localizations -/

namespace PerfectFpAlgCat

variable [Fact p.Prime] (A : PerfectFpAlgCat.{u} p R) (a : A.obj)

/-- The principal localization `A[1/a]` of a perfect algebra `A`, as a perfect algebra. -/
abbrev away : PerfectFpAlgCat.{u} p R :=
  ⟨of R (Localization.Away a), A.property.localizationAway a⟩

/-- The localization map from a perfect algebra `A` to `A[1/a]`. -/
noncomputable abbrev toAway : A ⟶ A.away a :=
  ObjectProperty.homMk (principalLocalizationMap A.obj a)

/-- The localization map `A ⟶ A[1/a]` sends `a` to a unit. -/
theorem isUnit_toAway_hom_apply : IsUnit ((A.toAway a).hom a) :=
  isUnit_principalLocalizationMap_apply a

variable {A a}

/-- A map of perfect algebras factors through the localization map `A ⟶ A[1/a]`, necessarily
uniquely, exactly when it sends `a` to a unit. -/
theorem existsUnique_toAway_comp_eq_iff {B : PerfectFpAlgCat.{u} p R} {φ : A ⟶ B} :
    (∃! φ' : A.away a ⟶ B, A.toAway a ≫ φ' = φ) ↔ IsUnit (φ.hom a) := by
  rw [← existsUnique_principalLocalizationMap_comp_eq_iff]
  exact (ObjectProperty.fullyFaithfulι _).homEquiv.existsUnique_congr fun {_} ↦
    (ObjectProperty.ι _).map_injective.eq_iff.symm

end PerfectFpAlgCat

/-! ### Restriction of scalars -/

/-- Restriction of scalars along `f : R →+* S`, from perfect `S`-algebras to perfect `R`-algebras of
characteristic `p`. -/
noncomputable abbrev perfectRestrictScalars {S : Type v} [CommRing S] (f : R →+* S) :
    PerfectFpAlgCat.{w} p S ⥤ PerfectFpAlgCat.{w} p R :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ restrictScalars f) fun A ↦
    (CommAlgCat.isPerfectFpAlgebra_restrictScalarsObj_iff f).2 A.property

section StructureMap

variable {S : PerfectFpAlgCat.{w} p R}

/-- The structure map `S → T` of a perfect algebra `T` over a perfect `R`-algebra `S`, as a map of
perfect `R`-algebras. -/
noncomputable def perfectStructureMap (T : PerfectFpAlgCat.{w} p S.obj) :
    S ⟶ (perfectRestrictScalars (algebraMap R S.obj)).obj T :=
  ObjectProperty.homMk (structureMap T.obj)

/-- The structure map acts as the algebra map. -/
@[simp]
theorem perfectStructureMap_hom_hom_apply (T : PerfectFpAlgCat.{w} p S.obj) (s : S.obj) :
    dsimp% (perfectStructureMap T).hom.hom s = algebraMap S.obj T.obj s :=
  structureMap_hom_apply T.obj s

/-- Structure maps are natural. This is not a `simp` lemma, since `simp` rewrites the map of the
abbreviation `perfectRestrictScalars` first. -/
@[reassoc]
theorem perfectStructureMap_comp_map {T T' : PerfectFpAlgCat.{w} p S.obj} (φ : T ⟶ T') :
    perfectStructureMap T ≫ (perfectRestrictScalars (algebraMap R S.obj)).map φ =
      perfectStructureMap T' :=
  ObjectProperty.hom_ext _ (structureMap_comp_restrictScalarsMap φ.hom)

variable (S) in
/-- A perfect `R`-algebra `S` of characteristic `p`, as a perfect algebra over itself. -/
abbrev PerfectFpAlgCat.self : PerfectFpAlgCat.{w} p S.obj :=
  ⟨of S.obj S.obj, CommAlgCat.isPerfectFpAlgebra_iff.2
    ⟨S.property.perfectRing, S.property.natCast_eq_zero⟩⟩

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
  exact ⟨⟨of S.obj B.obj, CommAlgCat.isPerfectFpAlgebra_iff.2
      ⟨B.property.perfectRing, B.property.natCast_eq_zero⟩⟩,
    ObjectProperty.isoMk _ (isoRestrictScalarsObjOfHom (algebraMap R S.obj) B.obj
      (φ.hom.hom : S.obj →+* B.obj) φ.hom.hom.comp_algebraMap),
    ObjectProperty.hom_ext _ (comp_isoRestrictScalarsObjOfHom_hom φ.hom)⟩

/-- A map of perfect `R`-algebras between perfect `S`-algebras which is compatible with the
structure maps is a map of `S`-algebras. -/
theorem exists_perfectRestrictScalars_map_eq {T T' : PerfectFpAlgCat.{w} p S.obj}
    (ψ : (perfectRestrictScalars (algebraMap R S.obj)).obj T ⟶
      (perfectRestrictScalars (algebraMap R S.obj)).obj T')
    (h : perfectStructureMap T ≫ ψ = perfectStructureMap T') :
    ∃ χ : T ⟶ T', (perfectRestrictScalars (algebraMap R S.obj)).map χ = ψ :=
  ⟨ObjectProperty.homMk (homOfRestrictScalars ψ.hom (congrArg InducedCategory.Hom.hom h)),
    ObjectProperty.hom_ext _ (restrictScalarsMap_homOfRestrictScalars _ _)⟩

/-- Every map `T ⟶ B` of perfect `R`-algebras out of a perfect `S`-algebra `T` is, up to an
isomorphism of `B`, a map of perfect `S`-algebras. -/
theorem exists_iso_perfectRestrictScalars_map_eq {T : PerfectFpAlgCat.{w} p S.obj}
    {B : PerfectFpAlgCat.{w} p R}
    (ψ : (perfectRestrictScalars (algebraMap R S.obj)).obj T ⟶ B) :
    ∃ (T' : PerfectFpAlgCat.{w} p S.obj)
      (e : B ≅ (perfectRestrictScalars (algebraMap R S.obj)).obj T') (χ : T ⟶ T'),
      (perfectRestrictScalars (algebraMap R S.obj)).map χ = ψ ≫ e.hom := by
  obtain ⟨T', e, he⟩ := exists_iso_perfectRestrictScalars_obj (perfectStructureMap T ≫ ψ)
  obtain ⟨χ, hχ⟩ := exists_perfectRestrictScalars_map_eq (ψ ≫ e.hom)
    ((Category.assoc _ _ _).symm.trans he)
  exact ⟨T', e, χ, hχ⟩

end StructureMap

/-! ### Perfection -/

section Perfection

variable [Fact p.Prime]

variable (p) in
/-- The canonical ring map from `A` to the colimit perfection of `A ⧸ p`. -/
private noncomputable def perfectionRingHom (A : CommAlgCat.{w} R) :
    A →+* ColimitPerfection (A ⧸ Ideal.span {(p : A)}) p
      (Ideal.Quotient.natCast_singleton_self p) :=
  (ColimitPerfection.of _ p _).comp (Ideal.Quotient.mk _)

variable (p) in
/-- The perfection of `A`, as a perfect `R`-algebra. -/
private noncomputable def perfectionObj (A : CommAlgCat.{w} R) : PerfectFpAlgCat.{w} p R :=
  letI := ((perfectionRingHom p A).comp (algebraMap R A)).toAlgebra
  ⟨of R (ColimitPerfection (A ⧸ Ideal.span {(p : A)}) p (Ideal.Quotient.natCast_singleton_self p)),
    CommAlgCat.isPerfectFpAlgebra_iff.2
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
      { ColimitPerfection.lift (Ideal.Quotient.natCast_singleton_self p)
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
  Adjunction.leftAdjointOfEquiv (G := (CommAlgCat.isPerfectFpAlgebra.{w} (R := R) p).ι)
    perfectionHomEquiv fun A _ _ g h ↦ (Category.assoc (toPerfectionObj p A) h.hom g.hom).symm

variable (p R) in
/-- Perfection is left adjoint to the inclusion of the perfect `R`-algebras of characteristic `p`
into all `R`-algebras. -/
noncomputable def perfectionAdjunction :
    perfection.{w} p R ⊣ (CommAlgCat.isPerfectFpAlgebra.{w} (R := R) p).ι :=
  Adjunction.adjunctionOfEquivLeft (G := (CommAlgCat.isPerfectFpAlgebra.{w} (R := R) p).ι)
    perfectionHomEquiv _

/-- The perfect `R`-algebras of characteristic `p` form a reflective subcategory of the
`R`-algebras, with reflector the perfection. -/
noncomputable instance : Reflective (CommAlgCat.isPerfectFpAlgebra.{w} (R := R) p).ι where
  L := perfection p R
  adj := perfectionAdjunction p R

variable (p) in
/-- The ring underlying the perfection of an `R`-algebra `A` is the colimit perfection of
`A ⧸ p`. -/
noncomputable def perfectionRingEquiv (A : CommAlgCat.{w} R) :
    ((perfection p R).obj A).obj ≃+* ColimitPerfection (A ⧸ Ideal.span {(p : A)}) p
      (Ideal.Quotient.natCast_singleton_self p) :=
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
      (G := (CommAlgCat.isPerfectFpAlgebra.{w} (R := R) p).ι) perfectionHomEquiv _ A).trans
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

/-- The perfection of `A` is a domain if `p` generates a prime ideal of `A`, for instance if `A` is
a domain in which `p = 0`. -/
theorem isDomain_perfection_obj {A : CommAlgCat.{w} R} (hA : (Ideal.span {(p : A)}).IsPrime) :
    IsDomain ((perfection p R).obj A).obj := by
  have h := Ideal.Quotient.natCast_singleton_self (R := A) p
  have : IsReduced (ColimitPerfection (A ⧸ Ideal.span {(p : A)}) p h) :=
    isReduced_of_perfectRing _ p
  have := IsPRadical.isDomain (ColimitPerfection.of _ p h) p
  exact (perfectionRingEquiv p A).toMulEquiv.isDomain _

/-- The spectrum of the perfection of `A` is homeomorphic to the closed subset `p = 0` of the
spectrum of `A`. -/
noncomputable def _root_.CommAlgCat.primeSpectrumPerfectionObjHomeomorph (A : CommAlgCat.{w} R) :
    PrimeSpectrum ((perfection p R).obj A).obj ≃ₜ PrimeSpectrum.zeroLocus {(p : A)} :=
  have hq : Function.Surjective (Ideal.Quotient.mk (Ideal.span {(p : A)})) :=
    Ideal.Quotient.mk_surjective
  have h0 := Ideal.Quotient.natCast_singleton_self (R := A) p
  have hr : Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {(p : A)}))) =
      PrimeSpectrum.zeroLocus {(p : A)} := by
    rw [range_comap_of_surjective _ _ hq, Ideal.mk_ker, PrimeSpectrum.zeroLocus_span]
  (PrimeSpectrum.homeomorphOfRingEquiv (perfectionRingEquiv p A)).trans <|
    (IsPRadical.isHomeomorph_comap (ColimitPerfection.of _ p h0) p).homeomorph.trans <|
      (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ hq).isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr hr)

/-- The homeomorphism `CommAlgCat.primeSpectrumPerfectionObjHomeomorph` sends a prime ideal of the perfection
of `A` to its preimage under the canonical map from `A`. -/
@[simp]
theorem _root_.CommAlgCat.mem_primeSpectrumPerfectionObjHomeomorph_apply {A : CommAlgCat.{w} R}
    {q : PrimeSpectrum ((perfection p R).obj A).obj} {a : A} :
    a ∈ (primeSpectrumPerfectionObjHomeomorph A q).val.asIdeal ↔
      dsimp% ((perfectionAdjunction p R).unit.app A).hom a ∈ q.asIdeal :=
  -- Every factor of the homeomorphism is defined as the preimage under a ring map.
  iff_of_eq (congrArg (· ∈ q.asIdeal) (perfectionRingEquiv_symm_of_mk A a))

/-- The spectrum of the perfection of `A` is connected exactly when the closed subset `p = 0` of the
spectrum of `A` is connected. -/
theorem connectedSpace_primeSpectrum_perfection_obj_iff {A : CommAlgCat.{w} R} :
    ConnectedSpace (PrimeSpectrum ((perfection p R).obj A).obj) ↔
      _root_.IsConnected (PrimeSpectrum.zeroLocus {(p : A)}) :=
  (primeSpectrumPerfectionObjHomeomorph A).connectedSpace_iff.trans
    isConnected_iff_connectedSpace.symm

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
