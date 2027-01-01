/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.FieldTheory.IntermediateField.Isomorphic
public import TauCeti.NumberTheory.ArithmeticStatistics.ArithmeticFamily.Basic
public import TauCeti.NumberTheory.NumberField.ExtensionClass
import TauCeti.Data.Set.Card

/-!
# Number fields ordered by discriminant

Fix a field `A` of characteristic zero; for counting, `A` is an algebraic closure of `ℚ`. The
*embedded number fields* of `A` are the intermediate fields `ℚ ⊆ K ⊆ A` that are
finite-dimensional over `ℚ`. Ordered by the absolute value `|Disc(K)|` of the discriminant they
form an arithmetic family, which is Northcott by Hermite's theorem
(`NumberField.finite_of_discr_bdd`). Number fields up to `ℚ`-isomorphism are the finite extension
classes `TauCeti.FiniteExtensionClass ℚ`, and ordered by `|Disc(K)|` they form the family of number
fields up to isomorphism; an embedded field maps to its class. This is the carrier of the
discriminant-ordered field counts of Davenport–Heilbronn and Bhargava–Shankar–Tsimerman, which
count cubic fields *up to isomorphism*.

A class carries its degree `n = [K : ℚ]` (`TauCeti.FiniteExtensionClass.finrank`) and its
automorphism weight `n / #Aut(K/ℚ)` (`TauCeti.FiniteExtensionClass.autWeight`), a natural number
because `#Aut(K/ℚ)` divides `n`. When `A` is separably closed (equivalently, as `A` has
characteristic zero, algebraically closed), a class has exactly as many embedded representatives as
its weight: the `n` embeddings `K → A` fall into images, each the image of exactly `#Aut(K/ℚ)`
embeddings (`IntermediateField.ncard_isomorphic_mul_natCard_algEquiv_of_isSepClosed`). Summing over
a set of classes, the number of embedded fields in that set below a discriminant cutoff is the
weighted number of classes. A non-Galois cubic field thus has three conjugate embedded copies in an
algebraic closure of `ℚ` but is a single class, so counting embedded fields is not counting number
fields.

## Main definitions

* `TauCeti.NumberFieldFamily.Embedded`: the finite-dimensional intermediate fields of `A / ℚ`.
* `TauCeti.NumberFieldFamily.embeddedFamily`: the embedded fields ordered by `|Disc|`.
* `TauCeti.NumberFieldFamily.Embedded.toFiniteExtensionClass`: the `ℚ`-isomorphism class of an
  embedded field.
* `TauCeti.NumberFieldFamily.isoFamily`: the isomorphism classes of number fields ordered by
  `|Disc|`.
* `TauCeti.NumberFieldFamily.ofDegree`: the embedded fields of degree `n`.

## Main results

* `TauCeti.NumberFieldFamily.natCard_fiber_toFiniteExtensionClass`: over a separably closed `A`,
  the class of `K` has exactly `w(K)` embedded representatives.
* `TauCeti.NumberFieldFamily.Embedded.toFiniteExtensionClass_surjective`: over a separably closed
  `A`, every class has an embedded representative.
* `TauCeti.NumberFieldFamily.ncard_toFiniteExtensionClass_preimage`: over a separably closed `A`,
  the embedded fields whose class lies in a set `S` number `∑_{c ∈ S} w(c)`.
* `TauCeti.NumberFieldFamily.count_toFiniteExtensionClass_preimage` and
  `TauCeti.NumberFieldFamily.count_ofDegree`: the embedded fields in a set of classes, up to a
  discriminant cutoff, number the sum of the weights of those classes; in particular for the
  fields of degree `n`.

## References

* M. Bhargava, A. Shankar, J. Tsimerman, *On the Davenport–Heilbronn theorems and second order
  terms*, Invent. Math. 193 (2013), Theorems 1 and 3.
-/

public section

namespace TauCeti

namespace NumberFieldFamily

open Module NumberField

variable (A : Type*) [Field A] [CharZero A]

/-- **Embedded number fields** of `A`: the intermediate fields `ℚ ⊆ K ⊆ A` that are
finite-dimensional over `ℚ`. This is the carrier of Mathlib's Hermite theorem
`NumberField.finite_of_discr_bdd`. -/
abbrev Embedded : Type _ :=
  {K : IntermediateField ℚ A // FiniteDimensional ℚ K}

variable {A}

/-- An embedded number field is a number field. -/
instance Embedded.instNumberField (K : Embedded A) : NumberField K.val :=
  @NumberField.mk _ _ inferInstance K.property

/-- The bottom intermediate field `ℚ` as an embedded number field. -/
instance Embedded.instBot : Bot (Embedded A) :=
  ⟨⟨⊥, inferInstance⟩⟩

/-- The bottom embedded number field is the bottom intermediate field. -/
@[simp]
theorem Embedded.val_bot : (⊥ : Embedded A).val = ⊥ := (rfl)

/-- An embedded number field has degree one exactly when it is the bottom field `ℚ`. -/
theorem Embedded.finrank_eq_one_iff {K : Embedded A} : finrank ℚ K.val = 1 ↔ K = ⊥ := by
  rw [IntermediateField.finrank_eq_one_iff, ← Subtype.val_inj, Embedded.val_bot]

variable (A) in
/-- **Number fields embedded in `A`, ordered by discriminant.** The height of an embedded field
`K` is `|Disc(K)|`; finiteness of the height sublevels is Hermite's theorem. -/
noncomputable def embeddedFamily : ArithmeticFamily (Embedded A) where
  height K := |(discr K.val : ℝ)|
  northcott := ⟨fun X ↦ (finite_of_discr_bdd A ⌊X⌋₊).subset fun K hK ↦
    -- the integer `|Disc(K)|` is at most `X`, hence at most `⌊X⌋₊`
    (Int.le_floor.mpr (by rwa [Int.cast_abs])).trans (Int.floor_toNat X ▸ Int.self_le_toNat _)⟩

/-- The height of an embedded field is the absolute value of its discriminant. -/
@[simp]
theorem height_embeddedFamily (K : Embedded A) :
    (embeddedFamily A).height K = |(discr K.val : ℝ)| := (rfl)

/-- The bottom field `ℚ` has discriminant `1`, so height `1`. -/
theorem height_embeddedFamily_bot : (embeddedFamily A).height ⊥ = 1 := by
  rw [height_embeddedFamily, discr_eq_discr_of_algEquiv (K := (⊥ : Embedded A).val)
    (IntermediateField.botEquiv ℚ A), discr_rat]
  simp

/-- Every embedded field has height at least `1`. -/
theorem one_le_height_embeddedFamily (K : Embedded A) : 1 ≤ (embeddedFamily A).height K := by
  rw [height_embeddedFamily, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero K.val)

/-- The `ℚ`-isomorphism class of an embedded number field, as a finite extension class of `ℚ`. -/
noncomputable def Embedded.toFiniteExtensionClass (K : Embedded A) : FiniteExtensionClass ℚ :=
  haveI := K.property
  FiniteExtensionClass.mk ℚ K.val

/-- The class of an embedded field is the class `FiniteExtensionClass.mk ℚ K` of the field. -/
theorem Embedded.toFiniteExtensionClass_eq_mk (K : Embedded A) :
    K.toFiniteExtensionClass = FiniteExtensionClass.mk ℚ K.val := (rfl)

/-- Two embedded fields have the same class exactly when they are `ℚ`-isomorphic. -/
@[simp]
theorem Embedded.toFiniteExtensionClass_eq_iff {K L : Embedded A} :
    K.toFiniteExtensionClass = L.toFiniteExtensionClass ↔ Nonempty (K.val ≃ₐ[ℚ] L.val) :=
  haveI := K.property
  haveI := L.property
  FiniteExtensionClass.mk_eq_mk_iff K.val L.val

/-- The class of an embedded field has the degree of the field. -/
@[simp]
theorem Embedded.finrank_toFiniteExtensionClass (K : Embedded A) :
    K.toFiniteExtensionClass.finrank = finrank ℚ K.val :=
  haveI := K.property
  FiniteExtensionClass.finrank_mk K.val

/-- The class of an embedded field has the field's signed discriminant. -/
@[simp]
theorem Embedded.discr_toFiniteExtensionClass (K : Embedded A) :
    K.toFiniteExtensionClass.discr = discr K.val := by
  rw [toFiniteExtensionClass_eq_mk, FiniteExtensionClass.discr_mk]

/-- The class of an embedded field has the field's number of complex places. -/
@[simp]
theorem Embedded.nrComplexPlaces_toFiniteExtensionClass (K : Embedded A) :
    K.toFiniteExtensionClass.nrComplexPlaces = InfinitePlace.nrComplexPlaces K.val := by
  rw [toFiniteExtensionClass_eq_mk, FiniteExtensionClass.nrComplexPlaces_mk]

/-- The class of an embedded field has the automorphism count of the field. -/
@[simp]
theorem Embedded.natCardAut_toFiniteExtensionClass (K : Embedded A) :
    K.toFiniteExtensionClass.natCardAut = Nat.card (K.val ≃ₐ[ℚ] K.val) := by
  rw [toFiniteExtensionClass_eq_mk, FiniteExtensionClass.natCardAut_mk]

/-- The class of an embedded field has weight `[K : ℚ] / #Aut(K/ℚ)`. -/
@[simp]
theorem Embedded.autWeight_toFiniteExtensionClass (K : Embedded A) :
    K.toFiniteExtensionClass.autWeight = finrank ℚ K.val / Nat.card (K.val ≃ₐ[ℚ] K.val) := by
  rw [toFiniteExtensionClass_eq_mk, FiniteExtensionClass.autWeight_mk]

/-- **Number fields up to isomorphism, ordered by discriminant.** The carrier is the type
`TauCeti.FiniteExtensionClass ℚ` of `ℚ`-isomorphism classes of finite extensions of `ℚ`, that is
of number fields, with height `|Disc(K)|`. Each class of height at most `X` is represented by an
embedded field of `AlgebraicClosure ℚ` of height at most `X`, so the family is Northcott. -/
noncomputable def isoFamily : ArithmeticFamily (FiniteExtensionClass ℚ) where
  height c := |(c.discr : ℝ)|
  northcott := ⟨fun X ↦
    (((embeddedFamily (AlgebraicClosure ℚ)).finite_height_le X).image
      Embedded.toFiniteExtensionClass).subset fun c hc ↦ by
        induction c using FiniteExtensionClass.induction_on_intermediateField with
        | h M =>
          have := NumberField.of_module_finite ℚ M
          rw [Set.mem_ofPred_eq, FiniteExtensionClass.discr_mk] at hc
          exact ⟨⟨M, inferInstance⟩, hc, rfl⟩⟩

/-- The class height forgets just the sign of the discriminant. -/
@[simp]
theorem height_isoFamily (c : FiniteExtensionClass ℚ) :
    isoFamily.height c = |(c.discr : ℝ)| := (rfl)

/-- The height of the class of a number field `L` is `|Disc(L)|`. -/
theorem height_isoFamily_mk (L : Type*) [Field L] [NumberField L] :
    isoFamily.height (FiniteExtensionClass.mk ℚ L) = |(discr L : ℝ)| := by
  rw [height_isoFamily, FiniteExtensionClass.discr_mk]

/-- The height of the class of an embedded field is the height of the field. -/
theorem height_isoFamily_toFiniteExtensionClass (K : Embedded A) :
    isoFamily.height K.toFiniteExtensionClass = (embeddedFamily A).height K :=
  height_isoFamily_mk K.val

/-- Each class has finitely many embedded representatives, since they share its height. -/
instance tendstoCofinite_toFiniteExtensionClass :
    Filter.TendstoCofinite (Embedded.toFiniteExtensionClass (A := A)) :=
  ⟨Filter.Tendsto.cofinite_of_finite_preimage_singleton fun c ↦
    ((embeddedFamily A).finite_height_le (isoFamily.height c)).subset fun K hK ↦ by
      obtain rfl : K.toFiniteExtensionClass = c := hK
      exact (height_isoFamily_toFiniteExtensionClass K).ge⟩

/-- The embedded family is the pullback of the isomorphism-class family along the class map, so
counting embedded fields is counting classes with the number of their representatives. -/
theorem comap_toFiniteExtensionClass_isoFamily :
    isoFamily.comap Embedded.toFiniteExtensionClass = embeddedFamily A :=
  ArithmeticFamily.ext <| funext fun K ↦ by
    rw [ArithmeticFamily.height_comap, height_isoFamily_toFiniteExtensionClass]

variable (A) in
/-- **The embedded number fields of degree `n`**, as a subfamily of `embeddedFamily`. -/
def ofDegree (n : ℕ) : Set (Embedded A) :=
  {K | finrank ℚ K.val = n}

/-- An embedded field lies in `ofDegree n` exactly when `[K : ℚ] = n`. -/
@[simp]
theorem mem_ofDegree {n : ℕ} {K : Embedded A} : K ∈ ofDegree A n ↔ finrank ℚ K.val = n :=
  Iff.rfl

/-- The only embedded field of degree one is `ℚ`. -/
theorem ofDegree_one : ofDegree A 1 = {⊥} := by
  ext K
  rw [mem_ofDegree, Embedded.finrank_eq_one_iff, Set.mem_singleton_iff]

/-- Up to any cutoff `X ≥ 1` there is exactly one embedded field of degree one, namely `ℚ`. -/
theorem count_ofDegree_one {X : ℝ} (hX : 1 ≤ X) :
    (embeddedFamily A).count (ofDegree A 1) X = 1 := by
  rw [ArithmeticFamily.count_eq_ncard, ofDegree_one, Set.ncard_eq_one]
  refine ⟨⊥, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨rfl, ?_⟩, fun K hK ↦ hK.1⟩⟩
  rwa [height_embeddedFamily_bot]

/-- The embedded fields of degree `n` are the representatives of the classes of degree `n`. -/
theorem toFiniteExtensionClass_preimage_setOf_finrank_eq (n : ℕ) :
    Embedded.toFiniteExtensionClass ⁻¹' {c | c.finrank = n} = ofDegree A n := by
  ext K
  rw [Set.mem_preimage, Set.mem_ofPred_eq, Embedded.finrank_toFiniteExtensionClass, mem_ofDegree]

/-- **Embedded representatives of a class.** Over a separably closed field `A`, such as an
algebraic closure of `ℚ`, the class of a number field `K` has exactly
`w(K) = [K : ℚ] / #Aut(K/ℚ)` embedded representatives. -/
theorem natCard_fiber_toFiniteExtensionClass [IsSepClosed A] (c : FiniteExtensionClass ℚ) :
    Nat.card {K : Embedded A // K.toFiniteExtensionClass = c} = c.autWeight := by
  induction c using FiniteExtensionClass.induction_on with
  | h L =>
    -- the representatives of the class of `L` are the intermediate fields isomorphic to `L`,
    -- which are automatically finite-dimensional
    let e : {K : Embedded A // K.toFiniteExtensionClass = FiniteExtensionClass.mk ℚ L} ≃
        {M : IntermediateField ℚ A // Nonempty (L ≃ₐ[ℚ] M)} :=
      (Equiv.subtypeEquivRight fun K ↦ by
        have := K.property
        exact (FiniteExtensionClass.mk_eq_mk_iff K.val L).trans
          ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩).trans
        (Equiv.subtypeSubtypeEquivSubtype fun ⟨e⟩ ↦ e.toLinearEquiv.finiteDimensional)
    have h := IntermediateField.ncard_isomorphic_mul_natCard_algEquiv_of_isSepClosed ℚ L A
    rw [← FiniteExtensionClass.finrank_mk (K := ℚ) L,
      ← FiniteExtensionClass.autWeight_mul_natCardAut,
      FiniteExtensionClass.natCardAut_mk, ← Nat.card_coe_set_eq] at h
    rw [Nat.card_congr e]
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h

/-- Over a separably closed field `A`, every class of number fields has an embedded
representative in `A`, since it has `w(K) > 0` of them. -/
theorem Embedded.toFiniteExtensionClass_surjective [IsSepClosed A] :
    Function.Surjective (Embedded.toFiniteExtensionClass (A := A)) := fun c ↦ by
  have : 0 < Nat.card {K : Embedded A // K.toFiniteExtensionClass = c} := by
    rw [natCard_fiber_toFiniteExtensionClass]
    exact c.autWeight_pos
  obtain ⟨⟨K, hK⟩⟩ := (Nat.card_pos_iff.mp this).1
  exact ⟨K, hK⟩

/-- **Embedded and isomorphism-class counts of number fields.** Over a separably closed field
`A`, the embedded number fields whose class lies in a set `S`, with `|Disc(K)| ≤ X`, number
the sum of the weights `w(K) = [K : ℚ] / #Aut(K/ℚ)` of the classes in `S` with `|Disc(K)| ≤ X`. -/
theorem count_toFiniteExtensionClass_preimage [IsSepClosed A] (S : Set (FiniteExtensionClass ℚ))
    (X : ℝ) :
    (embeddedFamily A).count (Embedded.toFiniteExtensionClass ⁻¹' S) X =
      isoFamily.weightedCount (S.indicator FiniteExtensionClass.autWeight) X := by
  rw [← comap_toFiniteExtensionClass_isoFamily, ArithmeticFamily.count_comap]
  simp_rw [natCard_fiber_toFiniteExtensionClass]

/-- **Embedded and isomorphism-class counts in degree `n`.** Over a separably closed field
`A`, `#{K ⊆ A : [K : ℚ] = n, |Disc(K)| ≤ X} = ∑ w(K)`, the sum over the classes of number fields
of degree `n` with `|Disc(K)| ≤ X`. -/
theorem count_ofDegree [IsSepClosed A] (n : ℕ) (X : ℝ) :
    (embeddedFamily A).count (ofDegree A n) X =
      isoFamily.weightedCount
        ({c | c.finrank = n}.indicator FiniteExtensionClass.autWeight) X := by
  rw [← toFiniteExtensionClass_preimage_setOf_finrank_eq]
  exact count_toFiniteExtensionClass_preimage _ X

/-- **Embedded representatives of a set of classes.** Over a separably closed field `A`, the
embedded number fields whose class lies in a set `S` number `∑_{c ∈ S} w(c)`, where
`w(K) = [K : ℚ] / #Aut(K/ℚ)`. (For infinite `S` both sides are the junk value `0`.) -/
theorem ncard_toFiniteExtensionClass_preimage [IsSepClosed A] (S : Set (FiniteExtensionClass ℚ)) :
    (Embedded.toFiniteExtensionClass ⁻¹' S : Set (Embedded A)).ncard =
      ∑ᶠ c ∈ S, c.autWeight := by
  by_cases hS : S.Finite
  · rw [Set.ncard_preimage_eq_sum_ncard_preimage_singleton _ hS
      fun c _ ↦ Filter.TendstoCofinite.finite_preimage_singleton _ c,
      finsum_mem_eq_finite_toFinset_sum _ hS]
    exact Finset.sum_congr rfl fun c _ ↦ by
      rw [← natCard_fiber_toFiniteExtensionClass (A := A) c, ← Set.ncard_ofPred]
      exact congrArg Set.ncard <| Set.ext fun K ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  · -- every class has an embedded representative, so an infinite `S` has an infinite preimage
    have hsurj : S ⊆ Set.range (Embedded.toFiniteExtensionClass (A := A)) := by
      rw [Embedded.toFiniteExtensionClass_surjective.range_eq]
      exact Set.subset_univ S
    rw [(Set.Infinite.preimage hS hsurj).ncard, finsum_mem_eq_zero_of_infinite]
    rwa [Set.inter_eq_left.mpr fun c _ ↦ Function.mem_support.mpr c.autWeight_pos.ne']

end NumberFieldFamily

end TauCeti
