/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.FieldTheory.Galois.FixedField
public import TauCeti.FieldTheory.IntermediateField.Isomorphic
public import TauCeti.NumberTheory.ArithmeticStatistics.ArithmeticFamily.Basic

/-!
# Number fields ordered by discriminant

Fix a field `A` of characteristic zero; for counting, `A` is an algebraic closure of `ℚ`. The
*embedded number fields* of `A` are the intermediate fields `ℚ ⊆ K ⊆ A` that are
finite-dimensional over `ℚ`. Ordered by the absolute value `|Disc(K)|` of the discriminant they
form an arithmetic family, which is Northcott by Hermite's theorem
(`NumberField.finite_of_discr_bdd`). Isomorphism over `ℚ` is an equivalence relation on embedded
fields, and its classes, again ordered by `|Disc(K)|`, form the family of number fields up to
isomorphism. This is the carrier of the discriminant-ordered field counts of Davenport–Heilbronn
and Bhargava–Shankar–Tsimerman, which count cubic fields *up to isomorphism*.

A class carries its degree `n = [K : ℚ]` and its automorphism weight `n / #Aut(K/ℚ)`, a natural
number because `#Aut(K/ℚ)` divides `n` (`TauCeti.natCard_algEquiv_dvd_finrank`). When `A` is
separably closed (equivalently, as `A` has characteristic zero, algebraically closed), a class has
exactly as many embedded representatives as its weight: the `n` embeddings `K → A` fall into
images, each the image of exactly `#Aut(K/ℚ)` embeddings
(`IntermediateField.ncard_isomorphic_mul_natCard_algEquiv_of_isSepClosed`). Summing over a set of
classes, the number of embedded fields in that set below a discriminant cutoff is the weighted
number of classes. A non-Galois cubic field thus has three conjugate embedded copies in an
algebraic closure of `ℚ` but is a single class, so counting embedded fields is not counting number
fields.

## Main definitions

* `TauCeti.NumberFieldFamily.Embedded`: the finite-dimensional intermediate fields of `A / ℚ`.
* `TauCeti.NumberFieldFamily.embeddedFamily`: the embedded fields ordered by `|Disc|`.
* `TauCeti.NumberFieldFamily.isoSetoid`: `ℚ`-isomorphism of embedded fields.
* `TauCeti.NumberFieldFamily.isoFamily`: the isomorphism classes ordered by `|Disc|`.
* `TauCeti.NumberFieldFamily.degree`: the embedded fields of degree `n`.
* `TauCeti.NumberFieldFamily.isoDegree`: the degree of an isomorphism class.
* `TauCeti.NumberFieldFamily.autWeight`: the weight `[K : ℚ] / #Aut(K/ℚ)` of a class.

## Main results

* `TauCeti.NumberFieldFamily.autWeight_mk_mul_natCard_algEquiv`: `w(K) · #Aut(K/ℚ) = [K : ℚ]`.
* `TauCeti.NumberFieldFamily.natCard_fiber_mk`: over a separably closed `A`, the class of
  `K` has exactly `w(K)` embedded representatives.
* `TauCeti.NumberFieldFamily.count_mk_preimage` and `TauCeti.NumberFieldFamily.count_degree`: the
  embedded fields in a set of classes, up to a discriminant cutoff, number the sum of the weights
  of those classes; in particular for the fields of degree `n`.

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

variable (A) in
/-- **`ℚ`-isomorphism of embedded number fields.** Two embedded fields are related when they are
isomorphic as `ℚ`-algebras, whether or not they are equal as subfields of `A`. This is
`IntermediateField.algEquivSetoid` restricted to the finite-dimensional intermediate fields. -/
def isoSetoid : Setoid (Embedded A) :=
  (IntermediateField.algEquivSetoid ℚ A).comap Subtype.val

/-- Two embedded fields are related by `isoSetoid` exactly when they are `ℚ`-isomorphic. -/
@[simp]
theorem isoSetoid_r_iff {K L : Embedded A} :
    (isoSetoid A).r K L ↔ Nonempty (K.val ≃ₐ[ℚ] L.val) := by
  rw [isoSetoid, Setoid.comap_rel, IntermediateField.algEquivSetoid_apply]

/-- Two embedded fields have the same class exactly when they are `ℚ`-isomorphic. -/
theorem mk_eq_mk_iff {K L : Embedded A} :
    Quotient.mk (isoSetoid A) K = Quotient.mk (isoSetoid A) L ↔ Nonempty (K.val ≃ₐ[ℚ] L.val) :=
  Quotient.eq.trans isoSetoid_r_iff

/-- Isomorphic embedded fields have the same height. -/
theorem height_embeddedFamily_eq_of_rel {K L : Embedded A} (h : (isoSetoid A).r K L) :
    (embeddedFamily A).height K = (embeddedFamily A).height L := by
  obtain ⟨e⟩ := isoSetoid_r_iff.mp h
  rw [height_embeddedFamily, height_embeddedFamily, discr_eq_discr_of_algEquiv _ e]

variable (A) in
/-- **Number fields up to isomorphism, ordered by discriminant.** The carrier is the set of
`ℚ`-isomorphism classes of embedded number fields of `A`, with height `|Disc(K)|`. When `A` is
algebraically closed every number field has a class, so this counts number fields up to
isomorphism. -/
noncomputable def isoFamily : ArithmeticFamily (Quotient (isoSetoid A)) :=
  ArithmeticFamily.ofQuotient (isoSetoid A) (embeddedFamily A).height
    (fun _ _ ↦ height_embeddedFamily_eq_of_rel)
    ⟨fun X ↦ (((embeddedFamily A).finite_height_le X).image (Quotient.mk _)).subset
      fun c hc ↦ by
        induction c using Quotient.inductionOn with
        | h K => exact ⟨K, hc, rfl⟩⟩

/-- The height of a class is the height of any of its representatives. -/
@[simp]
theorem height_isoFamily_mk (K : Embedded A) :
    (isoFamily A).height (Quotient.mk _ K) = (embeddedFamily A).height K :=
  ArithmeticFamily.height_ofQuotient_mk _ _ _ _ K

/-- Each class has finitely many embedded representatives, since they share its height. -/
instance tendstoCofinite_mk : Filter.TendstoCofinite (Quotient.mk (isoSetoid A)) := by
  refine ⟨Filter.Tendsto.cofinite_of_finite_preimage_singleton fun c ↦ ?_⟩
  induction c using Quotient.inductionOn with
  | h K =>
    refine ((embeddedFamily A).finite_height_le ((embeddedFamily A).height K)).subset
      fun L (hL : Quotient.mk _ L = Quotient.mk _ K) ↦ ?_
    exact (height_embeddedFamily_eq_of_rel (Quotient.exact hL)).le

/-- The embedded family is the pullback of the isomorphism-class family along the class map, so
counting embedded fields is counting classes with the number of their representatives. -/
theorem comap_mk_isoFamily : (isoFamily A).comap (Quotient.mk _) = embeddedFamily A :=
  ArithmeticFamily.ext <| funext fun K ↦ by
    rw [ArithmeticFamily.height_comap, height_isoFamily_mk]

variable (A) in
/-- **The embedded number fields of degree `n`**, as a subfamily of `embeddedFamily`. -/
def degree (n : ℕ) : Set (Embedded A) :=
  {K | finrank ℚ K.val = n}

/-- An embedded field lies in `degree n` exactly when `[K : ℚ] = n`. -/
@[simp]
theorem mem_degree {n : ℕ} {K : Embedded A} : K ∈ degree A n ↔ finrank ℚ K.val = n := Iff.rfl

/-- The only embedded field of degree one is `ℚ`. -/
theorem degree_one : degree A 1 = {⊥} := by
  ext K
  rw [mem_degree, Embedded.finrank_eq_one_iff, Set.mem_singleton_iff]

/-- Up to any cutoff `X ≥ 1` there is exactly one embedded field of degree one, namely `ℚ`. -/
theorem count_degree_one {X : ℝ} (hX : 1 ≤ X) : (embeddedFamily A).count (degree A 1) X = 1 := by
  rw [ArithmeticFamily.count_eq_ncard, degree_one, Set.ncard_eq_one]
  refine ⟨⊥, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨rfl, ?_⟩, fun K hK ↦ hK.1⟩⟩
  rwa [height_embeddedFamily_bot]

/-- The degree of an isomorphism class of number fields. -/
noncomputable def isoDegree : Quotient (isoSetoid A) → ℕ :=
  Quotient.lift (fun K ↦ finrank ℚ K.val) fun _ _ h ↦
    (isoSetoid_r_iff.mp h).some.toLinearEquiv.finrank_eq

/-- The degree of a class is the degree of any of its representatives. -/
@[simp]
theorem isoDegree_mk (K : Embedded A) : isoDegree (Quotient.mk _ K) = finrank ℚ K.val := (rfl)

/-- The embedded fields of degree `n` are the representatives of the classes of degree `n`. -/
theorem mk_preimage_isoDegree_eq (n : ℕ) :
    Quotient.mk (isoSetoid A) ⁻¹' {c | isoDegree c = n} = degree A n := (rfl)

/-- **The automorphism weight** `w(K) = [K : ℚ] / #Aut(K/ℚ)` of an isomorphism class. The
division is exact (`autWeight_mk_mul_natCard_algEquiv`). -/
noncomputable def autWeight : Quotient (isoSetoid A) → ℕ :=
  Quotient.lift (fun K ↦ finrank ℚ K.val / Nat.card (K.val ≃ₐ[ℚ] K.val)) fun _ _ h ↦ by
    obtain ⟨e⟩ := isoSetoid_r_iff.mp h
    rw [e.toLinearEquiv.finrank_eq, Nat.card_congr (AlgEquiv.autCongr e).toEquiv]

/-- The weight of a class is computed from any of its representatives. -/
theorem autWeight_mk (K : Embedded A) :
    autWeight (Quotient.mk _ K) = finrank ℚ K.val / Nat.card (K.val ≃ₐ[ℚ] K.val) := (rfl)

/-- The weight times the number of automorphisms is the degree: `w(K) · #Aut(K/ℚ) = [K : ℚ]`. -/
theorem autWeight_mk_mul_natCard_algEquiv (K : Embedded A) :
    autWeight (Quotient.mk _ K) * Nat.card (K.val ≃ₐ[ℚ] K.val) = finrank ℚ K.val :=
  Nat.div_mul_cancel (natCard_algEquiv_dvd_finrank ℚ K.val)

/-- Every class has positive weight. -/
theorem autWeight_pos (c : Quotient (isoSetoid A)) : 0 < autWeight c := by
  induction c using Quotient.inductionOn with
  | h K =>
    refine Nat.pos_of_ne_zero fun h ↦ (finrank_pos (R := ℚ) (M := K.val)).ne' ?_
    rw [← autWeight_mk_mul_natCard_algEquiv, h, zero_mul]

/-- A class has weight `[K : ℚ]` exactly when `K` has no nontrivial automorphism. A cubic field
with trivial automorphism group therefore has weight `3`, not `1`. -/
theorem autWeight_mk_eq_finrank_iff (K : Embedded A) :
    autWeight (Quotient.mk _ K) = finrank ℚ K.val ↔ Nat.card (K.val ≃ₐ[ℚ] K.val) = 1 := by
  conv_lhs => rw [← autWeight_mk_mul_natCard_algEquiv K]
  have := autWeight_pos (Quotient.mk _ K)
  constructor
  · intro h
    exact (Nat.mul_eq_left this.ne').mp h.symm
  · intro h
    rw [h, mul_one]

/-- A Galois number field has weight `1`. -/
theorem autWeight_mk_of_isGalois (K : Embedded A) [IsGalois ℚ K.val] :
    autWeight (Quotient.mk _ K) = 1 := by
  rw [autWeight_mk, IsGalois.card_aut_eq_finrank, Nat.div_self finrank_pos]

/-- A quadratic number field is Galois, so it has weight `1`. -/
theorem autWeight_mk_of_finrank_eq_two (K : Embedded A) (h : finrank ℚ K.val = 2) :
    autWeight (Quotient.mk _ K) = 1 :=
  have : Algebra.IsQuadraticExtension ℚ K.val := ⟨h⟩
  autWeight_mk_of_isGalois K

/-- **Embedded representatives of a class.** Over a separably closed field `A`, such as an
algebraic closure of `ℚ`, the class of a number field `K` has exactly
`w(K) = [K : ℚ] / #Aut(K/ℚ)` embedded representatives. -/
theorem natCard_fiber_mk [IsSepClosed A] (c : Quotient (isoSetoid A)) :
    Nat.card {L : Embedded A // Quotient.mk _ L = c} = autWeight c := by
  induction c using Quotient.inductionOn with
  | h K =>
    -- the representatives of the class of `K` are the intermediate fields isomorphic to `K`,
    -- which are automatically finite-dimensional
    let e : {L : Embedded A // Quotient.mk _ L = Quotient.mk _ K} ≃
        {M : IntermediateField ℚ A // Nonempty (K.val ≃ₐ[ℚ] M)} :=
      (Equiv.subtypeEquivRight fun L ↦ mk_eq_mk_iff.trans
        ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩).trans
        (Equiv.subtypeSubtypeEquivSubtype fun ⟨e⟩ ↦ e.toLinearEquiv.finiteDimensional)
    have h := IntermediateField.ncard_isomorphic_mul_natCard_algEquiv_of_isSepClosed ℚ K.val A
    rw [← autWeight_mk_mul_natCard_algEquiv K, ← Nat.card_coe_set_eq] at h
    rw [Nat.card_congr e]
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h

/-- **Embedded and isomorphism-class counts of number fields.** Over a separably closed field
`A`, the embedded number fields whose class lies in a set `S`, with `|Disc(K)| ≤ X`, number
the sum of the weights `w(K) = [K : ℚ] / #Aut(K/ℚ)` of the classes in `S` with `|Disc(K)| ≤ X`. -/
theorem count_mk_preimage [IsSepClosed A] (S : Set (Quotient (isoSetoid A))) (X : ℝ) :
    (embeddedFamily A).count (Quotient.mk _ ⁻¹' S) X =
      (isoFamily A).weightedCount (S.indicator autWeight) X := by
  rw [← comap_mk_isoFamily, ArithmeticFamily.count_comap]
  simp_rw [natCard_fiber_mk]

/-- **Embedded and isomorphism-class counts in degree `n`.** Over a separably closed field
`A`, `#{K ⊆ A : [K : ℚ] = n, |Disc(K)| ≤ X} = ∑ w(K)`, the sum over the classes of number fields
of degree `n` with `|Disc(K)| ≤ X`. -/
theorem count_degree [IsSepClosed A] (n : ℕ) (X : ℝ) :
    (embeddedFamily A).count (degree A n) X =
      (isoFamily A).weightedCount ({c | isoDegree c = n}.indicator autWeight) X := by
  rw [← mk_preimage_isoDegree_eq]
  exact count_mk_preimage _ X

end NumberFieldFamily

end TauCeti
