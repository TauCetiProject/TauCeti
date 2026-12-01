/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import TauCeti.FieldTheory.IntermediateField.Isomorphic
public import TauCeti.FieldTheory.IntermediateField.Map

/-!
# The subfield multiset of a field extension

The *subfield multiset* of a field extension `L / K` records the proper intermediate fields
`K ⊊ E ⊊ L` up to `K`-isomorphism, each `K`-isomorphism class counted with the number of
intermediate fields in it. Different intermediate fields may be `K`-isomorphic (the three cubic
subfields `ℚ(∛2)`, `ℚ(ω∛2)`, `ℚ(ω²∛2)` of the splitting field of `X ^ 3 - 2` over `ℚ`), so the
multiplicities carry information that the set of classes does not. This is the list of
intermediate fields, with multiplicities, that databases of `p`-adic fields attach to each
extension.

The classes live in the quotient of `IntermediateField K L` by `K`-isomorphism. The multiset is
defined when `L / K` has finitely many intermediate fields, for instance when `L / K` is finite
separable (`IntermediateField.finite_of_isSeparable`); otherwise `subfieldMultiset K L` is `0` by
convention. For a finite Galois extension the multiplicities are computed in
`TauCeti.FieldTheory.Galois.ConjugateFields` as indices of normalizers.

## Main definitions

* `IntermediateField.algEquivSetoid K L`: `K`-isomorphism of intermediate fields of `L / K`.
* `IntermediateField.subfieldMultiset K L`: the multiset of `K`-isomorphism classes of the proper
  intermediate fields of `L / K`.
* `IntermediateField.quotientAlgEquivSetoidCongr e`: the bijection of `K`-isomorphism classes
  induced by a `K`-algebra isomorphism `e : L ≃ₐ[K] L'`.

## Main results

* `IntermediateField.count_subfieldMultiset`: the multiplicity of a class is the number of proper
  intermediate fields in it; `IntermediateField.count_mk_subfieldMultiset_of_ne_bot_of_ne_top`
  identifies it, for a proper `E`, with the number of intermediate fields `K`-isomorphic to `E`.
* `IntermediateField.card_subfieldMultiset`: the size of the multiset is the number of proper
  intermediate fields.
* `IntermediateField.mk_mem_subfieldMultiset_iff` and
  `IntermediateField.mk_mem_subfieldMultiset_iff_finrank`: the class of `E` occurs exactly when
  `E` is proper, that is when `1 < [E : K] < [L : K]`.
* `IntermediateField.subfieldMultiset_eq_zero_iff`: the multiset is empty exactly when `L / K` has
  no proper intermediate field; `IntermediateField.subfieldMultiset_eq_zero_of_finrank_prime`
  covers extensions of prime degree, and `IntermediateField.subfieldMultiset_self` the trivial
  extension.
* `IntermediateField.map_subfieldMultiset`: a `K`-algebra isomorphism `L ≃ₐ[K] L'` carries the
  subfield multiset of `L / K` onto that of `L' / K`.
* `IntermediateField.count_mk_subfieldMultiset_of_normal` and
  `IntermediateField.nodup_subfieldMultiset_of_normal`: a proper normal intermediate field is
  alone in its class, so the multiset has no repetition when every intermediate field is normal.

## References

* J. W. Jones and D. P. Roberts, *A database of local fields*, J. Symbolic Comput. 41 (2006),
  80–97 (arXiv:math/0309309).
-/

public section
noncomputable section

open Module

namespace IntermediateField

variable {K L L' : Type*} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']

/-! ### `K`-isomorphism classes of intermediate fields -/

/-- An intermediate field `K`-isomorphic to `⊥` is `⊥`. -/
theorem eq_bot_of_algEquiv_bot {E : IntermediateField K L}
    (e : E ≃ₐ[K] (⊥ : IntermediateField K L)) : E = ⊥ :=
  finrank_eq_one_iff.1 (e.toLinearEquiv.finrank_eq.trans IntermediateField.finrank_bot)

/-- In a finite extension, an intermediate field `K`-isomorphic to `⊤` is `⊤`. -/
theorem eq_top_of_algEquiv_top [FiniteDimensional K L] {E : IntermediateField K L}
    (e : E ≃ₐ[K] (⊤ : IntermediateField K L)) : E = ⊤ :=
  eq_of_le_of_finrank_eq le_top e.toLinearEquiv.finrank_eq

variable (K L) in
/-- The relation of being `K`-isomorphic, on the intermediate fields of `L / K`. -/
def algEquivSetoid : Setoid (IntermediateField K L) where
  r E F := Nonempty (E ≃ₐ[K] F)
  iseqv := ⟨fun _ ↦ ⟨.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ ↦ ⟨e.trans e'⟩⟩

@[simp]
theorem algEquivSetoid_apply {E F : IntermediateField K L} :
    algEquivSetoid K L E F ↔ Nonempty (E ≃ₐ[K] F) :=
  Iff.rfl

/-- Two intermediate fields have the same class exactly when they are `K`-isomorphic. -/
theorem mk_algEquivSetoid_eq_iff {E F : IntermediateField K L} :
    Quotient.mk (algEquivSetoid K L) E = Quotient.mk (algEquivSetoid K L) F ↔
      Nonempty (E ≃ₐ[K] F) :=
  Quotient.eq

/-- A `K`-algebra isomorphism `e : L ≃ₐ[K] L'` induces a bijection between the `K`-isomorphism
classes of intermediate fields of `L / K` and of `L' / K`, sending the class of `E` to the class
of its image `E.map e`. -/
def quotientAlgEquivSetoidCongr (e : L ≃ₐ[K] L') :
    Quotient (algEquivSetoid K L) ≃ Quotient (algEquivSetoid K L') :=
  Quotient.congr (orderIsoMapComap e).toEquiv fun E F ↦ by
    simp only [OrderIso.coe_toEquiv, orderIsoMapComap_apply, algEquivSetoid_apply]
    exact ⟨fun ⟨φ⟩ ↦ ⟨((equivMap E e.toAlgHom).symm.trans φ).trans (equivMap F e.toAlgHom)⟩,
      fun ⟨ψ⟩ ↦ ⟨((equivMap E e.toAlgHom).trans ψ).trans (equivMap F e.toAlgHom).symm⟩⟩

@[simp]
theorem quotientAlgEquivSetoidCongr_mk (e : L ≃ₐ[K] L') (E : IntermediateField K L) :
    quotientAlgEquivSetoidCongr e (Quotient.mk _ E) = Quotient.mk _ (E.map e.toAlgHom) := by
  rw [quotientAlgEquivSetoidCongr, Quotient.congr_mk, OrderIso.coe_toEquiv,
    orderIsoMapComap_apply]

/-- **Finitely many intermediate fields.** A finite separable extension has only finitely many
intermediate fields, since it is generated by a single element. -/
instance finite_of_isSeparable [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    Finite (IntermediateField K L) :=
  Field.finite_intermediateField_of_exists_primitive_element K L
    (Field.exists_primitive_element K L)

/-! ### The subfield multiset -/

variable (K L) in
/-- The **subfield multiset** of `L / K`: the `K`-isomorphism classes of the proper intermediate
fields `K ⊊ E ⊊ L`, each class counted with the number of intermediate fields in it. When `L / K`
has infinitely many intermediate fields it is `0` by convention. -/
def subfieldMultiset : Multiset (Quotient (algEquivSetoid K L)) :=
  open scoped Classical in
  if h : Finite (IntermediateField K L) then
    have := h
    (Set.toFinite {E : IntermediateField K L | E ≠ ⊥ ∧ E ≠ ⊤}).toFinset.val.map (Quotient.mk _)
  else 0

variable (K L) in
/-- When `L / K` has finitely many intermediate fields, its subfield multiset is the image of the
finite set of proper intermediate fields in the set of `K`-isomorphism classes. -/
theorem subfieldMultiset_eq_map [Finite (IntermediateField K L)] :
    subfieldMultiset K L =
      (Set.toFinite {E : IntermediateField K L | E ≠ ⊥ ∧ E ≠ ⊤}).toFinset.val.map
        (Quotient.mk _) :=
  dite_eq_left ‹_›

variable (K L) in
/-- The subfield multiset of an extension with infinitely many intermediate fields is `0`. -/
theorem subfieldMultiset_of_infinite [Infinite (IntermediateField K L)] :
    subfieldMultiset K L = 0 :=
  dite_eq_right (not_finite_iff_infinite.2 ‹_›)

variable (K L) in
/-- **The multiplicity of a class.** The class `c` occurs in the subfield multiset as often as
there are proper intermediate fields in `c`. -/
theorem count_subfieldMultiset [Finite (IntermediateField K L)]
    [DecidableEq (Quotient (algEquivSetoid K L))] (c : Quotient (algEquivSetoid K L)) :
    (subfieldMultiset K L).count c =
      {E : IntermediateField K L | E ≠ ⊥ ∧ E ≠ ⊤ ∧ Quotient.mk _ E = c}.ncard := by
  classical
  rw [subfieldMultiset_eq_map, Multiset.count_map, ← Finset.filter_val, Finset.card_val,
    ← Set.ncard_coe_finset]
  congr 1
  ext E
  simp [eq_comm, and_assoc]

variable (K L) in
/-- The size of the subfield multiset is the number of proper intermediate fields. -/
theorem card_subfieldMultiset [Finite (IntermediateField K L)] :
    Multiset.card (subfieldMultiset K L) =
      {E : IntermediateField K L | E ≠ ⊥ ∧ E ≠ ⊤}.ncard := by
  rw [subfieldMultiset_eq_map, Multiset.card_map, Finset.card_val, Set.ncard_eq_toFinset_card]

/-- A class occurs in the subfield multiset exactly when it contains a proper intermediate
field. -/
theorem mem_subfieldMultiset [Finite (IntermediateField K L)]
    {c : Quotient (algEquivSetoid K L)} :
    c ∈ subfieldMultiset K L ↔ ∃ E : IntermediateField K L, E ≠ ⊥ ∧ E ≠ ⊤ ∧
      Quotient.mk _ E = c := by
  simp [subfieldMultiset_eq_map, and_assoc]

/-- Being proper is invariant under `K`-isomorphism, so the class of `E` occurs in the subfield
multiset exactly when `E` itself is proper. -/
@[simp]
theorem mk_mem_subfieldMultiset_iff [Finite (IntermediateField K L)]
    {E : IntermediateField K L} :
    Quotient.mk _ E ∈ subfieldMultiset K L ↔ E ≠ ⊥ ∧ E ≠ ⊤ := by
  have := Field.FiniteDimensional.of_finite_intermediateField K L
  refine mem_subfieldMultiset.trans ⟨fun ⟨F, hbot, htop, hF⟩ ↦ ?_, fun h ↦ ⟨E, h.1, h.2, rfl⟩⟩
  obtain ⟨φ⟩ := mk_algEquivSetoid_eq_iff.1 hF
  exact ⟨fun h ↦ hbot (eq_bot_of_algEquiv_bot (φ.trans (equivOfEq h))),
    fun h ↦ htop (eq_top_of_algEquiv_top (φ.trans (equivOfEq h)))⟩

/-- The class of a proper intermediate field `E` occurs in the subfield multiset as often as
there are intermediate fields `K`-isomorphic to `E`. -/
theorem count_mk_subfieldMultiset_of_ne_bot_of_ne_top [Finite (IntermediateField K L)]
    [DecidableEq (Quotient (algEquivSetoid K L))] {E : IntermediateField K L} (hbot : E ≠ ⊥)
    (htop : E ≠ ⊤) :
    (subfieldMultiset K L).count (Quotient.mk _ E) =
      {F : IntermediateField K L | Nonempty (E ≃ₐ[K] F)}.ncard := by
  rw [count_subfieldMultiset]
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq, mk_algEquivSetoid_eq_iff]
  refine ⟨fun h ↦ h.2.2.map AlgEquiv.symm, fun ⟨φ⟩ ↦ ?_⟩
  have hF : Quotient.mk (algEquivSetoid K L) F ∈ subfieldMultiset K L := by
    rw [mk_algEquivSetoid_eq_iff.2 ⟨φ.symm⟩]
    exact mk_mem_subfieldMultiset_iff.2 ⟨hbot, htop⟩
  exact ⟨(mk_mem_subfieldMultiset_iff.1 hF).1, (mk_mem_subfieldMultiset_iff.1 hF).2, ⟨φ.symm⟩⟩

/-- In a finite extension, the class of `E` occurs in the subfield multiset exactly when
`1 < [E : K] < [L : K]`. -/
theorem mk_mem_subfieldMultiset_iff_finrank [Finite (IntermediateField K L)]
    {E : IntermediateField K L} :
    Quotient.mk _ E ∈ subfieldMultiset K L ↔ 1 < finrank K E ∧ finrank K E < finrank K L := by
  have := Field.FiniteDimensional.of_finite_intermediateField K L
  have hpos : 0 < finrank K E := finrank_pos
  have hle : finrank K E ≤ finrank K L :=
    Nat.le_of_dvd finrank_pos ⟨_, (finrank_mul_finrank K E L).symm⟩
  rw [mk_mem_subfieldMultiset_iff, Ne, ← finrank_eq_one_iff, Ne,
    eq_iff_finrank_eq_of_le le_top, finrank_top']
  omega

/-- The subfield multiset is empty when `L / K` has no proper intermediate field. -/
theorem subfieldMultiset_eq_zero_of_forall
    (h : ∀ E : IntermediateField K L, E = ⊥ ∨ E = ⊤) : subfieldMultiset K L = 0 := by
  have : Finite (IntermediateField K L) := Set.finite_univ_iff.1 <|
    (Set.toFinite {⊥, ⊤}).subset fun E _ ↦ by simpa using h E
  rw [subfieldMultiset_eq_map, Multiset.map_eq_zero, Finset.val_eq_zero,
    Set.Finite.toFinset_eq_empty, Set.eq_empty_iff_forall_notMem]
  simpa [or_iff_not_imp_left] using h

/-- **The empty subfield multiset.** When `L / K` has finitely many intermediate fields, its
subfield multiset is empty exactly when `L / K` has no proper intermediate field. -/
theorem subfieldMultiset_eq_zero_iff [Finite (IntermediateField K L)] :
    subfieldMultiset K L = 0 ↔ ∀ E : IntermediateField K L, E = ⊥ ∨ E = ⊤ := by
  refine ⟨fun h E ↦ ?_, subfieldMultiset_eq_zero_of_forall⟩
  by_contra hE
  rw [not_or] at hE
  simpa [h] using mk_mem_subfieldMultiset_iff.2 hE

/-- An extension of prime degree has an empty subfield multiset. -/
theorem subfieldMultiset_eq_zero_of_finrank_prime (hp : (finrank K L).Prime) :
    subfieldMultiset K L = 0 :=
  have := isSimpleOrder_of_finrank_prime K L hp
  subfieldMultiset_eq_zero_of_forall IsSimpleOrder.eq_bot_or_eq_top

variable (K) in
/-- The trivial extension `K / K` has an empty subfield multiset. -/
@[simp]
theorem subfieldMultiset_self : subfieldMultiset K K = 0 :=
  subfieldMultiset_eq_zero_of_forall fun _ ↦ .inl (Subsingleton.elim _ _)

/-! ### Transport along `K`-algebra isomorphisms -/

/-- **Transport of the subfield multiset.** A `K`-algebra isomorphism `e : L ≃ₐ[K] L'` carries
the subfield multiset of `L / K` onto that of `L' / K`, class by class. -/
theorem map_subfieldMultiset (e : L ≃ₐ[K] L') :
    (subfieldMultiset K L).map (quotientAlgEquivSetoidCongr e) = subfieldMultiset K L' := by
  let f := (orderIsoMapComap e).toEquiv
  rcases finite_or_infinite (IntermediateField K L) with hfin | hinf
  · have : Finite (IntermediateField K L') := Finite.of_equiv _ f
    have hS : {F : IntermediateField K L' | F ≠ ⊥ ∧ F ≠ ⊤} =
        f '' {E : IntermediateField K L | E ≠ ⊥ ∧ E ≠ ⊤} := by
      rw [Equiv.image_eq_preimage_symm]
      ext F
      exact and_congr (map_eq_bot_iff (orderIsoMapComap e).symm).not.symm
        (map_eq_top_iff (orderIsoMapComap e).symm).not.symm
    have hT : (Set.toFinite {F : IntermediateField K L' | F ≠ ⊥ ∧ F ≠ ⊤}).toFinset =
        (Set.toFinite {E : IntermediateField K L | E ≠ ⊥ ∧ E ≠ ⊤}).toFinset.map f.toEmbedding := by
      ext F
      simp [hS]
    rw [subfieldMultiset_eq_map, subfieldMultiset_eq_map, hT, Finset.map_val, Multiset.map_map,
      Multiset.map_map]
    refine Multiset.map_congr rfl fun E _ ↦ ?_
    simp [f, orderIsoMapComap_apply]
  · have : Infinite (IntermediateField K L') := Infinite.of_injective f f.injective
    rw [subfieldMultiset_of_infinite, subfieldMultiset_of_infinite, Multiset.map_zero]

/-! ### Normal intermediate fields -/

/-- A proper normal intermediate field is the only intermediate field in its `K`-isomorphism
class, so its class occurs once in the subfield multiset. -/
theorem count_mk_subfieldMultiset_of_normal [Finite (IntermediateField K L)]
    [DecidableEq (Quotient (algEquivSetoid K L))] {E : IntermediateField K L} [Normal K E]
    (hbot : E ≠ ⊥) (htop : E ≠ ⊤) :
    (subfieldMultiset K L).count (Quotient.mk _ E) = 1 := by
  rw [count_mk_subfieldMultiset_of_ne_bot_of_ne_top hbot htop,
    setOf_isomorphic_eq_singleton_of_normal, Set.ncard_singleton]

/-- When every intermediate field of `L / K` is normal over `K`, as for an abelian Galois
extension, no `K`-isomorphism class occurs twice in the subfield multiset. -/
theorem nodup_subfieldMultiset_of_normal (h : ∀ E : IntermediateField K L, Normal K E) :
    (subfieldMultiset K L).Nodup := by
  rcases finite_or_infinite (IntermediateField K L) with hfin | hinf
  · classical
    refine Multiset.nodup_iff_count_le_one.2 fun c ↦ ?_
    induction c using Quotient.inductionOn with | h E => ?_
    by_cases hE : E ≠ ⊥ ∧ E ≠ ⊤
    · have := h E
      rw [count_mk_subfieldMultiset_of_normal hE.1 hE.2]
    · rw [Multiset.count_eq_zero.2 (mk_mem_subfieldMultiset_iff.not.2 hE)]
      exact zero_le_one
  · rw [subfieldMultiset_of_infinite]
    exact Multiset.nodup_zero

end IntermediateField
