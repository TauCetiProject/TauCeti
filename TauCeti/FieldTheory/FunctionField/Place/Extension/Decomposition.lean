/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Extension.Splitting.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
public import TauCeti.FieldTheory.Galois.FixedField
-- Proof-only: every place of the base has a place above it; positivity of the relative degree.
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence

/-!
# The decomposition group and the decomposition field of a place

Let `F' / F` be a finite Galois extension of fields, `k` a subfield of `F`, and `P` a place of
`F' / k`.  The Galois group acts on the places of `F' / k` and is transitive on each fibre of
restriction, so the fibre through `P` is the orbit of `P` and the stabilizer of `P` — Mathlib's
`ValuationSubring.decompositionSubgroup` of the valuation ring of `P` — has index the number of
places over `P ∩ F`.  Comparing that count with the fundamental identity `r · e · f = [F' : F]`
gives the order of the decomposition group,
`TauCeti.Place.card_decompositionSubgroup`: it is `e(P ∣ P ∩ F) · f(P ∣ P ∩ F)`.

The **decomposition field** `Z` of `P` is the subfield of `F'` fixed by that group.  The Galois
group of `F'` over `Z` is again the decomposition group, so every automorphism of `F'` over `Z`
fixes `P`, and transitivity then forces `P` to be the *only* place of `F'` over its restriction
to `Z`.  With the
fibre a single point, the fundamental identity over the decomposition field reads
`e(P ∣ P ∩ Z) · f(P ∣ P ∩ Z) = [F' : Z] = e(P ∣ P ∩ F) · f(P ∣ P ∩ F)`, and multiplicativity in
the tower `F ⊆ Z ⊆ F'` then splits off `e = f = 1` below `Z`: the whole of the ramification and
of the residue extension of `P` over `F` happens over the decomposition field.

This is Stichtenoth, Definition 3.8.1 and the first half of Theorem 3.8.2.  The second half —
that the decomposition group surjects onto the automorphism group of the separable part of the
residue extension, with kernel the inertia group `ValuationSubring.inertiaSubgroup` — is not
proved here.

## Main definitions

* `TauCeti.Place.decompositionField`: the subfield of `F'` fixed by the decomposition group of a
  place, an `IntermediateField F F'`, with `TauCeti.Place.mem_decompositionField_iff` for its
  membership and `TauCeti.Place.fixingSubgroup_decompositionField` for the Galois correspondence
  it sits in: its fixing subgroup is the decomposition group again.

## Main results

* `TauCeti.Place.card_decompositionSubgroup`: the decomposition group of `P` has order
  `e(P ∣ P ∩ F) · f(P ∣ P ∩ F)`, and `TauCeti.Place.finrank_decompositionField` restates this as
  the degree of `F'` over the decomposition field.
* `TauCeti.Place.eq_of_restrict_decompositionField_eq` and
  `TauCeti.Place.setOf_restrict_decompositionField_eq_eq_singleton`: **a place is the only
  place of `F'` above its restriction to its decomposition field**.
* `TauCeti.Place.ramificationIdx_restrict_decompositionField` and
  `TauCeti.Place.relativeDegree_restrict_decompositionField`: below the decomposition field the
  ramification index and the relative degree are `1`, so by
  `TauCeti.Place.ramificationIdx_decompositionField` and
  `TauCeti.Place.relativeDegree_decompositionField` both are unchanged above it.
* `TauCeti.Place.decompositionSubgroup_decompositionField_eq_top`: over its decomposition field a
  place is fixed by the whole Galois group.
* `TauCeti.Place.decompositionSubgroup_integers_smul` and
  `TauCeti.Place.decompositionField_smul`: conjugate places have conjugate decomposition groups
  and decomposition fields.
* `TauCeti.Place.decompositionField_eq_top_iff_isSplitCompletely`: the decomposition field is
  everything exactly when the place below splits completely.
* `TauCeti.Place.ramificationIdx_mul_relativeDegree_restrict_eq_relIndex`: the local degree in
  an intermediate field is the index of its fixing subgroup in the decomposition group.
* `TauCeti.Place.isSplitCompletely_iff_forall_decompositionSubgroup_le`: complete splitting in
  an intermediate field is detected by all upstairs decomposition groups.
* `TauCeti.Place.eq_one_of_smul_eq_self_of_ramificationIdx_eq_one_of_relativeDegree_eq_one`: in a
  finite extension, Galois or not, an automorphism fixing a place with `e = f = 1` is the identity.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Definition 3.8.1 and Theorem 3.8.2.
-/

public section

namespace TauCeti

namespace Place

universe u v v'

variable {k : Type u} {F : Type v} {F' : Type v'}
variable [Field k] [Field F] [Field F'] [Algebra k F'] [Algebra F F']

variable (F)

/-- **The decomposition field** of a place `P` of `F' / k` in a finite Galois extension `F' / F`
(Stichtenoth, Definition 3.8.1): the subfield of `F'` fixed by the decomposition group of `P`. -/
def decompositionField (P : Place k F') : IntermediateField F F' :=
  IntermediateField.fixedField (P.integers.decompositionSubgroup F)

/-- An element of `F'` lies in the decomposition field of `P` exactly when the decomposition
group of `P` fixes it. -/
@[simp]
theorem mem_decompositionField_iff (P : Place k F') (x : F') :
    x ∈ decompositionField F P ↔ ∀ σ ∈ P.integers.decompositionSubgroup F, σ x = x :=
  IntermediateField.mem_fixedField_iff _ x

section FiniteDimensional

variable [FiniteDimensional F F']

/-- **The Galois correspondence for the decomposition field**: the automorphisms of `F'` fixing
the decomposition field of `P` pointwise are exactly the decomposition group of `P`. -/
@[simp]
theorem fixingSubgroup_decompositionField (P : Place k F') :
    (decompositionField F P).fixingSubgroup = P.integers.decompositionSubgroup F :=
  IntermediateField.fixingSubgroup_fixedField _

end FiniteDimensional

variable [Algebra k F] [IsScalarTower k F F']

/-- **The decomposition group of a conjugate place is the conjugate decomposition group**
(Stichtenoth, Theorem 3.8.2). -/
@[simp]
theorem decompositionSubgroup_integers_smul (σ : F' ≃ₐ[F] F') (P : Place k F') :
    (σ • P).integers.decompositionSubgroup F =
      (P.integers.decompositionSubgroup F).map (MulAut.conj σ) := by
  rw [← stabilizer_eq_decompositionSubgroup, ← stabilizer_eq_decompositionSubgroup,
    MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  simp only [MulEquiv.toMonoidHom_eq_coe]

/-- **The decomposition field of a conjugate place is the image of the decomposition field**
(Stichtenoth, Theorem 3.8.2). -/
@[simp]
theorem decompositionField_smul (σ : F' ≃ₐ[F] F') (P : Place k F') :
    decompositionField F (σ • P) = (decompositionField F P).map σ.toAlgHom := by
  rw [decompositionField, decompositionSubgroup_integers_smul,
    Subgroup.fixedField_map_conj, decompositionField]

variable [FiniteDimensional F F']

/-- An automorphism of `F'` over the decomposition field of `P`, read as an automorphism over
`F`, fixes `P`. -/
-- The priority keeps this ahead of `TauCeti.Place.restrictScalars_smul`, which would otherwise
-- rewrite the left-hand side to `τ • P` before this can close it.
@[simp high]
theorem restrictScalars_smul_eq_self (P : Place k F') (τ : F' ≃ₐ[decompositionField F P] F') :
    τ.restrictScalars F • P = P := by
  refine MulAction.mem_stabilizer_iff.mp ?_
  rw [stabilizer_eq_decompositionSubgroup, ← fixingSubgroup_decompositionField F P]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ τ.commutes ⟨x, hx⟩

omit [Algebra k F] [IsScalarTower k F F'] in
/-- **Over its decomposition field a place is fixed by the whole Galois group** (Stichtenoth,
Theorem 3.8.2): the decomposition group of `P` in `F' / Z` is everything, because the
decomposition group of `P` in `F' / F` is by construction the Galois group of `F'` over `Z`. -/
@[simp]
theorem decompositionSubgroup_decompositionField_eq_top (P : Place k F') :
    P.integers.decompositionSubgroup (decompositionField F P) = ⊤ := by
  ext τ
  simp only [Subgroup.mem_top, iff_true]
  refine (ValuationSubring.restrictScalars_mem_decompositionSubgroup_iff (K := F)
      P.integers τ).mp ?_
  rw [← fixingSubgroup_decompositionField F P]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ τ.commutes ⟨x, hx⟩

section IsGalois

variable [IsGalois F F']

/-- **The order of the decomposition group** (Stichtenoth, Theorem 3.8.2): the stabilizer of a
place `P` in a finite Galois extension has order `e(P ∣ P ∩ F) · f(P ∣ P ∩ F)`. -/
theorem card_decompositionSubgroup (P : Place k F') :
    Nat.card (P.integers.decompositionSubgroup F) =
      ramificationIdx F P * relativeDegree k F P := by
  have hfin := finite_setOf_restrict_eq (k' := k) (F' := F') k F (P.restrict k F)
  have hpos : 0 < {Q : Place k F' | Q.restrict k F = P.restrict k F}.ncard :=
    (Set.ncard_pos hfin).mpr ⟨P, rfl⟩
  have hstab := ncard_mul_card_stabilizer_eq_finrank (F := F) P
  rw [stabilizer_eq_decompositionSubgroup] at hstab
  have hfund := ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (F := F) P
  rw [← hstab] at hfund
  exact (Nat.eq_of_mul_eq_mul_left hpos hfund).symm

/-- **A place is the only place of `F'` above its restriction to its decomposition field**
(Stichtenoth, Theorem 3.8.2). -/
theorem eq_of_restrict_decompositionField_eq {P Q : Place k F'}
    (h : restrict k (decompositionField F P) Q = restrict k (decompositionField F P) P) :
    Q = P := by
  obtain ⟨τ, hτ⟩ := exists_smul_eq_of_restrict_eq (F := (decompositionField F P : Type v')) h
  rw [← smul_left_cancel_iff (τ.restrictScalars F), restrictScalars_smul _ τ Q, hτ,
    restrictScalars_smul_eq_self F P τ]

/-- The fibre of a place over its restriction to its decomposition field is a single point. -/
@[simp]
theorem setOf_restrict_decompositionField_eq_eq_singleton (P : Place k F') :
    {Q : Place k F' | restrict k (decompositionField F P) Q =
      restrict k (decompositionField F P) P} = {P} :=
  Set.eq_singleton_iff_unique_mem.mpr ⟨rfl, fun _ h ↦ eq_of_restrict_decompositionField_eq F h⟩

/-- **The degree of `F'` over the decomposition field** (Stichtenoth, Theorem 3.8.2): it is the
order of the decomposition group, that is `e(P ∣ P ∩ F) · f(P ∣ P ∩ F)`. -/
theorem finrank_decompositionField (P : Place k F') :
    Module.finrank (decompositionField F P) F' =
      ramificationIdx F P * relativeDegree k F P := by
  rw [decompositionField, IntermediateField.finrank_fixedField_eq_card,
    card_decompositionSubgroup]

/-- **The product `e · f` is the same over the decomposition field as over `F`** (Stichtenoth,
Theorem 3.8.2): this is the form in which the fundamental identity over the decomposition field
delivers it.  That each of the two factors is separately unchanged is
`TauCeti.Place.ramificationIdx_decompositionField` and
`TauCeti.Place.relativeDegree_decompositionField`. -/
theorem ramificationIdx_mul_relativeDegree_decompositionField (P : Place k F') :
    ramificationIdx (decompositionField F P) P *
        relativeDegree k (decompositionField F P) P =
      ramificationIdx F P * relativeDegree k F P := by
  have h := ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank
    (F := (decompositionField F P : Type v')) P
  rw [setOf_restrict_decompositionField_eq_eq_singleton, Set.ncard_singleton, one_mul,
    finrank_decompositionField] at h
  exact h

private theorem eq_one_of_restrict_decompositionField (P : Place k F') :
    ramificationIdx F (restrict k (decompositionField F P) P) = 1 ∧
      relativeDegree k F (restrict k (decompositionField F P) P) = 1 := by
  have he : ramificationIdx F P = ramificationIdx (decompositionField F P) P *
      ramificationIdx F (restrict k (decompositionField F P) P) :=
    ramificationIdx_restrict_mul (k₁ := k) (F₀ := F)
      (F₁ := (decompositionField F P : Type v')) P
  have hf : relativeDegree k F P = relativeDegree k (decompositionField F P) P *
      relativeDegree k F (restrict k (decompositionField F P) P) :=
    relativeDegree_restrict_mul (k₀ := k) (k₁ := k) (F₀ := F)
      (F₁ := (decompositionField F P : Type v')) P
  have hmul := ramificationIdx_mul_relativeDegree_decompositionField F P
  have hpos : 0 < ramificationIdx (decompositionField F P) P *
      relativeDegree k (decompositionField F P) P :=
    Nat.mul_pos (ramificationIdx_pos _ P) (one_le_relativeDegree k _ P)
  rw [he, hf] at hmul
  have hcancel : ramificationIdx (decompositionField F P) P *
        relativeDegree k (decompositionField F P) P * 1 =
      ramificationIdx (decompositionField F P) P *
        relativeDegree k (decompositionField F P) P *
        (ramificationIdx F (restrict k (decompositionField F P) P) *
          relativeDegree k F (restrict k (decompositionField F P) P)) := by
    rw [mul_one]
    exact hmul.trans (by ring)
  have hone := (Nat.eq_of_mul_eq_mul_left hpos hcancel).symm
  exact ⟨Nat.dvd_one.mp ⟨_, hone.symm⟩,
    Nat.dvd_one.mp ⟨_, by rw [mul_comm]; exact hone.symm⟩⟩

/-- **The restriction of a place to its decomposition field is unramified over `F`**
(Stichtenoth, Theorem 3.8.2): no ramification of `P` over `F` happens below the decomposition
field. -/
@[simp]
theorem ramificationIdx_restrict_decompositionField (P : Place k F') :
    ramificationIdx F (restrict k (decompositionField F P) P) = 1 :=
  (eq_one_of_restrict_decompositionField F P).1

/-- **The residue extension below the decomposition field is trivial** (Stichtenoth,
Theorem 3.8.2): the restriction of `P` to its decomposition field has relative degree `1`
over `F`. -/
@[simp]
theorem relativeDegree_restrict_decompositionField (P : Place k F') :
    relativeDegree k F (restrict k (decompositionField F P) P) = 1 :=
  (eq_one_of_restrict_decompositionField F P).2

/-- **The ramification index is unchanged over the decomposition field** (Stichtenoth,
Theorem 3.8.2). -/
@[simp]
theorem ramificationIdx_decompositionField (P : Place k F') :
    ramificationIdx (decompositionField F P) P = ramificationIdx F P := by
  rw [ramificationIdx_restrict_mul (k₁ := k) (F₀ := F)
    (F₁ := (decompositionField F P : Type v')) P,
    ramificationIdx_restrict_decompositionField, mul_one]

/-- **The relative degree is unchanged over the decomposition field** (Stichtenoth,
Theorem 3.8.2). -/
@[simp]
theorem relativeDegree_decompositionField (P : Place k F') :
    relativeDegree k (decompositionField F P) P = relativeDegree k F P := by
  have hf : relativeDegree k F P = relativeDegree k (decompositionField F P) P *
      relativeDegree k F (restrict k (decompositionField F P) P) :=
    relativeDegree_restrict_mul (k₀ := k) (k₁ := k) (F₀ := F)
      (F₁ := (decompositionField F P : Type v')) P
  rw [hf, relativeDegree_restrict_decompositionField, mul_one]

/-- **The degree of the decomposition field over `F`** (Stichtenoth, Theorem 3.8.2): it is the
number of places of `F' / k` lying over the place below `P`. -/
theorem finrank_decompositionField_eq_ncard_setOf_restrict_eq (P : Place k F') :
    Module.finrank F (decompositionField F P) =
      {Q : Place k F' | Q.restrict k F = P.restrict k F}.ncard := by
  have htower := Module.finrank_mul_finrank F (decompositionField F P : Type v') F'
  rw [finrank_decompositionField] at htower
  have hfund := ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (F := F) P
  refine Nat.eq_of_mul_eq_mul_right ?_ (htower.trans hfund.symm)
  exact Nat.mul_pos (ramificationIdx_pos F P) (one_le_relativeDegree k F P)

/-- **A place splits completely exactly when its decomposition field is everything**
(Stichtenoth, Definition 3.1.13 and Theorem 3.8.2). -/
theorem decompositionField_eq_top_iff_isSplitCompletely (P : Place k F') :
    decompositionField F P = ⊤ ↔
      IsSplitCompletely (k' := k) (F' := F') (restrict k F P) := by
  rw [isSplitCompletely_iff_decompositionSubgroup_eq_bot]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← fixingSubgroup_decompositionField F P, h, IntermediateField.fixingSubgroup_top]
  · rw [decompositionField, h, IntermediateField.fixedField_bot]

/-- The local degree in an intermediate field is the index of its fixing subgroup in the
upstairs decomposition group. No separability of the residue extension is required. -/
theorem ramificationIdx_mul_relativeDegree_restrict_eq_relIndex
    (Q : Place k F') (E : IntermediateField F F') :
    ramificationIdx F (Q.restrict k E) * relativeDegree k F (Q.restrict k E) =
      E.fixingSubgroup.relIndex (Q.integers.decompositionSubgroup F) := by
  let f : (F' ≃ₐ[E] F') →* (F' ≃ₐ[F] F') := AlgEquiv.restrictScalarsHom F
  have hmap : (Q.integers.decompositionSubgroup E).map f =
      E.fixingSubgroup ⊓ Q.integers.decompositionSubgroup F := by
    ext σ
    simp only [Subgroup.mem_map, Subgroup.mem_inf]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).mpr
        (fun x hx ↦ τ.commutes ⟨x, hx⟩), ?_⟩
      rw [← stabilizer_eq_decompositionSubgroup, MulAction.mem_stabilizer_iff]
      simp only [f, AlgEquiv.restrictScalarsHom_apply, restrictScalars_smul]
      exact (MulAction.mem_stabilizer_iff.mp
        ((stabilizer_eq_decompositionSubgroup (F := E) Q).symm ▸ hτ))
    · rintro ⟨hE, hQ⟩
      refine ⟨E.fixingSubgroupEquiv ⟨σ, hE⟩, ?_, ?_⟩
      · rw [← stabilizer_eq_decompositionSubgroup, MulAction.mem_stabilizer_iff,
          ← restrictScalars_smul E]
        have heq : (E.fixingSubgroupEquiv ⟨σ, hE⟩).restrictScalars F = σ := by
          ext x
          exact congrFun (IntermediateField.coe_fixingSubgroupEquiv_apply E ⟨σ, hE⟩) x
        rw [heq]
        exact MulAction.mem_stabilizer_iff.mp
          ((stabilizer_eq_decompositionSubgroup (F := F) Q).symm ▸ hQ)
      · ext x
        exact congrFun (IntermediateField.coe_fixingSubgroupEquiv_apply E ⟨σ, hE⟩) x
  have hcard : Nat.card (E.fixingSubgroup ⊓ Q.integers.decompositionSubgroup F :
      Subgroup (F' ≃ₐ[F] F')) =
      ramificationIdx E Q * relativeDegree k E Q := by
    rw [← hmap, Subgroup.card_map_of_injective (AlgEquiv.restrictScalarsHom_injective F),
      card_decompositionSubgroup E Q]
  have hidx := E.fixingSubgroup.relIndex_mul_card (Q.integers.decompositionSubgroup F)
  rw [hcard, card_decompositionSubgroup F Q,
    ramificationIdx_restrict_mul (k₁ := k) (F₀ := F) (F₁ := E),
    relativeDegree_restrict_mul (k₀ := k) (k₁ := k) (F₀ := F) (F₁ := E)] at hidx
  have hpos := Nat.mul_pos (ramificationIdx_pos E Q) (one_le_relativeDegree k E Q)
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    (ramificationIdx E Q * relativeDegree k E Q) *
        (ramificationIdx F (Q.restrict k E) * relativeDegree k F (Q.restrict k E)) =
        E.fixingSubgroup.relIndex (Q.integers.decompositionSubgroup F) *
          (ramificationIdx E Q * relativeDegree k E Q) := by
      rw [hidx]
      ring
    _ = _ := mul_comm _ _

variable {F}

/-- A place splits completely in an intermediate field precisely when every decomposition
group above it fixes that field pointwise. Testing just one upstairs place is not sufficient
when the intermediate extension is not Galois. -/
theorem isSplitCompletely_iff_forall_decompositionSubgroup_le
    (hF : TauCeti.IsFunctionField k F) (P : Place k F) (E : IntermediateField F F') :
    P.IsSplitCompletely (k' := k) (F' := E) ↔
      ∀ Q : Place k F', Q.restrict k F = P →
        Q.integers.decompositionSubgroup F ≤ E.fixingSubgroup := by
  rw [isSplitCompletely_iff_forall_ramificationIdx_eq_one_and_relativeDegree_eq_one]
  have hlocal (Q : Place k F') :
      (ramificationIdx F (Q.restrict k E) = 1 ∧
        relativeDegree k F (Q.restrict k E) = 1) ↔
        Q.integers.decompositionSubgroup F ≤ E.fixingSubgroup := by
    rw [← mul_eq_one, ramificationIdx_mul_relativeDegree_restrict_eq_relIndex,
      Subgroup.relIndex_eq_one]
  refine ⟨fun h Q hQ ↦ (hlocal Q).mp (h _ ?_), fun h R hR ↦ ?_⟩
  · simpa only [restrict_restrict] using hQ
  · obtain ⟨Q, rfl⟩ := restrict_surjective_of_finiteDimensional
      (hF.finite_extension (E := E)) (hF.finite_extension (E := F')) R
    exact (hlocal Q).mpr (h Q (by simpa only [restrict_restrict] using hR))

end IsGalois

variable {F} in
/-- **An automorphism fixing an unramified place of relative degree one is the identity.** Let
`F' / F` be a finite extension, not necessarily Galois, and `P` a place of `F' / k` with
`e(P ∣ P ∩ F) = f(P ∣ P ∩ F) = 1`. Then the only automorphism of `F'` over `F` fixing `P` is the
identity. -/
theorem eq_one_of_smul_eq_self_of_ramificationIdx_eq_one_of_relativeDegree_eq_one
    {σ : F' ≃ₐ[F] F'} {P : Place k F'}
    (hσ : σ • P = P) (he : ramificationIdx F P = 1) (hf : relativeDegree k F P = 1) : σ = 1 := by
  -- Over the field `E` fixed by `σ`, `F'` is Galois and `σ` lies in the decomposition group of `P`.
  let E := IntermediateField.fixedField (Subgroup.zpowers σ)
  let τ : F' ≃ₐ[E] F' := σ.toFixedFieldAlgEquiv
  have hτσ : τ.restrictScalars F = σ := AlgEquiv.restrictScalars_toFixedFieldAlgEquiv σ
  have hτ : τ ∈ P.integers.decompositionSubgroup E := by
    rw [← stabilizer_eq_decompositionSubgroup, MulAction.mem_stabilizer_iff,
      ← restrictScalars_smul, hτσ, hσ]
  -- Over `E`, the place `P` is still unramified of relative degree one.
  have he' : ramificationIdx E P = 1 :=
    ((ramificationIdx_eq_one_iff_ramificationIdx_eq_one_and_restrict (k₁ := k) (F₁ := E) P).mp he).1
  have hf' : relativeDegree k E P = 1 :=
    ((relativeDegree_eq_one_iff_relativeDegree_eq_one_and_restrict (k₁ := k) (F₁ := E) P).mp hf).1
  have hcard := card_decompositionSubgroup E P
  rw [he', hf', mul_one, Nat.card_eq_one_iff_unique] at hcard
  have hτ1 : τ = 1 := congrArg Subtype.val (hcard.1.elim ⟨τ, hτ⟩ 1)
  ext x
  rw [← hτσ, AlgEquiv.restrictScalars_apply, hτ1, AlgEquiv.one_apply, AlgEquiv.one_apply]

end Place

end TauCeti
