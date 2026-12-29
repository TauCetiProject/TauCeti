/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Combinatorics.HyperplaneArrangement.Regions
public import TauCeti.Combinatorics.Matroid.Linear.CompleteGraph
import Mathlib.Data.Finite.Perm
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.FallingFactorial
import TauCeti.Data.Fin.Tuple.Sort
import TauCeti.Data.Setoid.Finite

/-!
# The braid arrangement

The braid arrangement `TauCeti.Arrangement.braidArrangement K n` in `Kⁿ` consists of the
hyperplanes `x i = x j` for `i < j`. A nonempty flat is given by the coordinates that agree on it,
so its intersection poset is the lattice of equivalence relations on `Fin n`, finer relations below
coarser ones, over every nontrivial ring. The dimension of a flat is the number of classes, so the
characteristic polynomial is `q (q - 1) ⋯ (q - n + 1)` over every field.

The points off the hyperplanes are the injective tuples. Over `ℝ` two of them lie in the same region
when their coordinates are in the same order, so the regions are the `n!` open cones
`{x | x (σ 0) < x (σ 1) < ⋯ < x (σ (n - 1))}`, one for each permutation `σ` of the coordinates.

## Main definitions

* `TauCeti.Arrangement.braidArrangement`: the braid arrangement.
* `TauCeti.Arrangement.braidArrangementOrderIsoSetoid`: the isomorphism from its intersection
  poset onto the equivalence relations on `Fin n`.

## Main results

* `TauCeti.Arrangement.finrank_vectorSpan_braidArrangement`: the dimension of a flat is the
  number of classes of its equivalence relation.
* `TauCeti.Arrangement.charPoly_braidArrangement`: the characteristic polynomial is the falling
  factorial.
* `TauCeti.Arrangement.regions_braidArrangement`,
  `TauCeti.Arrangement.ncard_regions_braidArrangement`: the regions over `ℝ`, and their number
  `n!`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Example 3.11.11.
* F. Ardila, *Algebraic and geometric methods in enumerative combinatorics*, in *Handbook of
  Enumerative Combinatorics*, CRC Press, 2015, §6.4.
-/

public section

open Finset OrderDual Polynomial

namespace TauCeti.Arrangement

/-- The braid arrangement in `Fin n → K`: the hyperplanes `x i = x j` for `i < j`, with normal
vectors `e_i - e_j`. -/
def braidArrangement (K : Type*) [Ring K] [Nontrivial K] (n : ℕ) :
    Arrangement K {p : Fin n × Fin n // p.fst < p.snd} (Fin n) where
  normal := completeGraphVector K (Fin n)
  offset _ := 0
  normal_ne_zero p h := by
    have := congrFun h p.val.fst
    simp [completeGraphVector_def, p.property.ne] at this

section Ring

variable {K : Type*} [Ring K] [Nontrivial K] {n : ℕ}

@[simp]
theorem braidArrangement_normal :
    (braidArrangement K n).normal = completeGraphVector K (Fin n) :=
  (rfl)

@[simp]
theorem braidArrangement_offset (p : {p : Fin n × Fin n // p.fst < p.snd}) :
    (braidArrangement K n).offset p = 0 :=
  (rfl)

/-- The hyperplane indexed by `i < j` is `x i = x j`. -/
@[simp high]
theorem mem_hyperplane_braidArrangement_iff {p : {p : Fin n × Fin n // p.fst < p.snd}}
    {x : Fin n → K} :
    x ∈ (braidArrangement K n).hyperplane p ↔ x p.val.fst = x p.val.snd := by
  simp [completeGraphVector_def, sub_dotProduct, sub_eq_zero]

/-- The points on no hyperplane of the braid arrangement are the tuples with distinct
coordinates. -/
@[simp high]
theorem mem_complement_braidArrangement_iff {x : Fin n → K} :
    x ∈ (braidArrangement K n).complement ↔ Function.Injective x := by
  simp only [mem_complement, braidArrangement_normal, braidArrangement_offset,
    completeGraphVector_def, sub_dotProduct, single_one_dotProduct, sub_ne_zero, Subtype.forall,
    Prod.forall]
  exact ⟨fun h ↦ Function.Injective.of_lt_imp_ne h, fun h i j hij ↦ h.ne hij.ne⟩

/-- The flat of a set of pairs consists of the tuples whose coordinates agree on each pair. -/
@[simp high]
theorem mem_flat_braidArrangement_iff {B : Finset {p : Fin n × Fin n // p.fst < p.snd}}
    {x : Fin n → K} :
    x ∈ (braidArrangement K n).flat B ↔ ∀ p ∈ B, x p.val.fst = x p.val.snd := by
  simp [completeGraphVector_def, sub_dotProduct, sub_eq_zero]

/-- The tuples that are constant on the classes of `r` form the flat of the pairs related by
`r`. -/
private theorem mem_flat_filter_iff (r : Setoid (Fin n)) [DecidableRel r] {x : Fin n → K} :
    x ∈ (braidArrangement K n).flat {p | r p.val.fst p.val.snd} ↔ r ≤ Setoid.ker x := by
  simp only [mem_flat_braidArrangement_iff, mem_filter_univ, Subtype.forall, Prod.forall,
    Setoid.le_def, Setoid.ker_def]
  refine ⟨fun h i j hij ↦ ?_, fun h i j _ hij ↦ h hij⟩
  rcases lt_trichotomy i j with hlt | rfl | hlt
  · exact h i j hlt hij
  · rfl
  · exact (h j i hlt (r.symm hij)).symm

variable (K) in
open Classical in
/-- The flat of the tuples that are constant on the classes of `r`. -/
private noncomputable def ofSetoid (r : Setoid (Fin n)) :
    (braidArrangement K n).IntersectionPoset :=
  IntersectionPoset.ofFlat _ {p | r p.val.fst p.val.snd} <| Set.nonempty_of_mem (x := 0) <|
    (mem_flat_filter_iff r).2 fun _ _ _ ↦ Setoid.ker_def.2 rfl

private theorem mem_ofSetoid_iff {r : Setoid (Fin n)} {x : Fin n → K} :
    x ∈ ofDual (ofSetoid K r).val ↔ r ≤ Setoid.ker x := by
  classical
  rw [ofSetoid, IntersectionPoset.val_ofFlat, ofDual_toDual]
  exact mem_flat_filter_iff r

variable (K n) in
/-- **The intersection poset of the braid arrangement** is the lattice of equivalence relations on
the coordinates, finer relations below coarser ones: a flat corresponds to the relation that two
coordinates agree on it. -/
noncomputable def braidArrangementOrderIsoSetoid :
    (braidArrangement K n).IntersectionPoset ≃o Setoid (Fin n) :=
  Equiv.toOrderIso
    { toFun X :=
        { r i j := ∀ x ∈ ofDual X.val, x i = x j
          iseqv := ⟨fun _ _ _ ↦ rfl, fun h x hx ↦ (h x hx).symm,
            fun h h' x hx ↦ (h x hx).trans (h' x hx)⟩ }
      invFun := ofSetoid K
      left_inv X := by
        obtain ⟨B, hB⟩ := IntersectionPoset.exists_flat_eq X
        ext x
        refine mem_ofSetoid_iff.trans ⟨fun h ↦ ?_, fun hx i j hij ↦ hij x hx⟩
        rw [← hB, mem_flat_braidArrangement_iff]
        exact fun p hp ↦ h fun y hy ↦ mem_flat_braidArrangement_iff.1 (hB ▸ hy) p hp
      right_inv r := by
        classical
        refine le_antisymm (fun i j h ↦ ?_) fun i j hij x hx ↦ mem_ofSetoid_iff.1 hx hij
        -- The indicator function of the class of `i` is constant on the classes of `r`.
        have key := h (fun k ↦ if r i k then 1 else 0) <| mem_ofSetoid_iff.2 fun a b hab ↦
          if_congr ⟨(r.trans · hab), (r.trans · (r.symm hab))⟩ rfl rfl
        by_contra hij
        simp [hij] at key }
    (fun _ _ h _ _ hij x hx ↦ hij x (IntersectionPoset.le_iff.1 h hx))
    (fun _ _ h ↦ IntersectionPoset.le_iff.2 fun _ hx ↦
      mem_ofSetoid_iff.2 (h.trans (mem_ofSetoid_iff.1 hx)))

/-- Two coordinates are related by the relation of a flat when they agree on it. -/
@[simp]
theorem braidArrangementOrderIsoSetoid_apply_iff {X : (braidArrangement K n).IntersectionPoset}
    {i j : Fin n} :
    braidArrangementOrderIsoSetoid K n X i j ↔ ∀ x ∈ ofDual X.val, x i = x j :=
  Iff.rfl

/-- The flat of an equivalence relation consists of the tuples that are constant on its classes. -/
@[simp]
theorem mem_braidArrangementOrderIsoSetoid_symm_iff {r : Setoid (Fin n)} {x : Fin n → K} :
    x ∈ ofDual ((braidArrangementOrderIsoSetoid K n).symm r).val ↔ r ≤ Setoid.ker x :=
  mem_ofSetoid_iff

/-- The dimension of a flat of the braid arrangement is the number of classes of its equivalence
relation. -/
theorem finrank_vectorSpan_braidArrangement [StrongRankCondition K]
    (X : (braidArrangement K n).IntersectionPoset) :
    Module.finrank K (vectorSpan K (ofDual X.val)) =
      Nat.card (Quotient (braidArrangementOrderIsoSetoid K n X)) := by
  classical
  obtain ⟨r, rfl⟩ := (braidArrangementOrderIsoSetoid K n).symm.surjective X
  -- The flat is the space of functions on the classes, pulled back along the quotient map.
  have hX : ofDual ((braidArrangementOrderIsoSetoid K n).symm r).val =
      (LinearMap.range (LinearMap.funLeft K K (Quotient.mk r))).toAffineSubspace := by
    ext x
    rw [mem_braidArrangementOrderIsoSetoid_symm_iff]
    exact ⟨fun h ↦ ⟨Quotient.lift x fun _ _ hab ↦ h hab, rfl⟩,
      fun ⟨y, hy⟩ i j hij ↦ Setoid.ker_def.2 (hy ▸ congrArg y (Quotient.sound hij))⟩
  rw [hX, ← AffineSubspace.direction_eq_vectorSpan, Submodule.toAffineSubspace_direction,
    LinearMap.finrank_range_of_inj
      (LinearMap.funLeft_injective_of_surjective _ _ _ Quotient.mk_surjective),
    OrderIso.apply_symm_apply, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end Ring

/-- **The characteristic polynomial of the braid arrangement** in `Kⁿ` is the falling factorial
`q (q - 1) ⋯ (q - n + 1)`, over every field `K`. -/
theorem charPoly_braidArrangement (K : Type*) [Field K] (n : ℕ) :
    (braidArrangement K n).charPoly = descPochhammer ℤ n := by
  classical
  let : Fintype (Setoid (Fin n)) := Fintype.ofFinite _
  let : LocallyFiniteOrder (Setoid (Fin n)) := Fintype.toLocallyFiniteOrder
  have h := sum_mu_setoid_mul_X_pow_card_quotient ℤ (Fin n)
  rw [Nat.card_fin] at h
  rw [charPoly_def, ← h]
  refine Fintype.sum_equiv (braidArrangementOrderIsoSetoid K n).toEquiv _ _ fun X ↦ ?_
  rw [finrank_vectorSpan_braidArrangement, ← IntersectionPoset.bot_eq_space,
    ← (braidArrangementOrderIsoSetoid K n).mu_map, map_bot, RelIso.coe_fn_toEquiv]

/-! ### Regions over the real numbers -/

section Real

variable {n : ℕ}

/-- The region of a tuple `x` with distinct real coordinates consists of the tuples whose
coordinates are in the same order as those of `x`. -/
theorem mem_connectedComponentIn_complement_braidArrangement_iff {x y : Fin n → ℝ}
    (hx : Function.Injective x) :
    y ∈ connectedComponentIn (braidArrangement ℝ n).complement x ↔
      ∀ i j, x i < x j → y i < y j := by
  rw [mem_connectedComponentIn_complement_iff (mem_complement_braidArrangement_iff.2 hx)]
  simp only [braidArrangement_normal, braidArrangement_offset, completeGraphVector_def,
    sub_dotProduct, single_one_dotProduct, sub_zero, Subtype.forall, Prod.forall]
  constructor
  · intro h i j hij
    rcases lt_or_gt_of_ne (hx.ne_iff.1 hij.ne) with hlt | hlt
    · have := h i j hlt
      rwa [sign_neg (sub_neg.2 hij), sign_eq_neg_one_iff, sub_neg] at this
    · have := h j i hlt
      rwa [sign_pos (sub_pos.2 hij), sign_eq_one_iff, sub_pos] at this
  · intro h i j hij
    rcases lt_or_gt_of_ne (hx.ne hij.ne) with hlt | hlt
    · rw [sign_neg (sub_neg.2 hlt), sign_neg (sub_neg.2 (h i j hlt))]
    · rw [sign_pos (sub_pos.2 hlt), sign_pos (sub_pos.2 (h j i hlt))]

/-- The region of a tuple whose coordinates increase in the order given by `σ` consists of all such
tuples. -/
private theorem connectedComponentIn_complement_eq {x : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (hx : StrictMono (x ∘ σ)) :
    connectedComponentIn (braidArrangement ℝ n).complement x = {y | StrictMono (y ∘ σ)} := by
  ext y
  rw [mem_connectedComponentIn_complement_braidArrangement_iff
    ((σ.injective_comp x).1 hx.injective), Set.mem_ofPred_eq]
  refine ⟨fun h i j hij ↦ h _ _ (hx hij), fun h i j hij ↦ ?_⟩
  rw [← σ.apply_symm_apply i, ← σ.apply_symm_apply j] at hij ⊢
  exact h (hx.lt_iff_lt.1 hij)

/-- The coordinates of `i ↦ σ⁻¹ i` increase in the order given by `σ`. -/
private theorem strictMono_symm_comp (σ : Equiv.Perm (Fin n)) :
    StrictMono ((fun i ↦ ((σ.symm i : ℕ) : ℝ)) ∘ σ) := fun i j hij ↦ by
  simpa using hij

variable (n) in
/-- The regions of the real braid arrangement are the cones
`{x | x (σ 0) < x (σ 1) < ⋯ < x (σ (n - 1))}`, for `σ` a permutation of the coordinates. -/
theorem regions_braidArrangement :
    (braidArrangement ℝ n).regions =
      Set.range fun σ : Equiv.Perm (Fin n) ↦ {x : Fin n → ℝ | StrictMono (x ∘ σ)} := by
  ext R
  rw [mem_regions_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hσ := Tuple.strictMono_comp_sort (mem_complement_braidArrangement_iff.1 hx)
    exact ⟨Tuple.sort x, (connectedComponentIn_complement_eq hσ).symm⟩
  · rintro ⟨σ, rfl⟩
    have hσ := strictMono_symm_comp σ
    exact ⟨_, mem_complement_braidArrangement_iff.2 ((σ.injective_comp _).1 hσ.injective),
      connectedComponentIn_complement_eq hσ⟩

variable (n) in
/-- **The real braid arrangement has `n!` regions**, one for each ordering of the coordinates. -/
theorem ncard_regions_braidArrangement : (braidArrangement ℝ n).regions.ncard = n.factorial := by
  rw [regions_braidArrangement, Set.ncard_range_of_injective, Nat.card_perm, Nat.card_fin]
  intro σ τ h
  -- The tuple `i ↦ σ⁻¹ i` lies in both regions, and only one permutation sorts it.
  have hσ := strictMono_symm_comp σ
  have hinj := (σ.injective_comp _).1 hσ.injective
  exact ((Tuple.strictMono_comp_perm_iff_sort_eq hinj σ).1 hσ).symm.trans
    ((Tuple.strictMono_comp_perm_iff_sort_eq hinj τ).1 ((Set.ext_iff.1 h _).1 hσ))

end Real

/-! ### Examples -/

section Examples

/-- For three coordinates, the braid arrangement has `χ = q³ - 3q² + 2q`. -/
example (K : Type*) [Field K] :
    (braidArrangement K 3).charPoly = X ^ 3 - 3 * X ^ 2 + 2 * X := by
  rw [charPoly_braidArrangement]
  simp only [descPochhammer_succ_right, descPochhammer_zero]
  push_cast
  ring

/-- The braid arrangement of a line is empty, with `χ = q`. -/
example (K : Type*) [Field K] : (braidArrangement K 1).charPoly = X := by
  simp [charPoly_braidArrangement]

/-- The braid arrangement of a point is empty, with `χ = 1`. -/
example (K : Type*) [Field K] : (braidArrangement K 0).charPoly = 1 := by
  simp [charPoly_braidArrangement]

/-- Three real coordinates can be ordered in six ways, so there are six regions. -/
example : (braidArrangement ℝ 3).regions.ncard = 6 :=
  ncard_regions_braidArrangement 3

end Examples

end TauCeti.Arrangement
