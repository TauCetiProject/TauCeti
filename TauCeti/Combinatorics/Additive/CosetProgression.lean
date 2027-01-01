/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Combinatorics.Additive.FreimanHom
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.Combinatorics.Additive.GeneralizedProgression

import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Submonoid.Pointwise
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic.Abel

/-!
# Symmetric coset progressions

A *symmetric coset progression* `TauCeti.CosetProgression G` in an additive commutative group `G`
consists of a finite subgroup `H : AddSubgroup G`, a rank `rank : ℕ`, generators
`gen : Fin rank → G`, and lengths `len : Fin rank → ℕ`. Its carrier is
`H + {∑ i, n i • gen i | ∀ i, |n i| ≤ len i}` over `n : Fin rank → ℤ`, i.e. the sumset of `H`
with the symmetric generalized arithmetic progression `TauCeti.symmetricGAP gen len`. It is
*proper* (`TauCeti.CosetProgression.IsProper`) when `n ↦ (∑ i, n i • gen i : G ⧸ H)` is injective
on the coefficient box, equivalently when the projected generators in `G ⧸ H` form a proper
symmetric generalized arithmetic progression (`TauCeti.IsProperGAP`).

## Main definitions

* `TauCeti.CosetProgression`: a symmetric coset progression with finite subgroup part.
* `TauCeti.CosetProgression.carrier`: the underlying subset `H + symmetricGAP gen len` of `G`.
* `TauCeti.CosetProgression.IsProper`: properness of a coset progression.
* `TauCeti.CosetProgression.map`: image of a coset progression under an additive homomorphism.
* `TauCeti.CosetProgression.subgroupHomOfFreimanHom` and
  `TauCeti.CosetProgression.mapFreimanHom`: the induced subgroup homomorphism and coset
  progression for a Freiman 2-homomorphism on `P.carrier`.

## Main results

* `TauCeti.CosetProgression.carrier_eq_add_symmetricGAP`,
  `TauCeti.CosetProgression.isProper_iff_isProperGAP`,
  `TauCeti.CosetProgression.ncard_carrier_eq_mul_card_symmetricGAP`: canonical bridges to
  `TauCeti.symmetricGAP` and `TauCeti.IsProperGAP` in `G` and `G ⧸ P.H`.
* `TauCeti.CosetProgression.neg_carrier`: symmetry `-P.carrier = P.carrier`.
* `TauCeti.CosetProgression.ncard_carrier_le`, `TauCeti.CosetProgression.ncard_carrier_eq_iff`,
  `TauCeti.CosetProgression.IsProper.ncard_carrier`:
  `P.carrier.ncard ≤ (P.H : Set G).ncard * ∏ i, (2 * P.len i + 1)`, with equality iff `P.IsProper`.
* `TauCeti.CosetProgression.carrier_smul_add_carrier_smul`,
  `TauCeti.CosetProgression.carrier_add_carrier`, `TauCeti.CosetProgression.carrier_sub_carrier`,
  `TauCeti.CosetProgression.ncard_carrier_smul_le`:
  `(a • P).carrier + (b • P).carrier = ((a + b) • P).carrier`,
  `P.carrier + P.carrier = P.carrier - P.carrier = (2 • P).carrier`, and the doubling bound
  `(k • P).carrier.ncard ≤ k ^ P.rank * P.carrier.ncard` for `1 ≤ k`.
* `TauCeti.CosetProgression.map_carrier`, `TauCeti.CosetProgression.IsProper.map_of_injOn`,
  `TauCeti.CosetProgression.IsProper.map`: additive homomorphisms injective on `P.carrier`
  preserve properness and rank.
* `TauCeti.CosetProgression.freimanHom_apply_add_sum_zsmul`,
  `TauCeti.CosetProgression.exists_cosetProgression_of_isAddFreimanIso`,
  `TauCeti.CosetProgression.exists_cosetProgression_of_isAddFreimanIso_of_map_zero`: every
  Freiman 2-homomorphism on `P.carrier` is affine on `P.carrier`, and a Freiman 2-isomorphism
  sends a proper coset progression to a translate of a proper coset progression of the same rank
  (equal to the carrier itself when `φ 0 = 0`), sending `P.H` to a coset of the image subgroup.

## References

* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge Stud. Adv. Math. 105 (2006).
-/

public section

open Finset
open scoped Pointwise

namespace TauCeti

/-- A symmetric coset progression `H + {∑ i, n i • gen i | ∀ i, |n i| ≤ len i}` with `H` a finite
subgroup of `G`. -/
structure CosetProgression (G : Type*) [AddCommGroup G] where
  /-- The subgroup part. -/
  H : AddSubgroup G
  /-- The subgroup part is finite. -/
  finite_H : (H : Set G).Finite
  /-- The rank. -/
  rank : ℕ
  /-- The generators. -/
  gen : Fin rank → G
  /-- The lengths. -/
  len : Fin rank → ℕ

namespace CosetProgression

variable {G : Type*} [AddCommGroup G]

/-- The underlying set of a coset progression. -/
@[expose] def carrier (P : CosetProgression G) : Set G :=
  (P.H : Set G) +
    {y | ∃ n : Fin P.rank → ℤ, (∀ i, |n i| ≤ P.len i) ∧ y = ∑ i, n i • P.gen i}

/-- A coset progression is proper when distinct coefficient vectors in the box give distinct
cosets of `H`. -/
@[expose] def IsProper (P : CosetProgression G) : Prop :=
  Set.InjOn (fun n : Fin P.rank → ℤ ↦ ((∑ i, n i • P.gen i : G) : G ⧸ P.H))
    {n | ∀ i, |n i| ≤ P.len i}

/-! ### Bridge to symmetric GAPs, membership, finiteness, and symmetry -/

/-- The carrier of `P` is the sumset of `P.H` and the symmetric generalized arithmetic progression
generated by `P.gen` with dimensions `P.len`. -/
theorem carrier_eq_add_symmetricGAP [DecidableEq G] (P : CosetProgression G) :
    P.carrier = (P.H : Set G) + (symmetricGAP P.gen P.len : Set G) := by
  rw [carrier]
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_symmetricGAP, eq_comm]

/-- Membership in `P.carrier` via a subgroup element and bounded integer coefficients. -/
theorem mem_carrier_iff {P : CosetProgression G} {x : G} :
    x ∈ P.carrier ↔
      ∃ h ∈ P.H, ∃ n : Fin P.rank → ℤ, (∀ i, |n i| ≤ P.len i) ∧ h + ∑ i, n i • P.gen i = x := by
  simp only [carrier, Set.mem_add, SetLike.mem_coe, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h, hh, _, ⟨n, hn, rfl⟩, hx⟩ ↦ ⟨h, hh, n, hn, hx⟩,
    fun ⟨h, hh, n, hn, hx⟩ ↦ ⟨h, hh, ∑ i, n i • P.gen i, ⟨n, hn, rfl⟩, hx⟩⟩

/-- Any sum `h + ∑ i, n i • P.gen i` with `h ∈ P.H` and `|n i| ≤ P.len i` lies in `P.carrier`. -/
theorem add_sum_zsmul_mem_carrier {P : CosetProgression G} {h : G} (hh : h ∈ P.H)
    {n : Fin P.rank → ℤ} (hn : ∀ i, |n i| ≤ P.len i) : h + ∑ i, n i • P.gen i ∈ P.carrier :=
  mem_carrier_iff.2 ⟨h, hh, n, hn, rfl⟩

/-- Any progression sum `∑ i, n i • P.gen i` with `|n i| ≤ P.len i` lies in `P.carrier`. -/
theorem sum_zsmul_mem_carrier {P : CosetProgression G} {n : Fin P.rank → ℤ}
    (hn : ∀ i, |n i| ≤ P.len i) : ∑ i, n i • P.gen i ∈ P.carrier := by
  simpa using P.add_sum_zsmul_mem_carrier P.H.zero_mem hn

/-- Every element of `P.H` lies in `P.carrier`. -/
theorem mem_carrier_of_mem_H {P : CosetProgression G} {h : G} (hh : h ∈ P.H) : h ∈ P.carrier := by
  simpa using P.add_sum_zsmul_mem_carrier hh (n := 0) (fun i ↦ by simp)

/-- The subgroup part `P.H` is contained in `P.carrier`. -/
theorem subgroup_subset_carrier (P : CosetProgression G) : (P.H : Set G) ⊆ P.carrier :=
  fun _ hh ↦ P.mem_carrier_of_mem_H hh

/-- `0` lies in the carrier of every coset progression. -/
@[simp] theorem zero_mem_carrier (P : CosetProgression G) : (0 : G) ∈ P.carrier :=
  P.mem_carrier_of_mem_H P.H.zero_mem

/-- The carrier of every coset progression is nonempty. -/
theorem carrier_nonempty (P : CosetProgression G) : P.carrier.Nonempty := ⟨0, P.zero_mem_carrier⟩

/-- Any multiple `k • P.gen i` with `|k| ≤ P.len i` lies in `P.carrier`. -/
theorem zsmul_gen_mem_carrier {P : CosetProgression G} {i : Fin P.rank} {k : ℤ}
    (hk : |k| ≤ P.len i) : k • P.gen i ∈ P.carrier := by
  classical
  rw [P.carrier_eq_add_symmetricGAP]
  exact ⟨0, P.H.zero_mem, k • P.gen i, zsmul_mem_symmetricGAP P.gen hk, zero_add _⟩

/-- Every generator `P.gen i` with positive length `1 ≤ P.len i` lies in `P.carrier`. -/
theorem gen_mem_carrier {P : CosetProgression G} {i : Fin P.rank} (hi : 1 ≤ P.len i) :
    P.gen i ∈ P.carrier := by
  simpa using P.zsmul_gen_mem_carrier (i := i) (k := 1)
    (by rw [abs_of_nonneg zero_le_one]; exact_mod_cast hi)

/-- The carrier of every coset progression is finite. -/
theorem carrier_finite (P : CosetProgression G) : P.carrier.Finite := by
  classical
  rw [P.carrier_eq_add_symmetricGAP]
  exact P.finite_H.add (Finset.finite_toSet _)

/-- **Symmetry**: a coset progression is invariant under negation, `-P.carrier = P.carrier`. -/
@[simp] theorem neg_carrier (P : CosetProgression G) : -P.carrier = P.carrier := by
  classical
  rw [P.carrier_eq_add_symmetricGAP, neg_add, neg_coe_set, ← Finset.coe_neg, neg_symmetricGAP]

/-- A coset progression is invariant under negation at the element level. -/
@[simp] theorem neg_mem_carrier_iff {P : CosetProgression G} {x : G} :
    -x ∈ P.carrier ↔ x ∈ P.carrier := by
  rw [← Set.mem_neg, P.neg_carrier]

/-- Adding the subgroup part `P.H` leaves `P.carrier` unchanged. -/
@[simp] theorem subgroup_add_carrier (P : CosetProgression G) :
    (P.H : Set G) + P.carrier = P.carrier := by
  classical
  rw [P.carrier_eq_add_symmetricGAP, ← add_assoc, coe_add_coe]

/-- Translating `P.carrier` by an element of `P.H` stays inside `P.carrier`. -/
theorem add_mem_carrier_of_mem_H {P : CosetProgression G} {h x : G}
    (hh : h ∈ P.H) (hx : x ∈ P.carrier) : h + x ∈ P.carrier :=
  P.subgroup_add_carrier ▸ Set.add_mem_add hh hx

/-- A coset progression with all lengths zero has carrier equal to `P.H`. -/
theorem carrier_eq_of_len_zero {P : CosetProgression G} (h : ∀ i, P.len i = 0) :
    P.carrier = (P.H : Set G) := by
  classical
  have hlen : P.len = 0 := funext h
  simp [P.carrier_eq_add_symmetricGAP, hlen]

/-- Every coset progression with all lengths zero is proper. -/
theorem isProper_of_len_zero {P : CosetProgression G} (h : ∀ i, P.len i = 0) : P.IsProper := by
  intro n hn m hm _
  ext i
  have h1 : n i = 0 := abs_nonpos_iff.1 (by simpa [h i] using hn i)
  have h2 : m i = 0 := abs_nonpos_iff.1 (by simpa [h i] using hm i)
  rw [h1, h2]

/-- A coset progression of rank `0` has carrier equal to its subgroup `P.H`. -/
theorem carrier_eq_of_rank_zero {P : CosetProgression G} (h : P.rank = 0) :
    P.carrier = (P.H : Set G) :=
  carrier_eq_of_len_zero fun i ↦ (Nat.not_lt_zero i.val (h ▸ i.isLt)).elim

/-- Every coset progression of rank `0` is proper. -/
theorem isProper_of_rank_zero {P : CosetProgression G} (h : P.rank = 0) : P.IsProper :=
  isProper_of_len_zero fun i ↦ (Nat.not_lt_zero i.val (h ▸ i.isLt)).elim

/-! ### Properness characterizations and cardinality -/

/-- `P` is proper if and only if the projected generators in `G ⧸ P.H` form a proper symmetric
generalized arithmetic progression of lengths `P.len`. -/
theorem isProper_iff_isProperGAP (P : CosetProgression G) :
    P.IsProper ↔ IsProperGAP (fun i ↦ (P.gen i : G ⧸ P.H)) P.len := by
  simp only [IsProper, isProperGAP_iff]
  have hsum : (fun n : Fin P.rank → ℤ ↦ ((∑ i, n i • P.gen i : G) : G ⧸ P.H)) =
      fun n ↦ ∑ i, n i • (P.gen i : G ⧸ P.H) := by
    ext n
    exact (map_sum (QuotientAddGroup.mk' P.H) _ _).trans <|
      Finset.sum_congr rfl fun i _ ↦ map_zsmul (QuotientAddGroup.mk' P.H) _ _
  rw [hsum]

/-- Properness in terms of differences of progression sums lying in `P.H`. -/
theorem isProper_iff_sub_mem_H (P : CosetProgression G) :
    P.IsProper ↔
      ∀ n : Fin P.rank → ℤ, (∀ i, |n i| ≤ P.len i) →
      ∀ m : Fin P.rank → ℤ, (∀ i, |m i| ≤ P.len i) →
        (∑ i, n i • P.gen i) - (∑ i, m i • P.gen i) ∈ P.H → n = m := by
  simp only [IsProper, Set.InjOn, Set.mem_ofPred_eq, QuotientAddGroup.eq_iff_sub_mem]

/-- Properness is equivalent to injectivity of `(h, n) ↦ h + ∑ i, n i • P.gen i` on
`P.H ×ˢ {n | ∀ i, |n i| ≤ P.len i}`. -/
theorem isProper_iff_injOn_prod (P : CosetProgression G) :
    P.IsProper ↔
      Set.InjOn (fun p : G × (Fin P.rank → ℤ) ↦ p.fst + ∑ i, p.snd i • P.gen i)
        ((P.H : Set G) ×ˢ {n | ∀ i, |n i| ≤ (P.len i : ℤ)}) := by
  rw [isProper_iff_sub_mem_H]
  constructor
  · intro hP p₁ ⟨hp₁H, hp₁n⟩ p₂ ⟨hp₂H, hp₂n⟩ heq
    have hsub : (∑ i, p₁.snd i • P.gen i) - (∑ i, p₂.snd i • P.gen i) ∈ P.H := by
      have h1 : (∑ i, p₁.snd i • P.gen i) - (∑ i, p₂.snd i • P.gen i) = p₂.fst - p₁.fst := by
        dsimp only at heq
        exact eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, add_comm _ p₁.fst, heq]; abel)
      rw [h1]
      exact P.H.sub_mem hp₂H hp₁H
    have hsnd : p₁.snd = p₂.snd := hP p₁.snd hp₁n p₂.snd hp₂n hsub
    have hfst : p₁.fst = p₂.fst := by
      dsimp only at heq
      rw [hsnd] at heq
      exact add_right_cancel heq
    exact Prod.ext hfst hsnd
  · intro hinj n hn m hm hsub
    have heq : ((∑ i, n i • P.gen i) - (∑ i, m i • P.gen i)) + ∑ i, m i • P.gen i =
        (0 : G) + ∑ i, n i • P.gen i := by abel
    exact (congr_arg Prod.snd
      (hinj (x₁ := ((∑ i, n i • P.gen i) - (∑ i, m i • P.gen i), m)) ⟨hsub, hm⟩
        (x₂ := (0, n)) ⟨P.H.zero_mem, hn⟩ heq)).symm

/-- The carrier of `P` is the preimage under `G → G ⧸ P.H` of the projected symmetric generalized
arithmetic progression in `G ⧸ P.H`. -/
theorem carrier_eq_preimage_symmetricGAP (P : CosetProgression G) [DecidableEq (G ⧸ P.H)] :
    P.carrier =
      QuotientAddGroup.mk ⁻¹'
        (symmetricGAP (fun i ↦ (P.gen i : G ⧸ P.H)) P.len : Set (G ⧸ P.H)) := by
  classical
  rw [P.carrier_eq_add_symmetricGAP, ← QuotientAddGroup.preimage_image_coe]
  congr 1
  rw [← Finset.coe_image]
  change (((symmetricGAP P.gen P.len).image (QuotientAddGroup.mk' P.H) : Finset (G ⧸ P.H)) :
      Set (G ⧸ P.H)) = _
  rw [AddMonoidHom.image_symmetricGAP]
  rfl

/-- The cardinality of `P.carrier` equals `(P.H : Set G).ncard` times the cardinality of the
projected symmetric generalized arithmetic progression in `G ⧸ P.H`. -/
theorem ncard_carrier_eq_mul_card_symmetricGAP (P : CosetProgression G) [DecidableEq (G ⧸ P.H)] :
    P.carrier.ncard =
      (P.H : Set G).ncard * #(symmetricGAP (fun i ↦ (P.gen i : G ⧸ P.H)) P.len) := by
  rw [P.carrier_eq_preimage_symmetricGAP, ← Nat.card_coe_set_eq,
    Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet P.H _), Nat.card_prod,
    show Nat.card P.H = (P.H : Set G).ncard from Nat.card_coe_set_eq (P.H : Set G),
    Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- Cardinality upper bound: `P.carrier.ncard ≤ (P.H : Set G).ncard * ∏ i, (2 * P.len i + 1)`. -/
theorem ncard_carrier_le (P : CosetProgression G) :
    P.carrier.ncard ≤ (P.H : Set G).ncard * ∏ i, (2 * P.len i + 1) := by
  classical
  rw [P.ncard_carrier_eq_mul_card_symmetricGAP]
  exact Nat.mul_le_mul_left _ (card_symmetricGAP_le _ _)

/-- Cardinality achieves `#H * ∏ i, (2 * len i + 1)` if and only if `P` is proper. -/
theorem ncard_carrier_eq_iff (P : CosetProgression G) :
    P.carrier.ncard = (P.H : Set G).ncard * ∏ i, (2 * P.len i + 1) ↔ P.IsProper := by
  classical
  have hH : (P.H : Set G).ncard ≠ 0 :=
    ((Set.ncard_pos P.finite_H).2 ⟨0, P.H.zero_mem⟩).ne'
  rw [P.ncard_carrier_eq_mul_card_symmetricGAP, mul_right_inj' hH, card_symmetricGAP_eq_iff,
    isProper_iff_isProperGAP]

/-- Cardinality formula for a proper coset progression. -/
theorem IsProper.ncard_carrier {P : CosetProgression G} (hP : P.IsProper) :
    P.carrier.ncard = (P.H : Set G).ncard * ∏ i, (2 * P.len i + 1) :=
  P.ncard_carrier_eq_iff.2 hP

/-- `Nat.card` form of the cardinality formula for a proper coset progression. -/
theorem IsProper.natCard_carrier {P : CosetProgression G} (hP : P.IsProper) :
    Nat.card P.carrier = Nat.card P.H * ∏ i, (2 * P.len i + 1) := by
  rw [Nat.card_coe_set_eq, show Nat.card P.H = (P.H : Set G).ncard from
    Nat.card_coe_set_eq (P.H : Set G)]
  exact hP.ncard_carrier

/-! ### Scaling lengths, sumsets, and doubling -/

/-- Scaling a coset progression by `k : ℕ` multiplies every length `len i` by `k`. -/
instance : SMul ℕ (CosetProgression G) where
  smul k P := ⟨P.H, P.finite_H, P.rank, P.gen, fun i ↦ k * P.len i⟩

instance : MulAction ℕ (CosetProgression G) where
  one_smul P := by cases P; simp [HSMul.hSMul, SMul.smul]
  mul_smul a b P := by cases P; simp [HSMul.hSMul, SMul.smul, mul_assoc]

/-- Scaling leaves the subgroup part unchanged. -/
@[simp] theorem smul_H (k : ℕ) (P : CosetProgression G) : (k • P).H = P.H := rfl

/-- Scaling leaves the rank unchanged. -/
@[simp] theorem smul_rank (k : ℕ) (P : CosetProgression G) : (k • P).rank = P.rank := rfl

/-- Scaling leaves the generators unchanged. -/
@[simp] theorem smul_gen (k : ℕ) (P : CosetProgression G) : (k • P).gen = P.gen := rfl

/-- Scaling multiplies each length by `k`. -/
@[simp] theorem smul_len (k : ℕ) (P : CosetProgression G) (i : Fin P.rank) :
    (k • P).len i = k * P.len i := rfl

/-- Scaling a coset progression by `0` leaves only the subgroup `P.H`. -/
@[simp] theorem zero_smul_carrier (P : CosetProgression G) : (0 • P).carrier = (P.H : Set G) :=
  carrier_eq_of_len_zero fun i ↦ by simp

/-- Increasing the scaling factor enlarges the carrier. -/
theorem carrier_smul_mono (P : CosetProgression G) {a b : ℕ} (hab : a ≤ b) :
    (a • P).carrier ⊆ (b • P).carrier := by
  classical
  rw [(a • P).carrier_eq_add_symmetricGAP, (b • P).carrier_eq_add_symmetricGAP]
  exact Set.add_subset_add_left (Finset.coe_subset.2
    (symmetricGAP_mono P.gen fun i ↦ Nat.mul_le_mul_right (P.len i) hab))

/-- If `k • P` is proper for some `k ≥ 1`, then `P` is proper. -/
theorem IsProper.of_smul {P : CosetProgression G} {k : ℕ} (hk : 1 ≤ k) (hP : (k • P).IsProper) :
    P.IsProper := by
  rw [isProper_iff_isProperGAP] at hP ⊢
  exact hP.mono fun i ↦ Nat.le_mul_of_pos_left (P.len i) hk

/-- The sumset of two dilates `a • P` and `b • P` equals the carrier of `(a + b) • P`. -/
theorem carrier_smul_add_carrier_smul (P : CosetProgression G) (a b : ℕ) :
    (a • P).carrier + (b • P).carrier = ((a + b) • P).carrier := by
  classical
  rw [(a • P).carrier_eq_add_symmetricGAP, (b • P).carrier_eq_add_symmetricGAP,
    ((a + b) • P).carrier_eq_add_symmetricGAP, add_add_add_comm]
  simp only [smul_H, smul_gen, coe_add_coe, ← Finset.coe_add, symmetricGAP_add]
  rw [show (a • P).len + (b • P).len = ((a + b) • P).len from
    funext fun i ↦ (add_mul a b (P.len i)).symm]

/-- The sumset `P.carrier + P.carrier` equals `(2 • P).carrier`. -/
theorem carrier_add_carrier (P : CosetProgression G) : P.carrier + P.carrier = (2 • P).carrier := by
  simpa [one_smul] using P.carrier_smul_add_carrier_smul 1 1

/-- Sumset inclusion `P.carrier + P.carrier ⊆ (2 • P).carrier`. -/
theorem carrier_add_carrier_subset (P : CosetProgression G) :
    P.carrier + P.carrier ⊆ (2 • P).carrier := P.carrier_add_carrier.subset

/-- The difference set `(a • P).carrier - (b • P).carrier` equals `((a + b) • P).carrier`. -/
theorem carrier_smul_sub_carrier_smul (P : CosetProgression G) (a b : ℕ) :
    (a • P).carrier - (b • P).carrier = ((a + b) • P).carrier := by
  rw [sub_eq_add_neg, neg_carrier, carrier_smul_add_carrier_smul]

/-- The difference set `P.carrier - P.carrier` equals `(2 • P).carrier`. -/
theorem carrier_sub_carrier (P : CosetProgression G) : P.carrier - P.carrier = (2 • P).carrier := by
  simpa [one_smul] using P.carrier_smul_sub_carrier_smul 1 1

/-- **Doubling property**: dilating lengths by `k ≥ 1` multiplies cardinality by at most
`k ^ P.rank`, whether or not `P` is proper. -/
theorem ncard_carrier_smul_le (P : CosetProgression G) {k : ℕ} (hk : 1 ≤ k) :
    (k • P).carrier.ncard ≤ k ^ P.rank * P.carrier.ncard := by
  classical
  rw [(k • P).ncard_carrier_eq_mul_card_symmetricGAP, P.ncard_carrier_eq_mul_card_symmetricGAP]
  calc (P.H : Set G).ncard * #(symmetricGAP (fun i ↦ (P.gen i : G ⧸ P.H)) (k • P.len))
      ≤ (P.H : Set G).ncard *
          (k ^ Fintype.card (Fin P.rank) * #(symmetricGAP (fun i ↦ (P.gen i : G ⧸ P.H)) P.len)) :=
        Nat.mul_le_mul_left _ (card_symmetricGAP_smul_le_pow_mul_card _ P.len hk)
    _ = k ^ P.rank * ((P.H : Set G).ncard *
          #(symmetricGAP (fun i ↦ (P.gen i : G ⧸ P.H)) P.len)) := by
        rw [Fintype.card_fin, mul_left_comm]

/-- Sumset doubling bound: `(P.carrier + P.carrier).ncard ≤ 2 ^ P.rank * P.carrier.ncard`. -/
theorem ncard_carrier_add_carrier_le (P : CosetProgression G) :
    (P.carrier + P.carrier).ncard ≤ 2 ^ P.rank * P.carrier.ncard := by
  rw [carrier_add_carrier]
  exact P.ncard_carrier_smul_le one_le_two

/-! ### Images under additive homomorphisms -/

section Hom

variable {G' : Type*} [AddCommGroup G']

/-- The image of a coset progression under an additive homomorphism `f : G →+ G'`. -/
@[expose] def map (f : G →+ G') (P : CosetProgression G) : CosetProgression G' where
  H := P.H.map f
  finite_H := by rw [AddSubgroup.coe_map]; exact P.finite_H.image f
  rank := P.rank
  gen := f ∘ P.gen
  len := P.len

/-- The subgroup part of `P.map f` is `P.H.map f`. -/
@[simp] theorem map_H (f : G →+ G') (P : CosetProgression G) : (P.map f).H = P.H.map f := rfl

/-- Mapping preserves the rank. -/
@[simp] theorem map_rank (f : G →+ G') (P : CosetProgression G) : (P.map f).rank = P.rank := rfl

/-- Mapping composes `f` with the generators. -/
@[simp] theorem map_gen (f : G →+ G') (P : CosetProgression G) : (P.map f).gen = f ∘ P.gen := rfl

/-- Mapping preserves the lengths. -/
@[simp] theorem map_len (f : G →+ G') (P : CosetProgression G) : (P.map f).len = P.len := rfl

/-- The carrier of `P.map f` is the image `f '' P.carrier`. -/
theorem map_carrier (f : G →+ G') (P : CosetProgression G) :
    (P.map f).carrier = f '' P.carrier := by
  classical
  rw [(P.map f).carrier_eq_add_symmetricGAP, P.carrier_eq_add_symmetricGAP, Set.image_add,
    map_H, AddSubgroup.coe_map, ← Finset.coe_image, AddMonoidHom.image_symmetricGAP]
  rfl

/-- Mapping commutes with scaling of lengths. -/
theorem map_smul (f : G →+ G') (k : ℕ) (P : CosetProgression G) :
    (k • P).map f = k • (P.map f) := rfl

/-- Mapping by the identity homomorphism leaves a coset progression unchanged. -/
@[simp] theorem map_id (P : CosetProgression G) : P.map (AddMonoidHom.id G) = P := by
  cases P
  simp [map]

/-- Mapping is functorial with respect to composition of additive homomorphisms. -/
theorem map_comp {G'' : Type*} [AddCommGroup G''] (g : G' →+ G'') (f : G →+ G')
    (P : CosetProgression G) : (P.map f).map g = P.map (g.comp f) := by
  cases P
  simp [map, AddSubgroup.map_map, Function.comp_def]

/-- An additive homomorphism injective on `P.carrier` preserves properness and rank. -/
theorem IsProper.map_of_injOn {P : CosetProgression G} (hP : P.IsProper)
    {f : G →+ G'} (hf : Set.InjOn f P.carrier) : (P.map f).IsProper := by
  rw [← ncard_carrier_eq_iff, map_carrier, hf.ncard_image, map_H, AddSubgroup.coe_map,
    (hf.mono P.subgroup_subset_carrier).ncard_image, map_len]
  exact hP.ncard_carrier

/-- An injective additive homomorphism maps a proper coset progression to a proper coset
progression of the same rank. -/
theorem IsProper.map {P : CosetProgression G} (hP : P.IsProper)
    {f : G →+ G'} (hf : Function.Injective f) : (P.map f).IsProper :=
  hP.map_of_injOn hf.injOn

end Hom

/-! ### Freiman 2-homomorphisms and Freiman 2-isomorphisms -/

section Freiman

variable {G' : Type*} [AddCommGroup G']

private theorem freimanHom_add_sub_zero {M : Type*} [AddCommMonoid M] {A : Set M} {B : Set G'}
    {φ : M → G'} (hφ : IsAddFreimanHom 2 A B φ) (h0 : (0 : M) ∈ A) {x y : M}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x + y ∈ A) :
    φ (x + y) - φ 0 = (φ x - φ 0) + (φ y - φ 0) := by
  have h := hφ.add_eq_add hxy h0 hx hy (add_zero (x + y))
  rw [eq_sub_of_add_eq h]
  abel

private theorem freimanHom_neg_sub_zero {A : Set G} {B : Set G'} {φ : G → G'}
    (hφ : IsAddFreimanHom 2 A B φ) (h0 : (0 : G) ∈ A) {x : G}
    (hx : x ∈ A) (hneg : -x ∈ A) : φ (-x) - φ 0 = -(φ x - φ 0) := by
  have h := hφ.add_eq_add hx hneg h0 h0 (by simp)
  rw [eq_sub_of_add_eq' h]
  abel

/-- The additive homomorphism `P.H →+ G'` sending `h ↦ φ h - φ 0` induced by a Freiman
2-homomorphism `φ` on `P.carrier`. -/
@[expose] def subgroupHomOfFreimanHom {B : Set G'} {φ : G → G'} (P : CosetProgression G)
    (hφ : IsAddFreimanHom 2 P.carrier B φ) : P.H →+ G' where
  toFun h := φ h.val - φ 0
  map_zero' := sub_self (φ 0)
  map_add' h₁ h₂ := by
    have h := hφ.add_eq_add (P.mem_carrier_of_mem_H (P.H.add_mem h₁.prop h₂.prop))
      P.zero_mem_carrier (P.mem_carrier_of_mem_H h₁.prop) (P.mem_carrier_of_mem_H h₂.prop)
      (add_zero _)
    rw [AddSubgroup.coe_add, eq_sub_of_add_eq h]
    abel

/-- Evaluation of `subgroupHomOfFreimanHom` at an element of `P.H`. -/
@[simp] theorem subgroupHomOfFreimanHom_apply {B : Set G'} {φ : G → G'} (P : CosetProgression G)
    (hφ : IsAddFreimanHom 2 P.carrier B φ) (h : P.H) :
    P.subgroupHomOfFreimanHom hφ h = φ h - φ 0 := rfl

/-- The range of `subgroupHomOfFreimanHom` as a set is `(fun x ↦ φ x - φ 0) '' P.H`. -/
theorem range_subgroupHomOfFreimanHom_coe {B : Set G'} {φ : G → G'} (P : CosetProgression G)
    (hφ : IsAddFreimanHom 2 P.carrier B φ) :
    ((P.subgroupHomOfFreimanHom hφ).range : Set G') =
      (fun x ↦ φ x - φ 0) '' (P.H : Set G) := by
  ext y
  simp [subgroupHomOfFreimanHom, Set.mem_image]

private theorem sum_zsmul_finset_mem_carrier (P : CosetProgression G) (s : Finset (Fin P.rank))
    {n : Fin P.rank → ℤ} (hn : ∀ i ∈ s, |n i| ≤ P.len i) :
    ∑ i ∈ s, n i • P.gen i ∈ P.carrier := by
  have hmem := P.sum_zsmul_mem_carrier (n := fun i ↦ if i ∈ s then n i else 0) fun i ↦ by
    split_ifs with hi
    · exact hn i hi
    · simp
  have hsum : ∑ i : Fin P.rank, (if i ∈ s then n i else 0) • P.gen i =
      ∑ i ∈ s, n i • P.gen i := by
    simp
  exact hsum ▸ hmem

private theorem freimanHom_zsmul_gen {B : Set G'} {φ : G → G'} {P : CosetProgression G}
    (hφ : IsAddFreimanHom 2 P.carrier B φ) {i : Fin P.rank} {k : ℤ} (hk : |k| ≤ P.len i) :
    φ (k • P.gen i) - φ 0 = k • (φ (P.gen i) - φ 0) := by
  have hmem (m : ℕ) (hm : m ≤ P.len i) : m • P.gen i ∈ P.carrier := by
    rw [← natCast_zsmul]
    exact P.zsmul_gen_mem_carrier (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hm)
  have hnat (m : ℕ) (hm : m ≤ P.len i) : φ (m • P.gen i) - φ 0 = m • (φ (P.gen i) - φ 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [succ_nsmul, freimanHom_add_sub_zero hφ P.zero_mem_carrier (hmem m (Nat.le_of_succ_le hm))
        (P.gen_mem_carrier (by omega)) (by rw [← succ_nsmul]; exact hmem (m + 1) hm),
        ih (Nat.le_of_succ_le hm), succ_nsmul]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have hm : m ≤ P.len i := by rw [abs_of_nonneg (Int.natCast_nonneg _)] at hk; exact_mod_cast hk
    simpa using hnat m hm
  · have hm : m ≤ P.len i := by
      rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)] at hk
      exact_mod_cast hk
    have hm_mem : (m : ℤ) • P.gen i ∈ P.carrier := by simpa using hmem m hm
    rw [neg_smul, freimanHom_neg_sub_zero hφ P.zero_mem_carrier hm_mem
      (neg_mem_carrier_iff.2 hm_mem)]
    simpa [neg_smul] using congrArg Neg.neg (hnat m hm)

/-- A Freiman 2-homomorphism on `P.carrier` is linear on the progression box after subtracting
`φ 0`. -/
theorem freimanHom_sum_zsmul {B : Set G'} {φ : G → G'} {P : CosetProgression G}
    (hφ : IsAddFreimanHom 2 P.carrier B φ) {n : Fin P.rank → ℤ}
    (hn : ∀ i, |n i| ≤ P.len i) :
    φ (∑ i, n i • P.gen i) - φ 0 = ∑ i, n i • (φ (P.gen i) - φ 0) := by
  suffices h : ∀ s : Finset (Fin P.rank), (∀ i ∈ s, |n i| ≤ P.len i) →
      φ (∑ i ∈ s, n i • P.gen i) - φ 0 = ∑ i ∈ s, n i • (φ (P.gen i) - φ 0) from
    h Finset.univ fun i _ ↦ hn i
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert j s hj ih =>
    intro hjs
    have hj_bound : |n j| ≤ P.len j := hjs j (mem_insert_self j s)
    have hs_bound : ∀ i ∈ s, |n i| ≤ P.len i := fun i hi ↦ hjs i (mem_insert_of_mem hi)
    rw [sum_insert hj, sum_insert hj,
      freimanHom_add_sub_zero hφ P.zero_mem_carrier (P.zsmul_gen_mem_carrier hj_bound)
        (P.sum_zsmul_finset_mem_carrier s hs_bound)
        (by rw [← sum_insert (f := fun i ↦ n i • P.gen i) hj]
            exact P.sum_zsmul_finset_mem_carrier (insert j s) hjs),
      freimanHom_zsmul_gen hφ hj_bound, ih hs_bound]

/-- **Affinity of Freiman 2-homomorphisms on coset progressions**: for every `h ∈ P.H` and every
coefficient vector `n` in the box,
`φ (h + ∑ i, n i • P.gen i) = φ 0 + ((φ h - φ 0) + ∑ i, n i • (φ (P.gen i) - φ 0))`. -/
theorem freimanHom_apply_add_sum_zsmul {B : Set G'} {φ : G → G'} {P : CosetProgression G}
    (hφ : IsAddFreimanHom 2 P.carrier B φ) {h : G} (hh : h ∈ P.H)
    {n : Fin P.rank → ℤ} (hn : ∀ i, |n i| ≤ P.len i) :
    φ (h + ∑ i, n i • P.gen i) =
      φ 0 + ((φ h - φ 0) + ∑ i, n i • (φ (P.gen i) - φ 0)) := by
  have hsub := freimanHom_add_sub_zero hφ P.zero_mem_carrier (P.mem_carrier_of_mem_H hh)
    (P.sum_zsmul_mem_carrier hn) (P.add_sum_zsmul_mem_carrier hh hn)
  rw [P.freimanHom_sum_zsmul hφ hn] at hsub
  rw [← hsub]
  abel

/-- The coset progression in `G'` induced by a Freiman 2-homomorphism `φ` on `P.carrier`. -/
@[expose] def mapFreimanHom {B : Set G'} {φ : G → G'} (P : CosetProgression G)
    (hφ : IsAddFreimanHom 2 P.carrier B φ) : CosetProgression G' where
  H := (P.subgroupHomOfFreimanHom hφ).range
  finite_H := by rw [P.range_subgroupHomOfFreimanHom_coe hφ]; exact P.finite_H.image _
  rank := P.rank
  gen := fun i ↦ φ (P.gen i) - φ 0
  len := P.len

/-- The subgroup part of `P.mapFreimanHom hφ` is `(P.subgroupHomOfFreimanHom hφ).range`. -/
@[simp] theorem mapFreimanHom_H {B : Set G'} {φ : G → G'} (P : CosetProgression G)
    (hφ : IsAddFreimanHom 2 P.carrier B φ) :
    (P.mapFreimanHom hφ).H = (P.subgroupHomOfFreimanHom hφ).range := rfl

/-- `mapFreimanHom` preserves the rank. -/
@[simp] theorem mapFreimanHom_rank {B : Set G'} {φ : G → G'} (P : CosetProgression G)
    (hφ : IsAddFreimanHom 2 P.carrier B φ) : (P.mapFreimanHom hφ).rank = P.rank := rfl

/-- The `i`-th generator of `P.mapFreimanHom hφ` is `φ (P.gen i) - φ 0`. -/
@[simp] theorem mapFreimanHom_gen {B : Set G'} {φ : G → G'} (P : CosetProgression G)
    (hφ : IsAddFreimanHom 2 P.carrier B φ) (i : Fin P.rank) :
    (P.mapFreimanHom hφ).gen i = φ (P.gen i) - φ 0 := rfl

/-- `mapFreimanHom` preserves the lengths. -/
@[simp] theorem mapFreimanHom_len {B : Set G'} {φ : G → G'} (P : CosetProgression G)
    (hφ : IsAddFreimanHom 2 P.carrier B φ) : (P.mapFreimanHom hφ).len = P.len := rfl

/-- Under a Freiman 2-homomorphism `φ` on `P.carrier`, `P.H` maps to a coset of
`(P.mapFreimanHom hφ).H`. -/
theorem image_subgroup_eq_vadd_mapFreimanHom_H {B : Set G'} {φ : G → G'} (P : CosetProgression G)
    (hφ : IsAddFreimanHom 2 P.carrier B φ) :
    φ '' (P.H : Set G) = φ 0 +ᵥ ((P.mapFreimanHom hφ).H : Set G') := by
  ext y
  simp only [Set.mem_image, Set.mem_vadd_set, SetLike.mem_coe, mapFreimanHom_H,
    P.range_subgroupHomOfFreimanHom_coe hφ, vadd_eq_add]
  exact ⟨fun ⟨h, hh, hy⟩ ↦ ⟨φ h - φ 0, ⟨h, hh, rfl⟩, by rw [← hy]; abel⟩,
    fun ⟨_, ⟨h, hh, rfl⟩, hy⟩ ↦ ⟨h, hh, by rw [← hy]; abel⟩⟩

/-- Under a Freiman 2-homomorphism `φ` on `P.carrier`, `φ '' P.carrier` is the translate by `φ 0`
of `(P.mapFreimanHom hφ).carrier`. -/
theorem image_carrier_eq_vadd_mapFreimanHom {B : Set G'} {φ : G → G'} (P : CosetProgression G)
    (hφ : IsAddFreimanHom 2 P.carrier B φ) :
    φ '' P.carrier = φ 0 +ᵥ (P.mapFreimanHom hφ).carrier := by
  ext y
  simp only [Set.mem_image, Set.mem_vadd_set, mem_carrier_iff, vadd_eq_add]
  refine ⟨fun ⟨_, ⟨h, hh, n, hn, rfl⟩, hy⟩ ↦ ⟨(φ h - φ 0) + ∑ i, n i • (φ (P.gen i) - φ 0),
      ⟨φ h - φ 0, ⟨⟨h, hh⟩, rfl⟩, n, hn, rfl⟩,
      hy ▸ (P.freimanHom_apply_add_sum_zsmul hφ hh hn).symm⟩,
    fun ⟨_, ⟨_, ⟨⟨h, hh⟩, rfl⟩, (n : Fin P.rank → ℤ), hn, rfl⟩, hy⟩ ↦
      ⟨h + ∑ i, n i • P.gen i, ⟨h, hh, n, hn, rfl⟩,
        (P.freimanHom_apply_add_sum_zsmul hφ hh hn).trans hy⟩⟩

/-- If `φ 0 = 0`, then `φ '' P.carrier` equals `(P.mapFreimanHom hφ).carrier` with no shift. -/
theorem image_carrier_eq_mapFreimanHom_of_map_zero {B : Set G'} {φ : G → G'}
    (P : CosetProgression G) (hφ : IsAddFreimanHom 2 P.carrier B φ) (h0 : φ 0 = 0) :
    φ '' P.carrier = (P.mapFreimanHom hφ).carrier := by
  rw [P.image_carrier_eq_vadd_mapFreimanHom hφ, h0, zero_vadd]

/-- A Freiman 2-homomorphism injective on `P.carrier` preserves carrier cardinality. -/
theorem ncard_mapFreimanHom_carrier_of_injOn {B : Set G'} {φ : G → G'} (P : CosetProgression G)
    (hφ : IsAddFreimanHom 2 P.carrier B φ) (hinj : Set.InjOn φ P.carrier) :
    (P.mapFreimanHom hφ).carrier.ncard = P.carrier.ncard := by
  have h1 : (φ 0 +ᵥ (P.mapFreimanHom hφ).carrier).ncard = P.carrier.ncard :=
    P.image_carrier_eq_vadd_mapFreimanHom hφ ▸ hinj.ncard_image
  exact (Set.ncard_image_of_injective _ (add_right_injective (φ 0))).symm.trans h1

/-- If `P` is proper and `φ` is a Freiman 2-homomorphism injective on `P.carrier`, then
`P.mapFreimanHom hφ` is proper. -/
theorem IsProper.mapFreimanHom {B : Set G'} {φ : G → G'} {P : CosetProgression G}
    (hP : P.IsProper) (hφ : IsAddFreimanHom 2 P.carrier B φ) (hinj : Set.InjOn φ P.carrier) :
    (P.mapFreimanHom hφ).IsProper := by
  have hH : ((P.mapFreimanHom hφ).H : Set G').ncard = (P.H : Set G).ncard := by
    rw [mapFreimanHom_H, P.range_subgroupHomOfFreimanHom_coe hφ]
    exact ((sub_left_injective (b := φ 0)).injOn.comp (hinj.mono P.subgroup_subset_carrier)
      (Set.mapsTo_image _ _)).ncard_image
  rw [← ncard_carrier_eq_iff, P.ncard_mapFreimanHom_carrier_of_injOn hφ hinj, hH,
    mapFreimanHom_len]
  exact hP.ncard_carrier

/-- If `P` is proper and `φ` is a Freiman 2-isomorphism on `P.carrier`, then
`P.mapFreimanHom hφ.isAddFreimanHom` is proper. -/
theorem IsProper.mapFreimanIso {B : Set G'} {φ : G → G'} {P : CosetProgression G}
    (hP : P.IsProper) (hφ : IsAddFreimanIso 2 P.carrier B φ) :
    (P.mapFreimanHom hφ.isAddFreimanHom).IsProper :=
  hP.mapFreimanHom hφ.isAddFreimanHom hφ.bijOn.injOn

/-- The target `B` of a Freiman 2-isomorphism on `P.carrier` is a translate of
`(P.mapFreimanHom hφ.isAddFreimanHom).carrier`. -/
theorem isAddFreimanIso_target_eq_vadd {B : Set G'} {φ : G → G'} (P : CosetProgression G)
    (hφ : IsAddFreimanIso 2 P.carrier B φ) :
    B = φ 0 +ᵥ (P.mapFreimanHom hφ.isAddFreimanHom).carrier :=
  hφ.bijOn.image_eq.symm.trans (P.image_carrier_eq_vadd_mapFreimanHom hφ.isAddFreimanHom)

/-- **Freiman 2-isomorphism image of a proper coset progression**: the image `B` of a proper coset
progression `P` under a Freiman 2-isomorphism `φ` is a translate `φ 0 +ᵥ Q.carrier` of the carrier
of a proper coset progression `Q` of the same rank and cardinality, with `P.H` sent to the coset
`φ 0 +ᵥ Q.H`. -/
theorem exists_cosetProgression_of_isAddFreimanIso {B : Set G'} {φ : G → G'}
    {P : CosetProgression G} (hP : P.IsProper) (hφ : IsAddFreimanIso 2 P.carrier B φ) :
    ∃ Q : CosetProgression G', Q.IsProper ∧ Q.rank = P.rank ∧
      B = φ 0 +ᵥ Q.carrier ∧ φ '' (P.H : Set G) = φ 0 +ᵥ (Q.H : Set G') ∧
      Q.carrier.ncard = P.carrier.ncard :=
  ⟨P.mapFreimanHom hφ.isAddFreimanHom, hP.mapFreimanIso hφ, rfl,
    P.isAddFreimanIso_target_eq_vadd hφ,
    P.image_subgroup_eq_vadd_mapFreimanHom_H hφ.isAddFreimanHom,
    P.ncard_mapFreimanHom_carrier_of_injOn hφ.isAddFreimanHom hφ.bijOn.injOn⟩

/-- **Origin-preserving Freiman 2-isomorphism image**: if `φ 0 = 0`, the image `B` of a proper
coset progression `P` under a Freiman 2-isomorphism `φ` is the carrier `Q.carrier` of a proper
coset progression `Q` of the same rank and cardinality, with `φ '' P.H = Q.H`. -/
theorem exists_cosetProgression_of_isAddFreimanIso_of_map_zero {B : Set G'} {φ : G → G'}
    {P : CosetProgression G} (hP : P.IsProper) (hφ : IsAddFreimanIso 2 P.carrier B φ)
    (h0 : φ 0 = 0) :
    ∃ Q : CosetProgression G', Q.IsProper ∧ Q.rank = P.rank ∧
      B = Q.carrier ∧ φ '' (P.H : Set G) = (Q.H : Set G') ∧
      Q.carrier.ncard = P.carrier.ncard :=
  ⟨P.mapFreimanHom hφ.isAddFreimanHom, hP.mapFreimanIso hφ, rfl,
    (P.isAddFreimanIso_target_eq_vadd hφ).trans (by rw [h0, zero_vadd]),
    (P.image_subgroup_eq_vadd_mapFreimanHom_H hφ.isAddFreimanHom).trans (by rw [h0, zero_vadd]),
    P.ncard_mapFreimanHom_carrier_of_injOn hφ.isAddFreimanHom hφ.bijOn.injOn⟩

end Freiman

end CosetProgression

end TauCeti
