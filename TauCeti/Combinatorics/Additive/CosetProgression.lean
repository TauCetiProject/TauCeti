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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetric coset progressions

A *symmetric coset progression* `TauCeti.CosetProgression G` in an additive commutative group `G`
consists of a finite subgroup `H : AddSubgroup G`, a rank `rank : ℕ`, generators
`gen : Fin rank → G`, and lengths `len : Fin rank → ℕ`. Its carrier is
`H + {∑ i, n i • gen i | ∀ i, |n i| ≤ len i}` over `n : Fin rank → ℤ`, and it is *proper*
(`TauCeti.CosetProgression.IsProper`) when `n ↦ (∑ i, n i • gen i : G ⧸ H)` is injective on the box.

## Main definitions and results

* `TauCeti.CosetProgression`, `carrier`, `IsProper`, `map`, `mapFreimanHom`.
* `neg_carrier`: symmetry `-P.carrier = P.carrier`.
* `ncard_carrier_le`, `ncard_carrier_eq_iff`, `IsProper.ncard_carrier`:
  `P.carrier.ncard ≤ (P.H : Set G).ncard * ∏ i, (2 * P.len i + 1)`, with equality iff `P.IsProper`.
* `carrier_smul_add_carrier_smul`, `carrier_add_carrier`, `carrier_sub_carrier`,
  `ncard_carrier_smul_le`: `(a • P).carrier + (b • P).carrier = ((a + b) • P).carrier`,
  `P.carrier + P.carrier = P.carrier - P.carrier = (2 • P).carrier`, and the doubling bound
  `(k • P).carrier.ncard ≤ k ^ P.rank * P.carrier.ncard` for `1 ≤ k`.
* `IsProper.map`, `IsProper.map_of_injOn`: additive homomorphisms injective on `P.carrier` preserve
  properness and rank.
* `freimanHom_apply_add_sum_zsmul`, `exists_cosetProgression_of_isAddFreimanIso`,
  `exists_cosetProgression_of_isAddFreimanIso_of_map_zero`: every Freiman 2-homomorphism on
  `P.carrier` is affine on `P.carrier`, and a Freiman 2-isomorphism sends a proper coset
  progression to a translate of a proper coset progression of the same rank (equal to the carrier
  itself when `φ 0 = 0`), sending `P.H` to a coset of the image subgroup.
-/

public section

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

variable {G G' G'' : Type*} [AddCommGroup G] [AddCommGroup G'] [AddCommGroup G'']

/-- The underlying set of a coset progression. -/
@[expose] def carrier (P : CosetProgression G) : Set G :=
  (P.H : Set G) +
    {y | ∃ n : Fin P.rank → ℤ, (∀ i, |n i| ≤ P.len i) ∧ y = ∑ i, n i • P.gen i}

/-- A coset progression is proper when distinct coefficient vectors in the box give distinct
cosets of `H`. -/
@[expose] def IsProper (P : CosetProgression G) : Prop :=
  Set.InjOn (fun n : Fin P.rank → ℤ ↦ ((∑ i, n i • P.gen i : G) : G ⧸ P.H))
    {n | ∀ i, |n i| ≤ P.len i}

/-! ### Basic membership, finiteness, and symmetry -/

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
  let n : Fin P.rank → ℤ := Pi.single i k
  have hn : ∀ j : Fin P.rank, |n j| ≤ (P.len j : ℤ) := fun j ↦ by
    rcases eq_or_ne j i with rfl | hj
    · simpa [n] using hk
    · simp [n, Pi.single_eq_of_ne hj]
  have hsum : ∑ j, n j • P.gen j = k • P.gen i := by
    rw [Fintype.sum_eq_single i fun j hj ↦ by simp [n, Pi.single_eq_of_ne hj]]; simp [n]
  exact hsum ▸ P.sum_zsmul_mem_carrier hn

/-- Every generator `P.gen i` with positive length `1 ≤ P.len i` lies in `P.carrier`. -/
theorem gen_mem_carrier {P : CosetProgression G} {i : Fin P.rank} (hi : 1 ≤ P.len i) :
    P.gen i ∈ P.carrier := by
  simpa using P.zsmul_gen_mem_carrier (i := i) (k := 1) (by simpa using hi)

/-- A coset progression is invariant under negation at the element level. -/
@[simp] theorem neg_mem_carrier_iff {P : CosetProgression G} {x : G} :
    -x ∈ P.carrier ↔ x ∈ P.carrier := by
  suffices h : ∀ y, y ∈ P.carrier → -y ∈ P.carrier from ⟨fun hx ↦ by simpa using h _ hx, h x⟩
  intro y hy
  obtain ⟨h, hh, n, hn, rfl⟩ := mem_carrier_iff.1 hy
  refine mem_carrier_iff.2 ⟨-h, P.H.neg_mem hh, -n, fun i ↦ by simpa using hn i, ?_⟩
  simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]; abel

/-- **Symmetry**: a coset progression is invariant under negation, `-P.carrier = P.carrier`. -/
@[simp] theorem neg_carrier (P : CosetProgression G) : -P.carrier = P.carrier := by ext x; simp

/-- Translating `P.carrier` by an element of `P.H` stays inside `P.carrier`. -/
theorem add_mem_carrier_of_mem_H {P : CosetProgression G} {h x : G}
    (hh : h ∈ P.H) (hx : x ∈ P.carrier) : h + x ∈ P.carrier := by
  obtain ⟨h', hh', n, hn, rfl⟩ := mem_carrier_iff.1 hx
  exact add_assoc h h' _ ▸ P.add_sum_zsmul_mem_carrier (P.H.add_mem hh hh') hn

/-- Adding the subgroup part `P.H` leaves `P.carrier` unchanged. -/
@[simp] theorem subgroup_add_carrier (P : CosetProgression G) :
    (P.H : Set G) + P.carrier = P.carrier :=
  Set.Subset.antisymm (by rintro _ ⟨_, hh, _, hx, rfl⟩; exact P.add_mem_carrier_of_mem_H hh hx)
    fun x hx ↦ ⟨0, P.H.zero_mem, x, hx, zero_add x⟩

/-- A coset progression of rank `0` has carrier equal to its subgroup `P.H`. -/
theorem carrier_eq_of_rank_zero {P : CosetProgression G} (h : P.rank = 0) :
    P.carrier = (P.H : Set G) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) P.subgroup_subset_carrier
  obtain ⟨a, ha, n, _, rfl⟩ := mem_carrier_iff.1 hx
  have hsum : ∑ i, n i • P.gen i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ (Nat.not_lt_zero i.val (h ▸ i.isLt)).elim
  simpa [hsum] using ha

/-- Every coset progression of rank `0` is proper. -/
theorem isProper_of_rank_zero {P : CosetProgression G} (h : P.rank = 0) : P.IsProper :=
  fun _ _ _ _ _ ↦ funext fun i ↦ (Nat.not_lt_zero i.val (h ▸ i.isLt)).elim

/-- A coset progression with all lengths zero has carrier equal to `P.H`. -/
theorem carrier_eq_of_len_zero {P : CosetProgression G} (h : ∀ i, P.len i = 0) :
    P.carrier = (P.H : Set G) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) P.subgroup_subset_carrier
  obtain ⟨a, ha, n, hn, rfl⟩ := mem_carrier_iff.1 hx
  have hn0 : ∀ i, n i = 0 := fun i ↦ abs_nonpos_iff.1 (by simpa [h i] using hn i)
  simpa [hn0] using ha

/-- Every coset progression with all lengths zero is proper. -/
theorem isProper_of_len_zero {P : CosetProgression G} (h : ∀ i, P.len i = 0) : P.IsProper := by
  intro n hn m hm _; ext i
  have h1 : n i = 0 := abs_nonpos_iff.1 (by simpa [h i] using hn i)
  have h2 : m i = 0 := abs_nonpos_iff.1 (by simpa [h i] using hm i)
  rw [h1, h2]

/-! ### Properness characterizations and cardinality -/

private theorem coe_Icc_eq_box {r : ℕ} (N : Fin r → ℕ) :
    ((Finset.Icc (fun i ↦ -(N i : ℤ)) (fun i ↦ (N i : ℤ)) : Finset (Fin r → ℤ)) :
        Set (Fin r → ℤ)) =
      {n | ∀ i, |n i| ≤ (N i : ℤ)} := by
  ext n; simp [Pi.le_def, abs_le, forall_and]

private theorem finite_box {r : ℕ} (N : Fin r → ℕ) :
    ({n : Fin r → ℤ | ∀ i, |n i| ≤ (N i : ℤ)}).Finite := by
  rw [← coe_Icc_eq_box]; exact Finset.finite_toSet _

private theorem ncard_box {r : ℕ} (N : Fin r → ℕ) :
    ({n : Fin r → ℤ | ∀ i, |n i| ≤ (N i : ℤ)}).ncard = ∏ i, (2 * N i + 1) := by
  rw [← coe_Icc_eq_box, Set.ncard_coe_finset, Pi.card_Icc]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Int.card_Icc]; omega

private theorem carrier_eq_image_prod (P : CosetProgression G) :
    P.carrier =
      (fun p : G × (Fin P.rank → ℤ) ↦ p.fst + ∑ i, p.snd i • P.gen i) ''
        ((P.H : Set G) ×ˢ {n | ∀ i, |n i| ≤ (P.len i : ℤ)}) := by
  ext x
  simp only [mem_carrier_iff, Set.mem_image, Set.mem_prod, SetLike.mem_coe, Set.mem_ofPred_eq,
    Prod.exists]
  exact ⟨fun ⟨h, hh, n, hn, hx⟩ ↦ ⟨h, n, ⟨hh, hn⟩, hx⟩,
    fun ⟨h, n, ⟨hh, hn⟩, hx⟩ ↦ ⟨h, hh, n, hn, hx⟩⟩

/-- The carrier of every coset progression is finite. -/
theorem carrier_finite (P : CosetProgression G) : P.carrier.Finite :=
  carrier_eq_image_prod P ▸ (P.finite_H.prod (finite_box P.len)).image _

private theorem quotient_mk_eq_iff {H : AddSubgroup G} {a b : G} :
    ((a : G) : G ⧸ H) = ((b : G) : G ⧸ H) ↔ a - b ∈ H := by
  rw [QuotientAddGroup.eq, ← H.neg_mem_iff]; simp [sub_eq_add_neg, add_comm]

/-- Properness in terms of differences of progression sums lying in `P.H`. -/
theorem isProper_iff_sub_mem_H (P : CosetProgression G) :
    P.IsProper ↔
      ∀ n : Fin P.rank → ℤ, (∀ i, |n i| ≤ P.len i) →
      ∀ m : Fin P.rank → ℤ, (∀ i, |m i| ≤ P.len i) →
        (∑ i, n i • P.gen i) - (∑ i, m i • P.gen i) ∈ P.H → n = m := by
  simp only [IsProper, Set.InjOn, Set.mem_ofPred_eq, quotient_mk_eq_iff]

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
      rw [h1]; exact P.H.sub_mem hp₂H hp₁H
    have hsnd : p₁.snd = p₂.snd := hP p₁.snd hp₁n p₂.snd hp₂n hsub
    have hfst : p₁.fst = p₂.fst := by
      dsimp only at heq; rw [hsnd] at heq; exact add_right_cancel heq
    exact Prod.ext hfst hsnd
  · intro hinj n hn m hm hsub
    have heq : ((∑ i, n i • P.gen i) - (∑ i, m i • P.gen i)) + ∑ i, m i • P.gen i =
        (0 : G) + ∑ i, n i • P.gen i := by abel
    exact (congr_arg Prod.snd
      (hinj (x₁ := ((∑ i, n i • P.gen i) - (∑ i, m i • P.gen i), m)) ⟨hsub, hm⟩
        (x₂ := (0, n)) ⟨P.H.zero_mem, hn⟩ heq)).symm

/-- Cardinality upper bound: `P.carrier.ncard ≤ (P.H : Set G).ncard * ∏ i, (2 * P.len i + 1)`. -/
theorem ncard_carrier_le (P : CosetProgression G) :
    P.carrier.ncard ≤ (P.H : Set G).ncard * ∏ i, (2 * P.len i + 1) := by
  rw [carrier_eq_image_prod, ← ncard_box, ← Set.ncard_prod]
  exact Set.ncard_image_le (P.finite_H.prod (finite_box P.len))

/-- Cardinality achieves `#H * ∏ i, (2 * len i + 1)` if and only if `P` is proper. -/
theorem ncard_carrier_eq_iff (P : CosetProgression G) :
    P.carrier.ncard = (P.H : Set G).ncard * ∏ i, (2 * P.len i + 1) ↔ P.IsProper := by
  rw [carrier_eq_image_prod, isProper_iff_injOn_prod, ← ncard_box, ← Set.ncard_prod,
    Set.ncard_image_iff (P.finite_H.prod (finite_box P.len))]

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

@[simp] theorem smul_H (k : ℕ) (P : CosetProgression G) : (k • P).H = P.H := rfl
@[simp] theorem smul_rank (k : ℕ) (P : CosetProgression G) : (k • P).rank = P.rank := rfl
@[simp] theorem smul_gen (k : ℕ) (P : CosetProgression G) : (k • P).gen = P.gen := rfl
@[simp] theorem smul_len (k : ℕ) (P : CosetProgression G) (i : Fin P.rank) :
    (k • P).len i = k * P.len i := rfl

/-- Scaling a coset progression by `0` leaves only the subgroup `P.H`. -/
@[simp] theorem zero_smul_carrier (P : CosetProgression G) : (0 • P).carrier = (P.H : Set G) :=
  carrier_eq_of_len_zero fun i ↦ by simp

/-- Increasing the scaling factor enlarges the carrier. -/
theorem carrier_smul_mono (P : CosetProgression G) {a b : ℕ} (hab : a ≤ b) :
    (a • P).carrier ⊆ (b • P).carrier := fun _ hx ↦ by
  obtain ⟨h, hh, n, hn, rfl⟩ := mem_carrier_iff.1 hx
  exact mem_carrier_iff.2 ⟨h, hh, n, fun i ↦ (hn i).trans
    (by exact_mod_cast Nat.mul_le_mul_right (P.len i) hab), rfl⟩

/-- If `k • P` is proper for some `k ≥ 1`, then `P` is proper. -/
theorem IsProper.of_smul {P : CosetProgression G} {k : ℕ} (hk : 1 ≤ k) (hP : (k • P).IsProper) :
    P.IsProper :=
  hP.mono (show {n : Fin P.rank → ℤ | ∀ i, |n i| ≤ (P.len i : ℤ)} ⊆
      {n | ∀ i, |n i| ≤ ((k • P).len i : ℤ)} from
    fun _ hn i ↦ (hn i).trans (by exact_mod_cast Nat.le_mul_of_pos_left (P.len i) hk))

/-- The sumset of two dilates `a • P` and `b • P` equals the carrier of `(a + b) • P`. -/
theorem carrier_smul_add_carrier_smul (P : CosetProgression G) (a b : ℕ) :
    (a • P).carrier + (b • P).carrier = ((a + b) • P).carrier := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, hx, _, hy, rfl⟩
    obtain ⟨h₁, hh₁, n, hn, rfl⟩ := mem_carrier_iff.1 hx
    obtain ⟨h₂, hh₂, m, hm, rfl⟩ := mem_carrier_iff.1 hy
    refine mem_carrier_iff.2 ⟨h₁ + h₂, P.H.add_mem hh₁ hh₂, n + m, fun i ↦ ?_, ?_⟩
    · calc |(n + m) i| ≤ |n i| + |m i| := abs_add_le _ _
        _ ≤ (a * P.len i : ℕ) + (b * P.len i : ℕ) := add_le_add (hn i) (hm i)
        _ = ((a + b) * P.len i : ℕ) := by push_cast; ring
    · change h₁ + h₂ + ∑ i : Fin P.rank, (n i + m i) • P.gen i =
        (h₁ + ∑ i : Fin P.rank, n i • P.gen i) + (h₂ + ∑ i : Fin P.rank, m i • P.gen i)
      simp only [add_smul, Finset.sum_add_distrib]; abel
  · intro x hx
    obtain ⟨h, hh, (z : Fin P.rank → ℤ), hz, rfl⟩ := mem_carrier_iff.1 hx
    let u : Fin P.rank → ℤ := fun i ↦ max (-(a * P.len i : ℤ)) (z i - b * P.len i)
    have hbounds (i : Fin P.rank) :
        |u i| ≤ ((a • P).len i : ℤ) ∧ |z i - u i| ≤ ((b • P).len i : ℤ) := by
      have hzi := abs_le.1 (hz i)
      have hA : (0 : ℤ) ≤ (a : ℤ) * P.len i := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hB : (0 : ℤ) ≤ (b : ℤ) * P.len i := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      simp only [smul_len, Nat.cast_mul, Nat.cast_add, add_mul] at hzi ⊢
      simp only [u, abs_le]; omega
    refine ⟨h + ∑ i, u i • P.gen i,
      (a • P).add_sum_zsmul_mem_carrier hh (fun i ↦ (hbounds i).left),
      ∑ i, (z i - u i) • P.gen i,
      (b • P).sum_zsmul_mem_carrier (fun i ↦ (hbounds i).right), ?_⟩
    change h + ∑ i : Fin P.rank, u i • P.gen i + ∑ i : Fin P.rank, (z i - u i) • P.gen i =
      h + ∑ i : Fin P.rank, z i • P.gen i
    simp only [sub_smul, Finset.sum_sub_distrib]; abel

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

private theorem exists_abs_sub_two_mul_sub_mul_le (n q : ℕ) (z : ℤ)
    (hz : |z| ≤ ((q : ℤ) + 1) * n) :
    ∃ j : Fin (q + 1), |z - (2 * (j : ℕ) - q : ℤ) * n| ≤ n := by
  induction q generalizing z with
  | zero => exact ⟨0, by simpa using hz⟩
  | succ q ih =>
    rw [abs_le] at hz; push_cast at hz
    by_cases h : z ≤ (q : ℤ) * n
    · obtain ⟨j, hj⟩ := ih (z + n) (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
      refine ⟨j.castSucc, ?_⟩
      rw [Fin.val_castSucc]; convert hj using 2; push_cast; ring
    · refine ⟨Fin.last (q + 1), abs_le.2 ?_⟩
      simp only [Fin.val_last]; push_cast; constructor <;> nlinarith

/-- **Doubling property**: dilating lengths by `k ≥ 1` multiplies cardinality by at most
`k ^ P.rank`, whether or not `P` is proper. -/
theorem ncard_carrier_smul_le (P : CosetProgression G) {k : ℕ} (hk : 1 ≤ k) :
    (k • P).carrier.ncard ≤ k ^ P.rank * P.carrier.ncard := by
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
  let shift (j : Fin P.rank → Fin (q + 1)) (i : Fin P.rank) : ℤ :=
    (2 * (j i : ℕ) - q : ℤ) * P.len i
  let f : (Fin P.rank → Fin (q + 1)) × G → G :=
    fun p ↦ (∑ i, shift p.fst i • P.gen i) + p.snd
  have hcov : ((q + 1) • P).carrier ⊆ f '' (Set.univ ×ˢ P.carrier) := by
    intro x hx
    obtain ⟨h, hh, (z : Fin P.rank → ℤ), hz, rfl⟩ := mem_carrier_iff.1 hx
    have hbound : ∀ i, |z i| ≤ ((q : ℤ) + 1) * P.len i := fun i ↦ by
      simpa [smul_len, Nat.cast_mul, Nat.cast_add] using hz i
    choose j hj using fun i ↦ exists_abs_sub_two_mul_sub_mul_le (P.len i) q (z i) (hbound i)
    refine ⟨(j, h + ∑ i, (z i - shift j i) • P.gen i),
      ⟨Set.mem_univ j, P.add_sum_zsmul_mem_carrier hh hj⟩, ?_⟩
    change (∑ i : Fin P.rank, shift j i • P.gen i) +
        (h + ∑ i : Fin P.rank, (z i - shift j i) • P.gen i) =
      h + ∑ i : Fin P.rank, z i • P.gen i
    simp only [sub_smul, Finset.sum_sub_distrib]; abel
  have hfin : ((Set.univ : Set (Fin P.rank → Fin (q + 1))) ×ˢ P.carrier).Finite :=
    Set.finite_univ.prod P.carrier_finite
  refine (Set.ncard_le_ncard hcov (hfin.image f)).trans ((Set.ncard_image_le hfin).trans_eq ?_)
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_fun, Nat.card_fin, Nat.card_fin]

/-- Sumset doubling bound: `(P.carrier + P.carrier).ncard ≤ 2 ^ P.rank * P.carrier.ncard`. -/
theorem ncard_carrier_add_carrier_le (P : CosetProgression G) :
    (P.carrier + P.carrier).ncard ≤ 2 ^ P.rank * P.carrier.ncard := by
  rw [carrier_add_carrier]; exact P.ncard_carrier_smul_le one_le_two

/-! ### Images under additive homomorphisms -/

/-- The image of a coset progression under an additive homomorphism `f : G →+ G'`. -/
@[expose] def map (f : G →+ G') (P : CosetProgression G) : CosetProgression G' where
  H := P.H.map f
  finite_H := by rw [AddSubgroup.coe_map]; exact P.finite_H.image f
  rank := P.rank
  gen := f ∘ P.gen
  len := P.len

@[simp] theorem map_H (f : G →+ G') (P : CosetProgression G) : (P.map f).H = P.H.map f := rfl
@[simp] theorem map_rank (f : G →+ G') (P : CosetProgression G) : (P.map f).rank = P.rank := rfl
@[simp] theorem map_gen (f : G →+ G') (P : CosetProgression G) : (P.map f).gen = f ∘ P.gen := rfl
@[simp] theorem map_len (f : G →+ G') (P : CosetProgression G) : (P.map f).len = P.len := rfl

/-- The carrier of `P.map f` is the image `f '' P.carrier`. -/
theorem map_carrier (f : G →+ G') (P : CosetProgression G) :
    (P.map f).carrier = f '' P.carrier := by
  ext y; simp only [mem_carrier_iff, Set.mem_image, map_H, AddSubgroup.mem_map]
  refine ⟨fun ⟨_, ⟨h, hh, rfl⟩, (n : Fin P.rank → ℤ), hn, hy⟩ ↦
      ⟨h + ∑ i, n i • P.gen i, ⟨h, hh, n, hn, rfl⟩, ?_⟩,
    fun ⟨_, ⟨h, hh, n, hn, rfl⟩, hy⟩ ↦ ⟨f h, ⟨h, hh, rfl⟩, n, hn, ?_⟩⟩
  · rw [← hy]; change f (h + ∑ i : Fin P.rank, n i • P.gen i) = f h + ∑ i, n i • f (P.gen i)
    simp [map_add, map_sum, map_zsmul]
  · rw [← hy]; change f h + ∑ i : Fin P.rank, n i • f (P.gen i) = f (h + ∑ i, n i • P.gen i)
    simp [map_add, map_sum, map_zsmul]

/-- Mapping commutes with scaling of lengths. -/
theorem map_smul (f : G →+ G') (k : ℕ) (P : CosetProgression G) :
    (k • P).map f = k • (P.map f) := rfl

/-- Mapping by the identity homomorphism leaves a coset progression unchanged. -/
@[simp] theorem map_id (P : CosetProgression G) : P.map (AddMonoidHom.id G) = P := by
  cases P; simp [map]

/-- Mapping is functorial with respect to composition of additive homomorphisms. -/
theorem map_comp (g : G' →+ G'') (f : G →+ G') (P : CosetProgression G) :
    (P.map f).map g = P.map (g.comp f) := by
  cases P; simp [map, AddSubgroup.map_map, Function.comp_def]

/-- An additive homomorphism injective on `P.carrier` preserves properness and rank. -/
theorem IsProper.map_of_injOn {P : CosetProgression G} (hP : P.IsProper)
    {f : G →+ G'} (hf : Set.InjOn f P.carrier) : (P.map f).IsProper := by
  rw [isProper_iff_sub_mem_H] at hP ⊢
  intro (n : Fin P.rank → ℤ) hn (m : Fin P.rank → ℤ) hm hsub
  obtain ⟨h, hh, heq⟩ := (AddSubgroup.mem_map).1 hsub
  have hf_eq : f (h + ∑ i, m i • P.gen i) = f (∑ i, n i • P.gen i) := by
    have heq' : f h = (∑ i : Fin P.rank, n i • f (P.gen i)) -
        (∑ i : Fin P.rank, m i • f (P.gen i)) := heq
    simp only [map_add, map_sum, map_zsmul]; rw [heq']; abel
  have heqG := hf (P.add_sum_zsmul_mem_carrier hh hm) (P.sum_zsmul_mem_carrier hn) hf_eq
  have hsubG : (∑ i, n i • P.gen i) - (∑ i, m i • P.gen i) = h := by rw [← heqG]; abel
  exact hP n hn m hm (hsubG ▸ hh)

/-- An injective additive homomorphism maps a proper coset progression to a proper coset
progression of the same rank. -/
theorem IsProper.map {P : CosetProgression G} (hP : P.IsProper)
    {f : G →+ G'} (hf : Function.Injective f) : (P.map f).IsProper :=
  hP.map_of_injOn hf.injOn

/-! ### Freiman 2-homomorphisms and Freiman 2-isomorphisms -/

/-- Centered additivity of a Freiman 2-homomorphism on `P.carrier`. -/
theorem freimanHom_add_sub_zero {B : Set G'} {φ : G → G'} {P : CosetProgression G}
    (hφ : IsAddFreimanHom 2 P.carrier B φ) {x y : G}
    (hx : x ∈ P.carrier) (hy : y ∈ P.carrier) (hxy : x + y ∈ P.carrier) :
    φ (x + y) - φ 0 = (φ x - φ 0) + (φ y - φ 0) := by
  have h := hφ.add_eq_add hxy P.zero_mem_carrier hx hy (add_zero (x + y))
  rw [eq_sub_of_add_eq h]; abel

/-- Centered oddness of a Freiman 2-homomorphism on `P.carrier`. -/
theorem freimanHom_neg_sub_zero {B : Set G'} {φ : G → G'} {P : CosetProgression G}
    (hφ : IsAddFreimanHom 2 P.carrier B φ) {x : G} (hx : x ∈ P.carrier) :
    φ (-x) - φ 0 = -(φ x - φ 0) := by
  have h := P.freimanHom_add_sub_zero hφ hx (neg_mem_carrier_iff.2 hx)
    (by rw [add_neg_cancel]; exact P.zero_mem_carrier)
  rw [add_neg_cancel, sub_self] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- The additive homomorphism `P.H →+ G'` sending `h ↦ φ h - φ 0` induced by a Freiman
2-homomorphism `φ` on `P.carrier`. -/
@[expose] def subgroupHomOfFreimanHom {B : Set G'} {φ : G → G'} (P : CosetProgression G)
    (hφ : IsAddFreimanHom 2 P.carrier B φ) : P.H →+ G' where
  toFun h := φ h.val - φ 0
  map_zero' := sub_self (φ 0)
  map_add' h₁ h₂ := P.freimanHom_add_sub_zero hφ
    (P.mem_carrier_of_mem_H h₁.prop) (P.mem_carrier_of_mem_H h₂.prop)
    (P.mem_carrier_of_mem_H (P.H.add_mem h₁.prop h₂.prop))

/-- The range of `subgroupHomOfFreimanHom` as a set is `(fun x ↦ φ x - φ 0) '' P.H`. -/
theorem range_subgroupHomOfFreimanHom_coe {B : Set G'} {φ : G → G'} (P : CosetProgression G)
    (hφ : IsAddFreimanHom 2 P.carrier B φ) :
    ((P.subgroupHomOfFreimanHom hφ).range : Set G') =
      (fun x ↦ φ x - φ 0) '' (P.H : Set G) := by
  ext y; simp [subgroupHomOfFreimanHom, Set.mem_image]

private theorem sum_zsmul_eq_update_add {r : ℕ} {A : Type*} [AddCommGroup A]
    (n : Fin r → ℤ) (v : Fin r → A) (j : Fin r) (s : ℤ) :
    ∑ i, n i • v i = (∑ i, Function.update n j (n j - s) i • v i) + s • v j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hrest : ∑ i ∈ Finset.univ.erase j, Function.update n j (n j - s) i • v i =
      ∑ i ∈ Finset.univ.erase j, n i • v i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest, Function.update_self, sub_smul]; abel

private theorem box_step_decrease {r : ℕ} {N : Fin r → ℕ} {n : Fin r → ℤ}
    (hn : ∀ i, |n i| ≤ (N i : ℤ)) {j : Fin r} (hj : n j ≠ 0) :
    let s : ℤ := if 0 < n j then 1 else -1
    let n' : Fin r → ℤ := Function.update n j (n j - s)
    |s| ≤ (N j : ℤ) ∧ (∀ i, |n' i| ≤ (N i : ℤ)) ∧
      ∑ i, (n' i).natAbs + 1 = ∑ i, (n i).natAbs := by
  intro s n'
  have hnat : (n j - s).natAbs + 1 = (n j).natAbs := by dsimp only [s]; split_ifs <;> omega
  have hs1 : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hnj1 : (1 : ℤ) ≤ |n j| := by
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · rw [abs_of_neg hlt]; omega
    · rw [abs_of_pos hgt]; omega
  refine ⟨by linarith [hn j], fun i ↦ ?_, ?_⟩
  · rcases eq_or_ne i j with rfl | hi
    · simp only [n', Function.update_self]
      have hle : |n i - s| ≤ |n i| := by
        rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]; exact_mod_cast (by omega : _ ≤ _)
      linarith [hn i, hle]
    · simpa [n', Function.update_of_ne hi] using hn i
  · have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ (n' i).natAbs) (Finset.mem_univ j)
    have h2 := Finset.add_sum_erase Finset.univ (fun i ↦ (n i).natAbs) (Finset.mem_univ j)
    have hrest : ∑ i ∈ Finset.univ.erase j, (n' i).natAbs =
        ∑ i ∈ Finset.univ.erase j, (n i).natAbs :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [show n' i = n i from Function.update_of_ne (Finset.ne_of_mem_erase hi) (n j - s) n]
    rw [hrest, show n' j = n j - s from Function.update_self j _ n] at h1; omega

private theorem freimanHom_sum_zsmul_aux {B : Set G'} {φ : G → G'} (P : CosetProgression G)
    (hφ : IsAddFreimanHom 2 P.carrier B φ) :
    ∀ (M : ℕ) (n : Fin P.rank → ℤ), (∀ i, |n i| ≤ P.len i) →
      ∑ i, (n i).natAbs = M →
      φ (∑ i, n i • P.gen i) - φ 0 = ∑ i, n i • (φ (P.gen i) - φ 0) := by
  intro M; induction M with
  | zero =>
    intro n _ hM
    have hn0 : ∀ i, n i = 0 := fun i ↦
      Int.natAbs_eq_zero.1 ((Finset.sum_eq_zero_iff.1 hM) i (Finset.mem_univ i))
    simp [hn0]
  | succ M ih =>
    intro n hn hM
    have ⟨j, hj⟩ : ∃ j : Fin P.rank, n j ≠ 0 := by by_contra h; push Not at h; simp [h] at hM
    let s : ℤ := if 0 < n j then 1 else -1
    let n' : Fin P.rank → ℤ := Function.update n j (n j - s)
    obtain ⟨hs_len, hn', hsum_abs⟩ := box_step_decrease hn hj
    have hM' : ∑ i, (n' i).natAbs = M := by dsimp only [n', s] at hsum_abs ⊢; omega
    have hs_phi : φ (s • P.gen j) - φ 0 = s • (φ (P.gen j) - φ 0) := by
      dsimp only [s]; split_ifs with hpos
      · simp
      · have hs1 : |s| = 1 := by simp [s, hpos]
        have hlen1 : 1 ≤ P.len j := by exact_mod_cast (by linarith : (1 : ℤ) ≤ P.len j)
        simpa using P.freimanHom_neg_sub_zero hφ (P.gen_mem_carrier hlen1)
    rw [sum_zsmul_eq_update_add n P.gen j s,
      P.freimanHom_add_sub_zero hφ (P.sum_zsmul_mem_carrier hn')
        (P.zsmul_gen_mem_carrier hs_len)
        (by rw [← sum_zsmul_eq_update_add]; exact P.sum_zsmul_mem_carrier hn),
      ih n' hn' hM', hs_phi, ← sum_zsmul_eq_update_add]

/-- A Freiman 2-homomorphism on `P.carrier` is linear on the progression box after subtracting
`φ 0`. -/
theorem freimanHom_sum_zsmul {B : Set G'} {φ : G → G'} {P : CosetProgression G}
    (hφ : IsAddFreimanHom 2 P.carrier B φ) {n : Fin P.rank → ℤ}
    (hn : ∀ i, |n i| ≤ P.len i) :
    φ (∑ i, n i • P.gen i) - φ 0 = ∑ i, n i • (φ (P.gen i) - φ 0) :=
  P.freimanHom_sum_zsmul_aux hφ (∑ i, (n i).natAbs) n hn rfl

/-- **Affinity of Freiman 2-homomorphisms on coset progressions**: for every `h ∈ P.H` and every
coefficient vector `n` in the box,
`φ (h + ∑ i, n i • P.gen i) = φ 0 + ((φ h - φ 0) + ∑ i, n i • (φ (P.gen i) - φ 0))`. -/
theorem freimanHom_apply_add_sum_zsmul {B : Set G'} {φ : G → G'} {P : CosetProgression G}
    (hφ : IsAddFreimanHom 2 P.carrier B φ) {h : G} (hh : h ∈ P.H)
    {n : Fin P.rank → ℤ} (hn : ∀ i, |n i| ≤ P.len i) :
    φ (h + ∑ i, n i • P.gen i) =
      φ 0 + ((φ h - φ 0) + ∑ i, n i • (φ (P.gen i) - φ 0)) := by
  have hsub := P.freimanHom_add_sub_zero hφ (P.mem_carrier_of_mem_H hh)
    (P.sum_zsmul_mem_carrier hn) (P.add_sum_zsmul_mem_carrier hh hn)
  rw [P.freimanHom_sum_zsmul hφ hn] at hsub
  rw [← hsub]; abel

/-- The coset progression in `G'` induced by a Freiman 2-homomorphism `φ` on `P.carrier`. -/
@[expose] def mapFreimanHom {B : Set G'} {φ : G → G'} (P : CosetProgression G)
    (hφ : IsAddFreimanHom 2 P.carrier B φ) : CosetProgression G' where
  H := (P.subgroupHomOfFreimanHom hφ).range
  finite_H := by rw [P.range_subgroupHomOfFreimanHom_coe hφ]; exact P.finite_H.image _
  rank := P.rank
  gen := fun i ↦ φ (P.gen i) - φ 0
  len := P.len

@[simp] theorem mapFreimanHom_rank {B : Set G'} {φ : G → G'} (P : CosetProgression G)
    (hφ : IsAddFreimanHom 2 P.carrier B φ) : (P.mapFreimanHom hφ).rank = P.rank := rfl
@[simp] theorem mapFreimanHom_gen {B : Set G'} {φ : G → G'} (P : CosetProgression G)
    (hφ : IsAddFreimanHom 2 P.carrier B φ) (i : Fin P.rank) :
    (P.mapFreimanHom hφ).gen i = φ (P.gen i) - φ 0 := rfl
@[simp] theorem mapFreimanHom_len {B : Set G'} {φ : G → G'} (P : CosetProgression G)
    (hφ : IsAddFreimanHom 2 P.carrier B φ) : (P.mapFreimanHom hφ).len = P.len := rfl

/-- Under a Freiman 2-homomorphism `φ` on `P.carrier`, `P.H` maps to a coset of
`(P.mapFreimanHom hφ).H`. -/
theorem image_subgroup_eq_vadd_mapFreimanHom_H {B : Set G'} {φ : G → G'} (P : CosetProgression G)
    (hφ : IsAddFreimanHom 2 P.carrier B φ) :
    φ '' (P.H : Set G) = φ 0 +ᵥ ((P.mapFreimanHom hφ).H : Set G') := by
  ext y
  simp only [Set.mem_image, Set.mem_vadd_set, SetLike.mem_coe, mapFreimanHom,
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
  rw [isProper_iff_sub_mem_H] at hP ⊢
  intro (n : Fin P.rank → ℤ) hn (m : Fin P.rank → ℤ) hm hsub
  obtain ⟨⟨h, hh⟩, heq⟩ := hsub
  have heq' : φ h - φ 0 = (∑ i : Fin P.rank, n i • (φ (P.gen i) - φ 0)) -
      (∑ i : Fin P.rank, m i • (φ (P.gen i) - φ 0)) := heq
  have hphi : φ (h + ∑ i, m i • P.gen i) = φ (0 + ∑ i, n i • P.gen i) := by
    rw [P.freimanHom_apply_add_sum_zsmul hφ hh hm,
      P.freimanHom_apply_add_sum_zsmul hφ P.H.zero_mem hn, heq']
    abel
  have hG := hinj (P.add_sum_zsmul_mem_carrier hh hm) (P.add_sum_zsmul_mem_carrier P.H.zero_mem hn)
    hphi
  have hsubG : (∑ i, n i • P.gen i) - (∑ i, m i • P.gen i) = h := by
    rw [zero_add] at hG; rw [← hG]; abel
  exact hP n hn m hm (hsubG ▸ hh)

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

/-! ### Concrete checks and sharpness examples -/

/-- Check: a rank-0 coset progression equals `P.H`, is proper, and has cardinality `#P.H`. -/
example (P : CosetProgression G) (h : P.rank = 0) :
    P.carrier = (P.H : Set G) ∧ P.IsProper ∧ P.carrier.ncard = (P.H : Set G).ncard :=
  ⟨carrier_eq_of_rank_zero h, isProper_of_rank_zero h, by rw [carrier_eq_of_rank_zero h]⟩

/-- Check: a symmetric arithmetic progression `{-L*d, …, L*d}` in `ℤ` with `d ≠ 0` is proper with
cardinality `2 * L + 1`. -/
example (d : ℤ) (hd : d ≠ 0) (L : ℕ) :
    let P : CosetProgression ℤ := ⟨⊥, Set.finite_singleton 0, 1, fun _ ↦ d, fun _ ↦ L⟩
    P.IsProper ∧ P.carrier.ncard = 2 * L + 1 := by
  intro P
  have hP : P.IsProper := (isProper_iff_sub_mem_H P).2 fun n _ m _ hsub ↦ by
    simp only [P, AddSubgroup.mem_bot, Fin.sum_univ_one, zsmul_eq_mul, Int.cast_id] at hsub
    have heq : n 0 = m 0 := sub_eq_zero.1 ((mul_eq_zero.1 (by linarith)).resolve_right hd)
    exact funext fun i ↦ by simpa [Fin.eq_zero i] using heq
  exact ⟨hP, by simpa [P] using hP.ncard_carrier⟩

/-- Sharpness of `IsProper` in `IsProper.ncard_carrier` and of `1 ≤ k` in `IsProper.of_smul` and
`ncard_carrier_smul_le`: for `gen 0 = 0, len 0 = 1` in `ℤ`, `P` is improper with `ncard = 1 ≠ 3`,
while `0 • P` is proper and `(0 • P).carrier.ncard = 1 > 0 = 0 ^ 1 * P.carrier.ncard`. -/
example :
    let P : CosetProgression ℤ := ⟨⊥, Set.finite_singleton 0, 1, fun _ ↦ 0, fun _ ↦ 1⟩
    ¬ P.IsProper ∧ P.carrier.ncard = 1 ∧
      P.carrier.ncard ≠ (P.H : Set ℤ).ncard * ∏ i, (2 * P.len i + 1) ∧
      (0 • P).IsProper ∧ 0 ^ P.rank * P.carrier.ncard < (0 • P).carrier.ncard := by
  intro P
  have hnot : ¬ P.IsProper := fun hP ↦ by
    have h01 := (isProper_iff_sub_mem_H P).1 hP (fun _ ↦ 0) (fun _ ↦ by norm_num)
      (fun _ ↦ 1) (fun _ ↦ by norm_num) (by simp [P])
    have : (0 : ℤ) = 1 := congr_fun h01 0; omega
  have hcar : P.carrier = {0} := by
    ext x; simp only [P, mem_carrier_iff, AddSubgroup.mem_bot, smul_zero, Finset.sum_const_zero,
      add_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, rfl, _, _, hx⟩ ↦ hx.symm, fun hx ↦ ⟨0, rfl, 0, fun _ ↦ by norm_num, hx.symm⟩⟩
  exact ⟨hnot, by simp [hcar], by simp [P, hcar],
    isProper_of_len_zero fun _ ↦ by simp, by simp [P]⟩

private theorem zmultiples_three_zmod6 :
    ((AddSubgroup.zmultiples (3 : ZMod 6) : AddSubgroup (ZMod 6)) : Set (ZMod 6)) = {0, 3} := by
  ext x
  simp only [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hx ↦ hx.elim (fun h ↦ ⟨0, by simp [h]⟩) (fun h ↦ ⟨1, by simp [h]⟩)⟩
  subst hk
  have h2 : (2 : ℤ) • (3 : ZMod 6) = 0 := by decide
  have hstep : k • (3 : ZMod 6) = (k % 2) • (3 : ZMod 6) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod k 2]
    rw [add_smul, mul_comm, mul_smul, h2, smul_zero, zero_add]
  rw [hstep]
  exact (Int.emod_two_eq_zero_or_one k).imp (fun h0 ↦ by simp [h0]) (fun h1 ↦ by simp [h1])

/-- Check in `ZMod 6`: with `H = {0, 3}`, `gen 0 = 1`, and `len 0 = 1`, the progression is proper
with cardinality `2 * 3 = 6`. -/
example :
    let H : AddSubgroup (ZMod 6) := AddSubgroup.zmultiples 3
    let P : CosetProgression (ZMod 6) := ⟨H, Set.toFinite _, 1, fun _ ↦ 1, fun _ ↦ 1⟩
    P.IsProper ∧ P.carrier.ncard = 6 := by
  intro H P
  have hHcard : (H : Set (ZMod 6)).ncard = 2 := by
    rw [zmultiples_three_zmod6, Set.ncard_pair (by decide : (0 : ZMod 6) ≠ 3)]
  have hP : P.IsProper := (isProper_iff_sub_mem_H P).2 fun n hn m hm hsub ↦ by
    have hmem : ((n 0 - m 0 : ℤ) : ZMod 6) = 0 ∨ ((n 0 - m 0 : ℤ) : ZMod 6) = 3 := by
      have : (n 0 - m 0) • (1 : ZMod 6) ∈ (H : Set (ZMod 6)) := by simpa [P, sub_smul] using hsub
      rw [zmultiples_three_zmod6] at this; simpa using this
    have hn0 := abs_le.1 (hn 0); have hm0 := abs_le.1 (hm 0); simp only [P] at hn0 hm0
    have hdiff : n 0 - m 0 = 0 := by
      rcases (by omega : n 0 - m 0 = -2 ∨ n 0 - m 0 = -1 ∨ n 0 - m 0 = 0 ∨
          n 0 - m 0 = 1 ∨ n 0 - m 0 = 2) with h | h | h | h | h
      · exact absurd (h ▸ hmem) (by decide)
      · exact absurd (h ▸ hmem) (by decide)
      · exact h
      · exact absurd (h ▸ hmem) (by decide)
      · exact absurd (h ▸ hmem) (by decide)
    exact funext fun i ↦ by rw [Fin.eq_zero i]; omega
  exact ⟨hP, by simpa [P, hHcard] using hP.ncard_carrier⟩

/-- Check in `ZMod 6`: with `H = {0, 3}`, `gen 0 = 1`, and `len 0 = 2`, the progression is improper
(`2 - (-1) = 3 ∈ H`) with cardinality `6 ≠ 10`. -/
example :
    let H : AddSubgroup (ZMod 6) := AddSubgroup.zmultiples 3
    let P : CosetProgression (ZMod 6) := ⟨H, Set.toFinite _, 1, fun _ ↦ 1, fun _ ↦ 2⟩
    ¬ P.IsProper ∧ P.carrier.ncard = 6 ∧
      P.carrier.ncard ≠ (P.H : Set (ZMod 6)).ncard * ∏ i, (2 * P.len i + 1) := by
  intro H P
  have hHcard : (H : Set (ZMod 6)).ncard = 2 := by
    rw [zmultiples_three_zmod6, Set.ncard_pair (by decide : (0 : ZMod 6) ≠ 3)]
  have hnot : ¬ P.IsProper := fun hP ↦ by
    have hsub : (∑ _ : Fin 1, (2 : ℤ) • (1 : ZMod 6)) -
        (∑ _ : Fin 1, (-1 : ℤ) • (1 : ZMod 6)) ∈ H := by
      change _ ∈ (H : Set (ZMod 6)); rw [zmultiples_three_zmod6]; right; decide
    have heq := (isProper_iff_sub_mem_H P).1 hP (fun _ ↦ 2) (fun _ ↦ by norm_num)
      (fun _ ↦ -1) (fun _ ↦ by norm_num) hsub
    have : (2 : ℤ) = -1 := congr_fun heq 0; omega
  have hcar : P.carrier = Set.univ := Set.eq_univ_iff_forall.2 fun x ↦ by
    have hval : x.val < 6 := x.isLt
    by_cases hle : x.val ≤ 2
    · simpa [P, ZMod.natCast_zmod_val] using P.add_sum_zsmul_mem_carrier H.zero_mem
        (n := fun _ ↦ (x.val : ℤ)) (fun _ ↦ by simp only [P, abs_le]; omega)
    · simpa [P, ZMod.natCast_zmod_val] using P.add_sum_zsmul_mem_carrier
        (⟨1, by simp⟩ : (3 : ZMod 6) ∈ H) (n := fun _ ↦ (x.val : ℤ) - 3)
        (fun _ ↦ by simp only [P, abs_le]; omega)
  have hcard : P.carrier.ncard = 6 := by simp [hcar, Set.ncard_univ]
  exact ⟨hnot, hcard, by simp [P, hHcard, hcard]⟩

/-- Sharpness of injectivity in `IsProper.map` / `IsProper.map_of_injOn`: `{-1, 0, 1} ⊆ ℤ` is
proper, but its image under `ℤ →+ ZMod 2` is improper. -/
example :
    let P : CosetProgression ℤ := ⟨⊥, Set.finite_singleton 0, 1, fun _ ↦ 1, fun _ ↦ 1⟩
    let f : ℤ →+ ZMod 2 := Int.castAddHom (ZMod 2)
    P.IsProper ∧ ¬ (P.map f).IsProper := by
  intro P f
  have hP : P.IsProper := (isProper_iff_sub_mem_H P).2 fun n _ m _ hsub ↦ by
    simp only [P, AddSubgroup.mem_bot, Fin.sum_univ_one, zsmul_eq_mul, Int.cast_id, mul_one] at hsub
    exact funext fun i ↦ by rw [Fin.eq_zero i]; omega
  refine ⟨hP, fun hmap ↦ ?_⟩
  have hsub : (∑ i : Fin 1, (1 : ℤ) • (P.map f).gen i) -
      (∑ i : Fin 1, (-1 : ℤ) • (P.map f).gen i) ∈ (P.map f).H := by
    rw [show (∑ i : Fin 1, (1 : ℤ) • (P.map f).gen i) -
      (∑ i : Fin 1, (-1 : ℤ) • (P.map f).gen i) = 0 by simp [P, f]]
    exact (P.map f).H.zero_mem
  have heq := (isProper_iff_sub_mem_H (P.map f)).1 hmap
    (fun _ ↦ 1) (fun _ ↦ by norm_num) (fun _ ↦ -1) (fun _ ↦ by norm_num) hsub
  have : (1 : ℤ) = -1 := congr_fun heq (0 : Fin 1); omega

/-- Sharpness of `IsAddFreimanHom 2`: on `P = {-1, 0, 1} ⊆ ℤ`, `φ (-1) = -1, φ 0 = 0, φ 1 = 2` is
injective and fixes `0`, yet fails `IsAddFreimanHom 2` and `φ '' P.carrier = {-1, 0, 2}` is not
symmetric, so it is not the carrier of any coset progression. -/
example :
    let P : CosetProgression ℤ := ⟨⊥, Set.finite_singleton 0, 1, fun _ ↦ 1, fun _ ↦ 1⟩
    let φ : ℤ → ℤ := fun x ↦ if x = 1 then 2 else x
    Set.InjOn φ P.carrier ∧ φ 0 = 0 ∧
      ¬ IsAddFreimanHom 2 P.carrier (φ '' P.carrier) φ ∧
      ∀ Q : CosetProgression ℤ, φ '' P.carrier ≠ Q.carrier := by
  intro P φ
  have hcar : P.carrier = {-1, 0, 1} := by
    ext x
    simp only [P, mem_carrier_iff, AddSubgroup.mem_bot, Fin.sum_univ_one, zsmul_eq_mul, Int.cast_id,
      mul_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, rfl, n, hn, hx⟩ ↦ by have := abs_le.1 (hn 0); omega, fun hx ↦ ?_⟩
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, rfl, fun _ ↦ -1, fun _ ↦ by norm_num, by norm_num⟩
    · exact ⟨0, rfl, fun _ ↦ 0, fun _ ↦ by norm_num, by norm_num⟩
    · exact ⟨0, rfl, fun _ ↦ 1, fun _ ↦ by norm_num, by norm_num⟩
  have hinj : Set.InjOn φ P.carrier := fun a ha b hb hab ↦ by
    rw [hcar] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [φ] at hab ⊢
  have hnot2 : ¬ IsAddFreimanHom 2 P.carrier (φ '' P.carrier) φ := fun hφ ↦ by
    have h := hφ.add_eq_add (a := -1) (b := 1) (c := 0) (d := 0) (by rw [hcar]; simp)
      (by rw [hcar]; simp) (by rw [hcar]; simp) (by rw [hcar]; simp) (by omega)
    simp [φ] at h
  refine ⟨hinj, by simp [φ], hnot2, fun Q hQ ↦ ?_⟩
  have h2 : (2 : ℤ) ∈ Q.carrier := hQ ▸ ⟨1, by rw [hcar]; simp, by simp [φ]⟩
  obtain ⟨x, hx, hfx⟩ : (-2 : ℤ) ∈ φ '' P.carrier := hQ.symm ▸ neg_mem_carrier_iff.2 h2
  rw [hcar] at hx; rcases hx with rfl | rfl | rfl <;> simp [φ] at hfx

/-- Sharpness of `φ 0 = 0`: `x ↦ x + 1` is a Freiman 2-isomorphism on `{0} ⊆ ℤ`, yet `{1}` is
not the carrier of any coset progression (since `0 ∉ {1}`). -/
example :
    let P : CosetProgression ℤ := ⟨⊥, Set.finite_singleton 0, 0, Fin.elim0, Fin.elim0⟩
    let φ : ℤ → ℤ := fun x ↦ x + 1
    P.IsProper ∧ IsAddFreimanIso 2 P.carrier {1} φ ∧
      ∀ Q : CosetProgression ℤ, ({1} : Set ℤ) ≠ Q.carrier := by
  intro P φ
  have hcar : P.carrier = {0} := by rw [carrier_eq_of_rank_zero (P := P) rfl]; simp [P]
  have hiso : IsAddFreimanIso 2 P.carrier {1} φ := isAddFreimanIso_two.2
    ⟨⟨fun x hx ↦ by rw [hcar, Set.mem_singleton_iff] at hx; subst hx; simp [φ],
      fun _ _ _ _ hab ↦ by dsimp only [φ] at hab; omega,
      fun y hy ↦ by
        rw [Set.mem_singleton_iff] at hy; subst hy; exact ⟨0, by rw [hcar]; rfl, by simp [φ]⟩⟩,
    fun a ha b hb c hc d hd ↦ by
      rw [hcar, Set.mem_singleton_iff] at ha hb hc hd; subst ha hb hc hd; simp [φ]⟩
  exact ⟨isProper_of_rank_zero rfl, hiso, fun Q hQ ↦ by
    have h0 : (0 : ℤ) ∈ ({1} : Set ℤ) := hQ.symm ▸ Q.zero_mem_carrier; simp at h0⟩

end CosetProgression

end TauCeti
