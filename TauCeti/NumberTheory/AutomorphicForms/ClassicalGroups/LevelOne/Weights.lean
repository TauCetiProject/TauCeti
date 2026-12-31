/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.ModEq
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
import Mathlib.Algebra.Ring.Int.Parity
import TauCeti.Data.Sym.Basic

/-!
# Symmetric weight vectors for level-one classical groups

`TauCeti.ModularForm.ClassicalWeightVector` uses a self-dual `TauCeti.DominantWeight` for
the doubled integer coordinates and requires them to have the same parity.
`TauCeti.ModularForm.ClassicalWeightVector.ofDoubledCoords` constructs the vector directly
from coordinates with these properties.
`TauCeti.ModularForm.ClassicalWeightVector.IsRegular` tests adjacent drops; the pairwise
characterization gives the regularity condition of Chenevier–Taïbi, §1.2 and §2.2 of
*Discrete series multiplicities for classical groups over ℤ and level 1 algebraic cusp forms*.
`TauCeti.ModularForm.ClassicalWeightVector.isRegular_iff_lt_of_two_mul_add_one_lt` restates it
through the coordinates before the middle, which determine the vector.
`TauCeti.ModularForm.ClassicalWeightVector.IsIntegral` says that all weights are integers.
`TauCeti.ModularForm.ClassicalWeightVector.doubledWeights` is the multiset of doubled
coordinates, which determines the vector; a regular vector has at most two zero coordinates, and
at most one unless its length is divisible by four.
`TauCeti.ModularForm.ClassicalWeightVector.ofDoubledWeights` constructs the vector from a multiset
of integers symmetric under negation and of one parity, by sorting it.
-/

public section

namespace TauCeti.ModularForm

/-- A weakly decreasing symmetric vector of half-integer weights with integral differences,
represented by a self-dual dominant weight of doubled integer coordinates. The common parity
of those coordinates says exactly that their pairwise differences are divisible by two. -/
@[ext]
structure ClassicalWeightVector (m : ℕ) where
  /-- The dominant weight of doubled integer coordinates. -/
  toDominantWeight : DominantWeight m
  /-- Reversal and negation fix the dominant weight. -/
  dual_eq : toDominantWeight.dual = toDominantWeight
  /-- All doubled coordinates have the same parity. -/
  modEq_two (i j : Fin m) : toDominantWeight.val i ≡ toDominantWeight.val j [ZMOD 2]

namespace ClassicalWeightVector

variable {m : ℕ}

/-- Twice each weight, in decreasing order. -/
abbrev doubledCoords (w : ClassicalWeightVector m) : Fin m → ℤ :=
  w.toDominantWeight.val

/-- Evaluating a doubled coordinate evaluates the underlying dominant weight. -/
theorem doubledCoords_apply (w : ClassicalWeightVector m) (i : Fin m) :
    w.doubledCoords i = w.toDominantWeight.val i :=
  rfl

/-- Reversing the vector negates each doubled coordinate. -/
theorem doubledCoords_rev (w : ClassicalWeightVector m) (i : Fin m) :
    w.doubledCoords i.rev = -w.doubledCoords i := by
  simpa only [doubledCoords_apply, DominantWeight.dual_apply, Fin.rev_rev] using
    (congrArg (fun l => l.val i.rev) w.dual_eq).symm

/-- A weight vector is determined by its doubled integer coordinates. -/
theorem doubledCoords_injective :
    Function.Injective (doubledCoords : ClassicalWeightVector m → Fin m → ℤ) :=
  Subtype.val_injective.comp (fun _ _ h => ClassicalWeightVector.ext h)

/-- Construct a weight vector from weakly decreasing doubled integer coordinates that are
negated by reversal and have common parity. -/
def ofDoubledCoords (a : Fin m → ℤ) (ha : Antitone a)
    (hs : ∀ i, a i.rev = -a i) (hp : ∀ i j, a i ≡ a j [ZMOD 2]) :
    ClassicalWeightVector m where
  toDominantWeight := ⟨a, ha⟩
  dual_eq := Subtype.ext (funext fun i => calc
    (DominantWeight.dual ⟨a, ha⟩).val i = -a i.rev := DominantWeight.dual_apply ⟨a, ha⟩ i
    _ = a i := (congrArg Neg.neg (hs i)).trans (neg_neg _))
  modEq_two := hp

/-- Taking doubled coordinates after construction recovers the input function. -/
@[simp]
theorem doubledCoords_ofDoubledCoords (a : Fin m → ℤ) (ha : Antitone a)
    (hs : ∀ i, a i.rev = -a i) (hp : ∀ i j, a i ≡ a j [ZMOD 2]) :
    (ofDoubledCoords a ha hs hp).doubledCoords = a := by
  rw [ofDoubledCoords]

/-- Constructing a weight vector from its own doubled coordinates recovers the vector. -/
@[simp]
theorem ofDoubledCoords_doubledCoords (w : ClassicalWeightVector m) :
    ofDoubledCoords w.doubledCoords w.toDominantWeight.antitone
      w.doubledCoords_rev w.modEq_two = w :=
  doubledCoords_injective (doubledCoords_ofDoubledCoords ..)

/-- A vector is regular if each adjacent pair strictly decreases, except that no strict drop is
required across the midpoint when the dimension is divisible by four. -/
def IsRegular (w : ClassicalWeightVector m) : Prop :=
  ∀ ⦃i j : Fin m⦄, (i : ℕ) + 1 = j →
    ¬ (4 ∣ m ∧ (i : ℕ) + 1 = m / 2) → w.doubledCoords j < w.doubledCoords i

/-- Regularity is exactly the adjacent-drop condition on the doubled coordinates. -/
theorem isRegular_def (w : ClassicalWeightVector m) :
    w.IsRegular ↔ ∀ ⦃i j : Fin m⦄, (i : ℕ) + 1 = j →
      ¬ (4 ∣ m ∧ (i : ℕ) + 1 = m / 2) → w.doubledCoords j < w.doubledCoords i :=
  Iff.rfl

/-- In a regular vector, the only equal coordinates at distinct ordered indices are the
central pair of zeros in dimension divisible by four, and allowing only that pair suffices for
regularity. Indices are zero-based. -/
theorem isRegular_iff_no_repeated_coordinates_except_central_zero (w : ClassicalWeightVector m) :
    w.IsRegular ↔ ∀ ⦃i j : Fin m⦄, i < j → w.doubledCoords i = w.doubledCoords j →
      4 ∣ m ∧ (i : ℕ) + 1 = m / 2 ∧ (j : ℕ) = m / 2 ∧
        w.doubledCoords i = 0 ∧ w.doubledCoords j = 0 := by
  constructor
  · intro h i j hij heq
    have central {a b : Fin m} (ha : i ≤ a) (hb : b ≤ j) (hab : (a : ℕ) + 1 = b) :
        4 ∣ m ∧ (b : ℕ) = m / 2 := by
      by_contra hn
      have hdrop : w.doubledCoords b < w.doubledCoords a := h hab (by simpa only [hab] using hn)
      exact hdrop.not_ge (calc
        w.doubledCoords a ≤ w.doubledCoords i := w.toDominantWeight.antitone ha
        _ = w.doubledCoords j := heq
        _ ≤ w.doubledCoords b := w.toDominantWeight.antitone hb)
    let k : Fin m := ⟨(i : ℕ) + 1, by omega⟩
    let l : Fin m := ⟨(j : ℕ) - 1, by omega⟩
    have hik : (i : ℕ) + 1 = k := rfl
    have hlj : (l : ℕ) + 1 = j := Nat.sub_add_cancel (by omega)
    obtain ⟨hdiv, hk⟩ := central le_rfl (by omega) hik
    have hj : (j : ℕ) = m / 2 := (central (by omega) le_rfl hlj).2
    have hi : (i : ℕ) + 1 = m / 2 := hik.trans hk
    have hrev : i.rev = j := by
      apply Fin.ext
      rw [Fin.val_rev]
      omega
    have hneg : w.doubledCoords j = -w.doubledCoords i := hrev ▸ w.doubledCoords_rev i
    have hi0 : w.doubledCoords i = 0 := by omega
    exact ⟨hdiv, hi, hj, hi0, heq ▸ hi0⟩
  · intro h i j hij hnot
    have hlt : i < j := by omega
    have hne : w.doubledCoords i ≠ w.doubledCoords j := by
      intro heq
      obtain ⟨hdiv, hmid, _⟩ := h hlt heq
      exact hnot ⟨hdiv, hmid⟩
    exact lt_of_le_of_ne (w.toDominantWeight.antitone hlt.le) (Ne.symm hne)

/-! ### The coordinates before the middle -/

/-- Any two doubled coordinates of a weight vector have the same remainder modulo `2`. -/
theorem doubledCoords_emod_two (w : ClassicalWeightVector m) (i j : Fin m) :
    w.doubledCoords i % 2 = w.doubledCoords j % 2 := by
  have h := w.modEq_two i j
  rw [Int.ModEq, ← doubledCoords_apply, ← doubledCoords_apply] at h
  exact h

/-- The middle coordinate of a weight vector of odd length is zero. -/
theorem doubledCoords_eq_zero_of_two_mul_add_one_eq (w : ClassicalWeightVector m) {k : Fin m}
    (hk : 2 * (k : ℕ) + 1 = m) : w.doubledCoords k = 0 := by
  have h : k.rev = k := Fin.ext (by rw [Fin.val_rev]; omega)
  have := w.doubledCoords_rev k
  rw [h] at this
  omega

/-- The coordinates before the middle of a weight vector are nonnegative. -/
theorem doubledCoords_nonneg_of_two_mul_add_one_lt (w : ClassicalWeightVector m) {k : Fin m}
    (hk : 2 * (k : ℕ) + 1 < m) : 0 ≤ w.doubledCoords k := by
  have hle : k ≤ k.rev := Fin.le_def.2 (by rw [Fin.val_rev]; omega)
  have := w.toDominantWeight.antitone hle
  rw [← doubledCoords_apply, ← doubledCoords_apply, doubledCoords_rev] at this
  omega

/-- A weight vector is determined by its coordinates before the middle. -/
theorem ext_of_two_mul_add_one_lt {v w : ClassicalWeightVector m}
    (h : ∀ k : Fin m, 2 * (k : ℕ) + 1 < m → v.doubledCoords k = w.doubledCoords k) : v = w := by
  refine doubledCoords_injective (funext fun k => ?_)
  rcases lt_trichotomy (2 * (k : ℕ) + 1) m with hk | hk | hk
  · exact h k hk
  · rw [v.doubledCoords_eq_zero_of_two_mul_add_one_eq hk,
      w.doubledCoords_eq_zero_of_two_mul_add_one_eq hk]
  · have := h k.rev (by rw [Fin.val_rev]; omega)
    rw [v.doubledCoords_rev, w.doubledCoords_rev] at this
    exact neg_injective this

/-- A weight vector is regular exactly when its coordinates before the middle strictly
decrease and, unless `4 ∣ m`, are positive. -/
theorem isRegular_iff_lt_of_two_mul_add_one_lt (w : ClassicalWeightVector m) :
    w.IsRegular ↔
      (∀ ⦃i j : Fin m⦄, i < j → 2 * (j : ℕ) + 1 < m → w.doubledCoords j < w.doubledCoords i) ∧
        (¬ 4 ∣ m → ∀ k : Fin m, 2 * (k : ℕ) + 1 < m → 0 < w.doubledCoords k) := by
  constructor
  · intro h
    rw [isRegular_iff_no_repeated_coordinates_except_central_zero] at h
    refine ⟨fun i j hij hj => ?_, fun h4 k hk => ?_⟩
    · refine lt_of_le_of_ne (w.toDominantWeight.antitone hij.le) fun heq => ?_
      have := (h hij heq.symm).2.2.1
      omega
    · have hlt : k < k.rev := Fin.lt_def.2 (by rw [Fin.val_rev]; omega)
      have hnonneg := w.doubledCoords_nonneg_of_two_mul_add_one_lt hk
      refine lt_of_le_of_ne hnonneg fun h0 => h4 (h hlt ?_).1
      rw [doubledCoords_rev]
      omega
  · rintro ⟨hstrict, hpos⟩
    rw [isRegular_def]
    intro i j hij hnot
    rcases lt_or_ge (2 * (j : ℕ) + 1) m with hj | hj
    · exact hstrict (Fin.lt_def.2 (by omega)) hj
    rcases lt_or_ge m (2 * (i : ℕ) + 1) with hi | hi
    · -- Both indices lie after the middle: reflect them before it.
      have := hstrict (i := j.rev) (j := i.rev) (Fin.lt_def.2 (by simp only [Fin.val_rev]; omega))
        (by rw [Fin.val_rev]; omega)
      rw [doubledCoords_rev, doubledCoords_rev] at this
      omega
    rcases eq_or_lt_of_le hi with hi | hi
    · -- `i` is the middle of an odd-length vector.
      rw [w.doubledCoords_eq_zero_of_two_mul_add_one_eq hi, ← neg_neg (w.doubledCoords j),
        ← doubledCoords_rev, neg_lt_zero]
      exact hpos (by omega) _ (by rw [Fin.val_rev]; omega)
    rcases eq_or_lt_of_le hj with hj | hj
    · -- `j` is the middle of an odd-length vector.
      rw [w.doubledCoords_eq_zero_of_two_mul_add_one_eq hj.symm]
      exact hpos (by omega) i (by omega)
    · -- `i` and `j` are the two central indices of an even-length vector.
      have hrev : j.rev = i := Fin.ext (by rw [Fin.val_rev]; omega)
      have hi4 : ¬ 4 ∣ m := fun h4 => hnot ⟨h4, by omega⟩
      rw [← neg_neg (w.doubledCoords j), ← doubledCoords_rev, hrev]
      have := hpos hi4 i (by omega)
      omega

/-! ### Integral weight vectors -/

/-- A weight vector is integral when all its weights are integers, that is, when all its doubled
coordinates are even. Since the doubled coordinates share one parity, a nonempty weight vector
that is not integral has all its doubled coordinates odd (`not_isIntegral_iff`). -/
def IsIntegral (w : ClassicalWeightVector m) : Prop :=
  ∀ k, Even (w.doubledCoords k)

/-- A weight vector is integral exactly when all its doubled coordinates are even. -/
theorem isIntegral_def (w : ClassicalWeightVector m) :
    w.IsIntegral ↔ ∀ k, Even (w.doubledCoords k) :=
  Iff.rfl

/-- The doubled coordinates of an integral weight vector are even. -/
theorem IsIntegral.doubledCoords_emod_two_eq_zero {w : ClassicalWeightVector m}
    (h : w.IsIntegral) (k : Fin m) : w.doubledCoords k % 2 = 0 :=
  Int.even_iff.1 ((isIntegral_def w).1 h k)

/-- A weight vector of odd length is integral: its middle weight is zero. -/
theorem isIntegral_of_odd (hm : Odd m) (w : ClassicalWeightVector m) : w.IsIntegral := by
  obtain ⟨r, hr⟩ := hm
  refine (isIntegral_def w).2 fun k => ?_
  have h := w.doubledCoords_emod_two k ⟨r, by omega⟩
  rw [w.doubledCoords_eq_zero_of_two_mul_add_one_eq (k := ⟨r, by omega⟩) (by simp only; omega)]
    at h
  exact Int.even_iff.2 h

/-- A nonempty weight vector is not integral exactly when all its doubled coordinates are odd. -/
theorem not_isIntegral_iff (hm : 0 < m) (w : ClassicalWeightVector m) :
    ¬ w.IsIntegral ↔ ∀ k, Odd (w.doubledCoords k) := by
  simp only [IsIntegral, not_forall, Int.not_even_iff_odd]
  refine ⟨fun ⟨k, hk⟩ k' => ?_, fun h => ⟨⟨0, hm⟩, h _⟩⟩
  rw [Int.odd_iff] at hk ⊢
  rw [← w.doubledCoords_emod_two k k', hk]

/-! ### The multiset of doubled weights -/

/-- The doubled coordinates of a weight vector, forgetting their order. A weight vector is
determined by this multiset (`doubledWeights_injective`). -/
def doubledWeights (w : ClassicalWeightVector m) : Multiset ℤ :=
  Finset.univ.val.map w.doubledCoords

/-- The multiset of doubled weights is the image of the doubled coordinates. -/
theorem doubledWeights_def (w : ClassicalWeightVector m) :
    w.doubledWeights = Finset.univ.val.map w.doubledCoords := by
  rw [doubledWeights]

/-- A weight vector in `W_m` has `m` doubled weights, counted with multiplicity. -/
@[simp]
theorem card_doubledWeights (w : ClassicalWeightVector m) : w.doubledWeights.card = m := by
  simp [doubledWeights]

/-- `k` is a doubled weight exactly when it is a doubled coordinate. -/
@[simp]
theorem mem_doubledWeights {w : ClassicalWeightVector m} {k : ℤ} :
    k ∈ w.doubledWeights ↔ ∃ i, w.doubledCoords i = k := by
  simp [doubledWeights]

/-- The multiplicity of a doubled weight is the number of coordinates taking that value. -/
theorem count_doubledWeights (w : ClassicalWeightVector m) (k : ℤ) :
    w.doubledWeights.count k = (Finset.univ.filter fun i ↦ w.doubledCoords i = k).card := by
  rw [doubledWeights, Multiset.count_map, Finset.card_def, Finset.filter_val]
  simp_rw [eq_comm]

/-- The doubled coordinates of a weight vector, read as an unordered tuple, are the doubled
weights. -/
private theorem coe_ofFn_doubledCoords (w : ClassicalWeightVector m) :
    ((Sym.ofFn w.doubledCoords : Sym ℤ m) : Multiset ℤ) = w.doubledWeights := by
  rw [Sym.coe_ofFn, doubledWeights_def, Fin.univ_val_map]

/-- The negated doubled coordinates of a weight vector, read as an unordered tuple, are the
negated doubled weights. -/
private theorem coe_ofFn_neg_doubledCoords (w : ClassicalWeightVector m) :
    ((Sym.ofFn fun i ↦ -w.doubledCoords i : Sym ℤ m) : Multiset ℤ) =
      w.doubledWeights.map Neg.neg := by
  rw [← coe_ofFn_doubledCoords, ← Sym.coe_map, Sym.map_ofFn, Function.comp_def]

/-- The doubled weights of a weight vector are symmetric under negation. -/
@[simp]
theorem map_neg_doubledWeights (w : ClassicalWeightVector m) :
    w.doubledWeights.map Neg.neg = w.doubledWeights := by
  have h : (fun i ↦ -w.doubledCoords i) = w.doubledCoords ∘ Fin.revPerm := funext fun i ↦ by
    rw [Function.comp_apply, Fin.revPerm_apply, doubledCoords_rev]
  rw [← coe_ofFn_neg_doubledCoords, h, Sym.ofFn_comp_perm, coe_ofFn_doubledCoords]

/-- All doubled weights of a weight vector have the same parity. -/
theorem modEq_two_of_mem_doubledWeights (w : ClassicalWeightVector m) :
    ∀ k ∈ w.doubledWeights, ∀ l ∈ w.doubledWeights, k ≡ l [ZMOD 2] := by
  intro k hk l hl
  obtain ⟨i, rfl⟩ := mem_doubledWeights.1 hk
  obtain ⟨j, rfl⟩ := mem_doubledWeights.1 hl
  exact w.modEq_two i j

/-- A weight vector is determined by its multiset of doubled weights: the negated coordinates are
the weakly increasing listing of the negated doubled weights (`Sym.ofFn_injOn_monotone`). -/
theorem doubledWeights_injective :
    Function.Injective (doubledWeights : ClassicalWeightVector m → Multiset ℤ) := by
  intro v w h
  have hvw := Sym.ofFn_injOn_monotone v.toDominantWeight.antitone.neg
    w.toDominantWeight.antitone.neg <| Sym.coe_injective <| by
      rw [coe_ofFn_neg_doubledCoords, coe_ofFn_neg_doubledCoords, h]
  exact doubledCoords_injective (funext fun i ↦ neg_injective (congrFun hvw i))

/-! ### Weight vectors from multisets of doubled weights -/

/-- Negating the weakly increasing listing of a negation-symmetric multiset lists it again. -/
private theorem map_univ_neg_monotoneEquiv_symm {s : Multiset ℤ} (hm : s.card = m)
    (hs : s.map Neg.neg = s) :
    Finset.univ.val.map (fun i ↦ -((Sym.monotoneEquiv ℤ m).symm (.mk s hm)).val i) = s := by
  have h := congrArg (fun t : Sym ℤ m ↦ (t : Multiset ℤ).map Neg.neg)
    (Sym.ofFn_monotoneEquiv_symm (.mk s hm))
  simpa only [Sym.coe_ofFn, ← Fin.univ_val_map, Multiset.map_map, Function.comp_def, Sym.coe_mk,
    hs] using h

/-- The weakly increasing listing of a negation-symmetric multiset is negated by reversal. -/
private theorem neg_monotoneEquiv_symm_rev {s : Multiset ℤ} (hm : s.card = m)
    (hs : s.map Neg.neg = s) (i : Fin m) :
    -((Sym.monotoneEquiv ℤ m).symm (.mk s hm)).val i.rev =
      ((Sym.monotoneEquiv ℤ m).symm (.mk s hm)).val i := by
  refine Sym.apply_rev_eq_of_map_ofFn_eq (Sym.monotone_monotoneEquiv_symm _)
    (Sym.monotone_monotoneEquiv_symm _) (fun _ _ ↦ neg_le_neg) ?_ i
  rw [Sym.ofFn_monotoneEquiv_symm]
  exact Sym.coe_injective (by rw [Sym.coe_map, Sym.coe_mk, hs])

/-- The weight vector in `W_m` with a given multiset `s` of `m` doubled weights, which must be
symmetric under negation and of one parity: the elements of `s` in decreasing order. It records `s`
(`doubledWeights_ofDoubledWeights`) and is the only weight vector that does
(`ofDoubledWeights_eq_iff`). -/
noncomputable def ofDoubledWeights (s : Multiset ℤ) (hm : s.card = m) (hs : s.map Neg.neg = s)
    (hp : ∀ k ∈ s, ∀ l ∈ s, k ≡ l [ZMOD 2]) : ClassicalWeightVector m :=
  have hmem (i : Fin m) : -((Sym.monotoneEquiv ℤ m).symm (.mk s hm)).val i ∈ s := by
    have := Multiset.mem_map_of_mem (fun i ↦ -((Sym.monotoneEquiv ℤ m).symm (.mk s hm)).val i)
      (Finset.mem_univ_val i)
    rwa [map_univ_neg_monotoneEquiv_symm hm hs] at this
  ofDoubledCoords (fun i ↦ -((Sym.monotoneEquiv ℤ m).symm (.mk s hm)).val i)
    (Sym.monotone_monotoneEquiv_symm _).neg
    (fun i ↦ by rw [neg_neg, neg_monotoneEquiv_symm_rev hm hs]) fun i j ↦ hp _ (hmem i) _ (hmem j)

/-- The weight vector built from a multiset of doubled weights records it. -/
@[simp]
theorem doubledWeights_ofDoubledWeights (s : Multiset ℤ) (hm : s.card = m)
    (hs : s.map Neg.neg = s) (hp : ∀ k ∈ s, ∀ l ∈ s, k ≡ l [ZMOD 2]) :
    (ofDoubledWeights s hm hs hp).doubledWeights = s := by
  rw [doubledWeights_def, ofDoubledWeights, doubledCoords_ofDoubledCoords,
    map_univ_neg_monotoneEquiv_symm hm hs]

/-- The weight vector built from a multiset of doubled weights is the only weight vector
recording it. -/
theorem ofDoubledWeights_eq_iff {s : Multiset ℤ} {hm : s.card = m} {hs : s.map Neg.neg = s}
    {hp : ∀ k ∈ s, ∀ l ∈ s, k ≡ l [ZMOD 2]} {w : ClassicalWeightVector m} :
    ofDoubledWeights s hm hs hp = w ↔ w.doubledWeights = s :=
  ⟨by rintro rfl; exact doubledWeights_ofDoubledWeights s hm hs hp, fun h ↦
    doubledWeights_injective ((doubledWeights_ofDoubledWeights s hm hs hp).trans h.symm)⟩

/-- Constructing a weight vector from its own doubled weights recovers the vector. -/
@[simp]
theorem ofDoubledWeights_doubledWeights (w : ClassicalWeightVector m) :
    ofDoubledWeights w.doubledWeights w.card_doubledWeights w.map_neg_doubledWeights
      w.modEq_two_of_mem_doubledWeights = w :=
  ofDoubledWeights_eq_iff.2 rfl

/-- Two distinct zero coordinates of a regular weight vector are the two central ones. -/
private theorem IsRegular.val_eq_of_doubledCoords_eq_zero {w : ClassicalWeightVector m}
    (h : w.IsRegular) {i j : Fin m} (hij : i ≠ j) (hi : w.doubledCoords i = 0)
    (hj : w.doubledCoords j = 0) : 4 ∣ m ∧ ((i : ℕ) + 1 = m / 2 ∨ (i : ℕ) = m / 2) := by
  rw [isRegular_iff_no_repeated_coordinates_except_central_zero] at h
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · obtain ⟨h4, hi', -⟩ := h hlt (hi.trans hj.symm)
    exact ⟨h4, .inl hi'⟩
  · obtain ⟨h4, -, hi', -⟩ := h hlt (hj.trans hi.symm)
    exact ⟨h4, .inr hi'⟩

/-- A regular weight vector has at most two zero coordinates. -/
theorem IsRegular.count_zero_doubledWeights_le_two {w : ClassicalWeightVector m}
    (h : w.IsRegular) : w.doubledWeights.count 0 ≤ 2 := by
  rw [count_doubledWeights]
  by_contra hc
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 (not_le.1 hc)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
  have h1 := (h.val_eq_of_doubledCoords_eq_zero hab ha hb).2
  have h2 := (h.val_eq_of_doubledCoords_eq_zero hab.symm hb ha).2
  have h3 := (h.val_eq_of_doubledCoords_eq_zero hac.symm hc ha).2
  rw [Ne, Fin.ext_iff] at hab hac hbc
  omega

/-- Unless `4 ∣ m`, a regular weight vector has at most one zero coordinate. -/
theorem IsRegular.count_zero_doubledWeights_le_one {w : ClassicalWeightVector m}
    (h : w.IsRegular) (hm : ¬ 4 ∣ m) : w.doubledWeights.count 0 ≤ 1 := by
  rw [count_doubledWeights, Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  by_contra hab
  exact hm (h.val_eq_of_doubledCoords_eq_zero hab ha hb).1

end ClassicalWeightVector

end TauCeti.ModularForm
