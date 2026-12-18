/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Group.Support
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.WellQuasiOrder

/-!
# Graver bases and circuits of an integer matrix

Let `A` be an integer matrix with columns indexed by a finite type `ι`. A *move* of `A` is a
vector `m : ι → ℤ` with `A m = 0`. Moves are compared by the *conformal order*: `h ⊑ g` when, in
every coordinate, `h` and `g` do not have opposite signs and `|h j| ≤ |g j|`. Equivalently, the
positive and negative parts of `h` lie below those of `g`.

The *Graver basis* of `A` is the set of nonzero moves `g` that are minimal for the conformal
order among the nonzero moves: every nonzero move `h ⊑ g` equals `g`. Within each orthant these
are the minimal generators of the semigroup of moves in that orthant. A *circuit* is a nonzero
move of minimal support whose entries have no common divisor other than a unit.

The Graver basis is finite (Graver): its elements are recorded by the pairs of their positive and
negative parts, which form an antichain in `ℕ^ι × ℕ^ι`, and by Dickson's lemma such an antichain
is finite. Every move is a sum of Graver elements conformal to it, and every circuit is a Graver
element. These facts underlie the comparison of Graver bases with Gröbner and Markov bases of the
toric ideal of `A` and the use of Graver bases as test sets in integer programming.

## Main definitions

* `TauCeti.IsConformal h g`: the conformal order `h ⊑ g` on integer vectors.
* `Matrix.graverBasis A`: the nonzero moves of `A` that are minimal for the conformal order.
* `Matrix.circuits A`: the nonzero moves of `A` of minimal support with coprime entries.

## Main statements

* `TauCeti.isConformal_iff_toNat_le`: `h ⊑ g` exactly when the positive and negative parts of `h`
  lie below those of `g`.
* `Matrix.graverBasis_finite`: the Graver basis is finite.
* `Matrix.exists_graverBasis_multiset_sum_eq`: every move is the sum of a multiset of Graver
  elements, each conformal to it.
* `Matrix.circuits_subset_graverBasis`: every circuit is a Graver element.

## References

* J. E. Graver, *On the foundations of linear and integer linear programming I*, Math.
  Programming **9** (1975), 207–226.
* B. Sturmfels, *Algebraic recipes for integer programming*, arXiv:math/0310194 (2003), §3.
* M. Drton, B. Sturmfels, S. Sullivant, *Lectures on Algebraic Statistics*, Oberwolfach Seminars
  **39**, Birkhäuser, 2009, §1.3.
-/

public section

open Matrix

variable {κ ι : Type*}

namespace TauCeti

/-- The *conformal order* `h ⊑ g` on integer vectors: in every coordinate `j`, the entries `h j`
and `g j` do not have opposite signs, and `|h j| ≤ |g j|`. -/
def IsConformal (h g : ι → ℤ) : Prop :=
  ∀ j, 0 ≤ h j * g j ∧ |h j| ≤ |g j|

variable {f g h : ι → ℤ}

/-- The defining condition of the conformal order, coordinate by coordinate. -/
theorem isConformal_iff : IsConformal h g ↔ ∀ j, 0 ≤ h j * g j ∧ |h j| ≤ |g j| :=
  Iff.rfl

/-- In one coordinate, the conformal condition says that the positive and negative parts of `a`
lie below those of `b`. -/
private theorem conformal_coord_iff (a b : ℤ) :
    0 ≤ a * b ∧ |a| ≤ |b| ↔ a.toNat ≤ b.toNat ∧ (-a).toNat ≤ (-b).toNat := by
  rw [mul_nonneg_iff, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  omega

/-- `h ⊑ g` exactly when the positive and negative parts of `h` lie below those of `g`:
`(h j).toNat ≤ (g j).toNat` and `(-h j).toNat ≤ (-g j).toNat` for every `j`. -/
theorem isConformal_iff_toNat_le :
    IsConformal h g ↔ ∀ j, (h j).toNat ≤ (g j).toNat ∧ (-h j).toNat ≤ (-g j).toNat :=
  forall_congr' fun j => conformal_coord_iff (h j) (g j)

/-- The conformal order is reflexive. -/
@[refl]
theorem IsConformal.refl (g : ι → ℤ) : IsConformal g g :=
  isConformal_iff_toNat_le.2 fun _ => ⟨le_rfl, le_rfl⟩

/-- The zero vector lies below every vector in the conformal order. -/
@[simp]
theorem isConformal_zero_left (g : ι → ℤ) : IsConformal 0 g :=
  isConformal_iff_toNat_le.2 fun _ => by simp

/-- Only the zero vector lies below the zero vector in the conformal order. -/
@[simp]
theorem isConformal_zero_right : IsConformal h 0 ↔ h = 0 := by
  simp only [isConformal_iff_toNat_le, Pi.zero_apply, neg_zero, Int.toNat_zero, nonpos_iff_eq_zero,
    funext_iff]
  exact forall_congr' fun j => by omega

/-- The conformal order is transitive. -/
theorem IsConformal.trans (hhg : IsConformal h g) (hgf : IsConformal g f) : IsConformal h f := by
  rw [isConformal_iff_toNat_le] at *
  exact fun j => ⟨(hhg j).1.trans (hgf j).1, (hhg j).2.trans (hgf j).2⟩

/-- The conformal order is antisymmetric. -/
theorem IsConformal.antisymm (hhg : IsConformal h g) (hgh : IsConformal g h) : h = g := by
  rw [isConformal_iff_toNat_le] at *
  exact funext fun j => by have := hhg j; have := hgh j; omega

/-- Negating both vectors preserves the conformal order. -/
@[simp]
theorem isConformal_neg : IsConformal (-h) (-g) ↔ IsConformal h g := by
  simp only [isConformal_iff_toNat_le, Pi.neg_apply, neg_neg]
  exact forall_congr' fun _ => and_comm

/-- If `h ⊑ g`, then also `g - h ⊑ g`. -/
theorem IsConformal.sub_left (hhg : IsConformal h g) : IsConformal (g - h) g := by
  rw [isConformal_iff_toNat_le] at *
  exact fun j => by have := hhg j; simp only [Pi.sub_apply]; omega

/-- If `h ⊑ g`, then the absolute values of `h` and `g - h` add up to that of `g` in every
coordinate. -/
theorem IsConformal.natAbs_add_natAbs_sub (hhg : IsConformal h g) (j : ι) :
    (h j).natAbs + (g j - h j).natAbs = (g j).natAbs := by
  have := isConformal_iff_toNat_le.1 hhg j
  omega

/-- If `h ⊑ g`, then the support of `h` lies in that of `g`. -/
theorem IsConformal.support_subset (hhg : IsConformal h g) :
    Function.support h ⊆ Function.support g := fun j hj => by
  have := isConformal_iff_toNat_le.1 hhg j
  simp only [Function.mem_support, ne_eq] at hj ⊢
  omega

end TauCeti

namespace Matrix

open TauCeti

variable [Fintype ι] {A : Matrix κ ι ℤ} {g x : ι → ℤ}

variable (A) in
/-- The *Graver basis* of an integer matrix `A`: the nonzero moves `g` of `A` (`A *ᵥ g = 0`)
such that every nonzero move `h` of `A` conformal to `g` (`h ⊑ g`) equals `g`. -/
def graverBasis : Set (ι → ℤ) :=
  {g | g ≠ 0 ∧ A *ᵥ g = 0 ∧ ∀ h, h ≠ 0 → A *ᵥ h = 0 → IsConformal h g → h = g}

/-- The defining condition of the Graver basis. -/
theorem mem_graverBasis_iff : g ∈ A.graverBasis ↔
    g ≠ 0 ∧ A *ᵥ g = 0 ∧ ∀ h, h ≠ 0 → A *ᵥ h = 0 → IsConformal h g → h = g :=
  Iff.rfl

/-- Graver elements are nonzero. -/
theorem ne_zero_of_mem_graverBasis (hg : g ∈ A.graverBasis) : g ≠ 0 := hg.1

/-- Graver elements are moves of `A`. -/
theorem mulVec_eq_zero_of_mem_graverBasis (hg : g ∈ A.graverBasis) : A *ᵥ g = 0 := hg.2.1

/-- The Graver basis is closed under negation. -/
@[simp]
theorem neg_mem_graverBasis_iff : -g ∈ A.graverBasis ↔ g ∈ A.graverBasis := by
  suffices ∀ g : ι → ℤ, g ∈ A.graverBasis → -g ∈ A.graverBasis from
    ⟨fun h => neg_neg g ▸ this _ h, this g⟩
  rintro g ⟨hg0, hgA, hg⟩
  refine ⟨neg_ne_zero.2 hg0, by rw [mulVec_neg, hgA, neg_zero], fun h h0 hA hhg => ?_⟩
  rw [← neg_neg h, isConformal_neg] at hhg
  rw [← neg_neg h, hg (-h) (neg_ne_zero.2 h0) (by rw [mulVec_neg, hA, neg_zero]) hhg]

/-- The pair of the positive and negative parts of an integer vector; it determines the vector,
and it orders vectors by the conformal order. -/
private def posNegParts (g : ι → ℤ) : (ι → ℕ) × (ι → ℕ) :=
  (fun j => (g j).toNat, fun j => (-g j).toNat)

omit [Fintype ι] in
/-- The positive and negative parts order integer vectors by the conformal order. -/
private theorem posNegParts_le_iff {h g : ι → ℤ} :
    posNegParts h ≤ posNegParts g ↔ IsConformal h g := by
  simp only [posNegParts, Prod.mk_le_mk, Pi.le_def, isConformal_iff_toNat_le, forall_and]

omit [Fintype ι] in
private theorem posNegParts_injective : Function.Injective (posNegParts (ι := ι)) :=
  fun _ _ h => (posNegParts_le_iff.1 h.le).antisymm (posNegParts_le_iff.1 h.ge)

/-- **Graver's theorem**: the Graver basis of an integer matrix is finite. -/
theorem graverBasis_finite : A.graverBasis.Finite := by
  -- The positive and negative parts of the Graver elements form an antichain in `ℕ^ι × ℕ^ι`,
  -- which is finite by Dickson's lemma.
  refine Set.Finite.of_finite_image (f := posNegParts)
    (WellQuasiOrderedLE.finite_of_isAntichain ?_) posNegParts_injective.injOn
  rintro _ ⟨h, hh, rfl⟩ _ ⟨g, hg, rfl⟩ hne hle
  exact hne (congrArg posNegParts
    (hg.2.2 h (ne_zero_of_mem_graverBasis hh) (mulVec_eq_zero_of_mem_graverBasis hh)
      (posNegParts_le_iff.1 hle)))

/-- The sum of the absolute values of the entries of `x` vanishes only for `x = 0`. -/
private theorem sum_natAbs_pos_of_ne_zero {x : ι → ℤ} (hx : x ≠ 0) :
    0 < ∑ j, (x j).natAbs :=
  Nat.pos_of_ne_zero fun h0 => hx <| funext fun j =>
    Int.natAbs_eq_zero.1 <| Finset.sum_eq_zero_iff.1 h0 j (Finset.mem_univ j)

/-- Every move `x` of `A` is the sum of a multiset of Graver elements of `A`, each conformal to
`x`. -/
theorem exists_graverBasis_multiset_sum_eq (hx : A *ᵥ x = 0) :
    ∃ s : Multiset (ι → ℤ), (∀ g ∈ s, g ∈ A.graverBasis ∧ IsConformal g x) ∧ s.sum = x := by
  -- Strong induction on `∑ j, |x j|`: a move that is neither `0` nor Graver splits as
  -- `h + (x - h)` with nonzero moves `h, x - h ⊑ x`, both of smaller size.
  induction hn : ∑ j, (x j).natAbs using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hx0 : x = 0
  · exact ⟨0, by simp, by simp [hx0]⟩
  by_cases hG : x ∈ A.graverBasis
  · exact ⟨{x}, by simpa using ⟨hG, IsConformal.refl x⟩, Multiset.sum_singleton x⟩
  obtain ⟨h, hh0, hhA, hhx, hne⟩ :
      ∃ h, h ≠ 0 ∧ A *ᵥ h = 0 ∧ IsConformal h x ∧ h ≠ x := by
    simpa [mem_graverBasis_iff, hx0, hx] using hG
  have hsum : ∑ j, (h j).natAbs + ∑ j, ((x - h) j).natAbs = n := by
    rw [← hn, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hhx.natAbs_add_natAbs_sub j
  have hpos := sum_natAbs_pos_of_ne_zero hh0
  have hpos' := sum_natAbs_pos_of_ne_zero (sub_ne_zero.2 hne.symm)
  obtain ⟨s, hs, hs'⟩ := ih _ (by omega) hhA rfl
  obtain ⟨t, ht, ht'⟩ :=
    ih _ (by omega) (show A *ᵥ (x - h) = 0 by rw [mulVec_sub, hx, hhA, sub_zero]) rfl
  refine ⟨s + t, fun g hg => ?_, by rw [Multiset.sum_add, hs', ht', add_sub_cancel]⟩
  rcases Multiset.mem_add.1 hg with hg | hg
  · exact ⟨(hs g hg).1, (hs g hg).2.trans hhx⟩
  · exact ⟨(ht g hg).1, (ht g hg).2.trans hhx.sub_left⟩

variable (A) in
/-- The *circuits* of an integer matrix `A`: the nonzero moves `c` of `A` of minimal support
(every nonzero move of `A` whose support lies in that of `c` has the same support) whose entries
have no common divisor other than a unit. -/
def circuits : Set (ι → ℤ) :=
  {c | c ≠ 0 ∧ A *ᵥ c = 0 ∧
    (∀ h, h ≠ 0 → A *ᵥ h = 0 → Function.support h ⊆ Function.support c →
      Function.support h = Function.support c) ∧
    ∀ d : ℤ, (∀ j, d ∣ c j) → IsUnit d}

/-- The defining condition of the circuits. -/
theorem mem_circuits_iff {c : ι → ℤ} : c ∈ A.circuits ↔ c ≠ 0 ∧ A *ᵥ c = 0 ∧
    (∀ h, h ≠ 0 → A *ᵥ h = 0 → Function.support h ⊆ Function.support c →
      Function.support h = Function.support c) ∧
    ∀ d : ℤ, (∀ j, d ∣ c j) → IsUnit d :=
  Iff.rfl

/-- The set of circuits is closed under negation. -/
@[simp]
theorem neg_mem_circuits_iff {c : ι → ℤ} : -c ∈ A.circuits ↔ c ∈ A.circuits := by
  simp only [mem_circuits_iff, ne_eq, neg_eq_zero, mulVec_neg, Function.support_neg, Pi.neg_apply,
    dvd_neg]

/-- A move `h` of `A` with the same support as a circuit `c` is proportional to it:
`c j * h k = h j * c k` for all `j` and `k`. -/
private theorem mul_eq_mul_of_mem_circuits {c h : ι → ℤ} (hc : c ∈ A.circuits) (hA : A *ᵥ h = 0)
    (hsupp : Function.support h = Function.support c) (j k : ι) :
    c j * h k = h j * c k := by
  -- The move `w = c j • h - h j • c` vanishes at `j` and outside the support of `c`.
  by_cases hcj : c j = 0
  · have hhj : h j = 0 := by
      rwa [← Function.notMem_support, hsupp, Function.notMem_support]
    rw [hcj, hhj, zero_mul, zero_mul]
  set w := c j • h - h j • c with hw
  have hwA : A *ᵥ w = 0 := by
    rw [hw, mulVec_sub, mulVec_smul, mulVec_smul, hA, hc.2.1, smul_zero, smul_zero, sub_zero]
  have hwsupp : Function.support w ⊆ Function.support c := fun i hi => by
    by_contra hci
    have hhi : h i = 0 := by rwa [← Function.notMem_support, hsupp]
    rw [Function.notMem_support] at hci
    exact hi (by simp [hw, hhi, hci])
  by_contra hne
  have hw0 : w ≠ 0 := fun h0 => hne (by
    have := congrFun h0 k
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact sub_eq_zero.1 this)
  have hj : j ∉ Function.support w := by
    simp [hw, mul_comm]
  exact hj ((hc.2.2.1 w hw0 hwA hwsupp).symm ▸ hcj)

/-- Every circuit of `A` lies in the Graver basis of `A`. -/
theorem circuits_subset_graverBasis : A.circuits ⊆ A.graverBasis := by
  intro c hc
  refine ⟨hc.1, hc.2.1, fun h h0 hA hhc => ?_⟩
  have hsupp := hc.2.2.1 h h0 hA hhc.support_subset
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hc.1
  have hhj : h j ≠ 0 := by
    rwa [← Function.mem_support, hsupp, Function.mem_support]
  have hprop := mul_eq_mul_of_mem_circuits hc hA hsupp j
  -- `c j` divides `h j * c k` for every `k`, hence `h j` times the gcd of the entries of `c`,
  -- which is a unit as `c` is primitive.
  have hdvd : c j ∣ h j := by
    have hunit : IsUnit (Finset.univ.gcd c) :=
      hc.2.2.2 _ fun k => Finset.gcd_dvd (Finset.mem_univ k)
    have : c j ∣ Finset.univ.gcd fun k => h j * c k :=
      Finset.dvd_gcd fun k _ => ⟨h k, (hprop k).symm⟩
    rw [(Finset.gcd_mul_left' Finset.univ c (h j)).dvd_iff_dvd_right] at this
    exact (hunit.dvd_mul_right).1 this
  -- So `|c j| ≤ |h j| ≤ |c j|`, and as `h j` and `c j` have the same sign, `h j = c j`.
  have hcj : h j = c j := by
    have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hhj) (Int.natAbs_dvd_natAbs.2 hdvd)
    have hmul := (hhc j).1
    have habs := (hhc j).2
    rw [mul_nonneg_iff] at hmul
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at habs
    omega
  funext k
  exact mul_left_cancel₀ hj (by rw [hprop k, hcj])

end Matrix
