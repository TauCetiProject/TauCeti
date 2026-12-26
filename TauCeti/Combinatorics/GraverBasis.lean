/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Support
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.WellQuasiOrder
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.GCDMonoid.Finset
import TauCeti.Algebra.Order.Ring.Basic
import TauCeti.Algebra.Order.BigOperators.Group.Multiset
import TauCeti.Data.Int.ToNat
import TauCeti.LinearAlgebra.LinearIndependent.Basic
import TauCeti.LinearAlgebra.Submodule.Pi.SupportReduction
import TauCeti.Data.Matrix.DotProduct

/-!
# The conformal order, Graver bases, circuits and test sets

For an integer matrix `A` with columns indexed by a finite type `ι`, a *move* of `A` is a vector
`m : ι → ℤ` with `A *ᵥ m = 0`. A vector `h` is *conformal* to `g`, written `h ⊑ g` in the
literature, when in every coordinate `h j` lies between `0` and `g j`: equivalently, the positive
and negative parts of `h` are at most those of `g`. The *Graver basis* of `A` consists of the
nonzero moves that are minimal for the conformal order among the nonzero moves, and the
*circuits* of `A` are the nonzero moves of minimal support whose entries have no common divisor
other than a unit.

The Graver basis of `A` is the union, over the orthants of `ℤ^ι`, of the minimal generating sets
of the semigroups of moves lying in each orthant. By a theorem of Sturmfels, every element of
every reduced Gröbner basis of the toric ideal of `A` is the binomial of a Graver element. This
file proves that the Graver basis is finite, by Dickson's lemma: sending a vector to its pair of
positive and negative parts embeds the Graver basis as an antichain of the well-quasi-ordered set
`ℕ^ι × ℕ^ι`. It also proves that every circuit is a Graver element, by showing first that the
moves supported inside the support of a circuit are its integer multiples.

A *test set* of `A` is a set of vectors that contains an improving move for every feasible point
`u ≤ a` that is not optimal in an integer program: minimise a real linear cost over the points
`v ∈ ℕ^ι` with `A v = A u` and `v ≤ a`. The Graver basis is the least test set. It is one because
the move from `u` to a better point is a conformal sum of Graver elements, one of which must lower
the cost. It is the least because, for a Graver element `g`, the program with cost `g`, bound `|g|`
and starting point `g⁺` has no other feasible point than `g⁺` and `g⁻`.

## Main definitions

* `TauCeti.IsConformal h g`: `h` is conformal to `g`, that is `0 ≤ h j * g j` and
  `|h j| ≤ |g j|` for every `j`.
* `Matrix.graverBasis A`: the nonzero moves of `A` that are minimal for the conformal order among
  the nonzero moves of `A`.
* `Matrix.circuits A`: the nonzero moves of `A` of minimal support whose entries have no common
  divisor other than a unit.
* `Matrix.IsTestSet A T`: the set `T` contains an improving move for every feasible point that is
  not optimal in a bounded integer program with constraint matrix `A`.

## Main statements

* `TauCeti.isConformal_iff_toNat_le`: `h ⊑ g` exactly when the positive and negative parts of
  `h` are at most those of `g`.
* `TauCeti.IsConformal.refl`, `TauCeti.IsConformal.trans`, `TauCeti.IsConformal.antisymm`: the
  conformal order is a partial order.
* `Matrix.isUnit_of_smul_mem_graverBasis`: if `d • h` is a Graver element, then `d` is a unit.
* `Matrix.graverBasis_finite`: the Graver basis of an integer matrix is finite.
* `Matrix.exists_graverBasis_multiset_sum_eq`: every move is the sum of a multiset of Graver
  elements, each conformal to it.
* `Matrix.exists_eq_smul_of_mem_circuits`: a move whose support lies in the support of a circuit
  `c` is an integer multiple of `c`.
* `Matrix.linearIndepOn_col_of_mem_circuits`: the columns indexed by a proper subset of the support
  of a circuit are linearly independent.
* `Matrix.exists_mem_circuits_support_subset`: for every nonzero move `g` there is a circuit `c`
  with support in the support of `g` and `0 ≤ c j * g j` for every `j`.
* `Matrix.circuits_subset_graverBasis`: every circuit is a Graver element.
* `Matrix.graverBasis_eq_circuits_of_forall_abs_le_one`: if the entries of all circuits are at most
  `1` in absolute value, then every Graver element is a circuit.
* `Matrix.circuits_finite`: an integer matrix has finitely many circuits.
* `Matrix.IsTestSet.forall_dotProduct_le_iff`: a feasible point `u ≤ a` is optimal exactly when no
  move of a given test set improves it.
* `Matrix.isTestSet_iff_graverBasis_subset`: a set is a test set exactly when it contains the
  Graver basis.
* `Matrix.isLeast_graverBasis`: the Graver basis is the least test set.

## References

* J. E. Graver, *On the foundations of linear and integer linear programming I*, Math. Programming
  **9** (1975), 207–226.
* B. Sturmfels, *Gröbner Bases and Convex Polytopes*, University Lecture Series **8**, American
  Mathematical Society, 1996, Chapter 4.
* B. Sturmfels, *Algebraic recipes for integer programming*, Trends in Optimization, Proc. Sympos.
  Appl. Math. 61, Amer. Math. Soc., 2004, Theorem 3.4. The theorem is stated there for integer
  costs; `Matrix.IsTestSet` allows real costs. As printed, its criterion for a point that is not
  optimal omits the condition that the move has positive cost; `Matrix.IsTestSet` includes it.
* M. Drton, B. Sturmfels and S. Sullivant, *Lectures on Algebraic Statistics*, Oberwolfach
  Seminars **39**, Birkhäuser, 2009, Section 1.3.
-/

public section

open Function

namespace TauCeti

variable {ι : Type*}

/-- The vector `h` is *conformal* to `g` (written `h ⊑ g` in the literature): in every
coordinate, `h j` has the sign of `g j`, in the weak sense `0 ≤ h j * g j`, and `|h j| ≤ |g j|`.
Equivalently, `h j` lies between `0` and `g j` for every `j`. -/
def IsConformal (h g : ι → ℤ) : Prop :=
  ∀ j, 0 ≤ h j * g j ∧ |h j| ≤ |g j|

variable {f g h : ι → ℤ}

/-- Unfolding of `TauCeti.IsConformal`. -/
theorem isConformal_iff : IsConformal h g ↔ ∀ j, 0 ≤ h j * g j ∧ |h j| ≤ |g j| := Iff.rfl

/-- The vector `h` is conformal to `g` exactly when the positive and negative parts of `h` are at
most those of `g` in every coordinate: `(h j).toNat ≤ (g j).toNat` and
`(-h j).toNat ≤ (-g j).toNat`. -/
theorem isConformal_iff_toNat_le :
    IsConformal h g ↔ ∀ j, (h j).toNat ≤ (g j).toNat ∧ (-h j).toNat ≤ (-g j).toNat :=
  forall_congr' fun j => Int.mul_nonneg_and_abs_le_abs_iff_toNat_le (h j) (g j)

/-- Every vector is conformal to itself. -/
@[simp, refl]
theorem IsConformal.refl (g : ι → ℤ) : IsConformal g g :=
  fun j => ⟨mul_self_nonneg (g j), le_rfl⟩

/-- The conformal order is transitive. -/
theorem IsConformal.trans (hhg : IsConformal h g) (hgf : IsConformal g f) : IsConformal h f := by
  rw [isConformal_iff_toNat_le] at *
  exact fun j => ⟨(hhg j).1.trans (hgf j).1, (hhg j).2.trans (hgf j).2⟩

/-- The conformal order is antisymmetric. -/
theorem IsConformal.antisymm (hhg : IsConformal h g) (hgh : IsConformal g h) : h = g := by
  rw [isConformal_iff_toNat_le] at hhg hgh
  funext j
  have := hhg j
  have := hgh j
  omega

/-- A vector conformal to `g` vanishes wherever `g` does. -/
theorem IsConformal.support_subset (hhg : IsConformal h g) : support h ⊆ support g := by
  intro j hj
  rw [mem_support] at hj ⊢
  intro hgj
  have := (hhg j).2
  rw [hgj, abs_zero, abs_nonpos_iff] at this
  exact hj this

/-- Negating both vectors preserves the conformal order. -/
@[simp]
theorem isConformal_neg : IsConformal (-h) (-g) ↔ IsConformal h g := by
  simp only [isConformal_iff, Pi.neg_apply, neg_mul_neg, abs_neg]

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

/-- If `h ⊑ g`, then also `g - h ⊑ g`. -/
theorem IsConformal.sub_left (hhg : IsConformal h g) : IsConformal (g - h) g := by
  rw [isConformal_iff_toNat_le] at *
  exact fun j => by have := hhg j; simp only [Pi.sub_apply]; omega

/-- For an integer `d` with sign `sign d`, the vector `sign d • h` is conformal to `d • h`. -/
theorem _root_.Int.isConformal_sign_smul (d : ℤ) (h : ι → ℤ) :
    IsConformal (d.sign • h) (d • h) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  refine isConformal_iff.2 fun j => ⟨?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
  · rw [mul_mul_mul_comm, Int.sign_mul_self_eq_abs]
    exact mul_nonneg (abs_nonneg d) (mul_self_nonneg _)
  · rw [abs_mul, abs_mul, Int.abs_sign_of_ne_zero hd]
    exact mul_le_mul_of_nonneg_right (Int.one_le_abs hd) (abs_nonneg _)

/-- If `h ⊑ g`, then the absolute values of `h` and `g - h` add up to that of `g` in every
coordinate. -/
theorem IsConformal.natAbs_add_natAbs_sub (hhg : IsConformal h g) (j : ι) :
    (h j).natAbs + (g j - h j).natAbs = (g j).natAbs := by
  have := isConformal_iff_toNat_le.1 hhg j
  omega

end TauCeti

namespace Matrix

open TauCeti

variable {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ} {c g h : ι → ℤ}

/-- The *Graver basis* of an integer matrix `A`: the nonzero moves `g` of `A` (`A *ᵥ g = 0`) such
that every nonzero move of `A` conformal to `g` equals `g`. -/
def graverBasis (A : Matrix κ ι ℤ) : Set (ι → ℤ) :=
  {g | g ≠ 0 ∧ A *ᵥ g = 0 ∧ ∀ h, h ≠ 0 → A *ᵥ h = 0 → IsConformal h g → h = g}

/-- Membership in the Graver basis: `g` is a nonzero move of `A` and every nonzero move of `A`
conformal to `g` equals `g`. -/
theorem mem_graverBasis : g ∈ A.graverBasis ↔
    g ≠ 0 ∧ A *ᵥ g = 0 ∧ ∀ h, h ≠ 0 → A *ᵥ h = 0 → IsConformal h g → h = g :=
  Iff.rfl

/-- Graver elements are nonzero. -/
theorem ne_zero_of_mem_graverBasis (hg : g ∈ A.graverBasis) : g ≠ 0 := hg.1

/-- Graver elements are moves of `A`. -/
theorem mulVec_eq_zero_of_mem_graverBasis (hg : g ∈ A.graverBasis) : A *ᵥ g = 0 := hg.2.1

/-- The zero vector is not a Graver element. -/
@[simp]
theorem zero_notMem_graverBasis : (0 : ι → ℤ) ∉ A.graverBasis :=
  fun h0 => ne_zero_of_mem_graverBasis h0 rfl

/-- Graver elements are conformally minimal: a nonzero move `h ⊑ g` of `A` equals `g`. -/
theorem eq_of_isConformal_of_mem_graverBasis (hg : g ∈ A.graverBasis) (h0 : h ≠ 0)
    (hA : A *ᵥ h = 0) (hhg : IsConformal h g) : h = g :=
  hg.2.2 h h0 hA hhg

/-- The Graver basis is closed under negation. -/
@[simp]
theorem neg_mem_graverBasis_iff : -g ∈ A.graverBasis ↔ g ∈ A.graverBasis := by
  suffices ∀ g : ι → ℤ, g ∈ A.graverBasis → -g ∈ A.graverBasis from
    ⟨fun hg => neg_neg g ▸ this _ hg, this g⟩
  rintro g ⟨hg0, hgA, hmin⟩
  refine ⟨neg_ne_zero.2 hg0, by rw [mulVec_neg, hgA, neg_zero], fun h h0 hA hhg => ?_⟩
  rw [← neg_neg h, isConformal_neg] at hhg
  rw [← hmin (-h) (neg_ne_zero.2 h0) (by rw [mulVec_neg, hA, neg_zero]) hhg, neg_neg]

/-- If an integer multiple `d • h` is a Graver element, then `d` is a unit. -/
theorem isUnit_of_smul_mem_graverBasis {d : ℤ} (hg : d • h ∈ A.graverBasis) : IsUnit d := by
  obtain ⟨hd0, hh0⟩ := smul_ne_zero_iff.1 (ne_zero_of_mem_graverBasis hg)
  have hA := (smul_eq_zero_iff_right hd0).1 <| mulVec_smul A d h ▸ (mem_graverBasis.1 hg).2.1
  -- The move `sign d • h` is conformal to `d • h`, so the two are equal.
  have heq := eq_of_isConformal_of_mem_graverBasis hg (smul_ne_zero (by simpa using hd0) hh0)
    (by rw [mulVec_smul, hA, smul_zero]) (d.isConformal_sign_smul h)
  rw [← smul_left_injective ℤ hh0 heq, Int.isUnit_iff_natAbs_eq, Int.natAbs_sign_of_ne_zero hd0]

/-- **Finiteness of the Graver basis** (Graver). An integer matrix has finitely many Graver
elements. -/
theorem graverBasis_finite (A : Matrix κ ι ℤ) : A.graverBasis.Finite := by
  let parts : (ι → ℤ) → (ι → ℕ) × (ι → ℕ) := fun g =>
    (fun j => (g j).toNat, fun j => (-g j).toNat)
  have hinj : Set.InjOn parts A.graverBasis := fun g _ h _ hgh => funext fun j => by
    have h₁ := congrFun (congrArg Prod.fst hgh) j
    have h₂ := congrFun (congrArg Prod.snd hgh) j
    simp only [parts] at h₁ h₂
    omega
  refine Set.Finite.of_finite_image (WellQuasiOrderedLE.finite_of_isAntichain ?_) hinj
  rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩ hne hle
  exact hne <| congrArg parts <|
    hh.2.2 g hg.1 hg.2.1 (isConformal_iff_toNat_le.2 fun j => ⟨hle.1 j, hle.2 j⟩)

/-- Below every nonzero move `m` of `A` in the conformal order lies a Graver element of `A`. In
particular the Graver basis of `A` is nonempty as soon as `A` has a nonzero move. -/
theorem exists_mem_graverBasis_isConformal {m : ι → ℤ} (hm0 : m ≠ 0) (hm : A *ᵥ m = 0) :
    ∃ g ∈ A.graverBasis, IsConformal g m := by
  -- A nonzero move conformal to `m` with the least total size `∑ j, |g j|` is a Graver element.
  let size : (ι → ℤ) → ℕ := fun h => ∑ j, ((h j).toNat + (-h j).toNat)
  obtain ⟨g, ⟨hg0, hgA, hgm⟩, hmin⟩ := (measure size).wf.has_min
    {h | h ≠ 0 ∧ A *ᵥ h = 0 ∧ IsConformal h m} ⟨m, hm0, hm, .refl m⟩
  refine ⟨g, ⟨hg0, hgA, fun h h0 hA hhg => by_contra fun hne => ?_⟩, hgm⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  have hle := isConformal_iff_toNat_le.1 hhg
  have hlt : size h < size g := Finset.sum_lt_sum (fun k _ => by have := hle k; omega)
    ⟨j, Finset.mem_univ j, by have := hle j; omega⟩
  -- `measure size` relates `h` and `g` exactly when `size h < size g`.
  exact hmin h ⟨h0, hA, hhg.trans hgm⟩ hlt

/-- Every move `x` of `A` is the sum of a multiset of Graver elements of `A`, each conformal to
`x`. -/
theorem exists_graverBasis_multiset_sum_eq {x : ι → ℤ} (hx : A *ᵥ x = 0) :
    ∃ s : Multiset (ι → ℤ), (∀ g ∈ s, g ∈ A.graverBasis ∧ IsConformal g x) ∧ s.sum = x := by
  -- Strong induction on `∑ j, |x j|`: a move that is neither `0` nor Graver splits as
  -- `h + (x - h)` with nonzero moves `h, x - h ⊑ x`, both of smaller size.
  induction hn : ∑ j, (x j).natAbs using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hx0 : x = 0
  · exact ⟨0, by simp, by simp [hx0]⟩
  by_cases hG : x ∈ A.graverBasis
  · refine ⟨{x}, fun g hg => ?_, Multiset.sum_singleton x⟩
    obtain rfl := Multiset.mem_singleton.1 hg
    exact ⟨hG, IsConformal.refl g⟩
  obtain ⟨h, hh0, hhA, hhx, hne⟩ :
      ∃ h, h ≠ 0 ∧ A *ᵥ h = 0 ∧ IsConformal h x ∧ h ≠ x := by
    by_contra hmin
    push Not at hmin
    exact hG (mem_graverBasis.2 ⟨hx0, hx, hmin⟩)
  have hsum : ∑ j, (h j).natAbs + ∑ j, ((x - h) j).natAbs = n := by
    rw [← hn, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hhx.natAbs_add_natAbs_sub j
  -- The sum of the absolute values of the entries of a nonzero vector is positive.
  have hpos (y : ι → ℤ) (hy : y ≠ 0) : 0 < ∑ j, (y j).natAbs :=
    Nat.pos_of_ne_zero fun h0 => hy <| funext fun j =>
      Int.natAbs_eq_zero.1 <| Finset.sum_eq_zero_iff.1 h0 j (Finset.mem_univ j)
  have := hpos h hh0
  have := hpos (x - h) (sub_ne_zero.2 hne.symm)
  obtain ⟨s, hs, hs'⟩ := ih _ (by omega) hhA rfl
  obtain ⟨t, ht, ht'⟩ :=
    ih _ (by omega) (show A *ᵥ (x - h) = 0 by rw [mulVec_sub, hx, hhA, sub_zero]) rfl
  refine ⟨s + t, fun g hg => ?_, by rw [Multiset.sum_add, hs', ht', add_sub_cancel]⟩
  rcases Multiset.mem_add.1 hg with hg | hg
  · exact ⟨(hs g hg).1, (hs g hg).2.trans hhx⟩
  · exact ⟨(ht g hg).1, (ht g hg).2.trans hhx.sub_left⟩

/-- The *circuits* of an integer matrix `A`: the nonzero moves `c` of `A` of minimal support
(every nonzero move of `A` whose support lies in that of `c` has the same support as `c`) whose
entries have no common divisor other than a unit. -/
def circuits (A : Matrix κ ι ℤ) : Set (ι → ℤ) :=
  {c | c ≠ 0 ∧ A *ᵥ c = 0 ∧
    (∀ h, h ≠ 0 → A *ᵥ h = 0 → support h ⊆ support c → support h = support c) ∧
    ∀ d : ℤ, (∀ j, d ∣ c j) → IsUnit d}

/-- Membership in the circuits: `c` is a nonzero move of `A` of minimal support whose entries
have no common divisor other than a unit. -/
theorem mem_circuits : c ∈ A.circuits ↔ c ≠ 0 ∧ A *ᵥ c = 0 ∧
    (∀ h, h ≠ 0 → A *ᵥ h = 0 → support h ⊆ support c → support h = support c) ∧
    ∀ d : ℤ, (∀ j, d ∣ c j) → IsUnit d :=
  Iff.rfl

/-- The set of circuits is closed under negation. -/
@[simp]
theorem neg_mem_circuits_iff : -c ∈ A.circuits ↔ c ∈ A.circuits := by
  simp only [mem_circuits, neg_ne_zero, mulVec_neg, neg_eq_zero, support_neg, Pi.neg_apply,
    dvd_neg]

/-- Circuits are nonzero. -/
theorem ne_zero_of_mem_circuits (hc : c ∈ A.circuits) : c ≠ 0 := hc.1

/-- The zero vector is not a circuit. -/
@[simp]
theorem zero_notMem_circuits : (0 : ι → ℤ) ∉ A.circuits :=
  fun h0 => ne_zero_of_mem_circuits h0 rfl

/-- Circuits are moves of `A`. -/
theorem mulVec_eq_zero_of_mem_circuits (hc : c ∈ A.circuits) : A *ᵥ c = 0 := hc.2.1

/-- Circuits have minimal support: a nonzero move of `A` whose support lies in that of a circuit
`c` has the same support as `c`. -/
theorem support_eq_of_mem_circuits (hc : c ∈ A.circuits) (h0 : h ≠ 0) (hA : A *ᵥ h = 0)
    (hsupp : support h ⊆ support c) : support h = support c :=
  hc.2.2.1 h h0 hA hsupp

/-- Circuits are primitive: a common divisor of the entries of a circuit is a unit. -/
theorem isUnit_of_dvd_of_mem_circuits (hc : c ∈ A.circuits) {d : ℤ} (hd : ∀ j, d ∣ c j) :
    IsUnit d :=
  hc.2.2.2 d hd

/-- A move of `A` whose support lies in the support of a circuit `c` of `A` is an integer multiple
of `c`. -/
theorem exists_eq_smul_of_mem_circuits (hc : c ∈ A.circuits) (hh : A *ᵥ h = 0)
    (hs : support h ⊆ support c) : ∃ t : ℤ, h = t • c := by
  obtain ⟨-, hcA, hmin, hprim⟩ := hc
  by_cases h0 : h = 0
  · exact ⟨0, by rw [h0, zero_smul]⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  have hcj : c j ≠ 0 := mem_support.1 (hs (mem_support.2 hj))
  -- The move `c j • h - h j • c` vanishes at `j` and is supported inside the support of `c`;
  -- by minimality of the support of `c` it is `0`.
  have hprop : ∀ k, c j * h k = h j * c k := by
    by_contra hne
    have hv : c j • h - h j • c ≠ 0 := fun hv => hne fun k => by
      simpa [sub_eq_zero] using congrFun hv k
    have hsupp := hmin _ hv (by rw [mulVec_sub, mulVec_smul, mulVec_smul, hh, hcA]; simp)
      fun k hk => by
        rw [mem_support] at hk ⊢
        intro hck
        have hhk : h k = 0 := notMem_support.1 fun hhk => mem_support.1 (hs hhk) hck
        exact hk (by simp [hck, hhk])
    have : j ∈ support (c j • h - h j • c) := hsupp ▸ mem_support.2 hcj
    simp [mul_comm] at this
  -- Writing `c j = p * g` and `h j = q * g` with `p`, `q` coprime, `p` divides every entry of
  -- `c`, so it is a unit, and `h = (p * q) • c`.
  obtain ⟨g, p, q, hg, hpq, hcp, hhq⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left (h j) hcj)
  have hpq' : IsCoprime p q := Int.isCoprime_iff_gcd_eq_one.2 hpq
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hpk : ∀ k, p * h k = q * c k := fun k =>
    mul_right_cancel₀ hg0 (by linear_combination hprop k - h k * hcp + c k * hhq)
  have hunit : p * p = 1 := by
    rcases Int.isUnit_iff.1 (hprim p fun k => hpq'.dvd_of_dvd_mul_left ⟨h k, (hpk k).symm⟩)
      with rfl | rfl <;> rfl
  exact ⟨p * q, funext fun k => by
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination p * hpk k - h k * hunit⟩

/-- A move `h` of `A` whose support lies in the support of a circuit `c` is proportional to it:
`c j * h k = h j * c k` for all `j` and `k`. -/
theorem mul_eq_mul_of_mem_circuits (hc : c ∈ A.circuits) (hA : A *ᵥ h = 0)
    (hsupp : support h ⊆ support c) (j k : ι) : c j * h k = h j * c k := by
  obtain ⟨t, rfl⟩ := exists_eq_smul_of_mem_circuits hc hA hsupp
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The columns of `A` indexed by a proper subset of the support of a circuit of `A` are linearly
independent over `ℤ`. -/
theorem linearIndepOn_col_of_mem_circuits (hc : c ∈ A.circuits) {s : Set ι}
    (hs : s ⊂ support c) : LinearIndepOn ℤ A.col s := by
  refine Fintype.linearIndepOn_iff.2 fun l hl hl0 => congrFun <| by_contra fun hne => ?_
  have hls : support l ⊆ s := support_subset_iff'.2 hl
  have hA : A *ᵥ l = 0 := by simpa only [mulVec_eq_sum, op_smul_eq_smul, col_def] using hl0
  exact hs.not_subset (support_eq_of_mem_circuits hc hne hA (hls.trans hs.subset) ▸ hls)

/-- Every nonzero move `g` of `A` has a circuit `c` of `A` with support in the support of `g` and
with the signs of `g`, in the weak sense `0 ≤ c j * g j` for every `j`. -/
theorem exists_mem_circuits_support_subset (h0 : g ≠ 0) (hg : A *ᵥ g = 0) :
    ∃ c ∈ A.circuits, support c ⊆ support g ∧ ∀ j, 0 ≤ c j * g j := by
  -- Take such a move `y` of minimal support, and divide it by the gcd of its entries.
  obtain ⟨y, ⟨hy0, hyA, hyg, hsgn⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun u : ι → ℤ => u ≠ 0 ∧ A *ᵥ u = 0 ∧ support u ⊆ support g ∧ ∀ j, 0 ≤ u j * g j) support
    ⟨g, h0, hg, subset_rfl, fun j => mul_self_nonneg (g j)⟩
  have hysupp : ∀ z, z ≠ 0 → A *ᵥ z = 0 → support z ⊆ support y → support z = support y := by
    refine fun z hz0 hz hzy => by_contra fun hne => ?_
    obtain ⟨w, hwA, hw0, hwy, hyw⟩ := Submodule.exists_mem_support_ssubset_mul_nonneg
      (S := LinearMap.ker A.mulVecLin) (support y).toFinite (by simpa using hyA) hz0
      (by simpa using hz) (hzy.ssubset_of_ne hne)
    rw [LinearMap.mem_ker, mulVecLin_apply] at hwA
    refine hwy.not_subset (hmin ⟨hw0, hwA, hwy.subset.trans hyg, fun j => ?_⟩ hwy.subset)
    by_cases hyj : y j = 0
    · simp [support_subset_iff'.1 hwy.subset j (notMem_support.2 hyj)]
    · exact mul_nonneg_of_mul_nonneg_of_mul_nonneg ((hyw j).trans_eq (mul_comm _ _)) (hsgn j) hyj
  obtain ⟨c, hyc, hc⟩ := Finset.univ.extract_gcd y
    ((Function.ne_iff.1 hy0).imp fun i _ => Finset.mem_univ i)
  have hd := Finset.Int.finsetGcd_nonneg.lt_of_ne' (Finset.gcd_univ_eq_zero_iff.not.2 hy0)
  generalize Finset.univ.gcd y = d at hyc hd
  obtain rfl : y = d • c := funext fun j => by
    simpa only [Pi.smul_apply, smul_eq_mul] using hyc j (Finset.mem_univ j)
  rw [support_const_smul_of_ne_zero d c hd.ne'] at hysupp hyg
  rw [mulVec_smul, smul_eq_zero_iff_right hd.ne'] at hyA
  exact ⟨c, mem_circuits.2 ⟨right_ne_zero_of_smul hy0, hyA, hysupp, fun e he =>
    isUnit_of_dvd_one (hc ▸ Finset.dvd_gcd fun j _ => he j)⟩, hyg, fun j =>
    nonneg_of_mul_nonneg_right (a := d) (by simpa [mul_assoc] using hsgn j) hd⟩

/-- **Circuits are Graver elements.** Every circuit of an integer matrix lies in its Graver
basis. -/
theorem circuits_subset_graverBasis (A : Matrix κ ι ℤ) : A.circuits ⊆ A.graverBasis := by
  intro c hc
  refine ⟨hc.1, hc.2.1, fun h h0 hA hhc => ?_⟩
  obtain ⟨t, rfl⟩ := exists_eq_smul_of_mem_circuits hc hA hhc.support_subset
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hc.1
  obtain ⟨h₁, h₂⟩ := hhc j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, abs_mul] at h₁ h₂ hj
  have hcj : 0 < |c j| := abs_pos.2 hj
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact h0 (zero_smul ℤ c)
  have ht : |t| ≤ 1 := le_of_mul_le_mul_right (by rwa [one_mul]) hcj
  have ht' : 0 ≤ t := by
    by_contra! ht'
    nlinarith [mul_self_pos.2 hj]
  have ht1 : t = 1 := by
    rw [abs_le] at ht
    omega
  rw [ht1, one_smul]

/-- If the entries of every circuit of `A` are at most `1` in absolute value, then the Graver basis
of `A` is its set of circuits. -/
theorem graverBasis_eq_circuits_of_forall_abs_le_one (h : ∀ c ∈ A.circuits, ∀ j, |c j| ≤ 1) :
    A.graverBasis = A.circuits := by
  refine Set.Subset.antisymm (fun g hg => ?_) A.circuits_subset_graverBasis
  obtain ⟨c, hc, hsupp, hsgn⟩ := exists_mem_circuits_support_subset
    (ne_zero_of_mem_graverBasis hg) (mulVec_eq_zero_of_mem_graverBasis hg)
  have hcg : IsConformal c g := isConformal_iff.2 fun j => ⟨hsgn j, by
    by_cases hcj : c j = 0
    · simp [hcj]
    · exact (h c hc j).trans (Int.one_le_abs (mem_support.1 (hsupp (mem_support.2 hcj))))⟩
  exact eq_of_isConformal_of_mem_graverBasis hg (ne_zero_of_mem_circuits hc)
    (mulVec_eq_zero_of_mem_circuits hc) hcg ▸ hc

/-- An integer matrix has finitely many circuits. -/
theorem circuits_finite (A : Matrix κ ι ℤ) : A.circuits.Finite :=
  A.graverBasis_finite.subset A.circuits_subset_graverBasis

/-! ### Test sets for integer programming -/

/-- A set `T` of vectors is a *test set* of an integer matrix `A` if it improves every feasible
point of a bounded integer program that is not optimal. Let `a : ι → ℕ` be a bound, `c : ι → ℝ` a
cost, and let `u, v ≤ a` be points of `ℕ^ι` with `A v = A u` and `c ⬝ v < c ⬝ u`. Then some move
`t ∈ T` of `A` satisfies `0 ≤ u - t ≤ a` and `c ⬝ t > 0`: the point `u - t` satisfies the
constraints and has a smaller cost than `u`. -/
def IsTestSet (A : Matrix κ ι ℤ) (T : Set (ι → ℤ)) : Prop :=
  ∀ (a u v : ι → ℕ) (c : ι → ℝ), u ≤ a → v ≤ a →
    A *ᵥ (fun j => (v j : ℤ)) = A *ᵥ (fun j => (u j : ℤ)) →
    c ⬝ᵥ (fun j => (v j : ℝ)) < c ⬝ᵥ (fun j => (u j : ℝ)) →
    ∃ t ∈ T, A *ᵥ t = 0 ∧ (∀ j, t j ≤ u j ∧ (u j : ℤ) - t j ≤ a j) ∧
      0 < c ⬝ᵥ (fun j => (t j : ℝ))

variable {T T' : Set (ι → ℤ)}

/-- Unfolding of `Matrix.IsTestSet`. -/
theorem isTestSet_iff : A.IsTestSet T ↔ ∀ (a u v : ι → ℕ) (c : ι → ℝ), u ≤ a → v ≤ a →
    A *ᵥ (fun j => (v j : ℤ)) = A *ᵥ (fun j => (u j : ℤ)) →
    c ⬝ᵥ (fun j => (v j : ℝ)) < c ⬝ᵥ (fun j => (u j : ℝ)) →
    ∃ t ∈ T, A *ᵥ t = 0 ∧ (∀ j, t j ≤ u j ∧ (u j : ℤ) - t j ≤ a j) ∧
      0 < c ⬝ᵥ (fun j => (t j : ℝ)) :=
  Iff.rfl

/-- A set that contains a test set is a test set. -/
theorem IsTestSet.mono (hT : A.IsTestSet T) (h : T ⊆ T') : A.IsTestSet T' :=
  fun a u v c hu hv hA hc =>
    let ⟨t, ht, ht'⟩ := hT a u v c hu hv hA hc
    ⟨t, h ht, ht'⟩

/-- **The optimality criterion of a test set.** Let `T` be a test set of `A`. A point `u ≤ a` of
`ℕ^ι` has the least cost among the points `v ≤ a` with `A v = A u` if and only if no move `t ∈ T`
with `0 ≤ u - t ≤ a` has a positive cost. -/
theorem IsTestSet.forall_dotProduct_le_iff (hT : A.IsTestSet T) {a u : ι → ℕ} (hu : u ≤ a)
    (c : ι → ℝ) :
    (∀ v ≤ a, A *ᵥ (fun j => (v j : ℤ)) = A *ᵥ (fun j => (u j : ℤ)) →
        c ⬝ᵥ (fun j => (u j : ℝ)) ≤ c ⬝ᵥ (fun j => (v j : ℝ))) ↔
      ∀ t ∈ T, A *ᵥ t = 0 → (∀ j, t j ≤ u j ∧ (u j : ℤ) - t j ≤ a j) →
        c ⬝ᵥ (fun j => (t j : ℝ)) ≤ 0 := by
  refine ⟨fun h t _ htA ht => ?_, fun h v hv hA => not_lt.1 fun hlt => ?_⟩
  · have hw : (fun j => (((u j : ℤ) - t j).toNat : ℤ)) = (fun j => (u j : ℤ)) - t :=
      funext fun j => by rw [Pi.sub_apply, Int.toNat_of_nonneg (sub_nonneg.2 (ht j).1)]
    have := h (fun j => ((u j : ℤ) - t j).toNat) (fun j => Int.toNat_le.2 (ht j).2)
      (by rw [hw, mulVec_sub, htA, sub_zero])
    have hw' : (fun j => (((u j : ℤ) - t j).toNat : ℝ)) =
        (fun j => (u j : ℝ)) - fun j => (t j : ℝ) :=
      funext fun j => by
        rw [Pi.sub_apply]
        exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.2 (ht j).1)
    rw [hw', dotProduct_sub] at this
    exact (le_sub_self_iff _).1 this
  · obtain ⟨t, htT, htA, ht, hct⟩ := hT a u v c hu hv hA hlt
    exact (h t htT htA ht).not_gt hct

/-- The Graver basis is a test set. -/
@[simp]
theorem isTestSet_graverBasis (A : Matrix κ ι ℤ) : A.IsTestSet A.graverBasis := by
  intro a u v c hu hv hA hc
  -- Write the move `v - u` as a conformal sum of Graver elements; one of them lowers the cost.
  obtain ⟨s, hs, hsum⟩ := exists_graverBasis_multiset_sum_eq (A := A)
    (x := (fun j => (v j : ℤ)) - fun j => (u j : ℤ)) (by rw [mulVec_sub, hA, sub_self])
  let φ : (ι → ℤ) →+ ℝ :=
    (dotProductBilin ℝ ℝ c).toAddMonoidHom.comp ((Int.castAddHom ℝ).compLeft ι)
  have hφ_apply (x : ι → ℤ) : φ x = c ⬝ᵥ fun j => (x j : ℝ) := by
    simp only [φ, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      dotProductBilin_apply_apply]
    exact congrArg _ (funext fun j => by simp)
  have hφ : φ s.sum < 0 := by
    rw [hsum, map_sub, hφ_apply, hφ_apply]
    simpa only [Int.cast_natCast, sub_neg] using hc
  rw [map_multiset_sum] at hφ
  obtain ⟨_, hy, hgc⟩ := Multiset.exists_neg_of_sum_neg hφ
  obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hy
  have hneg := neg_mem_graverBasis_iff.2 (hs g hg).1
  refine ⟨-g, hneg, mulVec_eq_zero_of_mem_graverBasis hneg, fun j => ?_, ?_⟩
  · have := isConformal_iff_toNat_le.1 (hs g hg).2 j
    have := hu j
    have := hv j
    simp only [Pi.sub_apply, Pi.neg_apply] at *
    omega
  · rw [← hφ_apply, map_neg]
    exact neg_pos.2 hgc

/-- Every test set contains the Graver basis. -/
theorem IsTestSet.graverBasis_subset (hT : A.IsTestSet T) : A.graverBasis ⊆ T := by
  intro g hg
  -- With the cost `g` and the bound `|g|`, the point `g⁺` can only be improved to `g⁻`.
  have hparts : (fun j => ((g j).toNat : ℤ)) - (fun j => ((-g j).toNat : ℤ)) = g :=
    funext fun j => by rw [Pi.sub_apply, Int.toNat_sub_toNat_neg]
  have hA : A *ᵥ (fun j => ((-g j).toNat : ℤ)) = A *ᵥ (fun j => ((g j).toNat : ℤ)) := by
    rw [eq_comm, ← sub_eq_zero, ← mulVec_sub, hparts, mulVec_eq_zero_of_mem_graverBasis hg]
  have hc : (fun j => (g j : ℝ)) ⬝ᵥ (fun j => ((-g j).toNat : ℝ)) <
      (fun j => (g j : ℝ)) ⬝ᵥ (fun j => ((g j).toNat : ℝ)) := by
    rw [← sub_pos, ← dotProduct_sub]
    have : (fun j => ((g j).toNat : ℝ)) - (fun j => ((-g j).toNat : ℝ)) = fun j => (g j : ℝ) :=
      funext fun j => by
        rw [Pi.sub_apply]
        exact_mod_cast Int.toNat_sub_toNat_neg (g j)
    rw [this, dotProduct_self_pos_iff]
    simpa only [ne_eq, funext_iff, Pi.zero_apply, Int.cast_eq_zero] using
      ne_zero_of_mem_graverBasis hg
  obtain ⟨t, htT, htA, ht, hct⟩ := hT (fun j => (g j).natAbs) (fun j => (g j).toNat)
    (fun j => (-g j).toNat) (fun j => (g j : ℝ)) (fun j => Int.toNat_le.2 Int.le_natAbs)
    (fun j => Int.toNat_le.2 (by simpa only [Int.natAbs_neg] using Int.le_natAbs (a := -g j)))
    hA hc
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at hct
  rwa [← eq_of_isConformal_of_mem_graverBasis hg ht0 htA
    (isConformal_iff_toNat_le.2 fun j => by have := ht j; omega)]

/-- A set of vectors is a test set exactly when it contains the Graver basis. -/
theorem isTestSet_iff_graverBasis_subset : A.IsTestSet T ↔ A.graverBasis ⊆ T :=
  ⟨IsTestSet.graverBasis_subset, A.isTestSet_graverBasis.mono⟩

/-- **The Graver basis is the least test set** (Graver, Sturmfels). The Graver basis of an integer
matrix is a test set, and it is contained in every test set. -/
theorem isLeast_graverBasis (A : Matrix κ ι ℤ) : IsLeast {T | A.IsTestSet T} A.graverBasis :=
  ⟨A.isTestSet_graverBasis, fun _ hT => IsTestSet.graverBasis_subset hT⟩

/-- The circuits are not a test set in general. For the matrix with rows `(1, 1, 1, 1)` and
`(0, 1, 2, 3)`, the bound `(1, 1, 1, 1)` and the cost `(1, 0, 0, 0)`, the only move that improves
`(1, 0, 0, 1)` is `(1, -1, -1, 1)`. It is not a circuit, because `(1, -2, 1, 0)` is a move of
smaller support. -/
example : ¬ (!![1, 1, 1, 1; 0, 1, 2, 3] : Matrix (Fin 2) (Fin 4) ℤ).IsTestSet
    (circuits !![1, 1, 1, 1; 0, 1, 2, 3]) := by
  intro h
  obtain ⟨t, ht, hA, hb, hc⟩ := h ![1, 1, 1, 1] ![1, 0, 0, 1] ![0, 1, 1, 0] ![1, 0, 0, 0]
    (by decide) (by decide) (by decide) (by simp [dotProduct, Fin.sum_univ_four])
  have h0 : t 0 + t 1 + t 2 + t 3 = 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_four] using congrFun hA 0
  have h1 : t 1 + 2 * t 2 + 3 * t 3 = 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_four] using congrFun hA 1
  have hc0 : 0 < t 0 := by simpa [dotProduct, Fin.sum_univ_four] using hc
  have b1 : t 1 ≤ 0 ∧ 0 - t 1 ≤ 1 := by simpa using hb 1
  have b2 : t 2 ≤ 0 ∧ 0 - t 2 ≤ 1 := by simpa using hb 2
  have h3 : t 3 = 0 := by
    simpa using mul_eq_mul_of_mem_circuits ht (h := ![1, -2, 1, 0]) (by decide)
      (fun j _ => by fin_cases j <;> simp <;> omega) 3 0
  omega

end Matrix
