/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Sign sets and zero sets of multivariate polynomials

For a multivariate polynomial `f` over an ordered commutative ring `R` we define the three sets
into which `f` cuts the space `σ → R`: the set `MvPolynomial.posSet f` where `f` is positive, the
set `MvPolynomial.negSet f` where it is negative and its zero set `MvPolynomial.zeroSet f`.

Polynomial partitioning cuts space along the zero set of a polynomial and controls how much of a
measure or of a finite set each open side carries. This file records the basic algebra of the
three sets; their topology is in `TauCeti.Topology.Algebra.MvPolynomial.SignSets`:

* the three sets are pairwise disjoint and cover `σ → R`
  (`MvPolynomial.posSet_union_negSet_union_zeroSet`), so the complement of the zero set is the
  union of the two sign sets (`MvPolynomial.compl_zeroSet`);
* negation swaps the sign sets, a positive scalar preserves them and a negative one swaps them;
  the zero set of a product is the union of the zero sets;
* over an infinite domain the zero set is everything exactly for the zero polynomial
  (`MvPolynomial.zeroSet_eq_univ_iff`).

For a family `f` of polynomials and a sign vector `s`, the sign class `MvPolynomial.signClass f s`
is the set of points where each `f j` has the sign prescribed by `s j`. Polynomial partitioning
cuts space into the sign classes of a family of polynomials: the classes of distinct sign vectors
are disjoint (`MvPolynomial.pairwise_disjoint_signClass`), they cover the complement of the zero
set of the product (`MvPolynomial.iUnion_signClass_eq_compl_zeroSet_prod`), and adding one
polynomial to the family splits each class into its positive and negative parts
(`MvPolynomial.signClass_snoc`).

## References

* Larry Guth and Nets Hawk Katz, *On the Erdős distinct distances problem in the plane*,
  Ann. of Math. 181 (2015), §4.
* Haim Kaplan, Jiří Matoušek and Micha Sharir, *Simple proofs of classical theorems in discrete
  geometry via the Guth–Katz polynomial partitioning technique*, Discrete Comput. Geom. 48 (2012),
  §2.
-/

public section

open Set

namespace MvPolynomial

variable {σ R : Type*}

section Defs

variable [CommSemiring R]

/-- The set of points where the polynomial `f` is positive. -/
def posSet [LT R] (f : MvPolynomial σ R) : Set (σ → R) :=
  {x | 0 < eval x f}

/-- The set of points where the polynomial `f` is negative. -/
def negSet [LT R] (f : MvPolynomial σ R) : Set (σ → R) :=
  {x | eval x f < 0}

/-- The zero set of the polynomial `f`, the set of points where it vanishes. -/
def zeroSet (f : MvPolynomial σ R) : Set (σ → R) :=
  {x | eval x f = 0}

theorem posSet_def [LT R] (f : MvPolynomial σ R) : posSet f = {x | 0 < eval x f} :=
  (rfl)

theorem negSet_def [LT R] (f : MvPolynomial σ R) : negSet f = {x | eval x f < 0} :=
  (rfl)

theorem zeroSet_def (f : MvPolynomial σ R) : zeroSet f = {x | eval x f = 0} :=
  (rfl)

/-- The zero set of `f` is the preimage of `0` under evaluation of `f`. -/
theorem zeroSet_eq_preimage (f : MvPolynomial σ R) : zeroSet f = (fun x => eval x f) ⁻¹' {0} :=
  (rfl)

@[simp, grind =]
theorem mem_posSet [LT R] {f : MvPolynomial σ R} {x : σ → R} : x ∈ posSet f ↔ 0 < eval x f :=
  Iff.rfl

@[simp, grind =]
theorem mem_negSet [LT R] {f : MvPolynomial σ R} {x : σ → R} : x ∈ negSet f ↔ eval x f < 0 :=
  Iff.rfl

@[simp, grind =]
theorem mem_zeroSet {f : MvPolynomial σ R} {x : σ → R} : x ∈ zeroSet f ↔ eval x f = 0 :=
  Iff.rfl

@[simp]
theorem posSet_zero [Preorder R] : posSet (0 : MvPolynomial σ R) = ∅ := by
  ext; simp

@[simp]
theorem negSet_zero [Preorder R] : negSet (0 : MvPolynomial σ R) = ∅ := by
  ext; simp

@[simp]
theorem zeroSet_zero : zeroSet (0 : MvPolynomial σ R) = univ := by
  ext; simp

@[simp]
theorem zeroSet_mul [NoZeroDivisors R] (f g : MvPolynomial σ R) :
    zeroSet (f * g) = zeroSet f ∪ zeroSet g := by
  ext; simp

theorem zeroSet_smul [NoZeroDivisors R] {c : R} (hc : c ≠ 0) (f : MvPolynomial σ R) :
    zeroSet (c • f) = zeroSet f := by
  ext; simp [smul_eval, hc]

@[simp]
theorem zeroSet_prod [Nontrivial R] [NoZeroDivisors R] {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ R) : zeroSet (∏ j ∈ s, f j) = ⋃ j ∈ s, zeroSet (f j) := by
  ext; simp [Finset.prod_eq_zero_iff]

end Defs

section Order

variable [CommSemiring R]

theorem disjoint_posSet_negSet [Preorder R] (f : MvPolynomial σ R) :
    Disjoint (posSet f) (negSet f) :=
  Set.disjoint_left.2 fun _ hpos hneg => lt_asymm hpos hneg

theorem disjoint_posSet_zeroSet [Preorder R] (f : MvPolynomial σ R) :
    Disjoint (posSet f) (zeroSet f) :=
  Set.disjoint_left.2 fun _ hpos hzero => hpos.ne' hzero

theorem disjoint_negSet_zeroSet [Preorder R] (f : MvPolynomial σ R) :
    Disjoint (negSet f) (zeroSet f) :=
  Set.disjoint_left.2 fun _ hneg hzero => hneg.ne hzero

theorem posSet_union_negSet_union_zeroSet [LinearOrder R] (f : MvPolynomial σ R) :
    posSet f ∪ negSet f ∪ zeroSet f = univ := by
  ext x
  simp only [mem_union, mem_posSet, mem_negSet, mem_zeroSet, mem_univ, iff_true]
  rcases lt_trichotomy (eval x f) 0 with h | h | h <;> simp [h]

/-- Off its zero set a polynomial is positive or negative. -/
theorem compl_zeroSet [LinearOrder R] (f : MvPolynomial σ R) :
    (zeroSet f)ᶜ = posSet f ∪ negSet f := by
  ext x
  simp only [mem_compl_iff, mem_zeroSet, mem_union, mem_posSet, mem_negSet]
  exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim ne_of_gt ne_of_lt⟩

end Order

section SignClass

variable [CommSemiring R] {ι : Type*}

/-- The sign class of a family `f` of polynomials for a sign vector `s`: the set of points where
`f j` is positive for every `j` with `s j = true` and negative for every `j` with `s j = false`.
The sign classes of the distinct sign vectors partition the complement of the union of the zero
sets of the `f j` (`MvPolynomial.iUnion_signClass`). -/
def signClass [LT R] (f : ι → MvPolynomial σ R) (s : ι → Bool) : Set (σ → R) :=
  ⋂ j, if s j then posSet (f j) else negSet (f j)

theorem signClass_def [LT R] (f : ι → MvPolynomial σ R) (s : ι → Bool) :
    signClass f s = ⋂ j, if s j then posSet (f j) else negSet (f j) :=
  (rfl)

@[simp, grind =]
theorem mem_signClass [LT R] {f : ι → MvPolynomial σ R} {s : ι → Bool} {x : σ → R} :
    x ∈ signClass f s ↔ ∀ j, if s j then 0 < eval x (f j) else eval x (f j) < 0 := by
  simp only [signClass, mem_iInter]
  exact forall_congr' fun j => by split_ifs <;> rfl

/-- The empty family has a single sign class, the whole space. -/
@[simp]
theorem signClass_of_isEmpty [LT R] [IsEmpty ι] (f : ι → MvPolynomial σ R) (s : ι → Bool) :
    signClass f s = univ := by
  ext; simp

theorem signClass_subset_posSet [LT R] {f : ι → MvPolynomial σ R} {s : ι → Bool} {j : ι}
    (hj : s j = true) : signClass f s ⊆ posSet (f j) := fun x hx => by
  simpa [hj] using mem_signClass.1 hx j

theorem signClass_subset_negSet [LT R] {f : ι → MvPolynomial σ R} {s : ι → Bool} {j : ι}
    (hj : s j = false) : signClass f s ⊆ negSet (f j) := fun x hx => by
  simpa [hj] using mem_signClass.1 hx j

open Function in
/-- The sign classes of distinct sign vectors are disjoint. -/
theorem pairwise_disjoint_signClass [Preorder R] (f : ι → MvPolynomial σ R) :
    Pairwise (Disjoint on signClass f) := by
  intro s t hst
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hst
  cases hs : s j <;> cases ht : t j <;> simp only [hs, ht, ne_eq, not_true_eq_false] at hj
  · exact (disjoint_posSet_negSet (f j)).symm.mono (signClass_subset_negSet hs)
      (signClass_subset_posSet ht)
  · exact (disjoint_posSet_negSet (f j)).mono (signClass_subset_posSet hs)
      (signClass_subset_negSet ht)

/-- Adding a polynomial `g` to a family `f` splits the sign class of `f` for `s` into the part
where `g` is positive and the part where `g` is negative. -/
@[simp]
theorem signClass_snoc [LT R] {J : ℕ} (f : Fin J → MvPolynomial σ R) (g : MvPolynomial σ R)
    (s : Fin J → Bool) (b : Bool) :
    signClass (Fin.snoc f g : Fin (J + 1) → MvPolynomial σ R) (Fin.snoc s b) =
      signClass f s ∩ if b then posSet g else negSet g := by
  ext x
  cases b <;> simp [Fin.forall_fin_succ']

/-- The sign classes of a family `f` cover exactly the points where no `f j` vanishes. -/
theorem iUnion_signClass [LinearOrder R] (f : ι → MvPolynomial σ R) :
    ⋃ s, signClass f s = (⋃ j, zeroSet (f j))ᶜ := by
  ext x
  simp only [mem_iUnion, mem_compl_iff, mem_zeroSet, not_exists]
  refine ⟨fun ⟨s, hs⟩ j => ?_, fun h => ⟨fun j => decide (0 < eval x (f j)), ?_⟩⟩
  · have := mem_signClass.1 hs j
    split_ifs at this
    exacts [this.ne', this.ne]
  · refine mem_signClass.2 fun j => ?_
    by_cases hj : 0 < eval x (f j)
    · simp [hj]
    · simpa [hj] using lt_of_le_of_ne (not_lt.1 hj) (h j)

/-- The sign classes of a finite family `f` cover exactly the complement of the zero set of the
product of the `f j`. -/
theorem iUnion_signClass_eq_compl_zeroSet_prod [LinearOrder R] [Nontrivial R] [NoZeroDivisors R]
    [Fintype ι] (f : ι → MvPolynomial σ R) :
    ⋃ s, signClass f s = (zeroSet (∏ j, f j))ᶜ := by
  simp [iUnion_signClass]

end SignClass

section Ring

variable [CommRing R]

@[simp]
theorem zeroSet_neg (f : MvPolynomial σ R) : zeroSet (-f) = zeroSet f := by
  ext; simp

variable [PartialOrder R] [IsOrderedAddMonoid R]

@[simp]
theorem posSet_neg (f : MvPolynomial σ R) : posSet (-f) = negSet f := by
  ext; simp

@[simp]
theorem negSet_neg (f : MvPolynomial σ R) : negSet (-f) = posSet f := by
  ext; simp

end Ring

section Smul

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {c : R}

theorem posSet_smul_of_pos (hc : 0 < c) (f : MvPolynomial σ R) : posSet (c • f) = posSet f := by
  ext; simp [smul_eval, mul_pos_iff_of_pos_left hc]

theorem negSet_smul_of_pos (hc : 0 < c) (f : MvPolynomial σ R) : negSet (c • f) = negSet f := by
  ext; simp [smul_eval, mul_neg_iff, hc, hc.not_gt]

theorem posSet_smul_of_neg (hc : c < 0) (f : MvPolynomial σ R) : posSet (c • f) = negSet f := by
  ext; simp [smul_eval, mul_pos_iff, hc, hc.not_gt]

theorem negSet_smul_of_neg (hc : c < 0) (f : MvPolynomial σ R) : negSet (c • f) = posSet f := by
  ext; simp [smul_eval, mul_neg_iff, hc, hc.not_gt]

end Smul

/-- Over an infinite integral domain, the zero set of a polynomial is the whole space exactly when
the polynomial is zero. -/
theorem zeroSet_eq_univ_iff [CommRing R] [IsDomain R] [Infinite R] {f : MvPolynomial σ R} :
    zeroSet f = univ ↔ f = 0 := by
  refine ⟨fun h => funext fun x => ?_, fun h => h ▸ zeroSet_zero⟩
  simpa using h.ge (mem_univ x)

end MvPolynomial
