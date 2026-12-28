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
set `MvPolynomial.negSet f` where it is negative and its zero set `MvPolynomial.zeroSet f`. For a
family `f` of polynomials and a vector `ε` of signs, one for each member of the family, we define
the sign class `MvPolynomial.signClass f ε`, the set of points at which every member has the sign
that `ε` gives it.

Polynomial partitioning cuts space along the zero set of a polynomial and controls how much of a
measure or of a finite set each open side carries. This file records the basic algebra of the
three sets and of the sign classes; their topology is in
`TauCeti.Topology.Algebra.MvPolynomial.SignSets`:

* the three sets are pairwise disjoint; when the order of `R` is linear they cover `σ → R`
  (`MvPolynomial.posSet_union_negSet_union_zeroSet`), so the complement of the zero set is the
  union of the two sign sets (`MvPolynomial.compl_zeroSet`);
* negation swaps the sign sets, a positive scalar preserves them and a negative one swaps them;
  the zero set of a product is the union of the zero sets, and the zero set of a divisor lies in
  that of the multiple (`MvPolynomial.zeroSet_subset_of_dvd`);
* over an infinite domain the zero set is everything exactly for the zero polynomial
  (`MvPolynomial.zeroSet_eq_univ_iff`);
* the sign classes of a family are pairwise disjoint (`MvPolynomial.pairwise_disjoint_signClass`);
  when the order of `R` is linear they cover exactly the points at which no member of the family
  vanishes (`MvPolynomial.iUnion_signClass`), which for a finite family over a nontrivial ring
  without zero divisors is the complement of the zero set of the product
  (`MvPolynomial.iUnion_signClass_eq_compl_zeroSet_prod`); one more polynomial `g` gives two sign
  classes for each old one, its intersections with `posSet g` and with `negSet g`, and leaves out
  the zeros of `g` (`MvPolynomial.signClass_snoc`).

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

/-- The zero set of a divisor of `g` lies in the zero set of `g`. -/
theorem zeroSet_subset_of_dvd {f g : MvPolynomial σ R} (h : f ∣ g) : zeroSet f ⊆ zeroSet g :=
  fun x hx => mem_zeroSet.2 (zero_dvd_iff.1 (mem_zeroSet.1 hx ▸ map_dvd (eval x) h))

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

section SignClass

open Function

variable {ι : Type*} [CommSemiring R]

/-- The sign class of the sign vector `ε` for a family `f` of polynomials: the set of points at
which `f j` is positive for every `j` with `ε j = true` and negative for every `j` with
`ε j = false`. When `R` is preordered, no member of the family vanishes at a point of a sign class
(`MvPolynomial.disjoint_signClass_zeroSet`). -/
def signClass [LT R] (f : ι → MvPolynomial σ R) (ε : ι → Bool) : Set (σ → R) :=
  {x | ∀ j, if ε j then 0 < eval x (f j) else eval x (f j) < 0}

/-- The sign class of `ε` for the family `f`, as the set of points at which every `f j` has the
sign that `ε j` prescribes. -/
theorem signClass_def [LT R] (f : ι → MvPolynomial σ R) (ε : ι → Bool) :
    signClass f ε = {x | ∀ j, if ε j then 0 < eval x (f j) else eval x (f j) < 0} :=
  (rfl)

/-- A point lies in the sign class of `ε` for the family `f` exactly when every `f j` is positive
at it if `ε j = true` and negative at it if `ε j = false`. -/
@[simp, grind =]
theorem mem_signClass [LT R] {f : ι → MvPolynomial σ R} {ε : ι → Bool} {x : σ → R} :
    x ∈ signClass f ε ↔ ∀ j, if ε j then 0 < eval x (f j) else eval x (f j) < 0 :=
  Iff.rfl

/-- A sign class is the intersection of the sign sets that its sign vector selects. -/
theorem signClass_eq_iInter [LT R] (f : ι → MvPolynomial σ R) (ε : ι → Bool) :
    signClass f ε = ⋂ j, if ε j then posSet (f j) else negSet (f j) := by
  ext x
  simp only [mem_signClass, mem_iInter]
  exact forall_congr' fun j => by cases ε j <;> simp

/-- A sign class lies in the positive set of every member of the family whose sign is `true`. -/
theorem signClass_subset_posSet [LT R] (f : ι → MvPolynomial σ R) {ε : ι → Bool} {j : ι}
    (hj : ε j = true) : signClass f ε ⊆ posSet (f j) :=
  fun _ hx => by simpa [hj] using mem_signClass.1 hx j

/-- A sign class lies in the negative set of every member of the family whose sign is `false`. -/
theorem signClass_subset_negSet [LT R] (f : ι → MvPolynomial σ R) {ε : ι → Bool} {j : ι}
    (hj : ε j = false) : signClass f ε ⊆ negSet (f j) :=
  fun _ hx => by simpa [hj] using mem_signClass.1 hx j

/-- The only sign class of the empty family is the whole space. -/
@[simp]
theorem signClass_of_isEmpty [LT R] [IsEmpty ι] (f : ι → MvPolynomial σ R) (ε : ι → Bool) :
    signClass f ε = univ :=
  eq_univ_of_forall fun _ => mem_signClass.2 isEmptyElim

/-- When `R` is preordered, a sign class is disjoint from the zero set of every member of the
family. -/
theorem disjoint_signClass_zeroSet [Preorder R] (f : ι → MvPolynomial σ R) (ε : ι → Bool)
    (j : ι) : Disjoint (signClass f ε) (zeroSet (f j)) := by
  cases hj : ε j
  · exact (disjoint_negSet_zeroSet (f j)).mono_left (signClass_subset_negSet f hj)
  · exact (disjoint_posSet_zeroSet (f j)).mono_left (signClass_subset_posSet f hj)

/-- When `R` is preordered, at a point of the sign class of `ε` the sign `ε j` is `true` exactly
when `f j` is positive. -/
theorem eq_true_iff_pos_of_mem_signClass [Preorder R] {f : ι → MvPolynomial σ R}
    {ε : ι → Bool} {x : σ → R} (hx : x ∈ signClass f ε) (j : ι) :
    ε j = true ↔ 0 < eval x (f j) :=
  ⟨fun hj => signClass_subset_posSet f hj hx, fun hpos => by
    by_contra hj
    exact lt_asymm hpos (signClass_subset_negSet f (Bool.eq_false_iff.2 hj) hx)⟩

/-- When `R` is preordered, at a point of the sign class of `ε` the sign `ε j` is `false` exactly
when `f j` is negative. -/
theorem eq_false_iff_neg_of_mem_signClass [Preorder R] {f : ι → MvPolynomial σ R}
    {ε : ι → Bool} {x : σ → R} (hx : x ∈ signClass f ε) (j : ι) :
    ε j = false ↔ eval x (f j) < 0 :=
  ⟨fun hj => signClass_subset_negSet f hj hx, fun hneg => by
    by_contra hj
    exact lt_asymm hneg (signClass_subset_posSet f (Bool.eq_true_of_ne_false hj) hx)⟩

/-- When `R` is preordered, the sign classes of distinct sign vectors are disjoint. -/
theorem pairwise_disjoint_signClass [Preorder R] (f : ι → MvPolynomial σ R) :
    Pairwise (Disjoint on signClass f) := by
  refine fun ε ε' hne => Set.disjoint_left.2 fun x hx hx' => hne ?_
  ext j
  exact Bool.eq_iff_iff.2 <| (eq_true_iff_pos_of_mem_signClass hx j).trans
    (eq_true_iff_pos_of_mem_signClass hx' j).symm

/-- Over a linearly ordered ring, the sign classes of a family cover exactly the points at which
no member of the family vanishes. For a finite family over a nontrivial ring without zero
divisors this is the complement of the zero set of the product, by
`MvPolynomial.iUnion_signClass_eq_compl_zeroSet_prod`. -/
theorem iUnion_signClass [LinearOrder R] (f : ι → MvPolynomial σ R) :
    ⋃ ε, signClass f ε = (⋃ j, zeroSet (f j))ᶜ := by
  ext x
  simp only [mem_iUnion, mem_compl_iff, mem_zeroSet, not_exists]
  refine ⟨fun ⟨ε, hx⟩ j => Set.disjoint_left.1 (disjoint_signClass_zeroSet f ε j) hx,
    fun h => ⟨fun j => decide (0 < eval x (f j)), fun j => ?_⟩⟩
  rcases lt_or_gt_of_ne (h j) with hj | hj
  · simp [hj, hj.not_gt]
  · simp [hj]

/-- Over a linearly ordered nontrivial ring without zero divisors, the sign classes of a finite
family cover exactly the complement of the zero set of the product of its members. -/
theorem iUnion_signClass_eq_compl_zeroSet_prod [LinearOrder R] [Nontrivial R] [NoZeroDivisors R]
    [Fintype ι] (f : ι → MvPolynomial σ R) :
    ⋃ ε, signClass f ε = (zeroSet (∏ j, f j))ᶜ := by
  simp [iUnion_signClass]

/-- After one polynomial `g` is added to a family, the sign classes are the intersections of the
old ones with the strict sign sets of `g`. The zeros of `g` lie in no new class. -/
theorem signClass_snoc [LT R] {J : ℕ} (f : Fin J → MvPolynomial σ R) (g : MvPolynomial σ R)
    (ε : Fin J → Bool) (b : Bool) :
    signClass (Fin.snoc f g : Fin (J + 1) → MvPolynomial σ R)
        (Fin.snoc ε b : Fin (J + 1) → Bool) =
      signClass f ε ∩ if b then posSet g else negSet g := by
  ext x
  cases b <;> simp [Fin.forall_fin_succ']

/-! The sign classes of the family of the coordinates are the strict orthants. A sign class can be
empty: for the family `(x, x)` on the line, no point lies in the class of the signs `(-, +)`. -/

example (ε : σ → Bool) :
    signClass (X : σ → MvPolynomial σ ℤ) ε = {x | ∀ i, if ε i then 0 < x i else x i < 0} := by
  ext x
  simp

example : signClass (fun _ : Bool => (X () : MvPolynomial Unit ℤ)) id = ∅ := by
  ext x
  simpa using fun h : x () < 0 => h.le

end SignClass

end MvPolynomial
