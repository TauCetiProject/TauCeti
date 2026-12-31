/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Data.Int.Interval
public import TauCeti.LinearAlgebra.RootSystem.Affine.CartanMatrix
public import TauCeti.LinearAlgebra.RootSystem.Chamber
public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Basis
import TauCeti.LinearAlgebra.RootSystem.Dominance

/-!
# The fundamental alcove of a base

Let `b` be a base of a finite, reduced, irreducible, crystallographic root pairing `P` over a
linearly ordered coefficient ring, with simple roots `αᵢ` and highest root `θ`. The roots are
functionals `α(x) = ⟨α, x⟩` on the coweight space `N`, and the affine root hyperplanes
`H_{α,k} = {x | α(x) = k}`, for `α` a root and `k` an integer, cut `N` into the *alcoves*. The
**fundamental alcove** is

`A = {x ∈ N | αᵢ(x) > 0 for every simple root αᵢ, and θ(x) < 1}`,

the part of the open dominant chamber below the affine wall `θ = 1`. Its walls are the zero sets
of the affine functions `αᵢ` and `1 - θ`; classically the reflections in these walls generate the
affine Weyl group, and the affine Cartan matrix `RootPairing.Base.affineCartanMatrix` records how
the walls meet.

The main theorem identifies `A` with the set of points where every positive root takes a value
strictly between `0` and `1`. One inclusion is the definition, as the simple roots and `θ` are
positive. For the other, a positive root `α` is a nonnegative combination of the simple roots, so
`α(x) > 0` on `A` (`RootPairing.root'_pos_of_isPos`), and `θ - α` lies in the positive root cone
`Q⁺` (`RootPairing.Base.root_highestRoot_sub_mem_posRootCone`), so `α(x) ≤ θ(x) < 1`
(`RootPairing.root'_le_root'_highestRoot`). Consequently every root, positive or negative, takes
values in an open interval between consecutive integers on `A`, and this interval depends only on
the sign of the root. So `A` meets none of the hyperplanes `H_{α,k}`, and a point lies in `A`
exactly when it lies on the same side as `A` of every one of them: when `A` is nonempty, it is one
of the alcoves, a cell of the affine root-hyperplane arrangement.

The alcove is convex, as an intersection of open half-spaces. Over a linearly ordered field it is
nonempty: the simple roots take arbitrary prescribed values at some point of `N`
(`RootPairing.Base.exists_forall_root'_eq`), and the point at which each of them takes the value
`1 / (ht(θ) + 1)` lies in `A`.

The alcove lives on the coweight space because the roots act on it, as in the classical setting
where `N = Hom(ℤΦ, ℝ)` contains the coroot lattice. Over the same space the dominant chamber is the
open dominant chamber of the flipped pairing `P.flip`, which contains `A`.

## Main definitions

* `RootPairing.fundamentalAlcove`: the open fundamental alcove of a base.
* `RootPairing.closedFundamentalAlcove`: the closed fundamental alcove, cut out by the
  non-strict inequalities.
* `RootPairing.separatingAffineRoots`: the affine roots `αⱼ - k` positive at one point and negative
  at another; for a reduced pairing over a linearly ordered field, one for each affine root
  hyperplane separating the two points.
* `RootPairing.Base.affineSimpleRoot`: the affine simple roots `a₀ = 1 - θ` and `aᵢ = αᵢ`,
  indexed by the nodes of the affine Dynkin diagram, whose zero sets are the walls of the
  fundamental alcove.

## Main results

* `RootPairing.fundamentalAlcove_subset_openDominantChamber`: the fundamental alcove lies in the
  open dominant chamber of `P.flip`.
* `RootPairing.mem_fundamentalAlcove_iff_forall_isPos`: **the fundamental alcove is the set of
  points where every positive root takes a value in the open interval `(0, 1)`.**
* `RootPairing.abs_root'_le_one_of_mem_closedFundamentalAlcove`: every root takes a value between
  `-1` and `1` on the closed fundamental alcove.
* `RootPairing.exists_intCast_lt_root'_lt`: on the fundamental alcove each root takes its values in
  a fixed open interval `(n, n + 1)` with `n` an integer.
* `RootPairing.root'_ne_intCast_of_mem_fundamentalAlcove`: the fundamental alcove meets no affine
  root hyperplane.
* `RootPairing.mem_fundamentalAlcove_iff_of_mem`: **the fundamental alcove is a cell of the affine
  root-hyperplane arrangement**: a point lies in it exactly when it lies on no affine root
  hyperplane and on the same side as a given point of the alcove of each of them.
* `RootPairing.mem_fundamentalAlcove_iff_mem_closedFundamentalAlcove`: the fundamental alcove is
  the part of the closed fundamental alcove lying on no affine root hyperplane.
* `RootPairing.root'_apply_le_intCast_of_separatingAffineRoots_eq_empty`: if no affine root
  separates `x` from `y`, and `αᵢ ∘ f` is a root functional plus an integer, no affine root
  `m - αᵢ` separates `f x` from `f y`.
* `RootPairing.separatingAffineRoots_eq_empty_of_mem_closedFundamentalAlcove`: no affine root
  separates two points of the closed fundamental alcove.
* `RootPairing.separatingAffineRoots_eq_of_mem_fundamentalAlcove`: the affine roots separating a
  point of the fundamental alcove from `z` do not depend on the point of the alcove.
* `RootPairing.ncard_separatingAffineRoots_eq_add`: the number of separating affine roots is
  additive along `x`, `y`, `z` when no affine root is negative at `y` and positive at `x` and `z`.
* `RootPairing.convex_fundamentalAlcove`: the fundamental alcove is convex.
* `RootPairing.mem_fundamentalAlcove_iff_forall_affineSimpleRoot_pos`: the fundamental alcove is
  the set of points at which every affine simple root is positive.
* `RootPairing.mem_closedFundamentalAlcove_iff_forall_affineSimpleRoot_nonneg`: the closed
  fundamental alcove is the set of points at which every affine simple root is nonnegative.
* `RootPairing.Base.exists_affineSimpleRoot_apply_eq_root'_add`: a map which carries roots to roots
  plus integers, such as an element of the affine Weyl group, carries the affine simple roots to
  roots plus integers.
* `RootPairing.Base.sum_affineMarks_mul_affineSimpleRoot`: the null-root relation `∑ₖ mₖ aₖ = 1`,
  where the marks `mₖ` are the coefficients of `θ` and `m₀ = 1`.
* `RootPairing.Base.root'_sub_eq_affineSimpleRoot_or_eq_neg`: a point of the open facet of a wall of
  the fundamental alcove lies on no other affine root hyperplane.
* `RootPairing.Base.root'_add_pos_iff_exists_eq_sum_affineSimpleRoot`: **the affine roots which are
  positive on the fundamental alcove are combinations of the affine simple roots with coefficients
  in `ℕ`.**
* `RootPairing.Base.exists_affineSimpleRoot_eq_of_height_eq_one`: an affine root `α + n` of height
  `ht(α) + n (ht(θ) + 1) = 1` is an affine simple root.
* `RootPairing.Base.affineSimpleRoot_fundamentalCoweightBasis_of_mem_specialNodes` and
  `RootPairing.Base.exists_mem_coweightLattice_affineSimpleRoot_eq`: at a special node `k` the
  closed fundamental alcove has a vertex in the coweight lattice, the origin for `k = 0` and the
  fundamental coweight `ϖⱼ` for `k = j`.
* `RootPairing.exists_mem_fundamentalAlcove_root'_eq_height_div`: over a linearly ordered field
  the fundamental alcove contains a point at which every root `α` takes the value
  `ht(α) / (ht(θ) + 1)`.
* `RootPairing.fundamentalAlcove_nonempty`: so the fundamental alcove is nonempty.
* `RootPairing.Base.exists_forall_isPos_root'_mem_Ioo`: for a root pairing which may be reducible,
  there is a point at which every positive root takes a value in `(0, 1)`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. V, §1–§3 (alcoves of an affine
  hyperplane arrangement) and Ch. VI, §2.2 (the fundamental alcove of an irreducible root system).
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge Studies in Advanced
  Mathematics 29, Chapter 4, §4.3 (alcoves).
-/

public section

namespace RootPairing

open Set TauCeti

section CommRing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) (b : P.Base)

section Definition

variable [CharZero R] [Finite ι] [Nonempty ι] [Preorder R]

/-- The **open fundamental alcove** of a base `b`: the points of the coweight space at which every
simple root is positive and the highest root `θ = b.highestRoot` is less than `1`.

When `P` is crystallographic, reduced and irreducible, so that `θ` is the highest root rather than
merely a root of maximal height, the coefficient ring is linearly ordered and the alcove is
nonempty, it is a cell of the affine root-hyperplane arrangement
(`RootPairing.mem_fundamentalAlcove_iff_of_mem`). Over a linearly ordered field it is nonempty
(`RootPairing.fundamentalAlcove_nonempty`). -/
def fundamentalAlcove : Set N :=
  {x | (∀ i ∈ b.support, 0 < P.root' i x) ∧ P.root' b.highestRoot x < 1}

/-- Membership in the fundamental alcove. -/
@[simp]
lemma mem_fundamentalAlcove {x : N} :
    x ∈ fundamentalAlcove P b ↔
      (∀ i ∈ b.support, 0 < P.root' i x) ∧ P.root' b.highestRoot x < 1 :=
  Iff.rfl

/-- The fundamental alcove lies in the open dominant chamber of the flipped pairing, the points of
the coweight space at which every simple root is positive. -/
lemma fundamentalAlcove_subset_openDominantChamber :
    fundamentalAlcove P b ⊆ openDominantChamber P.flip b.flip := fun x hx ↦
  (mem_openDominantChamber P.flip b.flip x).mpr fun i hi ↦ by simpa using hx.1 i (by simpa using hi)

/-- The **closed fundamental alcove** of a base `b`: the points of the coweight space at which every
simple root is nonnegative and the highest root `θ = b.highestRoot` is at most `1`. For a real root
system it is the closure of `RootPairing.fundamentalAlcove`. Over an archimedean ring the affine
Weyl group carries every point into it
(`RootPairing.exists_mem_affineWeylGroup_apply_mem_closedFundamentalAlcove`). -/
def closedFundamentalAlcove : Set N :=
  {x | (∀ i ∈ b.support, 0 ≤ P.root' i x) ∧ P.root' b.highestRoot x ≤ 1}

/-- Membership in the closed fundamental alcove. -/
@[simp]
lemma mem_closedFundamentalAlcove {x : N} :
    x ∈ closedFundamentalAlcove P b ↔
      (∀ i ∈ b.support, 0 ≤ P.root' i x) ∧ P.root' b.highestRoot x ≤ 1 :=
  Iff.rfl

/-- The fundamental alcove lies in the closed fundamental alcove. -/
lemma fundamentalAlcove_subset_closedFundamentalAlcove :
    fundamentalAlcove P b ⊆ closedFundamentalAlcove P b := fun _ hx ↦
  ⟨fun i hi ↦ (hx.1 i hi).le, hx.2.le⟩

end Definition

/-! ### The fundamental alcove as a cell of the affine root-hyperplane arrangement -/

section Alcove

variable [LinearOrder R] [IsStrictOrderedRing R] [Finite ι] [Nonempty ι] {P b} {x y : N}

/-- The fundamental alcove is convex: it is an intersection of open half-spaces. -/
theorem convex_fundamentalAlcove : Convex R (fundamentalAlcove P b) := by
  have h : fundamentalAlcove P b =
      (⋂ i ∈ b.support, {x | 0 < P.root' i x}) ∩ {x | P.root' b.highestRoot x < 1} := by
    ext x
    simp [mem_fundamentalAlcove]
  rw [h]
  exact (convex_iInter₂ fun i _ ↦ convex_halfSpace_gt (P.root' i).isLinear 0).inter
    (convex_halfSpace_lt (P.root' _).isLinear 1)

/-- The origin lies in the closed fundamental alcove: it is the vertex of the alcove opposite the
wall `θ = 1`. -/
theorem zero_mem_closedFundamentalAlcove : (0 : N) ∈ closedFundamentalAlcove P b :=
  ⟨fun _ _ ↦ by simp, by simp⟩

variable [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

/-- Every root is less than `1` on the fundamental alcove. -/
theorem root'_lt_one_of_mem_fundamentalAlcove (hx : x ∈ fundamentalAlcove P b) (j : ι) :
    P.root' j x < 1 :=
  (root'_le_root'_highestRoot (fun i hi ↦ (hx.1 i hi).le) j).trans_lt hx.2

/-- Every root is greater than `-1` on the fundamental alcove. -/
theorem neg_one_lt_root'_of_mem_fundamentalAlcove (hx : x ∈ fundamentalAlcove P b) (j : ι) :
    -1 < P.root' j x := by
  let := P.indexNeg
  have h := root'_lt_one_of_mem_fundamentalAlcove hx (-j)
  simp only [root', root_neg_index, map_neg, LinearMap.neg_apply] at h
  linarith

/-- Every root takes a value between `-1` and `1` on the closed fundamental alcove. -/
theorem abs_root'_le_one_of_mem_closedFundamentalAlcove (hx : x ∈ closedFundamentalAlcove P b)
    (i : ι) : |P.root' i x| ≤ 1 := by
  obtain ⟨hsimple, hθ⟩ := (mem_closedFundamentalAlcove P b).mp hx
  let := P.indexNeg
  have h₁ := (root'_le_root'_highestRoot hsimple i).trans hθ
  have h₂ := (root'_le_root'_highestRoot hsimple (-i)).trans hθ
  simp only [root', root_neg_index, map_neg, LinearMap.neg_apply] at h₂
  exact abs_le.mpr ⟨by linarith, h₁⟩

/-- Every root is bounded below by an integer at a point of the fundamental alcove: it is greater
than `-1` there. -/
theorem exists_intCast_lt_root'_of_mem_fundamentalAlcove (hx : x ∈ fundamentalAlcove P b)
    (j : ι) : ∃ n : ℤ, (n : R) < P.root' j x :=
  ⟨-1, by simpa using neg_one_lt_root'_of_mem_fundamentalAlcove hx j⟩

/-- **The fundamental alcove is the set of points where every positive root takes a value in the
open interval `(0, 1)`.** -/
theorem mem_fundamentalAlcove_iff_forall_isPos :
    x ∈ fundamentalAlcove P b ↔ ∀ j, b.IsPos j → 0 < P.root' j x ∧ P.root' j x < 1 :=
  ⟨fun hx _ hj ↦ ⟨root'_pos_of_isPos hx.1 hj,
      root'_lt_one_of_mem_fundamentalAlcove hx _⟩,
    fun h ↦ ⟨fun i hi ↦ (h i (b.isPos_of_mem_support hi)).1, (h _ b.isPos_highestRoot).2⟩⟩

/-- **On the fundamental alcove every root stays between two consecutive integers**: for each
root there is an integer `n`, namely `0` for a positive root and `-1` for a negative one, such
that the root takes its values in the open interval `(n, n + 1)` on the whole alcove. -/
theorem exists_intCast_lt_root'_lt (j : ι) :
    ∃ n : ℤ, ∀ x ∈ fundamentalAlcove P b, (n : R) < P.root' j x ∧ P.root' j x < n + 1 := by
  by_cases hj : b.IsPos j
  · exact ⟨0, fun x hx ↦ by simpa using ⟨root'_pos_of_isPos hx.1 hj,
      root'_lt_one_of_mem_fundamentalAlcove hx j⟩⟩
  · exact ⟨-1, fun x hx ↦ by simpa using ⟨neg_one_lt_root'_of_mem_fundamentalAlcove hx j,
      root'_neg_of_not_isPos hx.1 hj⟩⟩

/-- **The fundamental alcove meets no affine root hyperplane**: no root takes an integer value on
it. -/
theorem root'_ne_intCast_of_mem_fundamentalAlcove (hx : x ∈ fundamentalAlcove P b) (j : ι)
    (k : ℤ) : P.root' j x ≠ k := by
  obtain ⟨n, hn⟩ := exists_intCast_lt_root'_lt (P := P) (b := b) j
  obtain ⟨h₁, h₂⟩ := hn x hx
  rintro h
  rw [h] at h₁ h₂
  have h₁' : n < k := by exact_mod_cast h₁
  have h₂' : k < n + 1 := by exact_mod_cast h₂
  omega

/-- **The fundamental alcove is a cell of the affine root-hyperplane arrangement.** Given a point
`x` of the alcove, a point `y` lies in the alcove exactly when, for every root `α` and every
integer `k`, it does not lie on the hyperplane `α = k` and lies on the same side of it as `x`. -/
theorem mem_fundamentalAlcove_iff_of_mem (hx : x ∈ fundamentalAlcove P b) :
    y ∈ fundamentalAlcove P b ↔
      ∀ j (k : ℤ), ((k : R) < P.root' j y ↔ (k : R) < P.root' j x) ∧ P.root' j y ≠ k := by
  refine ⟨fun hy j k ↦ ⟨?_, root'_ne_intCast_of_mem_fundamentalAlcove hy j k⟩, fun h ↦ ?_⟩
  · -- both values lie in the same interval `(n, n + 1)`, where `k < v` means `k ≤ n`
    obtain ⟨n, hn⟩ := exists_intCast_lt_root'_lt (P := P) (b := b) j
    have key : ∀ v : R, (n : R) < v → v < n + 1 → ((k : R) < v ↔ k ≤ n) := fun v h₁ h₂ ↦
      ⟨fun h ↦ Int.lt_add_one_iff.mp (by exact_mod_cast h.trans h₂),
        fun h ↦ lt_of_le_of_lt (by exact_mod_cast h) h₁⟩
    rw [key _ (hn x hx).1 (hn x hx).2, key _ (hn y hy).1 (hn y hy).2]
  · refine ⟨fun i hi ↦ ?_, ?_⟩
    · simpa using (h i 0).1.mpr (by simpa using hx.1 i hi)
    · obtain ⟨h₁, h₂⟩ := h b.highestRoot 1
      push_cast at h₁ h₂
      exact lt_of_le_of_ne (not_lt.mp fun h' ↦ hx.2.not_gt (h₁.mp h')) h₂

/-- **The fundamental alcove is the part of the closed fundamental alcove lying on no affine root
hyperplane.** -/
theorem mem_fundamentalAlcove_iff_mem_closedFundamentalAlcove :
    x ∈ fundamentalAlcove P b ↔
      x ∈ closedFundamentalAlcove P b ∧ ∀ j (k : ℤ), P.root' j x ≠ k := by
  refine ⟨fun hx ↦ ⟨fundamentalAlcove_subset_closedFundamentalAlcove P b hx,
    root'_ne_intCast_of_mem_fundamentalAlcove hx⟩, fun ⟨hx, h⟩ ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
  · exact (hx.1 i hi).lt_of_ne' (by simpa using h i 0)
  · exact hx.2.lt_of_ne (by simpa using h b.highestRoot 1)

end Alcove

/-! ### The affine roots separating two points -/

section SeparatingAffineRoots

variable [Preorder R]

/-- The **affine roots separating `x` from `y`**: the affine roots `αⱼ - k`, encoded as pairs
`(j, k)` of a root index and an integer, that are positive at `x` and negative at `y`. The
definition only needs a preorder on `R`. Over a linearly ordered field, each affine root
hyperplane `αⱼ = k` strictly separating `x` from `y` gives one of them, `(j, k)` or `(-j, -k)`
according to the side on which `x` lies. The set counts indexed affine roots rather than
hyperplanes: in a nonreduced pairing, where `2αⱼ` may also be a root, the affine roots `αⱼ - k`
and `2αⱼ - 2k` have the same hyperplane. When `R` is a linearly ordered field and `P` is reduced,
the set has exactly one element for each separating hyperplane. -/
def separatingAffineRoots (x y : N) : Set (ι × ℤ) :=
  {p | (p.2 : R) < P.root' p.1 x ∧ P.root' p.1 y < p.2}

@[simp]
lemma mem_separatingAffineRoots {x y : N} {p : ι × ℤ} :
    p ∈ P.separatingAffineRoots x y ↔ (p.2 : R) < P.root' p.1 x ∧ P.root' p.1 y < p.2 :=
  Iff.rfl

/-- No affine root separates a point from itself. -/
@[simp]
lemma separatingAffineRoots_self (x : N) : P.separatingAffineRoots x x = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h ↦ lt_asymm h.1 h.2

end SeparatingAffineRoots

variable {P} in
/-- Suppose that no affine root separates `x` from `y`, and let `f` be a map such that `αᵢ ∘ f` is a
root functional plus an integer. If `αᵢ` is below the integer `m` at `f x`, then it is at most `m`
at `f y`. This applies to every root `αᵢ` if `f` permutes the affine roots. -/
theorem root'_apply_le_intCast_of_separatingAffineRoots_eq_empty [LinearOrder R]
    [IsOrderedAddMonoid R] {f : N → N} {i : ι}
    (hf : ∃ (j : ι) (n : ℤ), ∀ x, P.root' i (f x) = P.root' j x + n) {x y : N}
    (hxy : P.separatingAffineRoots x y = ∅) {m : ℤ} (h : P.root' i (f x) < m) :
    P.root' i (f y) ≤ m := by
  obtain ⟨j, n, hn⟩ := hf
  by_contra! hlt
  -- otherwise the affine root `-αⱼ - (n - m)` separates `x` from `y`
  refine Set.eq_empty_iff_forall_notMem.mp hxy (P.reflectionPerm j j, n - m)
    (P.mem_separatingAffineRoots.mpr ?_)
  rw [hn] at h hlt
  rw [root'_reflectionPerm_self, LinearMap.neg_apply, LinearMap.neg_apply, Int.cast_sub]
  exact ⟨by rwa [sub_lt_iff_lt_add, ← sub_eq_neg_add, lt_sub_iff_add_lt, add_comm],
    by rwa [lt_sub_iff_add_lt, neg_add_lt_iff_lt_add]⟩

/-- Finitely many affine roots separate `x` from `y`, for a finite root pairing over a commutative
ring with a partial order for which addition is monotone and `0 < 1`, when every root is bounded
above by an integer at `x` and below by an integer at `y`. -/
theorem finite_separatingAffineRoots {R M N : Type*} [CommRing R] [PartialOrder R]
    [AddLeftMono R] [ZeroLEOneClass R] [NeZero (1 : R)] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} [Finite ι] {x y : N} (hx : ∀ j, ∃ n : ℤ, P.root' j x < n)
    (hy : ∀ j, ∃ n : ℤ, (n : R) < P.root' j y) : (P.separatingAffineRoots x y).Finite := by
  choose m hm using hx
  choose n hn using hy
  refine (Set.finite_iUnion fun j ↦
    (Set.finite_singleton j).prod (Set.finite_Icc (n j) (m j))).subset ?_
  rintro ⟨j, k⟩ h
  obtain ⟨hk, hk'⟩ := P.mem_separatingAffineRoots.mp h
  exact Set.mem_iUnion.mpr ⟨j, Set.mem_prod.mpr ⟨rfl, (Int.cast_lt.mp ((hn j).trans hk')).le,
    (Int.cast_lt.mp (hk.trans (hm j))).le⟩⟩

/-- **The number of separating affine roots is additive along `x`, `y`, `z`** when no affine root is
negative at `y` and positive at both `x` and `z`, for points lying on no affine root hyperplane. In
terms of galleries, no wall is crossed twice on the way from `x` through `y` to `z`. -/
theorem ncard_separatingAffineRoots_eq_add [LinearOrder R] [IsOrderedAddMonoid R] {x y z : N}
    (hx : ∀ j (k : ℤ), P.root' j x ≠ k) (hy : ∀ j (k : ℤ), P.root' j y ≠ k)
    (hz : ∀ j (k : ℤ), P.root' j z ≠ k) (hxy : (P.separatingAffineRoots x y).Finite)
    (hyz : (P.separatingAffineRoots y z).Finite)
    (h : Disjoint (P.separatingAffineRoots x y) (P.separatingAffineRoots z y)) :
    (P.separatingAffineRoots x z).ncard =
      (P.separatingAffineRoots x y).ncard + (P.separatingAffineRoots y z).ncard := by
  rw [← Set.ncard_union_eq (Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    (P.mem_separatingAffineRoots.mp h₁).2.not_gt (P.mem_separatingAffineRoots.mp h₂).1) hxy hyz]
  congr 1
  ext ⟨j, k⟩
  have hdisj (q : ι × ℤ) : ¬(q ∈ P.separatingAffineRoots x y ∧ q ∈ P.separatingAffineRoots z y) :=
    fun hq ↦ Set.disjoint_left.mp h hq.1 hq.2
  -- Apply the hypothesis to `αⱼ - k` and to its negative.
  have h₁ := hdisj (j, k)
  have h₂ := hdisj (P.reflectionPerm j j, -k)
  have := hx j k
  have := hy j k
  have := hz j k
  simp only [mem_separatingAffineRoots, mem_union, root'_reflectionPerm_self, LinearMap.neg_apply,
    Int.cast_neg, neg_lt_neg_iff] at h₁ h₂ ⊢
  grind

section SeparatingAffineRootsAlcove

variable [LinearOrder R] [IsStrictOrderedRing R] [Finite ι] [Nonempty ι] [P.IsCrystallographic]
  [P.IsReduced] [P.IsIrreducible] {P b}

/-- **No affine root separates two points of the closed fundamental alcove**, even when the two
points lie on its walls. -/
theorem separatingAffineRoots_eq_empty_of_mem_closedFundamentalAlcove {x y : N}
    (hx : x ∈ closedFundamentalAlcove P b) (hy : y ∈ closedFundamentalAlcove P b) :
    P.separatingAffineRoots x y = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ⟨j, k⟩ ⟨hxk, hyk⟩ ↦ ?_
  -- An affine root `αⱼ - k` positive at `x` has `k ≤ 0`, since every root is at most `1` on the
  -- closed alcove, and `k = 0` only for a positive root `αⱼ`, since every negative root is
  -- nonpositive there.
  have hk : k < 1 := by
    exact_mod_cast hxk.trans_le ((root'_le_root'_highestRoot hx.1 j).trans hx.2)
  have hk' : k ≤ -1 ∨ k = 0 := by omega
  let := P.indexNeg
  rcases hk' with hk | rfl
  · -- The root `-αⱼ` is at most `θ`, hence at most `1`, on the closed alcove.
    have h := (root'_le_root'_highestRoot hy.1 (-j)).trans hy.2
    simp only [root', root_neg_index, map_neg, LinearMap.neg_apply] at h
    have hk : (k : R) ≤ -1 := by exact_mod_cast hk
    simp only [root'] at hyk
    linarith
  · -- A root is nonnegative on the closed alcove when positive, and nonpositive when negative.
    by_cases hj : b.IsPos j
    · have h := toLinearMap_apply_nonneg_of_mem_posRootCone hy.1
        (TauCeti.root_mem_posRootCone_of_mem_posRoots P b ((TauCeti.mem_posRoots P b j).mpr hj))
      simp only [root', Int.cast_zero] at hyk
      exact h.not_gt hyk
    · have h := toLinearMap_apply_nonneg_of_mem_posRootCone hx.1
        (TauCeti.root_mem_posRootCone_of_mem_posRoots P b
          ((TauCeti.mem_posRoots P b (-j)).mpr ((Base.IsPos.neg_iff_not b j).mpr hj)))
      simp only [root', root_neg_index, map_neg, LinearMap.neg_apply, Int.cast_zero] at h hxk
      linarith

/-- The affine roots separating a point of the fundamental alcove from `z` do not depend on the
point of the alcove. -/
theorem separatingAffineRoots_eq_of_mem_fundamentalAlcove {x y : N}
    (hx : x ∈ fundamentalAlcove P b) (hy : y ∈ fundamentalAlcove P b) (z : N) :
    P.separatingAffineRoots x z = P.separatingAffineRoots y z := by
  ext q
  rw [mem_separatingAffineRoots, mem_separatingAffineRoots,
    ((mem_fundamentalAlcove_iff_of_mem hx).mp hy q.1 q.2).1]

end SeparatingAffineRootsAlcove

end CommRing

/-! ### The affine simple roots -/

section AffineSimpleRoot

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base) [CharZero R] [Finite ι] [Nonempty ι]

namespace Base

/-- The **affine simple roots** of a base `b`: the affine functions `a₀ = 1 - θ` at the affine node
`none`, and `aᵢ = αᵢ` at the node of a simple root `αᵢ`, where `θ = b.highestRoot`. Their zero sets
are the walls of the fundamental alcove
(`RootPairing.mem_fundamentalAlcove_iff_forall_affineSimpleRoot_pos`). -/
noncomputable def affineSimpleRoot : Option b.support → N → R
  | none, x => 1 - P.root' b.highestRoot x
  | some i, x => P.root' i x

@[simp]
lemma affineSimpleRoot_none (x : N) :
    b.affineSimpleRoot none x = 1 - P.root' b.highestRoot x :=
  (rfl)

@[simp]
lemma affineSimpleRoot_some (i : b.support) (x : N) : b.affineSimpleRoot (some i) x = P.root' i x :=
  (rfl)

/-- An affine simple root is the root functional of `RootPairing.Base.affineSimpleRootIndex` plus
its value at `0`. -/
lemma affineSimpleRoot_eq_root'_add (k : Option b.support) (x : N) :
    b.affineSimpleRoot k x = P.root' (b.affineSimpleRootIndex k) x + b.affineSimpleRoot k 0 := by
  rcases k with _ | i <;> simp [root'_reflectionPerm_self, sub_eq_neg_add]

/-- **Affine simple roots pull back to affine roots.** Let `f` be a self-map of the coweight space
of a finite root pairing over a commutative ring of characteristic zero, such that every root
composed with `f` is a root plus an integer. Then every affine simple root composed with `f` is a
root plus an integer. This applies to the elements of the affine Weyl group and of the extended
affine Weyl group. -/
lemma exists_affineSimpleRoot_apply_eq_root'_add {f : N → N}
    (hf : ∀ j, ∃ (j' : ι) (m : ℤ), ∀ x, P.root' j (f x) = P.root' j' x + m)
    (k : Option b.support) :
    ∃ (j : ι) (n : ℤ), ∀ x, b.affineSimpleRoot k (f x) = P.root' j x + n := by
  obtain ⟨j, m, hm⟩ := hf (b.affineSimpleRootIndex k)
  obtain ⟨c, hc⟩ : ∃ c : ℤ, b.affineSimpleRoot k 0 = c := by
    rcases k with _ | i
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  exact ⟨j, m + c, fun x ↦ by rw [b.affineSimpleRoot_eq_root'_add, hm, hc]; push_cast; ring⟩

/-- Distinct nodes have distinct affine simple roots. -/
lemma affineSimpleRoot_injective : Function.Injective b.affineSimpleRoot := by
  rintro (_ | i) (_ | j) h <;> have h0 := congrFun h 0
  · rfl
  · simp at h0
  · simp at h0
  · have : P.root i = P.root j :=
      P.toPerfPair.injective <| LinearMap.ext fun x ↦ by simpa using congrFun h x
    exact congrArg some (Subtype.ext (P.root.injective this))

/-- **The null-root relation**: `∑ₖ mₖ aₖ = 1`, where the marks `mₖ` are the coefficients of the
highest root `θ = ∑ mᵢ αᵢ` and `m₀ = 1`. -/
theorem sum_affineMarks_mul_affineSimpleRoot (x : N) :
    ∑ k, (b.affineMarks k : R) * b.affineSimpleRoot k x = 1 := by
  have h : P.root' b.highestRoot x =
      ∑ i : b.support, (b.affineMarks (some i) : R) * P.root' i x := by
    rw [root', b.root_highestRoot_eq_sum_affineMarks]
    simp [zsmul_eq_mul]
  rw [Fintype.sum_option]
  simp only [affineMarks_none, Int.cast_one, one_mul, affineSimpleRoot_none,
    affineSimpleRoot_some, h]
  ring

/-- **An affine root `α + n` of height `ht(α) + n (ht(θ) + 1) = 1` is an affine simple root**: it
is `αᵢ` (with `n = 0`) or `1 - θ` (with `n = 1`). -/
lemma exists_affineSimpleRoot_eq_of_height_eq_one [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible] {j : ι} {n : ℤ}
    (h : b.height j + n * (b.height b.highestRoot + 1) = 1) :
    ∃ l, ∀ x, b.affineSimpleRoot l x = P.root' j x + n := by
  have hθ : 0 < b.height b.highestRoot := b.isPos_highestRoot
  have hlo := b.neg_height_highestRoot_le_height j
  have hhi := b.height_le_height_highestRoot j
  obtain rfl | rfl | hn : n = 0 ∨ n = 1 ∨ (2 ≤ n ∨ n ≤ -1) := by omega
  · -- `n = 0`: `α` has height `1`, so it is a simple root.
    have hj : j ∈ b.support := (b.height_eq_one_iff).mp (by simpa using h)
    exact ⟨some ⟨j, hj⟩, fun x ↦ by simp⟩
  · -- `n = 1`: `α` has height `-ht(θ)`, so it is `-θ`.
    obtain rfl : j = P.reflectionPerm b.highestRoot b.highestRoot := by
      by_contra hne
      have := b.neg_height_highestRoot_lt_height hne
      omega
    exact ⟨none, fun x ↦ by simp [root'_reflectionPerm_self, sub_eq_neg_add]⟩
  · exact absurd h (by rcases hn with hn | hn <;> nlinarith)

end Base

/-- **The fundamental alcove is the set of points at which every affine simple root is
positive.** -/
theorem mem_fundamentalAlcove_iff_forall_affineSimpleRoot_pos [PartialOrder R]
    [IsOrderedAddMonoid R] {x : N} :
    x ∈ fundamentalAlcove P b ↔ ∀ k, 0 < b.affineSimpleRoot k x := by
  simp only [mem_fundamentalAlcove, Option.forall, Base.affineSimpleRoot_none, sub_pos,
    Base.affineSimpleRoot_some, Subtype.forall]
  tauto

/-- **The closed fundamental alcove is the set of points at which every affine simple root is
nonnegative.** -/
theorem mem_closedFundamentalAlcove_iff_forall_affineSimpleRoot_nonneg [PartialOrder R]
    [IsOrderedAddMonoid R] {x : N} :
    x ∈ closedFundamentalAlcove P b ↔ ∀ k, 0 ≤ b.affineSimpleRoot k x := by
  simp only [mem_closedFundamentalAlcove, Option.forall, Base.affineSimpleRoot_none, sub_nonneg,
    Base.affineSimpleRoot_some, Subtype.forall]
  tauto

/-! ### The special vertices -/

variable [P.IsRootSystem]

/-- **At a special node `j`, the fundamental coweight `ϖⱼ` is the vertex of the closed fundamental
alcove opposite the wall `αⱼ = 0`**: the affine simple root `aₖ` takes the value `1` at `ϖⱼ` for
`k = j` and vanishes for every other `k`, since `θ(ϖⱼ) = mⱼ = 1`. -/
theorem Base.affineSimpleRoot_fundamentalCoweightBasis_of_mem_specialNodes
    [DecidableEq ι] {j : b.support} (hj : some j ∈ b.specialNodes) (k : Option b.support) :
    b.affineSimpleRoot k (b.fundamentalCoweightBasis j) = if k = some j then 1 else 0 := by
  rcases k with _ | i
  · -- The null-root relation at `ϖⱼ` reads `(1 - θ(ϖⱼ)) + mⱼ = 1`, and `mⱼ = 1`.
    have h := b.sum_affineMarks_mul_affineSimpleRoot (b.fundamentalCoweightBasis j)
    rw [Fintype.sum_option] at h
    simp only [Base.affineSimpleRoot_some, root'_fundamentalCoweightBasis, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Base.affineMarks_none,
      Int.cast_one, one_mul, b.mem_specialNodes.mp hj] at h
    simp only [reduceCtorEq, ite_false]
    exact add_eq_right.mp h
  · simp

/-- **At a special node `k` the closed fundamental alcove has a vertex in the coweight lattice**:
a point at which `aₖ = 1` and every other affine simple root vanishes. For `k = 0` it is the
origin, and for a simple root `αⱼ` it is the fundamental coweight `ϖⱼ`
(`RootPairing.Base.affineSimpleRoot_fundamentalCoweightBasis_of_mem_specialNodes`). -/
theorem Base.exists_mem_coweightLattice_affineSimpleRoot_eq {k : Option b.support}
    (hk : k ∈ b.specialNodes) :
    ∃ x ∈ P.coweightLattice,
      b.affineSimpleRoot k x = 1 ∧ ∀ l ≠ k, b.affineSimpleRoot l x = 0 := by
  classical
  rcases k with _ | j
  · refine ⟨0, zero_mem _, by simp, ?_⟩
    rintro (_ | i) hi
    · exact absurd rfl hi
    · simp
  · refine ⟨b.fundamentalCoweightBasis j, b.fundamentalCoweightBasis_mem_coweightLattice j,
      by simp [b.affineSimpleRoot_fundamentalCoweightBasis_of_mem_specialNodes hk], fun l hl ↦ ?_⟩
    simp [b.affineSimpleRoot_fundamentalCoweightBasis_of_mem_specialNodes hk, hl]

end AffineSimpleRoot

/-! ### The open facets of the fundamental alcove -/

section Facet

variable {ι R M N : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
  (b : P.Base) [Finite ι] [Nonempty ι]

namespace Base

variable [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

/-- The value of a positive root at a point of the open facet of a wall of the fundamental alcove is
an integer only if the hyperplane is that wall. -/
private theorem root'_sub_eq_of_isPos {k : Option b.support} {z : N}
    (hz0 : b.affineSimpleRoot k z = 0) (hz : ∀ l ≠ k, 0 < b.affineSimpleRoot l z) {j : ι}
    (hj : b.IsPos j) {m : ℤ} (h : P.root' j z = m) :
    (∀ x, P.root' j x - m = b.affineSimpleRoot k x) ∨
      ∀ x, P.root' j x - m = -b.affineSimpleRoot k x := by
  rcases k with _ | ⟨i, hi⟩
  · -- the wall `θ = 1`: every simple root is positive at `z`
    have hpos : ∀ i ∈ b.support, 0 < P.root' i z := fun i hi ↦ by
      simpa using hz (some ⟨i, hi⟩) (by simp)
    have hθ : P.root' b.highestRoot z = 1 := by
      rw [affineSimpleRoot_none] at hz0
      exact (sub_eq_zero.mp hz0).symm
    have h0 : 0 < m := by
      have := root'_pos_of_isPos hpos hj
      rw [h] at this
      exact_mod_cast this
    have h1 : m ≤ 1 := by
      have := root'_le_root'_highestRoot (fun i hi ↦ (hpos i hi).le) j
      rw [h, hθ] at this
      exact_mod_cast this
    obtain rfl : m = 1 := by omega
    obtain rfl : j = b.highestRoot := by
      by_contra hne
      have := P.toLinearMap_apply_lt_of_rootLE_of_ne b
        ((P.rootLE_iff_sub_mem_posRootCone b).mpr (b.root_highestRoot_sub_mem_posRootCone j))
        (P.root.injective.ne hne) hpos
      simp only [root'] at h hθ
      rw [h, hθ, Int.cast_one] at this
      exact lt_irrefl _ this
    exact .inr fun x ↦ by simp
  · -- the wall `αᵢ = 0`
    have hzi : P.root' i z = 0 := by simpa using hz0
    have hpos : ∀ l ∈ b.support, l ≠ i → 0 < P.root' l z := fun l hl hli ↦ by
      simpa using hz (some ⟨l, hl⟩) (by simpa using hli)
    have hnn : ∀ l ∈ b.support, 0 ≤ P.root' l z := fun l hl ↦ by
      rcases eq_or_ne l i with rfl | h
      exacts [hzi.ge, (hpos l hl h).le]
    have hθ : P.root' b.highestRoot z < 1 := by simpa using hz none (by simp)
    have h1 : m < 1 := by
      have := (root'_le_root'_highestRoot hnn j).trans_lt hθ
      rw [h] at this
      exact_mod_cast this
    obtain rfl : j = i := by
      by_contra hne
      have := b.root'_pos_of_isPos_of_ne hi hzi.ge hpos hj hne
      rw [h, Int.cast_pos] at this
      omega
    obtain rfl : m = 0 := by exact_mod_cast h.symm.trans hzi
    exact .inl fun x ↦ by simp

/-- **A point of the open facet of the `k`-th wall of the fundamental alcove lies on no other affine
root hyperplane**, for a finite, reduced, irreducible, crystallographic root pairing over a
partially ordered domain: if `αⱼ(z) = m`
for an integer `m`, then `αⱼ - m` is `aₖ` or `-aₖ`. -/
theorem root'_sub_eq_affineSimpleRoot_or_eq_neg {k : Option b.support} {z : N}
    (hz0 : b.affineSimpleRoot k z = 0) (hz : ∀ l ≠ k, 0 < b.affineSimpleRoot l z) {j : ι} {m : ℤ}
    (h : P.root' j z = m) :
    (∀ x, P.root' j x - m = b.affineSimpleRoot k x) ∨
      ∀ x, P.root' j x - m = -b.affineSimpleRoot k x := by
  let := P.indexNeg
  rcases IsPos.or_neg b j with hj | hj
  · exact b.root'_sub_eq_of_isPos hz0 hz hj h
  · have hx (x : N) : P.root' (-j) x = -P.root' j x := by simp [root']
    rcases b.root'_sub_eq_of_isPos hz0 hz hj (m := -m) (by rw [hx, h, Int.cast_neg]) with h' | h'
    · exact .inr fun x ↦ by rw [← h' x, hx, Int.cast_neg]; ring
    · exact .inl fun x ↦ by rw [← neg_eq_iff_eq_neg.mpr (h' x), hx, Int.cast_neg]; ring

end Base

end Facet

/-! ### The positive affine roots -/

section PositiveAffineRoot

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base) [Finite ι]
  [Nonempty ι] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

/-- An affine root which is positive on the fundamental alcove lies in the additive monoid generated
by the affine simple roots. -/
private lemma root'_add_mem_closure_range_affineSimpleRoot {x : N} (hx : x ∈ fundamentalAlcove P b)
    {j : ι} {n : ℤ} (h : 0 < P.root' j x + n) :
    (fun y ↦ P.root' j y + n) ∈ AddSubmonoid.closure (range b.affineSimpleRoot) := by
  set S := AddSubmonoid.closure (range b.affineSimpleRoot)
  have hcone {v : M} (hv : v ∈ posRootCone P b) : (fun y ↦ P.toLinearMap v y) ∈ S := by
    rw [posRootCone_def] at hv
    induction hv using AddSubmonoid.closure_induction with
    | mem v hv =>
      obtain ⟨i, hi, rfl⟩ := hv
      exact AddSubmonoid.subset_closure ⟨some ⟨i, hi⟩, funext fun y ↦ by simp [root']⟩
    | zero => simpa [Pi.zero_def] using S.zero_mem
    | add v w _ _ hv hw => simpa [Pi.add_def] using S.add_mem hv hw
  have hroot {i : ι} (hi : b.IsPos i) : P.root i ∈ posRootCone P b :=
    root_mem_posRootCone_of_mem_posRoots P b ((mem_posRoots P b i).mpr hi)
  have hnone : (fun y ↦ 1 - P.root' b.highestRoot y) ∈ S :=
    AddSubmonoid.subset_closure ⟨none, funext fun y ↦ by simp⟩
  -- The constant function `1` is the sum of `1 - θ` and `θ`.
  have hone : (1 : N → R) ∈ S := by
    simpa [root', Pi.add_def, Pi.one_def] using
      S.add_mem hnone (hcone (hroot b.isPos_highestRoot))
  by_cases hj : b.IsPos j
  · -- A positive root is less than `1` on the alcove, so `0 ≤ n`.
    have hn : -1 < n := by
      have := root'_lt_one_of_mem_fundamentalAlcove hx j
      exact_mod_cast (by linarith : (-1 : R) < n)
    lift n to ℕ using by omega
    simpa [Pi.add_def, Pi.one_def] using S.add_mem (hcone (hroot hj)) (S.nsmul_mem hone n)
  · -- A negative root `-α` is negative on the alcove, so `n = m + 1` with `m` a natural number, and
    -- `-α + n = (1 - θ) + (θ - α) + m`.
    have hn : 0 < n := by
      have := root'_neg_of_not_isPos hx.1 hj
      exact_mod_cast (by linarith : (0 : R) < n)
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨(n - 1).toNat, by omega⟩
    let := P.indexNeg
    convert S.add_mem (S.add_mem hnone (hcone (b.root_highestRoot_sub_mem_posRootCone (-j))))
      (S.nsmul_mem hone m) using 1
    ext y
    simp [root', add_assoc, add_comm]

/-- **The affine roots which are positive on the fundamental alcove are the affine roots which are
combinations of the affine simple roots with coefficients in `ℕ`.** Here an affine root is a
function `αⱼ + n` with `n` an integer, and its sign on the alcove is tested at one point `x`. -/
theorem Base.root'_add_pos_iff_exists_eq_sum_affineSimpleRoot {x : N}
    (hx : x ∈ fundamentalAlcove P b) {j : ι} {n : ℤ} :
    0 < P.root' j x + n ↔
      ∃ c : Option b.support → ℕ, ∀ y,
        P.root' j y + n = ∑ k, (c k : R) * b.affineSimpleRoot k y := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := AddSubmonoid.mem_closure_range_iff_of_fintype.mp
      (root'_add_mem_closure_range_affineSimpleRoot b hx h)
    exact ⟨c, fun y ↦ by simpa only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, nsmul_eq_mul,
      Pi.natCast_apply] using congrFun hc y⟩
  · -- The sum is nonnegative at `x`, and no affine root vanishes there.
    refine lt_of_le_of_ne ?_ fun h ↦ root'_ne_intCast_of_mem_fundamentalAlcove hx j (-n) ?_
    · rw [hc]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (c k).cast_nonneg
        ((mem_fundamentalAlcove_iff_forall_affineSimpleRoot_pos b).mp hx k).le
    · rw [Int.cast_neg]
      exact eq_neg_of_add_eq_zero_left h.symm

end PositiveAffineRoot

/-! ### Nonemptiness -/

section Field

variable {ι R M N : Type*} [Field R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base)

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- The point `x₀` at which every simple root takes the value `1 / h`, with `h = ht(θ) + 1`, lies in
the fundamental alcove, and every root `α` takes the value `ht(α) / h` there. -/
lemma exists_mem_fundamentalAlcove_root'_eq_height_div [Finite ι] [Nonempty ι] :
    ∃ x₀ ∈ fundamentalAlcove P b,
      ∀ j, P.root' j x₀ = b.height j / ((b.height b.highestRoot : R) + 1) := by
  have hD : (0 : R) < b.height b.highestRoot + 1 := by
    have : (0 : R) < b.height b.highestRoot := by exact_mod_cast b.isPos_highestRoot
    linarith
  obtain ⟨x₀, hx₀⟩ := b.exists_forall_root'_eq fun _ ↦ ((b.height b.highestRoot : R) + 1)⁻¹
  have hx₀' (j : ι) : P.root' j x₀ = b.height j / ((b.height b.highestRoot : R) + 1) := by
    simpa [LinearMap.flip_apply, zsmul_eq_mul, div_eq_mul_inv] using b.apply_root_eq_height_zsmul
      (P.toLinearMap.flip x₀) (fun j hj ↦ by simpa only [LinearMap.flip_apply] using hx₀ j hj) j
  refine ⟨x₀, (mem_fundamentalAlcove_iff_forall_affineSimpleRoot_pos b).mpr ?_, hx₀'⟩
  rintro (_ | i)
  · rw [Base.affineSimpleRoot_none, hx₀', sub_pos, div_lt_one hD]
    linarith
  · rw [Base.affineSimpleRoot_some, hx₀', Base.height_one_of_mem_support i.property]
    simpa using hD

/-- Over a linearly ordered field the fundamental alcove is nonempty: it contains the point at which
every simple root takes the value `1 / (ht(θ) + 1)`. -/
theorem fundamentalAlcove_nonempty [Finite ι] [Nonempty ι] :
    (fundamentalAlcove P b).Nonempty :=
  let ⟨x₀, hx₀, _⟩ := exists_mem_fundamentalAlcove_root'_eq_height_div b
  ⟨x₀, hx₀⟩

/-- **There is a point at which every positive root takes a value in `(0, 1)`**, for a finite root
pairing over a linearly ordered field. Unlike the fundamental alcove, which only takes the highest
root into account, this describes an alcove also when the pairing is reducible. -/
theorem Base.exists_forall_isPos_root'_mem_Ioo [Finite ι] :
    ∃ x, ∀ i, b.IsPos i → P.root' i x ∈ Ioo 0 1 := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, fun i ↦ isEmptyElim i⟩
  obtain ⟨x, -, hx⟩ := exists_mem_fundamentalAlcove_root'_eq_height_div b
  refine ⟨x, fun i hi ↦ ?_⟩
  have hpos : (0 : R) < b.height i := Int.cast_pos.mpr hi
  have hle : (b.height i : R) ≤ b.height b.highestRoot :=
    Int.cast_le.mpr (b.height_le_height_highestRoot i)
  have hD : (0 : R) < b.height b.highestRoot + 1 := by linarith
  rw [hx, mem_Ioo, div_lt_one hD]
  exact ⟨div_pos hpos hD, by linarith⟩

end Field

end RootPairing
