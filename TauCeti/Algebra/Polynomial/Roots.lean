/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Order.Filter.Basic
public import TauCeti.Algebra.Ring.Semireal
import Mathlib.Algebra.Polynomial.FieldDivision
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.Algebra.Ring.Hom
import TauCeti.Data.Multiset.Filter

/-!
# Multiplicities of labelled roots

If a finite family enumerates a polynomial's roots with multiplicity, the multiplicity
at each label depends only on which labels coincide
(`TauCeti.rootMultiplicity_eq_of_roots_eq_map`). Consequently an eventually constant
collision relation gives eventually constant multiplicities, without any continuity or
splitting assumptions on the polynomial family.

For any function `f`, the count of `y` in `P.roots.map f` is the sum of the multiplicities of
the distinct roots `t` of `P` with `f t = y` (`Polynomial.count_map_roots_eq_sum_rootMultiplicity`).
If `G ∘ A = H ∘ B`, the product of the multiplicities of `G` at `A(t)` and `A` at `t` equals the
corresponding product for `H` and `B` (`Polynomial.rootMultiplicity_mul_eq_of_comp_eq`).
Here the multiplicity of a polynomial `p` at `u` means the root multiplicity of `u` in `p - p(u)`.

We also count the root zero: it occurs in `f.roots` with multiplicity the order of vanishing
`f.natTrailingDegree`, so the roots satisfying a predicate that holds at zero number
`f.natTrailingDegree` plus the nonzero roots satisfying it. Over any ring, zero is a simple
root, that is `f.natTrailingDegree = 1`, exactly when the constant coefficient vanishes and
the linear one does not (`Polynomial.natTrailingDegree_eq_one_iff`,
`Polynomial.rootMultiplicity_zero_eq_one_iff`). More generally, over any commutative ring a point
is a simple root of `p` exactly when it is a root of `p` and not a root of its derivative
(`Polynomial.rootMultiplicity_eq_one_iff`). Over a reduced commutative ring, a root of
`(X - c) ^ m` has multiplicity the degree of `(X - c) ^ m`
(`Polynomial.rootMultiplicity_eq_natDegree_of_eq_X_sub_C_pow`). Over any commutative ring without
zero divisors, summing `f.rootMultiplicity` over any finite set of points never exceeds
`f.natDegree` (`Polynomial.sum_rootMultiplicity_le_natDegree`), including for `f = 0`, and over a
domain summing it over the distinct roots gives the number of roots counted with multiplicity
(`Polynomial.sum_rootMultiplicity_roots_toFinset_eq_card_roots`). So if
`k ≤ f.rootMultiplicity a` for every `a` in a finite set `s`, then `k * #s ≤ f.natDegree`
(`Polynomial.mul_card_le_natDegree_of_le_rootMultiplicity`). In particular a polynomial `p ≠ C c`
takes the value `c` at most `natDegree` times (`Polynomial.card_le_natDegree_of_forall_eval_eq`),
and a monic polynomial of positive degree that takes the value `c` at `natDegree` points is
`∏ (X - a) + c` over these points (`Polynomial.Monic.eq_prod_X_sub_C_add_C`).
Multiplying `p` by `X - C a` at a point `a` where `p` does not vanish adds exactly one distinct
root (`Polynomial.card_roots_toFinset_X_sub_C_mul`); this is the counting step of root-interlacing
arguments, which add the endpoints of an interval to the roots produced by Rolle's theorem.

Over an arbitrary commutative ring, distinct points are not enough (in `ZMod 4`, `2 * X` has the
simple roots `0` and `2` but degree `1`), but points whose pairwise differences are units are: the
powers `(X - a) ^ f.rootMultiplicity a` at such points are pairwise coprime, so their product
divides `f` (`Polynomial.sum_rootMultiplicity_le_natDegree_of_pairwise_isUnit_sub`).

Finally, a nonzero multiple of `∏_{b ∈ E} (X - b)` is divisible by `(X - a)^k` exactly when `a`
occurs at least `k` times in `E` (`Polynomial.X_sub_C_pow_dvd_smul_multiset_prod_iff`); over a
commutative ring without zero divisors, `∏_{a ∈ s} (X - a)` for a finite set `s` divides exactly
the polynomials vanishing on `s` (`Finset.prod_X_sub_C_dvd_iff`); in particular the linear
factors at a finite family of distinct roots of `p` in a domain `S` have a product dividing the
base change of `p` to `S` (`Polynomial.prod_X_sub_C_dvd_map`). The root
multiplicity of a multiset product of nonzero polynomials is the sum of the root multiplicities of
its factors (`Polynomial.rootMultiplicity_multiset_prod`), a mapped root sum of a finite product of
nonzero polynomials is the sum of the mapped root sums of the factors
(`Polynomial.sum_map_roots_prod`), the roots of a finite product in a domain extension where no
factor vanishes are those of the factors together, with multiplicity (`Polynomial.aroots_prod`),
for a nonzero product of polynomials `p_i` of degrees at most
`d_i` the number of roots plus the degree deficit `Σ_i d_i - natDegree` is the sum of the same
counts of the factors (`Polynomial.card_roots_prod_add_sub_eq_sum`), and pushing a factorization
`P = C c * s.prod` forward along `φ : A →+* K` gives the nonvanishing criterion
`Polynomial.map_ne_zero_iff_of_eq_C_mul_multiset_prod` and root-multiplicity sum formula
`Polynomial.rootMultiplicity_map_eq_sum`. If every root of `p` satisfies a predicate and no
root of `q` does, the roots of `p * q` satisfying it, in any domain extension, are those of `p`
(`Polynomial.filter_aroots_mul_eq_aroots_left`). Along a ring homomorphism `f` into a domain, two
equal products of linear factors `∏_{a ∈ s} (X - a) = ∏_{a ∈ t} (X - a)` have the same images
`s.map f = t.map f` (`Polynomial.map_eq_of_multiset_prod_X_sub_C_eq`). Conversely to
`TauCeti.rootMultiplicity_eq_of_roots_eq_map`, a bijection of the distinct roots of `f` onto those
of `g` that preserves multiplicities carries `f.roots` onto `g.roots`
(`Polynomial.roots_eq_map_of_bijOn`). In characteristic zero the derivative of order
`p.rootMultiplicity t` of a nonzero `p` does not vanish at `t`
(`Polynomial.eval_iterate_derivative_rootMultiplicity_ne_zero`). Hence, in a family `F x` of
polynomials of bounded degree along a filter `l` with `pure x₀ ≤ l` and a root `r x` of eventually
constant positive multiplicity `m`, the derivatives of order `m - 1` have the root `r x`, simple at
`x₀` (in the namespace `TauCeti.Polynomial`,
`isRoot_iterate_derivative_pred_and_eval_derivative_ne_zero_of_eventually_rootMultiplicity_eq`);
this reduces the regularity of roots of constant multiplicity to that of simple roots. Also in
characteristic zero, a nonzero polynomial vanishes at only finitely many natural numbers
(`Polynomial.finite_isRoot_natCast`, `Polynomial.eventually_atTop_not_isRoot_natCast`),
so two polynomials that agree at all large
natural numbers are equal (`Polynomial.eq_of_eventually_eval_natCast_eq`). So `p(k) t(k) = 0` for
large `k` forces `t(k) = 0` for large `k` when `p ≠ 0`
(`Polynomial.eventually_eq_zero_of_eventually_eval_natCast_mul_eq_zero`), and forces `p = 0` when
`t(k) ≠ 0` for infinitely many `k` (`Polynomial.eq_zero_of_eventually_eval_natCast_mul_eq_zero`).

For a predicate `P` on an integral domain `R` and `p : R[X]`, `Polynomial.rootsFactor P p` is the
product of the linear factors `X - C a` over the roots `a` of `p` that satisfy `P`, counted with
multiplicity. It is monic (`Polynomial.monic_rootsFactor`), it splits
(`Polynomial.splits_rootsFactor`), it divides `p` (`Polynomial.rootsFactor_dvd`), its roots are
exactly the roots of `p` satisfying `P`
(`Polynomial.roots_rootsFactor`), and its degree is their number
(`Polynomial.natDegree_rootsFactor`). It turns powers into powers
(`Polynomial.rootsFactor_pow`). The roots of its cofactor in `p` are the remaining roots
(`Polynomial.roots_of_eq_rootsFactor_mul`), it is coprime to `B` exactly when `B` takes unit
values at its roots (`Polynomial.isCoprime_rootsFactor_iff`), so over a field factors for
predicates disjoint on the common roots are coprime
(`Polynomial.isCoprime_rootsFactor_of_disjoint`), and a split monic polynomial is the product of
its factors for a family of predicates partitioning its roots (`Polynomial.prod_rootsFactor`).

Over a commutative ring without zero divisors of characteristic zero, a nonzero polynomial has
roots `β` and `β + N`, `N ∈ ℕ`, for only finitely many `N`
(`Polynomial.finite_setOf_isRoot_add_natCast`), so if it has a root then it has such a pair with
`N` largest, where neither `β - 1` nor `β + N + 1` is a root
(`Polynomial.exists_isRoot_add_natCast_maximal`).

Over an infinite commutative ring `R`, polynomial root counting also implies that no positive
power sends every nonzero element to `1` (`TauCeti.not_forall_pow_eq_one`), and that if `R` has no
zero divisors then the range of `x ↦ x ^ a` (`0 < a`) is infinite (`Set.infinite_range_pow`). Over
any infinite ring `R`, no two ring homomorphisms `g, g' : R →+* S` into a nontrivial commutative
semiring satisfy a nontrivial identity `g x ^ d * g' x ^ n = 1` on all nonzero elements
(`RingHom.not_forall_map_pow_mul_map_pow_eq_one`). Dually, over a commutative
ring without zero divisors only finitely many elements have their `d`-th power (`0 < d`) in a given
finite set (`Set.Finite.preimage_pow`).
The same bound refines finite covers by powered coordinate ratios into covers by ordinary
coordinate ratios (`Set.exists_finset_coordinate_eq_mul_cover_of_div_pow_eq_cover`).

Over a domain in which `-1` is not a square, for instance a semireal one (through the instance in
`TauCeti.Algebra.Ring.Semireal`), `X ^ 2 + 1` has no roots (`Polynomial.roots_X_sq_add_one`), so
every degree `d` and number `e ≤ d` of roots with `d - e` even is attained, by
`X ^ e * (X ^ 2 + 1) ^ ((d - e) / 2)` (`Polynomial.exists_natDegree_eq_and_card_roots_eq`).

Over an ordered ring, every root of `p` lies strictly inside the interval of radius one more than
the sum of the absolute values of the distinct roots (`Polynomial.abs_lt_sum_abs_roots_add_one`).

## References

The proof of `Polynomial.rootMultiplicity_mul_eq_of_comp_eq` adapts the centered composition
formula `rootMultiplicity_comp_sub_C` from B. Braams,
[lean-POLY](https://github.com/bjbraams/lean-POLY),
`POLY/Composition/FibreProduct.lean`.
-/

public section

open Filter Polynomial

namespace TauCeti

/-- If the roots of `P` and of `Q`, counted with multiplicity, are the images of one multiset `s`
of labels under `f` and `g`, and each label of `s` is sent to `a` by `f` exactly when it is sent to
`b` by `g`, then `a` and `b` have the same multiplicity as roots of `P` and `Q`. -/
theorem rootMultiplicity_eq_of_roots_eq_map {K L ι : Type*} [CommRing K] [IsDomain K]
    [CommRing L] [IsDomain L] {s : Multiset ι} {P : K[X]} {Q : L[X]} {f : ι → K} {g : ι → L}
    (hP : P.roots = s.map f) (hQ : Q.roots = s.map g) {a : K} {b : L}
    (hab : ∀ j ∈ s, a = f j ↔ b = g j) :
    P.rootMultiplicity a = Q.rootMultiplicity b := by
  classical
  rw [← count_roots, ← count_roots, hP, hQ, Multiset.count_map, Multiset.count_map]
  exact congrArg _ (Multiset.filter_congr hab)

/-- A finite enumeration of roots with an eventually constant collision relation has
eventually constant multiplicity at each label. The parameter filter is arbitrary, and
the root enumeration at the reference parameter is supplied separately. -/
theorem eventually_rootMultiplicity_eq_of_roots_eq_map
    {K B ι : Type*} [CommRing K] [IsDomain K]
    {s : Multiset ι} {f : ι → B → K} {Q : B → K[X]} {x₀ : B} {l : Filter B}
    (hroots₀ : (Q x₀).roots = s.map (fun i ↦ f i x₀))
    (hroots : ∀ᶠ x in l, (Q x).roots = s.map (fun i ↦ f i x))
    (hrel : ∀ᶠ x in l, ∀ i ∈ s, ∀ j ∈ s, f i x = f j x ↔ f i x₀ = f j x₀) :
    ∀ᶠ x in l, ∀ i ∈ s, (Q x).rootMultiplicity (f i x) =
      (Q x₀).rootMultiplicity (f i x₀) := by
  filter_upwards [hrel, hroots] with x hx hxroots i hi
  exact rootMultiplicity_eq_of_roots_eq_map hxroots hroots₀ (hx i hi)

/-- No positive power sends every nonzero element of an infinite commutative ring to `1`. -/
theorem not_forall_pow_eq_one {R : Type*} [CommRing R] [Infinite R] {n : ℕ} (hn : n ≠ 0) :
    ¬ ∀ x : R, x ≠ 0 → x ^ n = 1 := fun h => by
  have : Nontrivial R := Infinite.instNontrivial R
  have : IsDomain R := RingHom.isDomain_of_forall_map_pow_mul_map_pow_eq_one
    (RingHom.id R) (RingHom.id R) (n := 0) (.inl hn) fun x hx => by simpa using h x hx
  exact Set.infinite_univ
    (((Polynomial.nthRootsFinset n (1 : R)).finite_toSet.insert 0).subset fun x _ =>
      (eq_or_ne x 0).imp_right fun hx => by
        simpa [Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hn)] using h x hx)

end TauCeti

namespace Polynomial

/-- The order of vanishing of `p` at `0` is `1` exactly when the constant coefficient of `p`
vanishes and its linear coefficient does not. -/
theorem natTrailingDegree_eq_one_iff {R : Type*} [Semiring R] {p : R[X]} :
    p.natTrailingDegree = 1 ↔ p.coeff 0 = 0 ∧ p.coeff 1 ≠ 0 := by
  refine ⟨fun h ↦ ⟨coeff_eq_zero_of_lt_natTrailingDegree (by omega), ?_⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  · have hp : p ≠ 0 := by
      rintro rfl
      simp at h
    have h_lead : p.trailingCoeff ≠ 0 := mt trailingCoeff_eq_zero.1 hp
    rwa [trailingCoeff, h] at h_lead
  · refine le_antisymm (natTrailingDegree_le_of_ne_zero h1) (le_natTrailingDegree ?_ fun m hm ↦ ?_)
    · rintro rfl
      exact h1 (coeff_zero 1)
    · obtain rfl : m = 0 := by omega
      exact h0

/-- **Simple root at zero.** Over any ring, `0` is a simple root of `p` exactly when the constant
coefficient of `p` vanishes and its linear coefficient does not. -/
theorem rootMultiplicity_zero_eq_one_iff {R : Type*} [Ring R] {p : R[X]} :
    p.rootMultiplicity 0 = 1 ↔ p.coeff 0 = 0 ∧ p.coeff 1 ≠ 0 := by
  rw [rootMultiplicity_eq_natTrailingDegree', natTrailingDegree_eq_one_iff]

/-- **Simple roots and the derivative.** Over any commutative ring, `t` is a simple root of `p`
exactly when `t` is a root of `p` and not a root of its derivative. -/
theorem rootMultiplicity_eq_one_iff {R : Type*} [CommRing R] {p : R[X]} {t : R} :
    p.rootMultiplicity t = 1 ↔ p.IsRoot t ∧ ¬(derivative p).IsRoot t := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have h1 := rootMultiplicity_pos hp (x := t)
  have h2 := one_lt_rootMultiplicity_iff_isRoot hp (t := t)
  grind

/-- **Counting roots at points with unit differences.** Over any commutative ring, if the pairwise
differences of the points `a i`, `i ∈ s`, are units, then the root multiplicities of `f` at these
points add up to at most `f.natDegree` (also when `f = 0`, where every multiplicity vanishes). -/
theorem sum_rootMultiplicity_le_natDegree_of_pairwise_isUnit_sub {R ι : Type*} [CommRing R]
    {s : Finset ι} {a : ι → R} (ha : (s : Set ι).Pairwise fun i j ↦ IsUnit (a i - a j))
    (f : R[X]) :
    ∑ i ∈ s, f.rootMultiplicity (a i) ≤ f.natDegree := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have : Nontrivial R := Polynomial.nontrivial_iff.mp (nontrivial_of_ne f 0 hf)
  have hmonic : ∀ i ∈ s, ((X - C (a i)) ^ f.rootMultiplicity (a i)).Monic :=
    fun i _ ↦ (monic_X_sub_C (a i)).pow _
  -- the powers `(X - a i) ^ mᵢ` are pairwise coprime divisors of `f`, so their product divides it
  have hdvd : ∏ i ∈ s, (X - C (a i)) ^ f.rootMultiplicity (a i) ∣ f :=
    Finset.prod_dvd_of_coprime
      (fun _ hi _ hj hij ↦ (isCoprime_X_sub_C_of_isUnit_sub (ha hi hj hij)).pow)
      fun i _ ↦ pow_rootMultiplicity_dvd f (a i)
  calc ∑ i ∈ s, f.rootMultiplicity (a i)
      = (∏ i ∈ s, (X - C (a i)) ^ f.rootMultiplicity (a i)).natDegree := by
        rw [natDegree_prod_of_monic _ _ hmonic]
        simp only [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one]
    _ ≤ f.natDegree := (monic_prod_of_monic _ _ hmonic).natDegree_le_of_dvd hf hdvd

/-- Over a reduced commutative ring, a root `x` of a power `p = (X - c) ^ m` of a linear polynomial
has multiplicity the degree of `p`. -/
theorem rootMultiplicity_eq_natDegree_of_eq_X_sub_C_pow {R : Type*} [CommRing R] [IsReduced R]
    {p : R[X]} {c x : R} {m : ℕ} (hp : p = (X - C c) ^ m) (hx : p.IsRoot x) :
    p.rootMultiplicity x = p.natDegree := by
  subst hp
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [Subsingleton.elim ((X - C c) ^ m) 0]
  rw [IsRoot.def, eval_pow, eval_sub, eval_X, eval_C] at hx
  rw [eq_of_sub_eq_zero (IsNilpotent.eq_zero ⟨m, hx⟩), rootMultiplicity_X_sub_C_pow,
    (monic_X_sub_C c).natDegree_pow, natDegree_X_sub_C, mul_one]

/-- Given `P = C c * s.prod`, the mapped factorization
`P.map φ = C (φ c) * (s.map (mapRingHom φ)).prod` is unconditional; if the target `K` has no zero
divisors, then `P.map φ ≠ 0` if and only if `φ c ≠ 0` and `F.map φ ≠ 0` for every factor
`F ∈ s`. -/
theorem map_ne_zero_iff_of_eq_C_mul_multiset_prod {A K : Type*} [CommSemiring A] [CommSemiring K]
    [NoZeroDivisors K] {φ : A →+* K} {P : A[X]} {c : A} {s : Multiset A[X]}
    (hPeq : P = C c * s.prod) :
    P.map φ ≠ 0 ↔ φ c ≠ 0 ∧ ∀ F ∈ s, F.map φ ≠ 0 := by
  rw [hPeq, Polynomial.map_mul, map_C, ← coe_mapRingHom, map_multiset_prod,
    mul_ne_zero_iff, C_ne_zero]
  refine and_congr_right fun hcp ↦ ⟨fun h F hF h0 ↦ ?_, fun h ↦ ?_⟩
  · exact h (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨F, hF, h0⟩))
  · have : Nontrivial K := ⟨⟨φ c, 0, hcp⟩⟩
    exact Multiset.prod_ne_zero fun h0 ↦
      let ⟨F, hF, hFeq⟩ := Multiset.mem_map.mp h0
      h F hF hFeq

section NoZeroDivisors

variable {R : Type*} [CommRing R] [NoZeroDivisors R]

/-- Over a commutative ring without zero divisors, the sum of root multiplicities of a polynomial
`f` across any finite set of points is at most `f.natDegree` (also when `f = 0`, where every
multiplicity vanishes). -/
theorem sum_rootMultiplicity_le_natDegree (f : R[X]) (s : Finset R) :
    ∑ a ∈ s, f.rootMultiplicity a ≤ f.natDegree := by
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [Subsingleton.elim f 0]
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  classical
  calc ∑ a ∈ s, f.rootMultiplicity a
      = ∑ a ∈ s, f.roots.count a := Finset.sum_congr rfl fun _ _ ↦ (count_roots f).symm
    _ ≤ ∑ a ∈ f.roots.toFinset, f.roots.count a :=
        Finset.sum_le_sum_of_ne_zero fun _ _ ha ↦
          Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero ha))
    _ = f.roots.card := Multiset.toFinset_sum_count_eq f.roots
    _ ≤ f.natDegree := card_roots' f

/-- **The root-count inequality.** Over a commutative ring without zero divisors, if
`k ≤ f.rootMultiplicity a` for every `a` in a finite set `s`, then `k * #s ≤ f.natDegree`. -/
theorem mul_card_le_natDegree_of_le_rootMultiplicity {f : R[X]} {s : Finset R} {k : ℕ}
    (h : ∀ a ∈ s, k ≤ f.rootMultiplicity a) : k * s.card ≤ f.natDegree := by
  rw [mul_comm, ← smul_eq_mul]
  exact (Finset.card_nsmul_le_sum s _ k h).trans (sum_rootMultiplicity_le_natDegree f s)

/-- Over a commutative ring without zero divisors, if `f : α → R` is injective on a finite set
`s : Finset α`, then the number of points `x ∈ s` at which a nonzero polynomial `c : R[X]` vanishes
at `f x` is at most `c.natDegree`. -/
theorem card_filter_eval_comp_eq_zero_le {α : Type*} [DecidableEq R] {c : R[X]} (hc0 : c ≠ 0)
    {s : Finset α} {f : α → R} (hinj : Set.InjOn f (s : Set α)) :
    (s.filter fun x ↦ c.eval (f x) = 0).card ≤ c.natDegree := by
  have : Nontrivial R := Polynomial.nontrivial_iff.mp (nontrivial_of_ne c 0 hc0)
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  let s₀ : Finset α := s.filter fun x ↦ c.eval (f x) = 0
  have hinj₀ : Set.InjOn f (s₀ : Set α) :=
    hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ s))
  rw [← Finset.card_image_of_injOn hinj₀]
  refine card_le_degree_of_subset_roots fun b hb ↦ ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hb)
  exact (mem_roots hc0).mpr (Finset.mem_filter.mp hx).2

/-- Over a commutative ring without zero divisors, the root multiplicity of a multiset product of
nonzero polynomials is the sum of the root multiplicities of its factors. -/
theorem rootMultiplicity_multiset_prod (a : R) (s : Multiset R[X]) (hs : ∀ p ∈ s, p ≠ 0) :
    s.prod.rootMultiplicity a = (s.map fun p ↦ p.rootMultiplicity a).sum := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rcases eq_or_ne s 0 with rfl | hs0
    · simp [Subsingleton.elim (1 : R[X]) 0]
    · obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hs0
      exact absurd (Subsingleton.elim p 0) (hs p hp)
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  classical
  rw [← count_roots, roots_multiset_prod s fun h0 ↦ hs 0 h0 rfl, Multiset.count_bind]
  simp [count_roots]

/-- Over a commutative ring `R` without zero divisors, if `P = C c * s.prod` in `A[X]` and
`P.map φ ≠ 0` for a ring homomorphism `φ : A →+* R`, then the root multiplicity of `P.map φ` at `a`
equals the sum of the root multiplicities of `F.map φ` at `a` over `F ∈ s`. -/
theorem rootMultiplicity_map_eq_sum {A : Type*} [CommSemiring A] {φ : A →+* R} {P : A[X]} {c : A}
    {s : Multiset A[X]} (hPeq : P = C c * s.prod) (hPmap : P.map φ ≠ 0) (a : R) :
    (P.map φ).rootMultiplicity a =
      (s.map fun F ↦ (F.map φ).rootMultiplicity a).sum := by
  have : Nontrivial R := Polynomial.nontrivial_iff.mp (nontrivial_of_ne _ _ hPmap)
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  rw [hPeq, Polynomial.map_mul, map_C, ← coe_mapRingHom, map_multiset_prod] at hPmap ⊢
  have hc0 : C (φ c) ≠ 0 := left_ne_zero_of_mul hPmap
  have hprod_ne : (s.map (mapRingHom φ)).prod ≠ 0 := right_ne_zero_of_mul hPmap
  have hmap_ne : ∀ p ∈ s.map (mapRingHom φ), p ≠ 0 := fun p hp h0 ↦
    hprod_ne (Multiset.prod_eq_zero (h0 ▸ hp))
  rw [rootMultiplicity_mul (mul_ne_zero hc0 hprod_ne),
    rootMultiplicity_eq_zero (by simpa using C_ne_zero.mp hc0), zero_add,
    rootMultiplicity_multiset_prod a _ hmap_ne, Multiset.map_map]
  simp only [Function.comp_apply, coe_mapRingHom]

/-- A nonzero multiple of `∏_{b ∈ E} (X - b)` is divisible by `(X - a)^k` exactly when `a` occurs
at least `k` times in `E`. -/
theorem X_sub_C_pow_dvd_smul_multiset_prod_iff [DecidableEq R] {E : Multiset R} {a c : R}
    (hc : c ≠ 0) {k : ℕ} :
    (X - C a) ^ k ∣ c • (E.map fun b ↦ X - C b).prod ↔ k ≤ E.count a := by
  have : Nontrivial R := ⟨⟨c, 0, hc⟩⟩
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  rw [← le_rootMultiplicity_iff (smul_ne_zero hc (monic_multisetProd_X_sub_C E).ne_zero),
    ← count_roots, roots_smul_of_ne_zero _ hc, roots_multiset_prod_X_sub_C]

section CharZero

variable [CharZero R]

/-- In characteristic zero, the derivative of order `p.rootMultiplicity t` of a nonzero `p` does
not vanish at `t`. -/
theorem eval_iterate_derivative_rootMultiplicity_ne_zero {p : R[X]} (hp : p ≠ 0)
    (t : R) : (derivative^[p.rootMultiplicity t] p).eval t ≠ 0 := by
  rw [eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    (eval_divByMonic_pow_rootMultiplicity_ne_zero t hp)

/-- In characteristic zero a nonzero polynomial vanishes at only finitely many natural numbers. -/
theorem eventually_atTop_not_isRoot_natCast {p : R[X]} (hp : p ≠ 0) :
    ∀ᶠ k : ℕ in atTop, ¬p.IsRoot (k : R) := by
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  rw [← Nat.cofinite_eq_atTop]
  exact Nat.cast_injective.tendsto_cofinite.eventually (eventually_cofinite_not_isRoot hp)

/-- The subtype of natural indices where a nonzero polynomial vanishes is finite
in characteristic zero. -/
theorem finite_isRoot_natCast {p : R[X]} (hp : p ≠ 0) :
    Finite {n : ℕ // p.eval (n : R) = 0} := by
  have h := eventually_atTop_not_isRoot_natCast hp
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h
  simp only [not_not, IsRoot] at h
  exact h.to_subtype

/-- In characteristic zero two polynomials that agree at all large natural numbers are equal. -/
theorem eq_of_eventually_eval_natCast_eq {p q : R[X]}
    (h : ∀ᶠ k : ℕ in atTop, p.eval (k : R) = q.eval (k : R)) : p = q := by
  rw [← sub_eq_zero]
  by_contra hpq
  obtain ⟨k, hk, hpk⟩ := ((eventually_atTop_not_isRoot_natCast hpq).and h).exists
  exact hk (by simp [hpk])

/-- In characteristic zero a nonzero polynomial `p` can be cancelled eventually: if
`p(k) t(k) = 0` for all large `k : ℕ`, then `t(k) = 0` for all large `k`. -/
theorem eventually_eq_zero_of_eventually_eval_natCast_mul_eq_zero {p : R[X]}
    {t : ℕ → R} (hp : p ≠ 0) (h : ∀ᶠ k : ℕ in atTop, p.eval (k : R) * t k = 0) :
    ∀ᶠ k : ℕ in atTop, t k = 0 := by
  filter_upwards [eventually_atTop_not_isRoot_natCast hp, h] with k hk hpk
  exact (mul_eq_zero.1 hpk).resolve_left (mt IsRoot.def.2 hk)

/-- In characteristic zero a polynomial `p` with `p(k) t(k) = 0` for all large `k : ℕ` vanishes
when `t(k) ≠ 0` for infinitely many `k`. -/
theorem eq_zero_of_eventually_eval_natCast_mul_eq_zero {p : R[X]} {t : ℕ → R}
    (ht : ∃ᶠ k : ℕ in atTop, t k ≠ 0) (h : ∀ᶠ k : ℕ in atTop, p.eval (k : R) * t k = 0) :
    p = 0 := by
  by_contra hp
  obtain ⟨k, htk, hk⟩ :=
    (ht.and_eventually (eventually_eq_zero_of_eventually_eval_natCast_mul_eq_zero hp h)).exists
  exact htk hk

/-- Over a commutative ring without zero divisors of characteristic zero, a nonzero `p` has roots
`β` and `β + N` for only finitely many natural numbers `N`. -/
theorem finite_setOf_isRoot_add_natCast {p : R[X]} (hp : p ≠ 0) :
    {N : ℕ | ∃ β, p.IsRoot β ∧ p.IsRoot (β + N)}.Finite := by
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  classical
  let rts := p.roots.toFinset
  refine (((rts ×ˢ rts).image fun q ↦ q.2 - q.1).finite_toSet.preimage
    Nat.cast_injective.injOn).subset ?_
  rintro N ⟨β, h₁, h₂⟩
  simp only [Set.mem_preimage, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    Finset.mem_product, Prod.exists]
  exact ⟨β, β + N, ⟨by simpa [rts, hp] using h₁, by simpa [rts, hp] using h₂⟩,
    add_sub_cancel_left β _⟩

/-- **Maximal root shifts.** Over a commutative ring without zero divisors of characteristic zero,
a nonzero `p` with a root has roots `β` and `β + N`, `N ∈ ℕ`, with `N` largest: neither `β - 1` nor
`β + N + 1` is a root. -/
theorem exists_isRoot_add_natCast_maximal {p : R[X]} (hp : p ≠ 0) {α : R}
    (hα : p.IsRoot α) :
    ∃ (β : R) (N : ℕ), p.IsRoot β ∧ p.IsRoot (β + N) ∧ ¬p.IsRoot (β - 1) ∧
      ¬p.IsRoot (β + N + 1) := by
  set S : Set ℕ := {N | ∃ β, p.IsRoot β ∧ p.IsRoot (β + N)}
  have hS : S.Finite := finite_setOf_isRoot_add_natCast hp
  have hS₀ : S.Nonempty := ⟨0, α, hα, by simpa using hα⟩
  -- Take the largest shift `N`.
  obtain ⟨β, hβ, hβN⟩ := Nat.sSup_mem hS₀ hS.bddAbove
  have hmax : sSup S + 1 ∉ S := fun hN ↦ by
    have := le_csSup hS.bddAbove hN
    omega
  refine ⟨β, sSup S, hβ, hβN, fun h' ↦ hmax ⟨β - 1, h', ?_⟩, fun h' ↦ hmax ⟨β, hβ, ?_⟩⟩
  · rwa [Nat.cast_succ, show β - 1 + ((sSup S : ℕ) + 1 : R) = β + sSup S by ring]
  · rwa [Nat.cast_succ, ← add_assoc]

end CharZero

section EvalEq

variable {p : R[X]} {c : R} {s : Finset R}

/-- A polynomial `p ≠ C c` over a commutative ring without zero divisors takes the value `c` at
most `natDegree` times. -/
theorem card_le_natDegree_of_forall_eval_eq (hp : p ≠ C c) (h : ∀ a ∈ s, p.eval a = c) :
    s.card ≤ p.natDegree := by
  have h0 : p - C c ≠ 0 := sub_ne_zero.mpr hp
  have : Nontrivial R := Polynomial.nontrivial_iff.mp (nontrivial_of_ne _ _ h0)
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  rw [← natDegree_sub_C (a := c)]
  refine card_le_degree_of_subset_roots fun a ha ↦ ?_
  rw [mem_roots h0, IsRoot.def, eval_sub, eval_C, h a ha, sub_self]

/-- A monic polynomial of positive degree over a commutative ring without zero divisors that takes
the value `c` at each point of a set `s` of at least `natDegree` points is
`∏_{a ∈ s} (X - a) + c`. -/
theorem Monic.eq_prod_X_sub_C_add_C (hm : p.Monic) (hp : 0 < p.natDegree)
    (h : ∀ a ∈ s, p.eval a = c) (hs : p.natDegree ≤ s.card) :
    p = ∏ a ∈ s, (X - C a) + C c := by
  have : Nontrivial R :=
    Polynomial.nontrivial_iff.mp (nontrivial_of_ne p 0 (ne_zero_of_natDegree_gt hp))
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  have hm' : (p - C c).Monic :=
    hm.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hp))
  rw [← sub_eq_iff_eq_add]
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) hm' ?_ ?_
  · refine (Multiset.prod_X_sub_C_dvd_iff_le_roots hm'.ne_zero s.val).mpr
      ((Multiset.le_iff_subset s.nodup).mpr fun a ha ↦ ?_)
    rw [mem_roots hm'.ne_zero, IsRoot.def, eval_sub, eval_C, h a ha, sub_self]
  · rwa [natDegree_sub_C, natDegree_finsetProd_X_sub_C_eq_card]

end EvalEq

private theorem rootMultiplicity_comp_centered (P Q : R[X]) (t : R) :
    (P.comp Q - C (P.eval (Q.eval t))).rootMultiplicity t =
      (P - C (P.eval (Q.eval t))).rootMultiplicity (Q.eval t) *
        (Q - C (Q.eval t)).rootMultiplicity t := by
  classical
  set c := P.eval (Q.eval t)
  by_cases hP : P - C c = 0
  · rw [show P.comp Q - C c = (P - C c).comp Q by simp, hP]
    simp
  have : Nontrivial R := Polynomial.nontrivial_iff.mp (nontrivial_of_ne _ _ hP)
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  have hm (p : R[X]) (a : R) : p.rootMultiplicity a = multiplicity (X - C a) p := by
    rw [rootMultiplicity_eq_multiplicity]
    split
    · subst p
      rw [multiplicity_zero_right]
    · rfl
  have hmap (p : R[X]) : (compRingHom Q).toMonoidHom p = p.comp Q := by
    rw [RingHom.coe_toMonoidHom, coe_compRingHom_apply]
  have h := multiplicity_map_eq_mul (prime_X_sub_C t)
    (finiteMultiplicity_X_sub_C (Q.eval t) hP) (compRingHom Q).toMonoidHom
    (fun p hp ↦ by
      rw [hmap] at hp
      exact dvd_iff_isRoot.mpr (isRoot_comp.mp (dvd_iff_isRoot.mp hp)))
  simpa only [hm, hmap, sub_comp, X_comp, C_comp, mul_comm] using h

/-- **Multiplicities over a point of `G(y) = H(x)`**: if `G ∘ A = H ∘ B`, then for every `t` the
multiplicity of `A(t)` as a root of `G - G(A(t))` times that of `t` as a root of `A - A(t)` equals
the multiplicity of `B(t)` as a root of `H - H(B(t))` times that of `t` as a root of
`B - B(t)`. -/
theorem rootMultiplicity_mul_eq_of_comp_eq {G A H B : R[X]} (hcomp : G.comp A = H.comp B) (t : R) :
    (G - C (G.eval (A.eval t))).rootMultiplicity (A.eval t) *
        (A - C (A.eval t)).rootMultiplicity t =
      (H - C (H.eval (B.eval t))).rootMultiplicity (B.eval t) *
        (B - C (B.eval t)).rootMultiplicity t := by
  have heval : G.eval (A.eval t) = H.eval (B.eval t) := by rw [← eval_comp, hcomp, eval_comp]
  rw [← rootMultiplicity_comp_centered, ← rootMultiplicity_comp_centered, hcomp, heval]

end NoZeroDivisors

/-- Under an injective ring homomorphism `ι` of integral domains, the roots of `f` satisfying
`P ∘ ι` are at most the roots of the image of `f` satisfying `P`, counted with multiplicity. -/
theorem countP_roots_comp_le {K R : Type*} [CommRing K] [IsDomain K] [CommRing R] [IsDomain R]
    (f : K[X]) {ι : K →+* R} (hι : Function.Injective ι) (P : R → Prop) [DecidablePred P] :
    f.roots.countP (fun x => P (ι x)) ≤ (f.map ι).roots.countP P := by
  rw [Multiset.countP_eq_card_filter, ← Multiset.countP_map]
  exact Multiset.countP_le_of_le _ (map_roots_le_of_injective f hι)

/-- If `f` maps into a domain, two factorizations into linear factors have the same multiset of
images of roots under `f`. -/
theorem map_eq_of_multiset_prod_X_sub_C_eq {R K : Type*} [CommRing R] [CommRing K] [IsDomain K]
    (f : R →+* K) {s t : Multiset R}
    (h : (s.map fun a ↦ X - C a).prod = (t.map fun a ↦ X - C a).prod) : s.map f = t.map f := by
  have h' := congrArg (fun p ↦ (p.map f).roots) h
  simpa only [map_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] using h'

section IsDomain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Counting the roots of `P` with multiplicity, the number of occurrences of `y` among their
images under `f` is the sum of the multiplicities of the distinct roots `t` with `f t = y`. -/
theorem count_map_roots_eq_sum_rootMultiplicity {S : Type*} [DecidableEq R] [DecidableEq S]
    (P : R[X]) (f : R → S) (y : S) :
    (P.roots.map f).count y =
      ∑ t ∈ P.roots.toFinset with f t = y, P.rootMultiplicity t := by
  rw [Multiset.count_map, ← Multiset.countP_eq_card_filter, ← Multiset.sum_filter_count_eq_countP]
  simp only [count_roots, eq_comm]

/-- Equal cross products give the same signed root count on any set.
Nonvanishing of one cross product ensures all four factors are nonzero. -/
theorem card_filter_roots_sub_eq_of_mul_eq_mul {p q r t : R[X]}
    (P : R → Prop) [DecidablePred P] (hne : r * q ≠ 0) (h : p * t = r * q) :
    ((p.roots.filter P).card : ℤ) - (q.roots.filter P).card =
      ((r.roots.filter P).card : ℤ) - (t.roots.filter P).card := by
  have e := congrArg (fun a : R[X] ↦ (a.roots.filter P).card) h
  simp only [roots_mul (h.symm ▸ hne : p * t ≠ 0), roots_mul hne, Multiset.filter_add,
    Multiset.card_add] at e
  grind

/-- The root zero occurs in `f.roots` with multiplicity the order of vanishing of `f` at zero. -/
theorem count_zero_roots [DecidableEq R] (f : R[X]) : f.roots.count 0 = f.natTrailingDegree := by
  rw [count_roots, rootMultiplicity_eq_natTrailingDegree']

/-- The number of roots satisfying a predicate that holds at zero is the order of vanishing at
zero plus the number of nonzero roots satisfying it. -/
theorem card_filter_roots_eq_natTrailingDegree_add [DecidableEq R] (f : R[X]) {q : R → Prop}
    [DecidablePred q] (hq : q 0) :
    (f.roots.filter q).card =
      f.natTrailingDegree + (f.roots.filter fun α => α ≠ 0 ∧ q α).card := by
  have hsplit : f.roots.filter q =
      f.roots.filter (· = 0) + f.roots.filter fun α => α ≠ 0 ∧ q α := by
    rw [← Multiset.filter_add_not (· = 0) (f.roots.filter q), Multiset.filter_filter,
      Multiset.filter_filter]
    congr 1
    exact Multiset.filter_congr fun α _ => ⟨And.left, fun h => ⟨h, h ▸ hq⟩⟩
  rw [hsplit, Multiset.card_add, Multiset.filter_eq', Multiset.card_replicate, count_zero_roots]

/-- Over a domain, the root multiplicities of `f` at its distinct roots add up to the number of
roots of `f` counted with multiplicity. -/
@[simp]
theorem sum_rootMultiplicity_roots_toFinset_eq_card_roots [DecidableEq R] (f : R[X]) :
    ∑ a ∈ f.roots.toFinset, f.rootMultiplicity a = f.roots.card := by
  simpa only [count_roots] using Multiset.toFinset_sum_count_eq f.roots

/-- Over an integral domain, mapping the roots of a finite product of nonzero polynomials into an
additive monoid and summing splits as the sum of the corresponding sums over the factors. -/
theorem sum_map_roots_prod {ι M : Type*} [AddCommMonoid M] (s : Finset ι) (f : ι → R[X])
    (hf : ∀ i ∈ s, f i ≠ 0) (g : R → M) :
    ((∏ i ∈ s, f i).roots.map g).sum = ∑ i ∈ s, ((f i).roots.map g).sum := by
  rw [roots_prod _ _ (Finset.prod_ne_zero_iff.mpr hf), Multiset.map_bind, Multiset.sum_bind,
    Finset.sum_eq_multiset_sum]

/-- The roots in `E` of a finite product of polynomials are those of the factors together, with
multiplicity, provided no factor vanishes after base change to `E`. -/
theorem aroots_prod {F E ι : Type*} [CommRing F] [CommRing E] [IsDomain E] [Algebra F E]
    (s : Finset ι) (f : ι → F[X])
    (hf : ∀ k ∈ s, (f k).map (algebraMap F E) ≠ 0) :
    (∏ k ∈ s, f k).aroots E = ∑ k ∈ s, (f k).aroots E := by
  simpa only [aroots_def, Polynomial.map_prod, Multiset.sum_map_singleton] using
    sum_map_roots_prod s (fun k ↦ (f k).map (algebraMap F E)) hf fun a ↦ ({a} : Multiset E)

/-- **Additivity of projective root counts.** Over an integral domain, a nonzero product of
polynomials `p_i` of degrees at most `d_i` has as many roots, plus the degree deficit
`Σ_i d_i - natDegree`, as the factors `p_i` together, each with its own deficit `d_i - natDegree`.
Over a field, reading `p_i` as a binary form of degree `d_i`, this is the number of its roots on the
projective line, the deficit counting the point at infinity. -/
theorem card_roots_prod_add_sub_eq_sum {ι : Type*} {s : Finset ι} {d : ι → ℕ} {p : ι → R[X]}
    (hp : ∀ i ∈ s, (p i).natDegree ≤ d i) (h0 : ∏ i ∈ s, p i ≠ 0) :
    (∏ i ∈ s, p i).roots.card + (∑ i ∈ s, d i - (∏ i ∈ s, p i).natDegree) =
      ∑ i ∈ s, ((p i).roots.card + (d i - (p i).natDegree)) := by
  have hroots : (∏ i ∈ s, p i).roots.card = ∑ i ∈ s, (p i).roots.card := by
    simpa using sum_map_roots_prod s p (Finset.prod_ne_zero_iff.mp h0) (fun _ ↦ (1 : ℕ))
  have hdeg : ∑ i ∈ s, d i - (∏ i ∈ s, p i).natDegree = ∑ i ∈ s, (d i - (p i).natDegree) := by
    rw [natDegree_prod _ _ (Finset.prod_ne_zero_iff.mp h0), Finset.sum_tsub_distrib _ hp]
  rw [hroots, hdeg, Finset.sum_add_distrib]

/-- **Separating the roots of a product by a predicate.** If every root of `p` in `S` satisfies
`P` and no root of `q` in `S` does, then the roots of `p * q` in `S` satisfying `P` are the roots
of `p`, counted with multiplicity. -/
theorem filter_aroots_mul_eq_aroots_left {S : Type*} [CommRing S] [IsDomain S] [Algebra R S]
    [Module.IsTorsionFree R S] {p q : R[X]} (hpq : p * q ≠ 0) {P : S → Prop} [DecidablePred P]
    (hp : ∀ z ∈ p.aroots S, P z) (hq : ∀ z ∈ q.aroots S, ¬P z) :
    ((p * q).aroots S).filter P = p.aroots S := by
  rw [aroots_mul hpq, Multiset.filter_add, Multiset.filter_eq_self.2 hp,
    Multiset.filter_eq_nil.2 hq, add_zero]

/-- A bijection between the distinct roots of `f` and those of `g` that preserves multiplicities
carries the roots of `f` onto those of `g`, with multiplicity. This is a converse of
`TauCeti.rootMultiplicity_eq_of_roots_eq_map`. -/
theorem roots_eq_map_of_bijOn {S : Type*} [CommRing S] [IsDomain S] [DecidableEq R] [DecidableEq S]
    {f : R[X]} {g : S[X]} {e : R → S} (he : Set.BijOn e f.roots.toFinset g.roots.toFinset)
    (hmult : ∀ z ∈ f.roots, g.rootMultiplicity (e z) = f.rootMultiplicity z) :
    g.roots = f.roots.map e := by
  have hinj : Set.InjOn e {z | z ∈ f.roots} := fun z hz z' hz' h =>
    he.injOn (by simpa using hz) (by simpa using hz') h
  ext w
  by_cases hw : w ∈ f.roots.map e
  · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
    rw [Multiset.count_map_eq_count e _ hinj z hz, count_roots, count_roots, hmult z hz]
  · rw [Multiset.count_eq_zero.2 hw, Multiset.count_eq_zero]
    intro hwg
    obtain ⟨z, hz, rfl⟩ := he.surjOn (Multiset.mem_toFinset.2 hwg)
    exact hw (Multiset.mem_map_of_mem e (by simpa using hz))

/-- Multiplying `p` by `X - C a` at a point `a` where `p` does not vanish adds exactly one distinct
root. -/
theorem card_roots_toFinset_X_sub_C_mul [DecidableEq R] {p : R[X]} {a : R} (ha : p.eval a ≠ 0) :
    ((X - C a) * p).roots.toFinset.card = p.roots.toFinset.card + 1 := by
  have hp : p ≠ 0 := fun h => ha (by simp [h])
  rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero a) hp), roots_X_sub_C, Multiset.toFinset_add,
    Multiset.toFinset_singleton, ← Finset.insert_eq, Finset.card_insert_of_notMem]
  rwa [Multiset.mem_toFinset, mem_roots hp, IsRoot.def]

section RootsFactor

variable (P : R → Prop) [DecidablePred P] (p : R[X])

/-- The monic factor of `p` whose roots are the roots of `p` satisfying `P`, with their
multiplicities: the product of `X - C a` over these roots `a`. -/
noncomputable def rootsFactor : R[X] :=
  ((p.roots.filter P).map fun a ↦ X - C a).prod

theorem rootsFactor_def : rootsFactor P p = ((p.roots.filter P).map fun a ↦ X - C a).prod :=
  (rfl)

theorem monic_rootsFactor : (rootsFactor P p).Monic :=
  monic_multiset_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a

theorem rootsFactor_ne_zero : rootsFactor P p ≠ 0 :=
  (monic_rootsFactor P p).ne_zero

@[simp]
theorem roots_rootsFactor : (rootsFactor P p).roots = p.roots.filter P :=
  roots_multiset_prod_X_sub_C _

/-- The factor `rootsFactor P p` is a product of linear factors, so it splits. -/
@[simp, aesop safe apply]
theorem splits_rootsFactor : (rootsFactor P p).Splits :=
  Splits.multisetProd fun f hf ↦ by
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hf
    exact Splits.X_sub_C a

/-- The points where `rootsFactor P p` vanishes are the roots of `p` satisfying `P`. -/
theorem isRoot_rootsFactor_iff {a : R} : (rootsFactor P p).IsRoot a ↔ a ∈ p.roots ∧ P a := by
  rw [← mem_roots (rootsFactor_ne_zero P p), roots_rootsFactor, Multiset.mem_filter]

theorem natDegree_rootsFactor :
    (rootsFactor P p).natDegree = Multiset.card (p.roots.filter P) :=
  natDegree_multiset_prod_X_sub_C_eq_card _

theorem rootsFactor_dvd : rootsFactor P p ∣ p :=
  (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (Multiset.filter_le _ _))).trans
    (prod_multiset_X_sub_C_dvd p)

/-- The factor of `p ^ n` for the roots satisfying `P` is the `n`-th power of that of `p`. -/
@[simp]
theorem rootsFactor_pow (n : ℕ) : rootsFactor P (p ^ n) = rootsFactor P p ^ n := by
  rw [rootsFactor_def, rootsFactor_def, roots_pow, Multiset.filter_nsmul, Multiset.map_nsmul,
    Multiset.prod_nsmul]

end RootsFactor

section RootsFactorCofactor

variable {P : R → Prop} [DecidablePred P] {p B : R[X]}

/-- If `p = rootsFactor P p * B`, the roots of the complementary factor `B` are the roots of `p`
that do not satisfy `P`, with multiplicity. -/
theorem roots_of_eq_rootsFactor_mul (hB : p = rootsFactor P p * B) :
    B.roots = p.roots.filter (¬P ·) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [rootsFactor_def, roots_zero, Multiset.filter_zero, Multiset.map_zero,
      Multiset.prod_zero, one_mul] at hB ⊢
    simp [← hB]
  refine add_left_cancel (a := p.roots.filter P) ?_
  rw [Multiset.filter_add_not, ← roots_rootsFactor, ← roots_mul (hB ▸ hp), ← hB]

/-- If `p = rootsFactor P p * B` with `p ≠ 0`, the complementary factor `B` vanishes at no point
satisfying `P`. -/
theorem eval_ne_zero_of_eq_rootsFactor_mul (hp : p ≠ 0) (hB : p = rootsFactor P p * B) {a : R}
    (ha : P a) : B.eval a ≠ 0 := fun h0 ↦ by
  have haB := (mem_roots (right_ne_zero_of_mul (hB ▸ hp))).2 h0
  rw [roots_of_eq_rootsFactor_mul hB] at haB
  exact (Multiset.mem_filter.1 haB).2 ha

/-- The factor `rootsFactor P p` is coprime to `B` exactly when `B` takes unit values at the
roots of `p` satisfying `P`. -/
theorem isCoprime_rootsFactor_iff :
    IsCoprime (rootsFactor P p) B ↔ ∀ a ∈ p.roots, P a → IsUnit (B.eval a) := by
  simp [rootsFactor_def]

/-- If every root of `p` satisfies `P` and `p` is monic and splits, then `rootsFactor P p = p`. -/
theorem rootsFactor_eq_self (hp : p.Monic) (hs : p.Splits) (h : ∀ a ∈ p.roots, P a) :
    rootsFactor P p = p := by
  rw [rootsFactor_def, Multiset.filter_eq_self.2 h, ← hs.eq_prod_roots_of_monic hp]

/-- A monic polynomial that splits is the product of the factors `rootsFactor (P i) p` over a
finite set `S` of indices such that each root of `p` satisfies `P i` for exactly one `i ∈ S`. -/
theorem prod_rootsFactor {ι : Type*} {S : Finset ι} {P : ι → R → Prop}
    [∀ i, DecidablePred (P i)] (hp : p.Monic) (hs : p.Splits)
    (h : ∀ a ∈ p.roots, ∃! i, i ∈ S ∧ P i a) : ∏ i ∈ S, rootsFactor (P i) p = p := by
  have hmap := map_sum (Multiset.mapAddMonoidHom (X - C · : R → R[X]))
    (fun i ↦ p.roots.filter (P i)) S
  simp only [Multiset.coe_mapAddMonoidHom] at hmap
  simp only [rootsFactor_def]
  rw [← Multiset.prod_sum, ← hmap, Multiset.sum_filter_eq_self h, ← hs.eq_prod_roots_of_monic hp]

end RootsFactorCofactor

end IsDomain

section RootsFactorField

variable {K : Type*} [Field K] {P Q : K → Prop} [DecidablePred P] [DecidablePred Q] {p B : K[X]}

/-- If `p = rootsFactor P p * B` with `p ≠ 0`, the complementary factor `B` is coprime to
`rootsFactor P q` for every polynomial `q`. -/
theorem isCoprime_rootsFactor_of_eq_mul (hp : p ≠ 0) (hB : p = rootsFactor P p * B) (q : K[X]) :
    IsCoprime (rootsFactor P q) B :=
  isCoprime_rootsFactor_iff.2 fun _ _ ha ↦
    isUnit_iff_ne_zero.2 (eval_ne_zero_of_eq_rootsFactor_mul hp hB ha)

/-- Over a field, the factors `rootsFactor P p` and `rootsFactor Q q` are coprime when no common
root of `p` and `q` satisfies both `P` and `Q`. -/
theorem isCoprime_rootsFactor_of_disjoint {q : K[X]}
    (h : ∀ a ∈ p.roots, a ∈ q.roots → P a → ¬Q a) :
    IsCoprime (rootsFactor P p) (rootsFactor Q q) :=
  isCoprime_rootsFactor_iff.2 fun a ha hPa ↦ isUnit_iff_ne_zero.2 fun h0 ↦
    have hq := (isRoot_rootsFactor_iff Q q).1 h0
    h a ha hq.1 hPa hq.2

end RootsFactorField

section NotIsSquareNegOne

variable {R : Type*} [CommRing R] [IsDomain R] [Fact (¬ IsSquare (-1 : R))]

/-- If `-1` is not a square, then `X ^ 2 + 1` has no roots. -/
@[simp]
theorem roots_X_sq_add_one : (X ^ 2 + 1 : R[X]).roots = 0 := by
  simpa only [nthRoots, C_neg, C_1, sub_neg_eq_add] using
    nthRoots_two_eq_zero_iff.mpr (Fact.out : ¬ IsSquare (-1 : R))

/-- Over a domain in which `-1` is not a square, every pair of a degree `d` and a number `e ≤ d`
of roots with `d - e` even occurs: the polynomial `X ^ e * (X ^ 2 + 1) ^ ((d - e) / 2)` has degree
`d` and exactly `e` roots, counted with multiplicity. Over a real closed field the parity condition
is necessary (`Polynomial.even_natDegree_sub_card_roots`). -/
theorem exists_natDegree_eq_and_card_roots_eq {d e : ℕ} (hed : e ≤ d) (he : Even (d - e)) :
    ∃ P : R[X], P.natDegree = d ∧ P.roots.card = e := by
  obtain ⟨j, hj⟩ := he
  have hq : (X ^ 2 + 1 : R[X]).Monic := by
    simpa using monic_X_pow_add_C (1 : R) two_ne_zero
  have hP := (monic_X_pow e).mul (hq.pow j)
  refine ⟨X ^ e * (X ^ 2 + 1) ^ j, ?_, ?_⟩
  · rw [(monic_X_pow e).natDegree_mul (hq.pow j), natDegree_X_pow, hq.natDegree_pow,
      ← C_1, natDegree_X_pow_add_C]
    omega
  · rw [roots_mul hP.ne_zero, roots_X_pow, roots_pow, roots_X_sq_add_one]
    simp

end NotIsSquareNegOne

/-- Over an ordered ring, every root of `p` has absolute value less than one more than the sum of
the absolute values of the distinct roots of `p`. -/
theorem abs_lt_sum_abs_roots_add_one {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (p : R[X]) {x : R} (hx : x ∈ p.roots.toFinset) :
    |x| < (∑ y ∈ p.roots.toFinset, |y|) + 1 :=
  (Finset.single_le_sum (fun y _ => abs_nonneg y) hx).trans_lt (lt_add_one _)

end Polynomial

namespace TauCeti.Polynomial

/-- **Reduction of a root of constant multiplicity to a simple root.** Let `F x` be polynomials of
degree at most `d` eventually along a filter `l` with `pure x₀ ≤ l` over a commutative ring without
zero divisors of characteristic zero, and let `r x` be a root of `F x` of the same positive
multiplicity `m` eventually along `l`. Then `m ≤ d`, and eventually along `l` the derivative of
order `m - 1` of `F x`, whose coefficients are multiples of those of `F x`
(`Polynomial.coeff_iterate_derivative`), has degree at most `d - (m - 1)` and the root `r x`,
which is simple at `x₀`. -/
theorem
    isRoot_iterate_derivative_pred_and_eval_derivative_ne_zero_of_eventually_rootMultiplicity_eq
    {R X : Type*} [CommRing R] [NoZeroDivisors R] [CharZero R] {l : Filter X}
    {F : X → R[X]} {r : X → R} {x₀ : X} {d m : ℕ} (hl : pure x₀ ≤ l)
    (hdeg : ∀ᶠ x in l, (F x).natDegree ≤ d) (hm : 0 < m)
    (hmult : ∀ᶠ x in l, (F x).rootMultiplicity (r x) = m) :
    m ≤ d ∧ (∀ᶠ x in l, (derivative^[m - 1] (F x)).natDegree ≤ d - (m - 1)) ∧
      (∀ᶠ x in l, (derivative^[m - 1] (F x)).IsRoot (r x)) ∧
      (derivative (derivative^[m - 1] (F x₀))).eval (r x₀) ≠ 0 := by
  have h₀ : (F x₀).rootMultiplicity (r x₀) = m := eventually_pure.mp (hmult.filter_mono hl)
  have hdeg₀ : (F x₀).natDegree ≤ d := eventually_pure.mp (hdeg.filter_mono hl)
  have hne : F x₀ ≠ 0 := by
    rintro h
    simp [h] at h₀
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hle : (F x₀).rootMultiplicity (r x₀) ≤ (F x₀).natDegree := by
      simpa using sum_rootMultiplicity_le_natDegree (F x₀) {r x₀}
    exact h₀ ▸ hle.trans hdeg₀
  · exact hdeg.mono fun x hx ↦ (natDegree_iterate_derivative _ _).trans (Nat.sub_le_sub_right hx _)
  · filter_upwards [hmult] with x hx
    exact isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · rw [← Function.iterate_succ_apply' derivative (m - 1), Nat.succ_eq_add_one,
      Nat.sub_add_cancel hm, ← h₀]
    exact eval_iterate_derivative_rootMultiplicity_ne_zero hne _

end TauCeti.Polynomial

namespace RingHom

private theorem not_forall_map_pow_mul_map_pow_eq_one_of_ne_zero {R S : Type*} [Ring R]
    [Infinite R] [CommSemiring S] [Nontrivial S] (g g' : R →+* S) {d n : ℕ} (hd : d ≠ 0) :
    ¬ ∀ x : R, x ≠ 0 → g x ^ d * g' x ^ n = 1 := fun h => by
  have : Nontrivial R := Infinite.instNontrivial R
  have hginj : Function.Injective g := (injective_iff_map_eq_zero g).mpr fun x hx => by_contra
    fun hx0 => (zero_ne_one (α := S)) (by simpa [hx, zero_pow hd] using h x hx0)
  let : CommRing R :=
    { ‹Ring R› with mul_comm := fun a b => hginj (by rw [map_mul, map_mul, mul_comm]) }
  have : IsDomain R := isDomain_of_forall_map_pow_mul_map_pow_eq_one g g' (.inl hd) h
  rcases eq_or_ne n 0 with rfl | hn
  · exact TauCeti.not_forall_pow_eq_one hd fun x hx => hginj (by simpa [map_pow] using h x hx)
  let Q : R[X] := (X ^ n + 1) ^ d * (X ^ d + 1) ^ n - X ^ (d * n)
  let P : R[X] := X * (X ^ n + 1) * Q
  refine mul_ne_zero (mul_ne_zero X_ne_zero fun h1 => by simpa [hn] using congrArg (eval 0) h1)
    (fun h2 => by simpa [Q, hd, hn, Nat.mul_ne_zero hd hn] using congrArg (eval 0) h2)
    (Polynomial.zero_of_eval_zero P fun c => ?_)
  simp only [P, Q, eval_mul, eval_sub, eval_pow, eval_add, eval_X, eval_one]
  by_cases hc0 : c = 0; · simp [hc0]
  by_cases hcn1 : c ^ n + 1 = 0; · simp [hcn1]
  -- When `c ≠ 0` and `c ^ n + 1 ≠ 0`, `g c ^ d * g' c ^ n = 1` gives the linking identity
  -- `g (c ^ d + 1) = g c ^ d * g' (c ^ n + 1)` (`hlink`); substituting this into
  -- `g ((c ^ n + 1) ^ d * (c ^ d + 1) ^ n)` collapses `g (c ^ n + 1) ^ d * g' (c ^ n + 1) ^ n`
  -- to `1`, leaving `g (c ^ (d * n))`. Injectivity of `g` then forces `Q.eval c = 0`, so `P`
  -- vanishes everywhere.
  have hlink : g c ^ d * g' (c ^ n + 1) = g (c ^ d + 1) := by
    simp only [map_add, map_one, map_pow, mul_add, mul_one, h c hc0]
    ac_rfl
  have hgeq : g ((c ^ n + 1) ^ d * (c ^ d + 1) ^ n) = g (c ^ (d * n)) := by
    rw [map_mul, map_pow, map_pow, ← hlink, mul_pow]
    calc g (c ^ n + 1) ^ d * ((g c ^ d) ^ n * g' (c ^ n + 1) ^ n)
      _ = (g c ^ d) ^ n * (g (c ^ n + 1) ^ d * g' (c ^ n + 1) ^ n) := mul_left_comm _ _ _
      _ = g (c ^ (d * n)) := by rw [h _ hcn1, mul_one, ← pow_mul, map_pow]
  rw [sub_eq_zero.mpr (hginj hgeq), mul_zero]

/-- **No two ring homomorphisms out of an infinite ring into a nontrivial commutative semiring
satisfy a nontrivial negative-exponent power law on nonzero elements.** -/
theorem not_forall_map_pow_mul_map_pow_eq_one {R S : Type*} [Ring R] [Infinite R]
    [CommSemiring S] [Nontrivial S] (g g' : R →+* S) {d n : ℕ} (hdn : d ≠ 0 ∨ n ≠ 0) :
    ¬ ∀ x : R, x ≠ 0 → g x ^ d * g' x ^ n = 1 :=
  hdn.elim (not_forall_map_pow_mul_map_pow_eq_one_of_ne_zero g g') fun hn h =>
    not_forall_map_pow_mul_map_pow_eq_one_of_ne_zero g' g hn fun x hx => by
      rw [mul_comm]; exact h x hx

end RingHom

namespace Set

/-- Over a commutative ring without zero divisors, only finitely many elements have their `d`-th
power in a finite set, for `0 < d`: each value has at most `d` roots. -/
theorem Finite.preimage_pow {R : Type*} [CommRing R] [NoZeroDivisors R] {D : Set R} (hD : D.Finite)
    {d : ℕ} (hd : 0 < d) : ((· ^ d) ⁻¹' D).Finite := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Set.toFinite _
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  exact hD.preimage' fun a _ ↦ (Polynomial.nthRootsFinset d a).finite_toSet.subset fun _ hc ↦
    (Polynomial.mem_nthRootsFinset hd a).2 hc

/-- In an infinite commutative ring without zero divisors, the set of `a`-th powers (`0 < a`) is
infinite. -/
theorem infinite_range_pow {R : Type*} [CommRing R] [NoZeroDivisors R] [Infinite R]
    {a : ℕ} (ha : 0 < a) : (Set.range fun x : R => x ^ a).Infinite :=
  fun hfin ↦ Set.infinite_univ <|
    (hfin.preimage_pow ha).subset fun x _ ↦ Set.mem_range_self x

open Finset in
/-- For `q > 0`, a cover of `S` by finitely many loci `(x i / x j) ^ q = u` with `i ≠ j` refines
to a cover by at most `q` times as many loci `x i = b * x j` with `i ≠ j`, since each `u` has at
most `q` `q`-th roots. -/
theorem exists_finset_coordinate_eq_mul_cover_of_div_pow_eq_cover
    {ι K : Type*} [CommRing K] [NoZeroDivisors K] (S : Set (ι → Kˣ)) {q : ℕ}
    (hq : 0 < q) (B : Finset (ι × ι × Kˣ)) (hne : ∀ t ∈ B, t.1 ≠ t.2.1)
    (hcov : ∀ x ∈ S, ∃ t ∈ B, (x t.1 / x t.2.1) ^ q = t.2.2) :
    ∃ C : Finset (ι × ι × K), #C ≤ #B * q ∧ (∀ c ∈ C, c.1 ≠ c.2.1) ∧
      ∀ x ∈ S, ∃ c ∈ C, (x c.1 : K) = c.2.2 * (x c.2.1 : K) := by
  classical
  rcases subsingleton_or_nontrivial K with _ | _
  · refine ⟨B.image fun t ↦ (t.1, t.2.1, (0 : K)),
      Finset.card_image_le.trans (Nat.le_mul_of_pos_right _ hq), ?_, ?_⟩
    · intro c hc
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hc
      exact hne t ht
    · intro x hx
      obtain ⟨t, ht, _⟩ := hcov x hx
      exact ⟨(t.1, t.2.1, 0), Finset.mem_image_of_mem _ ht, Subsingleton.elim _ _⟩
  have : IsDomain K := NoZeroDivisors.to_isDomain K
  let roots (t : ι × ι × Kˣ) : Finset (ι × ι × K) :=
    (Polynomial.nthRootsFinset q (t.2.2 : K)).image fun z ↦ (t.1, t.2.1, z)
  refine ⟨B.biUnion roots, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ t ∈ B, #(roots t) := card_biUnion_le
      _ ≤ ∑ _t ∈ B, q := sum_le_sum fun t _ ↦ card_image_le.trans <| by
        rw [Polynomial.nthRootsFinset_def]
        exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
      _ = #B * q := by simp
  · intro c hc
    obtain ⟨t, ht, hct⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hct
    exact hne t ht
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := hcov x hx
    refine ⟨(t.1, t.2.1, ((x t.1 / x t.2.1 : Kˣ) : K)),
      Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image_of_mem _ ?_⟩, ?_⟩
    · exact (Polynomial.mem_nthRootsFinset hq _).2 (by rw [← Units.val_pow_eq_pow_val, hxt])
    · rw [← Units.val_mul, div_mul_cancel]

end Set

namespace Finset

/-- Over a commutative ring without zero divisors, the product of the `X - a` over a finite set `s`
divides exactly the polynomials vanishing at every point of `s`. -/
theorem prod_X_sub_C_dvd_iff {R : Type*} [CommRing R] [NoZeroDivisors R] {s : Finset R}
    {f : R[X]} :
    ∏ a ∈ s, (X - C a) ∣ f ↔ ∀ a ∈ s, f.IsRoot a := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have : Nontrivial R := Polynomial.nontrivial_iff.mp (nontrivial_of_ne f 0 hf)
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  rw [prod_eq_multiset_prod, Multiset.prod_X_sub_C_dvd_iff_le_roots hf,
    Multiset.le_iff_subset s.nodup, Multiset.subset_iff]
  simp [mem_roots hf]

end Finset

namespace Polynomial

/-- The product of the linear factors at a finite family of distinct roots of `p` in a domain `S`
divides the base change of `p` to `S`. -/
theorem prod_X_sub_C_dvd_map {T S ι : Type*} [CommRing T] [CommRing S] [IsDomain S]
    [Algebra T S] [Fintype ι] {p : T[X]} (x : ι ↪ p.rootSet S) :
    ∏ i, (X - C (x i : S)) ∣ p.map (algebraMap T S) := by
  have := Finset.prod_X_sub_C_dvd_iff (s := Finset.univ.map (x.trans (.subtype _)))
    (f := p.map (algebraMap T S))
  rw [Finset.prod_map] at this
  refine this.2 fun a ha => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 ha
  rw [IsRoot.def, eval_map_algebraMap]
  exact aeval_eq_zero_of_mem_rootSet (x i).property

end Polynomial
