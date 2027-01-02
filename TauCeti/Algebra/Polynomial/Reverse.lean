/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.Hom.InjSurj
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.Algebra.Polynomial.Taylor

/-!
# Root multiplicities in reciprocal coordinates

Reflection at a fixed degree bound preserves the multiplicity of each invertible root,
replacing that root by its inverse. For a nonzero polynomial, the multiplicity of zero in
the reflection is exactly the difference between the degree bound and the actual degree; over a
semiring, this difference is the least exponent of the reflection
(`Polynomial.natTrailingDegree_reflect`).
These statements apply to formal reversals after coefficient specialization, even when
specialization lowers the degree or annihilates the entire polynomial.

For evaluation in a semiring, reflection at any bound on the degree and reversal exchange
invertible roots with their inverses, even when the coefficient semiring or the target is
noncommutative. Multiplying evaluation at the inverse by the corresponding power of the
original point recovers the original evaluation. The division-semiring forms use ordinary
inverses at nonzero points.

The fixed-bound statements are useful for descending root sections from reciprocal
coordinates: a degree drop contributes roots at zero in the reflected family, while
all invertible roots retain their original multiplicities. In a translated reciprocal
coordinate, these correspond to the original finite roots away from the translation center.

The multiplicity transport at invertible roots works over arbitrary commutative rings,
including rings with zero divisors. The zero-root statements work over arbitrary rings.
No splitting hypothesis is needed.

Evaluating the reversal of `p` at `0` gives the leading coefficient of `p`, which is nonzero
when `p` is, and at a nonzero point `w` of a field it gives `w ^ d p(w⁻¹)`, where `d` is the
degree of `p`: the reversal is `p` read in the reciprocal coordinate. Conversely, if
`q.eval c = c ^ d * p.eval c⁻¹` for infinitely many nonzero `c`, then `p` has degree at most `d`
(`Polynomial.natDegree_le_of_eval_eq_pow_mul_eval_inv`). At a nonzero point `s` of a division
semiring, the quotient of two polynomials of degree at most `N` at `s⁻¹` is the quotient of their
reflections at `N` at `s` (`Polynomial.eval_inv_div_eval_inv`).

The file also records how reversal interacts with products of monic polynomials and with the
binomials `X ^ n - C a`, which together compute the reverse of a characteristic polynomial that
factors into such binomials, that reflection at a fixed bound commutes with finite sums
(`Polynomial.reflect_sum`), and that reflection at a sum of degree bounds is multiplicative on
finite products (`Polynomial.reflect_prod`) and, over a semiring without zero divisors, so is
reversal (`Polynomial.reverse_prod_of_domain`); these compute the reflection or reversal of a
determinant of polynomials term by term. The reverse of a scalar multiple of a product of linear
factors with nonzero roots is again such a product in the reciprocal roots
(`Polynomial.reverse_C_mul_prod_X_sub_C`), unit-scalar multiplication preserves the leading-
coefficient-normalised reversal (`Polynomial.C_inverse_leadingCoeff_mul_reverse_C_mul`),
evaluating a unit-rescaled reversal in an algebra scales the evaluation
(`Polynomial.aeval_C_mul_reverse`, `Polynomial.aeval_C_units_mul_reverse`), and evaluating the
reversal of a degree-zero polynomial in an algebra yields the image of its leading coefficient
(`Polynomial.aeval_reverse_eq_algebraMap_leadingCoeff`,
`Polynomial.isUnit_aeval_reverse_of_natDegree_eq_zero`). Reflection at a degree bound stays within
that bound, also after a coefficient map, and its coefficient at the bound is the constant
coefficient; the coefficients of `reflect d p * q` at and above `d` are the correlations
`∑ i, p_i * q_{i + j}` of the coefficients of `p` and `q` (`Polynomial.coeff_reflect_mul`). When a
coefficient map preserves `natDegree p` (in particular, when it does not kill the leading
coefficient, or when the leading coefficient is a unit and the target is nontrivial), it commutes
with reversal (`Polynomial.reverse_map_of_natDegree_eq`,
`Polynomial.reverse_map_of_leadingCoeff_ne_zero`); reversal also commutes with any coefficient map
when `p.leadingCoeff` is a unit (`Polynomial.reverse_map_of_isUnit_leadingCoeff`). The reverse of
`(X - C a) ^ n`, and its reflection at `n`, is `(1 - C a * X) ^ n`, and over a nontrivial ring its
factor `1 - X` (for `a = 1`) is nonzero. Conversely the reflection of `(1 - C a * X ^ N) ^ k` at
the degree bound `N * k` is `(X ^ N - C a) ^ k` (`Polynomial.reflect_one_sub_C_mul_X_pow_pow`, with
`Polynomial.reflect_one_sub_C_mul_X_pow` for `N = 1`, `Polynomial.reflect_one_sub_X_pow_pow` for
`a = 1`, and `Polynomial.reflect_one_sub_X_pow` for both).

A monic polynomial over a ring without zero divisors is reciprocal up to sign, `p.reverse = ±p`,
exactly when `p.reverse = C (p.coeff 0) * p` (`Polynomial.Monic.reverse_eq_C_coeff_zero_mul_iff`);
this is the shape in which the minimal polynomial of an inverse presents itself. The constant
coefficient of such a `p` is then `1` or `-1` (`Polynomial.Monic.coeff_zero_eq_one_of_reverse_eq`
and `Polynomial.Monic.coeff_zero_eq_neg_one_of_reverse_eq_neg`).

Finally, reflecting the difference `p(X) - p(X - a)` at a bound on the degree of `p`, its first
coefficient past the degree drop is `natDegree p * a * leadingCoeff p`: the top terms cancel and
the subleading term is read off from the Taylor expansion of `p` at `-a`.

Over a semifield, translating by `τ` and reflecting at a degree bound `d` sends the root `a⁻¹ + τ`
of `p` to the root `a` of `(taylor τ p).reflect d` (`Polynomial.isRoot_reflect_taylor_iff`), and
composing the degree-`d` reflection with `X - C a₀` evaluates to `(z - a₀) ^ d * P.eval (z - a₀)⁻¹`
with degree at most `d` and degree-`d` coefficient `P.eval 0`
(`Polynomial.eval_reflect_comp_X_sub_C`, `Polynomial.natDegree_reflect_comp_X_sub_C_le`,
`Polynomial.coeff_reflect_comp_X_sub_C`).

When `p.coeff 0 ≠ 0`, rescaling the roots of the reversal by `c` is the reflection of `p(c X)` at
the degree of `p` (`Polynomial.scaleRoots_reverse_eq_reflect_comp_C_mul_X`), and it commutes
with a coefficient map that keeps the leading and trailing coefficients
(`Polynomial.map_scaleRoots_reverse`). Over a field, rescaling the reversal by `c ≠ 0` moves each
nonzero root `α` to `c / α`, keeping its multiplicity
(`Polynomial.rootMultiplicity_scaleRoots_reverse`); when `p.coeff 0 ≠ 0` this holds at every
point, including `0` (`Polynomial.rootMultiplicity_scaleRoots_reverse_of_coeff_zero_ne_zero`).
Likewise, over a field with `p.coeff 0 ≠ 0`, the root multiset of the reversal is the image of that
of `p` under inversion (`Polynomial.roots_reverse`).

If `f` splits over a field, `f.coeff 0 ≠ 0` and the roots of `f` are stable under `α ↦ q / α`, then
`f(0) * reverse f (X) = lc(f) * f(q X)`, where `lc(f)` is the leading coefficient
(`Polynomial.Splits.C_coeff_zero_mul_reverse_of_roots_map_div`). For a polynomial over a ring `R`
it is enough that this holds in a field in which `R` embeds
(`Polynomial.C_coeff_zero_mul_reverse_of_aroots_map_div`). Under the same hypotheses
`q ^ n * (reverse f (X)) ^ 2 = f(q X) ^ 2`, where `n` is the degree of `f`
(`Polynomial.C_pow_natDegree_mul_reverse_sq_of_aroots_map_div`).

Over a field, reversal and reflection at a bound on the degree preserve splitting
(`Polynomial.Splits.reverse`, `Polynomial.Splits.reflect`).

Raising the degree bound of a reflection by `m` multiplies it by `X ^ m`
(`Polynomial.reflect_add_eq_mul_X_pow`). For an `R`-linear functional `φ` on an `R`-algebra and
an element `x`, applying `φ` to the evaluation at `x` of the reflection of `p` at a bound `N` on its
degree gives the coefficient of `t ^ N` in the product of `p(t)` with the generating series
`∑ φ(xⁿ) tⁿ` (`Polynomial.linearMap_aeval_reflect`). In the product of this series with the
reversal of `p`, the coefficients from the degree of `p` on are the values `φ(xᵏ p(x))`
(`Polynomial.coeff_mk_mul_reverse`).

A polynomial of degree strictly below half a reflection bound is determined by the difference
between its reflection and itself (`Polynomial.eq_of_reflect_sub_self_eq`). This separates the low
and high coefficients in reciprocal polynomial characterizations.
-/

public section

namespace Polynomial

variable {R S : Type*}

/-- Reflection permutes the coefficients, hence preserves the evaluation at one. -/
@[simp] theorem eval_one_reflect [Semiring R] (p : R[X]) (N : ℕ) :
    (p.reflect N).eval 1 = p.eval 1 := by
  simp [eval_eq_sum, Polynomial.sum, reflect_support,
    Finset.sum_image (revAt N).injective.injOn, coeff_reflect, revAt_invol]

/-- Reversal preserves the evaluation at one. -/
@[simp] theorem eval_one_reverse [Semiring R] (p : R[X]) :
    p.reverse.eval 1 = p.eval 1 :=
  eval_one_reflect p p.natDegree

/-- Evaluating a reflection at the inverse of an invertible point, then multiplying on the right
by the bound's power of that point, recovers the original evaluation. The coefficients need
not commute with each other or with the evaluation point. -/
theorem eval₂_reflect_mul_pow' [Semiring R] [Semiring S] (p : R[X])
    (f : R →+* S) (x : S) [Invertible x] {N : ℕ} (hN : p.natDegree ≤ N) :
    (p.reflect N).eval₂ f (⅟x) * x ^ N = p.eval₂ f x := by
  -- As in `eval₂_reflect_mul_pow`, check the reflection identity on monomials.
  refine induction_with_natDegree_le
    (fun q ↦ (q.reflect N).eval₂ f (⅟x) * x ^ N = q.eval₂ f x) _ ?_ ?_ ?_ p hN
  · simp
  · intro n r _ hn
    rw [reflect_C_mul_X_pow]
    simp only [revAt_le hn, C_mul_X_pow_eq_monomial, eval₂_monomial]
    rw [mul_assoc, ← invOf_pow]
    congr 1
    rw [invOf_mul_eq_iff_eq_mul_left, ← pow_add, Nat.sub_add_cancel hn]
  · intros
    simp [*, add_mul]

/-- Reflection at any bound on the degree exchanges an invertible root with its inverse
in a semiring. -/
@[simp]
theorem eval₂_reflect_eq_zero_iff' [Semiring R] [Semiring S] (p : R[X])
    (f : R →+* S) (x : S) [Invertible x] {N : ℕ} (hN : p.natDegree ≤ N) :
    (p.reflect N).eval₂ f (⅟x) = 0 ↔ p.eval₂ f x = 0 := by
  rw [← p.eval₂_reflect_mul_pow' f x hN, ((isUnit_of_invertible x).pow N).mul_left_eq_zero]

/-- Evaluating a reversal at the inverse of an invertible point and multiplying on the right
by that point to the polynomial's degree recovers the original evaluation. -/
theorem eval₂_reverse_mul_pow' [Semiring R] [Semiring S] (p : R[X])
    (f : R →+* S) (x : S) [Invertible x] :
    p.reverse.eval₂ f (⅟x) * x ^ p.natDegree = p.eval₂ f x :=
  p.eval₂_reflect_mul_pow' f x le_rfl

/-- Reversal exchanges an invertible root with its inverse in a semiring. The coefficients
need not commute with each other or with the evaluation point. -/
@[simp]
theorem eval₂_reverse_eq_zero_iff' [Semiring R] [Semiring S] (p : R[X])
    (f : R →+* S) (x : S) [Invertible x] :
    p.reverse.eval₂ f (⅟x) = 0 ↔ p.eval₂ f x = 0 :=
  p.eval₂_reflect_eq_zero_iff' f x le_rfl

/-- Evaluating a reflection at the inverse of a nonzero point, then multiplying on the right
by the bound's power of that point, recovers the original evaluation. -/
theorem eval₂_inv_reflect_mul_pow [Semiring R] [DivisionSemiring S] (p : R[X])
    (f : R →+* S) {x : S} (hx : x ≠ 0) {N : ℕ} (hN : p.natDegree ≤ N) :
    (p.reflect N).eval₂ f x⁻¹ * x ^ N = p.eval₂ f x := by
  let := invertibleOfNonzero hx
  simpa only [invOf_eq_inv] using p.eval₂_reflect_mul_pow' f x hN

/-- Reflection at any bound on the degree exchanges nonzero roots with their inverses
in a division semiring. -/
@[simp]
theorem eval₂_inv_reflect_eq_zero_iff [Semiring R] [DivisionSemiring S] (p : R[X])
    (f : R →+* S) {x : S} (hx : x ≠ 0) {N : ℕ} (hN : p.natDegree ≤ N) :
    (p.reflect N).eval₂ f x⁻¹ = 0 ↔ p.eval₂ f x = 0 := by
  let := invertibleOfNonzero hx
  simpa only [invOf_eq_inv] using p.eval₂_reflect_eq_zero_iff' f x hN

/-- Evaluating a reversal at the inverse of a nonzero point and multiplying on the right
by that point to the polynomial's degree recovers the original evaluation. -/
theorem eval₂_inv_reverse_mul_pow [Semiring R] [DivisionSemiring S] (p : R[X])
    (f : R →+* S) {x : S} (hx : x ≠ 0) :
    p.reverse.eval₂ f x⁻¹ * x ^ p.natDegree = p.eval₂ f x :=
  p.eval₂_inv_reflect_mul_pow f hx le_rfl

/-- Reversal exchanges a nonzero root with its inverse in a division semiring. The coefficients
need not commute with each other or with the evaluation point. -/
@[simp]
theorem eval₂_inv_reverse_eq_zero_iff [Semiring R] [DivisionSemiring S] (p : R[X])
    (f : R →+* S) {x : S} (hx : x ≠ 0) :
    p.reverse.eval₂ f x⁻¹ = 0 ↔ p.eval₂ f x = 0 :=
  p.eval₂_inv_reflect_eq_zero_iff f hx le_rfl

/-- Reflection of a power at the corresponding multiple of a degree bound is the power
of the reflection. -/
@[simp]
theorem reflect_pow [Semiring R] (p : R[X]) {N : ℕ} (hN : p.natDegree ≤ N) (k : ℕ) :
    (p ^ k).reflect (k * N) = p.reflect N ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul, reflect_mul _ _ (natDegree_pow_le_of_le k hN) hN,
      ih, pow_succ]

/-- Reflection at a fixed bound commutes with finite sums. -/
theorem reflect_sum [Semiring R] {ι : Type*} (s : Finset ι) (f : ι → R[X]) (N : ℕ) :
    (∑ i ∈ s, f i).reflect N = ∑ i ∈ s, (f i).reflect N := by
  ext k
  simp only [coeff_reflect, finsetSum_coeff]

/-- Reflection of a finite product, at the sum of degree bounds for its factors, is the product
of the reflections of the factors at their bounds. -/
theorem reflect_prod [CommSemiring R] {ι : Type*} (s : Finset ι) (f : ι → R[X]) (N : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ N i) :
    (∏ i ∈ s, f i).reflect (∑ i ∈ s, N i) = ∏ i ∈ s, (f i).reflect (N i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, Finset.sum_empty, ← C_1, reflect_C,
      pow_zero, mul_one]
  | insert a s ha ih =>
    have hs : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, N i :=
      (natDegree_prod_le _ _).trans <|
        Finset.sum_le_sum fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      reflect_mul _ _ (h a (Finset.mem_insert_self a s)) hs,
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]

/-- Raising the degree bound of a reflection by `m` multiplies the reflection by `X ^ m`. -/
theorem reflect_add_eq_mul_X_pow [Semiring R] {p : R[X]} {N : ℕ} (hp : p.natDegree ≤ N)
    (m : ℕ) : p.reflect (N + m) = p.reflect N * X ^ m := by
  simpa [reflect_one] using reflect_mul p 1 hp (natDegree_one.trans_le (Nat.zero_le m))

/-- Reflection at a bound on the degree stays within that bound. -/
theorem natDegree_reflect_le_of_natDegree_le [Semiring R] {p : R[X]} {N : ℕ}
    (hN : p.natDegree ≤ N) : (p.reflect N).natDegree ≤ N :=
  natDegree_reflect_le.trans (max_le le_rfl hN)

/-- Reflection at a bound on the degree, followed by a coefficient map, stays within that bound. -/
theorem natDegree_map_reflect_le_of_natDegree_le [Semiring R] [Semiring S] (f : R →+* S)
    {p : R[X]} {N : ℕ} (hN : p.natDegree ≤ N) : ((p.reflect N).map f).natDegree ≤ N :=
  natDegree_map_le.trans (natDegree_reflect_le_of_natDegree_le hN)

/-- For an `R`-linear functional `φ` on an `R`-algebra, an element `x`, and a polynomial `p` of
degree at most `N`, applying `φ` to the evaluation at `x` of the reflection `reflect N p`, which has
the coefficients of `p` in reverse order, gives the coefficient of `t ^ N` in the product of `p(t)`
with the generating series `∑ φ(xⁿ) tⁿ`. -/
theorem linearMap_aeval_reflect [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]
    (φ : A →ₗ[R] R) (x : A) {p : R[X]} {N : ℕ} (hp : p.natDegree ≤ N) :
    φ (aeval x (p.reflect N)) =
      PowerSeries.coeff N ((p : PowerSeries R) * PowerSeries.mk fun n ↦ φ (x ^ n)) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_reflect_le_of_natDegree_le hp)),
    map_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (p : PowerSeries R) *
        PowerSeries.coeff j (PowerSeries.mk fun n ↦ φ (x ^ n))),
    ← Finset.sum_range_reflect _ (N + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp [coeff_reflect, Nat.sub_sub_self hi]

/-- For an `R`-linear functional `φ` on an `R`-algebra, an element `x`, and a polynomial `p` of
degree `d`, the coefficient of `t ^ (d + k)` in the product of the generating series `∑ φ(xⁿ) tⁿ`
with the reversal of `p` is `φ(xᵏ p(x))`. -/
theorem coeff_mk_mul_reverse [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]
    (φ : A →ₗ[R] R) (x : A) (p : R[X]) (k : ℕ) :
    PowerSeries.coeff (p.natDegree + k)
        (PowerSeries.mk (fun n ↦ φ (x ^ n)) * (p.reverse : PowerSeries R)) =
      φ (x ^ k * aeval x p) := by
  rw [mul_comm,
    ← linearMap_aeval_reflect φ x ((reverse_natDegree_le p).trans (Nat.le_add_right _ k)),
    reflect_add_eq_mul_X_pow (reverse_natDegree_le p), reverse, reflect_reflect, mul_comm,
    map_mul, map_pow, aeval_X]

/-- The coefficient of the reflection at the bound itself is the constant coefficient. -/
theorem coeff_reflect_self [Semiring R] (p : R[X]) (N : ℕ) :
    (p.reflect N).coeff N = p.coeff 0 := by
  rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self]

/-- For `p` of degree at most `d`, the coefficient of `X ^ (d + j)` in `reflect d p * q` is the
correlation `∑ i, p_i * q_{i + j}` of the coefficients of `p` and `q` at shift `j`. -/
theorem coeff_reflect_mul [Semiring R] {p : R[X]} (q : R[X]) {d : ℕ} (hp : p.natDegree ≤ d)
    (j : ℕ) : (reflect d p * q).coeff (d + j) =
      ∑ i ∈ Finset.range (d + 1), p.coeff i * q.coeff (i + j) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun a b ↦
    (reflect d p).coeff a * q.coeff b]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ (d + j).succ)) fun i _ hi ↦ ?_,
    ← Finset.sum_range_reflect]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi := Finset.mem_range.1 hi
    rw [coeff_reflect, revAt_le (by omega)]
    congr 2 <;> omega
  · have hi : d < i := by simpa using hi
    rw [coeff_eq_zero_of_natDegree_lt
      ((natDegree_reflect_le_of_natDegree_le hp).trans_lt hi), zero_mul]

/-- The coefficients of an anti-reciprocal polynomial are antisymmetric under the exponent
reversal `revAt d`. -/
theorem coeff_revAt_of_reflect_eq_neg [Ring R] {f : R[X]} {d : ℕ}
    (hanti : f.reflect d = -f) (k : ℕ) :
    f.coeff (revAt d k) = -f.coeff k := by
  rw [← coeff_reflect, hanti, coeff_neg]

/-- When a ring homomorphism preserves `p.natDegree`, polynomial reversal commutes with
`Polynomial.map f`. -/
theorem reverse_map_of_natDegree_eq [Semiring R] [Semiring S] {p : R[X]}
    (f : R →+* S) (hf : (p.map f).natDegree = p.natDegree) :
    (p.map f).reverse = p.reverse.map f := by
  rw [reverse, reverse, hf, reflect_map]

/-- When a ring homomorphism does not kill `p.leadingCoeff`, polynomial reversal commutes with
`Polynomial.map f`. -/
theorem reverse_map_of_leadingCoeff_ne_zero [Semiring R] [Semiring S] {p : R[X]}
    (f : R →+* S) (hf : f p.leadingCoeff ≠ 0) :
    (p.map f).reverse = p.reverse.map f :=
  reverse_map_of_natDegree_eq f (natDegree_map_of_leadingCoeff_ne_zero f hf)

/-- When `p.leadingCoeff` is a unit, polynomial reversal commutes with `Polynomial.map f`. -/
theorem reverse_map_of_isUnit_leadingCoeff [Semiring R] [Semiring S] {p : R[X]}
    (hp : IsUnit p.leadingCoeff) (f : R →+* S) :
    (p.map f).reverse = p.reverse.map f := by
  nontriviality S
  exact reverse_map_of_leadingCoeff_ne_zero f (hp.map f).ne_zero

/-- Reversing a polynomial scaled on the left by a unit pulls the unit scalar out. -/
@[simp]
theorem reverse_C_mul_of_isUnit [Semiring R] {a : R} (ha : IsUnit a) (p : R[X]) :
    (C a * p).reverse = C a * p.reverse := by
  rw [reverse, reverse, natDegree_C_mul_of_isUnit ha, reflect_C_mul]

/-- Scaling a polynomial by a unit leaves the normalised reverse polynomial `lc(p)⁻¹ * p*`
unchanged. -/
theorem C_inverse_leadingCoeff_mul_reverse_C_mul [Semiring R] {a : R} (ha : IsUnit a)
    (p : R[X]) :
    C (Ring.inverse (C a * p).leadingCoeff) * (C a * p).reverse =
      C (Ring.inverse p.leadingCoeff) * p.reverse := by
  calc C (Ring.inverse (C a * p).leadingCoeff) * (C a * p).reverse
      = C (Ring.inverse p.leadingCoeff * Ring.inverse a) * (C a * p.reverse) := by
        rw [leadingCoeff_C_mul_of_isUnit ha, reverse_C_mul_of_isUnit ha,
          Ring.inverse_mul (Or.inl ha)]
    _ = C (Ring.inverse p.leadingCoeff) * (C (Ring.inverse a * a) * p.reverse) := by
        simp only [map_mul, mul_assoc]
    _ = C (Ring.inverse p.leadingCoeff) * p.reverse := by
        rw [Ring.inverse_mul_cancel _ ha, map_one, one_mul]

/-- Evaluating the reversal of a unit-scalar multiple `C a * p` in an `R`-algebra scales the
evaluation of `p.reverse` by `a`. -/
theorem aeval_C_mul_reverse [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]
    (x : A) {a : R} (ha : IsUnit a) (p : R[X]) :
    aeval x (C a * p).reverse = a • aeval x p.reverse := by
  rw [reverse_C_mul_of_isUnit ha, map_mul, aeval_C, Algebra.smul_def]

/-- Evaluating the reversal of a `Units`-scalar multiple `C (c : R) * p` in an `R`-algebra scales
the evaluation of `p.reverse` by `c : Rˣ`. -/
theorem aeval_C_units_mul_reverse [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]
    (x : A) (c : Rˣ) (p : R[X]) :
    aeval x (C (c : R) * p).reverse = c • aeval x p.reverse := by
  rw [aeval_C_mul_reverse x c.isUnit p, Units.smul_def]

/-- Evaluating the reversal of a degree-zero polynomial in an `R`-algebra yields the image of its
leading coefficient. -/
theorem aeval_reverse_eq_algebraMap_leadingCoeff [CommSemiring R] {A : Type*} [Semiring A]
    [Algebra R A] (x : A) {p : R[X]} (hp : p.natDegree = 0) :
    aeval x p.reverse = algebraMap R A p.leadingCoeff := by
  simpa [reverse_C, aeval_C, ← hp, coeff_natDegree] using
    congrArg (fun q : R[X] ↦ aeval x q.reverse) (eq_C_of_natDegree_eq_zero hp)

/-- Evaluating the reversal of a degree-zero polynomial with invertible leading coefficient in an
`R`-algebra produces a unit. -/
theorem isUnit_aeval_reverse_of_natDegree_eq_zero [CommSemiring R] {A : Type*} [Semiring A]
    [Algebra R A] (x : A) {p : R[X]} (hp : p.natDegree = 0) (hu : IsUnit p.leadingCoeff) :
    IsUnit (aeval x p.reverse) :=
  aeval_reverse_eq_algebraMap_leadingCoeff x hp ▸ hu.map (algebraMap R A)

/-- The reversal of `1` is `1`. -/
@[simp]
theorem reverse_one [Semiring R] : (1 : R[X]).reverse = 1 := by
  rw [← C_1, reverse_C, C_1]

/-- A monic polynomial `p` with `p.reverse = p` has constant coefficient `1`. -/
theorem Monic.coeff_zero_eq_one_of_reverse_eq [Semiring R] {p : R[X]} (hp : p.Monic)
    (h : p.reverse = p) : p.coeff 0 = 1 := by
  rw [← h, coeff_zero_reverse, hp.leadingCoeff]

/-- A monic polynomial `p` with `p.reverse = -p` has constant coefficient `-1`. -/
theorem Monic.coeff_zero_eq_neg_one_of_reverse_eq_neg [Ring R] {p : R[X]} (hp : p.Monic)
    (h : p.reverse = -p) : p.coeff 0 = -1 := by
  rw [← neg_eq_iff_eq_neg, ← coeff_neg, ← h, coeff_zero_reverse, hp.leadingCoeff]

/-- A monic polynomial `p` without zero divisors in its coefficients satisfies
`p.reverse = C (p.coeff 0) * p` exactly when it is reciprocal up to sign: `p.reverse = p` or
`p.reverse = -p`. -/
theorem Monic.reverse_eq_C_coeff_zero_mul_iff [Ring R] [NoZeroDivisors R] {p : R[X]}
    (hp : p.Monic) : p.reverse = C (p.coeff 0) * p ↔ p.reverse = p ∨ p.reverse = -p := by
  constructor
  · intro h
    have hc : p.coeff 0 * p.coeff 0 = 1 := by
      rw [← coeff_C_mul, ← h, coeff_zero_reverse, hp.leadingCoeff]
    rcases mul_self_eq_one_iff.mp hc with hc | hc <;> simp [h, hc]
  · rintro (h | h)
    · rw [hp.coeff_zero_eq_one_of_reverse_eq h, C_1, one_mul, h]
    · rw [hp.coeff_zero_eq_neg_one_of_reverse_eq_neg h, C_neg, C_1, neg_one_mul, h]

/-- Reflection exchanges an invertible root with its inverse, preserving its multiplicity.
The degree bound can exceed the actual degree, and the zero polynomial is included. -/
@[simp]
theorem rootMultiplicity_reflect [CommRing R] (p : R[X]) {N : ℕ}
    (hN : p.natDegree ≤ N) (u : Rˣ) :
    (p.reflect N).rootMultiplicity (↑u⁻¹) = p.rootMultiplicity (↑u) := by
  by_cases hp : p = 0
  · simp [hp]
  have := Nontrivial.of_polynomial_ne hp
  let : Invertible (↑u : R) := u.isUnit.invertible
  obtain ⟨q, heq, hqroot⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp (↑u)
  let m := p.rootMultiplicity (↑u)
  have hq : q ≠ 0 := right_ne_zero_of_mul (heq ▸ hp)
  have hdeg : p.natDegree = m + q.natDegree := by
    rw [heq, ((monic_X_sub_C (↑u)).pow m).natDegree_mul' hq]
    simp [m, (monic_X_sub_C (↑u : R)).natDegree_pow]
  have hqN : q.natDegree ≤ N - m := by omega
  have hmN : m ≤ N := by omega
  have hlinear : (X - C (↑u : R)).reflect 1 =
      C (-(↑u : R)) * (X - C (↑u⁻¹ : R)) := by
    rw [reflect_sub, reflect_one_X, reflect_C, mul_sub, ← C_mul]
    simp [sub_eq_add_neg, add_comm]
  have hfactor : p.reflect N =
      (C ((-(↑u : R)) ^ m) * q.reflect (N - m)) * (X - C (↑u⁻¹ : R)) ^ m := by
    have hpow : ((X - C (↑u : R)) ^ m).reflect m =
        (C (-(↑u : R)) * (X - C (↑u⁻¹ : R))) ^ m := by
      rw [← hlinear, ← reflect_pow _ (N := 1) (by simp), Nat.mul_one]
    conv_lhs => rw [heq]
    conv_lhs => arg 1; rw [← Nat.add_sub_of_le hmN]
    rw [reflect_mul _ _ (by simp [m, (monic_X_sub_C (↑u : R)).natDegree_pow]) hqN,
      hpow, mul_pow, ← C_pow]
    ring
  have hqeval : (q.reflect (N - m)).eval (↑u⁻¹) ≠ 0 := by
    have hqeval : q.eval (↑u) ≠ 0 := by
      simpa only [dvd_iff_isRoot, IsRoot.def] using hqroot
    simpa only [invOf_units, eval₂_id] using
      (eval₂_reflect_eq_zero_iff (RingHom.id R) (↑u) (N - m) q hqN).not.2 hqeval
  have heval : (C ((-(↑u : R)) ^ m) * q.reflect (N - m)).eval (↑u⁻¹) ≠ 0 := by
    rw [eval_mul, eval_C]
    exact fun h ↦ hqeval (((u.isUnit.neg.pow m).mul_right_eq_zero).1 h)
  have hres : C ((-(↑u : R)) ^ m) * q.reflect (N - m) ≠ 0 := by
    intro h
    exact heval (by rw [h, eval_zero])
  rw [hfactor, rootMultiplicity_mul_X_sub_C_pow hres,
    rootMultiplicity_eq_zero (by simpa only [IsRoot.def] using heval), zero_add]

/-- Over a field, reflection exchanges the multiplicity at a nonzero point with the multiplicity of
the original polynomial at its inverse. -/
@[simp]
theorem rootMultiplicity_reflect_eq_inv [Field R] (p : R[X]) {N : ℕ} (hN : p.natDegree ≤ N)
    {t : R} (ht : t ≠ 0) :
    (p.reflect N).rootMultiplicity t = p.rootMultiplicity t⁻¹ := by
  simpa only [Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv] using
    p.rootMultiplicity_reflect hN (Units.mk0 t⁻¹ (inv_ne_zero ht))

/-- In a division semiring, a nonzero point is a root of a polynomial exactly when its inverse is
a root of the reflection. -/
theorem isRoot_reflect_inv_iff [DivisionSemiring R] (p : R[X]) {N : ℕ} (hN : p.natDegree ≤ N)
    {t : R} (ht : t ≠ 0) :
    (p.reflect N).IsRoot t⁻¹ ↔ p.IsRoot t := by
  simpa only [IsRoot.def, eval₂_id] using p.eval₂_inv_reflect_eq_zero_iff (RingHom.id R) ht hN

/-- The least exponent of the reflection of a nonzero polynomial at a bound `N` on its degree is the
excess of `N` over the degree. -/
@[simp]
theorem natTrailingDegree_reflect [Semiring R] (p : R[X]) (hp : p ≠ 0) {N : ℕ}
    (hN : p.natDegree ≤ N) : (p.reflect N).natTrailingDegree = N - p.natDegree := by
  apply le_antisymm
  · apply natTrailingDegree_le_of_ne_zero
    rw [coeff_reflect, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hN]
    exact leadingCoeff_ne_zero.mpr hp
  · apply le_natTrailingDegree (reflect_eq_zero_iff.not.2 hp)
    intro k hk
    rw [coeff_reflect, revAt_le (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- The excess of a reflection bound over the degree of a nonzero polynomial is exactly
the multiplicity of zero in its reflection. -/
@[simp]
theorem rootMultiplicity_reflect_zero [Ring R] (p : R[X]) (hp : p ≠ 0) {N : ℕ}
    (hN : p.natDegree ≤ N) :
    (p.reflect N).rootMultiplicity 0 = N - p.natDegree := by
  rw [rootMultiplicity_eq_natTrailingDegree', natTrailingDegree_reflect p hp hN]

/-- Reversal preserves multiplicity at nonzero roots, replacing each root by its inverse. -/
@[simp]
theorem rootMultiplicity_reverse [Field R] (p : R[X]) {a : R} (ha : a ≠ 0) :
    p.reverse.rootMultiplicity a⁻¹ = p.rootMultiplicity a := by
  simpa only [Units.val_inv_eq_inv_val, Units.val_mk0, reverse] using
    p.rootMultiplicity_reflect le_rfl (Units.mk0 a ha)

/-- Over a field, if `p.coeff 0 ≠ 0` the roots of the reversal of `p` are the inverses of the roots
of `p`, with multiplicity. Without the hypothesis the root `0` of `p` would be lost: `X.reverse = 1`
has no roots. -/
theorem roots_reverse [Field R] {p : R[X]} (h0 : p.coeff 0 ≠ 0) :
    p.reverse.roots = p.roots.map (·⁻¹) := by
  classical
  have hp : p ≠ 0 := fun h ↦ h0 (by rw [h, coeff_zero])
  ext a
  conv_rhs => rw [← inv_inv a]
  rw [Multiset.count_map_eq_count' _ _ inv_injective, count_roots, count_roots]
  rcases eq_or_ne a 0 with rfl | ha
  · rw [inv_zero, rootMultiplicity_eq_zero, rootMultiplicity_eq_zero]
    · rwa [IsRoot.def, ← coeff_zero_eq_eval_zero]
    · rw [IsRoot.def, ← coeff_zero_eq_eval_zero, coeff_zero_reverse]
      exact leadingCoeff_ne_zero.2 hp
  · rw [← rootMultiplicity_reverse p (inv_ne_zero ha), inv_inv]

/-- If `p.coeff 0 ≠ 0`, rescaling the roots of the reversal of `p` by `c` gives the reflection of
`p(c X)` at the degree of `p`: both have `X ^ k`-coefficient `p.coeff (d - k) * c ^ (d - k)`. -/
theorem scaleRoots_reverse_eq_reflect_comp_C_mul_X [Semiring R] (p : R[X]) (c : R)
    (h0 : p.coeff 0 ≠ 0) : p.reverse.scaleRoots c = (p.comp (C c * X)).reflect p.natDegree := by
  ext k
  rw [coeff_scaleRoots, coeff_reverse, reverse_natDegree, natTrailingDegree_eq_zero.2 (.inr h0),
    Nat.sub_zero, coeff_reflect, comp_C_mul_X_coeff]
  rcases le_or_gt k p.natDegree with hk | hk
  · rw [revAt_le hk]
  · rw [revAt_eq_self_of_lt hk, coeff_eq_zero_of_natDegree_lt hk, zero_mul, zero_mul]

/-- If a ring homomorphism `f` kills neither the leading nor the trailing coefficient of `p`, then
mapping by `f` commutes with reversal followed by rescaling of the roots. -/
theorem map_scaleRoots_reverse [Semiring R] [Semiring S] (p : R[X]) (c : R) {f : R →+* S}
    (hl : f p.leadingCoeff ≠ 0) (ht : f p.trailingCoeff ≠ 0) :
    (p.reverse.scaleRoots c).map f = (p.map f).reverse.scaleRoots (f c) := by
  rw [map_scaleRoots _ _ _ (by rwa [reverse_leadingCoeff]),
    reverse_map_of_leadingCoeff_ne_zero _ hl]

/-- Over a field, rescaling the reversal of `p` by `c ≠ 0` sends each nonzero root `α` of `p` to
`c / α` with the same multiplicity: at a nonzero point `a`, the multiplicity in
`p.reverse.scaleRoots c` is that of `p` at `c / a`. -/
theorem rootMultiplicity_scaleRoots_reverse [Field R] (p : R[X]) {c a : R} (hc : c ≠ 0)
    (ha : a ≠ 0) : (p.reverse.scaleRoots c).rootMultiplicity a = p.rootMultiplicity (c / a) := by
  rw [← rootMultiplicity_reverse p (div_ne_zero hc ha), inv_div,
    ← rootMultiplicity_scaleRoots p.reverse (a := a / c) (isRegular_iff_ne_zero.2 hc).left,
    mul_div_cancel₀ _ hc]

/-- Over a field, if `p.coeff 0 ≠ 0` and `c ≠ 0`, then at every point `a` the multiplicity in
`p.reverse.scaleRoots c` is that of `p` at `c / a`. At `a = 0` both multiplicities vanish, since
`c / 0 = 0`. -/
theorem rootMultiplicity_scaleRoots_reverse_of_coeff_zero_ne_zero [Field R] (p : R[X]) {c : R}
    (hc : c ≠ 0) (h0 : p.coeff 0 ≠ 0) (a : R) :
    (p.reverse.scaleRoots c).rootMultiplicity a = p.rootMultiplicity (c / a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hp : p ≠ 0 := fun h ↦ h0 (by rw [h, coeff_zero])
    -- the values at `0` are `p.leadingCoeff * c ^ p.natDegree` and `p.coeff 0`
    rw [div_zero, rootMultiplicity_eq_zero, rootMultiplicity_eq_zero]
    · rwa [IsRoot.def, ← coeff_zero_eq_eval_zero]
    · rw [IsRoot.def, ← coeff_zero_eq_eval_zero, coeff_scaleRoots, coeff_zero_reverse, Nat.sub_zero]
      exact mul_ne_zero (leadingCoeff_ne_zero.2 hp) (pow_ne_zero _ hc)
  · exact p.rootMultiplicity_scaleRoots_reverse hc ha

/-- Specializing a formal reversal preserves the multiplicities of invertible roots of the
specialized polynomial, even when specialization lowers the degree or gives zero. -/
@[simp]
theorem rootMultiplicity_map_reverse [Semiring R] [CommRing S] (p : R[X])
    (f : R →+* S) (u : Sˣ) :
    (p.reverse.map f).rootMultiplicity (↑u⁻¹) = (p.map f).rootMultiplicity (↑u) := by
  rw [reverse, ← reflect_map]
  exact (p.map f).rootMultiplicity_reflect natDegree_map_le u

/-- When a nonzero specialization drops degree, that degree drop is exactly the multiplicity
of zero in the specialized formal reversal. -/
@[simp]
theorem rootMultiplicity_map_reverse_zero [Semiring R] [Ring S] (p : R[X])
    (f : R →+* S) (hp : p.map f ≠ 0) :
    (p.reverse.map f).rootMultiplicity 0 = p.natDegree - (p.map f).natDegree := by
  rw [reverse, ← reflect_map]
  exact (p.map f).rootMultiplicity_reflect_zero hp natDegree_map_le

/-- The reverse of `X ^ n - C a` is `1 - C a * X ^ n`. -/
@[simp]
theorem reverse_X_pow_sub_C [Ring R] (n : ℕ) (a : R) :
    (X ^ n - C a).reverse = 1 - C a * X ^ n := by
  nontriviality R
  have hX : (X ^ n : R[X]).reverse = 1 := by
    rw [← mul_one (X ^ n), reverse_X_pow_mul, ← C_1, reverse_C]
  rw [sub_eq_add_neg, ← C_neg, reverse_add_C, hX, natDegree_X_pow, C_neg, neg_mul,
    ← sub_eq_add_neg]

/-- The reverse of a product of monic polynomials is the product of their reverses. -/
theorem reverse_multiset_prod_of_monic [CommSemiring R] {s : Multiset R[X]}
    (hs : ∀ p ∈ s, p.Monic) : s.prod.reverse = (s.map reverse).prod := by
  nontriviality R
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.prod_zero, Multiset.map_zero, Multiset.prod_zero, ← C_1, reverse_C]
  | cons p s ih =>
    have hp : p.Monic := hs p (Multiset.mem_cons_self p s)
    have hs' : ∀ q ∈ s, q.Monic := fun q hq => hs q (Multiset.mem_cons_of_mem hq)
    have hprod : s.prod.Monic := by simpa using monic_multiset_prod_of_monic s id hs'
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      reverse_mul (by rw [hp.leadingCoeff, hprod.leadingCoeff, one_mul]; exact one_ne_zero),
      ih hs']

/-- Reversal preserves powers over any semiring without zero divisors. -/
@[simp] theorem reverse_pow_of_domain [Semiring R] [NoZeroDivisors R]
    (f : R[X]) (r : ℕ) : (f ^ r).reverse = f.reverse ^ r := by
  let rev : R[X] →* R[X] :=
    { toFun := reverse
      map_one' := reverse_one
      map_mul' := reverse_mul_of_domain }
  exact map_pow rev f r

/-- Over a semiring without zero divisors, the reverse of a finite product is the product of the
reverses. -/
@[simp]
theorem reverse_prod_of_domain [CommSemiring R] [NoZeroDivisors R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) : (∏ i ∈ s, f i).reverse = ∏ i ∈ s, (f i).reverse := by
  induction s using Finset.cons_induction with
  | empty => exact reverse_one
  | cons i s hi ih => rw [Finset.prod_cons, Finset.prod_cons, reverse_mul_of_domain, ih]

/-- The reflection of `(X - C a) ^ n` at `n` is `(1 - C a * X) ^ n`. -/
@[simp]
theorem reflect_X_sub_C_pow [Ring R] (a : R) (n : ℕ) :
    ((X - C a) ^ n).reflect n = (1 - C a * X) ^ n := by
  simpa [reflect_sub, reflect_C] using reflect_pow (X - C a) (natDegree_X_sub_C_le a) n

/-- The reflection of `(X - 1) ^ n` at `n` is `(1 - X) ^ n`. This is the form `reflect_X_sub_C_pow`
takes after `C 1` simplifies to `1`. -/
@[simp]
theorem reflect_X_sub_one_pow [Ring R] (n : ℕ) :
    ((X - 1 : R[X]) ^ n).reflect n = (1 - X) ^ n := by
  simpa using reflect_X_sub_C_pow (1 : R) n

/-- The reverse of `(X - C a) ^ n` is `(1 - C a * X) ^ n`. -/
@[simp]
theorem reverse_X_sub_C_pow [Ring R] (a : R) (n : ℕ) :
    ((X - C a) ^ n).reverse = (1 - C a * X) ^ n := by
  nontriviality R
  rw [reverse, (monic_X_sub_C a).natDegree_pow, natDegree_X_sub_C, mul_one, reflect_X_sub_C_pow]

/-- The reflection of `(1 - C a * X ^ N) ^ k` at the degree bound `N * k` is `(X ^ N - C a) ^ k`. -/
@[simp]
theorem reflect_one_sub_C_mul_X_pow_pow [Ring R] (a : R) (N k : ℕ) :
    ((1 - C a * X ^ N) ^ k).reflect (N * k) = (X ^ N - C a) ^ k := by
  rw [mul_comm, reflect_pow _ ((natDegree_one_sub_C_mul_le a _).trans (natDegree_X_pow_le N))]
  simp [reflect_sub, reflect_one]

/-- The reflection of `(1 - C a * X) ^ n` at the degree bound `n` is `(X - C a) ^ n`. This is the
form `reflect_one_sub_C_mul_X_pow_pow` takes for `N = 1`, after `X ^ 1` simplifies to `X`. -/
@[simp]
theorem reflect_one_sub_C_mul_X_pow [Ring R] (a : R) (n : ℕ) :
    ((1 - C a * X) ^ n).reflect n = (X - C a) ^ n := by
  simpa using reflect_one_sub_C_mul_X_pow_pow a 1 n

/-- The reflection of `(1 - X ^ N) ^ k` at the degree bound `N * k` is `(X ^ N - 1) ^ k`. This is
the form `reflect_one_sub_C_mul_X_pow_pow` takes for `a = 1`, after `C 1 * X ^ N` simplifies to
`X ^ N`. -/
@[simp]
theorem reflect_one_sub_X_pow_pow [Ring R] (N k : ℕ) :
    ((1 - X ^ N : R[X]) ^ k).reflect (N * k) = (X ^ N - 1) ^ k := by
  simpa using reflect_one_sub_C_mul_X_pow_pow (1 : R) N k

/-- The reflection of `(1 - X) ^ n` at the degree bound `n` is `(X - 1) ^ n`. This is the form
`reflect_one_sub_X_pow_pow` takes for `N = 1`, after `X ^ 1` simplifies to `X`. -/
@[simp]
theorem reflect_one_sub_X_pow [Ring R] (n : ℕ) :
    ((1 - X : R[X]) ^ n).reflect n = (X - 1) ^ n := by
  simpa using reflect_one_sub_X_pow_pow (R := R) 1 n

/-- The reverse of `(X - 1) ^ n` is `(1 - X) ^ n`. This is the form `reverse_X_sub_C_pow` takes
after `C 1` simplifies to `1`, as in `LinearMap.charpoly_one`. -/
@[simp]
theorem reverse_X_sub_one_pow [Ring R] (n : ℕ) :
    ((X - 1 : R[X]) ^ n).reverse = (1 - X) ^ n := by
  simpa using reverse_X_sub_C_pow (1 : R) n

/-- Over a nontrivial ring, the polynomial `1 - X` is nonzero. -/
theorem one_sub_X_ne_zero [Ring R] [Nontrivial R] : (1 - X : R[X]) ≠ 0 :=
  fun h ↦ by simpa using congrArg (eval 0) h

/-- The reversal of a polynomial takes the value of the leading coefficient at `0`. -/
@[simp]
theorem eval_zero_reverse [Semiring R] (p : R[X]) : p.reverse.eval 0 = p.leadingCoeff := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]

/-- The reversal of a nonzero polynomial does not vanish at `0`, where its value is the leading
coefficient. -/
theorem eval_zero_reverse_ne_zero [Semiring R] {p : R[X]} (hp : p ≠ 0) : p.reverse.eval 0 ≠ 0 := by
  simpa using hp

/-- At a nonzero point `w`, the reversal of a polynomial `p` of degree `d` takes the value
`w ^ d p(w⁻¹)`. -/
theorem eval_reverse_of_ne_zero [Field R] (p : R[X]) {w : R} (hw : w ≠ 0) :
    p.reverse.eval w = w ^ p.natDegree * p.eval w⁻¹ := by
  let : Invertible w⁻¹ := invertibleOfNonzero (inv_ne_zero hw)
  have h := eval₂_reverse_mul_pow (RingHom.id R) w⁻¹ p
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id, inv_pow] at h
  rw [← h, mul_comm, inv_mul_cancel_right₀ (pow_ne_zero _ hw)]

/-- At a nonzero point `s`, the quotient of two polynomials of degree at most `N` at `s⁻¹` is the
quotient of their reflections at `N` at `s`: the quotient read in the reciprocal coordinate. -/
theorem eval_inv_div_eval_inv [DivisionSemiring R] {p q : R[X]} {N : ℕ} (hp : p.natDegree ≤ N)
    (hq : q.natDegree ≤ N) {s : R} (hs : s ≠ 0) :
    p.eval s⁻¹ / q.eval s⁻¹ = (p.reflect N).eval s / (q.reflect N).eval s := by
  have h (r : R[X]) (hr : r.natDegree ≤ N) : r.eval s⁻¹ = (r.reflect N).eval s * s⁻¹ ^ N := by
    simpa [eval₂_id] using (r.eval₂_inv_reflect_mul_pow (RingHom.id R) (inv_ne_zero hs) hr).symm
  rw [h p hp, h q hq, mul_div_mul_right _ _ (pow_ne_zero N (inv_ne_zero hs))]

/-- If `q.eval c = c ^ d * p.eval c⁻¹` for every nonzero `c` in an infinite set `S`, then `p` has
degree at most `d`. Otherwise the reverse of `p` would be `X ^ (p.natDegree - d) * q`, which
vanishes at `0`, while its value there is the leading coefficient of `p`. -/
theorem natDegree_le_of_eval_eq_pow_mul_eval_inv [Field R] {p q : R[X]} {d : ℕ} {S : Set R}
    (hS : S.Infinite) (h : ∀ c ∈ S, c ≠ 0 → q.eval c = c ^ d * p.eval c⁻¹) :
    p.natDegree ≤ d := by
  by_contra! hlt
  have hp : p ≠ 0 := by rintro rfl; simp at hlt
  have hpow : ∀ c : R, c ^ (p.natDegree - d) * c ^ d = c ^ p.natDegree := fun c => by
    rw [← pow_add, Nat.sub_add_cancel hlt.le]
  have hrev : p.reverse = X ^ (p.natDegree - d) * q :=
    eq_of_infinite_eval_eq _ _ <| (hS.sdiff (Set.finite_singleton 0)).mono fun c hc => by
      obtain ⟨hc, hc0 : c ≠ 0⟩ := hc
      simp only [Set.mem_ofPred_eq, eval_reverse_of_ne_zero p hc0, eval_mul, eval_pow, eval_X,
        h c hc hc0, ← mul_assoc, hpow]
  apply eval_zero_reverse_ne_zero hp
  simp [hrev, zero_pow (Nat.sub_ne_zero_of_lt hlt)]

/-- Reflected at a bound `N` on the degree of `p`, the difference `p(X) - p(X - a)` has
coefficient `natDegree p * a * leadingCoeff p` in degree `N - natDegree p + 1`. -/
theorem coeff_reflect_sub_comp_X_sub_C [CommRing R] (p : R[X]) {N : ℕ} (hp : p.natDegree ≤ N)
    (a : R) :
    (reflect N (p - p.comp (X - C a))).coeff (N - p.natDegree + 1) =
      p.natDegree * a * p.leadingCoeff := by
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · rw [eq_C_of_natDegree_eq_zero h0]
    simp
  -- Passing from `p` to `p(X - a)` lowers the subleading coefficient by that amount.
  have h := nextCoeff_taylor p (-a)
  rw [nextCoeff_of_natDegree_pos (by rwa [natDegree_taylor]), natDegree_taylor,
    nextCoeff_of_natDegree_pos hpos, taylor_apply, map_neg, ← sub_eq_add_neg] at h
  rw [coeff_reflect, revAt_le (by omega), show N - (N - p.natDegree + 1) = p.natDegree - 1 by
    omega, coeff_sub, h]
  ring

/-- Translating by `τ` and reflecting at a degree bound `d` sends the root `a⁻¹ + τ` of `p` to
the root `a` of `(taylor τ p).reflect d`, for nonzero `a`, when `natDegree p ≤ d`. -/
theorem isRoot_reflect_taylor_iff {K : Type*} [Semifield K] {p : K[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) (τ : K) {a : K} (ha : a ≠ 0) :
    ((taylor τ p).reflect d).IsRoot a ↔ p.IsRoot (a⁻¹ + τ) := by
  let : Invertible a⁻¹ := invertibleOfNonzero (inv_ne_zero ha)
  have h := eval₂_reflect_eq_zero_iff (RingHom.id K) a⁻¹ d (taylor τ p) (by simpa using hp)
  simpa [IsRoot.def, eval₂_id, taylor_apply, eval_comp] using h

/-- Reversing a scalar multiple of a product of linear factors with nonzero roots gives the
scalar times the product of the reciprocal linear factors: reversal replaces each root `r i` by
its reciprocal and multiplies the original scalar by `∏ i ∈ s, -r i`. Only the roots indexed
by `s` need be nonzero. -/
theorem reverse_C_mul_prod_X_sub_C {K ι : Type*} [Field K] (s : Finset ι) (r : ι → K) (c : K)
    (hr0 : ∀ i ∈ s, r i ≠ 0) :
    (C c * ∏ i ∈ s, (X - C (r i))).reverse =
      C (c * ∏ i ∈ s, -r i) * ∏ i ∈ s, (X - C (r i)⁻¹) := by
  have hrev : (∏ i ∈ s, (X - C (r i))).reverse = ∏ i ∈ s, (1 - C (r i) * X) := by
    have h := reverse_multiset_prod_of_monic (s := s.val.map fun i ↦ X - C (r i))
      (by simp [monic_X_sub_C])
    have hf (i : ι) : (X - C (r i)).reverse = 1 - C (r i) * X := by
      simpa using reverse_X_pow_sub_C 1 (r i)
    rw [Finset.prod, Finset.prod, h, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun i _ ↦ hf i)
  have hlin (i : ι) (hi : i ∈ s) :
      1 - C (r i) * X = C (-r i) * (X - C (r i)⁻¹) := by
    rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ (hr0 i hi)]
    simp [C_neg]
    ring
  conv_lhs => rw [reverse_mul_of_domain, reverse_C, hrev]
  rw [Finset.prod_congr rfl hlin]
  simp only [Finset.prod_mul_distrib, ← map_prod]
  rw [← mul_assoc, ← C_mul]

/-- Evaluating the translated reflection `(P.reflect d).comp (X - C a₀)` at `z ≠ a₀` gives
`(z - a₀) ^ d * P.eval (z - a₀)⁻¹` whenever `P.natDegree ≤ d`. -/
theorem eval_reflect_comp_X_sub_C {K : Type*} [Field K] {a₀ z : K} {d : ℕ} {P : K[X]}
    (hP : P.natDegree ≤ d) (hz : z ≠ a₀) :
    ((P.reflect d).comp (X - C a₀)).eval z = (z - a₀) ^ d * P.eval (z - a₀)⁻¹ := by
  have h := (P.reflect d).eval₂_inv_reflect_mul_pow (RingHom.id K) (sub_ne_zero.mpr hz)
    (natDegree_reflect_le_of_natDegree_le hP)
  simp only [reflect_reflect, eval₂_id] at h
  rw [eval_comp, eval_sub, eval_X, eval_C, ← h, mul_comm]

/-- Reflecting at a degree bound `d` and translating by `X - C a₀` preserves the degree bound
`d`. -/
theorem natDegree_reflect_comp_X_sub_C_le [Ring R] (a₀ : R) {d : ℕ} {P : R[X]}
    (hP : P.natDegree ≤ d) : ((P.reflect d).comp (X - C a₀)).natDegree ≤ d :=
  natDegree_comp_le.trans <|
    (Nat.mul_le_mul_left _ (natDegree_X_sub_C_le a₀)).trans <| by
      simpa only [mul_one] using natDegree_reflect_le_of_natDegree_le hP

/-- The degree-`d` coefficient of `(Q.reflect d).comp (X - C a₀)` equals `Q.eval 0` whenever
`Q.natDegree ≤ d`. -/
theorem coeff_reflect_comp_X_sub_C [Ring R] (a₀ : R) {d : ℕ} {Q : R[X]}
    (hQ : Q.natDegree ≤ d) : ((Q.reflect d).comp (X - C a₀)).coeff d = Q.eval 0 := by
  rw [sub_eq_add_neg, ← C_neg, ← taylor_apply,
    coeff_taylor_eq_coeff_of_natDegree_le (natDegree_reflect_le_of_natDegree_le hQ),
    coeff_reflect_self, coeff_zero_eq_eval_zero]

/-- The reverse of a split polynomial `f` over a domain is its leading coefficient times the
product of the factors `1 - α * X` over the roots `α` of `f`. -/
theorem Splits.reverse_eq_C_mul_prod_roots {R : Type*} [CommRing R] [IsDomain R] {f : R[X]}
    (hf : f.Splits) :
    f.reverse = C f.leadingCoeff * (f.roots.map fun α => 1 - C α * X).prod := by
  conv_lhs => rw [hf.eq_prod_roots]
  rw [reverse_mul_of_domain, reverse_C,
    reverse_multiset_prod_of_monic (by simp [monic_X_sub_C]), Multiset.map_map]
  exact congrArg _ (congrArg _ (Multiset.map_congr rfl fun α _ => by
    simpa using reverse_X_sub_C_pow α 1))

/-- Over a field, the reverse of a split polynomial splits: each linear factor `X + C a` reverses
to `1 + C a * X`, of degree at most one. -/
theorem Splits.reverse {K : Type*} [Field K] {p : K[X]} (hp : p.Splits) : p.reverse.Splits := by
  rw [hp.reverse_eq_C_mul_prod_roots]
  refine (Splits.C _).mul (.multisetProd fun q hq ↦ ?_)
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hq
  exact .of_natDegree_le_one (natDegree_one_sub_C_mul_X_le a)

/-- Over a field, the reflection of a split polynomial at a bound on its degree splits: it is
the reverse times a power of `X`. -/
theorem Splits.reflect {K : Type*} [Field K] {p : K[X]} (hp : p.Splits) {N : ℕ}
    (hN : p.natDegree ≤ N) : (p.reflect N).Splits := by
  have h := reflect_mul p 1 le_rfl (natDegree_one.trans_le (Nat.zero_le (N - p.natDegree)))
  -- `reverse p` is by definition `reflect p.natDegree p`.
  rw [mul_one, Nat.add_sub_cancel' hN, reflect_one, ← Polynomial.reverse] at h
  rw [h]
  exact hp.reverse.mul (.X_pow _)

/-- When both the polynomial degree and the coefficient index are strictly below half the
reflection bound, the coefficient of the reflection minus the polynomial is the negative of
the original coefficient. -/
theorem coeff_reflect_sub_self_of_two_mul_lt [Ring R] {p : R[X]} {d k : ℕ}
    (hp : 2 * p.natDegree < d) (hk : 2 * k < d) :
    (p.reflect d - p).coeff k = -p.coeff k := by
  have hkd : k ≤ d := by omega
  have hz : p.coeff (d - k) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [coeff_sub, coeff_reflect, revAt_le hkd, hz, zero_sub]

/-- Below half the reflection bound, a polynomial is determined by the difference between
its bounded reciprocal and itself. This is the uniqueness step in reciprocal polynomial
characterizations such as that of Kazhdan–Lusztig polynomials. -/
theorem eq_of_reflect_sub_self_eq [Ring R] {p q : R[X]} {d : ℕ}
    (hp : 2 * p.natDegree < d) (hq : 2 * q.natDegree < d)
    (h : p.reflect d - p = q.reflect d - q) : p = q := by
  refine (ext_iff_natDegree_le (le_max_left _ _) (le_max_right _ _)).2 fun k hk => ?_
  have hk' : 2 * k < d := by omega
  have hc := congrArg (fun f : R[X] => f.coeff k) h
  simpa only [coeff_reflect_sub_self_of_two_mul_lt hp hk',
    coeff_reflect_sub_self_of_two_mul_lt hq hk', neg_inj] using hc

/-- **The functional equation of a split polynomial.** Let `f` split over a field, let `f(0) ≠ 0`
and let the roots of `f` be stable under `α ↦ q / α`. Then `f(0) * reverse f (X) = lc(f) * f(q X)`,
where `lc(f)` is the leading coefficient. -/
theorem Splits.C_coeff_zero_mul_reverse_of_roots_map_div {K : Type*} [Field K] {f : K[X]}
    (hf : f.Splits) {q : K} (h0 : f.coeff 0 ≠ 0) (h : f.roots.map (q / ·) = f.roots) :
    C (f.coeff 0) * f.reverse = C f.leadingCoeff * f.comp (C q * X) := by
  have hfac := hf.eq_C_mul_prod_roots_of_coeff_zero_ne_zero h0
  have hcomp : f.comp (C q * X) =
      C (f.coeff 0) * (f.roots.map fun α => 1 - C α * X).prod := by
    conv_lhs => arg 1; rw [hfac]
    conv_rhs => rw [← h]
    rw [mul_comp, C_comp, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
    refine congrArg _ (congrArg _ (Multiset.map_congr rfl fun α _ => ?_))
    simp only [Function.comp_apply, sub_comp, one_comp, mul_comp, C_comp, X_comp]
    rw [div_eq_inv_mul, C_mul, mul_assoc]
  rw [hf.reverse_eq_C_mul_prod_roots, hcomp]
  ring

/-- **The functional equation from the stability of the roots.** Let `P` be a polynomial over `R`
that splits over a field `K` in which `R` embeds. If `P(0) ≠ 0` and the roots of `P` in `K` are
stable under `α ↦ q / α`, then `P(0) * reverse P (X) = lc(P) * P(q X)`, where `lc(P)` is the leading
coefficient. -/
theorem C_coeff_zero_mul_reverse_of_aroots_map_div {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] [FaithfulSMul R K] {q : R} {P : R[X]} (hs : (P.map (algebraMap R K)).Splits)
    (hP0 : P.coeff 0 ≠ 0) (hP : (P.aroots K).map (algebraMap R K q / ·) = P.aroots K) :
    C (P.coeff 0) * P.reverse = C P.leadingCoeff * P.comp (C q * X) := by
  have hinj := FaithfulSMul.algebraMap_injective R K
  apply map_injective (algebraMap R K) hinj
  have h := hs.C_coeff_zero_mul_reverse_of_roots_map_div (q := algebraMap R K q)
    (by rwa [coeff_map, map_ne_zero_iff _ hinj]) (by simpa only [aroots_def] using hP)
  rw [coeff_map, leadingCoeff_map_of_injective hinj, reverse_map_of_natDegree_eq _
    (natDegree_map_eq_of_injective hinj P)] at h
  simpa only [Polynomial.map_mul, map_C, map_comp, map_X] using h

/-- **The squared functional equation from the stability of the roots.** Let `P` be a polynomial of
degree `n` over `R` that splits over a field `K` in which `R` embeds. If `P(0) ≠ 0` and the roots of
`P` in `K` are stable under `α ↦ q / α`, then `q ^ n * (reverse P (X)) ^ 2 = P(q X) ^ 2`. Unlike
`C_coeff_zero_mul_reverse_of_aroots_map_div`, this form does not contain the end coefficients
of `P`. -/
theorem C_pow_natDegree_mul_reverse_sq_of_aroots_map_div {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] [FaithfulSMul R K] {q : R} {P : R[X]} (hs : (P.map (algebraMap R K)).Splits)
    (hP0 : P.coeff 0 ≠ 0) (hP : (P.aroots K).map (algebraMap R K q / ·) = P.aroots K) :
    C (q ^ P.natDegree) * P.reverse ^ 2 = P.comp (C q * X) ^ 2 := by
  have := (FaithfulSMul.algebraMap_injective R K).isDomain
  have h := C_coeff_zero_mul_reverse_of_aroots_map_div hs hP0 hP
  have hl : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hP0)
  have hcoeff : P.coeff 0 ^ 2 = P.leadingCoeff ^ 2 * q ^ P.natDegree := by
    simpa [coeff_reverse, comp_C_mul_X_coeff, sq, mul_assoc] using
      congrArg (·.coeff P.natDegree) h
  apply mul_left_cancel₀ (C_ne_zero.2 (pow_ne_zero 2 hl))
  rw [← mul_assoc, ← C_mul, ← hcoeff, C_pow, C_pow, ← mul_pow, h, mul_pow]

end Polynomial
