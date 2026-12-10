/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.Ring.Real
public import TauCeti.Data.Finsupp.ExponentVector
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.MvPolynomial.Coeff
import TauCeti.Algebra.MvPolynomial.Division
import TauCeti.Data.Finsupp.AddEqOrEq
import TauCeti.Algebra.Ring.IsFormallyReal
import TauCeti.Algebra.Ring.SumsOfSquares
import TauCeti.Analysis.Convex.Extreme
import TauCeti.LinearAlgebra.AffineSpace.Span

/-!
# The Newton polytope of a multivariate polynomial

An exponent `α : σ →₀ ℕ` of a multivariate polynomial is a point `(α_j)_j` of the real vector
space `σ → ℝ` (`TauCeti.exponentVector`), and the **Newton polytope** of `f` is the convex hull
of the exponents of the monomials of `f` with nonzero coefficient (`MvPolynomial.newtonPolytope`).

The main result is Reznick's theorem on the Newton polytope of a sum of squares
(`MvPolynomial.two_smul_exponentVector_mem_newtonPolytope`): if `f = ∑_{i ∈ s} qᵢ²` over a
formally real coefficient semiring, such as `ℝ`, then twice every exponent of every `qᵢ` lies in
the Newton polytope of `f`, so the Newton polytope of each `qᵢ` lies in half that of `f`
(`MvPolynomial.two_smul_newtonPolytope_subset`). Comparing coordinate sums, twice the total degree
of each `qᵢ` is at most that of `f` (`MvPolynomial.two_mul_totalDegree_le_totalDegree_sum_sq`).

**Ostrowski's theorem** (`MvPolynomial.newtonPolytope_mul`): over a commutative semiring without
zero divisors, the Newton polytope of `f g` is the Minkowski sum of those of `f` and `g`. The
inclusion `⊆` holds over every commutative semiring (`MvPolynomial.newtonPolytope_mul_subset`). At
an extreme point `a + b` of the sum, the coefficient of `f g` is `f_a g_b`
(`MvPolynomial.coeff_mul_of_mem_extremePoints`), which gives the reverse inclusion by the
Krein–Milman theorem. A consequence is the segment criterion
(`MvPolynomial.irreducible_of_newtonPolytope_eq_segment`): over a field, a polynomial whose Newton
polytope is a segment without interior lattice points, and which no variable divides, is
irreducible.

As a consequence, a square monomial factor can be cancelled from a sum of squares
(`MvPolynomial.isSumSq_monomial_sq_mul_iff`): if `(x^α)² g = ∑ₖ qₖ²`, twice every exponent of
every `qₖ` lies in the Newton polytope of `(x^α)² g`, whose points are at least `2α`, so `x^α`
divides every `qₖ` and cancelling `(x^α)²` writes `g` as a sum of squares.

## Main definitions

* `MvPolynomial.newtonPolytope f`: the convex hull of the exponents of `f`.

## Main results

* `MvPolynomial.newtonPolytope_subset_iff`: a convex set contains the Newton polytope of `f`
  exactly when it contains every exponent of `f`.
* `MvPolynomial.newtonPolytope_eq_empty_iff`: the Newton polytope of `f` is empty exactly when
  `f = 0`.
* `MvPolynomial.newtonPolytope_mul_subset`: `New(f g) ⊆ New(f) + New(g)`.
* `MvPolynomial.coeff_mul_of_mem_extremePoints`: the coefficient of `f g` at an extreme point
  `a + b` of `New(f) + New(g)` is `f_a g_b`.
* `MvPolynomial.newtonPolytope_mul`: Ostrowski's theorem `New(f g) = New(f) + New(g)`, without
  zero divisors.
* `MvPolynomial.newtonPolytope_pow`: `New(fⁿ) = n • New(f)` for `f ≠ 0`, without zero divisors.
* `MvPolynomial.vectorSpan_newtonPolytope_mul`: the direction space of `New(f g)` is the sum of
  those of `New(f)` and `New(g)` for `f, g ≠ 0`, without zero divisors.
* `MvPolynomial.irreducible_of_newtonPolytope_eq_segment`: the segment criterion for
  irreducibility over a field.
* `MvPolynomial.coeff_sum_sq_of_mem_extremePoints`: the coefficient of `x^(β + β)` in a sum of
  squares, at an extreme exponent `β`.
* `MvPolynomial.two_smul_exponentVector_mem_newtonPolytope`: twice an exponent of a summand of a
  sum of squares lies in the Newton polytope of the sum.
* `MvPolynomial.two_smul_newtonPolytope_subset`: `New(qₖ) ⊆ ½ New(∑ qᵢ²)`.
* `MvPolynomial.two_mul_totalDegree_le_totalDegree_sum_sq`: twice the total degree of each
  polynomial `qₖ` squared in `∑ᵢ qᵢ²` is at most the total degree of the sum.
* `MvPolynomial.isHomogeneous_of_isHomogeneous_sum_sq`: if `∑ qᵢ²` is a form of degree `2d`, every
  `qₖ` is a form of degree `d`.
* `MvPolynomial.isSumSq_monomial_sq_mul_iff`, `MvPolynomial.isSumSq_X_sq_mul_iff`: over a formally
  real coefficient semiring, `(x^α)² g` and `xᵢ² g` are sums of squares exactly when `g` is.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics
  and its Applications 77, Cambridge University Press, 2000, §1.10, Theorem 18 and Corollary 3,
  p. 89, Corollary 5, p. 90.

* B. Reznick, *Extremal psd forms with few terms*, Duke Math. J. 45 (1978), 363–374.
* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §5b.
-/

public section

open Finset
open scoped Pointwise

namespace MvPolynomial

open TauCeti

variable {σ R : Type*} [CommSemiring R]

/-- The Newton polytope of `f`: the convex hull in `σ → ℝ` of the exponents of the monomials of
`f` with nonzero coefficient. -/
noncomputable def newtonPolytope (f : MvPolynomial σ R) : Set (σ → ℝ) :=
  convexHull ℝ (exponentVector '' (f.support : Set (σ →₀ ℕ)))

theorem newtonPolytope_def (f : MvPolynomial σ R) :
    newtonPolytope f = convexHull ℝ (exponentVector '' (f.support : Set (σ →₀ ℕ))) := by
  rw [newtonPolytope]

theorem convex_newtonPolytope (f : MvPolynomial σ R) : Convex ℝ (newtonPolytope f) := by
  rw [newtonPolytope_def]
  exact convex_convexHull ℝ _

/-- Every exponent of `f` lies in its Newton polytope. -/
theorem exponentVector_mem_newtonPolytope {f : MvPolynomial σ R} {α : σ →₀ ℕ}
    (hα : α ∈ f.support) : exponentVector α ∈ newtonPolytope f := by
  rw [newtonPolytope_def]
  exact subset_convexHull ℝ _ (Set.mem_image_of_mem _ hα)

/-- A convex set contains the Newton polytope of `f` exactly when it contains every exponent of
`f`. -/
theorem newtonPolytope_subset_iff {f : MvPolynomial σ R} {C : Set (σ → ℝ)} (hC : Convex ℝ C) :
    newtonPolytope f ⊆ C ↔ ∀ α ∈ f.support, exponentVector α ∈ C := by
  simp [newtonPolytope_def, hC.convexHull_subset_iff, Set.subset_def]

theorem isCompact_newtonPolytope (f : MvPolynomial σ R) : IsCompact (newtonPolytope f) := by
  rw [newtonPolytope_def]
  exact (f.support.finite_toSet.image _).isCompact_convexHull ℝ

theorem isClosed_newtonPolytope (f : MvPolynomial σ R) : IsClosed (newtonPolytope f) :=
  (isCompact_newtonPolytope f).isClosed

@[simp]
theorem newtonPolytope_zero : newtonPolytope (0 : MvPolynomial σ R) = ∅ := by
  simp [newtonPolytope_def]

@[simp]
theorem newtonPolytope_eq_empty_iff {f : MvPolynomial σ R} : newtonPolytope f = ∅ ↔ f = 0 := by
  simp [newtonPolytope_def]

/-- The Newton polytope of `f` is nonempty exactly when `f ≠ 0`. -/
theorem newtonPolytope_nonempty_iff {f : MvPolynomial σ R} :
    (newtonPolytope f).Nonempty ↔ f ≠ 0 := by
  rw [← Set.ne_empty_iff_nonempty, Ne, newtonPolytope_eq_empty_iff]

/-- The Newton polytope of a monomial `r x^α` with `r ≠ 0` is the single point
`exponentVector α`. -/
theorem newtonPolytope_monomial {α : σ →₀ ℕ} {r : R} (hr : r ≠ 0) :
    newtonPolytope (monomial α r) = {exponentVector α} := by
  classical
  simp [newtonPolytope_def, support_monomial, hr]

/-! ### Products: Ostrowski's theorem -/

/-- The Newton polytope of a product lies in the Minkowski sum of the Newton polytopes, over any
commutative semiring. -/
theorem newtonPolytope_mul_subset (f g : MvPolynomial σ R) :
    newtonPolytope (f * g) ⊆ newtonPolytope f + newtonPolytope g := by
  classical
  refine (newtonPolytope_subset_iff ((convex_newtonPolytope f).add (convex_newtonPolytope g))).2
    fun α hα ↦ ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul f g hα)
  rw [map_add]
  exact Set.add_mem_add (exponentVector_mem_newtonPolytope ha)
    (exponentVector_mem_newtonPolytope hb)

/-- **Coefficients at extreme points** (Schinzel, §1.10, Corollary 3, p. 89): if `a` and `b` are
exponents of `f` and `g` and `a + b` is an extreme point of `New(f) + New(g)`, the coefficient of
`f g` at `a + b` is the product of the coefficients of `f` at `a` and of `g` at `b`. -/
theorem coeff_mul_of_mem_extremePoints {f g : MvPolynomial σ R} {a b : σ →₀ ℕ}
    (ha : a ∈ f.support) (hb : b ∈ g.support)
    (h : exponentVector (a + b) ∈ (newtonPolytope f + newtonPolytope g).extremePoints ℝ) :
    (f * g).coeff (a + b) = f.coeff a * g.coeff b := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (a, b)]
  · rintro ⟨c, d⟩ hcd hne
    by_contra hne0
    -- `c` and `d` are exponents of `f` and `g` with `c + d = a + b`, so `(c, d) = (a, b)`.
    have hc : c ∈ f.support := mem_support_iff.2 (left_ne_zero_of_mul hne0)
    have hd : d ∈ g.support := mem_support_iff.2 (right_ne_zero_of_mul hne0)
    have he : exponentVector c + exponentVector d = exponentVector a + exponentVector b := by
      rw [← map_add, ← map_add, Finset.mem_antidiagonal.1 hcd]
    rw [map_add] at h
    obtain ⟨h₁, h₂⟩ := eq_and_eq_of_add_eq_of_mem_extremePoints_add
      (exponentVector_mem_newtonPolytope ha) (exponentVector_mem_newtonPolytope hb)
      (exponentVector_mem_newtonPolytope hc) (exponentVector_mem_newtonPolytope hd) h he
    exact hne (Prod.ext (exponentVector_injective h₁) (exponentVector_injective h₂))
  · intro h
    simp at h

/-- **Ostrowski's theorem** (Schinzel, §1.10, Theorem 18, p. 89, for Laurent polynomials over a
field): over a commutative semiring without zero divisors, the Newton polytope of a product is the
Minkowski sum of the Newton polytopes. -/
theorem newtonPolytope_mul [NoZeroDivisors R] (f g : MvPolynomial σ R) :
    newtonPolytope (f * g) = newtonPolytope f + newtonPolytope g := by
  refine (newtonPolytope_mul_subset f g).antisymm ?_
  -- By the Krein–Milman theorem it suffices that every extreme point of `C(f) + C(g)` lies in the
  -- closed convex set `C(f g)`.
  rw [← closure_convexHull_extremePoints
    ((isCompact_newtonPolytope f).add (isCompact_newtonPolytope g))
    ((convex_newtonPolytope f).add (convex_newtonPolytope g))]
  refine closure_minimal (convexHull_min (fun v hv ↦ ?_) (convex_newtonPolytope _))
    (isClosed_newtonPolytope _)
  -- An extreme point is `a + b` for exponents `a` of `f` and `b` of `g`, and the coefficient of
  -- `f g` there is `f_a g_b ≠ 0`.
  have hv' := hv
  rw [newtonPolytope_def f, newtonPolytope_def g] at hv'
  obtain ⟨⟨_, _⟩, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, rfl⟩, -⟩ :=
    existsUnique_add_of_mem_extremePoints hv'
  rw [← map_add] at hv ⊢
  refine exponentVector_mem_newtonPolytope (mem_support_iff.2 ?_)
  rw [coeff_mul_of_mem_extremePoints ha hb hv]
  exact mul_ne_zero (mem_support_iff.1 ha) (mem_support_iff.1 hb)

/-- The Newton polytope of `1` over a nontrivial semiring is the origin. -/
@[simp]
theorem newtonPolytope_one [Nontrivial R] : newtonPolytope (1 : MvPolynomial σ R) = {0} := by
  rw [← C_1, C_apply, newtonPolytope_monomial one_ne_zero, map_zero]

/-- The Newton polytope of a power of a nonzero polynomial is the dilate of its Newton polytope,
over a commutative semiring without zero divisors. -/
theorem newtonPolytope_pow [NoZeroDivisors R] {f : MvPolynomial σ R} (hf : f ≠ 0) (n : ℕ) :
    newtonPolytope (f ^ n) = (n : ℝ) • newtonPolytope f := by
  induction n with
  | zero =>
    obtain ⟨α, hα⟩ := exists_coeff_ne_zero hf
    have : Nontrivial R := nontrivial_of_ne _ _ hα
    rw [pow_zero, Nat.cast_zero, Set.zero_smul_set (newtonPolytope_nonempty_iff.2 hf),
      newtonPolytope_one, Set.singleton_zero]
  | succ n ih =>
    rw [pow_succ, newtonPolytope_mul, ih, Nat.cast_succ,
      (convex_newtonPolytope f).add_smul n.cast_nonneg zero_le_one, one_smul]

/-- **The direction space of a product** (Schinzel, §1.10, Corollary 5, p. 90): over a commutative
semiring without zero divisors, the direction space of the Newton polytope of a product of
nonzero polynomials is the sum of the direction spaces of the Newton polytopes of the factors. -/
theorem vectorSpan_newtonPolytope_mul [NoZeroDivisors R] {f g : MvPolynomial σ R} (hf : f ≠ 0)
    (hg : g ≠ 0) :
    vectorSpan ℝ (newtonPolytope (f * g)) =
      vectorSpan ℝ (newtonPolytope f) ⊔ vectorSpan ℝ (newtonPolytope g) := by
  rw [newtonPolytope_mul,
    vectorSpan_add (newtonPolytope_nonempty_iff.2 hf) (newtonPolytope_nonempty_iff.2 hg)]

/-- **The segment criterion** (a corollary of Ostrowski's theorem: Schinzel, §1.10, Theorem 18,
p. 89): over a field, a polynomial whose Newton polytope is a segment between the distinct exponent
vectors of `a` and `b`, with no lattice points other than its endpoints, and which no variable
divides, is irreducible. For example `x² + y³` is irreducible. The lattice condition fails for
`x² - y² = (x - y)(x + y)`, and the divisibility condition for `xy + x = x(y + 1)`. -/
theorem irreducible_of_newtonPolytope_eq_segment {K : Type*} [Field K] {f : MvPolynomial σ K}
    {a b : σ →₀ ℕ} (hab : a ≠ b)
    (hf : newtonPolytope f = segment ℝ (exponentVector a) (exponentVector b))
    (hlat : ∀ d : σ →₀ ℕ,
      exponentVector d ∈ segment ℝ (exponentVector a) (exponentVector b) → d = a ∨ d = b)
    (hX : ∀ i, ¬ X i ∣ f) : Irreducible f := by
  have hf0 : f ≠ 0 :=
    newtonPolytope_nonempty_iff.1 (by rw [hf]; exact ⟨_, left_mem_segment ℝ _ _⟩)
  refine ⟨fun hu ↦ ?_, fun g h hgh ↦ ?_⟩
  · -- If `f u = 1`, then `New(f) + New(u) = {0}`, which forces `a = b`.
    obtain ⟨u, hu⟩ := hu.exists_right_inv
    obtain ⟨q, hq⟩ := newtonPolytope_nonempty_iff.2 (right_ne_zero_of_mul_eq_one hu)
    have hpt (x : σ → ℝ) (hx : x ∈ newtonPolytope f) : x + q = 0 := by
      simpa [← newtonPolytope_mul, hu] using Set.add_mem_add hx hq
    exact hab (exponentVector_injective (add_right_cancel
      ((hpt _ (by rw [hf]; exact left_mem_segment ℝ _ _)).trans
        (hpt _ (by rw [hf]; exact right_mem_segment ℝ _ _)).symm)))
  · -- Every sum of an exponent of `g` and an exponent of `h` is `a` or `b`, so one factor has
    -- only one exponent.
    subst hgh
    have hsum : ∀ d ∈ (g.support : Set (σ →₀ ℕ)), ∀ e ∈ (h.support : Set (σ →₀ ℕ)),
        d + e = a ∨ d + e = b := fun d hd e he ↦ hlat _ (by
      rw [← hf, newtonPolytope_mul, map_add]
      exact Set.add_mem_add (exponentVector_mem_newtonPolytope hd)
        (exponentVector_mem_newtonPolytope he))
    rcases Finsupp.subsingleton_or_subsingleton_of_forall_add_eq_or_eq hsum with hs | hs
    · exact Or.inl (isUnit_of_subsingleton_support (left_ne_zero_of_mul hf0) hs
        fun i hi ↦ hX i (dvd_mul_of_dvd_left hi h))
    · exact Or.inr (isUnit_of_subsingleton_support (right_ne_zero_of_mul hf0) hs
        fun i hi ↦ hX i (dvd_mul_of_dvd_right hi g))

/-- Let the set `T` contain the exponents of all the polynomials `q i`, `i ∈ s`. If the exponent
`β` is an extreme point of `T`, the monomial `x^(β + β)` arises in `∑ i ∈ s, q i ^ 2` only as the
square of the monomials `x^β`: its coefficient is `∑ i ∈ s, (q i).coeff β ^ 2`. -/
theorem coeff_sum_sq_of_mem_extremePoints {ι : Type*} (s : Finset ι) (q : ι → MvPolynomial σ R)
    {T : Set (σ → ℝ)} (hT : ∀ i ∈ s, ∀ γ ∈ (q i).support, exponentVector γ ∈ T) {β : σ →₀ ℕ}
    (hβ : exponentVector β ∈ T.extremePoints ℝ) :
    (∑ i ∈ s, q i ^ 2).coeff (β + β) = ∑ i ∈ s, (q i).coeff β ^ 2 := by
  refine coeff_sum_sq_of_forall_add_eq s q fun i hi a ha b hb he ↦ ?_
  -- A pair of exponents in `T` adding up to `β + β` has `β` as its midpoint, so it is `(β, β)`.
  have hmid : exponentVector β ∈ openSegment ℝ (exponentVector a) (exponentVector b) := by
    convert midpoint_mem_openSegment (𝕜 := ℝ) (exponentVector a) (exponentVector b)
    rw [midpoint_eq_smul_add, ← map_add, he, map_add]
    simp [← two_smul ℝ]
  obtain ⟨ha', hb'⟩ := (mem_extremePoints.1 hβ).2 _ (hT i hi a ha) _ (hT i hi b hb) hmid
  exact ⟨exponentVector_injective ha', exponentVector_injective hb'⟩

/-- **Reznick's theorem on Newton polytopes.** Over a formally real coefficient semiring, such as
`ℝ`, if `f = ∑_{i ∈ s} qᵢ²` then twice every exponent of every `qₖ`, `k ∈ s`, lies in the Newton
polytope of `f` (Reznick 1978, as quoted in Reznick 2000, §5b, there for forms). -/
theorem two_smul_exponentVector_mem_newtonPolytope [IsFormallyReal R] {ι : Type*} (s : Finset ι)
    (q : ι → MvPolynomial σ R) {k : ι} (hk : k ∈ s) {α : σ →₀ ℕ} (hα : α ∈ (q k).support) :
    (2 : ℝ) • exponentVector α ∈ newtonPolytope (∑ i ∈ s, q i ^ 2) := by
  classical
  -- `N` is the convex hull of the exponents of all the `q i`.
  set A : Set (σ → ℝ) := exponentVector '' ↑(s.biUnion fun i ↦ (q i).support)
  have hA : A.Finite := (finite_toSet _).image _
  set N := convexHull ℝ A
  have hAN : ∀ i ∈ s, ∀ γ ∈ (q i).support, exponentVector γ ∈ N := fun i hi γ hγ ↦
    subset_convexHull ℝ A (Set.mem_image_of_mem _ (mem_biUnion.2 ⟨i, hi, hγ⟩))
  have hEA : N.extremePoints ℝ ⊆ A := extremePoints_convexHull_subset
  -- By the Krein–Milman theorem, `N` is the convex hull of its extreme points.
  have hNE : convexHull ℝ (N.extremePoints ℝ) = N := by
    rw [← ((hA.subset hEA).isClosed_convexHull ℝ).closure_eq]
    exact closure_convexHull_extremePoints (hA.isCompact_convexHull ℝ) (convex_convexHull ℝ A)
  -- Twice each extreme point of `N` is an exponent of `f`: its coefficient is a nonzero sum of
  -- squares.
  have hE : (2 : ℝ) • N.extremePoints ℝ ⊆ newtonPolytope (∑ i ∈ s, q i ^ 2) := by
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨β, hβ, rfl⟩ := hEA he
    obtain ⟨j, hj, hβj⟩ := mem_biUnion.1 hβ
    beta_reduce
    rw [two_smul, ← map_add]
    refine exponentVector_mem_newtonPolytope (mem_support_iff.2 ?_)
    rw [coeff_sum_sq_of_mem_extremePoints s q hAN he, ← add_sum_erase s _ hj, sq]
    exact fun h ↦ mem_support_iff.1 hβj (IsFormallyReal.eq_zero_of_mul_self_eq_zero
      (IsFormallyReal.eq_zero_of_add_right (.mul_self _) (.sum_sq _ _) h))
  have hαN : exponentVector α ∈ N := hAN k hk α hα
  rw [← hNE] at hαN
  refine convexHull_min hE (convex_newtonPolytope _) ?_
  rw [convexHull_smul]
  exact Set.smul_mem_smul_set hαN

/-- **Reznick's theorem on Newton polytopes**, as an inclusion of polytopes: over a formally real
coefficient semiring, the Newton polytope of each summand `qₖ` of `f = ∑_{i ∈ s} qᵢ²` lies in half
the Newton polytope of `f`. -/
theorem two_smul_newtonPolytope_subset [IsFormallyReal R] {ι : Type*} (s : Finset ι)
    (q : ι → MvPolynomial σ R) {k : ι} (hk : k ∈ s) :
    (2 : ℝ) • newtonPolytope (q k) ⊆ newtonPolytope (∑ i ∈ s, q i ^ 2) := by
  have h : newtonPolytope (q k) ⊆ (fun x ↦ (2 : ℝ) • x) ⁻¹' newtonPolytope (∑ i ∈ s, q i ^ 2) :=
    (newtonPolytope_subset_iff ((convex_newtonPolytope _).smul_preimage 2)).2 fun α hα ↦
      Set.mem_preimage.2 (two_smul_exponentVector_mem_newtonPolytope s q hk hα)
  exact Set.smul_set_subset_iff.2 fun x hx ↦ Set.mem_preimage.1 (h hx)

/-- Over a formally real coefficient semiring, such as `ℝ`, twice the total degree of each
polynomial `qₖ` squared in `∑_{i ∈ s} qᵢ²` is at most the total degree of the sum. The variables
need not be finite. -/
theorem two_mul_totalDegree_le_totalDegree_sum_sq [IsFormallyReal R] {ι : Type*} (s : Finset ι)
    (q : ι → MvPolynomial σ R) {k : ι} (hk : k ∈ s) :
    2 * (q k).totalDegree ≤ (∑ i ∈ s, q i ^ 2).totalDegree := by
  classical
  set f := ∑ i ∈ s, q i ^ 2
  -- It suffices to bound twice the degree of every exponent of `q k`.
  suffices h : ∀ α ∈ (q k).support, 2 * ∑ j ∈ α.support, α j ≤ f.totalDegree by
    have hk : (q k).totalDegree ≤ f.totalDegree / 2 := by
      rw [totalDegree]
      refine Finset.sup_le fun α hα ↦ (Nat.le_div_iff_mul_le two_pos).2 ?_
      rw [Finsupp.sum, mul_comm]
      exact h α hα
    have := Nat.mul_div_le f.totalDegree 2
    omega
  intro α hα
  -- The linear functional `L` sums the coordinates in `α.support`; it is at most
  -- `f.totalDegree` on the Newton polytope of `f`, which contains `2 • exponentVector α`.
  let L : (σ → ℝ) →ₗ[ℝ] ℝ := ∑ j ∈ α.support, LinearMap.proj j
  have hL (x : σ → ℝ) : L x = ∑ j ∈ α.support, x j := by
    simp only [L, LinearMap.sum_apply, LinearMap.proj_apply]
  have hN : newtonPolytope f ⊆ {x | L x ≤ (f.totalDegree : ℝ)} := by
    refine (newtonPolytope_subset_iff (convex_halfSpace_le L.isLinear _)).2 fun β hβ ↦ ?_
    have hle : ∑ j ∈ α.support, β j ≤ f.totalDegree :=
      (sum_le_sum_of_ne_zero fun j _ hj ↦ Finsupp.mem_support_iff.2 hj).trans
        (le_totalDegree hβ)
    rw [Set.mem_ofPred_eq, hL]
    simp only [exponentVector_apply]
    exact_mod_cast hle
  have h2 : L ((2 : ℝ) • exponentVector α) ≤ f.totalDegree :=
    hN (two_smul_exponentVector_mem_newtonPolytope s q hk hα)
  rw [hL] at h2
  simp only [Pi.smul_apply, exponentVector_apply, smul_eq_mul, ← Finset.mul_sum] at h2
  exact_mod_cast h2

/-- Over a formally real coefficient semiring, such as `ℝ`, if `∑_{i ∈ s} qᵢ²` is a form of degree
`2d`, then every summand `qₖ`, `k ∈ s`, is a form of degree `d`: twice each exponent of `qₖ` lies
in the Newton polytope of the sum, and so in the hyperplane of the exponent vectors of degree
`2d`. -/
theorem isHomogeneous_of_isHomogeneous_sum_sq [IsFormallyReal R] {ι : Type*} (s : Finset ι)
    (q : ι → MvPolynomial σ R) {d : ℕ} (h : (∑ i ∈ s, q i ^ 2).IsHomogeneous (2 * d)) {k : ι}
    (hk : k ∈ s) : (q k).IsHomogeneous d := by
  classical
  -- `t` contains the variables of `∑ qᵢ²`, and `C` is the set of vectors supported in `t` with
  -- coordinate sum `2d`, a convex set containing every exponent of `∑ qᵢ²`.
  set t := (∑ i ∈ s, q i ^ 2).support.biUnion Finsupp.support
  set C : Set (σ → ℝ) := {v | (∀ j ∉ t, v j = 0) ∧ ∑ j ∈ t, v j = 2 * d}
  have hC : Convex ℝ C := by
    rintro v ⟨hv₀, hv⟩ w ⟨hw₀, hw⟩ a b - - hab
    refine ⟨fun j hj ↦ by simp [hv₀ j hj, hw₀ j hj], ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hv, hw]
    linear_combination (2 * d : ℝ) * hab
  -- A vector supported in `t` has the coordinate sum over `t` of its own support.
  have hdeg {β : σ →₀ ℕ} (hβ : β.support ⊆ t) : (β.degree : ℝ) = ∑ j ∈ t, (β j : ℝ) := by
    rw [Finsupp.degree_apply, Nat.cast_sum]
    exact sum_subset hβ fun j _ hj ↦ by simp [Finsupp.notMem_support_iff.1 hj]
  have hN : newtonPolytope (∑ i ∈ s, q i ^ 2) ⊆ C := by
    refine (newtonPolytope_subset_iff hC).2 fun β hβ ↦ ⟨fun j hj ↦ ?_, ?_⟩
    · by_contra hβj
      exact hj (mem_biUnion.2 ⟨β, hβ, Finsupp.mem_support_iff.2 (by simpa using hβj)⟩)
    · have hβd : β.degree = 2 * d := by
        simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using h (mem_support_iff.1 hβ)
      simp only [exponentVector_apply]
      rw [← hdeg fun j hj ↦ mem_biUnion.2 ⟨β, hβ, hj⟩, hβd]
      push_cast
      ring
  intro α hα
  obtain ⟨h₀, h₁⟩ := hN (two_smul_exponentVector_mem_newtonPolytope s q hk (mem_support_iff.2 hα))
  simp only [Pi.smul_apply, exponentVector_apply, smul_eq_mul] at h₀ h₁
  have hα' : α.support ⊆ t := fun j hj ↦ by
    by_contra hjt
    simpa [Finsupp.mem_support_iff.1 hj] using h₀ j hjt
  rw [← mul_sum, ← hdeg hα'] at h₁
  have hαd : α.degree = d := by exact_mod_cast (by linarith : (α.degree : ℝ) = d)
  simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hαd

/-- Over a formally real coefficient semiring, such as `ℝ`, `(x^α)² g` is a sum of squares exactly
when `g` is. -/
@[simp]
theorem isSumSq_monomial_sq_mul_iff [IsFormallyReal R] {α : σ →₀ ℕ} {g : MvPolynomial σ R} :
    IsSumSq (monomial α (1 : R) ^ 2 * g) ↔ IsSumSq g := by
  classical
  refine ⟨fun h ↦ ?_, fun hg ↦ (IsSquare.sq _).isSumSq.mul hg⟩
  obtain ⟨m, q, hq⟩ := isSumSq_iff_exists_eq_sum_sq.1 h
  -- The exponents of `(x^α)² g` are at least `2α`, and so is every point of its Newton polytope.
  have hN : newtonPolytope (monomial α (1 : R) ^ 2 * g) ⊆ Set.Ici ((2 : ℝ) • exponentVector α) := by
    have hdvd : monomial (α + α) (1 : R) ∣ monomial α 1 ^ 2 * g :=
      Dvd.intro g (by rw [sq, monomial_mul_monomial, mul_one])
    refine (newtonPolytope_subset_iff (convex_Ici _)).2 fun β hβ ↦ Set.mem_Ici.2 fun j ↦ ?_
    have hj : α j + α j ≤ β j := monomial_one_dvd_iff.1 hdvd β hβ j
    simp only [Pi.smul_apply, exponentVector_apply, smul_eq_mul]
    exact_mod_cast (by omega : 2 * α j ≤ β j)
  -- By Reznick's theorem, every exponent of every `q k` is at least `α`, so `x^α` divides `q k`.
  have hdvd (k : Fin m) : monomial α (1 : R) ∣ q k := by
    refine monomial_one_dvd_iff.2 fun β hβ j ↦ ?_
    have h2 := Set.mem_Ici.1
      (hN (hq ▸ two_smul_exponentVector_mem_newtonPolytope univ q (mem_univ k) hβ)) j
    simp only [Pi.smul_apply, exponentVector_apply, smul_eq_mul] at h2
    exact_mod_cast (by linarith : (α j : ℝ) ≤ β j)
  choose r hr using hdvd
  have hreg : IsLeftRegular (monomial α (1 : R) ^ 2) := isRegular_one.monomial.left.pow 2
  have hg : monomial α (1 : R) ^ 2 * g = monomial α 1 ^ 2 * ∑ k, r k ^ 2 := by
    rw [hq, mul_sum]
    exact sum_congr rfl fun k _ ↦ by rw [hr k]; ring
  rw [hreg hg]
  exact IsSumSq.sum_sq _ _

/-- Over a formally real coefficient semiring, such as `ℝ`, `xᵢ² g` is a sum of squares exactly
when `g` is. -/
@[simp]
theorem isSumSq_X_sq_mul_iff [IsFormallyReal R] {i : σ} {g : MvPolynomial σ R} :
    IsSumSq (X i ^ 2 * g) ↔ IsSumSq g := by
  rw [X, isSumSq_monomial_sq_mul_iff]

end MvPolynomial
