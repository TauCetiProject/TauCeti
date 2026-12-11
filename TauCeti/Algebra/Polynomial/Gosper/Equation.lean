/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Taylor

/-!
# Gosper's equation

Gosper's algorithm decides whether a hypergeometric term `t` has a hypergeometric antidifference.
Writing the shift quotient of `t` in a Gosper form `(a / b) · c(X + 1) / c`, the question becomes
whether *Gosper's equation*

`a(X) x(X + 1) - b(X - 1) x(X) = c(X)`

has a polynomial solution `x` (Petkovšek–Wilf–Zeilberger, (5.2.6)). This file studies the
equation on its own, as a linear equation in polynomials.

* `Polynomial.gosperOp a b` is the linear operator `x ↦ a · x(X + 1) - b(X - 1) · x` over a
  commutative ring, built from Mathlib's `Polynomial.taylor 1`, and `Polynomial.gosperOp_apply`
  is its defining equation.
* `Polynomial.natDegree_eq_zero_of_gosper_eq`: over a field of characteristic `0`, if `a` and
  every shift `b(X + h)`, `h ∈ ℕ`, are coprime, a rational solution `x = f / g` in lowest terms
  (stated with denominators cleared) has constant denominator `g`
  (Petkovšek–Wilf–Zeilberger, Theorem 5.2.1).
* `Polynomial.natDegree_add_max_of_gosperOp_eq` and `Polynomial.natDegree_cases_of_gosperOp_eq`
  read the degree of a nonzero solution off the leading and subleading coefficients
  (Petkovšek–Wilf–Zeilberger, Section 5.4, Cases 1 and 2). If the leading terms of `a` and
  `b(X - 1)` do not cancel, then `deg x + max (deg a, deg b) = deg c`. Otherwise, with
  `λ = lc a = lc b`, `A = nextCoeff a` and `B = nextCoeff (b(X - 1))`, either
  `deg x + deg a = deg c + 1` or `deg x · λ = B - A`.
* `Polynomial.gosperDegreeBound a b c` is `max (deg c + 1) d₀`, where `d₀` is the least natural
  number with `d₀ · lc a = B - A` if there is one and `0` otherwise
  (`Polynomial.gosperDegreeBound_eq_max`, `Polynomial.gosperDegreeBound_eq_natDegree_add_one`).
  Over a domain of characteristic `0` and for `a ≠ 0`, every solution has degree at most this
  bound (`Polynomial.natDegree_le_gosperDegreeBound`), so the existence of a polynomial solution
  is a finite linear system.
* `Polynomial.finrank_ker_gosperOp_le_one`: for `a ≠ 0` over a field of characteristic `0`, the
  homogeneous equation has a solution space of dimension at most `1`, since all its nonzero
  solutions have the degree `d₀`
  (`Polynomial.natDegree_mul_leadingCoeff_of_gosperOp_eq_zero`).

The decision theorem of Gosper's algorithm combines the degree bound with Gosper's theorem, which
also needs hypergeometric terms and Gosper forms.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996: (5.2.6) and Theorem 5.2.1,
  p. 78; Section 5.4, pp. 86–88.
-/

public section

noncomputable section

open Module

namespace Polynomial

section CommRing

variable {R : Type*} [CommRing R]

/-- Gosper's operator `x ↦ a · x(X + 1) - b(X - 1) · x`, whose equation `gosperOp a b x = c` is
Gosper's equation (Petkovšek–Wilf–Zeilberger, (5.2.6)). -/
def gosperOp (a b : R[X]) : R[X] →ₗ[R] R[X] :=
  LinearMap.mulLeft R a ∘ₗ taylor 1 - LinearMap.mulLeft R (b.comp (X - 1))

/-- The defining equation of Gosper's operator. -/
@[simp]
theorem gosperOp_apply (a b x : R[X]) :
    gosperOp a b x = a * x.comp (X + 1) - b.comp (X - 1) * x := by
  simp [gosperOp, taylor_apply]

/-- The shift `b(X - 1)` is the Taylor expansion of `b` at `-1`. -/
private theorem comp_X_sub_one (b : R[X]) : b.comp (X - 1) = taylor (-1) b := by
  simp [taylor_apply, sub_eq_add_neg]

/-- `gosperOp` in terms of Taylor expansions. -/
private theorem gosperOp_eq_taylor (a b x : R[X]) :
    gosperOp a b x = a * taylor 1 x - taylor (-1) b * x := by
  simp [comp_X_sub_one, taylor_apply]

variable [NoZeroDivisors R]

/-- If the leading terms of `a` and `b(X - 1)` do not cancel, that is, `deg a ≠ deg b` or
`lc a ≠ lc b`, a nonzero solution `x` of Gosper's equation `gosperOp a b x = c` has
`deg x + max (deg a, deg b) = deg c`, and `c ≠ 0` (Petkovšek–Wilf–Zeilberger, Section 5.4,
Case 1). -/
theorem natDegree_add_max_of_gosperOp_eq {a b c x : R[X]} (hx₀ : x ≠ 0)
    (hab : a.natDegree ≠ b.natDegree ∨ a.leadingCoeff ≠ b.leadingCoeff)
    (hx : gosperOp a b x = c) :
    x.natDegree + max a.natDegree b.natDegree = c.natDegree ∧ c ≠ 0 := by
  subst hx
  rw [gosperOp_eq_taylor]
  set M := max a.natDegree b.natDegree
  -- The coefficient of `X ^ M` does not cancel between `a` and `b(X - 1)`.
  have hM : a.coeff M - (taylor (-1) b).coeff M ≠ 0 := by
    have hlb : (taylor (-1) b).coeff b.natDegree = b.leadingCoeff := by
      rw [← natDegree_taylor b (-1), ← leadingCoeff, leadingCoeff_taylor]
    rcases lt_trichotomy a.natDegree b.natDegree with h | h | h
    · rw [show M = b.natDegree from max_eq_right h.le, coeff_eq_zero_of_natDegree_lt h, hlb,
        zero_sub, neg_ne_zero, leadingCoeff_ne_zero]
      rintro rfl
      simp at h
    · rw [show M = b.natDegree from max_eq_right h.le, hlb, ← h, ← leadingCoeff]
      exact sub_ne_zero.2 (hab.resolve_left (by simpa using h))
    · rw [show M = a.natDegree from max_eq_left h.le, ← leadingCoeff,
        coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor]), sub_zero, leadingCoeff_ne_zero]
      rintro rfl
      simp at h
  have hcoeff : (a * taylor 1 x - taylor (-1) b * x).coeff (M + x.natDegree) =
      (a.coeff M - (taylor (-1) b).coeff M) * x.leadingCoeff := by
    rw [coeff_sub, coeff_mul_add_eq_of_natDegree_le (le_max_left _ _)
      (natDegree_taylor x 1).le, coeff_mul_add_eq_of_natDegree_le
      ((natDegree_taylor b (-1)).trans_le (le_max_right _ _)) le_rfl, ← natDegree_taylor x 1,
      ← leadingCoeff, leadingCoeff_taylor, natDegree_taylor, ← leadingCoeff, sub_mul]
  have hne : (a * taylor 1 x - taylor (-1) b * x).coeff (M + x.natDegree) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero hM (leadingCoeff_ne_zero.2 hx₀)
  have hle : (a * taylor 1 x - taylor (-1) b * x).natDegree ≤ M + x.natDegree :=
    (natDegree_sub_le _ _).trans <| max_le
      (natDegree_mul_le.trans (add_le_add (le_max_left _ _) (natDegree_taylor x 1).le))
      (natDegree_mul_le.trans
        (add_le_add ((natDegree_taylor b (-1)).trans_le (le_max_right _ _)) le_rfl))
  refine ⟨?_, fun h ↦ hne (by rw [h, coeff_zero])⟩
  have := le_natDegree_of_ne_zero hne
  omega

/-- If the leading terms of `a` and `b(X - 1)` cancel, that is, `deg a = deg b` and
`lc a = lc b`, a nonzero solution `x` of Gosper's equation `gosperOp a b x = c` has either
`deg x + deg a = deg c + 1` and `c ≠ 0`, or `deg x · lc a = B - A`, where `A = nextCoeff a` and
`B = nextCoeff (b(X - 1))` (Petkovšek–Wilf–Zeilberger, Section 5.4, Case 2). -/
theorem natDegree_cases_of_gosperOp_eq {a b c x : R[X]} (hx₀ : x ≠ 0)
    (hdeg : a.natDegree = b.natDegree) (hlc : a.leadingCoeff = b.leadingCoeff)
    (hx : gosperOp a b x = c) :
    (x.natDegree + a.natDegree = c.natDegree + 1 ∧ c ≠ 0) ∨
      (x.natDegree : R) * a.leadingCoeff = (b.comp (X - 1)).nextCoeff - a.nextCoeff := by
  subst hx
  rcases eq_or_ne a 0 with rfl | ha
  · obtain rfl : b = 0 := leadingCoeff_eq_zero.1 (by simpa using hlc.symm)
    simp
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (leadingCoeff_eq_zero.1 (by simpa using hlc))
  rw [gosperOp_eq_taylor, comp_X_sub_one]
  set P := a * taylor 1 x
  set Q := taylor (-1) b * x
  set N := x.natDegree + a.natDegree
  have hP : P.natDegree = N := by
    rw [natDegree_mul ha ((taylor_injective 1).ne_iff' (map_zero _) |>.2 hx₀), natDegree_taylor,
      add_comm]
  have hQ : Q.natDegree = N := by
    rw [natDegree_mul ((taylor_injective (-1)).ne_iff' (map_zero _) |>.2 hb) hx₀,
      natDegree_taylor, ← hdeg, add_comm]
  have hlcPQ : P.leadingCoeff = Q.leadingCoeff := by
    simp only [P, Q, leadingCoeff_mul, leadingCoeff_taylor, hlc]
  -- The subleading coefficients differ by `lc x · (deg x · λ + A - B)`.
  have hnext : P.nextCoeff - Q.nextCoeff = x.leadingCoeff *
      ((x.natDegree : R) * a.leadingCoeff - ((taylor (-1) b).nextCoeff - a.nextCoeff)) := by
    simp only [P, Q, nextCoeff_mul, nextCoeff_taylor, leadingCoeff_taylor, hlc]
    ring
  by_cases hd : (x.natDegree : R) * a.leadingCoeff = (taylor (-1) b).nextCoeff - a.nextCoeff
  · exact Or.inr hd
  left
  have hN : 0 < N := by
    by_contra h0
    have hx0 : x.natDegree = 0 := by omega
    have ha0 : a.natDegree = 0 := by omega
    apply hd
    simp [nextCoeff, hx0, ha0, natDegree_taylor, ← hdeg]
  have hPn : P.nextCoeff = P.coeff (N - 1) := by rw [nextCoeff_of_natDegree_pos (hP ▸ hN), hP]
  have hQn : Q.nextCoeff = Q.coeff (N - 1) := by rw [nextCoeff_of_natDegree_pos (hQ ▸ hN), hQ]
  have hne : (P - Q).coeff (N - 1) ≠ 0 := by
    rw [coeff_sub, ← hPn, ← hQn, hnext]
    exact mul_ne_zero (leadingCoeff_ne_zero.2 hx₀) (sub_ne_zero.2 hd)
  have hc : P - Q ≠ 0 := fun h ↦ hne (by rw [h, coeff_zero])
  have hle : (P - Q).natDegree ≤ N := (natDegree_sub_le _ _).trans (max_le hP.le hQ.le)
  have hlt : (P - Q).natDegree ≠ N := by
    intro h
    apply hc
    rw [← leadingCoeff_eq_zero, leadingCoeff, h, coeff_sub, ← hP, ← leadingCoeff, hlcPQ,
      leadingCoeff, hQ, hP, sub_self]
  have := le_natDegree_of_ne_zero hne
  exact ⟨by omega, hc⟩

/-- A nonzero solution `x` of the homogeneous Gosper equation `gosperOp a b x = 0` has
`deg x · lc a = B - A`, where `A = nextCoeff a` and `B = nextCoeff (b(X - 1))`. -/
theorem natDegree_mul_leadingCoeff_of_gosperOp_eq_zero {a b x : R[X]} (hx₀ : x ≠ 0)
    (hx : gosperOp a b x = 0) :
    (x.natDegree : R) * a.leadingCoeff = (b.comp (X - 1)).nextCoeff - a.nextCoeff := by
  by_cases hab : a.natDegree ≠ b.natDegree ∨ a.leadingCoeff ≠ b.leadingCoeff
  · exact absurd rfl (natDegree_add_max_of_gosperOp_eq hx₀ hab hx).2
  push Not at hab
  exact (natDegree_cases_of_gosperOp_eq hx₀ hab.1 hab.2 hx).resolve_left fun h ↦ h.2 rfl

end CommRing

section DegreeBound

variable {R : Type*} [CommRing R]

open Classical in
/-- The degree bound `max (deg c + 1) d₀` for the solutions of Gosper's equation
`gosperOp a b x = c`, where `d₀` is the least natural number with `d₀ · lc a = B - A`,
`A = nextCoeff a` and `B = nextCoeff (b(X - 1))`, if there is one, and `0` otherwise. It coarsens
the candidate degrees of Gosper's algorithm (Petkovšek–Wilf–Zeilberger, Step 3.1, p. 88). -/
def gosperDegreeBound (a b c : R[X]) : ℕ :=
  max (c.natDegree + 1)
    (if h : ∃ d : ℕ, (d : R) * a.leadingCoeff = (b.comp (X - 1)).nextCoeff - a.nextCoeff
      then Nat.find h else 0)

/-- If no natural number `d` has `d · lc a = B - A`, the degree bound is `deg c + 1`. -/
theorem gosperDegreeBound_eq_natDegree_add_one {a b : R[X]}
    (h : ∀ d : ℕ, (d : R) * a.leadingCoeff ≠ (b.comp (X - 1)).nextCoeff - a.nextCoeff)
    (c : R[X]) : gosperDegreeBound a b c = c.natDegree + 1 := by
  rw [gosperDegreeBound]
  split_ifs with h'
  · obtain ⟨d, hd⟩ := h'
    exact absurd hd (h d)
  · exact max_eq_left (Nat.zero_le _)

/-- In characteristic `0`, for `lc a` not a zero divisor (for instance `a ≠ 0` over a domain),
the natural number `d₀` with `d₀ · lc a = B - A` is unique, and the degree bound is
`max (deg c + 1) d₀`. -/
theorem gosperDegreeBound_eq_max [NoZeroDivisors R] [CharZero R] {a b : R[X]}
    (ha : a ≠ 0) {d : ℕ}
    (hd : (d : R) * a.leadingCoeff = (b.comp (X - 1)).nextCoeff - a.nextCoeff) (c : R[X]) :
    gosperDegreeBound a b c = max (c.natDegree + 1) d := by
  classical
  rw [gosperDegreeBound]
  split_ifs with h
  · congr 1
    have key (n : ℕ)
        (hn : (n : R) * a.leadingCoeff = (b.comp (X - 1)).nextCoeff - a.nextCoeff) : n = d := by
      exact_mod_cast mul_right_cancel₀ (leadingCoeff_ne_zero.2 ha) (hn.trans hd.symm)
    rw [Nat.find_eq_iff]
    exact ⟨hd, fun n hn hn' ↦ by have := key n hn'; omega⟩
  · exact absurd ⟨d, hd⟩ h

/-- In characteristic `0` over a domain, every solution of Gosper's equation
`gosperOp a b x = c` with `a ≠ 0` has degree at most `gosperDegreeBound a b c`
(Petkovšek–Wilf–Zeilberger, Section 5.4). Deciding whether the equation has a polynomial solution
is therefore a finite linear system. -/
theorem natDegree_le_gosperDegreeBound [NoZeroDivisors R] [CharZero R] {a b c x : R[X]}
    (ha : a ≠ 0) (hx : gosperOp a b x = c) : x.natDegree ≤ gosperDegreeBound a b c := by
  have hc : c.natDegree + 1 ≤ gosperDegreeBound a b c := le_max_left _ _
  rcases eq_or_ne x 0 with rfl | hx₀
  · simp
  by_cases hab : a.natDegree ≠ b.natDegree ∨ a.leadingCoeff ≠ b.leadingCoeff
  · have := (natDegree_add_max_of_gosperOp_eq hx₀ hab hx).1
    omega
  push Not at hab
  rcases natDegree_cases_of_gosperOp_eq hx₀ hab.1 hab.2 hx with h | h
  · omega
  · rw [gosperDegreeBound_eq_max ha h]
    exact le_max_right _ _

end DegreeBound

section Field

variable {K : Type*} [Field K]

/-- In characteristic `0`, a nonconstant polynomial `g` has roots `β` and `β + N`, `N ∈ ℕ`, in an
algebraic closure with `N` largest: neither `β - 1` nor `β + N + 1` is a root. -/
private theorem exists_aeval_eq_zero_add_natCast_maximal [CharZero K] {g : K[X]}
    (hg0 : g.natDegree ≠ 0) :
    ∃ (β : AlgebraicClosure K) (N : ℕ), aeval β g = 0 ∧ aeval (β + N) g = 0 ∧
      aeval (β - 1) g ≠ 0 ∧ aeval (β + N + 1) g ≠ 0 := by
  classical
  have hg : g ≠ 0 := by
    rintro rfl
    exact hg0 natDegree_zero
  -- The shifts `N` such that `g` has two roots `β` and `β + N` form a finite nonempty set.
  set S : Set ℕ := {N | ∃ β : AlgebraicClosure K, aeval β g = 0 ∧ aeval (β + N) g = 0}
  have hS : S.Finite := by
    let rts := (g.aroots (AlgebraicClosure K)).toFinset
    refine (((rts ×ˢ rts).image fun p ↦ p.2 - p.1).finite_toSet.preimage
      Nat.cast_injective.injOn).subset ?_
    rintro N ⟨β, h₁, h₂⟩
    simp only [Set.mem_preimage, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_product, Prod.exists]
    refine ⟨β, β + N, ⟨?_, ?_⟩, add_sub_cancel_left β _⟩ <;>
      simp [rts, hg, h₁, h₂]
  have hS₀ : S.Nonempty := by
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) g
      fun h' ↦ hg0 (natDegree_eq_of_degree_eq_some h')
    exact ⟨0, β, hβ, by simpa using hβ⟩
  -- Take the largest such shift `N`.
  obtain ⟨β, hβ, hβN⟩ := Nat.sSup_mem hS₀ hS.bddAbove
  have hmax : sSup S + 1 ∉ S := fun hN ↦ by
    have := le_csSup hS.bddAbove hN
    omega
  refine ⟨β, sSup S, hβ, hβN, fun h' ↦ hmax ⟨β - 1, h', ?_⟩, fun h' ↦ hmax ⟨β, hβ, ?_⟩⟩
  · rwa [Nat.cast_succ, show β - 1 + ((sSup S : ℕ) + 1 : AlgebraicClosure K) = β + sSup S by ring]
  · rwa [Nat.cast_succ, ← add_assoc]

/-- Over a field of characteristic `0`, let `a` be coprime to every shift `b(X + h)`, `h ∈ ℕ`.
If `x = f / g` with `f` and `g` coprime solves Gosper's equation
`a(X) x(X + 1) - b(X - 1) x(X) = c(X)`, in the cleared form
`a f(X + 1) g - b(X - 1) f g(X + 1) = c g g(X + 1)`, then `g` is constant: rational solutions of
Gosper's equation are polynomials (Petkovšek–Wilf–Zeilberger, Theorem 5.2.1). -/
theorem natDegree_eq_zero_of_gosper_eq [CharZero K] {a b c f g : K[X]}
    (hab : ∀ h : ℕ, IsCoprime a (b.comp (X + C (h : K)))) (hfg : IsCoprime f g)
    (h : a * f.comp (X + 1) * g - b.comp (X - 1) * f * g.comp (X + 1) =
      c * g * g.comp (X + 1)) :
    g.natDegree = 0 := by
  -- Take roots `β` and `β + N` of `g` in an algebraic closure with `N` largest.
  by_contra hg0
  obtain ⟨β, N, hβ, hβN, hβ₁, hβN₁⟩ := exists_aeval_eq_zero_add_natCast_maximal hg0
  have hf (γ : AlgebraicClosure K) (hγ : aeval γ g = 0) : aeval γ f ≠ 0 :=
    (aeval_ne_zero_of_isCoprime hfg γ).resolve_right (not_not.2 hγ)
  -- At `X = β - 1` the equation gives `a(β - 1) = 0`.
  have ha : aeval (β - 1) a = 0 := by
    have e := congrArg (aeval (β - 1)) h
    simp only [map_sub, map_mul, aeval_comp, map_add, map_one, aeval_X, sub_add_cancel, hβ,
      mul_zero, sub_zero] at e
    simpa [hf β hβ, hβ₁] using e
  -- At `X = β + N` the equation gives `b(β + N - 1) = 0`.
  have hb : aeval (β - 1 + N) b = 0 := by
    have e := congrArg (aeval (β + N)) h
    simp only [map_sub, map_mul, aeval_comp, map_add, map_one, aeval_X, hβN, mul_zero,
      zero_mul, zero_sub, neg_eq_zero] at e
    rw [show β - 1 + N = β + N - 1 by ring]
    simpa [hf _ hβN, hβN₁] using e
  -- So `a` and `b(X + N)` share the root `β - 1`.
  have := aeval_ne_zero_of_isCoprime (hab N) (β - 1)
  simp [aeval_comp, ha, hb] at this

/-- Over a field of characteristic `0`, for `a ≠ 0` the polynomial solutions of the homogeneous
Gosper equation `gosperOp a b x = 0` form a space of dimension at most `1`
(Petkovšek–Wilf–Zeilberger, Section 5.4). -/
theorem finrank_ker_gosperOp_le_one [CharZero K] {a : K[X]} (ha : a ≠ 0) (b : K[X]) :
    FiniteDimensional K (LinearMap.ker (gosperOp a b)) ∧
      finrank K (LinearMap.ker (gosperOp a b)) ≤ 1 := by
  -- Two nonzero solutions have the same degree, and a combination cancelling their leading
  -- coefficients has lower degree, so it vanishes.
  have hdeg {x y : K[X]} (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) (hx : gosperOp a b x = 0)
      (hy : gosperOp a b y = 0) : x.natDegree = y.natDegree := by
    have := natDegree_mul_leadingCoeff_of_gosperOp_eq_zero hx₀ hx
    rw [← natDegree_mul_leadingCoeff_of_gosperOp_eq_zero hy₀ hy] at this
    exact_mod_cast mul_right_cancel₀ (leadingCoeff_ne_zero.2 ha) this
  obtain ⟨v, hv⟩ : ∃ v : K[X], LinearMap.ker (gosperOp a b) ≤ K ∙ v := by
    by_cases h : ∃ x ∈ LinearMap.ker (gosperOp a b), x ≠ 0
    · obtain ⟨x, hx, hx₀⟩ := h
      refine ⟨x, fun y hy ↦ ?_⟩
      rw [LinearMap.mem_ker] at hx hy
      rcases eq_or_ne y 0 with rfl | hy₀
      · exact Submodule.zero_mem _
      set z := y.leadingCoeff • x - x.leadingCoeff • y
      have hz : gosperOp a b z = 0 := by
        simp only [z, map_sub, map_smul, hx, hy, smul_zero, sub_zero]
      have hzcoeff : z.coeff x.natDegree = 0 := by
        have hyx : y.coeff x.natDegree = y.leadingCoeff := by
          rw [hdeg hx₀ hy₀ hx hy, coeff_natDegree]
        simp only [z, coeff_sub, smul_eq_C_mul, coeff_C_mul, coeff_natDegree, hyx]
        ring
      have hz₀ : z = 0 := by
        by_contra hz₀
        have := hdeg hz₀ hx₀ hz hx
        exact hz₀ (leadingCoeff_eq_zero.1 (by rw [leadingCoeff, this, hzcoeff]))
      refine Submodule.mem_span_singleton.2 ⟨y.leadingCoeff / x.leadingCoeff, ?_⟩
      have hx₁ : x.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hx₀
      rw [sub_eq_zero] at hz₀
      rw [div_eq_inv_mul, mul_smul, hz₀, smul_smul, inv_mul_cancel₀ hx₁, one_smul]
    · push Not at h
      exact ⟨0, fun y hy ↦ by simp [h y hy]⟩
  exact ⟨Submodule.finiteDimensional_of_le hv,
    (Submodule.finrank_mono hv).trans ((finrank_span_le_card ({v} : Set K[X])).trans (by simp))⟩

end Field

end Polynomial
