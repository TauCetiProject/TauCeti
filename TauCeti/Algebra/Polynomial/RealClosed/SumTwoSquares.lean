/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.Algebra.Ring.Identities
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Eval.Infinity
import TauCeti.Algebra.Polynomial.Eval.OneSided
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed

/-!
# Nonnegative polynomials in one variable over a real closed field

Let `R` be an ordered real closed field. A polynomial `f ∈ R[X]` is nonnegative on `R` exactly when
it is a sum of two squares of polynomials, and exactly when it is zero, or its leading coefficient
is positive and each of its roots in `R` has even multiplicity. The two squares can be taken of
polynomials of at most half the degree of `f`. For `R = ℝ` this is Hilbert's positive case of
polynomials in one variable.

A polynomial of positive degree whose roots all have even multiplicity has a factor
`(X - C u) ^ 2 + C v ^ 2`: at a root `u` one can take `v = 0`, and a polynomial without roots has
an irreducible factor, which is quadratic because `R` is real closed. Sums of two squares are
closed under multiplication, so the decomposition follows by induction on the degree.

## Main results

* `Polynomial.exists_sq_add_C_sq_dvd_of_forall_not_isRoot`: over a real closed field, a polynomial
  of positive degree without roots is divisible by `(X - C u) ^ 2 + C v ^ 2` for some `v ≠ 0`.
* `Polynomial.induction_of_even_rootMultiplicity`, `Polynomial.induction_of_forall_eval_nonneg`:
  induction principles for nonnegative polynomials, from nonnegative constants and the quadratics
  `(X - C u) ^ 2 + C v ^ 2` under multiplication.
* `Polynomial.forall_nonneg_iff_even_rootMultiplicity`: nonnegativity in terms of the leading
  coefficient and the multiplicities of the roots.
* `Polynomial.forall_nonneg_iff_exists_eq_sq_add_sq`: a polynomial is nonnegative exactly when it
  is a sum of two squares.
* `Polynomial.exists_eq_sq_add_sq_of_nonneg`: the two squares with the degree bounds.
* `Polynomial.forall_eval_sq_mul_nonneg_iff`: a nonzero square factor does not change
  nonnegativity.

## References

* J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, Example 6.4.2,
  p. 114.
* M. Marshall, *Positive Polynomials and Sums of Squares*, AMS, 2008, Proposition 1.2.1, p. 4.
* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §3a.

The equivalences are adapted from B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>,
`POLY/Positivity/OneVariable.lean`.
-/

public section

namespace Polynomial

variable {R : Type*} [Field R] [IsRealClosed R]

/-- Over a real closed field, a polynomial of positive degree without roots is divisible by a
quadratic `(X - C u) ^ 2 + C v ^ 2` with `v ≠ 0`. -/
theorem exists_sq_add_C_sq_dvd_of_forall_not_isRoot {p : R[X]} (hp : ∀ x, ¬p.IsRoot x)
    (hdeg : 0 < p.natDegree) : ∃ u v : R, v ≠ 0 ∧ (X - C u) ^ 2 + C v ^ 2 ∣ p := by
  obtain ⟨q, hq, hqp⟩ := exists_irreducible_of_natDegree_pos hdeg
  have hroot (x : R) : ¬q.IsRoot x := fun h ↦ hp x (h.dvd hqp)
  -- The irreducible factor `q` is quadratic.
  have hq2 : q.natDegree = 2 := by
    have h1 : q.natDegree ≠ 1 := fun h ↦
      (exists_root_of_degree_eq_one ((degree_eq_iff_natDegree_eq_of_pos one_pos).2 h)).elim hroot
    have h0 := hq.natDegree_pos
    have h2 := q.natDegree_le_two_of_irreducible hq
    omega
  have ha : q.coeff 2 ≠ 0 := hq2 ▸ leadingCoeff_ne_zero.2 hq.ne_zero
  -- Complete the square: `q = q₂ * ((X - u) ^ 2 + d)`.
  obtain ⟨u, hu⟩ : ∃ u, q.coeff 1 = q.coeff 2 * (-2 * u) :=
    ⟨-(q.coeff 1 / (2 * q.coeff 2)), by field_simp⟩
  obtain ⟨d, hd⟩ : ∃ d, q.coeff 0 = q.coeff 2 * (u ^ 2 + d) :=
    ⟨q.coeff 0 / q.coeff 2 - u ^ 2, by field_simp; ring⟩
  have hsq : q = C (q.coeff 2) * ((X - C u) ^ 2 + C d) := by
    conv_lhs => rw [eq_quadratic_of_degree_le_two (degree_le_of_natDegree_le hq2.le), hu, hd]
    simp only [C_mul, C_add, C_neg, C_pow, C_ofNat]
    ring
  have heval (x : R) (hx : (x - u) ^ 2 + d = 0) : False := hroot x <| by
    rw [IsRoot.def, hsq]
    simp only [eval_mul, eval_add, eval_pow, eval_sub, eval_X, eval_C, hx, mul_zero]
  rcases IsRealClosed.isSquare_or_isSquare_neg d with ⟨v, rfl⟩ | ⟨w, hw⟩
  · refine ⟨u, v, fun hv ↦ heval u (by simp [hv]), dvd_trans ⟨C (q.coeff 2), ?_⟩ hqp⟩
    rw [mul_comm, ← C_pow, sq v]
    exact hsq
  · exact (heval (u + w) (by linear_combination -hw)).elim

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- **Induction principle for polynomials with roots of even multiplicity.** Over an ordered real
closed field, a property of polynomials that holds for positive constants and for the quadratics
`(X - C u) ^ 2 + C v ^ 2`, and is closed under multiplication, holds for every polynomial with
positive leading coefficient all of whose roots have even multiplicity. -/
theorem induction_of_even_rootMultiplicity {P : R[X] → Prop} (hC : ∀ c, 0 < c → P (C c))
    (hmul : ∀ p q, P p → P q → P (p * q)) (hquad : ∀ u v : R, P ((X - C u) ^ 2 + C v ^ 2))
    {f : R[X]} (hlc : 0 < f.leadingCoeff) (hev : ∀ a, Even (f.rootMultiplicity a)) : P f := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
  have hf0 : f ≠ 0 := leadingCoeff_ne_zero.1 hlc.ne'
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [eq_C_of_natDegree_eq_zero hn, leadingCoeff_C] at hlc
    rw [eq_C_of_natDegree_eq_zero hn]
    exact hC _ hlc
  -- Otherwise `f` has a factor `(X - C u) ^ 2 + C v ^ 2`, with `v = 0` at a root `u`.
  obtain ⟨u, v, s, rfl⟩ : ∃ u v : R, (X - C u) ^ 2 + C v ^ 2 ∣ f := by
    by_cases hroot : ∃ a, f.IsRoot a
    · obtain ⟨a, ha⟩ := hroot
      have h0 := (rootMultiplicity_pos hf0).2 ha
      obtain ⟨k, hk⟩ := hev a
      exact ⟨a, 0, by
        simpa using (le_rootMultiplicity_iff hf0).1 (show 2 ≤ f.rootMultiplicity a by omega)⟩
    · push Not at hroot
      obtain ⟨u, v, -, h⟩ := exists_sq_add_C_sq_dvd_of_forall_not_isRoot hroot (hn ▸ hpos)
      exact ⟨u, v, h⟩
  set q := (X - C u) ^ 2 + C v ^ 2 with hq
  have hdeg : q.natDegree = 2 := by
    rw [hq, ← C_pow, natDegree_add_C, natDegree_pow, natDegree_X_sub_C]
  have hmonic : q.Monic := ((monic_X_sub_C u).pow 2).add_of_left <| by
    rw [← C_pow, degree_pow, degree_X_sub_C]
    exact degree_C_le.trans_lt (by norm_num)
  have hqev := even_rootMultiplicity_of_forall_eval_nonneg (p := q) fun x ↦ by
    simp only [hq, eval_add, eval_pow, eval_sub, eval_X, eval_C]
    positivity
  exact hmul _ _ (hquad u v) (ih s.natDegree
    (by rw [← hn, hmonic.natDegree_mul' (right_ne_zero_of_mul hf0), hdeg]; omega)
    (by rwa [leadingCoeff_mul, hmonic.leadingCoeff, one_mul] at hlc)
    (fun a ↦ (Nat.even_add.1 (rootMultiplicity_mul (x := a) hf0 ▸ hev a)).1 (hqev a)) rfl)

/-- **Nonnegativity and roots.** A polynomial in one variable over an ordered real closed field is
nonnegative exactly when it is zero, or its leading coefficient is positive and each of its roots
has even multiplicity. -/
theorem forall_nonneg_iff_even_rootMultiplicity (f : R[X]) :
    (∀ a : R, 0 ≤ f.eval a) ↔
      f = 0 ∨ (0 < f.leadingCoeff ∧ ∀ a : R, Even (f.rootMultiplicity a)) := by
  refine ⟨fun h ↦ or_iff_not_imp_left.2 fun hf0 ↦ ?_, ?_⟩
  · exact ⟨(leadingCoeff_nonneg_of_forall_eval_nonneg h).lt_of_ne' (leadingCoeff_ne_zero.2 hf0),
      even_rootMultiplicity_of_forall_eval_nonneg h⟩
  · rintro (rfl | ⟨hlc, hev⟩)
    · simp
    · refine induction_of_even_rootMultiplicity (P := fun f ↦ ∀ a : R, 0 ≤ f.eval a)
        (fun c hc a ↦ by simpa using hc.le) (fun p q hp hq a ↦ ?_) (fun u v a ↦ ?_) hlc hev
      · rw [eval_mul]
        exact mul_nonneg (hp a) (hq a)
      · simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C]
        positivity

/-- **Induction principle for nonnegative polynomials.** Over an ordered real closed field, a
property of polynomials that holds for nonnegative constants and for the quadratics
`(X - C u) ^ 2 + C v ^ 2`, and is closed under multiplication, holds for every polynomial that is
nonnegative on `R`. -/
theorem induction_of_forall_eval_nonneg {P : R[X] → Prop} (hC : ∀ c, 0 ≤ c → P (C c))
    (hmul : ∀ p q, P p → P q → P (p * q)) (hquad : ∀ u v : R, P ((X - C u) ^ 2 + C v ^ 2))
    {f : R[X]} (hf : ∀ a, 0 ≤ f.eval a) : P f := by
  rcases (forall_nonneg_iff_even_rootMultiplicity f).1 hf with rfl | ⟨hlc, hev⟩
  · simpa using hC 0 le_rfl
  · exact induction_of_even_rootMultiplicity (fun c hc ↦ hC c hc.le) hmul hquad hlc hev

/-- **Nonnegative polynomials in one variable are sums of two squares.** A polynomial over an
ordered real closed field is nonnegative exactly when it is a sum of two squares of polynomials
(Bochnak–Coste–Roy, Example 6.4.2, p. 114). -/
theorem forall_nonneg_iff_exists_eq_sq_add_sq (f : R[X]) :
    (∀ a : R, 0 ≤ f.eval a) ↔ ∃ g h : R[X], f = g ^ 2 + h ^ 2 := by
  refine ⟨induction_of_forall_eval_nonneg (P := fun f ↦ ∃ g h : R[X], f = g ^ 2 + h ^ 2)
    (fun c hc ↦ ?_) (fun p q ↦ ?_) fun u v ↦ ⟨_, _, rfl⟩, ?_⟩
  · obtain ⟨s, hs⟩ := IsSquare.of_nonneg hc
    exact ⟨C s, 0, by rw [hs, C_mul]; ring⟩
  · rintro ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨_, _, sq_add_sq_mul_sq_add_sq⟩
  · rintro ⟨g, h, rfl⟩ a
    rw [eval_add, eval_pow, eval_pow]
    positivity

/-- A polynomial `p` that is nonnegative on an ordered real closed field is `a ^ 2 + b ^ 2` for
polynomials `a` and `b` of at most half the degree of `p` (Reznick 2000, §3a, over `ℝ`). -/
theorem exists_eq_sq_add_sq_of_nonneg {p : R[X]} (hp : ∀ x : R, 0 ≤ p.eval x) :
    ∃ a b : R[X], p = a ^ 2 + b ^ 2 ∧
      2 * a.natDegree ≤ p.natDegree ∧ 2 * b.natDegree ≤ p.natDegree := by
  obtain ⟨a, b, rfl⟩ := (forall_nonneg_iff_exists_eq_sq_add_sq p).1 hp
  rw [natDegree_sq_add_sq]
  exact ⟨a, b, rfl, Nat.mul_le_mul_left 2 (le_max_left _ _),
    Nat.mul_le_mul_left 2 (le_max_right _ _)⟩

/-- Multiplying by the square of a nonzero polynomial does not change nonnegativity on an ordered
real closed field. -/
theorem forall_eval_sq_mul_nonneg_iff {g f : R[X]} (hg : g ≠ 0) :
    (∀ a : R, 0 ≤ (g ^ 2 * f).eval a) ↔ ∀ a : R, 0 ≤ f.eval a := by
  refine ⟨fun h ↦ ?_, fun h a ↦ by rw [eval_mul, eval_pow]; exact mul_nonneg (sq_nonneg _) (h a)⟩
  rw [forall_nonneg_iff_even_rootMultiplicity] at h ⊢
  rcases eq_or_ne f 0 with hf | hf
  · exact .inl hf
  have hg2 : g * g ≠ 0 := mul_ne_zero hg hg
  obtain ⟨hlc, hev⟩ := h.resolve_left (mul_ne_zero (pow_ne_zero 2 hg) hf)
  refine .inr ⟨pos_of_mul_pos_right (b := f.leadingCoeff) ?_ (sq_nonneg g.leadingCoeff),
    fun a ↦ ?_⟩
  · rwa [leadingCoeff_mul, leadingCoeff_pow] at hlc
  · have := hev a
    rw [sq, rootMultiplicity_mul (mul_ne_zero hg2 hf), rootMultiplicity_mul hg2] at this
    exact (Nat.even_add.1 this).1 ⟨_, rfl⟩

end Polynomial
