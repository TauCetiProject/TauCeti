/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
import TauCeti.Algebra.Polynomial.Comp.Commute
import TauCeti.FieldTheory.RatFunc.Polynomial.Engstrom
import TauCeti.RingTheory.Polynomial.Chebyshev.Commute
import TauCeti.RingTheory.Polynomial.CyclicInvariants.SemiInvariant

/-!
# Normal forms of commuting polynomials

Two pairs `(f, g)` and `(f₀, g₀)` of polynomials over a field are *conjugate* if one linear change
of variable `l` turns `f` into `f₀` and `g` into `g₀`, that is `l ∘ f = f₀ ∘ l` and
`l ∘ g = g₀ ∘ l`. Ritt's normal forms for a pair of commuting polynomials of degrees `m` and `n` are

* `(X ^ m, ε X ^ n)` with `ε ^ (m - 1) = 1`;
* `(σ T m, τ T n)` with Chebyshev polynomials `T m` and `T n`, signs `σ, τ = ±1`, and
  `σ ^ (n - 1) = τ ^ (m - 1)`;
* `(ε₁ R^k, ε₂ R^l)` with iterates of a polynomial `R = X P(X ^ q)`, where `q ≥ 1` and
  `ε₁ ^ q = ε₂ ^ q = 1`.

The predicate `TauCeti.RittCommutingNormalForm f g` says that `(f, g)` is conjugate to one of these
pairs. Over any field, nonconstant polynomials with this property commute.

In the other direction this file contains a descent. If `f` and `g` commute and `deg f` divides
`deg g`, then Engstrom's theorem gives `g = g₁ ∘ f`, where `g₁` commutes with `f`, and a normal form
of `(f, g₁)` gives one of `(f, g)`. As in the Euclidean algorithm the degrees decrease until one of
the polynomials is linear, or neither degree divides the other. A linear polynomial that commutes
with `f` is conjugate to `ε X`, and then `f` is conjugate to `X P(X ^ q)` with `ε ^ q = 1`. So
every commuting pair is in normal form if those are for which neither degree divides the other. If
both degrees are powers of one prime number, the exceptional pairs do not occur, and the result is
unconditional.

The descent holds over algebraically closed fields of any characteristic, for degrees that are
nonzero in the field. Over a field of characteristic `p` the polynomials `X ^ p` and `X + 1`
commute, but the pair is not in normal form.

## Main definitions

* `TauCeti.IsConjugate`: two pairs of polynomials are conjugate by a polynomial of degree one.
* `TauCeti.RittCommutingNormalForm`: a pair of polynomials is conjugate to one of Ritt's normal
  forms.

## Main results

* `Polynomial.iterate_comp_right_eq_comp`, `Polynomial.iterate_comp_X_comp_iterate_comp_X`,
  `Polynomial.iterate_comp_X_comp_C_mul`: composition with the iterates of a polynomial.
* `Polynomial.X_mul_comp_X_pow_comp_C_mul_X`: `R(ε X) = ε R(X)` for `R = X P(X ^ q)` and
  `ε ^ q = 1`.
* `Polynomial.exists_eq_X_mul_comp_X_pow`: conversely, a polynomial `R` of degree at least two with
  `R(0) = 0` and `R(ε X) = ε R(X)` is `X P(X ^ q)` with `ε ^ q = 1`.
* `TauCeti.IsConjugate.refl`, `TauCeti.IsConjugate.symm`, `TauCeti.IsConjugate.trans`: conjugacy of
  pairs is an equivalence relation.
* `TauCeti.isConjugate_iff`, `TauCeti.rittCommutingNormalForm_iff`: the defining properties.
* `TauCeti.IsConjugate.swap`, `TauCeti.IsConjugate.comp_right`: conjugacy is compatible with
  exchanging the polynomials and with passing from `(f, g)` to `(f, g ∘ f)`.
* `TauCeti.IsConjugate.natDegree_left_eq`, `TauCeti.IsConjugate.natDegree_right_eq`: conjugation
  preserves degrees.
* `TauCeti.IsConjugate.comp_comm_iff`: conjugation preserves and reflects commutation.
* `TauCeti.RittCommutingNormalForm.comp_comm`: pairs in normal form commute.
* `TauCeti.RittCommutingNormalForm.symm`: over an algebraically closed field the property is
  symmetric in two nonconstant polynomials.
* `TauCeti.RittCommutingNormalForm.comp_right`: a normal form of `(f, g)` gives one of
  `(f, g ∘ f)`.
* `TauCeti.rittCommutingNormalForm_of_natDegree_eq_one`: the normal form if `g` is linear.
* `TauCeti.rittCommutingNormalForm_of_forall_not_dvd`: the reduction to pairs for which neither
  degree divides the other.
* `TauCeti.rittCommutingNormalForm_of_natDegree_eq_prime_pow`: commuting polynomials whose degrees
  are powers of the same prime number are in normal form.

## References

* J. F. Ritt, *Permutable rational functions*, Trans. Amer. Math. Soc. 25 (1923), 399–448.
* V. V. Prasolov, *Polynomials*, Springer, 2004, Theorem 3.4.4, p. 103, where the normal forms are
  stated over `ℂ`, without a condition on the signs `σ` and `τ`.
* B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>, commit `41d413c`), files
  `POLY/Composition/Commuting.lean`, `POLY/Composition/CommutingNormalForm.lean` and
  `POLY/Composition/CommutingEuclid.lean`, is a prior formalization, along the same lines, in
  characteristic zero.
-/

public section

namespace Polynomial

section Iterate

variable {R : Type*} [CommSemiring R]

/-- Composing `k` times on the right with `p` is composing with the `k`-th iterate of `p`. -/
theorem iterate_comp_right_eq_comp (p q : R[X]) (k : ℕ) :
    (fun h : R[X] ↦ h.comp p)^[k] q = q.comp (p.comp^[k] X) := by
  induction k generalizing q with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply', comp_assoc]

/-- The composite of the `k`-th and the `l`-th iterate of `p` is the `(k + l)`-th iterate. -/
theorem iterate_comp_X_comp_iterate_comp_X (p : R[X]) (k l : ℕ) :
    (p.comp^[k] X).comp (p.comp^[l] X) = p.comp^[k + l] X := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', comp_assoc, ih, Nat.succ_add, Function.iterate_succ_apply']

/-- If `p(ε X) = ε p(X)`, then the iterates of `p` have the same property. -/
theorem iterate_comp_X_comp_C_mul {p : R[X]} {ε : R} (hp : p.comp (C ε * X) = C ε * p) (k : ℕ)
    (q : R[X]) : (p.comp^[k] X).comp (C ε * q) = C ε * (p.comp^[k] X).comp q := by
  have hp' (r : R[X]) : p.comp (C ε * r) = C ε * p.comp r := by
    simpa [comp_assoc] using congr(($hp).comp r)
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', comp_assoc, ih, hp', comp_assoc]

/-- If `ε ^ q = 1`, then `R(ε X) = ε R(X)` for `R = X P(X ^ q)`. -/
theorem X_mul_comp_X_pow_comp_C_mul_X (P : R[X]) {q : ℕ} {ε : R} (hε : ε ^ q = 1) :
    (X * P.comp (X ^ q)).comp (C ε * X) = C ε * (X * P.comp (X ^ q)) := by
  rw [mul_comp, X_comp, comp_assoc, X_pow_comp, mul_pow, ← C_pow, hε, C_1, one_mul, mul_assoc]

end Iterate

/-- Over a domain, let `R` be a polynomial of degree at least two with `R(0) = 0` and
`R(ε X) = ε R(X)`, where `ε ≠ 0`. Then `R = X P(X ^ q)` for some `q ≥ 1` with `ε ^ q = 1`. -/
theorem exists_eq_X_mul_comp_X_pow {A : Type*} [CommSemiring A] [IsDomain A] {R : A[X]} {ε : A}
    (hε : ε ≠ 0) (hR : 2 ≤ R.natDegree) (hR0 : R.eval 0 = 0) (h : R.comp (C ε * X) = C ε * R) :
    ∃ (P : A[X]) (q : ℕ), 1 ≤ q ∧ ε ^ q = 1 ∧ R = X * P.comp (X ^ q) := by
  by_cases h1 : ε = 1
  · obtain ⟨P, hP⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero R).trans hR0)
    exact ⟨P, 1, le_rfl, by simp [h1], by simpa using hP⟩
  -- The leading coefficient shows that `ε` is a root of unity.
  have hpow : ε ^ (R.natDegree - 1) = 1 := by
    have hc := congrArg (·.coeff R.natDegree) h
    have hlc : R.coeff R.natDegree ≠ 0 :=
      leadingCoeff_ne_zero.mpr fun h0 ↦ by simp [h0] at hR
    rw [comp_C_mul_X_coeff, coeff_C_mul, mul_comm] at hc
    refine mul_left_cancel₀ hε ?_
    rw [mul_pow_sub_one (by omega), mul_right_cancel₀ hlc hc, mul_one]
  have hpos : 0 < orderOf ε := orderOf_pos_iff.mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, by omega, hpow⟩)
  have hlt : 1 < orderOf ε :=
    lt_of_le_of_ne hpos fun h ↦ h1 (orderOf_eq_one_iff.mp h.symm)
  obtain ⟨P, hP, -⟩ := (comp_C_mul_X_eq_C_pow_mul_iff_existsUnique R hlt
    (IsPrimitiveRoot.orderOf ε)).mp (by rwa [pow_one])
  exact ⟨P, orderOf ε, hpos, pow_orderOf_eq_one ε, by
    rw [← hP, pow_one, expand_eq_comp_X_pow]⟩

end Polynomial

namespace TauCeti

open Polynomial

variable {K : Type*} [Field K] {f g f₀ g₀ f₁ g₁ : K[X]}

/-! ### Conjugate pairs -/

/-- The pairs `(f, g)` and `(f₀, g₀)` are *conjugate* if a polynomial `l` of degree one satisfies
`l ∘ f = f₀ ∘ l` and `l ∘ g = g₀ ∘ l`. -/
def IsConjugate (f g f₀ g₀ : K[X]) : Prop :=
  ∃ l : K[X], l.natDegree = 1 ∧ l.comp f = f₀.comp l ∧ l.comp g = g₀.comp l

/-- The defining property of `TauCeti.IsConjugate`. -/
theorem isConjugate_iff : IsConjugate f g f₀ g₀ ↔
    ∃ l : K[X], l.natDegree = 1 ∧ l.comp f = f₀.comp l ∧ l.comp g = g₀.comp l :=
  Iff.rfl

namespace IsConjugate

/-- Every pair is conjugate to itself. -/
protected theorem refl (f g : K[X]) : IsConjugate f g f g :=
  ⟨X, natDegree_X, by simp, by simp⟩

/-- Conjugacy of pairs is symmetric. -/
protected theorem symm (h : IsConjugate f g f₀ g₀) : IsConjugate f₀ g₀ f g := by
  obtain ⟨l, hl, hf, hg⟩ := h
  obtain ⟨l', hl', hll', hl'l⟩ := exists_comp_eq_X_of_natDegree_eq_one hl
  have key {u v : K[X]} (huv : l.comp u = v.comp l) : l'.comp v = u.comp l' := by
    rw [← (l'.comp v).comp_X, ← hll', comp_assoc, ← comp_assoc v, ← huv, comp_assoc,
      ← comp_assoc l', hl'l, X_comp]
  exact ⟨l', hl', key hf, key hg⟩

/-- Conjugacy of pairs is transitive. -/
protected theorem trans (h₁ : IsConjugate f g f₁ g₁) (h₂ : IsConjugate f₁ g₁ f₀ g₀) :
    IsConjugate f g f₀ g₀ := by
  obtain ⟨l₁, hl₁, hf₁, hg₁⟩ := h₁
  obtain ⟨l₂, hl₂, hf₂, hg₂⟩ := h₂
  refine ⟨l₂.comp l₁, by rw [natDegree_comp, hl₁, hl₂], ?_, ?_⟩
  · rw [comp_assoc, hf₁, ← comp_assoc, hf₂, comp_assoc]
  · rw [comp_assoc, hg₁, ← comp_assoc, hg₂, comp_assoc]

/-- The two polynomials of conjugate pairs can be exchanged. -/
theorem swap (h : IsConjugate f g f₀ g₀) : IsConjugate g f g₀ f₀ := by
  obtain ⟨l, hl, hf, hg⟩ := h
  exact ⟨l, hl, hg, hf⟩

/-- If `(f, g)` is conjugate to `(f₀, g₀)`, then `(f, g ∘ f)` is conjugate to `(f₀, g₀ ∘ f₀)`. -/
theorem comp_right (h : IsConjugate f g f₀ g₀) : IsConjugate f (g.comp f) f₀ (g₀.comp f₀) := by
  obtain ⟨l, hl, hf, hg⟩ := h
  exact ⟨l, hl, hf, by rw [← comp_assoc, hg, comp_assoc, hf, comp_assoc]⟩

/-- The first polynomials of conjugate pairs have the same degree. -/
theorem natDegree_left_eq (h : IsConjugate f g f₀ g₀) : f.natDegree = f₀.natDegree := by
  obtain ⟨l, hl, hf, -⟩ := h
  exact natDegree_eq_of_comp_eq_comp hf (by omega)

/-- The second polynomials of conjugate pairs have the same degree. -/
theorem natDegree_right_eq (h : IsConjugate f g f₀ g₀) : g.natDegree = g₀.natDegree :=
  h.swap.natDegree_left_eq

/-- Conjugation preserves commutation. -/
private theorem comp_comm (h : IsConjugate f g f₀ g₀) (hfg : f.comp g = g.comp f) :
    f₀.comp g₀ = g₀.comp f₀ := by
  obtain ⟨l, hl, hf, hg⟩ := h
  refine comp_right_cancel (h := l) ?_ (by omega)
  rw [comp_assoc, ← hg, ← comp_assoc, ← hf, comp_assoc, hfg, ← comp_assoc, hg, comp_assoc, hf,
    comp_assoc]

/-- If `(f, g)` and `(f₀, g₀)` are conjugate, then `f` and `g` commute exactly when `f₀` and `g₀`
do. -/
theorem comp_comm_iff (h : IsConjugate f g f₀ g₀) :
    f.comp g = g.comp f ↔ f₀.comp g₀ = g₀.comp f₀ :=
  ⟨h.comp_comm, h.symm.comp_comm⟩

end IsConjugate

/-! ### The normal forms -/

/-- Ritt's normal forms for commuting polynomials: with `m = deg f` and `n = deg g`, the pair
`(f, g)` is conjugate to `(X ^ m, ε X ^ n)` with `ε ^ (m - 1) = 1`, or to `(σ T m, τ T n)` with
`σ, τ = ±1` and `σ ^ (n - 1) = τ ^ (m - 1)`, or to `(ε₁ R^k, ε₂ R^l)` with iterates of a polynomial
`R = X P(X ^ q)`, where `q ≥ 1` and `ε₁ ^ q = ε₂ ^ q = 1`. -/
def RittCommutingNormalForm (f g : K[X]) : Prop :=
  (∃ ε : K, ε ^ (f.natDegree - 1) = 1 ∧
      IsConjugate f g (X ^ f.natDegree) (C ε * X ^ g.natDegree)) ∨
    (∃ σ τ : K, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
      σ ^ (g.natDegree - 1) = τ ^ (f.natDegree - 1) ∧
      IsConjugate f g (C σ * Chebyshev.T K f.natDegree) (C τ * Chebyshev.T K g.natDegree)) ∨
    ∃ (P : K[X]) (q k l : ℕ) (ε₁ ε₂ : K), 1 ≤ q ∧ ε₁ ^ q = 1 ∧ ε₂ ^ q = 1 ∧
      IsConjugate f g (C ε₁ * (fun h : K[X] ↦ h.comp (X * P.comp (X ^ q)))^[k] X)
        (C ε₂ * (fun h : K[X] ↦ h.comp (X * P.comp (X ^ q)))^[l] X)

/-- The defining property of `TauCeti.RittCommutingNormalForm`, with the third normal form in terms
of the iterates `R.comp^[k] X`. -/
theorem rittCommutingNormalForm_iff : RittCommutingNormalForm f g ↔
    (∃ ε : K, ε ^ (f.natDegree - 1) = 1 ∧
        IsConjugate f g (X ^ f.natDegree) (C ε * X ^ g.natDegree)) ∨
      (∃ σ τ : K, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
        σ ^ (g.natDegree - 1) = τ ^ (f.natDegree - 1) ∧
        IsConjugate f g (C σ * Chebyshev.T K f.natDegree) (C τ * Chebyshev.T K g.natDegree)) ∨
      ∃ (P : K[X]) (q k l : ℕ) (ε₁ ε₂ : K), 1 ≤ q ∧ ε₁ ^ q = 1 ∧ ε₂ ^ q = 1 ∧
        IsConjugate f g (C ε₁ * (X * P.comp (X ^ q)).comp^[k] X)
          (C ε₂ * (X * P.comp (X ^ q)).comp^[l] X) := by
  simp only [RittCommutingNormalForm, iterate_comp_right_eq_comp, X_comp]

/-- `ε₂ R^l ∘ ε₁ R^k = ε₂ ε₁ R^(k + l)` for the iterates of `R = X P(X ^ q)`, if `ε₁ ^ q = 1`. -/
private theorem C_mul_iterate_comp_C_mul_iterate (P : K[X]) {q : ℕ} {ε₁ : K} (h₁ : ε₁ ^ q = 1)
    (ε₂ : K) (k l : ℕ) :
    (C ε₂ * (X * P.comp (X ^ q)).comp^[l] X).comp (C ε₁ * (X * P.comp (X ^ q)).comp^[k] X) =
      C (ε₂ * ε₁) * (X * P.comp (X ^ q)).comp^[k + l] X := by
  rw [mul_comp, C_comp, iterate_comp_X_comp_C_mul (X_mul_comp_X_pow_comp_C_mul_X P h₁),
    iterate_comp_X_comp_iterate_comp_X, C_mul, mul_assoc, add_comm]

/-- **Normal forms commute.** Over any field, nonconstant polynomials `f` and `g` for which `(f, g)`
is in one of Ritt's normal forms commute under composition. -/
theorem RittCommutingNormalForm.comp_comm (h : RittCommutingNormalForm f g) (hf : f.natDegree ≠ 0)
    (hg : g.natDegree ≠ 0) : f.comp g = g.comp f := by
  rcases rittCommutingNormalForm_iff.mp h with ⟨ε, hε, hc⟩ | ⟨σ, τ, hσ, hτ, hστ, hc⟩ |
    ⟨P, q, k, l, ε₁, ε₂, -, h₁, h₂, hc⟩
  · have hε' : ε ^ f.natDegree = ε := by rw [← mul_pow_sub_one hf, hε, mul_one]
    refine hc.comp_comm_iff.mpr ?_
    simp only [X_pow_comp, mul_comp, C_comp, mul_pow, ← C_pow, hε', ← pow_mul, mul_comm]
  · exact hc.comp_comm_iff.mpr ((C_mul_chebyshev_T_comp_comm_iff (sq_eq_one_iff.mpr hσ)
      (sq_eq_one_iff.mpr hτ) hf hg).mpr hστ)
  · refine hc.comp_comm_iff.mpr ?_
    rw [C_mul_iterate_comp_C_mul_iterate P h₂, C_mul_iterate_comp_C_mul_iterate P h₁,
      mul_comm ε₁, add_comm]

/-- Over an algebraically closed field, the first normal form of `(f, g)`, with `f` nonconstant,
gives a normal form of `(g, f)`. -/
private theorem rittCommutingNormalForm_swap_of_isConjugate_X_pow [IsAlgClosed K] {ε : K}
    (hf : f.natDegree ≠ 0) (hε : ε ^ (f.natDegree - 1) = 1)
    (hc : IsConjugate g f (C ε * X ^ g.natDegree) (X ^ f.natDegree)) :
    RittCommutingNormalForm g f := by
  by_cases hε0 : ε = 0
  · -- Then `(g, f)` is conjugate to `(0, X)`, and by `X + 1` to `(1, X)`.
    have hf1 : f.natDegree = 1 := by
      by_contra h1
      rw [hε0, zero_pow (by omega)] at hε
      exact zero_ne_one hε
    have hg : g.natDegree = 0 := by simpa [hε0] using hc.natDegree_left_eq
    refine .inl ⟨1, one_pow _, hc.trans ⟨X + C 1, natDegree_X_add_C 1, ?_, ?_⟩⟩
    · rw [hε0, hg]
      simp
    · rw [hf1]
      simp
  obtain hn | hn := eq_or_ne g.natDegree 1
  · -- The third normal form, with `R = X ^ m` if `m ≥ 2` and with `R = ε X` if `m = 1`.
    rw [hn, pow_one] at hc
    obtain hf1 | hf1 := eq_or_ne f.natDegree 1
    · rw [hf1, pow_one] at hc
      exact rittCommutingNormalForm_iff.mpr (.inr (.inr ⟨C ε, 1, 1, 0, 1, 1, le_rfl, by simp,
        by simp, by simpa [X_mul_C] using hc⟩))
    · refine rittCommutingNormalForm_iff.mpr (.inr (.inr ⟨X, f.natDegree - 1, 0, 1, ε, 1, by omega,
        hε, one_pow _, ?_⟩))
      simpa [mul_pow_sub_one hf] using hc
  -- Rescaling by `w` with `w ^ n = w ε` turns `ε X ^ n` into `X ^ n`.
  obtain ⟨w, hw0, hw⟩ : ∃ w : K, w ≠ 0 ∧ w ^ g.natDegree = w * ε := by
    obtain hn0 | hn0 := eq_or_ne g.natDegree 0
    · exact ⟨ε⁻¹, inv_ne_zero hε0, by rw [hn0, pow_zero, inv_mul_cancel₀ hε0]⟩
    · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ε (by omega : 0 < g.natDegree - 1)
      refine ⟨w, ?_, by rw [← hw, mul_pow_sub_one hn0]⟩
      rintro rfl
      exact hε0 (by rw [← hw, zero_pow (by omega)])
  refine .inl ⟨(w ^ (f.natDegree - 1))⁻¹, ?_, hc.trans ⟨C w * X, natDegree_C_mul_X w hw0, ?_, ?_⟩⟩
  · obtain hn0 | hn0 := eq_or_ne g.natDegree 0
    · rw [hn0, Nat.zero_sub, pow_zero]
    · have hw' : w ^ (g.natDegree - 1) = ε :=
        mul_left_cancel₀ hw0 (by rw [mul_pow_sub_one hn0, hw])
      rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hw', hε, inv_one]
  · rw [mul_comp, C_comp, X_comp, X_pow_comp, mul_pow, ← mul_assoc, ← C_mul, ← C_pow, hw]
  · rw [mul_comp, C_comp, X_comp, mul_comp, C_comp, X_pow_comp, mul_pow, ← mul_assoc, ← C_pow,
      ← C_mul, ← mul_pow_sub_one hf w, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ hw0), mul_one]

/-- Over an algebraically closed field, if `(f, g)` is in one of Ritt's normal forms and `f` is not
constant, then `(g, f)` is in one of them. For constant `f` this can fail: over the complex numbers
`(1, 2 X ^ 2)` is in the first normal form, but `(2 X ^ 2, 1)` is in none. -/
theorem RittCommutingNormalForm.symm [IsAlgClosed K] (h : RittCommutingNormalForm f g)
    (hf : f.natDegree ≠ 0) : RittCommutingNormalForm g f := by
  rcases h with ⟨ε, hε, hc⟩ | ⟨σ, τ, hσ, hτ, hστ, hc⟩ | ⟨P, q, k, l, ε₁, ε₂, hq, h₁, h₂, hc⟩
  · exact rittCommutingNormalForm_swap_of_isConjugate_X_pow hf hε hc.swap
  · exact .inr (.inl ⟨τ, σ, hτ, hσ, hστ.symm, hc.swap⟩)
  · exact .inr (.inr ⟨P, q, l, k, ε₂, ε₁, hq, h₂, h₁, hc.swap⟩)

/-- If `(f, g)` is in one of Ritt's normal forms, then so is `(f, g ∘ f)`. -/
theorem RittCommutingNormalForm.comp_right (h : RittCommutingNormalForm f g) :
    RittCommutingNormalForm f (g.comp f) := by
  rcases rittCommutingNormalForm_iff.mp h with ⟨ε, hε, hc⟩ | ⟨σ, τ, hσ, hτ, hστ, hc⟩ |
    ⟨P, q, k, l, ε₁, ε₂, hq, h₁, h₂, hc⟩
  · refine .inl ⟨ε, hε, ?_⟩
    have := hc.comp_right
    rwa [mul_comp, C_comp, X_pow_comp, ← pow_mul, mul_comm f.natDegree, ← natDegree_comp] at this
  · have hσ2 : σ ^ 2 = 1 := sq_eq_one_iff.mpr hσ
    have hτ2 : τ ^ 2 = 1 := sq_eq_one_iff.mpr hτ
    refine .inr (.inl ⟨σ, τ * σ ^ g.natDegree, hσ, sq_eq_one_iff.mp ?_, ?_, ?_⟩)
    · rw [mul_pow, hτ2, one_mul, ← pow_mul, mul_comm, pow_mul, hσ2, one_pow]
    · rw [natDegree_comp, mul_pow, ← hστ, ← pow_mul, ← pow_add]
      rcases hm : f.natDegree with _ | m
      · simpa [hm] using hστ.symm
      · congr 1
        rcases g.natDegree with _ | n
        · simp
        · rw [Nat.add_sub_cancel, Nat.add_sub_cancel, mul_add_one]
          omega
    · have := hc.comp_right
      rwa [C_mul_chebyshev_T_comp_C_mul_chebyshev_T hσ2, ← natDegree_comp] at this
  · refine rittCommutingNormalForm_iff.mpr (.inr (.inr ⟨P, q, k, k + l, ε₁, ε₂ * ε₁, hq, h₁,
      by rw [mul_pow, h₁, h₂, one_mul], ?_⟩))
    have := hc.comp_right
    rwa [C_mul_iterate_comp_C_mul_iterate P h₁] at this

/-! ### Commuting with a linear polynomial -/

/-- A polynomial `f` of degree at least two, nonzero in the algebraically closed field `K`, and a
linear polynomial `g` commuting with `f` have a common fixed point. -/
private theorem exists_eval_eq_and_eval_eq [IsAlgClosed K] (hf : 2 ≤ f.natDegree)
    (hf' : (f.natDegree : K) ≠ 0) (hg : g.natDegree = 1) (hfg : f.comp g = g.comp f) :
    ∃ z, g.eval z = z ∧ f.eval z = z := by
  obtain ⟨a, ha, b, rfl⟩ := natDegree_eq_one.mp hg
  by_cases ha1 : a = 1
  · -- `g` is a translation commuting with `f`, so it is `X`.
    subst ha1
    rw [C_1, one_mul] at hfg
    have hb : b = 0 := by
      by_contra hb
      exact absurd (natDegree_eq_one_of_comp_X_add_C_eq hb hf' hfg) (by omega)
    have hdeg : (f - X).natDegree = f.natDegree :=
      natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X]; omega)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (f - X)
      (fun h0 ↦ by have := natDegree_eq_zero_iff_degree_le_zero.mpr h0.le; omega)
    exact ⟨z, by simp [hb], by simpa [sub_eq_zero] using hz⟩
  · -- `g` has a unique fixed point `z`, and `f z` is a fixed point of `g`.
    have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
    obtain ⟨z, hz⟩ : ∃ z, z * (a - 1) = -b := ⟨_, div_mul_cancel₀ _ ha1'⟩
    have hgz : a * z + b = z := by linear_combination hz
    refine ⟨z, by simpa using hgz, mul_right_cancel₀ ha1' (?_ : _ = z * (a - 1))⟩
    have := congrArg (eval z) hfg
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, hgz] at this
    linear_combination -this - hz

/-- **Commuting with a linear polynomial.** Over an algebraically closed field, if `f` commutes with
a linear polynomial `g`, and `f` has degree at least two, nonzero in the field, then `(f, g)` is in
one of Ritt's normal forms: it is conjugate to `(R, ε X)` with `R = X P(X ^ q)` and `ε ^ q = 1`. -/
theorem rittCommutingNormalForm_of_natDegree_eq_one [IsAlgClosed K] (hf : 2 ≤ f.natDegree)
    (hf' : (f.natDegree : K) ≠ 0) (hg : g.natDegree = 1) (hfg : f.comp g = g.comp f) :
    RittCommutingNormalForm f g := by
  obtain ⟨z, hgz, hfz⟩ := exists_eval_eq_and_eval_eq hf hf' hg hfg
  obtain ⟨a, ha, b, rfl⟩ := natDegree_eq_one.mp hg
  -- Move the common fixed point to `0`.
  set R := (X - C z).comp (f.comp (X + C z)) with hR
  have hconj : IsConjugate f (C a * X + C b) R (C a * X) := by
    refine ⟨X - C z, natDegree_X_sub_C z, by simp [hR, comp_assoc], ?_⟩
    have hz := congrArg C hgz
    simp only [eval_add, eval_mul, eval_C, eval_X, C_add, C_mul] at hz
    simp only [sub_comp, mul_comp, X_comp, C_comp]
    linear_combination hz
  have hcomm := hconj.comp_comm_iff.mp hfg
  rw [mul_comp, C_comp, X_comp] at hcomm
  obtain ⟨P, q, hq, haq, hP⟩ := exists_eq_X_mul_comp_X_pow ha (hconj.natDegree_left_eq ▸ hf)
    (by simp [hR, eval_comp, hfz]) hcomm
  exact .inr (.inr ⟨P, q, 1, 0, 1, a, hq, one_pow q, haq, by simpa [← hP] using hconj⟩)

/-! ### The Euclidean descent -/

/-- **The Euclidean descent.** Let `K` be algebraically closed, and let `f` and `g` commute, where
`deg f` and `deg g` are nonzero in `K` and not both equal to one. Suppose that `(f', g')` is in one
of Ritt's normal forms whenever `f'` and `g'` commute, their degrees divide `deg f` and `deg g`, and
neither of these degrees divides the other. Then `(f, g)` is in one of Ritt's normal forms. -/
theorem rittCommutingNormalForm_of_forall_not_dvd [IsAlgClosed K]
    (h1 : f.natDegree ≠ 1 ∨ g.natDegree ≠ 1) (hf : (f.natDegree : K) ≠ 0)
    (hg : (g.natDegree : K) ≠ 0) (hfg : f.comp g = g.comp f)
    (H : ∀ f' g' : K[X], f'.natDegree ∣ f.natDegree → g'.natDegree ∣ g.natDegree →
      ¬f'.natDegree ∣ g'.natDegree → ¬g'.natDegree ∣ f'.natDegree → f'.comp g' = g'.comp f' →
      RittCommutingNormalForm f' g') :
    RittCommutingNormalForm f g := by
  induction hN : f.natDegree + g.natDegree using Nat.strong_induction_on generalizing f g with
  | _ N ih =>
  have hf0 : f.natDegree ≠ 0 := fun h ↦ hf (by rw [h, Nat.cast_zero])
  have hg0 : g.natDegree ≠ 0 := fun h ↦ hg (by rw [h, Nat.cast_zero])
  obtain hg1 | hg1 := eq_or_ne g.natDegree 1
  · exact rittCommutingNormalForm_of_natDegree_eq_one (by omega) hf hg1 hfg
  obtain hf1 | hf1 := eq_or_ne f.natDegree 1
  · exact (rittCommutingNormalForm_of_natDegree_eq_one (by omega) hg hf1 hfg.symm).symm hg0
  have hdeg : ((f.comp g).natDegree : K) ≠ 0 := by
    rw [natDegree_comp, Nat.cast_mul]
    exact mul_ne_zero hf hg
  by_cases hfd : f.natDegree ∣ g.natDegree
  · obtain ⟨g₁, rfl⟩ :=
      exists_eq_comp_of_comp_eq_comp_of_natDegree_dvd hfg.symm (hfg ▸ hdeg) hfd
    rw [natDegree_comp] at hg hg0 hN H
    have hlt : g₁.natDegree < g₁.natDegree * f.natDegree :=
      lt_mul_of_one_lt_right (Nat.pos_of_ne_zero (left_ne_zero_of_mul hg0)) (by omega)
    rw [Nat.cast_mul] at hg
    exact (ih _ (by omega) (.inl hf1) hf (left_ne_zero_of_mul hg)
      (comp_right_cancel (by rw [comp_assoc, hfg]) (Nat.pos_of_ne_zero hf0))
      (fun f' g' h₁ h₂ ↦ H f' g' h₁ (h₂.mul_right _)) rfl).comp_right
  by_cases hgd : g.natDegree ∣ f.natDegree
  · obtain ⟨f₁, rfl⟩ := exists_eq_comp_of_comp_eq_comp_of_natDegree_dvd hfg hdeg hgd
    rw [natDegree_comp] at hf hf0 hN H
    have hf₁ : f₁.natDegree ≠ 0 := left_ne_zero_of_mul hf0
    have hlt : f₁.natDegree < f₁.natDegree * g.natDegree :=
      lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hf₁) (by omega)
    rw [Nat.cast_mul] at hf
    exact ((ih _ (by omega) (.inr hg1) (left_ne_zero_of_mul hf) hg
      (comp_right_cancel (by rw [hfg, comp_assoc]) (Nat.pos_of_ne_zero hg0))
      (fun f' g' h₁ h₂ ↦ H f' g' (h₁.mul_right _) h₂) rfl).symm hf₁).comp_right.symm hg0
  exact H f g dvd_rfl dvd_rfl hfd hgd hfg

/-- **Commuting polynomials of prime power degrees.** Let `K` be algebraically closed, and let `f`
and `g` be commuting polynomials whose degrees are powers of the same prime number `p`, with `p ≠ 0`
in `K`, and are not both equal to one. Then `(f, g)` is in one of Ritt's normal forms. -/
theorem rittCommutingNormalForm_of_natDegree_eq_prime_pow [IsAlgClosed K] {p a b : ℕ}
    (hp : p.Prime) (hpK : (p : K) ≠ 0) (hab : a ≠ 0 ∨ b ≠ 0) (hf : f.natDegree = p ^ a)
    (hg : g.natDegree = p ^ b) (hfg : f.comp g = g.comp f) : RittCommutingNormalForm f g := by
  refine rittCommutingNormalForm_of_forall_not_dvd
    (by simpa [hf, hg, Nat.pow_eq_one, hp.ne_one] using hab)
    (by rw [hf, Nat.cast_pow]; exact pow_ne_zero _ hpK)
    (by rw [hg, Nat.cast_pow]; exact pow_ne_zero _ hpK) hfg fun f' g' h₁ h₂ h₃ h₄ _ ↦ ?_
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp (hf ▸ h₁)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp (hg ▸ h₂)
  rw [hi, hj] at h₃ h₄
  exact ((le_total i j).elim (fun h ↦ h₃ (pow_dvd_pow p h)) fun h ↦ h₄ (pow_dvd_pow p h)).elim

end TauCeti
