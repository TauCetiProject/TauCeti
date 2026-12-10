/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import TauCeti.Algebra.Polynomial.Sturm.Infinity
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Data.SignType.Basic

/-! # The Fourier sequence of a polynomial

The *Fourier sequence* of a polynomial `f` of degree `n` is the list of its successive formal
derivatives `Der(f) = [f, f′, …, f⁽ⁿ⁾]`. Counting its sign variations at two points bounds the
number of roots between them: this is the Budan–Fourier theorem, which generalizes Descartes'
rule of signs.

This file develops the sign variations of the Fourier sequence that the Budan–Fourier theorem
rests on, over a strictly ordered ring, commutative for the one-sided variations:

* At `0` the value of `f⁽ⁱ⁾` is `i!` times the `i`-th coefficient of `f`, so the variations of
  `Der(f)` at `0` are the variations `Var(f)` of the coefficients of `f`
  (`Polynomial.signVariationsAt_fourierSequence_zero`).
* All the leading coefficients of `Der(f)` have the sign of the leading coefficient of `f`, so
  `Der(f)` has no variation at `+∞` (`Polynomial.signVariationsAtTop_fourierSequence`), while the
  degrees drop by one along the list, so it has `deg f` variations at `−∞`
  (`Polynomial.signVariationsAtBot_fourierSequence`).
* Immediately to the right of a point `c` the variations of `Der(f)` are those at `c`
  (`Polynomial.signVariationsRight_fourierSequence`), and immediately to the left of `c` they
  exceed those at `c` by the multiplicity of `c` as a root of `f` plus a nonnegative even number
  (`Polynomial.exists_signVariationsLeft_fourierSequence`).

The one-sided variations are those of Tau Ceti's one-sided signs `Polynomial.derivSignRight` and
`Polynomial.derivSignLeft`. The key observation is that the first nonzero value of `Der(f)` at `c`
has the sign of `f` immediately to the right of `c`
(`Polynomial.firstSign_map_eval_fourierSequence`). For a nonconstant `f` the Fourier sequence
decomposes as `Der(f) = f :: Der(f′)` (`Polynomial.fourierSequence_eq_cons`), and an injective
ring homomorphism of coefficients commutes with it (`Polynomial.fourierSequence_map`).

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Springer, 2006: Notation 2.34, the proof of Theorem 2.33, and Lemma 2.36.
-/

public section

open SignType TauCeti.Sturm

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- The *Fourier sequence* `Der(f) = [f, f′, …, f⁽ⁿ⁾]` of a polynomial `f` of degree `n`, the list
of its successive formal derivatives up to the order of its degree (Basu–Pollack–Roy,
Notation 2.34). The zero polynomial has the Fourier sequence `[0]`. -/
noncomputable def fourierSequence (f : R[X]) : List R[X] :=
  List.iterate derivative f (f.natDegree + 1)

theorem fourierSequence_def (f : R[X]) :
    fourierSequence f = List.iterate derivative f (f.natDegree + 1) := (rfl)

@[simp]
theorem length_fourierSequence (f : R[X]) : (fourierSequence f).length = f.natDegree + 1 := by
  rw [fourierSequence_def, List.length_iterate]

@[simp]
theorem getElem_fourierSequence (f : R[X]) {i : ℕ} (hi : i < (fourierSequence f).length) :
    (fourierSequence f)[i] = derivative^[i] f :=
  List.getElem_iterate _ _ _ _ _

@[simp]
theorem mem_fourierSequence {f p : R[X]} :
    p ∈ fourierSequence f ↔ ∃ i ≤ f.natDegree, p = derivative^[i] f := by
  simp only [fourierSequence_def, List.mem_iterate, Nat.lt_add_one_iff]

/-- The Fourier sequence starts with the polynomial itself, followed by its derivatives of orders
`1` to `deg f`. -/
theorem fourierSequence_eq_cons_iterate (f : R[X]) :
    fourierSequence f = f :: List.iterate derivative (derivative f) f.natDegree := (rfl)

/-- The Fourier sequence of a constant polynomial is the singleton list of that polynomial. -/
theorem fourierSequence_of_natDegree_eq_zero {f : R[X]} (hf : f.natDegree = 0) :
    fourierSequence f = [f] := by
  simp [fourierSequence_eq_cons_iterate, hf]

@[simp]
theorem fourierSequence_C (c : R) : fourierSequence (C c) = [C c] :=
  fourierSequence_of_natDegree_eq_zero (natDegree_C c)

@[simp]
theorem fourierSequence_zero : fourierSequence (0 : R[X]) = [0] :=
  fourierSequence_of_natDegree_eq_zero natDegree_zero

/-- For a nonconstant polynomial `f`, the Fourier sequence of `f` is `f` followed by the Fourier
sequence of its derivative. -/
theorem fourierSequence_eq_cons [HasUniqueDiv R] {f : R[X]} (hf : f.natDegree ≠ 0) :
    fourierSequence f = f :: fourierSequence (derivative f) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hf
  rw [fourierSequence_eq_cons_iterate, fourierSequence_def, natDegree_derivative, hn,
    Nat.succ_sub_one]

/-- An injective ring homomorphism of coefficients commutes with the Fourier sequence. -/
theorem fourierSequence_map {S : Type*} [Semiring S] (f : R[X]) {φ : R →+* S}
    (hφ : Function.Injective φ) :
    fourierSequence (f.map φ) = (fourierSequence f).map (map φ) := by
  simp only [fourierSequence_def, natDegree_map_eq_of_injective hφ, ← List.range_map_iterate,
    List.map_map, Function.comp_def, iterate_derivative_map]

end Semiring

/-- The first sign of the image of a Fourier sequence under a map that does not vanish on its
head is the sign of that head. -/
private theorem firstSign_map_fourierSequence_of_ne_zero {R S : Type*} [Semiring R] [Zero S]
    [LinearOrder S] (f : R[X]) {φ : R[X] → S} (hf : φ f ≠ 0) :
    List.firstSign ((fourierSequence f).map φ) = sign (φ f) := by
  rw [fourierSequence_eq_cons_iterate, List.map_cons, List.firstSign_cons_of_ne_zero _ hf]

section OrderedRing

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The variations of the Fourier sequence at `0` are the variations of the coefficients
(Basu–Pollack–Roy, proof of Theorem 2.33). -/
theorem signVariationsAt_fourierSequence_zero (f : R[X]) :
    signVariationsAt (fourierSequence f) 0 = f.signVariations := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [signVariationsAt_def, signVariations, coeffList_of_ne_zero hf, List.map_reverse,
    List.signVariations_reverse, fourierSequence_def, ← List.range_map_iterate]
  refine List.signVariations_congr ?_
  simp only [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp [← coeff_zero_eq_eval_zero, coeff_zero_iterate_derivative, nsmul_eq_mul, sign_mul,
    sign_pos (Nat.cast_pos.2 i.factorial_pos : (0 : R) < i.factorial)]

/-- The leading coefficient of the derivative of a nonconstant polynomial has the sign of the
leading coefficient of the polynomial. -/
private theorem sign_leadingCoeff_derivative {f : R[X]} (hf : f.natDegree ≠ 0) :
    sign (derivative f).leadingCoeff = sign f.leadingCoeff := by
  rw [leadingCoeff_derivative, sign_mul, sign_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hf)),
    mul_one]

/-- The Fourier sequence has no sign variation at `+∞`: all its leading coefficients have the sign
of the leading coefficient of `f` (Basu–Pollack–Roy, proof of Theorem 2.33). -/
@[simp]
theorem signVariationsAtTop_fourierSequence (f : R[X]) :
    signVariationsAtTop (fourierSequence f) = 0 := by
  induction f using derivative_induction with
  | const f hf => simp [fourierSequence_of_natDegree_eq_zero hf]
  | cons f hf ih =>
    rw [fourierSequence_eq_cons hf, signVariationsAtTop_def, List.map_cons,
      List.signVariations_cons, ← signVariationsAtTop_def, ih,
      firstSign_map_fourierSequence_of_ne_zero _
        (leadingCoeff_ne_zero.2 (derivative_ne_zero.2 hf)), sign_leadingCoeff_derivative hf]
    generalize sign f.leadingCoeff = s
    cases s <;> decide

/-- The Fourier sequence has exactly `deg f` sign variations at `−∞`: the degrees drop by one
along the list while the leading coefficients keep their sign. -/
@[simp]
theorem signVariationsAtBot_fourierSequence (f : R[X]) :
    signVariationsAtBot (fourierSequence f) = f.natDegree := by
  induction f using derivative_induction with
  | const f hf => simp [fourierSequence_of_natDegree_eq_zero hf, hf]
  | cons f hf ih =>
    have hd : derivative f ≠ 0 := derivative_ne_zero.2 hf
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hf
    have hdn : (derivative f).natDegree = n := by simp [natDegree_derivative, hn]
    rw [fourierSequence_eq_cons hf, signVariationsAtBot_def, List.map_cons,
      List.signVariations_cons, ← signVariationsAtBot_def, ih,
      firstSign_map_fourierSequence_of_ne_zero (φ := fun p => p.leadingCoeff * (-1) ^ p.natDegree)
        _ (mul_ne_zero (leadingCoeff_ne_zero.2 hd) (pow_ne_zero _ (by simp))),
      sign_mul, sign_mul, sign_leadingCoeff_derivative hf, hdn, hn, sign_pow, sign_pow,
      _root_.sign_neg (neg_one_lt_zero : (-1 : R) < 0)]
    have hs : sign f.leadingCoeff ≠ 0 := by
      simpa using leadingCoeff_ne_zero.2 (fun h : f = 0 => hf (by simp [h]))
    generalize sign f.leadingCoeff = s at hs
    rcases neg_one_pow_eq_or SignType n with h | h <;>
      · cases s <;> simp_all [pow_succ] <;> omega

end OrderedRing

section OrderedCommRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The first nonzero value at `c` of the Fourier sequence of `f` has the sign of `f` immediately
to the right of `c`. -/
theorem firstSign_map_eval_fourierSequence (f : R[X]) (c : R) :
    List.firstSign ((fourierSequence f).map (eval c)) = f.derivSignRight c := by
  induction f using derivative_induction with
  | const f hf =>
    rw [fourierSequence_of_natDegree_eq_zero hf, eq_C_of_natDegree_eq_zero hf]
    simp
  | cons f hf ih =>
    rw [fourierSequence_eq_cons hf, List.map_cons]
    by_cases hc : f.eval c = 0
    · rw [hc, List.firstSign_zero_cons, ih, derivSignRight_derivative_of_isRoot hc]
    · rw [List.firstSign_cons_of_ne_zero _ hc, derivSignRight_eq_sign_eval _ hc]

/-- Immediately to the right of any point `c` the Fourier sequence has as many sign variations as
at `c` (Basu–Pollack–Roy, Lemma 2.36 b)). -/
theorem signVariationsRight_fourierSequence (f : R[X]) (c : R) :
    signVariationsRight (fourierSequence f) c = signVariationsAt (fourierSequence f) c := by
  induction f using derivative_induction with
  | const f hf => simp [fourierSequence_of_natDegree_eq_zero hf]
  | cons f hf ih =>
    have hd : derivative f ≠ 0 := derivative_ne_zero.2 hf
    rw [fourierSequence_eq_cons hf, signVariationsRight_def, signVariationsAt_cons,
      List.map_cons, List.signVariations_cons, ← signVariationsRight_def, ih,
      firstSign_map_fourierSequence_of_ne_zero (φ := (·.derivSignRight c)) _
        (by simpa using hd), SignType.sign_eq_self, SignType.sign_eq_self,
      firstSign_map_eval_fourierSequence]
    congr 1
    by_cases hc : f.eval c = 0
    · -- At a root the derivative has the right-hand sign of `f`, whose square is not `-1`.
      rw [hc, sign_zero, zero_mul, derivSignRight_derivative_of_isRoot hc]
      generalize f.derivSignRight c = s
      cases s <;> decide
    · rw [derivSignRight_eq_sign_eval _ hc]

/-- Immediately to the left of any point `c` the Fourier sequence has as many sign variations as
at `c`, plus the multiplicity of `c` as a root of `f`, plus a nonnegative even number
(Basu–Pollack–Roy, Lemma 2.36 a)). -/
theorem exists_signVariationsLeft_fourierSequence (f : R[X]) (c : R) :
    ∃ k : ℕ, signVariationsLeft (fourierSequence f) c =
      signVariationsAt (fourierSequence f) c + f.rootMultiplicity c + 2 * k := by
  induction f using derivative_induction with
  | const f hf =>
    refine ⟨0, ?_⟩
    rw [fourierSequence_of_natDegree_eq_zero hf, eq_C_of_natDegree_eq_zero hf]
    simp [rootMultiplicity_C]
  | cons f hf ih =>
    obtain ⟨k, hk⟩ := ih
    have hd : derivative f ≠ 0 := derivative_ne_zero.2 hf
    have hl : (derivative f).derivSignLeft c ≠ 0 := (derivSignLeft_eq_zero_iff _ c).not.2 hd
    rw [fourierSequence_eq_cons hf, signVariationsLeft_def, signVariationsAt_cons,
      List.map_cons, List.signVariations_cons, ← signVariationsLeft_def, hk,
      firstSign_map_fourierSequence_of_ne_zero (φ := (·.derivSignLeft c)) _ hl,
      SignType.sign_eq_self, SignType.sign_eq_self, firstSign_map_eval_fourierSequence]
    by_cases hc : f.eval c = 0
    · -- At a root the left-hand signs of `f` and `f′` are opposite, giving one more variation,
      -- and the multiplicity drops by one.
      have hf0 : f ≠ 0 := by rintro rfl; simp at hf
      have hm : 0 < f.rootMultiplicity c := (rootMultiplicity_pos hf0).2 hc
      refine ⟨k, ?_⟩
      rw [hc, sign_zero, zero_mul, derivative_rootMultiplicity_of_root hc,
        derivSignLeft_derivative_of_isRoot hc]
      rw [derivSignLeft_derivative_of_isRoot hc] at hl
      generalize f.derivSignLeft c = s at hl
      cases s <;> simp at hl ⊢ <;> omega
    · -- Away from a root both one-sided signs of `f` are its value, and the left-hand and
      -- right-hand signs of `f′` agree or differ according to the parity of its multiplicity.
      rw [derivSignLeft_eq_sign_eval _ hc, rootMultiplicity_eq_zero hc, derivSignLeft_def]
      have hs : sign (f.eval c) ≠ 0 := sign_ne_zero.2 hc
      have hr : (derivative f).derivSignRight c ≠ 0 := by simpa using hd
      generalize sign (f.eval c) = s at hs
      generalize (derivative f).derivSignRight c = r at hr
      rcases Nat.even_or_odd ((derivative f).rootMultiplicity c) with ⟨j, hj⟩ | ⟨j, hj⟩
      · refine ⟨k + j, ?_⟩
        rw [hj, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
        omega
      · rw [hj, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul, mul_neg]
        refine ⟨k + j + if s * r = -1 then 0 else 1, ?_⟩
        cases s <;> cases r <;> simp at hs hr ⊢ <;> omega

end OrderedCommRing

end Polynomial
