/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Prod
public import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.GroupWithZero.Units.CardPowEq
import TauCeti.Algebra.Polynomial.HasseDeriv
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.FieldTheory.Finite.Stepanov.AuxiliaryPolynomial
import TauCeti.FieldTheory.Finite.Stepanov.Interpolation
import TauCeti.RingTheory.Polynomial.PowerReduction

/-!
# Stepanov's bound for the equation `y ^ d = f(x)`

Let `F` be a finite field with `q` elements, let `d ≠ 0`, and let `f ∈ F[X]` of degree `m` not be
of the form `C b * hˡ` for any `ℓ > 1` dividing both `d` and `q - 1`. The curve
`y ^ d = f(x)` has `q + O(√q)` points over `F`, with an implied constant depending only on `d` and
`m`:

`|#{(x, y) ∈ F² : y ^ d = f(x)} - q| ≤ (5 m + 6) d² √q`
(`Polynomial.abs_card_filter_pow_eq_eval_sub_le`).

For a finite extension `E`, one tests the power exclusions for divisors of `gcd(d, #E - 1)`
over the base field (`TauCeti.Polynomial.exists_map_eq_C_mul_pow_iff`). Excluding all nontrivial
divisors of `d` there thus gives a uniform bound over every finite extension
(`Polynomial.abs_card_filter_pow_eq_eval_map_sub_le`).
Such a uniform bound with an error of order `√q` is what the power-sum lemma turns into Weil's
bound `|∑_x χ(f(x))| ≤ (m - 1) √q` for multiplicative character sums.

## Main results

In the first three results `e ∣ q - 1`, `c = (q - 1) / e`, and `f` is not of the form `C b * hˡ` for
any `ℓ > 1` dividing `e`.

* `Polynomial.mul_card_filter_pow_eq_one_le`: if the parameters `M`, `D` and `J` satisfy the
  conditions of the interpolation step and of the nonvanishing of the auxiliary polynomial, then
  `M · #{x : f(x) ^ c = 1} ≤ (e - 1) c m + D + q (J - 1)`.
* `Polynomial.card_filter_pow_eq_one_le`: `#{x : f(x) ^ c = 1} ≤ q / e + 2 (2 m + 3) √q` once
  `q ≥ (2 e (m + 3))²`.
* `Polynomial.le_card_filter_pow_eq_one`: the matching lower bound
  `q / e - m - (e - 1) · 2 (2 m + 3) √q ≤ #{x : f(x) ^ c = 1}` for `f ≠ 0`, again once
  `q ≥ (2 e (m + 3))²`.
* `Polynomial.abs_card_filter_pow_eq_eval_sub_le`: the point count of `y ^ d = f(x)` over `F`.
* `Polynomial.abs_card_filter_pow_eq_eval_map_sub_le`: the same bound over every finite extension.

## Implementation notes

Put `S = {x ∈ F : f(x) ^ c = 1}`. The interpolation step
(`Polynomial.exists_ne_zero_and_forall_eval_hasseDeriv_sum_eq_zero`) gives an auxiliary
polynomial `R = ∑_{i < e} f ^ (i c) · Aᵢ(X, X ^ q)` whose Hasse derivatives of order less than `M`
vanish on `S`, and `R ≠ 0` by `Polynomial.sum_pow_mul_eval_X_pow_eq_zero_iff`. Counting roots
with multiplicity gives `M · #S ≤ deg R`. The explicit bound takes `s = ⌊√q⌋`, `t = ⌊s / e⌋`,
`M = e t`, `J = t + m + 3` and `D = c - m`, which gives `e t · #S ≤ q (t + 2 m + 3)`.

For the lower bound, each `a ∈ Fˣ` rescales `f` to `a f`, which satisfies the same hypothesis, so
the upper bound applies to `{x : (a f(x)) ^ c = 1}`. These sets cover each `x` with `f(x) ≠ 0`
exactly `c` times (`TauCeti.sum_card_filter_mul_pow_eq_one`), and the `c` units with `a ^ c = 1`
all give `S`. Hence `q - m ≤ #S + (e - 1) · (q / e + 2 (2 m + 3) √q)`. Finally
`#{(x, y) : y ^ d = f(x)} = #{x : f(x) = 0} + e · #S` for `e = gcd(q - 1, d)`
(`TauCeti.card_filter_pow_eq_eq_card_filter_zero_add_mul`).

## References

* S. A. Stepanov, *On the number of points of a hyperelliptic curve over a finite prime field*,
  Izv. Akad. Nauk SSSR Ser. Mat. 33 (1969), 1171–1181.
* W. M. Schmidt, *Equations over Finite Fields: An Elementary Approach*, Lecture Notes in
  Mathematics 536, Springer (1976), Chapter I.
* S. Kopparty, *The Weil bounds*, lecture notes, Rutgers University (2013), §2.2.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53 (2004),
  §11.6 (Stepanov's method for the curves `y ^ 2 = f(x)`).
-/

public section

open Finset

namespace Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
/-- The auxiliary polynomial `∑_{i < e} f ^ (i c) · Aᵢ(X, X ^ q)` has degree at most
`(e - 1) c deg f + D + q (J - 1)` when the coefficients of the `Aᵢ` have degree at most `D` and
the `Aᵢ` have `Y`-degree less than `J`. -/
private theorem natDegree_sum_pow_mul_eval_X_pow_le {e c D J : ℕ} (f : F[X])
    (A : Fin e → F[X][X]) (hAD : ∀ i j, ((A i).coeff j).natDegree ≤ D)
    (hAJ : ∀ i, (A i).natDegree < J) :
    (∑ i : Fin e, f ^ ((i : ℕ) * c) * (A i).eval (X ^ Nat.card F)).natDegree ≤
      (e - 1) * c * f.natDegree + D + Nat.card F * (J - 1) := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ natDegree_mul_le.trans ?_
  have hf : (f ^ ((i : ℕ) * c)).natDegree ≤ (e - 1) * c * f.natDegree :=
    natDegree_pow_le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  have hA : ((A i).eval (X ^ Nat.card F)).natDegree ≤ D + Nat.card F * (J - 1) := by
    rw [eval_eq_sum_range]
    refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ natDegree_mul_le.trans ?_
    have hjJ : j ≤ J - 1 := by
      have := hAJ i
      rw [mem_range] at hj
      omega
    rw [← pow_mul]
    exact add_le_add (hAD i j) (natDegree_X_pow_le _ |>.trans (Nat.mul_le_mul_left _ hjJ))
  omega

/-- **Stepanov's bound, with free parameters.** Let `F` be a finite field with `q` elements, let
`e ∣ q - 1` and `c = (q - 1) / e`, and let `f` not be of the form `C b * hˡ` for any `ℓ > 1`
dividing `e`. If `M ≤ q`, `∑_{ℓ < M} (ℓ deg f + D + J) < e J (D + 1)` and
`e D + (e - 1) deg f < q`, then `M · #{x : f(x) ^ c = 1} ≤ (e - 1) c deg f + D + q (J - 1)`. -/
theorem mul_card_filter_pow_eq_one_le {e D J M : ℕ} (he : e ∣ Nat.card F - 1) {f : F[X]}
    (hf : ∀ (b : F) (h : F[X]) (ℓ : ℕ), 1 < ℓ → ℓ ∣ e → f ≠ C b * h ^ ℓ) (hM : M ≤ Nat.card F)
    (hcount : ∑ ℓ ∈ range M, (ℓ * f.natDegree + D + J) < e * J * (D + 1))
    (hD : e * D + (e - 1) * f.natDegree < Nat.card F) :
    M * #{x | f.eval x ^ ((Nat.card F - 1) / e) = 1} ≤
      (e - 1) * ((Nat.card F - 1) / e) * f.natDegree + D + Nat.card F * (J - 1) := by
  obtain ⟨A, ⟨i, hi⟩, hAD, hAJ, hA⟩ :=
    exists_ne_zero_and_forall_eval_hasseDeriv_sum_eq_zero (c := (Nat.card F - 1) / e) hM f hcount
  have hR := fun h ↦ hi ((sum_pow_mul_eval_X_pow_eq_zero_iff he hf hAD hD).1 h i)
  exact (mul_card_le_natDegree_of_forall_eval_hasseDeriv_eq_zero hR fun x hx ↦
    hA x (mem_filter.1 hx).2).trans (natDegree_sum_pow_mul_eval_X_pow_le f A hAD hAJ)

/-- The parameters `M = e t`, `J = t + m + 3` and `D = c - m`, for `e t ≤ ⌊√q⌋` and
`2 e (m + 3) ≤ ⌊√q⌋`, satisfy the counting condition of the interpolation step. -/
private theorem sum_range_lt_of_mul_le_sqrt {q e c m t D s : ℕ} (he : 0 < e) (hce : c * e + 1 = q)
    (hDm : D + m = c) (hss : s * s ≤ q) (hts : e * t ≤ s) (hs : 2 * e * (m + 3) ≤ s) :
    ∑ ℓ ∈ range (e * t), (ℓ * m + D + (t + m + 3)) < e * (t + m + 3) * (D + 1) := by
  set T := e * t
  have htT : t ≤ T := Nat.le_mul_of_pos_left t he
  -- Each of the `T` terms is at most `T m + D + t + m + 3`.
  have hsum : ∑ ℓ ∈ range T, (ℓ * m + D + (t + m + 3)) ≤ T * (T * m + D + (t + m + 3)) := by
    refine (sum_le_sum fun ℓ hℓ ↦ ?_).trans_eq (by rw [sum_const, card_range, smul_eq_mul])
    have := Nat.mul_le_mul_right m (mem_range.1 hℓ).le
    omega
  refine hsum.trans_lt ?_
  -- Compare `T (T m + t + m + 2)` with `e (m + 3) (D + 1) ≥ (m + 3) q - e m (m + 3)`.
  have h1 : T * (T * m + t + m + 2) ≤ s * s * (m + 1) + s * (m + 2) := by
    have := Nat.mul_le_mul hts hts
    nlinarith
  have h2 : (m + 3) * q ≤ e * (m + 3) * (D + 1) + e * m * (m + 3) := by
    have : q ≤ e * (D + 1) + e * m := by nlinarith
    nlinarith
  have h3 : s * (m + 2) + e * m * (m + 3) < 2 * (s * s) := by
    have hm : e * m * (m + 3) ≤ e * (m + 3) * (e * (m + 3)) := by
      have : m ≤ e * (m + 3) := by nlinarith
      nlinarith
    have hs' : 2 * (m + 3) ≤ s := by nlinarith
    have h5 : s * (2 * (m + 3)) ≤ s * s := Nat.mul_le_mul_left s hs'
    have h6 : 2 * e * (m + 3) * (2 * e * (m + 3)) ≤ s * s := Nat.mul_le_mul hs hs
    nlinarith
  have h4 : (m + 3) * (s * s) ≤ (m + 3) * q := Nat.mul_le_mul_left _ hss
  have h7 : T * (D + 1) + T * (T * m + t + m + 2) = T * (T * m + D + (t + m + 3)) := by ring
  have h8 : e * (t + m + 3) * (D + 1) = T * (D + 1) + e * (m + 3) * (D + 1) := by
    simp only [T]; ring
  rw [h8, ← h7]
  nlinarith

/-- If `e t X ≤ q (t + 2 m + 3)` with `t = ⌊⌊√q⌋ / e⌋` and `2 e (m + 3) ≤ √q`, then
`X ≤ q / e + 2 (2 m + 3) √q`, because then `√q ≤ 2 e t`. -/
private theorem le_div_add_mul_sqrt_of_mul_le {q e t m : ℕ} {X : ℝ} (he0 : 0 < e)
    (hq : (2 * e * (m + 3)) ^ 2 ≤ q) (hst : Nat.sqrt q < e * (t + 1))
    (h : (e : ℝ) * t * X ≤ q * (t + 2 * m + 3)) :
    X ≤ q / e + 2 * (2 * m + 3) * √q := by
  have hqr : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr := Real.mul_self_sqrt hqr
  have hr0 := Real.sqrt_nonneg (q : ℝ)
  have hsr : √q ≤ Nat.sqrt q + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    exact_mod_cast (Nat.lt_succ_sqrt' q).le
  have hsr' : 2 * e * (m + 3) ≤ √q := by
    rw [Real.le_sqrt (by positivity) hqr]
    exact_mod_cast hq
  have hlt : (Nat.sqrt q : ℝ) + 1 ≤ e * t + e := by
    rw [mul_add_one] at hst
    exact_mod_cast (by omega : Nat.sqrt q + 1 ≤ e * t + e)
  have he' : (0 : ℝ) < e := by exact_mod_cast he0
  have hT : √q ≤ 2 * (e * t) := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hT0 : 0 < (e : ℝ) * t := by
    have : (0 : ℝ) < √q := by nlinarith
    linarith
  have hB : (q : ℝ) * (2 * m + 3) ≤ e * t * (2 * (2 * m + 3) * √q) := by
    have := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ √q * (2 * m + 3))
    nlinarith
  refine le_of_mul_le_mul_left ?_ hT0
  rw [mul_add, show (e : ℝ) * t * (q / e) = q * t by field_simp]
  linarith

/-- **Stepanov's upper bound.** Let `F` be a finite field with `q` elements, let `e ∣ q - 1` and
`c = (q - 1) / e`, and let `f` of degree `m` not be of the form `C b * hˡ` for any `ℓ > 1`
dividing `e`. If `q ≥ (2 e (m + 3))²`, then `#{x : f(x) ^ c = 1} ≤ q / e + 2 (2 m + 3) √q`. -/
theorem card_filter_pow_eq_one_le {e : ℕ} (he : e ∣ Nat.card F - 1) {f : F[X]}
    (hf : ∀ (b : F) (h : F[X]) (ℓ : ℕ), 1 < ℓ → ℓ ∣ e → f ≠ C b * h ^ ℓ)
    (hq : (2 * e * (f.natDegree + 3)) ^ 2 ≤ Nat.card F) :
    (#{x | f.eval x ^ ((Nat.card F - 1) / e) = 1} : ℝ) ≤
      Nat.card F / e + 2 * (2 * f.natDegree + 3) * √(Nat.card F) := by
  set q := Nat.card F
  set m := f.natDegree
  set c := (q - 1) / e
  set s := Nat.sqrt q
  set t := s / e
  have hq1 : 1 < q := Finite.one_lt_card
  have he0 : 0 < e := Nat.pos_of_dvd_of_pos he (by omega)
  have hce : c * e + 1 = q := by rw [Nat.div_mul_cancel he]; omega
  have hs : 2 * e * (m + 3) ≤ s := Nat.le_sqrt'.2 hq
  have hss : s * s ≤ q := by rw [← pow_two]; exact Nat.sqrt_le' q
  have hts : e * t ≤ s := Nat.mul_div_le s e
  have hst : s < e * (t + 1) := Nat.lt_mul_div_succ s he0
  have hmc : m ≤ c := by
    have h1 : 2 * e * (m + 3) ≤ (2 * e * (m + 3)) ^ 2 := Nat.le_self_pow two_ne_zero _
    have h2 : m * e ≤ c * e := by nlinarith
    exact Nat.le_of_mul_le_mul_right h2 he0
  -- Stepanov's bound with `M = e t`, `J = t + m + 3` and `D = c - m`.
  have hD : e * (c - m) + (e - 1) * m < q := by
    have : (e - 1) * m ≤ e * m := Nat.mul_le_mul_right _ (Nat.sub_le e 1)
    have : e * (c - m) + e * m = c * e := by rw [← mul_add, Nat.sub_add_cancel hmc, mul_comm]
    omega
  have hmain : e * t * #{x | f.eval x ^ c = 1} ≤
      (e - 1) * c * m + (c - m) + q * (t + m + 2) :=
    mul_card_filter_pow_eq_one_le he hf (by nlinarith)
      (sum_range_lt_of_mul_le_sqrt he0 hce (Nat.sub_add_cancel hmc) hss hts hs) hD
  have hle : e * t * #{x | f.eval x ^ c = 1} ≤ q * (t + 2 * m + 3) := by
    refine hmain.trans ?_
    have : (e - 1) * c ≤ q := by
      have : (e - 1) * c ≤ e * c := Nat.mul_le_mul_right _ (Nat.sub_le e 1)
      nlinarith
    have := Nat.mul_le_mul_right m this
    have : c ≤ c * e := Nat.le_mul_of_pos_right c he0
    have : c - m ≤ q := by omega
    nlinarith
  exact le_div_add_mul_sqrt_of_mul_le he0 hq hst (by exact_mod_cast hle)

/-- The `c` units `a` with `a ^ c = 1`, for `c ∣ q - 1`, rescale `f` without changing the set
`{x : f(x) ^ c = 1}`; the other units contribute at most `(e - 1) c` times any common bound `U`
on the sets `{x : (a f(x)) ^ c = 1}`. -/
private theorem mul_card_filter_ne_zero_le {e c U : ℕ} (hce : c * e = Nat.card F - 1) (f : F[X])
    (hU : ∀ a : Fˣ, #{x | ((a : F) * f.eval x) ^ c = 1} ≤ U) :
    c * #{x | f.eval x ≠ 0} ≤ c * #{x | f.eval x ^ c = 1} + (e - 1) * c * U := by
  have hq1 : 1 < Nat.card F := Finite.one_lt_card
  have hc0 : c ≠ 0 := by rintro rfl; omega
  have hgcd : (Nat.card F - 1).gcd c = c := Nat.gcd_eq_right (Dvd.intro e hce)
  have hsum := TauCeti.sum_card_filter_mul_pow_eq_one hc0 (fun x ↦ f.eval x)
  rw [hgcd, ← sum_filter_add_sum_filter_not univ (fun a : Fˣ ↦ a ^ c = 1)] at hsum
  -- There are `c` units with `a ^ c = 1`, and `(e - 1) c` others.
  have hcard : #{a : Fˣ | a ^ c = 1} = c := by
    rw [TauCeti.card_filter_units_pow_eq_one, hgcd]
  have hcard' : #{a : Fˣ | ¬a ^ c = 1} = (e - 1) * c := by
    have := card_filter_add_card_filter_not (s := univ) (fun a : Fˣ ↦ a ^ c = 1)
    rw [card_univ, ← Nat.card_eq_fintype_card, Nat.card_units, hcard] at this
    rw [Nat.sub_one_mul, mul_comm e c]
    omega
  have h1 : ∑ a ∈ univ.filter (fun a : Fˣ ↦ a ^ c = 1), #{x | ((a : F) * f.eval x) ^ c = 1} =
      c * #{x | f.eval x ^ c = 1} := by
    rw [sum_congr rfl fun a ha ↦ ?_, sum_const, hcard, smul_eq_mul]
    congr 1
    ext x
    simp [mul_pow, ← Units.val_pow_eq_pow_val, (mem_filter.1 ha).2]
  have h2 : ∑ a ∈ univ.filter (fun a : Fˣ ↦ ¬a ^ c = 1), #{x | ((a : F) * f.eval x) ^ c = 1} ≤
      (e - 1) * c * U :=
    (sum_le_sum fun a _ ↦ hU a).trans_eq (by rw [sum_const, hcard', smul_eq_mul])
  omega

/-- **Stepanov's lower bound.** Let `F` be a finite field with `q` elements, let `e ∣ q - 1` and
`c = (q - 1) / e`, and let `f ≠ 0` of degree `m` not be of the form `C b * hˡ` for any `ℓ > 1`
dividing `e`. If `q ≥ (2 e (m + 3))²`, then
`q / e - m - (e - 1) · 2 (2 m + 3) √q ≤ #{x : f(x) ^ c = 1}`. The hypothesis `f ≠ 0` follows from
the one on `f` when `e > 1`, and is needed when `e = 1`. -/
theorem le_card_filter_pow_eq_one {e : ℕ} (he : e ∣ Nat.card F - 1) {f : F[X]} (hf0 : f ≠ 0)
    (hf : ∀ (b : F) (h : F[X]) (ℓ : ℕ), 1 < ℓ → ℓ ∣ e → f ≠ C b * h ^ ℓ)
    (hq : (2 * e * (f.natDegree + 3)) ^ 2 ≤ Nat.card F) :
    Nat.card F / e - f.natDegree - (e - 1) * (2 * (2 * f.natDegree + 3) * √(Nat.card F)) ≤
      (#{x | f.eval x ^ ((Nat.card F - 1) / e) = 1} : ℝ) := by
  set q := Nat.card F
  set m := f.natDegree
  set c := (q - 1) / e
  have hq1 : 1 < q := Finite.one_lt_card
  have he0 : 0 < e := Nat.pos_of_dvd_of_pos he (by omega)
  have hce : c * e = q - 1 := Nat.div_mul_cancel he
  have hc0 : 0 < c := Nat.pos_of_ne_zero <| by rintro h; rw [h, zero_mul] at hce; omega
  -- Each rescaling `a f` with `a ∈ Fˣ` satisfies the upper bound, rounded down to an integer.
  set U := ⌊(q : ℝ) / e + 2 * (2 * m + 3) * √q⌋₊
  have hU (a : Fˣ) : #{x | ((a : F) * f.eval x) ^ c = 1} ≤ U := by
    refine Nat.le_floor ?_
    have h := card_filter_pow_eq_one_le he (f := C (a : F) * f) (fun b h ℓ hℓ hℓe hfa ↦ ?_)
      (by rwa [natDegree_C_mul a.ne_zero])
    · simpa only [eval_mul, eval_C, natDegree_C_mul a.ne_zero] using h
    · refine hf ((a : F)⁻¹ * b) h ℓ hℓ hℓe ?_
      rw [C_mul, mul_assoc, ← hfa]
      simp [← mul_assoc, ← C_mul, a.ne_zero]
  have hmain := mul_card_filter_ne_zero_le hce f hU
  -- The zeros of `f` number at most `m`.
  have hZ : #{x | f.eval x = 0} ≤ m := card_filter_eval_comp_eq_zero_le hf0 (Set.injOn_id _)
  have hZ' : #{x | f.eval x = 0} + #{x | f.eval x ≠ 0} = q :=
    (card_filter_add_card_filter_not (s := univ) (fun x ↦ f.eval x = 0)).trans
      (by rw [card_univ, ← Nat.card_eq_fintype_card])
  -- Divide `c (q - m) ≤ c #S + (e - 1) c U` by `c` and pass to the reals.
  have hle : q ≤ m + #{x | f.eval x ^ c = 1} + (e - 1) * U := by
    have : c * (q - m) ≤ c * (#{x | f.eval x ^ c = 1} + (e - 1) * U) := by
      have := Nat.mul_le_mul_left c (by omega : q - m ≤ #{x | f.eval x ≠ 0})
      nlinarith
    have := Nat.le_of_mul_le_mul_left this hc0
    omega
  have hUr : (U : ℝ) ≤ (q : ℝ) / e + 2 * (2 * m + 3) * √q := Nat.floor_le (by positivity)
  have hle' : (q : ℝ) ≤ m + (#{x | f.eval x ^ c = 1} : ℕ) + ((e : ℝ) - 1) * U := by
    have : ((e - 1 : ℕ) : ℝ) = (e : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← this]
    exact_mod_cast hle
  have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he0
  have he' : (e : ℝ) ≠ 0 := by positivity
  have := mul_le_mul_of_nonneg_left hUr (by linarith : (0 : ℝ) ≤ e - 1)
  have hqe : ((e : ℝ) - 1) * (q / e) = q - q / e := by field_simp
  nlinarith

/-- For `q ≥ 1`, if `0 ≤ Z ≤ m` and `q / e - m - (e - 1) B ≤ X ≤ q / e + B` with
`B = 2 (2 m + 3) √q`, then `|Z + e X - q| ≤ (5 m + 6) d² √q` for every `d ≥ e ≥ 1`. -/
private theorem abs_add_mul_sub_le {q e d m : ℕ} {Z X : ℝ} (he0 : 0 < e) (hle : e ≤ d)
    (hq : 1 ≤ q) (hZ0 : 0 ≤ Z) (hZr : Z ≤ m) (hup : X ≤ q / e + 2 * (2 * m + 3) * √q)
    (hlow : q / e - m - (e - 1) * (2 * (2 * m + 3) * √q) ≤ X) :
    |Z + e * X - q| ≤ (5 * m + 6) * d ^ 2 * √q := by
  -- With `B = 2 (2 m + 3) √q`, the count minus `q` lies in `[-e m - e (e - 1) B, m + e B]`.
  set B : ℝ := 2 * (2 * m + 3) * √q
  have hB : 0 ≤ B := by positivity
  have hr1 : (1 : ℝ) ≤ √q := Real.one_le_sqrt.2 (by exact_mod_cast hq)
  have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he0
  have hed' : (e : ℝ) ≤ d := by exact_mod_cast hle
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hqe : (e : ℝ) * (q / e) = q := by field_simp
  have hU : e * X ≤ q + e * B := by
    have := mul_le_mul_of_nonneg_left hup (by linarith : (0 : ℝ) ≤ e)
    rwa [mul_add, hqe] at this
  have hL : q - e * m - e * ((e - 1) * B) ≤ e * X := by
    have := mul_le_mul_of_nonneg_left hlow (by linarith : (0 : ℝ) ≤ e)
    rwa [mul_sub, mul_sub, hqe] at this
  -- Both ends are at most `d² m √q + d² B = (5 m + 6) d² √q` in absolute value.
  have hd2 : (e : ℝ) ≤ d ^ 2 := by nlinarith
  have hA1 : e * B ≤ d ^ 2 * B := mul_le_mul_of_nonneg_right hd2 hB
  have hA2 : e * ((e - 1) * B) ≤ d ^ 2 * B := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hB
  have hA3 : (e : ℝ) * m ≤ d ^ 2 * m * √q :=
    calc (e : ℝ) * m ≤ d ^ 2 * m := mul_le_mul_of_nonneg_right hd2 hm0
      _ = d ^ 2 * m * 1 := (mul_one _).symm
      _ ≤ d ^ 2 * m * √q := mul_le_mul_of_nonneg_left hr1 (by positivity)
  have hA4 : (m : ℝ) ≤ e * m := by nlinarith
  have hgoal : (5 * m + 6) * d ^ 2 * √q = d ^ 2 * m * √q + d ^ 2 * B := by ring
  rw [hgoal, abs_le]
  constructor <;> linarith

-- When `√q ≤ 2e(m + 3)`, the trivial bounds `0 ≤ Z, X ≤ q` suffice.
private theorem abs_add_mul_sub_le_of_small {q e d m : ℕ} {Z X : ℝ}
    (he : 1 ≤ e) (hed : e ≤ d) (hq : q ≤ (2 * e * (m + 3)) ^ 2)
    (hZ : 0 ≤ Z) (hZq : Z ≤ q) (hX : 0 ≤ X) (hXq : X ≤ q) :
    |Z + e * X - q| ≤ (5 * m + 6) * d ^ 2 * √q := by
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hs : √(q : ℝ) ≤ 2 * e * (m + 3) := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by exact_mod_cast hq⟩
  calc
    |Z + e * X - q| ≤ (e : ℝ) * q := by
      rw [abs_le]
      constructor
      · have := mul_nonneg (by positivity : (0 : ℝ) ≤ e) hX
        have := mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α := ℝ) q)
        linarith
      · have := mul_le_mul_of_nonneg_left hXq (Nat.cast_nonneg (α := ℝ) e)
        linarith
    _ = (e : ℝ) * √q * √q := by rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
    _ ≤ (e : ℝ) * (2 * e * (m + 3)) * √q := by gcongr
    _ = (2 * (m : ℝ) + 6) * e ^ 2 * √q := by ring
    _ ≤ (5 * m + 6) * d ^ 2 * √q := by gcongr; norm_num

/-- **Stepanov's bound for `y ^ d = f(x)`.** Let `F` be a field of order `q`, let
`d ≠ 0`, and let `f` have degree `m`. If `f` is not a scalar multiple of an `ℓ`-th power for
any `ℓ > 1` dividing `gcd(q - 1, d)`, then the number of pairs `(x, y) ∈ F²` satisfying
`y ^ d = f(x)` differs from `q` by at most `(5m + 6)d²√q`. -/
theorem abs_card_filter_pow_eq_eval_sub_le {d : ℕ} (hd : d ≠ 0) {f : F[X]}
    (hf : ∀ (b : F) (h : F[X]) (ℓ : ℕ), 1 < ℓ → ℓ ∣ (Nat.card F - 1).gcd d →
      f ≠ C b * h ^ ℓ) :
    |(#{z : F × F | z.2 ^ d = f.eval z.1} : ℝ) - Nat.card F| ≤
      (5 * f.natDegree + 6) * d ^ 2 * √(Nat.card F) := by
  rw [TauCeti.card_filter_pow_eq_eq_card_filter_zero_add_mul hd fun x ↦ f.eval x]
  set q := Nat.card F
  set m := f.natDegree
  set e := (q - 1).gcd d
  have hq1 : 1 < q := Finite.one_lt_card
  have he : e ∣ q - 1 := Nat.gcd_dvd_left _ _
  have he0 : 0 < e := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hd)
  rcases eq_or_ne f 0 with rfl | hf0
  · -- For `f = 0` every `x` is a zero of `f`, and none has `f(x) ^ ((q - 1) / e) = 1`.
    have hc : (q - 1) / e ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) he) he0).ne'
    simp only [eval_zero, zero_pow hc, zero_ne_one, filter_true_of_mem, filter_false_of_mem,
      not_false_eq_true, implies_true, card_univ, card_empty, mul_zero, add_zero]
    rw [← Nat.card_eq_fintype_card, sub_self, abs_zero]
    positivity
  have hed : e ∣ d := Nat.gcd_dvd_right _ _
  have hle : e ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hed
  by_cases hqe : (2 * e * (m + 3)) ^ 2 ≤ q
  swap
  · have hcard (s : Finset F) : (s.card : ℝ) ≤ q := by
      have : s.card ≤ Nat.card F := by simpa [Nat.card_eq_fintype_card] using s.card_le_univ
      exact_mod_cast this
    push_cast
    exact abs_add_mul_sub_le_of_small he0 hle (le_of_not_ge hqe)
      (by positivity) (hcard _) (by positivity) (hcard _)
  have hup := card_filter_pow_eq_one_le he hf hqe
  have hlow := le_card_filter_pow_eq_one he hf0 hf hqe
  have hZ : #{x | f.eval x = 0} ≤ m := card_filter_eval_comp_eq_zero_le hf0 (Set.injOn_id _)
  have hZr : ((#{x | f.eval x = 0} : ℕ) : ℝ) ≤ m := by exact_mod_cast hZ
  have hZ0 : (0 : ℝ) ≤ (#{x | f.eval x = 0} : ℕ) := Nat.cast_nonneg _
  push_cast
  generalize ((#{x | f.eval x = 0} : ℕ) : ℝ) = Z at hZr hZ0 ⊢
  generalize ((#{x | f.eval x ^ ((q - 1) / e) = 1} : ℕ) : ℝ) = X at hup hlow ⊢
  exact abs_add_mul_sub_le he0 hle hq1.le hZ0 hZr hup hlow

/-- **Stepanov's bound over extensions.** Let `E` be a field of order `q` containing `K`,
let `d ≠ 0`, and let `f ∈ K[X]` have degree `m`. Suppose that over `K`, `f` is not a scalar
multiple of an `ℓ`-th power for any `ℓ > 1` dividing `gcd(q - 1, d)`. Then the number of
solutions to `y ^ d = f(x)` in `E²` differs from `q` by at most `(5m + 6)d²√q`. Excluding all
nontrivial divisors of `d` gives the bound uniformly over finite fields containing `K`. -/
theorem abs_card_filter_pow_eq_eval_map_sub_le {K : Type*} [Field K] {d : ℕ}
    (hd : d ≠ 0) {f : K[X]} (E : Type*) [Field E] [Fintype E] [DecidableEq E] [Algebra K E]
    (hf : ∀ (b : K) (h : K[X]) (ℓ : ℕ), 1 < ℓ → ℓ ∣ (Nat.card E - 1).gcd d →
      f ≠ C b * h ^ ℓ) :
    |(#{z : E × E | z.2 ^ d = (f.map (algebraMap K E)).eval z.1} : ℝ) - Nat.card E| ≤
      (5 * f.natDegree + 6) * d ^ 2 * √(Nat.card E) := by
  -- The embedding in the finite field E makes K finite and hence perfect, as required
  -- by `exists_map_eq_C_mul_pow_iff` to descend the power decomposition.
  have hK : Finite K := Finite.of_injective (algebraMap K E) (algebraMap K E).injective
  rw [← natDegree_map (algebraMap K E)]
  refine abs_card_filter_pow_eq_eval_sub_le hd (fun b h ℓ hℓ hℓd hfb ↦ ?_)
  obtain ⟨a, g, hfa⟩ := (TauCeti.Polynomial.exists_map_eq_C_mul_pow_iff E).1 ⟨b, h, hfb⟩
  exact hf a g ℓ hℓ hℓd hfa

end Polynomial
