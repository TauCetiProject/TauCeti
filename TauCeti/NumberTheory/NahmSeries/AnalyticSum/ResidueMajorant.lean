/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.NumberTheory.NahmSeries.AnalyticSum.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Algebra.Ring.QPochhammer.Order
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.SpecialFunctions.QPochhammer.Bounds
import TauCeti.Analysis.SpecialFunctions.QPochhammer.RootOfUnity
import TauCeti.Logic.Equiv.Fin.Basic

/-!
# The residue majorant of a Nahm sum

Let `D = (A, B, C)` be a real analytic Nahm datum with quadratic exponent `Q`, let `m` be a natural
number and let `t > 0`. The *residue majorant* of `D` is the positive series

`M_{A,B,C;m}(t) = ∑_{n ∈ ℕ^ι} exp(-t Q(n)) / ∏ i, (q; q)_{⌊n i / m⌋}`, where `q = exp(-m² t)`.

It serves to bound the Nahm sum of `D` near a rational point with denominator `m`. The main result
splits it along the residue classes modulo `m`. On the class of `s`, the substitution `n = m l + s`
keeps the matrix `A` and changes the linear part to `(A s + B) / m`:

`M_{A,B,C;m}(t) = ∑_{s ∈ {0, …, m - 1}^ι} exp(-t Q(s)) f_{A,(As+B)/m,0}(i m² t / (2π))`.

So the majorant is a finite combination of Nahm sums on the imaginary axis. For `m = 1` it is the
value `f_{A,B,C}(i t / (2π))`, which bounds `‖f_{A,B,C}‖` on the whole horizontal line through that
point.

Near a primitive `m`-th root of unity the majorant bounds the Nahm sum itself. If `e(Re τ)` is a
primitive `m`-th root of unity and `t = 2π Im τ`, then

`‖f_{A,B,C}(τ)‖ ≤ c_m ^ (-N) M_{A,B,C;m}(t)`,  `c_m = exp(-m²) / m ^ m`,

where `N` is the rank, and `c_1 = c_2 = 1` may be taken. This follows termwise from the lower bound
`IsPrimitiveRoot.exp_neg_div_mul_qPochhammer_le_norm` for finite Euler products near a root of
unity. The bound is uniform in the root and in `t`, and it holds at roots of every order, even or
odd.

## Main definitions

* `TauCeti.NahmDatum.residue`: the datum `(A, (A s + B) / m, 0)`.
* `TauCeti.residueMajorant`: the residue majorant.

## Main results

* `TauCeti.summable_residueMajorantSummand`, `TauCeti.residueMajorant_pos`: convergence and
  positivity.
* `TauCeti.residueMajorant_mk_add`: a shift of `C` by `u` multiplies the majorant by `exp(-t u)`.
* `TauCeti.nahmSummand_I_mul_ofReal_div`: the terms of a Nahm sum on the imaginary axis.
* `TauCeti.hasSum_ofReal_residueMajorantSummand`, `TauCeti.ofReal_residueMajorant`: the split
  along the residue classes modulo `m`.
* `TauCeti.ofReal_residueMajorant_one`: the case `m = 1`.
* `TauCeti.norm_nahmSummand_le_residueMajorantSummand`: a bound for the terms with nonnegative
  exponent, uniform on a half-plane.
* `TauCeti.norm_analyticNahmSum_le_residueMajorant_one`: the bound for the Nahm sum on horizontal
  lines.
* `TauCeti.norm_analyticNahmSum_le_mul_residueMajorant`,
  `TauCeti.norm_analyticNahmSum_div_add_le_mul_residueMajorant`: the bound near a primitive `m`-th
  root of unity, and on the radial path `a / m + i t / (2π)` to `e(a / m)`.
* `TauCeti.norm_analyticNahmSum_le_residueMajorant_of_le_two`,
  `TauCeti.norm_analyticNahmSum_div_add_le_residueMajorant_of_le_two`: the same bounds with the
  constant `1` for `m ≤ 2`.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, arXiv:1812.07690,
  §4.1, the proof of Lemma 2.1, and §4.3, equations (24) and (25).
-/

public section

open Complex Matrix
open scoped Real

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The Nahm datum `(A, (A s + B) / m, 0)` which describes the quadratic exponent of `D` on the
residue class of `s` modulo `m`. -/
@[expose, simps -fullyApplied]
noncomputable def NahmDatum.residue (D : NahmDatum ℝ ι) (m : ℕ) (s : ι → ℕ) : NahmDatum ℝ ι where
  A := D.A
  B := (m : ℝ)⁻¹ • (D.A *ᵥ (fun i ↦ (s i : ℝ)) + D.B)
  C := 0
  posDef := D.posDef

/-- The term of index `n` of the residue majorant: `exp(-t Q(n)) / ∏ i, (q; q)_{⌊n i / m⌋}` with
`q = exp(-m² t)`. -/
noncomputable def residueMajorantSummand (D : NahmDatum ℝ ι) (m : ℕ) (n : ι → ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t * quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)) /
    ∏ i, qPochhammer (Real.exp (-(m ^ 2 * t))) (Real.exp (-(m ^ 2 * t))) (n i / m)

theorem residueMajorantSummand_def (D : NahmDatum ℝ ι) (m : ℕ) (n : ι → ℕ) (t : ℝ) :
    residueMajorantSummand D m n t =
      Real.exp (-t * quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)) /
        ∏ i, qPochhammer (Real.exp (-(m ^ 2 * t))) (Real.exp (-(m ^ 2 * t))) (n i / m) :=
  (rfl)

/-- The *residue majorant* `M_{A,B,C;m}(t) = ∑_{n ∈ ℕ^ι} exp(-t Q(n)) / ∏ i, (q; q)_{⌊n i / m⌋}`
of a real analytic Nahm datum, with `q = exp(-m² t)`. It converges for `0 < t`
(`TauCeti.summable_residueMajorantSummand`). -/
noncomputable def residueMajorant (D : NahmDatum ℝ ι) (m : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ι → ℕ, residueMajorantSummand D m n t

theorem residueMajorant_def (D : NahmDatum ℝ ι) (m : ℕ) (t : ℝ) :
    residueMajorant D m t = ∑' n : ι → ℕ, residueMajorantSummand D m n t :=
  (rfl)

/-- The terms of the residue majorant are positive. -/
theorem residueMajorantSummand_pos (D : NahmDatum ℝ ι) (m : ℕ) (n : ι → ℕ) {t : ℝ} (ht : 0 < t) :
    0 < residueMajorantSummand D m n t := by
  rw [residueMajorantSummand_def]
  refine div_pos (Real.exp_pos _) (Finset.prod_pos fun i _ ↦ ?_)
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  · have : (0 : ℝ) < m := Nat.cast_pos.2 hm
    exact qPochhammer_exp_neg_pos (by positivity) _

/-! ### The split along residue classes -/

/-- On the imaginary axis the terms of a Nahm sum are real: at `i a / (2π)`, the term of index `n`
is `exp(-a Q(n)) / ∏ i, (q; q)_{n i}` with `q = exp(-a)`. -/
theorem nahmSummand_I_mul_ofReal_div (D : NahmDatum ℝ ι) (n : ι → ℕ) (a : ℝ) :
    nahmSummand D n (I * ((a / (2 * π) : ℝ) : ℂ)) =
      ((Real.exp (-a * quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)) /
        ∏ i, qPochhammer (Real.exp (-a)) (Real.exp (-a)) (n i) : ℝ) : ℂ) := by
  have hτ : 2 * π * I * (I * ((a / (2 * π) : ℝ) : ℂ)) = ((-a : ℝ) : ℂ) := by
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
    rw [I_sq]
    ring
  have hexp (x : ℝ) : cexp (2 * π * I * (x : ℂ) * (I * ((a / (2 * π) : ℝ) : ℂ))) =
      (Real.exp (-a * x) : ℂ) := by
    rw [mul_right_comm _ (x : ℂ), hτ, ← ofReal_mul, ofReal_exp]
  rw [nahmSummand_def, hexp, hτ, ← ofReal_exp, ofReal_div, ofReal_prod]
  simp only [← ofRealHom_eq_coe, map_qPochhammer]

/-- On the residue class of `s` modulo `m`, the terms of the residue majorant are the terms of the
Nahm sum of `D.residue m s` at `i m² t / (2π)`, up to the factor `exp(-t Q(s))`. -/
theorem ofReal_residueMajorantSummand_mul_add (D : NahmDatum ℝ ι) {m : ℕ} (l : ι → ℕ)
    (s : ι → Fin m) (t : ℝ) :
    (residueMajorantSummand D m (fun i ↦ l i * m + s i) t : ℂ) =
      (Real.exp (-t * quadraticExponent D.A D.B D.C fun i ↦ (s i : ℝ)) : ℂ) *
        nahmSummand (D.residue m fun i ↦ s i) l (I * ((m ^ 2 * t / (2 * π) : ℝ) : ℂ)) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp [residueMajorantSummand_def, nahmSummand_def]
  have hm : 0 < m := (Nat.zero_le _).trans_lt (s i₀).isLt
  have hfloor (i : ι) : (l i * m + s i) / m = l i := by
    rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (s i).isLt, add_zero]
  have hcast : (fun i ↦ ((l i * m + s i : ℕ) : ℝ)) =
      (m : ℝ) • (fun i ↦ (l i : ℝ)) + fun i ↦ ((s i : ℕ) : ℝ) := by
    ext i
    simp [mul_comm]
  have hexp : -t * quadraticExponent D.A D.B D.C (fun i ↦ ((l i * m + s i : ℕ) : ℝ)) =
      -t * quadraticExponent D.A D.B D.C (fun i ↦ ((s i : ℕ) : ℝ)) +
        -(m ^ 2 * t) * quadraticExponent (D.residue m fun i ↦ s i).A (D.residue m fun i ↦ s i).B
          (D.residue m fun i ↦ s i).C fun i ↦ (l i : ℝ) := by
    rw [hcast, quadraticExponent_smul_add D.B D.C D.isSymm]
    simp only [NahmDatum.residue_A, NahmDatum.residue_B, NahmDatum.residue_C]
    ring
  rw [nahmSummand_I_mul_ofReal_div, ← ofReal_mul, residueMajorantSummand_def, hexp, Real.exp_add,
    mul_div_assoc]
  simp only [hfloor]

private theorem im_I_mul_pos {m : ℕ} [NeZero m] {t : ℝ} (ht : 0 < t) :
    0 < (I * ((m ^ 2 * t / (2 * π) : ℝ) : ℂ)).im := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  rw [I_mul_im, ofReal_re]
  positivity

/-- **The split along the residue classes modulo `m`**, as a convergent sum: the terms of the
residue majorant sum to `∑_s exp(-t Q(s)) f_{A,(As+B)/m,0}(i m² t / (2π))`, where `s` runs over the
tuples of residues modulo `m`. -/
theorem hasSum_ofReal_residueMajorantSummand [DecidableEq ι] (D : NahmDatum ℝ ι) (m : ℕ)
    [NeZero m] {t : ℝ} (ht : 0 < t) :
    HasSum (fun n ↦ (residueMajorantSummand D m n t : ℂ)) (∑ s : ι → Fin m,
      (Real.exp (-t * quadraticExponent D.A D.B D.C fun i ↦ (s i : ℝ)) : ℂ) *
        analyticNahmSum (D.residue m fun i ↦ s i) (I * ((m ^ 2 * t / (2 * π) : ℝ) : ℂ))) := by
  let e := (Equiv.prodComm (ι → Fin m) (ι → ℕ)).trans (Nat.piDivModEquiv ι m).symm
  have he (s : ι → Fin m) (l : ι → ℕ) : (residueMajorantSummand D m (e (s, l)) t : ℂ) =
      (Real.exp (-t * quadraticExponent D.A D.B D.C fun i ↦ (s i : ℝ)) : ℂ) *
        nahmSummand (D.residue m fun i ↦ s i) l (I * ((m ^ 2 * t / (2 * π) : ℝ) : ℂ)) := by
    rw [← ofReal_residueMajorantSummand_mul_add D l s t]
    simp [e]
  have hs : Summable fun p ↦ (residueMajorantSummand D m (e p) t : ℂ) := by
    refine Complex.summable_ofReal.2 <| (summable_prod_of_nonneg fun p ↦
      (residueMajorantSummand_pos D m _ ht).le).2 ⟨fun s ↦ ?_, Summable.of_finite⟩
    rw [← Complex.summable_ofReal]
    simp only [he]
    exact (summable_nahmSummand _ (im_I_mul_pos ht)).mul_left _
  refine e.hasSum_iff.1 ((hs.hasSum_iff (f := _ ∘ e)).2 ?_)
  simp only [Function.comp_apply]
  rw [hs.tsum_prod, tsum_fintype]
  simp only [he, tsum_mul_left, analyticNahmSum_def]

/-- **The residue majorant converges** for `0 < t`. -/
theorem summable_residueMajorantSummand (D : NahmDatum ℝ ι) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun n ↦ residueMajorantSummand D m n t := by
  rcases m.eq_zero_or_pos with rfl | hm
  · refine (summable_exp_neg_quadraticExponent (D.posDef.smul ht) (t • D.B) (t * D.C)).congr
      fun n ↦ ?_
    have h := mul_quadraticExponent_sub_mul_sum D.A D.B D.C t 0 fun i ↦ (n i : ℝ)
    have h0 : (t • D.B - fun _ ↦ 0) = t • D.B := by rw [← Pi.zero_def, sub_zero]
    rw [zero_mul, sub_zero, h0] at h
    simp [residueMajorantSummand_def, ← h]
  have : NeZero m := ⟨hm.ne'⟩
  classical
  exact Complex.summable_ofReal.1 (hasSum_ofReal_residueMajorantSummand D m ht).summable

/-- The residue majorant is positive. -/
theorem residueMajorant_pos (D : NahmDatum ℝ ι) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < residueMajorant D m t :=
  (summable_residueMajorantSummand D m ht).tsum_pos
    (fun n ↦ (residueMajorantSummand_pos D m n ht).le) 0 (residueMajorantSummand_pos D m 0 ht)

/-- **The split of the residue majorant along the residue classes modulo `m`**:
`M_{A,B,C;m}(t) = ∑_s exp(-t Q(s)) f_{A,(As+B)/m,0}(i m² t / (2π))`, where `s` runs over the tuples
of residues modulo `m`. -/
theorem ofReal_residueMajorant [DecidableEq ι] (D : NahmDatum ℝ ι) (m : ℕ) [NeZero m] {t : ℝ}
    (ht : 0 < t) :
    (residueMajorant D m t : ℂ) = ∑ s : ι → Fin m,
      (Real.exp (-t * quadraticExponent D.A D.B D.C fun i ↦ (s i : ℝ)) : ℂ) *
        analyticNahmSum (D.residue m fun i ↦ s i) (I * ((m ^ 2 * t / (2 * π) : ℝ) : ℂ)) := by
  rw [residueMajorant_def, ofReal_tsum, (hasSum_ofReal_residueMajorantSummand D m ht).tsum_eq]

/-! ### The constant term, rank zero and the case `m = 1` -/

/-- A shift of the constant `C` by `u` multiplies the residue majorant by `exp(-t u)`. -/
theorem residueMajorant_mk_add (A : Matrix ι ι ℝ) (B : ι → ℝ) (C u : ℝ) (hA : A.PosDef) (m : ℕ)
    (t : ℝ) :
    residueMajorant ⟨A, B, C + u, hA⟩ m t =
      Real.exp (-t * u) * residueMajorant ⟨A, B, C, hA⟩ m t := by
  rw [residueMajorant_def, residueMajorant_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [residueMajorantSummand_def, residueMajorantSummand_def, mul_div_assoc', ← Real.exp_add,
    quadraticExponent_def, quadraticExponent_def]
  congr 2
  ring

/-- In rank zero the residue majorant is `exp(-t C)`, for every `m`. -/
@[simp]
theorem residueMajorant_of_isEmpty [IsEmpty ι] (D : NahmDatum ℝ ι) (m : ℕ) (t : ℝ) :
    residueMajorant D m t = Real.exp (-t * D.C) := by
  rw [residueMajorant_def, tsum_eq_single default fun n hn ↦ (hn (Subsingleton.elim _ _)).elim]
  simp [residueMajorantSummand_def]

/-- For `m = 1` the residue majorant is the value of the Nahm sum at `i t / (2π)`. -/
theorem ofReal_residueMajorant_one (D : NahmDatum ℝ ι) (t : ℝ) :
    (residueMajorant D 1 t : ℂ) = analyticNahmSum D (I * ((t / (2 * π) : ℝ) : ℂ)) := by
  rw [residueMajorant_def, analyticNahmSum_def, ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [nahmSummand_I_mul_ofReal_div, residueMajorantSummand_def]
  simp

/-! ### Bounds for the Nahm sum -/

/-- If the finite Euler products at `q = e(τ)` are bounded below by `c > 0` times those of the
residue majorant, then the Nahm sum at `τ` is bounded by `c⁻¹ ^ N` times the residue majorant at
`t = 2π Im τ`, where `N` is the rank. -/
private theorem norm_analyticNahmSum_le_of_le_norm_qPochhammer (D : NahmDatum ℝ ι) (m : ℕ)
    {τ : ℂ} (hτ : 0 < τ.im) {c : ℝ} (hc : 0 < c)
    (h : ∀ n, c * qPochhammer (Real.exp (-(m ^ 2 * (2 * π * τ.im))))
      (Real.exp (-(m ^ 2 * (2 * π * τ.im)))) (n / m) ≤
        ‖qPochhammer (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ)) n‖) :
    ‖analyticNahmSum D τ‖ ≤ c⁻¹ ^ Fintype.card ι * residueMajorant D m (2 * π * τ.im) := by
  have ht : 0 < 2 * π * τ.im := by positivity
  rw [analyticNahmSum_def, residueMajorant_def, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm (summable_norm_nahmSummand D hτ)).trans <|
    (summable_norm_nahmSummand D hτ).tsum_le_tsum (fun n ↦ ?_)
      ((summable_residueMajorantSummand D m ht).mul_left _)
  -- The positivity of the Euler product comes from `residueMajorantSummand_pos`, which, unlike
  -- `qPochhammer_exp_neg_pos`, also covers `m = 0`.
  have hP := (div_pos_iff_of_pos_left (Real.exp_pos _)).1 (residueMajorantSummand_pos D m n ht)
  have hx₁ : Real.exp (-(m ^ 2 * (2 * π * τ.im))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  rw [norm_nahmSummand, residueMajorantSummand_def, inv_pow, inv_mul_eq_div, div_div]
  refine div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos hP (pow_pos hc _)) ?_
  rw [← Finset.card_univ, Finset.prod_mul_pow_card]
  exact Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg
    (qPochhammer_nonneg hx₁ (Real.exp_pos _).le hx₁ _) hc.le)
    fun i _ ↦ (mul_comm _ _).trans_le (h (n i))

/-- **A bound high in the upper half-plane.** If the quadratic exponent is nonnegative at `n`, then
the term of index `n` of the Nahm sum is bounded, on the whole half-plane `t ≤ 2π Im τ`, by the term
of the residue majorant for `m = 1` at `t`. -/
theorem norm_nahmSummand_le_residueMajorantSummand (D : NahmDatum ℝ ι) {n : ι → ℕ}
    (hn : 0 ≤ quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)) {t : ℝ} (ht : 0 < t) {τ : ℂ}
    (hτ : t ≤ 2 * π * τ.im) : ‖nahmSummand D n τ‖ ≤ residueMajorantSummand D 1 n t := by
  have hq : ‖cexp (2 * π * I * τ)‖ ≤ Real.exp (-t) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    simpa using hτ
  have hρ : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 ht.le)
  rw [norm_nahmSummand, residueMajorantSummand_def]
  simp only [Nat.cast_one, one_pow, one_mul, Nat.div_one]
  exact div_le_div₀ (Real.exp_pos _).le (by gcongr)
    (Finset.prod_pos fun i _ ↦ qPochhammer_exp_neg_pos ht _)
    (Finset.prod_le_prod₀ (fun i _ ↦ (qPochhammer_exp_neg_pos ht _).le) fun i _ ↦
      qPochhammer_le_norm_of_norm_le hq hρ hq hρ (n i))

/-- **The Nahm sum on a horizontal line** is bounded by its value on the imaginary axis, which is
the residue majorant for `m = 1`: `‖f(x + i y)‖ ≤ f(i y)`. -/
theorem norm_analyticNahmSum_le_residueMajorant_one (D : NahmDatum ℝ ι) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖analyticNahmSum D τ‖ ≤ residueMajorant D 1 (2 * π * τ.im) := by
  have ht : 0 < 2 * π * τ.im := by positivity
  have hq : ‖cexp (2 * π * I * τ)‖ = Real.exp (-(2 * π * τ.im)) := by
    rw [Complex.norm_exp]
    simp
  have hq₁ : Real.exp (-(2 * π * τ.im)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 ht.le)
  simpa using norm_analyticNahmSum_le_of_le_norm_qPochhammer D 1 hτ one_pos fun n ↦ by
    simpa only [Nat.cast_one, one_pow, one_mul, Nat.div_one] using
      qPochhammer_le_norm_of_norm_le hq.le hq₁ hq.le hq₁ n

/-- The comparison of `norm_analyticNahmSum_le_of_le_norm_qPochhammer` in terms of the root
`ζ = e(Re τ)` and `x = exp(-2π Im τ)`, for which `e(τ) = ζ x` and `x ^ m² = exp(-m² t)` with
`t = 2π Im τ`. -/
private theorem norm_analyticNahmSum_le_of_le_norm_qPochhammer_mul (D : NahmDatum ℝ ι) (m : ℕ)
    {τ : ℂ} (hτ : 0 < τ.im) {c : ℝ} (hc : 0 < c)
    (h : ∀ n, c * qPochhammer (Real.exp (-(2 * π * τ.im)) ^ m ^ 2)
      (Real.exp (-(2 * π * τ.im)) ^ m ^ 2) (n / m) ≤
        ‖qPochhammer (cexp (2 * π * I * τ.re) * Real.exp (-(2 * π * τ.im)))
          (cexp (2 * π * I * τ.re) * Real.exp (-(2 * π * τ.im))) n‖) :
    ‖analyticNahmSum D τ‖ ≤ c⁻¹ ^ Fintype.card ι * residueMajorant D m (2 * π * τ.im) := by
  have hx : Real.exp (-(2 * π * τ.im)) ^ m ^ 2 = Real.exp (-(m ^ 2 * (2 * π * τ.im))) := by
    rw [← Real.exp_natCast_mul]
    push_cast
    ring_nf
  refine norm_analyticNahmSum_le_of_le_norm_qPochhammer D m hτ hc fun n ↦ ?_
  rw [Complex.exp_two_pi_mul_I_mul_eq_exp_re_mul_exp_im, ← hx]
  exact h n

/-- **The Nahm sum near a root of unity.** Let `τ` lie in the upper half-plane, with
`e(Re τ) = exp(2πi Re τ)` a primitive `m`-th root of unity. Then the Nahm sum of a datum of rank
`N` is bounded by the residue majorant at `t = 2π Im τ`:

`‖f(τ)‖ ≤ (exp(m²) m ^ m) ^ N M_{A,B,C;m}(t)`.

The constant is `c_m ^ (-N)` for the constant `c_m = exp(-m²) / m ^ m` of
`IsPrimitiveRoot.exp_neg_div_mul_qPochhammer_le_norm`. It depends only on `m` and `N`, not on the
root, on `t` or on the datum. -/
theorem norm_analyticNahmSum_le_mul_residueMajorant (D : NahmDatum ℝ ι) {m : ℕ} (hm : m ≠ 0)
    {τ : ℂ} (hτ : 0 < τ.im) (hζ : IsPrimitiveRoot (cexp (2 * π * I * τ.re)) m) :
    ‖analyticNahmSum D τ‖ ≤
      (Real.exp (m ^ 2) * m ^ m) ^ Fintype.card ι * residueMajorant D m (2 * π * τ.im) := by
  have hc : 0 < Real.exp (-m ^ 2) / m ^ m := by
    have : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
    positivity
  have h := norm_analyticNahmSum_le_of_le_norm_qPochhammer_mul D m hτ hc fun n ↦
    hζ.exp_neg_div_mul_qPochhammer_le_norm hm (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) n
  rwa [inv_div, Real.exp_neg, div_inv_eq_mul, mul_comm (m ^ m : ℝ)] at h

/-- **The Nahm sum near `±1`.** For `m ≤ 2` the bound `‖f(τ)‖ ≤ M_{A,B,C;m}(2π Im τ)` near a
primitive `m`-th root of unity `e(Re τ)` holds with the constant `1`. -/
theorem norm_analyticNahmSum_le_residueMajorant_of_le_two (D : NahmDatum ℝ ι) {m : ℕ}
    (hm : m ≠ 0) (hm₂ : m ≤ 2) {τ : ℂ} (hτ : 0 < τ.im)
    (hζ : IsPrimitiveRoot (cexp (2 * π * I * τ.re)) m) :
    ‖analyticNahmSum D τ‖ ≤ residueMajorant D m (2 * π * τ.im) := by
  simpa using norm_analyticNahmSum_le_of_le_norm_qPochhammer_mul D m hτ one_pos fun n ↦ by
    rw [one_mul]
    exact hζ.qPochhammer_le_norm_of_le_two hm hm₂ (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) n

/-- On the radial path `τ = a / m + i t / (2π)`, with `a` coprime to `m ≠ 0` and `t > 0`, the point
`τ` lies in the upper half-plane, `2π Im τ = t`, and `e(Re τ)` is a primitive `m`-th root of
unity. -/
private theorem radialPath_facts {a : ℤ} {m : ℕ} (hm : m ≠ 0) (ha : IsCoprime a m) {t : ℝ}
    (ht : 0 < t) :
    0 < ((a / m : ℝ) + I * ((t / (2 * π) : ℝ) : ℂ)).im ∧
      2 * π * ((a / m : ℝ) + I * ((t / (2 * π) : ℝ) : ℂ)).im = t ∧
      IsPrimitiveRoot (cexp (2 * π * I * ((a / m : ℝ) + I * ((t / (2 * π) : ℝ) : ℂ)).re)) m := by
  have hre : ((a / m : ℝ) + I * ((t / (2 * π) : ℝ) : ℂ)).re = a / m := by
    rw [add_re, ofReal_re, I_mul_re, ofReal_im, neg_zero, add_zero]
  have him : ((a / m : ℝ) + I * ((t / (2 * π) : ℝ) : ℂ)).im = t / (2 * π) := by
    rw [add_im, ofReal_im, I_mul_im, ofReal_re, zero_add]
  refine ⟨by rw [him]; positivity, by rw [him]; field_simp, ?_⟩
  rw [hre]
  push_cast
  exact Complex.isPrimitiveRoot_exp_of_isCoprime a m hm ha

/-- **The Nahm sum on the radial path to `e(a / m)`.** For `a` coprime to `m ≠ 0` and `t > 0`,

`‖f(a / m + i t / (2π))‖ ≤ (exp(m²) m ^ m) ^ N M_{A,B,C;m}(t)`. -/
theorem norm_analyticNahmSum_div_add_le_mul_residueMajorant (D : NahmDatum ℝ ι) {a : ℤ} {m : ℕ}
    (hm : m ≠ 0) (ha : IsCoprime a m) {t : ℝ} (ht : 0 < t) :
    ‖analyticNahmSum D ((a / m : ℝ) + I * ((t / (2 * π) : ℝ) : ℂ))‖ ≤
      (Real.exp (m ^ 2) * m ^ m) ^ Fintype.card ι * residueMajorant D m t := by
  obtain ⟨hτ, h2π, hζ⟩ := radialPath_facts hm ha ht
  have := norm_analyticNahmSum_le_mul_residueMajorant D hm hτ hζ
  rwa [h2π] at this

/-- **The Nahm sum on the radial path to `±1`.** For `m ≤ 2`, `a` coprime to `m ≠ 0` and `t > 0`,
the bound `‖f(a / m + i t / (2π))‖ ≤ M_{A,B,C;m}(t)` holds with the constant `1`. -/
theorem norm_analyticNahmSum_div_add_le_residueMajorant_of_le_two (D : NahmDatum ℝ ι) {a : ℤ}
    {m : ℕ} (hm : m ≠ 0) (hm₂ : m ≤ 2) (ha : IsCoprime a m) {t : ℝ} (ht : 0 < t) :
    ‖analyticNahmSum D ((a / m : ℝ) + I * ((t / (2 * π) : ℝ) : ℂ))‖ ≤ residueMajorant D m t := by
  obtain ⟨hτ, h2π, hζ⟩ := radialPath_facts hm ha ht
  have := norm_analyticNahmSum_le_residueMajorant_of_le_two D hm hm₂ hτ hζ
  rwa [h2π] at this

end TauCeti
