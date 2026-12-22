/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.AnalyticSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.SpecialFunctions.QPochhammer.Bounds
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
* `TauCeti.norm_analyticNahmSum_le_residueMajorant_one`: the bound for the Nahm sum on horizontal
  lines.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, arXiv:1812.07690,
  §4.3, equations (24) and (25).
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

/-- **The Nahm sum on a horizontal line** is bounded by its value on the imaginary axis, which is
the residue majorant for `m = 1`: `‖f(x + i y)‖ ≤ f(i y)`. -/
theorem norm_analyticNahmSum_le_residueMajorant_one (D : NahmDatum ℝ ι) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖analyticNahmSum D τ‖ ≤ residueMajorant D 1 (2 * π * τ.im) := by
  have ht : 0 < 2 * π * τ.im := by positivity
  rw [analyticNahmSum_def, residueMajorant_def]
  refine (norm_tsum_le_tsum_norm (summable_norm_nahmSummand D hτ)).trans <|
    (summable_norm_nahmSummand D hτ).tsum_le_tsum (fun n ↦ ?_)
      (summable_residueMajorantSummand D 1 ht)
  have hq : ‖cexp (2 * π * I * τ)‖ = Real.exp (-(2 * π * τ.im)) := by
    rw [Complex.norm_exp]
    simp
  rw [norm_nahmSummand, residueMajorantSummand_def]
  simp only [Nat.cast_one, one_pow, one_mul, Nat.div_one]
  gcongr with i
  · exact Finset.prod_pos fun i _ ↦ qPochhammer_exp_neg_pos ht _
  · exact fun i _ ↦ (qPochhammer_exp_neg_pos ht _).le
  · have hq₁ : Real.exp (-(2 * π * τ.im)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 ht.le)
    exact qPochhammer_le_norm_of_norm_le hq.le hq₁ hq.le hq₁ _

end TauCeti
