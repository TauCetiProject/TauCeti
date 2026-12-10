/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# The Mahler measure of a polynomial in several variables

For `P ∈ ℂ[xᵢ : i ∈ σ]` with `σ` finite, the logarithmic Mahler measure is
`m(P) = ∫_{[0,1]^σ} log ‖P(e^{2πi t})‖ dt`, where `e^{2πi t}` is the point of the unit torus with
coordinates `e^{2πi tᵢ}`, and the Mahler measure is `M(P) = e^{m(P)}` for `P ≠ 0`, with
`M(0) = 0` as in Mathlib's one-variable `Polynomial.mahlerMeasure`. The logarithmic measure of
`0` is the junk value `0`, since the integrand is `log 0 = 0`.

## Main definitions

* `MvPolynomial.torusPoint t`: the point `(e^{2πi tᵢ})ᵢ` of the unit torus.
* `MvPolynomial.logMahlerMeasure P`: the integral `m(P)`.
* `MvPolynomial.mahlerMeasure P`: `M(P) = e^{m(P)}` for `P ≠ 0`, and `M(0) = 0`.

## Main results

* `MvPolynomial.volume_setOf_eval_torusPoint_eq_zero`: for `P ≠ 0`, the set of `t : σ → ℝ` with
  `P(e^{2πi t}) = 0` is a Lebesgue null set.
* `MvPolynomial.integrableOn_log_norm_eval_torusPoint`: `t ↦ log ‖P(e^{2πi t})‖` is integrable on
  `[0,1]^σ`, so the integral defining `m(P)` converges.
* `MvPolynomial.logMahlerMeasure_mul_eq_add_logMahlerMeasure`, `MvPolynomial.mahlerMeasure_mul`:
  `m(PQ) = m(P) + m(Q)` for `PQ ≠ 0`, and `M(PQ) = M(P) M(Q)` for all `P, Q`.
* `MvPolynomial.logMahlerMeasure_eq_polynomial`: in one variable, `m` and `M` are Mathlib's
  `Polynomial.logMahlerMeasure` and `Polynomial.mahlerMeasure`.

## Implementation notes

The null set and the integrability are proved together by induction on the number of variables:
splitting off the first variable, a slice of `P` at a torus point where the leading coefficient
`c` does not vanish is a nonzero one-variable polynomial, with countably many zeros on the circle
and with logarithmic Mahler measure at least `log ‖c‖` by Jensen's formula
(`Polynomial.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots`); from above, `‖P‖` is at
most the sum of the norms of its coefficients on the torus.

## References

* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, Cambridge University Press,
  2020, §3.1, (3.1), p. 30, and Proposition 3.1, p. 31.

The proofs are adapted from B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>),
file `POLY/IntegerPolynomial/SeveralVariables.lean`.
-/

public section

open MeasureTheory

namespace MvPolynomial

/-! ### One variable on the circle -/

/-- The point `e^{2πi s}` of the unit circle. -/
private noncomputable def circlePoint (s : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * s)

private theorem norm_circlePoint (s : ℝ) : ‖circlePoint s‖ = 1 := by
  have h : (2 * Real.pi * Complex.I * s : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [circlePoint, h]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem continuous_circlePoint : Continuous circlePoint :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private theorem circleMap_two_pi_mul (s : ℝ) :
    circleMap 0 1 (2 * Real.pi * s) = circlePoint s := by
  rw [circleMap_zero, circlePoint, Complex.ofReal_one, one_mul]
  congr 1
  push_cast
  ring

private theorem integrableOn_log_norm_eval_circlePoint (Q : Polynomial ℂ) :
    IntegrableOn (fun s ↦ Real.log ‖Q.eval (circlePoint s)‖) (Set.Icc 0 1) := by
  have h := (Polynomial.intervalIntegrable_mahlerMeasure (p := Q)).comp_mul_left
    (c := 2 * Real.pi)
  rw [zero_div, div_self (by positivity)] at h
  rw [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le
    zero_le_one]
  simpa only [circleMap_two_pi_mul] using h

private theorem integral_log_norm_eval_circlePoint (Q : Polynomial ℂ) :
    ∫ s in Set.Icc (0 : ℝ) 1, Real.log ‖Q.eval (circlePoint s)‖ = Q.logMahlerMeasure := by
  simp_rw [← circleMap_two_pi_mul]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun θ ↦ Real.log ‖Q.eval (circleMap 0 1 θ)‖)
      (by positivity), mul_zero, mul_one, Polynomial.logMahlerMeasure_def,
    Real.circleAverage_def, smul_eq_mul]

/-- On the circle, if `‖Q‖ ≤ C`, then `∫ |log ‖Q‖| ≤ 2 log⁺ C - log ‖a‖`, where `a` is the
leading coefficient of `Q`: from above `log ‖Q‖ ≤ log⁺ C`, and Jensen's formula gives
`∫ log ‖Q‖ ≥ log ‖a‖`. -/
private theorem integral_norm_log_norm_eval_circlePoint_le {Q : Polynomial ℂ} {C : ℝ}
    (hQ : ∀ s, ‖Q.eval (circlePoint s)‖ ≤ C) :
    ∫ s in Set.Icc (0 : ℝ) 1, ‖Real.log ‖Q.eval (circlePoint s)‖‖ ≤
      2 * Real.posLog C - Real.log ‖Q.leadingCoeff‖ := by
  have hint := integrableOn_log_norm_eval_circlePoint Q
  have hle (s : ℝ) : ‖Real.log ‖Q.eval (circlePoint s)‖‖ ≤
      2 * Real.posLog C - Real.log ‖Q.eval (circlePoint s)‖ := by
    have h1 := Real.half_mul_log_add_log_abs (x := ‖Q.eval (circlePoint s)‖)
    have h2 := Real.posLog_le_posLog ((neg_nonpos.mpr zero_le_one).trans (norm_nonneg _)) (hQ s)
    rw [Real.norm_eq_abs]
    linarith
  have hjensen : Real.log ‖Q.leadingCoeff‖ ≤ Q.logMahlerMeasure := by
    rw [Polynomial.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots]
    refine le_add_of_nonneg_right (Multiset.sum_nonneg fun x hx ↦ ?_)
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx
    exact Real.posLog_nonneg
  calc ∫ s in Set.Icc (0 : ℝ) 1, ‖Real.log ‖Q.eval (circlePoint s)‖‖
      ≤ ∫ s in Set.Icc (0 : ℝ) 1, (2 * Real.posLog C - Real.log ‖Q.eval (circlePoint s)‖) :=
        integral_mono hint.norm ((integrable_const _).sub hint) hle
    _ = 2 * Real.posLog C - Q.logMahlerMeasure := by
        rw [integral_sub (integrable_const _) hint, integral_const,
          integral_log_norm_eval_circlePoint]
        simp
    _ ≤ _ := by linarith

private theorem countable_setOf_eval_circlePoint_eq_zero {Q : Polynomial ℂ} (hQ : Q ≠ 0) :
    {s : ℝ | Q.eval (circlePoint s) = 0}.Countable := by
  have hsub : {s : ℝ | Q.eval (circlePoint s) = 0} ⊆
      ⋃ z ∈ Q.roots.toFinset, {s | circlePoint s = z} := by
    intro s hs
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Multiset.mem_toFinset, exists_prop,
      exists_eq_right']
    exact (Polynomial.mem_roots hQ).mpr hs
  refine (Set.Countable.biUnion Q.roots.toFinset.countable_toSet fun z _ ↦ ?_).mono hsub
  by_cases h : ∃ s₀, circlePoint s₀ = z
  · obtain ⟨s₀, rfl⟩ := h
    refine (Set.countable_range fun n : ℤ ↦ s₀ + n).mono fun s hs ↦ ?_
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hs
    refine ⟨n, ?_⟩
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : ((s₀ + n : ℝ) : ℂ) = s := by
      apply mul_left_cancel₀ h2
      push_cast
      linear_combination -hn
    exact_mod_cast this
  · simp only [not_exists] at h
    simp [h]

/-! ### The torus point -/

variable {σ : Type*}

/-- The point `(e^{2πi tᵢ})_{i ∈ σ}` of the unit torus in `ℂ^σ`. -/
noncomputable def torusPoint (t : σ → ℝ) : σ → ℂ :=
  fun i ↦ Complex.exp (2 * Real.pi * Complex.I * t i)

/-- The coordinates of `torusPoint t` are `e^{2πi tᵢ}`. -/
theorem torusPoint_apply (t : σ → ℝ) (i : σ) :
    torusPoint t i = Complex.exp (2 * Real.pi * Complex.I * t i) :=
  (rfl)

/-- For `σ = Fin n`, `torusPoint t` is Mathlib's `torusMap` with centre `0` and radii `1` at the
angles `2π tᵢ`. -/
theorem torusPoint_eq_torusMap {n : ℕ} (t : Fin n → ℝ) :
    torusPoint t = torusMap 0 (fun _ ↦ 1) (fun i ↦ 2 * Real.pi * t i) := by
  ext i
  simp only [torusPoint_apply, torusMap, Pi.zero_apply, zero_add, Complex.ofReal_one, one_mul]
  congr 1
  push_cast
  ring

private theorem torusPoint_apply_eq_circlePoint (t : σ → ℝ) (i : σ) :
    torusPoint t i = circlePoint (t i) := by
  rw [torusPoint_apply, circlePoint]

/-- On the unit torus, `‖P‖` is at most the sum of the norms of the coefficients of `P`. -/
private theorem norm_eval_torusPoint_le (P : MvPolynomial σ ℂ) (t : σ → ℝ) :
    ‖eval (torusPoint t) P‖ ≤ ∑ d ∈ P.support, ‖P.coeff d‖ := by
  rw [eval_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [norm_mul, norm_prod]
  simp [norm_pow, torusPoint_apply_eq_circlePoint, norm_circlePoint]

private theorem continuous_eval_torusPoint (P : MvPolynomial σ ℂ) :
    Continuous fun t : σ → ℝ ↦ eval (torusPoint t) P :=
  (continuous_eval P).comp (continuous_pi fun i ↦ continuous_circlePoint.comp (continuous_apply i))

private theorem measurable_log_norm_eval_torusPoint {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Measurable fun t : Fin n → ℝ ↦ Real.log ‖eval (torusPoint t) P‖ :=
  Real.measurable_log.comp (continuous_eval_torusPoint P).norm.measurable

private theorem torusPoint_cons {n : ℕ} (s : ℝ) (t : Fin n → ℝ) :
    torusPoint (Fin.cons s t : Fin (n + 1) → ℝ) = Fin.cons (circlePoint s) (torusPoint t) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [Fin.cons_zero, torusPoint_apply_eq_circlePoint, Fin.cons_zero]
  · rw [Fin.cons_succ, torusPoint_apply_eq_circlePoint, Fin.cons_succ,
      torusPoint_apply_eq_circlePoint]

private theorem volume_cube_lt_top (ι : Type*) [Fintype ι] :
    volume (Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1) < ⊤ :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top

/-! ### Null set and integrability -/

/-- Evaluating `P` at the torus point of `(s, y)` evaluates the one-variable slice of `P` at
`y` at the circle point of `s`. -/
private theorem eval_torusPoint_cons {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) (s : ℝ)
    (y : Fin n → ℝ) :
    eval (torusPoint (Fin.cons s y : Fin (n + 1) → ℝ)) P =
      ((finSuccEquiv ℂ n P).map (eval (torusPoint y))).eval (circlePoint s) := by
  rw [torusPoint_cons, eval_eq_eval_mv_eval']

/-- Where the leading coefficient `a` of `P` in the first variable does not vanish, the slice of
`P` is nonzero with leading coefficient the value of `a`. -/
private theorem leadingCoeff_map_eval_torusPoint {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    {y : Fin n → ℝ} (hy : eval (torusPoint y) (finSuccEquiv ℂ n P).leadingCoeff ≠ 0) :
    ((finSuccEquiv ℂ n P).map (eval (torusPoint y))).leadingCoeff =
        eval (torusPoint y) (finSuccEquiv ℂ n P).leadingCoeff ∧
      (finSuccEquiv ℂ n P).map (eval (torusPoint y)) ≠ 0 := by
  have h := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (eval (torusPoint y)) hy
  refine ⟨h, fun h0 ↦ hy ?_⟩
  rw [← h, h0, Polynomial.leadingCoeff_zero]

/-- Splitting off the first coordinate of `ℝ^(n+1)` preserves volume. -/
private theorem measurePreserving_cons (n : ℕ) :
    MeasurePreserving (fun x : ℝ × (Fin n → ℝ) ↦ (Fin.cons x.1 x.2 : Fin (n + 1) → ℝ))
      (volume.prod volume) volume := by
  have hem := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm _
  convert hem using 1
  funext x
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- The induction step for the null set: if the leading coefficient of `P` in the first variable
vanishes only on a null set of the torus, so does `P`. -/
private theorem volume_setOf_eval_eq_zero_succ {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (ih_b : volume {t : Fin n → ℝ |
      eval (torusPoint t) (finSuccEquiv ℂ n P).leadingCoeff = 0} = 0) :
    volume {t : Fin (n + 1) → ℝ | eval (torusPoint t) P = 0} = 0 := by
  have hem := measurePreserving_cons n
  have hZ : MeasurableSet {t : Fin (n + 1) → ℝ | eval (torusPoint t) P = 0} :=
    (isClosed_eq (continuous_eval_torusPoint P) continuous_const).measurableSet
  rw [← hem.measure_preimage hZ.nullMeasurableSet, Measure.prod_apply_symm (hem.measurable hZ)]
  refine (lintegral_congr_ae ((measure_eq_zero_iff_ae_notMem.mp ih_b).mono fun y hy ↦ ?_)).trans
    lintegral_zero
  have hset : (fun s ↦ (s, y)) ⁻¹' ((fun x : ℝ × (Fin n → ℝ) ↦
        (Fin.cons x.1 x.2 : Fin (n + 1) → ℝ)) ⁻¹' {t | eval (torusPoint t) P = 0}) =
      {s : ℝ | ((finSuccEquiv ℂ n P).map (eval (torusPoint y))).eval (circlePoint s) = 0} := by
    ext s
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, eval_torusPoint_cons]
  rw [hset]
  exact (countable_setOf_eval_circlePoint_eq_zero
    (leadingCoeff_map_eval_torusPoint P hy).2).measure_zero _

/-- The induction step for integrability: if the leading coefficient `a` of `P` in the first
variable has a null zero set on the torus and integrable `log ‖a‖`, then `log ‖P‖` is
integrable. -/
private theorem integrableOn_log_norm_eval_succ {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (ih_b : volume {t : Fin n → ℝ |
      eval (torusPoint t) (finSuccEquiv ℂ n P).leadingCoeff = 0} = 0)
    (ih_a : IntegrableOn (fun t ↦ Real.log ‖eval (torusPoint t) (finSuccEquiv ℂ n P).leadingCoeff‖)
      (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)) :
    IntegrableOn (fun t ↦ Real.log ‖eval (torusPoint t) P‖)
      (Set.univ.pi fun _ : Fin (n + 1) ↦ Set.Icc (0 : ℝ) 1) := by
  set e := fun x : ℝ × (Fin n → ℝ) ↦ (Fin.cons x.1 x.2 : Fin (n + 1) → ℝ)
  set Q : (Fin n → ℝ) → Polynomial ℂ := fun y ↦ (finSuccEquiv ℂ n P).map (eval (torusPoint y))
  have hem : MeasurePreserving e (volume.prod volume) volume := measurePreserving_cons n
  have heq : e = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm := by
    funext x
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hemb : MeasurableEmbedding e := heq ▸ MeasurableEquiv.measurableEmbedding _
  rw [← hem.integrableOn_comp_preimage hemb]
  have hpre : e ⁻¹' (Set.univ.pi fun _ : Fin (n + 1) ↦ Set.Icc (0 : ℝ) 1) =
      Set.Icc 0 1 ×ˢ Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1 := by
    ext ⟨s, y⟩
    simp only [e, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, Fin.forall_fin_succ,
      Fin.cons_zero, Fin.cons_succ]
  set G : ℝ × (Fin n → ℝ) → ℝ := (fun t ↦ Real.log ‖eval (torusPoint t) P‖) ∘ e with hG
  have hGeval (s : ℝ) (y : Fin n → ℝ) : G (s, y) = Real.log ‖(Q y).eval (circlePoint s)‖ := by
    rw [hG, Function.comp_apply, eval_torusPoint_cons]
  have hGm : StronglyMeasurable G :=
    ((measurable_log_norm_eval_torusPoint P).comp hemb.measurable).stronglyMeasurable
  rw [hpre, IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff' hGm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
  · simpa only [hGeval, IntegrableOn] using integrableOn_log_norm_eval_circlePoint (Q y)
  set S := ∑ d ∈ P.support, ‖P.coeff d‖
  have : IsFiniteMeasure (volume.restrict (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (volume_cube_lt_top _).ne
  refine Integrable.mono' ((integrable_const (2 * Real.posLog S)).sub ih_a)
    (hGm.norm.integral_prod_left').aestronglyMeasurable
    (ae_restrict_of_ae ((measure_eq_zero_iff_ae_notMem.mp ih_b).mono fun y hy ↦ ?_))
  obtain ⟨hlc, -⟩ := leadingCoeff_map_eval_torusPoint P hy
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), Pi.sub_apply, ← hlc]
  simpa only [hGeval] using integral_norm_log_norm_eval_circlePoint_le (Q := Q y) (C := S)
    fun s ↦ by
      have h := norm_eval_torusPoint_le P (Fin.cons s y)
      rwa [eval_torusPoint_cons] at h

/-- For nonzero `P ∈ ℂ[x_0, …, x_{n-1}]`, the zero set of `t ↦ P(e^{2πi t})` is a null set and
`t ↦ log ‖P(e^{2πi t})‖` is integrable on `[0,1]^n`. -/
private theorem volume_setOf_eval_eq_zero_and_integrableOn_fin (n : ℕ)
    (P : MvPolynomial (Fin n) ℂ) (hP : P ≠ 0) :
    volume {t : Fin n → ℝ | eval (torusPoint t) P = 0} = 0 ∧
    IntegrableOn (fun t ↦ Real.log ‖eval (torusPoint t) P‖)
      (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
  induction n with
  | zero =>
    have hc (t : Fin 0 → ℝ) : eval (torusPoint t) P = P.coeff 0 := by
      rw [P.eq_C_of_isEmpty, eval_C, coeff_zero_C]
    have hc0 : P.coeff 0 ≠ 0 := fun h ↦ hP (by rw [P.eq_C_of_isEmpty, h, map_zero])
    simp only [hc, hc0, Set.ofPred_false, measure_empty, true_and]
    exact integrableOn_const (volume_cube_lt_top _).ne
  | succ n ih =>
    have ha0 : (finSuccEquiv ℂ n P).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr
        ((map_ne_zero_iff _ (finSuccEquiv ℂ n).injective).mpr hP)
    obtain ⟨ih_b, ih_a⟩ := ih _ ha0
    exact ⟨volume_setOf_eval_eq_zero_succ P ih_b, integrableOn_log_norm_eval_succ P ih_b ih_a⟩

variable [Fintype σ]

/-- For nonzero `P ∈ ℂ[xᵢ : i ∈ σ]`, the zero set of `t ↦ P(e^{2πi t})` is a null set and
`t ↦ log ‖P(e^{2πi t})‖` is integrable on `[0,1]^σ`. -/
private theorem volume_setOf_eval_eq_zero_and_integrableOn {P : MvPolynomial σ ℂ} (hP : P ≠ 0) :
    volume {t : σ → ℝ | eval (torusPoint t) P = 0} = 0 ∧
    IntegrableOn (fun t ↦ Real.log ‖eval (torusPoint t) P‖)
      (Set.univ.pi fun _ : σ ↦ Set.Icc (0 : ℝ) 1) := by
  set e := Fintype.equivFin σ
  have hP' : rename e P ≠ 0 := (rename_injective e e.injective).ne_iff.mpr hP
  obtain ⟨hb, ha⟩ := volume_setOf_eval_eq_zero_and_integrableOn_fin _ _ hP'
  set φ := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card σ) ↦ ℝ) e with hφ
  have hφm : MeasurePreserving φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card σ) ↦ ℝ) e
  have hφapp (t : σ → ℝ) (i : σ) : φ t (e i) = t i := by
    rw [hφ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  have heval (t : σ → ℝ) : eval (torusPoint (φ t)) (rename e P) = eval (torusPoint t) P := by
    have hcomp : torusPoint (φ t) ∘ e = torusPoint t := by
      funext i
      rw [Function.comp_apply, torusPoint_apply, torusPoint_apply, hφapp]
    rw [eval_rename, hcomp]
  constructor
  · have hZ : MeasurableSet {u : Fin (Fintype.card σ) → ℝ |
        eval (torusPoint u) (rename e P) = 0} :=
      (isClosed_eq (continuous_eval_torusPoint _) continuous_const).measurableSet
    rw [← hφm.measure_preimage hZ.nullMeasurableSet] at hb
    simpa only [Set.preimage, Set.mem_ofPred_eq, heval] using hb
  · have hpre : φ ⁻¹' (Set.univ.pi fun _ : Fin (Fintype.card σ) ↦ Set.Icc (0 : ℝ) 1) =
        Set.univ.pi fun _ : σ ↦ Set.Icc (0 : ℝ) 1 := by
      ext t
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      rw [← e.forall_congr_right]
      simp only [hφapp]
    rw [← hφm.integrableOn_comp_preimage φ.measurableEmbedding, hpre] at ha
    simpa only [Function.comp_def, heval] using ha

/-- **Zeros on the torus**: for `P ≠ 0`, the set of `t : σ → ℝ` with `P(e^{2πi t}) = 0` is a
Lebesgue null set. -/
theorem volume_setOf_eval_torusPoint_eq_zero {P : MvPolynomial σ ℂ} (hP : P ≠ 0) :
    volume {t : σ → ℝ | eval (torusPoint t) P = 0} = 0 :=
  (volume_setOf_eval_eq_zero_and_integrableOn hP).1

/-- **Convergence of the Mahler integral** (Brunault–Zudilin, Proposition 3.1): for every
`P ∈ ℂ[xᵢ : i ∈ σ]`, `t ↦ log ‖P(e^{2πi t})‖` is integrable on `[0,1]^σ`. For `P = 0` the
integrand is the constant `log 0 = 0`. -/
theorem integrableOn_log_norm_eval_torusPoint (P : MvPolynomial σ ℂ) :
    IntegrableOn (fun t : σ → ℝ ↦ Real.log ‖eval (torusPoint t) P‖)
      (Set.univ.pi fun _ : σ ↦ Set.Icc (0 : ℝ) 1) := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp only [map_zero, norm_zero, Real.log_zero]
    exact integrableOn_zero
  · exact (volume_setOf_eval_eq_zero_and_integrableOn hP).2

/-! ### The Mahler measure -/

/-- The **logarithmic Mahler measure** `m(P) = ∫_{[0,1]^σ} log ‖P(e^{2πi t})‖ dt` of
`P ∈ ℂ[xᵢ : i ∈ σ]` (Brunault–Zudilin, (3.1)); `m(0) = 0`. -/
noncomputable def logMahlerMeasure (P : MvPolynomial σ ℂ) : ℝ :=
  ∫ t in Set.univ.pi fun _ : σ ↦ Set.Icc (0 : ℝ) 1, Real.log ‖eval (torusPoint t) P‖

/-- The defining integral of `logMahlerMeasure`. -/
theorem logMahlerMeasure_def (P : MvPolynomial σ ℂ) :
    logMahlerMeasure P =
      ∫ t in Set.univ.pi fun _ : σ ↦ Set.Icc (0 : ℝ) 1, Real.log ‖eval (torusPoint t) P‖ :=
  (rfl)

/-- The logarithmic Mahler measure of the zero polynomial is `0`. -/
@[simp]
theorem logMahlerMeasure_zero : logMahlerMeasure (0 : MvPolynomial σ ℂ) = 0 := by
  simp [logMahlerMeasure_def]

/-- The **Mahler measure** `M(P) = e^{m(P)}` of a nonzero `P ∈ ℂ[xᵢ : i ∈ σ]`, with `M(0) = 0`
(Brunault–Zudilin, p. 30). -/
noncomputable def mahlerMeasure (P : MvPolynomial σ ℂ) : ℝ :=
  open scoped Classical in if P ≠ 0 then Real.exp (logMahlerMeasure P) else 0

/-- The Mahler measure of a nonzero polynomial is `e^{m(P)}`. -/
theorem mahlerMeasure_of_ne_zero {P : MvPolynomial σ ℂ} (hP : P ≠ 0) :
    mahlerMeasure P = Real.exp (logMahlerMeasure P) := by
  simp [mahlerMeasure, hP]

/-- The Mahler measure of the zero polynomial is `0`. -/
@[simp]
theorem mahlerMeasure_zero : mahlerMeasure (0 : MvPolynomial σ ℂ) = 0 := by
  simp [mahlerMeasure]

/-- **Additivity of `m`** (Brunault–Zudilin, p. 30): `m(PQ) = m(P) + m(Q)` for `PQ ≠ 0`. -/
theorem logMahlerMeasure_mul_eq_add_logMahlerMeasure {P Q : MvPolynomial σ ℂ}
    (hPQ : P * Q ≠ 0) :
    logMahlerMeasure (P * Q) = logMahlerMeasure P + logMahlerMeasure Q := by
  obtain ⟨hPb, hPi⟩ := volume_setOf_eval_eq_zero_and_integrableOn (left_ne_zero_of_mul hPQ)
  obtain ⟨hQb, hQi⟩ := volume_setOf_eval_eq_zero_and_integrableOn (right_ne_zero_of_mul hPQ)
  rw [logMahlerMeasure_def, logMahlerMeasure_def, logMahlerMeasure_def, ← integral_add hPi hQi]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hPb, measure_eq_zero_iff_ae_notMem.mp hQb]
    with t hPt hQt
  rw [map_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hPt) (norm_ne_zero_iff.mpr hQt)]

/-- **Multiplicativity of `M`** (Brunault–Zudilin, p. 30): `M(PQ) = M(P) M(Q)` for all
`P, Q ∈ ℂ[xᵢ : i ∈ σ]`. -/
theorem mahlerMeasure_mul (P Q : MvPolynomial σ ℂ) :
    mahlerMeasure (P * Q) = mahlerMeasure P * mahlerMeasure Q := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp
  rw [mahlerMeasure_of_ne_zero hP, mahlerMeasure_of_ne_zero hQ,
    mahlerMeasure_of_ne_zero (mul_ne_zero hP hQ),
    logMahlerMeasure_mul_eq_add_logMahlerMeasure (mul_ne_zero hP hQ), Real.exp_add]

/-- **One variable**, logarithmic form: for `σ` with a single element, `m(P)` is Mathlib's
`Polynomial.logMahlerMeasure` of `P` read through `MvPolynomial.uniqueAlgEquiv`. -/
private theorem logMahlerMeasure_eq_polynomial_logMahlerMeasure [Unique σ]
    (P : MvPolynomial σ ℂ) :
    logMahlerMeasure P = (uniqueAlgEquiv ℂ σ P).logMahlerMeasure := by
  obtain rfl : ‹Fintype σ› = Unique.fintype := Subsingleton.elim _ _
  set Q := uniqueAlgEquiv ℂ σ P with hQ
  have heval (t : σ → ℝ) : eval (torusPoint t) P = Q.eval (circlePoint (t default)) := by
    rw [hQ, Polynomial.eval, ← torusPoint_apply_eq_circlePoint, eval₂_uniqueAlgEquiv]
    rfl
  have hpre : (MeasurableEquiv.funUnique σ ℝ) ⁻¹' Set.Icc 0 1 =
      Set.univ.pi fun _ : σ ↦ Set.Icc (0 : ℝ) 1 := by
    ext t
    simp only [Set.mem_preimage, Set.mem_univ_pi, Unique.forall_iff,
      MeasurableEquiv.funUnique_apply]
  have := (volume_preserving_funUnique σ ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.funUnique σ ℝ).measurableEmbedding
    (fun s ↦ Real.log ‖Q.eval (circlePoint s)‖) (Set.Icc 0 1)
  rw [hpre] at this
  rw [logMahlerMeasure_def, ← integral_log_norm_eval_circlePoint, ← this]
  simp only [heval, MeasurableEquiv.funUnique_apply]

/-- **One variable** (Brunault–Zudilin, p. 30): for `σ` with a single element, `m` and `M` are
Mathlib's `Polynomial.logMahlerMeasure` and `Polynomial.mahlerMeasure` of `P` read through
`MvPolynomial.uniqueAlgEquiv`. -/
theorem logMahlerMeasure_eq_polynomial [Unique σ] (P : MvPolynomial σ ℂ) :
    logMahlerMeasure P = (uniqueAlgEquiv ℂ σ P).logMahlerMeasure ∧
      mahlerMeasure P = (uniqueAlgEquiv ℂ σ P).mahlerMeasure := by
  refine ⟨logMahlerMeasure_eq_polynomial_logMahlerMeasure P, ?_⟩
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  have hP' : uniqueAlgEquiv ℂ σ P ≠ 0 :=
    (map_ne_zero_iff _ (uniqueAlgEquiv ℂ σ).injective).mpr hP
  rw [mahlerMeasure_of_ne_zero hP, logMahlerMeasure_eq_polynomial_logMahlerMeasure]
  rw [Polynomial.mahlerMeasure, ite_eq_left hP']

end MvPolynomial
