/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Concentration.ConvexDistance.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.Exp.TwoSub
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic

/-!
# Talagrand's convex distance inequality

Let `P` be a product of probability measures on a finite product `∀ i, α i`, let `A` be an event of
the product, and let `d_T(x, A)` be Talagrand's convex distance (`TauCeti.convexDistance`). Then
`P(A) * E exp (d_T(X, A) ^ 2 / 4) ≤ 1`, and therefore
`P(A) * P(d_T(X, A) ≥ t) ≤ exp (-t ^ 2 / 4)` for `t ≥ 0`. The bounds do not depend on the number of
coordinates. They give concentration for functions whose oscillation is controlled by a weighted
Hamming distance with weights that may depend on the point.

The factors `α i` are arbitrary measurable spaces. The proof is Talagrand's induction on the number
of coordinates, which compares `A` with its sections `{y | (w, y) ∈ A}` and with its projection
along the first coordinate. The projection of a measurable set need not be measurable, and neither
need the convex distance be measurable. On standard Borel spaces one can use that projections
are analytic. Here the projection is replaced by the essential projection, the set of
`y` such that `(w, y) ∈ A` for a set of `w` of positive probability. It is measurable, it is
contained in the projection, and it contains almost all of almost every section, which is all that
the induction needs. The convex distances are replaced by measurable majorants, constructed along
the induction. So the exponential inequality holds even for the upper integral
(`TauCeti.exists_measurable_exp_convexDistance_sq_le`), and the tail inequality for the outer
measure.

## Main results

* `TauCeti.exists_measurable_exp_convexDistance_sq_le`: `exp (d_T(x, A) ^ 2 / 4)` has a measurable
  majorant `H` with `P(A) * ∫ H ≤ 1`.
* `TauCeti.measure_mul_lintegral_exp_convexDistance_sq_le`: the exponential form of Talagrand's
  inequality.
* `TauCeti.measure_mul_measure_le_convexDistance_le`: the tail form.
* `TauCeti.measure_le_mul_measure_add_le_le_of_forall_exists_weights`: the bound
  `P(F ≤ m) * P(F ≥ m + r) ≤ exp (-r ^ 2 / 4)` for functions `F` with point-dependent weights.

## References

* M. Ledoux, *The Concentration of Measure Phenomenon*, Mathematical Surveys and Monographs 89,
  American Mathematical Society, 2001, Theorem 4.6 and Corollary 4.7.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, Theorem 7.9.
* M. Talagrand, *Concentration of measure and isoperimetric inequalities in product spaces*,
  Publ. Math. IHÉS 81 (1995), 73–205, §4.1.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

universe v

/-! ### The exponential of the squared convex distance -/

section Pointwise

variable {ι : Type*} [Fintype ι] {α : ι → Type*}

/-- The function `exp (d_T(x, A) ^ 2 / 4)` with values in `ℝ≥0∞`; it is `∞` for `A = ∅`. -/
private noncomputable def expSq (A : Set (∀ i, α i)) (x : ∀ i, α i) : ℝ≥0∞ :=
  EReal.exp ((convexDistance A x ^ 2 / 4 : ℝ≥0∞) : EReal)

private theorem ofReal_exp_le_expSq (A : Set (∀ i, α i)) (x : ∀ i, α i) :
    ENNReal.ofReal (Real.exp ((convexDistance A x).toReal ^ 2 / 4)) ≤ expSq A x := by
  rw [← EReal.exp_coe, expSq, EReal.exp_le_exp_iff]
  have h : (convexDistance A x).toReal ^ 2 / 4 = (convexDistance A x ^ 2 / 4).toReal := by simp
  rw [h]
  generalize convexDistance A x ^ 2 / 4 = t
  obtain rfl | ht := eq_or_ne t ∞
  · simp
  · exact (EReal.coe_ennreal_toReal ht).le

private theorem expSq_anti {A B : Set (∀ i, α i)} (h : A ⊆ B) (x : ∀ i, α i) :
    expSq B x ≤ expSq A x := by
  unfold expSq
  exact EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.2
    (by gcongr; exact convexDistance_anti h x))

private theorem exp_coe_mul_div (c : ℝ≥0) (t : ℝ≥0∞) :
    EReal.exp ((c * t / 4 : ℝ≥0∞) : EReal) = EReal.exp ((t / 4 : ℝ≥0∞) : EReal) ^ (c : ℝ) := by
  rw [← EReal.exp_mul, mul_div_assoc, EReal.coe_ennreal_mul, mul_comm]
  rfl

/-- The factor `exp (η ^ 2 / 4) * F ^ θ * G ^ η` of the induction step, with `η = 1 - θ`. -/
private noncomputable def interp (θ : ℝ≥0) (F G : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((1 - θ : ℝ≥0) ^ 2 / 4)) * (F ^ (θ : ℝ) * G ^ ((1 - θ : ℝ≥0) : ℝ))

private theorem interp_mono (θ : ℝ≥0) {F F' G G' : ℝ≥0∞} (hF : F ≤ F') (hG : G ≤ G') :
    interp θ F G ≤ interp θ F' G' := by
  unfold interp
  gcongr

private theorem measurable_interp {X : Type*} [MeasurableSpace X] {θ : X → ℝ≥0} {F G : X → ℝ≥0∞}
    (hθ : Measurable θ) (hF : Measurable F) (hG : Measurable G) :
    Measurable fun x ↦ interp (θ x) (F x) (G x) := by
  unfold interp
  fun_prop

private theorem expSq_cons_le {n : ℕ} {α : Fin (n + 1) → Type*} {A : Set (∀ i, α i)}
    {B : Set (∀ i : Fin n, α i.succ)} (hB : B ⊆ Fin.tail '' A) (w : α 0)
    (x : ∀ i : Fin n, α i.succ) {θ : ℝ≥0} (hθ : θ ≤ 1) :
    expSq A (Fin.cons w x) ≤
      interp θ (expSq {y : ∀ i : Fin n, α i.succ | Fin.cons w y ∈ A} x) (expSq B x) := by
  refine le_trans ?_ (interp_mono θ le_rfl (expSq_anti hB x))
  have h := convexDistance_cons_sq_le A w x (add_tsub_cancel_of_le hθ)
  unfold interp expSq
  rw [← exp_coe_mul_div, ← exp_coe_mul_div, ← EReal.exp_add, ← EReal.exp_coe, ← EReal.exp_add,
    EReal.exp_le_exp_iff]
  have hη : (((1 - θ : ℝ≥0) ^ 2 / 4 : ℝ) : EReal) =
      (((1 - θ : ℝ≥0) ^ 2 / 4 : ℝ≥0∞) : EReal) := by
    rw [show ((1 - θ : ℝ≥0) ^ 2 / 4 : ℝ≥0∞) = ((1 - θ : ℝ≥0) ^ 2 / 4 : ℝ≥0) by
      push_cast; norm_num, EReal.coe_nnreal_eq_coe_real]
    push_cast
    rfl
  rw [hη, ← EReal.coe_ennreal_add, ← EReal.coe_ennreal_add, EReal.coe_ennreal_le_coe_ennreal_iff,
    ← ENNReal.add_div, ← ENNReal.add_div, ← add_assoc]
  gcongr

end Pointwise

/-! ### The integral over the last coordinates -/

/-- The exponent `max 0 (2 * u - 1)` of the one-variable inequality, truncated at `1`. -/
private noncomputable def talagrandExponent (u : ℝ≥0∞) : ℝ≥0 :=
  min 1 (2 * u.toReal - 1).toNNReal

private theorem measurable_talagrandExponent : Measurable talagrandExponent := by
  unfold talagrandExponent
  fun_prop

private theorem interp_inv_le {q p : ℝ≥0∞} (hqp : q ≤ p) (hp : p ≠ 0) (hp' : p ≠ ∞) :
    interp (talagrandExponent (q / p)) q⁻¹ p⁻¹ ≤ (2 - q / p) * p⁻¹ := by
  set u := q / p with hu
  have hu₁ : u ≤ 1 := ENNReal.div_le_of_le_mul (by simpa using hqp)
  have hu_top : u ≠ ∞ := (hu₁.trans_lt ENNReal.one_lt_top).ne
  have hur : u.toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top hu₁
  set θ := talagrandExponent u with hθ
  have hθ₁ : θ ≤ 1 := min_le_left _ _
  have hθr : (θ : ℝ) = max 0 (2 * u.toReal - 1) := by
    rw [hθ, talagrandExponent, min_eq_right (by rw [Real.toNNReal_le_one]; linarith),
      Real.coe_toNNReal', max_comm]
  have hq : q⁻¹ = u⁻¹ * p⁻¹ := by
    rw [hu, ENNReal.inv_div (.inl hp') (.inl hp), div_eq_mul_inv, mul_right_comm,
      ENNReal.mul_inv_cancel hp hp', one_mul]
  have hone : ENNReal.ofReal (Real.exp ((1 - θ : ℝ≥0) ^ 2 / 4)) * u⁻¹ ^ (θ : ℝ) ≤ 2 - u := by
    have h := Real.exp_mul_rpow_neg_max_le ENNReal.toReal_nonneg hur
    rw [← hθr] at h
    have hpow : u⁻¹ ^ (θ : ℝ) = ENNReal.ofReal (u.toReal ^ (-(θ : ℝ))) := by
      obtain hu₀ | hu₀ := eq_or_ne u 0
      · have : (θ : ℝ) = 0 := by rw [hθr, hu₀]; simp
        simp [this]
      · rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg,
          ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hu₀ hu_top),
          ENNReal.ofReal_toReal hu_top]
    rw [hpow, ← ENNReal.ofReal_mul (Real.exp_nonneg _), NNReal.coe_sub hθ₁, NNReal.coe_one]
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hu_top]
    simp
  calc
    interp θ q⁻¹ p⁻¹
        = ENNReal.ofReal (Real.exp ((1 - θ : ℝ≥0) ^ 2 / 4)) * u⁻¹ ^ (θ : ℝ) *
          (p⁻¹ ^ (θ : ℝ) * p⁻¹ ^ ((1 - θ : ℝ≥0) : ℝ)) := by
      rw [interp, hq, ENNReal.mul_rpow_of_nonneg _ _ θ.coe_nonneg]
      ring
    _ = ENNReal.ofReal (Real.exp ((1 - θ : ℝ≥0) ^ 2 / 4)) * u⁻¹ ^ (θ : ℝ) * p⁻¹ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ θ.coe_nonneg (NNReal.coe_nonneg _), ← NNReal.coe_add,
        add_tsub_cancel_of_le hθ₁, NNReal.coe_one, ENNReal.rpow_one]
    _ ≤ _ := by gcongr

/-- Hölder's inequality and the one-variable inequality for a fixed value of the first
coordinate. Here `q` and `p` are the probabilities of the section and of the projection. -/
private theorem lintegral_interp_le {X : Type*} [MeasurableSpace X] {Q : Measure X}
    {F G : X → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) {q p : ℝ≥0∞} (hqp : q ≤ p)
    (hp : p ≠ 0) (hp' : p ≠ ∞) (hFq : q * ∫⁻ x, F x ∂Q ≤ 1) (hGp : p * ∫⁻ x, G x ∂Q ≤ 1) :
    ∫⁻ x, interp (talagrandExponent (q / p)) (F x) (G x) ∂Q ≤ (2 - q / p) * p⁻¹ := by
  refine le_trans ?_ (interp_inv_le hqp hp hp')
  set θ := talagrandExponent (q / p)
  have hθ : θ ≤ 1 := min_le_left _ _
  refine le_trans ?_ (interp_mono θ (ENNReal.le_inv_iff_mul_le.2 (by rwa [mul_comm]))
    (ENNReal.le_inv_iff_mul_le.2 (by rwa [mul_comm])))
  unfold interp
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  exact ENNReal.lintegral_mul_norm_pow_le hF.aemeasurable hG.aemeasurable θ.coe_nonneg
    (NNReal.coe_nonneg _) (by rw [← NNReal.coe_add, add_tsub_cancel_of_le hθ, NNReal.coe_one])

/-! ### Splitting off a coordinate -/

section Split

variable {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
  (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]

/-- Integrate over a product space first over the tail and then over the first coordinate. -/
private theorem lintegral_pi_succ_le (F : (∀ i, α i) → ℝ≥0∞) :
    ∫⁻ x, F x ∂Measure.pi P ≤
      ∫⁻ w, ∫⁻ y, F (Fin.cons w y) ∂Measure.pi (fun i : Fin n ↦ P i.succ) ∂P 0 := by
  rw [← (Measure.measurePreserving_finCons_succ P).lintegral_comp_emb
    TauCeti.MeasureTheory.measurableEmbedding_finCons]
  exact lintegral_prod_le _

/-- The first coordinates completing a point of the essential projection of `A` have positive
probability. The essential projection contains almost every point of almost every section of `A`,
and it is null only if `A` is. -/
private theorem measure_section_le_and_ne_zero {A : Set (∀ i, α i)} (hA : MeasurableSet A)
    {B : Set (∀ i : Fin n, α i.succ)} (hB : B = {y | P 0 {w | Fin.cons w y ∈ A} ≠ 0}) :
    (∀ᵐ w ∂P 0, Measure.pi (fun i : Fin n ↦ P i.succ) {y | Fin.cons w y ∈ A} ≤
      Measure.pi (fun i : Fin n ↦ P i.succ) B) ∧
    (Measure.pi P A ≠ 0 → Measure.pi (fun i : Fin n ↦ P i.succ) B ≠ 0) := by
  set Q := Measure.pi fun i : Fin n ↦ P i.succ
  set A' := (fun z : α 0 × (∀ i : Fin n, α i.succ) ↦ (Fin.cons z.1 z.2 : ∀ i, α i)) ⁻¹' A
  have hpres := Measure.measurePreserving_finCons_succ P
  have hA' : MeasurableSet A' := hpres.measurable hA
  have hBm : MeasurableSet B := by
    rw [hB]
    exact (measurable_measure_prodMk_right hA') (measurableSet_singleton 0).compl
  constructor
  · have hnull : (P 0).prod Q (A' \ Prod.snd ⁻¹' B) = 0 := by
      rw [Measure.prod_apply_symm (hA'.diff (measurable_snd hBm)), lintegral_eq_zero_iff
        (measurable_measure_prodMk_right (hA'.diff (measurable_snd hBm)))]
      refine .of_forall fun y ↦ ?_
      by_cases hy : y ∈ B
      · refine measure_mono_null (t := ∅) (fun w hw ↦ hw.2 hy) measure_empty
      · refine measure_mono_null (t := {w | Fin.cons w y ∈ A}) (fun w hw ↦ hw.1) ?_
        simpa [hB] using hy
    filter_upwards [Measure.measure_ae_null_of_prod_null hnull] with w hw
    refine (measure_mono fun y hy ↦ ?_).trans
      ((measure_union_le B (Prod.mk w ⁻¹' (A' \ Prod.snd ⁻¹' B))).trans_eq (by
        simpa using hw))
    by_cases hyB : y ∈ B
    · exact .inl hyB
    · exact .inr ⟨hy, hyB⟩
  · refine fun h hB₀ ↦ h ?_
    rw [← hpres.measure_preimage hA.nullMeasurableSet, Measure.prod_apply_symm hA',
      lintegral_eq_zero_iff (measurable_measure_prodMk_right hA')]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB₀] with y hy
    rw [hB, mem_ofPred_eq, not_not] at hy
    exact hy

/-- The integral estimate of the induction step. The set `B` is the essential projection of `A`,
and `F` and `G` bound the exponentials for the sections and for `B`. -/
private theorem measure_mul_lintegral_interp_le {A : Set (∀ i, α i)} (hA : MeasurableSet A)
    {B : Set (∀ i : Fin n, α i.succ)} (hB : B = {y | P 0 {w | Fin.cons w y ∈ A} ≠ 0})
    {F : α 0 → (∀ i : Fin n, α i.succ) → ℝ≥0∞} (hF : ∀ w, Measurable (F w))
    {G : (∀ i : Fin n, α i.succ) → ℝ≥0∞} (hG : Measurable G)
    (hFA : ∀ w, Measure.pi (fun i : Fin n ↦ P i.succ) {y | Fin.cons w y ∈ A} *
      ∫⁻ y, F w y ∂Measure.pi (fun i : Fin n ↦ P i.succ) ≤ 1)
    (hGB : Measure.pi (fun i : Fin n ↦ P i.succ) B *
      ∫⁻ y, G y ∂Measure.pi (fun i : Fin n ↦ P i.succ) ≤ 1) :
    Measure.pi P A * ∫⁻ x, interp (talagrandExponent
      (Measure.pi (fun i : Fin n ↦ P i.succ) {y | Fin.cons (x 0) y ∈ A} /
        Measure.pi (fun i : Fin n ↦ P i.succ) B)) (F (x 0) (Fin.tail x)) (G (Fin.tail x))
      ∂Measure.pi P ≤ 1 := by
  obtain hA₀ | hA₀ := eq_or_ne (Measure.pi P A) 0
  · simp [hA₀]
  obtain ⟨hsec, hproj⟩ := measure_section_le_and_ne_zero P hA hB
  set Q := Measure.pi fun i : Fin n ↦ P i.succ
  have hp := hproj hA₀
  have hp' : Q B ≠ ∞ := measure_ne_top _ _
  set u : α 0 → ℝ≥0∞ := fun w ↦ Q {y | Fin.cons w y ∈ A} / Q B with hu
  have hpres := Measure.measurePreserving_finCons_succ P
  have hq : Measurable fun w ↦ Q {y | Fin.cons w y ∈ A} :=
    measurable_measure_prodMk_left (hpres.measurable hA)
  have hum : Measurable u := hq.div_const _
  have hu₁ : ∀ᵐ w ∂P 0, u w ≤ 1 := by
    filter_upwards [hsec] with w hw
    exact ENNReal.div_le_of_le_mul (by simpa using hw)
  -- The ratios `u w` average to `m = P(A) / Q(B)`.
  have hm : ∫⁻ w, u w ∂P 0 = Measure.pi P A * (Q B)⁻¹ := by
    simp only [hu, div_eq_mul_inv]
    rw [lintegral_mul_const _ hq, ← hpres.measure_preimage hA.nullMeasurableSet,
      Measure.prod_apply (hpres.measurable hA)]
    rfl
  have hm₁ : ∫⁻ w, u w ∂P 0 ≤ 1 := (lintegral_mono_ae hu₁).trans_eq (by simp)
  have hint : ∫⁻ x, interp (talagrandExponent (u (x 0))) (F (x 0) (Fin.tail x)) (G (Fin.tail x))
      ∂Measure.pi P ≤ (2 - ∫⁻ w, u w ∂P 0) * (Q B)⁻¹ := by
    refine (lintegral_pi_succ_le P _).trans ?_
    calc
      _ ≤ ∫⁻ w, (2 - u w) * (Q B)⁻¹ ∂P 0 := by
        refine lintegral_mono_ae ?_
        filter_upwards [hsec] with w hw
        simpa using lintegral_interp_le (hF w) hG hw hp hp' (hFA w) hGB
      _ = _ := by
        rw [lintegral_mul_const _ (hum.const_sub 2), lintegral_sub' hum.aemeasurable
          (hm₁.trans_lt ENNReal.one_lt_top).ne (hu₁.mono fun w hw ↦ hw.trans one_le_two)]
        simp
  -- It remains to use `m * (2 - m) ≤ 1`.
  calc
    _ ≤ Measure.pi P A * ((2 - ∫⁻ w, u w ∂P 0) * (Q B)⁻¹) := by gcongr
    _ = (∫⁻ w, u w ∂P 0) * (2 - ∫⁻ w, u w ∂P 0) := by rw [hm]; ring
    _ ≤ 1 := by
      generalize ∫⁻ w, u w ∂P 0 = m at hm₁
      lift m to ℝ≥0 using (hm₁.trans_lt ENNReal.one_lt_top).ne
      have hm₁' : m ≤ 1 := by exact_mod_cast hm₁
      have h : m * (2 - m) ≤ 1 := by
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_sub (hm₁'.trans one_le_two)]
        push_cast
        nlinarith [sq_nonneg ((m : ℝ) - 1)]
      exact_mod_cast h

end Split

/-! ### The induction -/

/-- The base of the induction: without coordinates the product is a single point. -/
private theorem exists_measurable_family_zero {Ω : Type*} [MeasurableSpace Ω] {α : Fin 0 → Type*}
    [∀ i, MeasurableSpace (α i)] (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    {A : Set (Ω × ∀ i, α i)} (hA : MeasurableSet A) :
    ∃ H : Ω × (∀ i, α i) → ℝ≥0∞, Measurable H ∧
      (∀ ω x, expSq (Prod.mk ω ⁻¹' A) x ≤ H (ω, x)) ∧
      ∀ ω, Measure.pi P (Prod.mk ω ⁻¹' A) * ∫⁻ x, H (ω, x) ∂Measure.pi P ≤ 1 := by
  classical
  refine ⟨fun z ↦ if z ∈ A then 1 else ∞, .ite hA measurable_const measurable_const,
    fun ω x ↦ ?_, fun ω ↦ ?_⟩
  · by_cases h : (ω, x) ∈ A
    · have hx : x ∈ Prod.mk ω ⁻¹' A := h
      simp [h, expSq, convexDistance_eq_zero_iff.2 hx]
    · simp [h]
  · obtain h | ⟨y, hy⟩ := (Prod.mk ω ⁻¹' A).eq_empty_or_nonempty
    · simp [h]
    · have hA (x : ∀ i, α i) : (ω, x) ∈ A := by rwa [Subsingleton.elim x y]
      simp [hA, prob_le_one]

/-- The convex distance inequality for a measurable family of sets, with a jointly measurable
majorant of the exponentials. The parameter `ω` makes the majorants for the sections of a set
measurable in the first coordinate, which the induction on the number of coordinates needs. -/
private theorem exists_measurable_family (n : ℕ) :
    ∀ {Ω : Type v} [MeasurableSpace Ω] {α : Fin n → Type v} [∀ i, MeasurableSpace (α i)]
      (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)] {A : Set (Ω × ∀ i, α i)},
      MeasurableSet A → ∃ H : Ω × (∀ i, α i) → ℝ≥0∞, Measurable H ∧
        (∀ ω x, expSq (Prod.mk ω ⁻¹' A) x ≤ H (ω, x)) ∧
        ∀ ω, Measure.pi P (Prod.mk ω ⁻¹' A) * ∫⁻ x, H (ω, x) ∂Measure.pi P ≤ 1 := by
  induction n with
  | zero => exact exists_measurable_family_zero
  | succ n ih =>
    intro Ω _ α _ P _ A hA
    set Q := Measure.pi fun i : Fin n ↦ P i.succ
    -- The sections of `A`, and its essential projection.
    set C : Set ((Ω × α 0) × ∀ i : Fin n, α i.succ) := {z | (z.1.1, Fin.cons z.1.2 z.2) ∈ A}
    have hcons : Measurable fun z : (Ω × α 0) × (∀ i : Fin n, α i.succ) ↦
        (z.1.1, (Fin.cons z.1.2 z.2 : ∀ i, α i)) :=
      (measurable_fst.comp measurable_fst).prodMk
        ((Measure.measurePreserving_finCons_succ P).measurable.comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hC : MeasurableSet C := hcons hA
    set B : Set (Ω × ∀ i : Fin n, α i.succ) := {z | P 0 {w | (z.1, Fin.cons w z.2) ∈ A} ≠ 0}
    have hB : MeasurableSet B := by
      have h : Measurable fun z : (Ω × ∀ i : Fin n, α i.succ) × α 0 ↦
          (z.1.1, (Fin.cons z.2 z.1.2 : ∀ i, α i)) :=
        hcons.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
          (measurable_snd.comp measurable_fst))
      exact (measurable_measure_prodMk_left (h hA)) (measurableSet_singleton 0).compl
    obtain ⟨F, hF, hFC, hF₁⟩ := ih (fun i ↦ P i.succ) hC
    obtain ⟨G, hG, hGB, hG₁⟩ := ih (fun i ↦ P i.succ) hB
    have htail : Measurable (Fin.tail : (∀ i, α i) → ∀ i : Fin n, α i.succ) :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.succ
    refine ⟨fun z ↦ interp (talagrandExponent
      (Q (Prod.mk (z.1, z.2 0) ⁻¹' C) / Q (Prod.mk z.1 ⁻¹' B)))
      (F ((z.1, z.2 0), Fin.tail z.2)) (G (z.1, Fin.tail z.2)), ?_, fun ω x ↦ ?_, fun ω ↦ ?_⟩
    · have hθ : Measurable fun z : Ω × ∀ i, α i ↦ talagrandExponent
          (Q (Prod.mk (z.1, z.2 0) ⁻¹' C) / Q (Prod.mk z.1 ⁻¹' B)) :=
        measurable_talagrandExponent.comp
          (((measurable_measure_prodMk_left hC).comp
            (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).div
          ((measurable_measure_prodMk_left hB).comp measurable_fst))
      exact measurable_interp hθ (by fun_prop) (by fun_prop)
    · obtain ⟨w, y, rfl⟩ : ∃ w y, x = Fin.cons w y := ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
      refine (expSq_cons_le (B := Prod.mk ω ⁻¹' B) (fun y hy ↦ ?_) w y (min_le_left _ _)).trans
        (interp_mono _ (hFC (ω, w) y) (hGB ω y))
      obtain ⟨w, hw⟩ := nonempty_of_measure_ne_zero hy
      exact ⟨Fin.cons w y, hw, Fin.tail_cons _ _⟩
    · exact measure_mul_lintegral_interp_le P (measurable_prodMk_left hA) rfl
        (fun w ↦ hF.comp measurable_prodMk_left) (hG.comp measurable_prodMk_left)
        (fun w ↦ hF₁ (ω, w)) (hG₁ ω)

/-! ### The inequality -/

section Main

variable {ι : Type*} [Fintype ι] {α : ι → Type v} [∀ i, MeasurableSpace (α i)]
  (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]

private theorem exists_measurable_expSq_le {A : Set (∀ i, α i)} (hA : MeasurableSet A) :
    ∃ H : (∀ i, α i) → ℝ≥0∞, Measurable H ∧ (∀ x, expSq A x ≤ H x) ∧
      Measure.pi P A * ∫⁻ x, H x ∂Measure.pi P ≤ 1 := by
  -- Number the coordinates, and use the family over a one-point parameter space.
  set e := (Fintype.equivFin ι).symm
  set f := MeasurableEquiv.piCongrLeft α e
  have hf : MeasurePreserving f (Measure.pi fun k ↦ P (e k)) (Measure.pi P) :=
    measurePreserving_piCongrLeft P e
  obtain ⟨H, hH, hAH, hH₁⟩ := exists_measurable_family _ (Ω := PUnit) (fun k ↦ P (e k))
    (A := Prod.snd ⁻¹' (f ⁻¹' A)) (measurable_snd (f.measurable hA))
  refine ⟨fun x ↦ H (.unit, f.symm x), (hH.comp measurable_prodMk_left).comp f.symm.measurable,
    fun x ↦ ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (hAH .unit (f.symm x))
    have h : convexDistance (f ⁻¹' A) (f.symm x) = convexDistance A (f (f.symm x)) :=
      convexDistance_preimage_piCongrLeft e A (f.symm x)
    rw [f.apply_symm_apply] at h
    rw [expSq, ← h]
    rfl
  · rw [← hf.lintegral_comp_emb f.measurableEmbedding, ← hf.measure_preimage hA.nullMeasurableSet]
    simp only [f.symm_apply_apply]
    exact hH₁ .unit

/-- **Talagrand's convex distance inequality, with a measurable majorant.** For a product `P` of
probability measures and a null-measurable set `A`, the function `exp (d_T(x, A) ^ 2 / 4)` lies
below a measurable function `H` with `P(A) * ∫ H ≤ 1`. In other words, the exponential form
`TauCeti.measure_mul_lintegral_exp_convexDistance_sq_le` holds for the upper integral. The convex
distance itself need not be measurable, because it depends on projections of `A`. -/
theorem exists_measurable_exp_convexDistance_sq_le {A : Set (∀ i, α i)}
    (hA : NullMeasurableSet A (Measure.pi P)) :
    ∃ H : (∀ i, α i) → ℝ≥0∞, Measurable H ∧
      (∀ x, ENNReal.ofReal (Real.exp ((convexDistance A x).toReal ^ 2 / 4)) ≤ H x) ∧
      Measure.pi P A * ∫⁻ x, H x ∂Measure.pi P ≤ 1 := by
  obtain ⟨A₀, hA₀, hm, hae⟩ := hA.exists_measurable_subset_ae_eq
  obtain ⟨H, hH, hAH, hH₁⟩ := exists_measurable_expSq_le P hm
  exact ⟨H, hH, fun x ↦ (ofReal_exp_le_expSq A x).trans ((expSq_anti hA₀ x).trans (hAH x)),
    by rwa [← measure_congr hae]⟩

/-- **Talagrand's convex distance inequality**, exponential form: for a product `P` of probability
measures and a null-measurable set `A`, `P(A) * E exp (d_T(X, A) ^ 2 / 4) ≤ 1`. -/
theorem measure_mul_lintegral_exp_convexDistance_sq_le {A : Set (∀ i, α i)}
    (hA : NullMeasurableSet A (Measure.pi P)) :
    Measure.pi P A * ∫⁻ x, ENNReal.ofReal (Real.exp ((convexDistance A x).toReal ^ 2 / 4))
      ∂Measure.pi P ≤ 1 := by
  obtain ⟨H, -, hAH, hH₁⟩ := exists_measurable_exp_convexDistance_sq_le P hA
  exact (by gcongr; exact hAH _ : _ ≤ _).trans hH₁

/-- **Talagrand's convex distance inequality**, tail form: for a product `P` of probability
measures, a null-measurable set `A` and `t ≥ 0`, `P(A) * P(d_T(X, A) ≥ t) ≤ exp (-t ^ 2 / 4)`. The
second factor is the outer measure of the event, which need not be measurable. -/
theorem measure_mul_measure_le_convexDistance_le {A : Set (∀ i, α i)}
    (hA : NullMeasurableSet A (Measure.pi P)) {t : ℝ} (ht : 0 ≤ t) :
    Measure.pi P A * Measure.pi P {x | ENNReal.ofReal t ≤ convexDistance A x} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2 / 4))) := by
  obtain rfl | hne := A.eq_empty_or_nonempty
  · simp
  obtain ⟨H, hH, hAH, hH₁⟩ := exists_measurable_exp_convexDistance_sq_le P hA
  set c := ENNReal.ofReal (Real.exp (t ^ 2 / 4)) with hc
  have hsub : {x | ENNReal.ofReal t ≤ convexDistance A x} ⊆ {x | c ≤ H x} := fun x hx ↦ by
    refine le_trans ?_ (hAH x)
    have ht' : t ≤ (convexDistance A x).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (convexDistance_eq_top_iff.not.2 hne.ne_empty)).1 hx
    rw [hc]
    gcongr
  have hexp : ENNReal.ofReal (Real.exp (-(t ^ 2 / 4))) = c⁻¹ := by
    rw [hc, Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
  rw [hexp, ENNReal.le_inv_iff_mul_le]
  calc
    _ ≤ Measure.pi P A * Measure.pi P {x | c ≤ H x} * c := by gcongr
    _ = Measure.pi P A * (c * Measure.pi P {x | c ≤ H x}) := by ring
    _ ≤ Measure.pi P A * ∫⁻ x, H x ∂Measure.pi P := by
      gcongr
      exact mul_meas_ge_le_lintegral hH c
    _ ≤ 1 := hH₁

/-- **Concentration for functions with configuration-dependent weights.** Suppose that every point
`x` of the product has weights `a i ≥ 0` with `∑ i, a i ^ 2 ≤ 1` such that `F x` exceeds `F y` by at
most the weighted Hamming distance `∑ i, a i * 1{x i ≠ y i}`, for all `y`. Then
`P(F ≤ m) * P(F ≥ m + r) ≤ exp (-r ^ 2 / 4)` for all `m` and `r ≥ 0`. For a median `m` of `F` this
bounds the upper tail by `2 * exp (-r ^ 2 / 4)`. -/
theorem measure_le_mul_measure_add_le_le_of_forall_exists_weights [∀ i, DecidableEq (α i)]
    {F : (∀ i, α i) → ℝ} {m r : ℝ} (hF : NullMeasurableSet {x | F x ≤ m} (Measure.pi P))
    (hr : 0 ≤ r) (h : ∀ x, ∃ a : ι → ℝ≥0, ∑ i, a i ^ 2 ≤ 1 ∧
      ∀ y, F x ≤ F y + ∑ i, if x i = y i then 0 else (a i : ℝ)) :
    Measure.pi P {x | F x ≤ m} * Measure.pi P {x | m + r ≤ F x} ≤
      ENNReal.ofReal (Real.exp (-(r ^ 2 / 4))) := by
  refine le_trans ?_ (measure_mul_measure_le_convexDistance_le P hF hr)
  gcongr with x
  intro hx
  obtain ⟨a, ha, hxy⟩ := h x
  refine le_trans (le_iInf₂ fun y hy ↦ ?_) (iInf_sum_le_convexDistance _ x ha)
  have hsum : ∑ i, (if x i = y i then 0 else (a i : ℝ≥0∞)) =
      ENNReal.ofReal (∑ i, if x i = y i then 0 else (a i : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by split_ifs <;> simp]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [hsum]
  refine ENNReal.ofReal_le_ofReal ?_
  have hy' : F y ≤ m := hy
  linarith [hxy y]

end Main

end TauCeti
