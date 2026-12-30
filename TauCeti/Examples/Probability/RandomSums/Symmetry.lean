/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Symmetry
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Independence.FinTwo
import TauCeti.Probability.RandomSums.CoefficientLaw

/-!
# Two independent signs and the hypotheses of randomization

Let `r` and `s` be independent fair signs. Two changes of coefficients illustrate the
hypotheses behind comparisons of symmetric random sums.

* The product `r s` is independent of each sign separately. Multiplying the first coordinate
  of `(r, s)` by this product gives `(s, s)` almost surely, changing the joint law while
  preserving both marginals. Thus `ProbabilityTheory.iIndepFun.randomize_joint` needs
  independence from the whole family.
* In the complex sup norm, the sum of `r • (1, 1)` and `s • (I, -I)` has norm `√2`.
  Rotating the second summand by `-I` gives norm `2`. At threshold `3 / 2` the tail
  probability jumps from zero to one. Hence sign symmetry cannot replace complex field
  symmetry in `ProbabilityTheory.iIndepFun.measure_lt_norm_sum_smul_le`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1 and Theorem 6.6.1.
* The complex example is described in `TauCeti.Probability.RandomSums.TailContraction`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.Examples.RandomSums

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r s : Ω → ℝ}

/-- The product of two independent fair signs is independent of either factor separately. -/
theorem indepFun_mul_rademacher (h : IndepFun r s P)
    (hr : HasLaw r rademacherMeasure P) (hs : HasLaw s rademacherMeasure P) :
    IndepFun (fun ω ↦ r ω * s ω) r P ∧ IndepFun (fun ω ↦ r ω * s ω) s P := by
  have := hr.isProbabilityMeasure
  have aux {x y : Ω → ℝ} (hi : IndepFun x y P) (hx : HasLaw x rademacherMeasure P)
      (hy : HasLaw y rademacherMeasure P) : IndepFun (fun ω ↦ x ω * y ω) x P := by
    apply IndepFun.symm
    apply indepFun_of_identDistrib_pair hi
    apply IdentDistrib.symm
    refine hi.identDistrib_prodMk_of_map_eq hx.aemeasurable hy.aemeasurable
      (T := (· * ·)) measurable_mul ?_
    rw [hx.map_eq, hy.map_eq]
    exact Measure.isUnitLaw_rademacherMeasure.ae_norm_eq_one.mono fun _ ha ↦
      Measure.isUnitLaw_rademacherMeasure.map_const_mul ha
  exact ⟨aux h hr hs, by simpa only [mul_comm] using aux h.symm hs hr⟩

/-- The diagonal event separates the joint law of `(rs · r, s)` from that of `(r, s)`.
The transformed pair lies on the diagonal almost surely, while the independent pair
lies there with probability one half. -/
private theorem not_identDistrib_mul_rademacher (h : IndepFun r s P)
    (hr : HasLaw r rademacherMeasure P) (hs : HasLaw s rademacherMeasure P) :
    ¬ IdentDistrib (fun ω ↦ (r ω * s ω * r ω, s ω)) (fun ω ↦ (r ω, s ω)) P P := by
  have := hr.isProbabilityMeasure
  intro hd
  have heq : ∀ᵐ ω ∂P, r ω = s ω := by
    apply hd.ae_snd (p := fun z ↦ z.1 = z.2) (measurableSet_eq_fun measurable_fst measurable_snd)
    filter_upwards [hr.ae_sq_eq_one_of_rademacherMeasure] with ω hω
    rw [mul_right_comm, ← sq, hω, one_mul]
  have hhalf := measureReal_eq_of_indepFun_of_hasLaw_rademacherMeasure h hr.aemeasurable
    (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hr.map_eq) hs
  rw [measureReal_congr (Filter.eventuallyEqSet_univ.mpr heq), probReal_univ] at hhalf
  norm_num at hhalf

/-- The unit multiplier vector `(rs, 1)` is independent of every single coordinate of
the independent sign vector `(r, s)`, yet changes its joint law. In particular it is
not independent of the full vector. -/
theorem randomization_counterexample (h : IndepFun r s P)
    (hr : HasLaw r rademacherMeasure P) (hs : HasLaw s rademacherMeasure P) :
    let X : Fin 2 → Ω → ℝ := ![r, s]
    let U : Fin 2 → Ω → ℝ := ![fun ω ↦ r ω * s ω, fun _ ↦ 1]
    iIndepFun X P ∧ (∀ i, SymmetricLaw ℝ (X i) P) ∧
      (∀ i, AEMeasurable (U i) P) ∧ (∀ i, ∀ᵐ ω ∂P, ‖U i ω‖ = 1) ∧
      (∀ i, IndepFun (fun ω j ↦ U j ω) (X i) P) ∧
      ¬ IndepFun (fun ω j ↦ U j ω) (fun ω i ↦ X i ω) P ∧
      ¬ IdentDistrib (fun ω i ↦ U i ω • X i ω) (fun ω i ↦ X i ω) P P := by
  intro X U
  have := hr.isProbabilityMeasure
  have hi : iIndepFun X P := iIndepFun_fin_two_iff.2 h
  have hlaw (i : Fin 2) : HasLaw (X i) rademacherMeasure P := by
    fin_cases i
    exacts [hr, hs]
  have hsym (i) : SymmetricLaw ℝ (X i) P :=
    symmetricLaw_real_iff.2 ⟨(hlaw i).aemeasurable, by rw [(hlaw i).map_eq]; infer_instance⟩
  have hm (i) : AEMeasurable (U i) P := by
    fin_cases i
    exacts [hr.aemeasurable.mul hs.aemeasurable, aemeasurable_const]
  have hu (i) : ∀ᵐ ω ∂P, ‖U i ω‖ = 1 := by
    filter_upwards [hr.ae_norm_eq_one_of_rademacherMeasure, hs.ae_norm_eq_one_of_rademacherMeasure]
      with ω hrω hsω
    fin_cases i <;> simp [U, norm_mul, hrω, hsω]
  have hne : ¬ IdentDistrib (fun ω i ↦ U i ω • X i ω) (fun ω i ↦ X i ω) P P := by
    intro hd
    have hp := hd.comp (show Measurable (fun z : Fin 2 → ℝ ↦ (z 0, z 1)) by fun_prop)
    apply not_identDistrib_mul_rademacher h hr hs
    simpa [Function.comp_def, U, X] using hp
  refine ⟨hi, hsym, hm, hu, ?_, fun hj ↦ hne (hi.randomize_joint hsym hj hm hu), hne⟩
  intro i
  obtain ⟨h₀, h₁⟩ := indepFun_mul_rademacher h hr hs
  have hp : IndepFun (fun ω ↦ r ω * s ω) (X i) P := by
    fin_cases i
    exacts [h₀, h₁]
  have hf : Measurable (fun x : ℝ ↦ ![x, (1 : ℝ)]) := by
    apply Measurable.of_eval
    intro j
    fin_cases j
    exacts [measurable_id, measurable_const]
  have heq : (fun ω j ↦ U j ω) = (fun x : ℝ ↦ ![x, (1 : ℝ)]) ∘ (fun ω ↦ r ω * s ω) := by
    funext ω j
    fin_cases j <;> rfl
  rw [heq]
  exact hp.comp hf measurable_id

open Complex in
/-- In the sup norm on `ℂ × ℂ`, rotating the second summand by `-I` increases
the norm from `√2` to `2` for every choice of the two signs. -/
theorem norm_add_sign_smul_pair {x y : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    ‖x • ((1, 1) : ℂ × ℂ) + y • (I, -I)‖ = Real.sqrt 2 ∧
      ‖x • ((1, 1) : ℂ × ℂ) + (-I) • (y • (I, -I))‖ = 2 := by
  have hrot : (-I) • (I, -I) = ((1, -1) : ℂ × ℂ) := by
    simp [Prod.smul_mk, smul_eq_mul]
  rw [smul_comm (-I) y, hrot]
  constructor
  · have h₁ : x ^ 2 = 1 := by rcases hx with rfl | rfl <;> norm_num
    have h₂ : y ^ 2 = 1 := by rcases hy with rfl | rfl <;> norm_num
    have hneg : ‖(x : ℂ) + -(y * I)‖ = Real.sqrt 2 := by
      simpa only [ofReal_neg, neg_mul, neg_sq, h₁, h₂, one_add_one_eq_two] using
        norm_add_mul_I x (-y)
    simp [Prod.norm_def, real_smul, hneg, norm_add_mul_I, h₁, h₂, one_add_one_eq_two]
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      norm_num [Prod.norm_def, Prod.smul_mk, Prod.mk_add_mk, Complex.norm_def,
        Complex.normSq_apply]

open Complex in
/-- The two sign-symmetric summands are independent, and both complex multipliers
have modulus one. At threshold `3 / 2` even an arbitrary factor on the original
tail probability fails to bound the rotated tail. -/
theorem tail_contraction_counterexample (h : IndepFun r s P)
    (hr : HasLaw r rademacherMeasure P) (hs : HasLaw s rademacherMeasure P) :
    let Z : Fin 2 → Ω → ℂ × ℂ :=
      ![fun ω ↦ r ω • ((1, 1) : ℂ × ℂ), fun ω ↦ s ω • (I, -I)]
    let a : Fin 2 → ℂ := ![1, -I]
    iIndepFun Z P ∧ (∀ i, SymmetricLaw ℝ (Z i) P) ∧ (∀ i, ‖a i‖ = 1) ∧
      P {ω | 3 / 2 < ‖∑ i, Z i ω‖} = 0 ∧
      P {ω | 3 / 2 < ‖∑ i, a i • Z i ω‖} = 1 := by
  intro Z a
  have := hr.isProbabilityMeasure
  have hsym {x : Ω → ℝ} (hx : HasLaw x rademacherMeasure P) (v : ℂ × ℂ) :
      SymmetricLaw ℝ (fun ω ↦ x ω • v) P := by
    have hx' : SymmetricLaw ℝ x P :=
      symmetricLaw_real_iff.2 ⟨hx.aemeasurable, by rw [hx.map_eq]; infer_instance⟩
    apply symmetricLaw_iff.2
    intro b hb
    simpa only [Function.comp_def, smul_assoc] using
      (symmetricLaw_iff.1 hx' b hb).comp (show Measurable (fun t : ℝ ↦ t • v) by fun_prop)
  have hn := (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hr.map_eq).and
    (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hs.map_eq)
  have hnorm := hn.mono fun _ hω ↦ norm_add_sign_smul_pair hω.1 hω.2
  refine ⟨iIndepFun_fin_two_iff.2 ?_, ?_, ?_, ?_, ?_⟩
  · exact h.comp (φ := fun t ↦ t • ((1, 1) : ℂ × ℂ)) (ψ := fun t ↦ t • (I, -I))
      (by fun_prop) (by fun_prop)
  · intro i
    fin_cases i
    exacts [hsym hr (1, 1), hsym hs (I, -I)]
  · intro i
    fin_cases i <;> simp [a]
  · apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hnorm] with ω hω
    simp only [Fin.sum_univ_two, Z, Matrix.cons_val_zero,
      Matrix.cons_val_one, hω.1, not_lt]
    norm_num [Real.sqrt_le_iff]
  · refine (measure_congr (Filter.eventuallyEqSet_univ.mpr ?_)).trans (by simp)
    filter_upwards [hnorm] with ω hω
    simp only [Fin.sum_univ_two, Z, a, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, hω.2]
    norm_num

end TauCeti.Examples.RandomSums
