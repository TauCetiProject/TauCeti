/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.Gibbs.Ising.HeatBath
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.InformationTheory.Hamming

/-!
# One-step Hamming coupling for the Ising Glauber dynamics

For a finite simple graph `G` on `V` and `β : ℝ`, driving `SimpleGraph.isingUpdate G β` from `x`
and `y` with a shared uniform site `w` and draw `u ∈ [0, 1]` defines the grand coupling
`SimpleGraph.isingCoupling G β x y` of `(G.isingGibbs β).glauber x` and
`(G.isingGibbs β).glauber y`.

We establish the exact expected weighted disagreement identity for every real `β`, every pair
`x, y`, and every weight `wt : V → ℝ`; monotonicity and Hamming-`W₁` optimality for `0 ≤ β` and
comparable pairs `x ≤ y ∨ y ≤ x`; the universal `1 - |V|⁻¹` single-flip lower bound; weighted and
unweighted Dobrushin contraction bounds for all pairs and all real `β`; and the ferromagnetic
single-flip bounds of Levin and Peres (Theorem 15.1).

## Main definitions

* `SimpleGraph.isingCoupling`: one-step grand heat-bath coupling of the Ising Glauber rows.

## Main statements

* `SimpleGraph.isCoupling_isingCoupling`, `SimpleGraph.isingCoupling_eq_map_prod`,
  `SimpleGraph.ae_le_isingCoupling`: coupling property, product-noise form, and monotonicity.
* `SimpleGraph.integral_sum_ite_ne_isingCoupling`, `SimpleGraph.integral_hammingDist_isingCoupling`,
  `SimpleGraph.integral_hammingDist_isingCoupling_update`: exact expected distances for all `β`.
* `SimpleGraph.integral_sum_glauber_isingGibbs`, `SimpleGraph.integral_sum_bit_glauber_isingGibbs`,
  `SimpleGraph.integral_hammingDist_isingCoupling_le_of_isCoupling`,
  `SimpleGraph.one_sub_inv_card_le_integral_hammingDist_of_isCoupling`: additive expectations,
  optimality for comparable pairs (`0 ≤ β`), and universal single-flip lower bound `1 - |V|⁻¹`.
* `SimpleGraph.integral_sum_ite_ne_isingCoupling_le`,
  `SimpleGraph.integral_sum_ite_ne_isingCoupling_le_of_even`,
  `SimpleGraph.integral_sum_ite_ne_isingCoupling_update_le`,
  `SimpleGraph.integral_sum_ite_ne_isingCoupling_update_le_of_even`,
  `SimpleGraph.integral_hammingDist_isingCoupling_le`,
  `SimpleGraph.integral_hammingDist_isingCoupling_le_of_even`,
  `SimpleGraph.integral_hammingDist_isingCoupling_update_le`,
  `SimpleGraph.integral_hammingDist_isingCoupling_update_le_of_even`,
  `SimpleGraph.exists_isCoupling_integral_hammingDist_le`,
  `SimpleGraph.exists_isCoupling_integral_hammingDist_le_of_even`: weighted, global, local-degree,
  and single-flip Hamming contraction bounds (including the even-degree improvement).

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov chains and mixing times*,
  second edition, American Mathematical Society, 2017, Theorem 15.1 and Lemma 15.3 (pp. 215–217).
-/

public section

open Finset Function MeasureTheory ProbabilityTheory Real TauCeti
open scoped ENNReal

namespace SimpleGraph

/-! ### Hyperbolic tangent increment bounds -/

section TanhBounds

private theorem tanh_add_sub_tanh_sub (a h : ℝ) :
    tanh (a + h) - tanh (a - h) = sinh (2 * h) / (cosh a ^ 2 + sinh h ^ 2) := by
  have h1 : cosh (a + h) ≠ 0 := (cosh_pos _).ne'
  have h2 : cosh (a - h) ≠ 0 := (cosh_pos _).ne'
  have h3 : cosh a ^ 2 + sinh h ^ 2 ≠ 0 := by positivity
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, div_sub_div _ _ h1 h2,
    div_eq_div_iff (mul_ne_zero h1 h2) h3,
    show sinh (a + h) * cosh (a - h) - cosh (a + h) * sinh (a - h) = sinh (2 * h) by
      rw [← sinh_sub, show a + h - (a - h) = 2 * h by ring],
    show cosh (a + h) * cosh (a - h) = cosh a ^ 2 + sinh h ^ 2 by
      rw [cosh_add, cosh_sub]; nlinarith [cosh_sq_sub_sinh_sq a, cosh_sq_sub_sinh_sq h]]

private theorem abs_tanh_add_sub_tanh_sub_le_of_abs_le {a₁ a₂ h : ℝ} (ha : |a₁| ≤ |a₂|) :
    |tanh (a₂ + h) - tanh (a₂ - h)| ≤ tanh (a₁ + |h|) - tanh (a₁ - |h|) := by
  have heq : |tanh (a₂ + h) - tanh (a₂ - h)| = tanh (a₂ + |h|) - tanh (a₂ - |h|) := by
    rcases le_total 0 h with hh | hh
    · rw [abs_of_nonneg hh, abs_of_nonneg (sub_nonneg.2 (tanh_strictMono.monotone (by linarith)))]
    · rw [abs_of_nonpos hh, abs_sub_comm, sub_neg_eq_add, ← sub_eq_add_neg,
        abs_of_nonneg (sub_nonneg.2 (tanh_strictMono.monotone (by linarith)))]
  rw [heq, tanh_add_sub_tanh_sub, tanh_add_sub_tanh_sub]
  have hcosh : cosh a₁ ≤ cosh a₂ := cosh_le_cosh.2 ha
  exact div_le_div_of_nonneg_left (sinh_nonneg_iff.2 (by positivity)) (by positivity) (by gcongr)

private theorem abs_tanh_sub_tanh_le_two_mul_nat_mul_tanh {u v h : ℝ} {k : ℕ}
    (huv : |u - v| ≤ 2 * k * |h|) : |tanh u - tanh v| ≤ 2 * k * tanh |h| := by
  induction k generalizing u v with
  | zero => simp [show u = v by simpa [sub_eq_zero] using huv]
  | succ k ih =>
    wlog hvu : v ≤ u generalizing u v
    · rw [abs_sub_comm] at huv ⊢; exact this huv (le_of_not_ge hvu)
    rw [abs_of_nonneg (sub_nonneg.2 hvu)] at huv
    rw [abs_of_nonneg (sub_nonneg.2 (tanh_strictMono.monotone hvu))]
    have hstepBound : tanh u - tanh (u - 2 * |h|) ≤ 2 * tanh |h| := by
      have h' := (le_abs_self _).trans
        (abs_tanh_add_sub_tanh_sub_le_of_abs_le (a₁ := 0) (a₂ := u - |h|) (h := |h|) (by simp))
      simpa [tanh_neg, two_mul, show u - |h| + |h| = u by ring,
        show u - |h| - |h| = u - 2 * |h| by ring] using h'
    by_cases hstep : u - v ≤ 2 * |h|
    · have h1 := sub_le_sub_left (tanh_strictMono.monotone (by linarith : u - 2 * |h| ≤ v)) (tanh u)
      push_cast; nlinarith [tanh_nonneg_iff.2 (abs_nonneg h)]
    · push Not at hstep
      have h1 := ih (u := u - 2 * |h|) (v := v)
        (by rw [abs_of_nonneg (by linarith)]; push_cast at huv; linarith)
      push_cast; linarith [le_abs_self (tanh (u - 2 * |h|) - tanh v)]

private theorem abs_tanh_two_mul_int_sub_le (β : ℝ) (m₁ m₂ : ℤ) :
    |tanh (β * (2 * (m₁ : ℝ))) - tanh (β * (2 * (m₂ : ℝ)))| ≤
      |(m₁ : ℝ) - m₂| * tanh (2 * |β|) := by
  wlog hm : m₂ ≤ m₁ generalizing m₁ m₂
  · rw [abs_sub_comm, abs_sub_comm (m₁ : ℝ)]; exact this m₂ m₁ (le_of_not_ge hm)
  obtain ⟨k, rfl⟩ := Int.exists_add_of_le hm
  rw [Int.cast_add, Int.cast_natCast, add_sub_cancel_left, Nat.abs_cast]
  clear hm
  induction k with
  | zero => simp
  | succ k ih =>
    set a : ℝ := β * (2 * ((m₂ : ℝ) + k) + 1)
    have hodd : (1 : ℝ) ≤ |2 * ((m₂ : ℝ) + k) + 1| := by
      exact_mod_cast Int.one_le_abs (show (2 * (m₂ + (k : ℤ)) + 1 : ℤ) ≠ 0 by omega)
    have hstep : |tanh (β * (2 * ((m₂ : ℝ) + (k + 1 : ℕ)))) -
        tanh (β * (2 * ((m₂ : ℝ) + k)))| ≤ tanh (2 * |β|) := by
      rw [show β * (2 * ((m₂ : ℝ) + (k + 1 : ℕ))) = a + β by push_cast; dsimp [a]; ring,
        show β * (2 * ((m₂ : ℝ) + k)) = a - β by dsimp [a]; ring]
      simpa [two_mul] using abs_tanh_add_sub_tanh_sub_le_of_abs_le (a₁ := |β|) (a₂ := a) (h := β)
        (by simpa [a, abs_mul] using mul_le_mul_of_nonneg_left hodd (abs_nonneg β))
    exact ((abs_sub_le _ _ _).trans (add_le_add hstep ih)).trans_eq (by push_cast; ring)

end TanhBounds

/-! ### Measure and unit-interval helpers -/

section Helpers

private theorem integrable_and_integral_ite_decide_lt_ne (a b : unitInterval) (c : ℝ) :
    Integrable (fun u : unitInterval ↦
        if decide ((a : ℝ) < (u : ℝ)) ≠ decide ((b : ℝ) < (u : ℝ)) then c else 0) volume ∧
      ∫ u : unitInterval,
          (if decide ((a : ℝ) < (u : ℝ)) ≠ decide ((b : ℝ) < (u : ℝ)) then c else 0) =
        |(a : ℝ) - (b : ℝ)| * c := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm]; simpa only [ne_comm] using this b a (le_of_not_ge hab)
  have hab' : (a : ℝ) ≤ (b : ℝ) := hab
  have hfun : (fun u : unitInterval ↦
      if decide ((a : ℝ) < (u : ℝ)) ≠ decide ((b : ℝ) < (u : ℝ)) then c else 0) =
      (Set.Ioc a b).indicator (fun _ ↦ c) := by
    funext u; simp only [Set.indicator, Set.mem_Ioc, Subtype.coe_lt_coe]
    by_cases hau : a < u <;> by_cases hbu : b < u
    · simp [hau, hbu, hbu.not_ge]
    · simp [hau, hbu, le_of_not_gt hbu]
    · exact absurd (lt_of_le_of_lt hab hbu) hau
    · simp [hau, hbu]
  rw [hfun]
  refine ⟨(integrable_const c).indicator measurableSet_Ioc, ?_⟩
  rw [integral_indicator_const c measurableSet_Ioc, Measure.real, unitInterval.volume_Ioc,
    smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.2 hab'), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 hab')]

private theorem hammingDist_eq_sum_ite {ι : Type*} [Fintype ι] (a b : ι → Bool) :
    (hammingDist a b : ℝ) = ∑ u, if a u ≠ b u then (1 : ℝ) else 0 := by
  simp [hammingDist, Finset.card_filter]

private theorem sum_ite_ne_update {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Bool) (v : ι)
    (f : ι → ℝ) : (∑ u, if x u ≠ update x v (!x v) u then f u else 0) = f v := by
  rw [← add_sum_erase _ _ (mem_univ v),
    Finset.sum_eq_zero fun u hu ↦ by simp [update_of_ne (ne_of_mem_erase hu)]]
  simp

end Helpers

/-! ### The grand heat-bath coupling -/

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

section Coupling

variable [DecidableEq V] [MeasurableSpace (V → Bool)]

/-- The one-step grand heat-bath coupling of the Ising Glauber rows from `x` and `y`: a uniform
site `w : V` and a uniform draw `u ∈ [0, 1]` drive both `G.isingUpdate β x` and
`G.isingUpdate β y`. -/
noncomputable def isingCoupling (β : ℝ) (x y : V → Bool) : Measure ((V → Bool) × (V → Bool)) :=
  (Fintype.card V : ℝ≥0∞)⁻¹ • ∑ w : V,
    (volume : Measure unitInterval).map fun u ↦ (G.isingUpdate β x (w, u), G.isingUpdate β y (w, u))

/-- The defining formula of `SimpleGraph.isingCoupling`. -/
theorem isingCoupling_def (β : ℝ) (x y : V → Bool) :
    G.isingCoupling β x y = (Fintype.card V : ℝ≥0∞)⁻¹ • ∑ w : V,
      (volume : Measure unitInterval).map
        fun u ↦ (G.isingUpdate β x (w, u), G.isingUpdate β y (w, u)) := (rfl)

private theorem measurable_isingUpdate_pair_left (β : ℝ) (x y : V → Bool) (w : V) :
    Measurable fun u : unitInterval ↦ (G.isingUpdate β x (w, u), G.isingUpdate β y (w, u)) :=
  (G.measurable_isingUpdate_prodMk_left β x w).prodMk (G.measurable_isingUpdate_prodMk_left β y w)

/-- On a nonempty finite graph, the grand heat-bath coupling is a probability measure. -/
instance isProbabilityMeasure_isingCoupling [Nonempty V] (β : ℝ) (x y : V → Bool) :
    IsProbabilityMeasure (G.isingCoupling β x y) := by
  have h (w : V) := Measure.map_apply (μ := (volume : Measure unitInterval))
    (G.measurable_isingUpdate_pair_left β x y w) MeasurableSet.univ
  exact ⟨by simp [isingCoupling_def, h,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]⟩

/-- The grand heat-bath coupling is a finite measure on every finite graph (zero if `V` is
empty). -/
instance isFiniteMeasure_isingCoupling (β : ℝ) (x y : V → Bool) :
    IsFiniteMeasure (G.isingCoupling β x y) := by
  by_cases hV : IsEmpty V
  · exact ⟨by simp [isingCoupling_def]⟩
  · have := not_isEmpty_iff.1 hV; infer_instance

/-- Swapping the two coordinates of `G.isingCoupling β x y` gives `G.isingCoupling β y x`. -/
@[simp]
theorem map_swap_isingCoupling (β : ℝ) (x y : V → Bool) :
    (G.isingCoupling β x y).map Prod.swap = G.isingCoupling β y x := by
  rw [isingCoupling_def, isingCoupling_def, Measure.map_smul _ measurable_swap.aemeasurable,
    Measure.map_finset_sum' measurable_swap.aemeasurable]
  congr 1
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [Measure.map_map measurable_swap (G.measurable_isingUpdate_pair_left β x y w)]; rfl

/-- Driven by a uniform vertex and an independent uniform number in `[0, 1]`, the paired heat-bath
update has law `G.isingCoupling β x y`. -/
theorem isingCoupling_eq_map_prod [MeasurableSpace V] [MeasurableSingletonClass V]
    (β : ℝ) (x y : V → Bool) :
    G.isingCoupling β x y =
      ((Measure.uniformOfFinset (univ : Finset V)).prod (volume : Measure unitInterval)).map
        fun vu ↦ (G.isingUpdate β x vu, G.isingUpdate β y vu) := by
  have hm := (G.measurable_isingUpdate β x).prodMk (G.measurable_isingUpdate β y)
  ext s hs
  have h (w : V) := Measure.map_apply (μ := (volume : Measure unitInterval))
    (G.measurable_isingUpdate_pair_left β x y w) hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), isingCoupling_def]
  simp [lintegral_fintype, mul_sum, mul_comm, h]; rfl

private theorem integral_isingCoupling_of_aestronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (β : ℝ) (x y : V → Bool) {f : (V → Bool) × (V → Bool) → E}
    (hf : AEStronglyMeasurable f (G.isingCoupling β x y)) :
    ∫ p, f p ∂(G.isingCoupling β x y) =
      (Fintype.card V : ℝ)⁻¹ • ∑ w : V,
        ∫ u : unitInterval, f (G.isingUpdate β x (w, u), G.isingUpdate β y (w, u)) := by
  by_cases hV : IsEmpty V
  · simp [isingCoupling_def]
  · have : Nonempty V := not_isEmpty_iff.1 hV
    have hprob (w : V) : IsProbabilityMeasure ((volume : Measure unitInterval).map
        fun u ↦ (G.isingUpdate β x (w, u), G.isingUpdate β y (w, u))) :=
      (Measure.isProbabilityMeasure_map_iff
        (G.measurable_isingUpdate_pair_left β x y w).aemeasurable).2 inferInstance
    have haesm (w : V) : AEStronglyMeasurable f ((volume : Measure unitInterval).map
        fun u ↦ (G.isingUpdate β x (w, u), G.isingUpdate β y (w, u))) := by
      refine hf.mono_ac (Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_)
      rw [isingCoupling_def, smul_apply, _root_.sum_apply, smul_eq_mul, mul_eq_zero] at hs
      exact Finset.sum_eq_zero_iff.1
        (hs.resolve_left (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))) w (mem_univ w)
    obtain ⟨C, hC⟩ := Finite.exists_le fun p ↦ ‖f p‖
    rw [isingCoupling_def, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      integral_finsetSum_measure fun w _ ↦
        have := hprob w; Integrable.of_bound (haesm w) C (Filter.Eventually.of_forall hC)]
    exact congrArg _ (Finset.sum_congr rfl fun w _ ↦
      integral_map (G.measurable_isingUpdate_pair_left β x y w).aemeasurable (haesm w))

variable [MeasurableSingletonClass (V → Bool)]

/-- **The grand heat-bath coupling couples the Glauber rows**, for every real `β` and `x, y`. -/
theorem isCoupling_isingCoupling (β : ℝ) (x y : V → Bool) :
    IsCoupling (G.isingCoupling β x y) ((G.isingGibbs β).glauber x)
      ((G.isingGibbs β).glauber y) := by
  have hfst (a b : V → Bool) : (G.isingCoupling β a b).fst = (G.isingGibbs β).glauber a := by
    rw [Measure.fst, isingCoupling_def, Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_finset_sum' measurable_fst.aemeasurable, glauber_isingGibbs_apply]
    congr 1
    exact Finset.sum_congr rfl fun w _ ↦ by
      rw [Measure.map_map measurable_fst (G.measurable_isingUpdate_pair_left β a b w)]
      exact G.map_volume_isingUpdate β a w
  exact ⟨hfst x y, by rw [← Measure.fst_map_swap, G.map_swap_isingCoupling, hfst y x]⟩

/-- On the diagonal, `G.isingCoupling β x x` is the diagonal coupling of
`(G.isingGibbs β).glauber x`. -/
theorem isingCoupling_self (β : ℝ) (x : V → Bool) :
    G.isingCoupling β x x = ((G.isingGibbs β).glauber x).diagonalCoupling := by
  have hd : Measurable fun z : V → Bool ↦ (z, z) := measurable_id'.prodMk measurable_id'
  rw [← ((G.isingGibbs β).glauber x).measurePreserving_diagonal.map_eq, glauber_isingGibbs_apply,
    Measure.map_smul _ hd.aemeasurable, Measure.map_finset_sum' hd.aemeasurable, isingCoupling_def]
  congr 1
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [← G.map_volume_isingUpdate β x w,
      Measure.map_map hd (G.measurable_isingUpdate_prodMk_left β x w)]; rfl

/-- For `0 ≤ β` and `x ≤ y`, the grand heat-bath coupling is supported on ordered pairs
`p.1 ≤ p.2`. -/
theorem ae_le_isingCoupling {β : ℝ} (hβ : 0 ≤ β) {x y : V → Bool} (hxy : x ≤ y) :
    ∀ᵐ p ∂(G.isingCoupling β x y), p.1 ≤ p.2 := by
  have hzero (w : V) : ((volume : Measure unitInterval).map
      fun u ↦ (G.isingUpdate β x (w, u), G.isingUpdate β y (w, u))) {p | ¬p.1 ≤ p.2} = 0 := by
    rw [Measure.map_apply (G.measurable_isingUpdate_pair_left β x y w)
      (Set.to_countable _).measurableSet,
      show (fun u ↦ (G.isingUpdate β x (w, u), G.isingUpdate β y (w, u))) ⁻¹'
        {p | ¬p.1 ≤ p.2} = ∅ from Set.eq_empty_of_forall_notMem fun u hu ↦
          hu (G.monotone_isingUpdate hβ (w, u) hxy), measure_empty]
  simp [ae_iff, isingCoupling_def, hzero]

/-- Expectation of any function under `G.isingCoupling β x y` as the uniform average over sites of
the integral over the unit interval. -/
theorem integral_isingCoupling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) (x y : V → Bool) (f : (V → Bool) × (V → Bool) → E) :
    ∫ p, f p ∂(G.isingCoupling β x y) =
      (Fintype.card V : ℝ)⁻¹ • ∑ w : V,
        ∫ u : unitInterval, f (G.isingUpdate β x (w, u), G.isingUpdate β y (w, u)) :=
  G.integral_isingCoupling_of_aestronglyMeasurable β x y
    StronglyMeasurable.of_discrete.aestronglyMeasurable

end Coupling

/-! ### Exact expected weighted and Hamming distances -/

section ExactExpectations

private theorem average_integral_sum_ite_ne_isingUpdate [DecidableEq V]
    (β : ℝ) (x y : V → Bool) (wt : V → ℝ) :
    (Fintype.card V : ℝ)⁻¹ * ∑ w : V, ∫ u : unitInterval,
        (∑ v, if G.isingUpdate β x (w, u) v ≠ G.isingUpdate β y (w, u) v then wt v else 0) =
      (1 - (Fintype.card V : ℝ)⁻¹) * (∑ u, if x u ≠ y u then wt u else 0) +
        (Fintype.card V : ℝ)⁻¹ *
          ∑ w, wt w * (|tanh (β * G.neighborSum x w) - tanh (β * G.neighborSum y w)| / 2) := by
  by_cases hV : IsEmpty V
  · simp
  · have : Nonempty V := not_isEmpty_iff.1 hV
    have hsite (w : V) : ∫ u : unitInterval,
        (∑ v, if G.isingUpdate β x (w, u) v ≠ G.isingUpdate β y (w, u) v then wt v else 0) =
        wt w * (|tanh (β * G.neighborSum x w) - tanh (β * G.neighborSum y w)| / 2) +
          ((∑ v, if x v ≠ y v then wt v else 0) - if x w ≠ y w then wt w else 0) := by
      set a := unitInterval.sigmoid (2 * (β * G.neighborSum x w))
      set b := unitInterval.sigmoid (2 * (β * G.neighborSum y w))
      have ha : (a : ℝ) = (1 + tanh (β * G.neighborSum x w)) / 2 := (one_add_tanh_div_two _).symm
      have hb : (b : ℝ) = (1 + tanh (β * G.neighborSum y w)) / 2 := (one_add_tanh_div_two _).symm
      have hfn : (fun u : unitInterval ↦ ∑ v,
          if G.isingUpdate β x (w, u) v ≠ G.isingUpdate β y (w, u) v then wt v else 0) =
          fun u : unitInterval ↦
            (if decide ((a : ℝ) < (u : ℝ)) ≠ decide ((b : ℝ) < (u : ℝ)) then wt w else 0) +
              ((∑ v, if x v ≠ y v then wt v else 0) - if x w ≠ y w then wt w else 0) := by
        funext u
        rw [← add_sum_erase _ _ (mem_univ w),
          Finset.sum_congr rfl fun v hv ↦ by
            rw [G.isingUpdate_apply_of_ne β x (w, u) (ne_of_mem_erase hv),
              G.isingUpdate_apply_of_ne β y (w, u) (ne_of_mem_erase hv)],
          sum_erase_eq_sub (mem_univ w), isingUpdate_def, isingUpdate_def, update_self,
          update_self, ← ha, ← hb]
      obtain ⟨hint, heq⟩ := integrable_and_integral_ite_decide_lt_ne a b (wt w)
      rw [hfn, integral_add hint (integrable_const _), heq, ha, hb, mul_comm,
        show (1 + tanh (β * G.neighborSum x w)) / 2 - (1 + tanh (β * G.neighborSum y w)) / 2 =
          (tanh (β * G.neighborSum x w) - tanh (β * G.neighborSum y w)) / 2 by ring,
        abs_div, abs_two, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    simp_rw [hsite, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.2 Fintype.card_ne_zero]; ring

variable [DecidableEq V] [MeasurableSpace (V → Bool)] [MeasurableSingletonClass (V → Bool)]

/-- **Exact expected weighted disagreement** under `G.isingCoupling β x y`, for every real `β`,
every pair `x, y`, and every vertex weight function `wt : V → ℝ`. -/
theorem integral_sum_ite_ne_isingCoupling (β : ℝ) (x y : V → Bool) (wt : V → ℝ) :
    ∫ p, (∑ u, if p.1 u ≠ p.2 u then wt u else 0) ∂(G.isingCoupling β x y) =
      (1 - (Fintype.card V : ℝ)⁻¹) * (∑ u, if x u ≠ y u then wt u else 0) +
        (Fintype.card V : ℝ)⁻¹ *
          ∑ w, wt w * (|tanh (β * G.neighborSum x w) - tanh (β * G.neighborSum y w)| / 2) := by
  rw [G.integral_isingCoupling, smul_eq_mul, G.average_integral_sum_ite_ne_isingUpdate]

/-- **Exact expected Hamming distance** under `G.isingCoupling β x y`, for every real `β` and
pair `x, y`. -/
theorem integral_hammingDist_isingCoupling (β : ℝ) (x y : V → Bool) :
    ∫ p, (hammingDist p.1 p.2 : ℝ) ∂(G.isingCoupling β x y) =
      (1 - (Fintype.card V : ℝ)⁻¹) * hammingDist x y +
        (Fintype.card V : ℝ)⁻¹ *
          ∑ w, |tanh (β * G.neighborSum x w) - tanh (β * G.neighborSum y w)| / 2 := by
  simpa only [hammingDist_eq_sum_ite, one_mul] using
    G.integral_sum_ite_ne_isingCoupling β x y (fun _ ↦ 1)

/-- **Exact expected Hamming distance for a single-spin flip** under `G.isingCoupling`: the
disagreement term sums only over the neighbours of the flipped vertex `v`. -/
theorem integral_hammingDist_isingCoupling_update (β : ℝ) (x : V → Bool) (v : V) :
    ∫ p, (hammingDist p.1 p.2 : ℝ) ∂(G.isingCoupling β x (update x v (!x v))) =
      1 - (Fintype.card V : ℝ)⁻¹ +
        (Fintype.card V : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset v,
          |tanh (β * (G.neighborSum x w - spin x v + 1)) -
            tanh (β * (G.neighborSum x w - spin x v - 1))| / 2 := by
  rw [G.integral_hammingDist_isingCoupling,
    hammingDist_update_eq_one x v (Bool.not_ne_self _).symm, Nat.cast_one, mul_one]
  congr 2
  rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset v))]
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hupd : G.neighborSum (update x v (!x v)) w = G.neighborSum x w - 2 * spin x v := by
      rw [G.neighborSum_update_of_adj ((G.mem_neighborFinset v w).1 hw).symm x (!x v),
        show spin (update x v (!x v)) v = -spin x v by cases hx : x v <;> simp [hx]]; ring
    rw [hupd]
    cases hx : x v
    · simp only [spin_of_false hx]; congr 4 <;> ring
    · simp only [spin_of_true hx]; rw [abs_sub_comm]; congr 4 <;> ring
  · intro w _ hw
    rw [G.neighborSum_update_of_not_adj (fun h ↦ hw ((G.mem_neighborFinset v w).2 h.symm)) x (!x v),
      sub_self, abs_zero, zero_div]

end ExactExpectations

/-! ### Optimality and universal lower bounds -/

section Optimality

variable [MeasurableSpace (V → Bool)] [MeasurableSingletonClass (V → Bool)]

private theorem isFiniteMeasure_glauber_isingGibbs (β : ℝ) (x : V → Bool) :
    IsFiniteMeasure ((G.isingGibbs β).glauber x) := ⟨by
  classical
  rw [← (G.isCoupling_isingCoupling β x x).fst_eq, Measure.fst_univ]; exact measure_lt_top _ _⟩

private theorem integral_glauber_isingGibbs [DecidableEq V] (β : ℝ) (x : V → Bool)
    (g : (V → Bool) → ℝ) :
    ∫ z, g z ∂((G.isingGibbs β).glauber x) =
      (Fintype.card V : ℝ)⁻¹ * ∑ w : V,
        ((1 + tanh (β * G.neighborSum x w)) / 2 * g (update x w false) +
          (1 - tanh (β * G.neighborSum x w)) / 2 * g (update x w true)) := by
  have hint (c : ℝ) (z : V → Bool) : Integrable g (ENNReal.ofReal c • Measure.dirac z) :=
    (integrable_dirac (f := g) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [glauber_isingGibbs_apply, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, integral_finsetSum_measure fun w _ ↦ (hint _ _).add_measure (hint _ _)]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [integral_add_measure (hint _ _) (hint _ _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by linarith [neg_one_lt_tanh (β * G.neighborSum x w)]),
    ENNReal.toReal_ofReal (by linarith [tanh_lt_one (β * G.neighborSum x w)]),
    smul_eq_mul, smul_eq_mul]

private theorem integral_apply_glauber_isingGibbs (β : ℝ) (x : V → Bool) (u : V) (c : Bool → ℝ) :
    ∫ z, c (z u) ∂((G.isingGibbs β).glauber x) =
      (1 - (Fintype.card V : ℝ)⁻¹) * c (x u) +
        (Fintype.card V : ℝ)⁻¹ * ((1 + tanh (β * G.neighborSum x u)) / 2 * c false +
          (1 - tanh (β * G.neighborSum x u)) / 2 * c true) := by
  classical
  have : Nonempty V := ⟨u⟩
  rw [G.integral_glauber_isingGibbs, ← add_sum_erase _ _ (mem_univ u),
    Finset.sum_congr rfl fun w hw ↦
      show (1 + tanh (β * G.neighborSum x w)) / 2 * c (update x w false u) +
        (1 - tanh (β * G.neighborSum x w)) / 2 * c (update x w true u) = c (x u) by
        rw [update_of_ne (ne_of_mem_erase hw).symm, update_of_ne (ne_of_mem_erase hw).symm]; ring,
    sum_const, card_erase_of_mem (mem_univ u), card_univ, nsmul_eq_mul,
    Nat.cast_sub (Fintype.card_pos (α := V)), Nat.cast_one, update_self, update_self]
  field_simp [Nat.cast_ne_zero.2 Fintype.card_ne_zero]; ring

/-- One-step Ising Glauber expectation of any coordinate-additive observable `∑ u, c u (z u)`. -/
theorem integral_sum_glauber_isingGibbs (β : ℝ) (x : V → Bool) (c : V → Bool → ℝ) :
    ∫ z, (∑ u, c u (z u)) ∂((G.isingGibbs β).glauber x) =
      (1 - (Fintype.card V : ℝ)⁻¹) * (∑ u, c u (x u)) +
        (Fintype.card V : ℝ)⁻¹ * ∑ w,
          ((1 + tanh (β * G.neighborSum x w)) / 2 * c w false +
            (1 - tanh (β * G.neighborSum x w)) / 2 * c w true) := by
  have : IsFiniteMeasure ((G.isingGibbs β).glauber x) := G.isFiniteMeasure_glauber_isingGibbs β x
  rw [integral_finsetSum _ fun u _ ↦ Integrable.of_finite]
  simp_rw [G.integral_apply_glauber_isingGibbs]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]

/-- Expected number of spins `-1` (values `true`) after one step of the Ising Glauber dynamics. -/
theorem integral_sum_bit_glauber_isingGibbs (β : ℝ) (x : V → Bool) :
    ∫ z, (∑ u, bit z u) ∂((G.isingGibbs β).glauber x) =
      (1 - (Fintype.card V : ℝ)⁻¹) * (∑ u, bit x u) +
        (Fintype.card V : ℝ)⁻¹ * ∑ w, (1 - tanh (β * G.neighborSum x w)) / 2 := by
  simpa [bit_def] using G.integral_sum_glauber_isingGibbs β x fun _ b ↦ if b then 1 else 0

private theorem integral_sub_le_integral_hammingDist {μ ν : Measure (V → Bool)}
    {γ : Measure ((V → Bool) × (V → Bool))} [IsFiniteMeasure μ] (hγ : IsCoupling γ μ ν)
    (F : (V → Bool) → ℝ) (hlip : ∀ a b, F a - F b ≤ (hammingDist a b : ℝ)) :
    ∫ z, F z ∂μ - ∫ z, F z ∂ν ≤ ∫ p, (hammingDist p.1 p.2 : ℝ) ∂γ := by
  have : IsFiniteMeasure γ := hγ.isFiniteMeasure
  rw [← hγ.integral_comp_fst StronglyMeasurable.of_discrete.aestronglyMeasurable,
    ← hγ.integral_comp_snd StronglyMeasurable.of_discrete.aestronglyMeasurable,
    ← integral_sub Integrable.of_finite Integrable.of_finite]
  exact integral_mono Integrable.of_finite Integrable.of_finite fun p ↦ hlip p.1 p.2

private theorem integral_hammingDist_isingCoupling_le_of_isCoupling_le [DecidableEq V] {β : ℝ}
    (hβ : 0 ≤ β) {x y : V → Bool} (hxy : x ≤ y) {γ : Measure ((V → Bool) × (V → Bool))}
    (hγ : IsCoupling γ ((G.isingGibbs β).glauber x) ((G.isingGibbs β).glauber y)) :
    ∫ p, (hammingDist p.1 p.2 : ℝ) ∂(G.isingCoupling β x y) ≤
      ∫ p, (hammingDist p.1 p.2 : ℝ) ∂γ := by
  have : IsFiniteMeasure ((G.isingGibbs β).glauber x) := G.isFiniteMeasure_glauber_isingGibbs β x
  let F : (V → Bool) → ℝ := fun z ↦ -(∑ u, bit z u)
  have hlip (a b : V → Bool) : F a - F b ≤ (hammingDist a b : ℝ) := by
    simp only [F, hammingDist, Finset.card_filter, Nat.cast_sum, neg_sub_neg,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun u _ ↦ by cases ha : a u <;> cases hb : b u <;> simp [ha, hb]
  have hF_diff : (∑ u, bit y u) - ∑ u, bit x u = (hammingDist x y : ℝ) := by
    simp only [hammingDist, Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by
      have := hxy u; cases hx : x u <;> cases hy : y u <;> simp_all [Bool.le_iff_imp]
  have hsum : (∑ w, (1 - tanh (β * G.neighborSum y w)) / 2) -
      ∑ w, (1 - tanh (β * G.neighborSum x w)) / 2 =
      ∑ w, |tanh (β * G.neighborSum x w) - tanh (β * G.neighborSum y w)| / 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by
      rw [abs_of_nonneg (sub_nonneg.2 (tanh_strictMono.monotone
        (mul_le_mul_of_nonneg_left (G.antitone_neighborSum w hxy) hβ)))]; ring
  calc ∫ p, (hammingDist p.1 p.2 : ℝ) ∂(G.isingCoupling β x y)
      = ∫ z, F z ∂((G.isingGibbs β).glauber x) - ∫ z, F z ∂((G.isingGibbs β).glauber y) := by
        simp only [F, integral_neg, integral_sum_bit_glauber_isingGibbs,
          integral_hammingDist_isingCoupling, ← hF_diff, ← hsum]; ring
    _ ≤ ∫ p, (hammingDist p.1 p.2 : ℝ) ∂γ := integral_sub_le_integral_hammingDist hγ F hlip

/-- **Optimality of the monotone grand coupling.** For `0 ≤ β` and comparable configurations
`x ≤ y` or `y ≤ x`, `G.isingCoupling β x y` achieves the minimum expected Hamming distance among
all couplings of the two Glauber rows. -/
theorem integral_hammingDist_isingCoupling_le_of_isCoupling [DecidableEq V] {β : ℝ} (hβ : 0 ≤ β)
    {x y : V → Bool} (hxy : x ≤ y ∨ y ≤ x) {γ : Measure ((V → Bool) × (V → Bool))}
    (hγ : IsCoupling γ ((G.isingGibbs β).glauber x) ((G.isingGibbs β).glauber y)) :
    ∫ p, (hammingDist p.1 p.2 : ℝ) ∂(G.isingCoupling β x y) ≤
      ∫ p, (hammingDist p.1 p.2 : ℝ) ∂γ := by
  rcases hxy with hle | hle
  · exact G.integral_hammingDist_isingCoupling_le_of_isCoupling_le hβ hle hγ
  · have hswap := G.integral_hammingDist_isingCoupling_le_of_isCoupling_le hβ hle hγ.swap
    rw [← G.map_swap_isingCoupling β x y,
      integral_map measurable_swap.aemeasurable StronglyMeasurable.of_discrete.aestronglyMeasurable,
      integral_map measurable_swap.aemeasurable
        StronglyMeasurable.of_discrete.aestronglyMeasurable] at hswap
    simpa only [Prod.fst_swap, Prod.snd_swap, hammingDist_comm] using hswap

/-- **Universal single-flip lower bound.** For every graph `G`, real `β`, `x`, `v`, and coupling
`γ` of the Glauber rows at `x` and `update x v (!x v)`, the expected Hamming distance is at least
`1 - |V|⁻¹`. -/
theorem one_sub_inv_card_le_integral_hammingDist_of_isCoupling [DecidableEq V] (β : ℝ)
    (x : V → Bool) (v : V) {γ : Measure ((V → Bool) × (V → Bool))}
    (hγ : IsCoupling γ ((G.isingGibbs β).glauber x)
      ((G.isingGibbs β).glauber (update x v (!x v)))) :
    1 - (Fintype.card V : ℝ)⁻¹ ≤ ∫ p, (hammingDist p.1 p.2 : ℝ) ∂γ := by
  have : IsFiniteMeasure ((G.isingGibbs β).glauber x) := G.isFiniteMeasure_glauber_isingGibbs β x
  let c : Bool → ℝ := fun b ↦ if b = x v then 1 else 0
  have hlip (a b : V → Bool) : c (a v) - c (b v) ≤ (hammingDist a b : ℝ) := by
    by_cases hab : a v = b v
    · simp [c, hab]
    · have hpos : (1 : ℝ) ≤ (hammingDist a b : ℝ) := by
        exact_mod_cast Finset.card_pos.2 ⟨v, by simp [hab]⟩
      dsimp only [c]; split_ifs <;> linarith
  calc 1 - (Fintype.card V : ℝ)⁻¹
      = ∫ z, c (z v) ∂((G.isingGibbs β).glauber x) -
          ∫ z, c (z v) ∂((G.isingGibbs β).glauber (update x v (!x v))) := by
        rw [G.integral_apply_glauber_isingGibbs, G.integral_apply_glauber_isingGibbs,
          neighborSum_update_self, update_self]
        simp [c]
    _ ≤ ∫ p, (hammingDist p.1 p.2 : ℝ) ∂γ :=
        integral_sub_le_integral_hammingDist hγ (fun z ↦ c (z v)) hlip

end Optimality

/-! ### Weighted and Hamming contraction bounds -/

section ContractionBounds

private theorem abs_neighborSum_sub_le_two_mul_card (x y : V → Bool) (w : V) :
    |G.neighborSum x w - G.neighborSum y w| ≤ 2 * #{u ∈ G.neighborFinset w | x u ≠ y u} := by
  rw [neighborSum_def, neighborSum_def, ← Finset.sum_sub_distrib]
  calc |∑ u ∈ G.neighborFinset w, (spin x u - spin y u)|
      ≤ ∑ u ∈ G.neighborFinset w, |spin x u - spin y u| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ u ∈ G.neighborFinset w, if x u ≠ y u then (2 : ℝ) else 0 :=
        Finset.sum_congr rfl fun u _ ↦ by cases hx : x u <;> cases hy : y u <;> norm_num [hx, hy]
    _ = 2 * #{u ∈ G.neighborFinset w | x u ≠ y u} := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
          mul_comm]

private theorem abs_tanh_neighborSum_sub_le (β : ℝ) (x y : V → Bool) (w : V) :
    |tanh (β * G.neighborSum x w) - tanh (β * G.neighborSum y w)| / 2 ≤
      #{u ∈ G.neighborFinset w | x u ≠ y u} * tanh |β| := by
  have huv : |β * G.neighborSum x w - β * G.neighborSum y w| ≤
      2 * #{u ∈ G.neighborFinset w | x u ≠ y u} * |β| := by
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left (G.abs_neighborSum_sub_le_two_mul_card x y w)
      (abs_nonneg β)).trans_eq (by ring)
  linarith [abs_tanh_sub_tanh_le_two_mul_nat_mul_tanh huv]

private theorem abs_tanh_neighborSum_sub_le_of_even_adj (β : ℝ) {x y : V → Bool}
    (heven : ∀ w, (∃ u, G.Adj w u ∧ x u ≠ y u) → Even (G.degree w)) (w : V) :
    |tanh (β * G.neighborSum x w) - tanh (β * G.neighborSum y w)| / 2 ≤
      #{u ∈ G.neighborFinset w | x u ≠ y u} * (tanh (2 * |β|) / 2) := by
  have hpos : 0 ≤ tanh (2 * |β|) := tanh_nonneg_iff.2 (by positivity)
  by_cases hdiff : ∃ u, G.Adj w u ∧ x u ≠ y u
  · obtain ⟨d, hd⟩ := heven w hdiff
    let m : (V → Bool) → ℤ := fun z ↦ (d : ℤ) - #{u ∈ G.neighborFinset w | z u}
    have hm (z : V → Bool) : G.neighborSum z w = 2 * (m z : ℝ) := by
      rw [neighborSum_eq_degree_sub, hd]; push_cast [m]; ring
    have hdiff' : |(m x : ℝ) - m y| ≤ #{u ∈ G.neighborFinset w | x u ≠ y u} := by
      have h2 := G.abs_neighborSum_sub_le_two_mul_card x y w
      rw [hm x, hm y, ← mul_sub, abs_mul, abs_two] at h2; linarith
    have ht := abs_tanh_two_mul_int_sub_le β (m x) (m y)
    rw [← hm x, ← hm y] at ht
    linarith [mul_le_mul_of_nonneg_right hdiff' hpos]
  · have hsame : G.neighborSum x w = G.neighborSum y w := by
      rw [neighborSum_def, neighborSum_def]
      exact Finset.sum_congr rfl fun u hu ↦ by
        rw [spin_def, spin_def, by_contra fun hne ↦ hdiff ⟨u, (G.mem_neighborFinset w u).1 hu, hne⟩]
    rw [hsame, sub_self, abs_zero, zero_div]; positivity

private theorem sum_weight_mul_card_filter_neighborFinset (x y : V → Bool) (wt : V → ℝ) :
    (∑ w : V, wt w * #{u ∈ G.neighborFinset w | x u ≠ y u}) =
      ∑ u : V, if x u ≠ y u then ∑ w ∈ G.neighborFinset u, wt w else 0 := by
  calc (∑ w : V, wt w * #{u ∈ G.neighborFinset w | x u ≠ y u})
      = ∑ w : V, ∑ u ∈ G.neighborFinset w, if x u ≠ y u then wt w else 0 :=
        Finset.sum_congr rfl fun w _ ↦ by
          rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_filter]
    _ = ∑ u : V, ∑ w ∈ G.neighborFinset u, if x u ≠ y u then wt w else 0 :=
        G.sum_neighborFinset_comm fun w u ↦ if x u ≠ y u then wt w else 0
    _ = ∑ u : V, if x u ≠ y u then ∑ w ∈ G.neighborFinset u, wt w else 0 :=
        Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp

variable [DecidableEq V] [MeasurableSpace (V → Bool)]

private theorem integral_sum_ite_ne_isingCoupling_le_of_siteBound {β c : ℝ} {x y : V → Bool}
    {wt : V → ℝ} (hwt : ∀ w, 0 ≤ wt w)
    (hsite : ∀ w, |tanh (β * G.neighborSum x w) - tanh (β * G.neighborSum y w)| / 2 ≤
      #{u ∈ G.neighborFinset w | x u ≠ y u} * c) :
    ∫ p, (∑ u, if p.1 u ≠ p.2 u then wt u else 0) ∂(G.isingCoupling β x y) ≤
      (1 - (Fintype.card V : ℝ)⁻¹) * (∑ u, if x u ≠ y u then wt u else 0) +
        (Fintype.card V : ℝ)⁻¹ * c *
          ∑ u, if x u ≠ y u then ∑ w ∈ G.neighborFinset u, wt w else 0 := by
  have hterm (w : V) : wt w * (|tanh (β * G.neighborSum x w) - tanh (β * G.neighborSum y w)| / 2) ≤
      c * (wt w * #{u ∈ G.neighborFinset w | x u ≠ y u}) :=
    (mul_le_mul_of_nonneg_left (hsite w) (hwt w)).trans_eq (by ring)
  by_cases hmeas : AEStronglyMeasurable
      (fun p : (V → Bool) × (V → Bool) ↦ ∑ u, if p.1 u ≠ p.2 u then wt u else 0)
      (G.isingCoupling β x y)
  · rw [G.integral_isingCoupling_of_aestronglyMeasurable _ _ _ hmeas, smul_eq_mul,
      G.average_integral_sum_ite_ne_isingUpdate, ← G.sum_weight_mul_card_filter_neighborFinset,
      mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦ hterm w) (by positivity))
  · rw [integral_undef fun hi ↦ hmeas hi.aestronglyMeasurable,
      ← G.sum_weight_mul_card_filter_neighborFinset, mul_assoc]
    refine add_nonneg ?_ (mul_nonneg (by positivity) (by
      rw [Finset.mul_sum]
      exact Finset.sum_nonneg fun w _ ↦ (mul_nonneg (hwt w) (by positivity)).trans (hterm w)))
    by_cases hV : IsEmpty V
    · simp
    · exact mul_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ (Nat.one_le_cast.2
        (Fintype.card_pos_iff.2 (not_isEmpty_iff.1 hV)))))
        (Finset.sum_nonneg fun u _ ↦ by split_ifs <;> [exact hwt u; exact le_rfl])

private theorem integral_hammingDist_isingCoupling_le_of_siteBound {β c : ℝ} (hc : 0 ≤ c)
    {x y : V → Bool}
    (hsite : ∀ w, |tanh (β * G.neighborSum x w) - tanh (β * G.neighborSum y w)| / 2 ≤
      #{u ∈ G.neighborFinset w | x u ≠ y u} * c) :
    ∫ p, (hammingDist p.1 p.2 : ℝ) ∂(G.isingCoupling β x y) ≤
      (1 - (1 - G.maxDegree * c) / Fintype.card V) * hammingDist x y := by
  have h1 := G.integral_sum_ite_ne_isingCoupling_le_of_siteBound (wt := fun _ ↦ 1)
    (fun _ ↦ zero_le_one) hsite
  simp_rw [← hammingDist_eq_sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_neighborFinset_eq_degree] at h1
  have hdeg : (∑ u, if x u ≠ y u then (G.degree u : ℝ) else 0) ≤
      (G.maxDegree : ℝ) * hammingDist x y := by
    rw [hammingDist_eq_sum_ite, Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ ↦ by
      split_ifs <;> simp [(Nat.cast_le (α := ℝ)).2 (G.degree_le_maxDegree u)]
  exact (h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdeg
    (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) hc)))).trans_eq (by ring)

/-- **Weighted one-step contraction bound** for `G.isingCoupling β x y`, holding for every real `β`,
every pair `x, y`, and every nonnegative vertex weight function `wt`. -/
theorem integral_sum_ite_ne_isingCoupling_le (β : ℝ) (x y : V → Bool) {wt : V → ℝ}
    (hwt : ∀ w, 0 ≤ wt w) :
    ∫ p, (∑ u, if p.1 u ≠ p.2 u then wt u else 0) ∂(G.isingCoupling β x y) ≤
      (1 - (Fintype.card V : ℝ)⁻¹) * (∑ u, if x u ≠ y u then wt u else 0) +
        (Fintype.card V : ℝ)⁻¹ * tanh |β| *
          ∑ u, if x u ≠ y u then ∑ w ∈ G.neighborFinset u, wt w else 0 :=
  G.integral_sum_ite_ne_isingCoupling_le_of_siteBound hwt (G.abs_tanh_neighborSum_sub_le β x y)

/-- **Even-degree weighted one-step contraction bound**: whenever every neighbour of every
differing site has even degree, `tanh |β|` improves to `tanh (2 * |β|) / 2`, for every real `β`
and every nonnegative weight `wt`. -/
theorem integral_sum_ite_ne_isingCoupling_le_of_even (β : ℝ) (x y : V → Bool)
    (heven : ∀ w, (∃ u, G.Adj w u ∧ x u ≠ y u) → Even (G.degree w)) {wt : V → ℝ}
    (hwt : ∀ w, 0 ≤ wt w) :
    ∫ p, (∑ u, if p.1 u ≠ p.2 u then wt u else 0) ∂(G.isingCoupling β x y) ≤
      (1 - (Fintype.card V : ℝ)⁻¹) * (∑ u, if x u ≠ y u then wt u else 0) +
        (Fintype.card V : ℝ)⁻¹ * (tanh (2 * |β|) / 2) *
          ∑ u, if x u ≠ y u then ∑ w ∈ G.neighborFinset u, wt w else 0 :=
  G.integral_sum_ite_ne_isingCoupling_le_of_siteBound hwt
    (G.abs_tanh_neighborSum_sub_le_of_even_adj β heven)

/-- Weighted one-step contraction bound for a single-spin flip at `v`. -/
theorem integral_sum_ite_ne_isingCoupling_update_le (β : ℝ) (x : V → Bool) (v : V)
    {wt : V → ℝ} (hwt : ∀ w, 0 ≤ wt w) :
    ∫ p, (∑ u, if p.1 u ≠ p.2 u then wt u else 0) ∂(G.isingCoupling β x (update x v (!x v))) ≤
      (1 - (Fintype.card V : ℝ)⁻¹) * wt v +
        (Fintype.card V : ℝ)⁻¹ * tanh |β| * ∑ w ∈ G.neighborFinset v, wt w := by
  simpa only [sum_ite_ne_update] using
    G.integral_sum_ite_ne_isingCoupling_le β x (update x v (!x v)) hwt

/-- Even-neighbour weighted one-step contraction bound for a single-spin flip at `v`. -/
theorem integral_sum_ite_ne_isingCoupling_update_le_of_even (β : ℝ) (x : V → Bool) (v : V)
    (heven : ∀ w, G.Adj v w → Even (G.degree w)) {wt : V → ℝ} (hwt : ∀ w, 0 ≤ wt w) :
    ∫ p, (∑ u, if p.1 u ≠ p.2 u then wt u else 0) ∂(G.isingCoupling β x (update x v (!x v))) ≤
      (1 - (Fintype.card V : ℝ)⁻¹) * wt v +
        (Fintype.card V : ℝ)⁻¹ * (tanh (2 * |β|) / 2) * ∑ w ∈ G.neighborFinset v, wt w := by
  simpa only [sum_ite_ne_update] using
    G.integral_sum_ite_ne_isingCoupling_le_of_even β x (update x v (!x v))
      (fun w ⟨u, hwu, hne⟩ ↦ by
        have huv : u = v := by_contra fun h ↦ hne (by simp [update_of_ne h])
        exact heven w (huv ▸ hwu.symm)) hwt

/-- **Global one-step Hamming contraction bound** for `G.isingCoupling β x y`, holding for every
real `β` and every pair `x, y`. -/
theorem integral_hammingDist_isingCoupling_le (β : ℝ) (x y : V → Bool) :
    ∫ p, (hammingDist p.1 p.2 : ℝ) ∂(G.isingCoupling β x y) ≤
      (1 - (1 - G.maxDegree * tanh |β|) / Fintype.card V) * hammingDist x y :=
  G.integral_hammingDist_isingCoupling_le_of_siteBound (tanh_nonneg_iff.2 (abs_nonneg β))
    (G.abs_tanh_neighborSum_sub_le β x y)

/-- **Even-degree global one-step Hamming contraction bound** for `G.isingCoupling β x y`, holding
for every real `β` and every pair `x, y` whose differing sites have only even-degree neighbours. -/
theorem integral_hammingDist_isingCoupling_le_of_even (β : ℝ) (x y : V → Bool)
    (heven : ∀ w, (∃ u, G.Adj w u ∧ x u ≠ y u) → Even (G.degree w)) :
    ∫ p, (hammingDist p.1 p.2 : ℝ) ∂(G.isingCoupling β x y) ≤
      (1 - (1 - G.maxDegree / 2 * tanh (2 * |β|)) / Fintype.card V) * hammingDist x y :=
  (G.integral_hammingDist_isingCoupling_le_of_siteBound
    (div_nonneg (tanh_nonneg_iff.2 (by positivity)) zero_le_two)
    (G.abs_tanh_neighborSum_sub_le_of_even_adj β heven)).trans_eq (by ring)

/-- **Local-degree single-flip Hamming contraction bound** for `G.isingCoupling`, controlled by
`G.degree v` for every real `β`. -/
theorem integral_hammingDist_isingCoupling_update_le (β : ℝ) (x : V → Bool) (v : V) :
    ∫ p, (hammingDist p.1 p.2 : ℝ) ∂(G.isingCoupling β x (update x v (!x v))) ≤
      1 - (1 - G.degree v * tanh |β|) / Fintype.card V := by
  have h1 := G.integral_sum_ite_ne_isingCoupling_update_le β x v (fun _ ↦ zero_le_one)
  simp_rw [← hammingDist_eq_sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_neighborFinset_eq_degree] at h1
  exact h1.trans_eq (by ring)

/-- **Even-neighbour single-flip Hamming contraction bound**: when every neighbour of `v` has even
degree, the single-flip expected Hamming distance is at most
`1 - (1 - (deg v / 2) * tanh (2 * |β|)) / |V|`, for every real `β`. -/
theorem integral_hammingDist_isingCoupling_update_le_of_even (β : ℝ) (x : V → Bool) (v : V)
    (heven : ∀ w, G.Adj v w → Even (G.degree w)) :
    ∫ p, (hammingDist p.1 p.2 : ℝ) ∂(G.isingCoupling β x (update x v (!x v))) ≤
      1 - (1 - G.degree v / 2 * tanh (2 * |β|)) / Fintype.card V := by
  have h1 := G.integral_sum_ite_ne_isingCoupling_update_le_of_even β x v heven
    (fun _ ↦ zero_le_one)
  simp_rw [← hammingDist_eq_sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_neighborFinset_eq_degree] at h1
  exact h1.trans_eq (by ring)

variable [MeasurableSingletonClass (V → Bool)]

/-- **One-step Hamming coupling of the Ising heat bath.** For `0 ≤ β`, two configurations differing
only at `v` have one-step Glauber rows admitting a coupling whose expected Hamming distance is at
most `1 - (1 - Δ * tanh β) / n`. -/
theorem exists_isCoupling_integral_hammingDist_le {β : ℝ} (hβ : 0 ≤ β) (x : V → Bool) (v : V) :
    ∃ γ : Measure ((V → Bool) × (V → Bool)),
      IsCoupling γ ((G.isingGibbs β).glauber x)
        ((G.isingGibbs β).glauber (update x v (!x v))) ∧
      ∫ p, (hammingDist p.1 p.2 : ℝ) ∂γ ≤
        1 - (1 - G.maxDegree * tanh β) / Fintype.card V := by
  refine ⟨G.isingCoupling β x (update x v (!x v)), G.isCoupling_isingCoupling β x _, ?_⟩
  have h := G.integral_hammingDist_isingCoupling_le β x (update x v (!x v))
  rwa [hammingDist_update_eq_one x v (Bool.not_ne_self _).symm, Nat.cast_one, mul_one,
    abs_of_nonneg hβ] at h

/-- **One-step Hamming coupling on an even-degree graph.** When every vertex of `G` has even degree
and `0 ≤ β`, the single-flip bound improves to `1 - (1 - (Δ / 2) * tanh (2 * β)) / n`. -/
theorem exists_isCoupling_integral_hammingDist_le_of_even
    (heven : ∀ w, Even (G.degree w)) {β : ℝ} (hβ : 0 ≤ β) (x : V → Bool) (v : V) :
    ∃ γ : Measure ((V → Bool) × (V → Bool)),
      IsCoupling γ ((G.isingGibbs β).glauber x)
        ((G.isingGibbs β).glauber (update x v (!x v))) ∧
      ∫ p, (hammingDist p.1 p.2 : ℝ) ∂γ ≤
        1 - (1 - G.maxDegree / 2 * tanh (2 * β)) / Fintype.card V := by
  refine ⟨G.isingCoupling β x (update x v (!x v)), G.isCoupling_isingCoupling β x _, ?_⟩
  have h := G.integral_hammingDist_isingCoupling_le_of_even β x (update x v (!x v))
    (fun w _ ↦ heven w)
  rwa [hammingDist_update_eq_one x v (Bool.not_ne_self _).symm, Nat.cast_one, mul_one,
    abs_of_nonneg hβ] at h

end ContractionBounds

/-! ### Sharpness, attainment, and necessity examples -/

section Examples

private theorem tanh_log_eq {r : ℝ} (hr : 0 < r) : tanh (log r) = (r ^ 2 - 1) / (r ^ 2 + 1) := by
  rw [tanh_eq, exp_neg, exp_log hr]; have hne : r ≠ 0 := hr.ne'; field_simp

private theorem tanh_two_mul_log_eq {r : ℝ} (hr : 0 < r) :
    tanh (2 * log r) = (r ^ 4 - 1) / (r ^ 4 + 1) := by
  rw [show 2 * log r = log (r ^ (2 : ℕ)) by rw [log_pow]; ring, tanh_log_eq (by positivity)]; ring

private theorem neighborSum_const_false (w : V) : G.neighborSum (fun _ ↦ false) w = G.degree w := by
  simp [neighborSum_eq_degree_sub]

/-- Attainment on `K₂` at `exp β = 6 / 5`: the grand coupling attains `36 / 61` and is optimal. -/
example [MeasurableSpace (Fin 2 → Bool)] [MeasurableSingletonClass (Fin 2 → Bool)] :
    let G : SimpleGraph (Fin 2) := ⊤; let β := log (6 / 5); let x : Fin 2 → Bool := fun _ ↦ false
    ∫ p, (hammingDist p.1 p.2 : ℝ) ∂(G.isingCoupling β x (update x 0 (!x 0))) = 36 / 61 ∧
      ∀ γ, IsCoupling γ ((G.isingGibbs β).glauber x)
        ((G.isingGibbs β).glauber (update x 0 (!x 0))) →
        36 / 61 ≤ ∫ p, (hammingDist p.1 p.2 : ℝ) ∂γ := by
  intro G β x
  have hexact : ∫ p, (hammingDist p.1 p.2 : ℝ) ∂(G.isingCoupling β x (update x 0 (!x 0))) =
      36 / 61 := by
    rw [G.integral_hammingDist_isingCoupling_update, show G.neighborFinset 0 = {1} by decide,
      Finset.sum_singleton, G.neighborSum_const_false, show G.degree 1 = 1 by decide,
      Nat.cast_one, show spin x 0 = 1 by simp [x], sub_self, zero_add, zero_sub, mul_one,
      mul_neg_one, tanh_neg, Fintype.card_fin, tanh_log_eq (by norm_num)]; norm_num
  exact ⟨hexact, fun γ hγ ↦ hexact ▸ G.integral_hammingDist_isingCoupling_le_of_isCoupling
    (log_nonneg (by norm_num)) (Or.inl fun i ↦ by fin_cases i <;> simp [x]) hγ⟩

/-- Necessity of `0 ≤ β` in `exists_isCoupling_integral_hammingDist_le`: on `K₂` with
`exp β = 1 / 2`, every coupling has expected Hamming distance `≥ 1 / 2 > 1 / 5`. -/
example [MeasurableSpace (Fin 2 → Bool)] [MeasurableSingletonClass (Fin 2 → Bool)] :
    let G : SimpleGraph (Fin 2) := ⊤; let β := log (1 / 2); let x : Fin 2 → Bool := fun _ ↦ false
    ¬∃ γ, IsCoupling γ ((G.isingGibbs β).glauber x) ((G.isingGibbs β).glauber (update x 0 (!x 0))) ∧
      ∫ p, (hammingDist p.1 p.2 : ℝ) ∂γ ≤
        1 - (1 - G.maxDegree * tanh β) / Fintype.card (Fin 2) := by
  intro G β x ⟨γ, hγ, hle⟩
  have hlb := G.one_sub_inv_card_le_integral_hammingDist_of_isCoupling β x 0 hγ
  rw [Fintype.card_fin] at hlb
  rw [Fintype.card_fin, show G.maxDegree = 1 by decide, tanh_log_eq (by norm_num)] at hle
  norm_num at hlb hle; linarith

/-- Necessity of `0 ≤ β` in `exists_isCoupling_integral_hammingDist_le_of_even`: on `K₃` (all
degrees `2`) with `exp β = 1 / 2`, every coupling has expected distance `≥ 2 / 3 > 19 / 51`. -/
example [MeasurableSpace (Fin 3 → Bool)] [MeasurableSingletonClass (Fin 3 → Bool)] :
    let G : SimpleGraph (Fin 3) := ⊤; let β := log (1 / 2); let x : Fin 3 → Bool := fun _ ↦ false
    (∀ w : Fin 3, Even (G.degree w)) ∧
      ¬∃ γ, IsCoupling γ ((G.isingGibbs β).glauber x)
          ((G.isingGibbs β).glauber (update x 0 (!x 0))) ∧
        ∫ p, (hammingDist p.1 p.2 : ℝ) ∂γ ≤
          1 - (1 - G.maxDegree / 2 * tanh (2 * β)) / Fintype.card (Fin 3) := by
  intro G β x
  refine ⟨fun w ↦ by fin_cases w <;> decide, fun ⟨γ, hγ, hle⟩ ↦ ?_⟩
  have hlb := G.one_sub_inv_card_le_integral_hammingDist_of_isCoupling β x 0 hγ
  rw [Fintype.card_fin] at hlb
  rw [Fintype.card_fin, show G.maxDegree = 2 by decide, tanh_two_mul_log_eq (by norm_num)] at hle
  norm_num at hlb hle; linarith

/-- Necessity of even neighbour degrees in `exists_isCoupling_integral_hammingDist_le_of_even`: on
the path `0 - 1 - 2` at `β = log 2`, `v = 1` has even degree `2`, yet every coupling has expected
distance `≥ 16 / 15 > 49 / 51`. -/
example [MeasurableSpace (Fin 3 → Bool)] [MeasurableSingletonClass (Fin 3 → Bool)] :
    let G : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)
    let β := log 2; let x : Fin 3 → Bool := fun _ ↦ false
    Even (G.degree 1) ∧ 0 ≤ β ∧
      ¬∃ γ, IsCoupling γ ((G.isingGibbs β).glauber x)
          ((G.isingGibbs β).glauber (update x 1 (!x 1))) ∧
        ∫ p, (hammingDist p.1 p.2 : ℝ) ∂γ ≤
          1 - (1 - G.maxDegree / 2 * tanh (2 * β)) / Fintype.card (Fin 3) := by
  intro G β x
  have hβ : 0 ≤ β := log_nonneg (by norm_num)
  refine ⟨by decide, hβ, fun ⟨γ, hγ, hle⟩ ↦ ?_⟩
  have hopt := G.integral_hammingDist_isingCoupling_le_of_isCoupling hβ
    (Or.inl fun i ↦ by fin_cases i <;> simp [x]) hγ
  rw [G.integral_hammingDist_isingCoupling_update, show G.neighborFinset 1 = {0, 2} by decide,
    Finset.sum_pair (by decide), G.neighborSum_const_false, G.neighborSum_const_false,
    show G.degree 0 = 1 by decide, show G.degree 2 = 1 by decide, Nat.cast_one,
    show spin x 1 = 1 by simp [x], sub_self, zero_add, zero_sub, mul_one, mul_neg_one, tanh_neg,
    Fintype.card_fin, tanh_log_eq (by norm_num)] at hopt
  rw [Fintype.card_fin, show G.maxDegree = 2 by decide, tanh_two_mul_log_eq (by norm_num)] at hle
  norm_num at hopt hle; linarith

/-- Necessity of `0 ≤ wt` in `integral_sum_ite_ne_isingCoupling_le`: on `K₃` at `β = log 2` with
`wt _ = -1`, the weighted expectation is `-49 / 51 > -16 / 15`. -/
example [MeasurableSpace (Fin 3 → Bool)] [MeasurableSingletonClass (Fin 3 → Bool)] :
    let G : SimpleGraph (Fin 3) := ⊤; let β := log 2; let x : Fin 3 → Bool := fun _ ↦ false
    let y := update x 0 (!x 0); let wt : Fin 3 → ℝ := fun _ ↦ -1
    ¬(∫ p, (∑ u, if p.1 u ≠ p.2 u then wt u else 0) ∂(G.isingCoupling β x y) ≤
      (1 - (Fintype.card (Fin 3) : ℝ)⁻¹) * (∑ u, if x u ≠ y u then wt u else 0) +
        (Fintype.card (Fin 3) : ℝ)⁻¹ * tanh |β| *
          ∑ u, if x u ≠ y u then ∑ w ∈ G.neighborFinset u, wt w else 0) := by
  intro G β x y wt hle
  have hneg (p : (Fin 3 → Bool) × (Fin 3 → Bool)) :
      (∑ u, if p.1 u ≠ p.2 u then wt u else 0) = -(hammingDist p.1 p.2 : ℝ) := by
    rw [hammingDist_eq_sum_ite, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by dsimp [wt]; split_ifs <;> norm_num
  dsimp only [y] at hle; simp_rw [hneg] at hle
  rw [integral_neg, sum_ite_ne_update, sum_ite_ne_update,
    G.integral_hammingDist_isingCoupling_update, show G.neighborFinset 0 = {1, 2} by decide,
    Finset.sum_pair (by decide), G.neighborSum_const_false, G.neighborSum_const_false,
    show G.degree 1 = 2 by decide, show G.degree 2 = 2 by decide, show spin x 0 = 1 by simp [x],
    Fintype.card_fin] at hle
  dsimp only [β, wt] at hle; push_cast at hle
  rw [abs_of_nonneg (log_nonneg (by norm_num)), show (2 : ℝ) - 1 + 1 = 2 by norm_num,
    show (2 : ℝ) - 1 - 1 = 0 by norm_num, mul_zero, tanh_zero, sub_zero, mul_comm (log 2) 2,
    tanh_log_eq (by norm_num), tanh_two_mul_log_eq (by norm_num)] at hle
  norm_num at hle

end Examples

end SimpleGraph
