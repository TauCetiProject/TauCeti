/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.PosPart
public import TauCeti.Order.MinCoord
public import TauCeti.Probability.Moments.SubGamma
import TauCeti.Algebra.Order.Ring.PosPart.Mul
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.MinCoord
import TauCeti.Probability.Concentration.EntropyMethod.ExponentialEfronStein
import TauCeti.Probability.Concentration.EntropyMethod.SelfBounding
import TauCeti.Topology.Order.MinCoord

/-!
# A Bernstein-type inequality for the maximum of an empirical process

Let `x i`, `i ∈ ι`, be independent random vectors with components indexed by a finite nonempty
type `T`, not necessarily of the same law, and let `Z = maxₛ ∑ᵢ x i s`. Suppose that every
component is square integrable and almost surely at most `1`. Then `Z - E Z` is sub-gamma on the
right with scale parameter `2` and variance factor `2 (Σ² + σ²)`, where
`Σ² = E maxₛ ∑ᵢ (x i s)²` and `σ² = maxₛ ∑ᵢ E (x i s)²`. Neither a lower bound on the components
nor any condition on their means is needed; for centred components `σ²` is the largest variance of
the component sums.

## Main results

* `TauCeti.sum_lintegral_maxCoord_sum_sub_update_sq_le`: the resampling bound for centred
  square-integrable components.
* `TauCeti.hasSubgammaMGF_maxCoord_sum_posPart`: squared positive parts
  in `Σ²` and squared negative parts in `σ²`.
* `TauCeti.hasSubgammaMGF_maxCoord_sum`: the inequality with the full squares.

## Implementation notes

The constants are those of the reference, where the components are centred and bounded by `1` in
absolute value. The exponential Efron–Stein inequality with the factor `t θ / (2 - t θ)` makes
the centring unnecessary, and its use of the positive parts of the drops alone makes the lower
bound unnecessary.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University
  Press (2013), Theorem 12.2, pp. 342–343.
-/

public section

open MeasureTheory ProbabilityTheory Real Finset

namespace TauCeti

variable {ι T : Type*} [Fintype ι] [Fintype T] [Nonempty T] {Q : ι → Measure (T → ℝ)}

/-- **The resampling proxy of a supremum of sums.** Let the vectors `y ∼ Q i` have centred,
square-integrable components. For every `x`, resampling `x i` from `Q i` decreases the largest
coordinate of `∑ j, x j` by an amount whose squared positive part has mean, summed over `i`, at
most `maxₛ ∑ᵢ xᵢ(s)² + maxₛ ∑ᵢ E yᵢ(s)²`. -/
theorem sum_lintegral_maxCoord_sum_sub_update_sq_le [DecidableEq ι]
    [∀ i, IsProbabilityMeasure (Q i)] (hmean : ∀ i s, ∫ y, y s ∂(Q i) = 0)
    (hL : ∀ i s, MemLp (fun y ↦ y s) 2 (Q i)) (x : ι → T → ℝ) :
    ∑ i, ∫⁻ y, ENNReal.ofReal
        (max (maxCoord (∑ j, x j) - maxCoord (∑ j, Function.update x i y j)) 0 ^ 2) ∂(Q i) ≤
      ENNReal.ofReal (maxCoord (fun s ↦ ∑ i, x i s ^ 2) +
        maxCoord (fun s ↦ ∑ i, ∫ y, y s ^ 2 ∂(Q i))) := by
  -- Fix a coordinate `s` at which the sum is largest; resampling `x i` lowers `Z` by at most
  -- `x i s - y s`.
  obtain ⟨s, hs⟩ := exists_eq_maxCoord (∑ j, x j)
  have hstep (i : ι) : ∫⁻ y, ENNReal.ofReal
      (max (maxCoord (∑ j, x j) - maxCoord (∑ j, Function.update x i y j)) 0 ^ 2) ∂(Q i) ≤
      ENNReal.ofReal (x i s ^ 2 + ∫ y, y s ^ 2 ∂(Q i)) := by
    have hint : Integrable (fun y : T → ℝ ↦ (x i s - y s) ^ 2) (Q i) :=
      ((memLp_const (x i s)).sub (hL i s)).integrable_sq
    have hval : ∫ y, (x i s - y s) ^ 2 ∂(Q i) = x i s ^ 2 + ∫ y, y s ^ 2 ∂(Q i) := by
      have h₂ : Integrable (fun y : T → ℝ ↦ 2 * x i s * y s) (Q i) :=
        ((hL i s).integrable one_le_two).const_mul _
      simp_rw [sub_sq]
      rw [integral_add ((integrable_const _).sub' h₂) (hL i s).integrable_sq,
        integral_sub (integrable_const _) h₂]
      simp [integral_const_mul, hmean]
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_
    have hle : maxCoord (∑ j, x j) - maxCoord (∑ j, Function.update x i y j) ≤ x i s - y s := by
      have h := le_maxCoord (∑ j, Function.update x i y j) s
      rw [sum_update_of_mem (mem_univ i), sdiff_singleton_eq_erase] at h ⊢
      rw [Pi.add_apply, Finset.sum_apply] at h
      rw [← hs, Finset.sum_apply, ← Finset.add_sum_erase _ _ (mem_univ i)]
      linarith
    rw [sq_le_sq, abs_of_nonneg (le_max_right _ _)]
    exact max_le (hle.trans (le_abs_self _)) (abs_nonneg _)
  refine (Finset.sum_le_sum fun i _ ↦ hstep i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    add_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _), Finset.sum_add_distrib]
  exact ENNReal.ofReal_le_ofReal (add_le_add (le_maxCoord (fun s ↦ ∑ i, x i s ^ 2) s)
    (le_maxCoord (fun s ↦ ∑ i, ∫ y, y s ^ 2 ∂(Q i)) s))

namespace BoundedProcess

variable [∀ i, IsProbabilityMeasure (Q i)]

/-- The random part of the variance proxy: the largest sum of the squared positive parts. -/
private noncomputable def posProxy (x : ι → T → ℝ) : ℝ :=
  maxCoord (∑ i, fun s ↦ (x i s)⁺ ^ 2)

/-- The deterministic part of the variance proxy: the largest sum of the second moments of the
negative parts. -/
private noncomputable def negProxy (Q : ι → Measure (T → ℝ)) : ℝ :=
  maxCoord (∑ i, fun s ↦ ∫ y, (y s)⁻ ^ 2 ∂Q i)

private theorem maxCoord_sum_nonneg {z : ι → T → ℝ} (hz : ∀ i s, 0 ≤ z i s) :
    0 ≤ maxCoord (∑ i, z i) := by
  obtain ⟨s⟩ := ‹Nonempty T›
  refine le_trans ?_ (le_maxCoord _ s)
  rw [Finset.sum_apply]
  exact sum_nonneg fun i _ ↦ hz i s

-- On the event that all components are at most one the proxy is a self-bounding function.
private theorem posProxy_exp (hle : ∀ i, ∀ᵐ y ∂Q i, ∀ s, y s ≤ 1) (t : ℝ) :
    Integrable (fun x ↦ exp (t * posProxy x)) (Measure.pi Q) ∧
      cgf posProxy (Measure.pi Q) t ≤ (∫ x, posProxy x ∂(Measure.pi Q)) * (exp t - 1) := by
  classical
  let h (_ : ι) (y : T → ℝ) (s : T) : ℝ := min (y s)⁺ 1 ^ 2
  have (i : ι) : Measurable (h i) := by
    refine .of_eval fun s ↦ ?_
    simp only [h, posPart_def]
    fun_prop
  have hself := isSelfBounding_maxCoord_sum (a := h) (fun _ _ _ ↦ sq_nonneg _) fun _ _ _ ↦
    pow_le_one₀ (le_min (posPart_nonneg _) zero_le_one) (min_le_right _ _)
  have hmeas (u : Finset ι) : Measurable fun x : ι → T → ℝ ↦ maxCoord (∑ i ∈ u, h i (x i)) := by
    have hsum : Measurable fun x : ι → T → ℝ ↦ ∑ i ∈ u, h i (x i) := by fun_prop
    exact (by fun_prop : Measurable (maxCoord : (T → ℝ) → ℝ)).comp hsum
  have heq : (fun x ↦ maxCoord (∑ i, h i (x i))) =ᵐ[Measure.pi Q] posProxy := by
    filter_upwards [Measure.ae_pi_of_ae (p := fun _ y ↦ ∀ s, y s ≤ 1) hle] with x hx
    refine congrArg maxCoord (sum_congr rfl fun i _ ↦ funext fun s ↦ ?_)
    simp only [h]
    rw [min_eq_left (posPart_def (x i s) ▸ sup_le (hx i s) zero_le_one)]
  refine ⟨(hself.integrable_exp_mul (hmeas _).aemeasurable t).congr
    (heq.mono fun x hx ↦ by simp only [hx]), ?_⟩
  have hc := hself.cgf_le (P := Q) (hmeas _).aemeasurable (fun i ↦ hmeas _) t
  rwa [cgf, mgf_congr heq, ← cgf, integral_congr_ae heq] at hc

-- Resampling coordinate `i` decreases the maximum by at most `x i s - y s`, for a fixed
-- maximizer `s` of the original sum.
private theorem sum_lintegral_drop_le [DecidableEq ι]
    (hL : ∀ i s, MemLp (fun y ↦ y s) 2 (Q i)) (x : ι → T → ℝ) :
    ∑ i, ∫⁻ y, ENNReal.ofReal
        (max (maxCoord (∑ j, x j) - maxCoord (∑ j, Function.update x i y j)) 0 ^ 2) ∂(Q i) ≤
      ENNReal.ofReal (2 * (posProxy x + negProxy Q)) := by
  obtain ⟨s, hs⟩ := exists_eq_maxCoord (∑ j, x j)
  have hneg (i : ι) : Integrable (fun y ↦ (y s)⁻ ^ 2) (Q i) := by
    have hm : Measurable fun y : T → ℝ ↦ (y s)⁻ ^ 2 := by
      simp only [negPart_def]
      fun_prop
    exact (hL i s).integrable_sq.mono' hm.aestronglyMeasurable (.of_forall fun y ↦
      (norm_of_nonneg (sq_nonneg _)).trans_le (negPart_sq_le_sq _))
  have hterm (i : ι) : ∫⁻ y, ENNReal.ofReal
        (max (maxCoord (∑ j, x j) - maxCoord (∑ j, Function.update x i y j)) 0 ^ 2) ∂(Q i) ≤
      ENNReal.ofReal (2 * ((x i s)⁺ ^ 2 + ∫ y, (y s)⁻ ^ 2 ∂Q i)) := by
    have hi : Integrable (fun y ↦ 2 * ((x i s)⁺ ^ 2 + (y s)⁻ ^ 2)) (Q i) :=
      ((integrable_const _).add (hneg i)).const_mul 2
    have hint : ∫ y, 2 * ((x i s)⁺ ^ 2 + (y s)⁻ ^ 2) ∂Q i =
        2 * ((x i s)⁺ ^ 2 + ∫ y, (y s)⁻ ^ 2 ∂Q i) := by
      rw [integral_const_mul, integral_add (integrable_const _) (hneg i), integral_const,
        probReal_univ, one_smul]
    rw [← hint, ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun y ↦ by positivity)]
    refine lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_
    have hdrop : maxCoord (∑ j, x j) - maxCoord (∑ j, Function.update x i y j) ≤ x i s - y s := by
      have h := le_maxCoord (∑ j, Function.update x i y j) s
      rw [sum_update_of_mem (mem_univ i), sdiff_singleton_eq_erase] at h
      have hx := congrFun (add_sum_erase univ x (mem_univ i)) s
      rw [sum_update_of_mem (mem_univ i), sdiff_singleton_eq_erase, ← hs, ← hx]
      simp only [Pi.add_apply] at h ⊢
      linarith
    have hmax : max (maxCoord (∑ j, x j) - maxCoord (∑ j, Function.update x i y j)) 0 ≤
        (x i s)⁺ + (y s)⁻ :=
      max_le (by linarith [le_posPart (x i s), neg_le_negPart (y s)])
        (add_nonneg (posPart_nonneg _) (negPart_nonneg _))
    exact (pow_le_pow_left₀ (le_max_right _ _) hmax 2).trans add_sq_le
  refine (sum_le_sum fun i _ ↦ hterm i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    mul_nonneg zero_le_two (add_nonneg (sq_nonneg _) (integral_nonneg fun y ↦ sq_nonneg _)),
    ← mul_sum, sum_add_distrib]
  have h₁ := le_maxCoord (∑ i, fun s ↦ (x i s)⁺ ^ 2) s
  have h₂ := le_maxCoord (∑ i, fun s ↦ ∫ y, (y s)⁻ ^ 2 ∂Q i) s
  rw [Finset.sum_apply] at h₁ h₂
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) zero_le_two)

private theorem rate_le {t S σ : ℝ} (ht : 0 < t) (ht' : 2 * t < 1) (hS : 0 ≤ S) (hσ : 0 ≤ σ) :
    t ^ 2 / (t - t ^ 2) * (t * σ + S * (exp t - 1)) ≤
      2 * (S + σ) * t ^ 2 / (2 * (1 - 2 * t)) := by
  have ht₁ : 0 < 1 - t := by linarith
  have ht₂ : 0 < 1 - 2 * t := by linarith
  have he : exp t - 1 ≤ t / (1 - t) := by
    have h := exp_bound_div_one_sub_of_interval ht.le (by linarith)
    rw [show t / (1 - t) = 1 / (1 - t) - 1 by field_simp; ring]
    linarith
  have hσ' : t * σ ≤ t / (1 - t) * σ :=
    mul_le_mul_of_nonneg_right (le_div_self ht.le ht₁ (by linarith)) hσ
  calc t ^ 2 / (t - t ^ 2) * (t * σ + S * (exp t - 1))
      = t / (1 - t) * (t * σ + S * (exp t - 1)) := by
        congr 1
        rw [show t - t ^ 2 = t * (1 - t) by ring, sq, mul_div_mul_left _ _ ht.ne']
    _ ≤ t / (1 - t) * (t / (1 - t) * σ + S * (t / (1 - t))) := by gcongr
    _ = (S + σ) * t ^ 2 / (1 - t) ^ 2 := by field_simp; ring
    _ ≤ (S + σ) * t ^ 2 / (1 - 2 * t) :=
        div_le_div_of_nonneg_left (by positivity) ht₂ (by nlinarith [sq_nonneg t])
    _ = _ := by rw [mul_assoc, mul_div_mul_left _ _ two_ne_zero]

end BoundedProcess

open BoundedProcess

variable [∀ i, IsProbabilityMeasure (Q i)]

/-- **Bernstein-type inequality for the maximum of an empirical process**
**using positive and negative parts.**
Let `x i` be independent vectors with square-integrable components almost surely at most `1`,
and let `Z` be the maximum of the component sums. Then `Z - E Z` is sub-gamma on the right with
scale parameter `2` and variance factor
`2 (E maxₛ ∑ᵢ ((x i s)⁺)² + maxₛ ∑ᵢ E ((x i s)⁻)²)`. -/
theorem hasSubgammaMGF_maxCoord_sum_posPart (hle : ∀ i, ∀ᵐ y ∂Q i, ∀ s, y s ≤ 1)
    (hL : ∀ i s, MemLp (fun y ↦ y s) 2 (Q i)) :
    HasSubgammaMGF
      (fun x ↦ maxCoord (∑ i, x i) - ∫ z, maxCoord (∑ i, z i) ∂(Measure.pi Q))
      (2 * ((∫ x, maxCoord (∑ i, fun s ↦ (x i s)⁺ ^ 2) ∂(Measure.pi Q)) +
        maxCoord (∑ i, fun s ↦ ∫ y, (y s)⁻ ^ 2 ∂Q i))).toNNReal 2 (Measure.pi Q) := by
  classical
  set S := ∫ x, posProxy x ∂(Measure.pi Q) with hSdef
  have hpos (x : ι → T → ℝ) : 0 ≤ posProxy x := maxCoord_sum_nonneg fun i s ↦ sq_nonneg _
  have hS : 0 ≤ S := integral_nonneg hpos
  have hσ : 0 ≤ negProxy Q :=
    maxCoord_sum_nonneg fun i s ↦ integral_nonneg fun y ↦ sq_nonneg _
  simp only [posProxy] at hSdef
  rw [← hSdef, ← negProxy]
  refine hasSubgammaMGF_iff.2 fun t ht hct ↦ ?_
  rw [NNReal.coe_ofNat] at hct ⊢
  rw [coe_toNNReal _ (by positivity)]
  rcases ht.eq_or_lt with rfl | ht
  · simp
  obtain ⟨hexp, hcgf⟩ := posProxy_exp hle t
  -- The exponential Efron–Stein inequality with `V = 2 (posProxy + negProxy)` at rate `t / 2`.
  have hV (x : ι → T → ℝ) : exp (t / 2 * (2 * (posProxy x + negProxy Q))) =
      exp (t * negProxy Q) * exp (t * posProxy x) := by
    rw [← exp_add]
    ring_nf
  have hmgf : log (mgf (fun x ↦ 2 * (posProxy x + negProxy Q)) (Measure.pi Q) (t / 2)) =
      t * negProxy Q + cgf posProxy (Measure.pi Q) t := by
    simp only [mgf, hV, integral_const_mul]
    rw [log_mul (exp_pos _).ne' (integral_exp_pos hexp).ne', log_exp, cgf, mgf]
  obtain ⟨hint, hlog⟩ := log_mgf_le_of_efronStein_of_le (P := Q) (a := t / 2)
    (f := fun x ↦ maxCoord (∑ i, x i)) (V := fun x ↦ 2 * (posProxy x + negProxy Q))
    (by fun_prop) (univ.integrable_maxCoord_sum fun i _ s ↦ (hL i s).integrable one_le_two) ht
    (by nlinarith) (.of_forall fun x ↦ mul_nonneg zero_le_two (add_nonneg (hpos x) hσ))
    (.of_forall fun x ↦ sum_lintegral_drop_le hL x)
    (by simpa only [hV] using hexp.const_mul (exp (t * negProxy Q)))
  have hint' := (integrable_exp_mul_sub_const_iff
    (c := ∫ z, maxCoord (∑ i, z i) ∂(Measure.pi Q))).2 hint
  refine ⟨hint', (log_le_iff_le_exp (mgf_pos hint')).1 (hlog.trans ?_)⟩
  rw [hmgf, mul_div_cancel₀ t two_ne_zero]
  refine le_trans ?_ (rate_le ht hct hS hσ)
  have : 0 < t - t ^ 2 := by nlinarith
  gcongr

/-- **Bernstein-type inequality for the maximum of an empirical process.** Let `x i` be
independent vectors with square-integrable components that are almost surely at most `1`, and let
`Z` be the maximum of the component sums. Then `Z - E Z` is sub-gamma on the right with scale
parameter `2` and variance factor `2 (Σ² + σ²)`, where `Σ² = E maxₛ ∑ᵢ (x i s)²` and
`σ² = maxₛ ∑ᵢ E (x i s)²`. The components need not be centred. -/
theorem hasSubgammaMGF_maxCoord_sum (hle : ∀ i, ∀ᵐ y ∂Q i, ∀ s, y s ≤ 1)
    (hL : ∀ i s, MemLp (fun y ↦ y s) 2 (Q i)) :
    HasSubgammaMGF
      (fun x ↦ maxCoord (∑ i, x i) - ∫ z, maxCoord (∑ i, z i) ∂(Measure.pi Q))
      (2 * ((∫ x, maxCoord (∑ i, fun s ↦ x i s ^ 2) ∂(Measure.pi Q)) +
        maxCoord (∑ i, fun s ↦ ∫ y, y s ^ 2 ∂Q i))).toNNReal 2 (Measure.pi Q) := by
  refine (hasSubgammaMGF_maxCoord_sum_posPart hle hL).mono (toNNReal_le_toNNReal ?_) le_rfl
  have hmono {z w : ι → T → ℝ} (h : ∀ i s, z i s ≤ w i s) :
      maxCoord (∑ i, z i) ≤ maxCoord (∑ i, w i) :=
    maxCoord_le_iff.2 fun s ↦ ((sum_le_sum fun i _ ↦ h i : ∑ i, z i ≤ ∑ i, w i) s).trans
      (le_maxCoord _ s)
  gcongr 2 * (?_ + ?_)
  · refine integral_mono_of_nonneg (.of_forall fun x ↦
      maxCoord_sum_nonneg fun i s ↦ sq_nonneg _) ?_ (.of_forall fun x ↦
        hmono fun i s ↦ posPart_sq_le_sq _)
    refine integrable_maxCoord fun s ↦ ?_
    simp only [Finset.sum_apply]
    exact integrable_finsetSum _ fun i _ ↦
      integrable_comp_eval (μ := Q) (f := fun y ↦ y s ^ 2) (hL i s).integrable_sq
  · exact hmono fun i s ↦ integral_mono_of_nonneg (.of_forall fun y ↦ sq_nonneg _)
      (hL i s).integrable_sq (.of_forall fun y ↦ negPart_sq_le_sq _)

end TauCeti
