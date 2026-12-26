/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Gaussian.Stein.Wasserstein
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Probability.HasLaw
import TauCeti.Data.ENNReal.Holder
import TauCeti.Probability.Distributions.Gaussian.Stein.ExchangeablePair
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.Prod
import TauCeti.Probability.Moments.AbsThird
import TauCeti.Probability.Moments.Variance

/-!
# Normal approximation of independent sums by resampling one summand

Let `X₁, …, Xₙ` be independent real random variables with `E Xᵢ = 0`, `E|Xᵢ|³ < ∞` and
`∑ E Xᵢ² = 1`, and let `W = ∑ Xᵢ`. Replacing a summand `Xᵢ` by an independent copy `Xᵢ′` gives a
variable `W′ᵢ = W - Xᵢ + Xᵢ′` with the law of `W`. This is the standard example of Stein's method
of exchangeable pairs, and it bounds the `1`-Wasserstein distance from the law of `W` to the
standard normal law `γ`:

  `W₁(law of W, γ) ≤ (2π)^(-1/2) E|∑ Xᵢ² - 1| + (2/3) ∑ (E|Xᵢ|³ + E Xᵢ² · E|Xᵢ|)`.

The first term measures the fluctuations of `∑ Xᵢ²` around its mean `1`. It vanishes when every
`|Xᵢ|` is constant, and then the bound is `(4/3) ∑ E|Xᵢ|³`, where the bound
`TauCeti.Probability.wassersteinEDist_map_sum_le` obtained by leaving one summand out is
`3 ∑ E|Xᵢ|³`. For `n` independent signs scaled by `1/√n` it is `4 / (3 √n)`.

The copies are realized on `Ω × Ω` with the product measure `P ⊗ P`, where `Xᵢ′` is `Xᵢ` of the
second coordinate. Conditionally on the first coordinate, `∑ᵢ (W′ᵢ - W) = ∑ᵢ (Xᵢ′ - Xᵢ)` has mean
`-W` and `∑ᵢ (W′ᵢ - W)²` has mean `1 + ∑ᵢ Xᵢ²`, so the bound
`TauCeti.Probability.wassersteinEDist_le_of_identDistrib_of_condExp_sum_eq` for a family of Stein
pairs applies with `a = 1`. In the usual presentation the summand to be resampled is chosen
uniformly at random, which gives a single pair with `a = 1/n` and the same bound.

## Main results

* `TauCeti.Probability.wassersteinEDist_map_sum_le_integral_abs_sum_sq_sub_one_add`: the bound
  above.
* `TauCeti.Probability.wassersteinEDist_map_sum_le_sqrt_sum_variance_sq_add`: for summands with
  finite fourth moments, the bound `(2π)^(-1/2) (∑ Var(Xᵢ²))^(1/2) + (4/3) ∑ E|Xᵢ|³`.
* `TauCeti.Probability.wassersteinEDist_map_sum_mul_rademacher_le`: for independent signs `εᵢ` and
  `∑ cᵢ² = 1`, the law of `∑ cᵢ εᵢ` is within `(4/3) ∑ |cᵢ|³` of `γ`.
* `TauCeti.Probability.wassersteinEDist_map_sum_rademacher_div_sqrt_le`: for `n` independent signs,
  the law of `∑ εᵢ / √n` is within `4 / (3 √n)` of `γ`.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Theorem 3.7: the bound for exchangeable pairs.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.Probability

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype ι] {X : ι → Ω → ℝ}

/-- Resampling one summand of a sum of independent variables does not change the law of the
sum. -/
private theorem identDistrib_sum_add_sub (hindep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) (i : ι) :
    IdentDistrib (fun z : Ω × Ω => ∑ j, X j z.1) (fun z => ∑ j, X j z.1 + (X i z.2 - X i z.1))
      (P.prod P) (P.prod P) := by
  classical
  have := hindep.isProbabilityMeasure
  have hsum : Measurable fun x : ι → ℝ => ∑ j, x j := by fun_prop
  convert (hindep.identDistrib_update_prod hX (.refl (hX i))).comp hsum using 1
  · rfl
  · funext z
    simp only [Function.comp_apply, Finset.sum_update_of_mem (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
    ring

/-- Given the first coordinate, the increments `Xᵢ′ - Xᵢ` of a centred family have conditional mean
`-Xᵢ`. -/
private theorem condExp_sum_sub_prod [IsProbabilityMeasure P] (hX : ∀ i, Integrable (X i) P)
    (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0) :
    (P.prod P)[fun z : Ω × Ω => ∑ i, (X i z.2 - X i z.1) | mΩ.comap Prod.fst] =ᵐ[P.prod P]
      fun z => -∑ i, X i z.1 := by
  have hint : Integrable (fun z : Ω × Ω => ∑ i, (X i z.2 - X i z.1)) (P.prod P) :=
    integrable_finsetSum _ fun i _ => ((hX i).comp_snd P).sub ((hX i).comp_fst P)
  have hint' (i : ι) (x : ℝ) : Integrable (fun ω => X i ω - x) P :=
    (hX i).sub (integrable_const x)
  refine (condExp_comap_fst_prod_ae_eq_integral hint).trans (.of_forall fun z => ?_)
  simp only
  rw [integral_finsetSum _ fun i _ => hint' i _, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sub (hX i) (integrable_const _), hX0 i]
  simp

/-- Given the first coordinate, the squared increments `(Xᵢ′ - Xᵢ)²` of a centred family have
conditional mean `E Xᵢ² + Xᵢ²`. -/
private theorem condExp_sum_sub_sq_prod [IsProbabilityMeasure P] (hX : ∀ i, MemLp (X i) 2 P)
    (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0) :
    (P.prod P)[fun z : Ω × Ω => ∑ i, (X i z.2 - X i z.1) ^ 2 | mΩ.comap Prod.fst] =ᵐ[P.prod P]
      fun z => ∑ i, (∫ ω, X i ω ^ 2 ∂P + X i z.1 ^ 2) := by
  have hint : Integrable (fun z : Ω × Ω => ∑ i, (X i z.2 - X i z.1) ^ 2) (P.prod P) :=
    integrable_finsetSum _ fun i _ => (((hX i).comp_snd P).sub ((hX i).comp_fst P)).integrable_sq
  have hint' (i : ι) (x : ℝ) : Integrable (fun ω => (X i ω - x) ^ 2) P :=
    ((hX i).sub (memLp_const x)).integrable_sq
  refine (condExp_comap_fst_prod_ae_eq_integral hint).trans (.of_forall fun z => ?_)
  simp only
  rw [integral_finsetSum _ fun i _ => hint' i _]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : Integrable (X i) P := (hX i).integrable one_le_two
  have h (ω : Ω) : (X i ω - X i z.1) ^ 2 = X i ω ^ 2 - 2 * X i z.1 * X i ω + X i z.1 ^ 2 := by ring
  have h' : Integrable (fun ω => X i ω ^ 2 - 2 * X i z.1 * X i ω) P :=
    (hX i).integrable_sq.sub (h1.const_mul _)
  simp only [h]
  rw [integral_add h' (integrable_const _),
    integral_sub (hX i).integrable_sq (h1.const_mul _), integral_const_mul, hX0 i]
  simp

/-- **Normal approximation of a sum of independent variables by resampling.** Let `X₁, …, Xₙ` be
independent real random variables with `E Xᵢ = 0`, `E|Xᵢ|³ < ∞` and `∑ E Xᵢ² = 1`. Then the
`1`-Wasserstein distance from the law of `∑ Xᵢ` to the standard normal law is at most
`(2π)^(-1/2) E|∑ Xᵢ² - 1| + (2/3) ∑ (E|Xᵢ|³ + E Xᵢ² · E|Xᵢ|)`. -/
theorem wassersteinEDist_map_sum_le_integral_abs_sum_sq_sub_one_add (hindep : iIndepFun X P)
    (hX : ∀ i, MemLp (X i) 3 P) (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∑ i, ∫ ω, X i ω ^ 2 ∂P = 1) :
    wassersteinEDist 1 (P.map fun ω => ∑ i, X i ω) (gaussianReal 0 1) ≤
      ENNReal.ofReal ((√(2 * π))⁻¹ * ∫ ω, |∑ i, X i ω ^ 2 - 1| ∂P +
        2 / 3 * ∑ i, (∫ ω, |X i ω| ^ 3 ∂P + (∫ ω, X i ω ^ 2 ∂P) * ∫ ω, |X i ω| ∂P)) := by
  have := hindep.isProbabilityMeasure
  have hX1 (i : ι) : Integrable (X i) P := (hX i).integrable (by norm_num)
  have hX2 (i : ι) : MemLp (X i) 2 P := (hX i).mono_exponent (by norm_num)
  have hW : Integrable (fun ω => ∑ i, X i ω) P := integrable_finsetSum _ fun i _ => hX1 i
  -- the sum of the first coordinate is measurable with respect to that coordinate
  have hWm : AEStronglyMeasurable[mΩ.comap Prod.fst] (fun z : Ω × Ω => ∑ i, X i z.1)
      (P.prod P) :=
    ⟨fun z => hW.1.mk _ z.1, hW.1.stronglyMeasurable_mk.comp_measurable (comap_measurable _),
      Measure.quasiMeasurePreserving_fst.ae_eq_comp hW.1.ae_eq_mk⟩
  have hmap : P.map (fun ω => ∑ i, X i ω) = (P.prod P).map fun z : Ω × Ω => ∑ i, X i z.1 :=
    ((⟨hW.aemeasurable, rfl⟩ : HasLaw (fun ω => ∑ i, X i ω) _ P).comp
      measurePreserving_fst.hasLaw).map_eq.symm
  have hD (i : ι) : MemLp (fun z : Ω × Ω => X i z.2 - X i z.1) 3 (P.prod P) :=
    ((hX i).comp_snd P).sub ((hX i).comp_fst P)
  have hmain := wassersteinEDist_le_of_identDistrib_of_condExp_sum_eq (P := P.prod P)
    (W' := fun i z => ∑ j, X j z.1 + (X i z.2 - X i z.1)) measurable_fst.comap_le hWm
    (identDistrib_sum_add_sub hindep fun i => (hX1 i).aemeasurable) (hW.comp_fst P)
    (fun i => by simpa using hD i) one_pos
    (by simpa using condExp_sum_sub_prod hX1 hX0)
  simp only [add_sub_cancel_left] at hmain
  rw [hmap]
  refine hmain.trans (ENNReal.ofReal_le_ofReal (add_le_add (le_of_eq ?_) ?_))
  · -- `1 - (1 + ∑ Xᵢ²) / 2 = -(∑ Xᵢ² - 1) / 2`, and `√(2/π) / 2 = 1 / √(2π)`
    have hs : √(2 / π) = 2 * (√(2 * π))⁻¹ := by
      rw [← div_eq_mul_inv, eq_div_iff (by positivity), ← Real.sqrt_mul (by positivity),
        show 2 / π * (2 * π) = 2 ^ 2 by field_simp, Real.sqrt_sq zero_le_two]
    have hC : ∫ z, |1 - (P.prod P)[fun z : Ω × Ω => ∑ i, (X i z.2 - X i z.1) ^ 2 |
        mΩ.comap Prod.fst] z / (2 * 1)| ∂(P.prod P) = (∫ ω, |∑ i, X i ω ^ 2 - 1| ∂P) / 2 := by
      calc _ = ∫ z : Ω × Ω, |∑ i, X i z.1 ^ 2 - 1| / 2 ∂(P.prod P) := by
            refine integral_congr_ae ((condExp_sum_sub_sq_prod hX2 hX0).mono fun z hz => ?_)
            simp only [hz, Finset.sum_add_distrib, hvar]
            rw [abs_sub_comm _ (1 : ℝ), ← abs_of_pos (two_pos (α := ℝ)), ← abs_div,
              abs_of_pos (two_pos (α := ℝ))]
            congr 1
            ring
        _ = _ := by
            rw [integral_fun_fst fun ω => |∑ i, X i ω ^ 2 - 1| / 2, integral_div]
            simp
    rw [hC, hs]
    ring
  · rw [mul_one, div_le_iff₀ (by norm_num), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    linarith [(hX i).integral_abs_sub_pow_three_prod_le (hX0 i)]

/-- **Normal approximation of a sum of independent variables by resampling, fourth-moment form.**
Let `X₁, …, Xₙ` be independent real random variables with `E Xᵢ = 0`, `E Xᵢ⁴ < ∞` and
`∑ E Xᵢ² = 1`. Then the `1`-Wasserstein distance from the law of `∑ Xᵢ` to the standard normal law
is at most `(2π)^(-1/2) (∑ Var(Xᵢ²))^(1/2) + (4/3) ∑ E|Xᵢ|³`. -/
theorem wassersteinEDist_map_sum_le_sqrt_sum_variance_sq_add (hindep : iIndepFun X P)
    (hX : ∀ i, MemLp (X i) 4 P) (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∑ i, ∫ ω, X i ω ^ 2 ∂P = 1) :
    wassersteinEDist 1 (P.map fun ω => ∑ i, X i ω) (gaussianReal 0 1) ≤
      ENNReal.ofReal ((√(2 * π))⁻¹ * √(∑ i, variance (fun ω => X i ω ^ 2) P) +
        4 / 3 * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P) := by
  have := hindep.isProbabilityMeasure
  have hX3 (i : ι) : MemLp (X i) 3 P := (hX i).mono_exponent (by norm_num)
  have hsq (i : ι) : MemLp (fun ω => X i ω ^ 2) 2 P :=
    ((hX i).mul (hX i) (r := 2)).ae_eq (.of_forall fun ω => by simp [sq])
  refine (wassersteinEDist_map_sum_le_integral_abs_sum_sq_sub_one_add hindep hX3 hX0 hvar).trans
    (ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_))
  · -- `∑ Xᵢ²` has mean `1` and variance `∑ Var(Xᵢ²)`
    have hmean : ∫ ω, ∑ i, X i ω ^ 2 ∂P = 1 := by
      rw [integral_finsetSum _ fun i _ => (hsq i).integrable one_le_two, hvar]
    have hV : variance (fun ω => ∑ i, X i ω ^ 2) P = ∑ i, variance (fun ω => X i ω ^ 2) P := by
      rw [← IndepFun.variance_sum (fun i _ => hsq i) fun i _ j _ hij =>
        (hindep.indepFun hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)]
      congr 1
      ext ω
      simp
    have h := integral_abs_sub_integral_le_sqrt_variance
      (memLp_finsetSum (p := 2) Finset.univ fun i _ => hsq i)
    rw [hmean, hV] at h
    gcongr
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    linarith [(hX3 i).integral_sq_mul_integral_abs_le_integral_abs_pow_three]

/-- **Normal approximation of weighted sums of independent signs.** For independent Rademacher
signs `εᵢ` and real weights with `∑ cᵢ² = 1`, the law of `∑ cᵢ εᵢ` is within `(4/3) ∑ |cᵢ|³` of the
standard normal law in the `1`-Wasserstein distance. -/
theorem wassersteinEDist_map_sum_mul_rademacher_le {ε : ι → Ω → ℝ} (hindep : iIndepFun ε P)
    (hε : ∀ i, HasLaw (ε i) rademacherMeasure P) {c : ι → ℝ} (hc : ∑ i, c i ^ 2 = 1) :
    wassersteinEDist 1 (P.map fun ω => ∑ i, c i * ε i ω) (gaussianReal 0 1) ≤
      ENNReal.ofReal (4 / 3 * ∑ i, |c i| ^ 3) := by
  have := hindep.isProbabilityMeasure
  -- each summand has constant absolute value `|cᵢ|`
  have habs (i : ι) : ∀ᵐ ω ∂P, |c i * ε i ω| = |c i| :=
    (hε i).ae_norm_eq_one_of_rademacherMeasure.mono fun ω hω => by
      rw [abs_mul, ← Real.norm_eq_abs (ε i ω), hω, mul_one]
  have hsq (i : ι) : (fun ω => (c i * ε i ω) ^ 2) =ᵐ[P] fun _ => c i ^ 2 :=
    (habs i).mono fun ω hω => by simp only [← sq_abs (c i * ε i ω), hω, sq_abs]
  have hX (i : ι) : MemLp (fun ω => c i * ε i ω) 4 P :=
    .of_bound ((hε i).aemeasurable.const_mul _).aestronglyMeasurable |c i|
      ((habs i).mono fun ω hω => ((Real.norm_eq_abs _).trans hω).le)
  have h := wassersteinEDist_map_sum_le_sqrt_sum_variance_sq_add (X := fun i ω => c i * ε i ω)
    (hindep.comp (fun i x => c i * x) fun i => measurable_const_mul _) hX
    (fun i => by rw [integral_const_mul, (hε i).integral_rademacherMeasure, mul_zero])
    (by simpa [integral_congr_ae (hsq _)] using hc)
  have h3 (i : ι) : ∫ ω, |c i * ε i ω| ^ 3 ∂P = |c i| ^ 3 :=
    integral_eq_const ((habs i).mono fun ω hω => congrArg (· ^ 3) hω)
  have hV (i : ι) : variance (fun ω => (c i * ε i ω) ^ 2) P = 0 := by
    rw [variance_congr (hsq i), variance_eq_integral aemeasurable_const]
    simp
  simpa only [hV, h3, Finset.sum_const_zero, Real.sqrt_zero, mul_zero, zero_add] using h

/-- **Normal approximation of the scaled sum of independent signs.** For `n ≥ 1` independent
Rademacher signs `εᵢ`, the law of `∑ εᵢ / √n` is within `4 / (3 √n)` of the standard normal law in
the `1`-Wasserstein distance. -/
theorem wassersteinEDist_map_sum_rademacher_div_sqrt_le [Nonempty ι] {ε : ι → Ω → ℝ}
    (hindep : iIndepFun ε P) (hε : ∀ i, HasLaw (ε i) rademacherMeasure P) :
    wassersteinEDist 1 (P.map fun ω => (∑ i, ε i ω) / √(Fintype.card ι)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (4 / (3 * √(Fintype.card ι))) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hs : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.2 hn
  have h := wassersteinEDist_map_sum_mul_rademacher_le hindep hε
    (c := fun _ => (√(Fintype.card ι))⁻¹) (by simp [hn.ne'])
  simp only [← div_eq_inv_mul, ← Finset.sum_div] at h
  refine h.trans_eq (congrArg _ ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, abs_of_pos (inv_pos.2 hs)]
  field_simp
  rw [Real.sq_sqrt hn.le]

end TauCeti.Probability
