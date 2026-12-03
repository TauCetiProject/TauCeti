/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Bottleneck
public import TauCeti.Probability.MarkovChain.DirichletForm
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Moments.Variance
import TauCeti.Probability.Quantile.Median

/-!
# Cheeger's inequality for finite Markov chains

Let `κ` be a Markov kernel on a finite state space with an invariant probability measure `π`, let
`γ = Kernel.spectralGap κ π` be its spectral gap, the least Rayleigh quotient `E(f) / Var_π f` of
the Dirichlet form, and let `Φ⋆ = Kernel.bottleneckRatio κ π` be its bottleneck ratio, the least
ratio `Q(A, Aᶜ) / π(A)` over the sets with `0 < π(A) ≤ 1/2`, where `Q = π ⊗ₘ κ` is the edge
measure. **Cheeger's inequality** compares the two:

  `Φ⋆² / 2 ≤ γ ≤ 2 Φ⋆`.

The chain need not be reversible or irreducible. When `π` is a point mass, both sides are the
junk value `0`.

The upper bound tests the Rayleigh quotient on the indicator of a set `A`: for an invariant `π`,
its Dirichlet form is the edge mass `Q(A, Aᶜ)` and its variance is `π(A) (1 - π(A))`.

For the lower bound, let `m` be a median of `f` under `π` and split `f - m` into its positive and
negative parts, each supported on a set of mass at most `1/2`; splitting does not increase the
Dirichlet form. For a nonnegative `h` supported on a set of mass at most `1/2`, every superlevel
set `{h² > t}` has edge mass at least `Φ⋆ π({h² > t})`, and integrating over the level `t` (the
co-area formula) gives `Φ⋆ Σ_x π {x} h x ² ≤ Σ_{x,y} π {x} κ x {y} (h x ² - h y ²)⁺`. As `π` is
invariant, the positive part is half of the absolute value, and the Cauchy–Schwarz inequality for
`|h x ² - h y ²| = |h x - h y| (h x + h y)` bounds the right side by `√(2 E(h)) · ‖h‖_π`. This
gives `Φ⋆² Var_π f ≤ 2 E(f)` for every `f` without using an eigenfunction, so reversibility is not
needed.

The lower bound on the mixing time `t_mix(1/4) ≥ 1/(4 Φ⋆)` is
`Kernel.ceil_one_div_four_mul_bottleneckRatio_le_mixingTime`.

## Main declarations

* `ProbabilityTheory.Kernel.Invariant.dirichletForm_indicator_one`: for an invariant `π`, the
  Dirichlet form of the indicator of `A` is `Q(A, Aᶜ)`.
* `ProbabilityTheory.Kernel.Invariant.bottleneckRatio_sq_mul_variance_le`: the Poincaré-type
  inequality `Φ⋆² Var_π f ≤ 2 E(f)`.
* `ProbabilityTheory.Kernel.Invariant.bottleneckRatio_sq_div_two_le_spectralGap` and
  `ProbabilityTheory.Kernel.Invariant.spectralGap_le_two_mul_bottleneckRatio`: Cheeger's
  inequality `Φ⋆² / 2 ≤ γ ≤ 2 Φ⋆`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Theorem 13.10 and Lemma 13.13.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

namespace ProbabilityTheory.Kernel

variable {κ : Kernel S S} {π : Measure S}

variable [Fintype S]

section Indicator

/-- The Dirichlet form of the indicator of `A` is the average `(Q(A, Aᶜ) + Q(Aᶜ, A)) / 2` of the
edge masses of the transitions across the boundary of `A`, where `Q = π ⊗ₘ κ`. -/
theorem dirichletForm_indicator_one [IsFiniteKernel κ] [IsFiniteMeasure π] (A : Set S) :
    κ.dirichletForm π (A.indicator 1) =
      ((π ⊗ₘ κ).real (A ×ˢ Aᶜ) + (π ⊗ₘ κ).real (Aᶜ ×ˢ A)) / 2 := by
  rw [dirichletForm_def, Measure.measureReal_compProd_prod, Measure.measureReal_compProd_prod,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]

/-- For an invariant finite measure `π` of a Markov kernel, the Dirichlet form of the indicator of
`A` is the edge mass `Q(A, Aᶜ)` of the transitions out of `A`. -/
theorem Invariant.dirichletForm_indicator_one [IsMarkovKernel κ] [IsFiniteMeasure π]
    (hπ : κ.Invariant π) (A : Set S) :
    κ.dirichletForm π (A.indicator 1) = (π ⊗ₘ κ).real (A ×ˢ Aᶜ) := by
  rw [Kernel.dirichletForm_indicator_one, measureReal_def, measureReal_def,
    ← hπ.compProd_prod_compl_comm A.toFinite.measurableSet]
  ring

end Indicator

section Cheeger

variable [IsMarkovKernel κ] [IsProbabilityMeasure π]

/-- **Cheeger's inequality**, upper bound: for an invariant probability measure `π` on a finite
state space, the spectral gap is at most twice the bottleneck ratio, `γ ≤ 2 Φ⋆`. -/
theorem Invariant.spectralGap_le_two_mul_bottleneckRatio (hπ : κ.Invariant π) :
    κ.spectralGap π ≤ 2 * κ.bottleneckRatio π := by
  by_cases hA : ∃ A, MeasurableSet A ∧ 0 < π.real A ∧ π.real A ≤ 1 / 2
  · rw [← div_le_iff₀' two_pos]
    refine (le_bottleneckRatio_iff hA).2 fun A hAm h₀ h₁ => ?_
    -- Test the Rayleigh quotient on the indicator of `A`.
    have hvar : Var[A.indicator 1; π] = π.real A * (1 - π.real A) :=
      TauCeti.variance_indicator_one hAm
    have hpos : 0 < π.real A * (1 - π.real A) := mul_pos h₀ (by linarith)
    have hγ := spectralGap_le_dirichletForm_div_variance (κ := κ) (hvar ▸ hpos.ne')
    rw [hvar, hπ.dirichletForm_indicator_one, le_div_iff₀ hpos] at hγ
    rw [bottleneckRatioOf_def, le_div_iff₀ h₀]
    nlinarith [mul_nonneg (mul_nonneg (spectralGap_nonneg (κ := κ) (π := π)) h₀.le)
      (show 0 ≤ 1 / 2 - π.real A by linarith)]
  · push Not at hA
    rw [spectralGap_eq_zero_of_forall_variance_eq_zero fun f =>
      TauCeti.variance_eq_zero_of_forall_half_lt_measureReal (by simpa only [one_div] using hA)
        Measurable.of_discrete]
    exact mul_nonneg zero_le_two bottleneckRatio_nonneg

/-- **Co-area inequality.** Let `a ≥ 0`. If every superlevel set `L = {a > t}` with `t ≥ 0`
satisfies `c π(L) ≤ Q(L, Lᶜ)`, then `c Σ_x π {x} a x ≤ Σ_{x,y} π {x} κ x {y} (a x - a y)⁺`. Both
sides are integrals over the level `t`: `a x` is the length of `[0, a x)` and `(a x - a y)⁺` that
of `[a y, a x)`. -/
private theorem mul_sum_le_sum_sum_max_sub {a : S → ℝ} (ha : ∀ x, 0 ≤ a x) {c : ℝ}
    (h : ∀ t, 0 ≤ t →
      c * π.real {x | t < a x} ≤ (π ⊗ₘ κ).real ({x | t < a x} ×ˢ {x | t < a x}ᶜ)) :
    c * ∑ x, π.real {x} * a x ≤
      ∑ x, ∑ y, π.real {x} * (κ x).real {y} * max (a x - a y) 0 := by
  have hint (u v : ℝ) : Integrable ((Ico u v).indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
  set F : ℝ → ℝ := fun t => c * ∑ x, π.real {x} * (Ico 0 (a x)).indicator 1 t
  set G : ℝ → ℝ := fun t =>
    ∑ x, ∑ y, π.real {x} * (κ x).real {y} * (Ico (a y) (a x)).indicator 1 t
  have hFi : Integrable F :=
    (integrable_finsetSum _ fun _ _ => (hint _ _).const_mul _).const_mul _
  have hGi : Integrable G :=
    integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => (hint _ _).const_mul _
  have hF : ∫ t, F t = c * ∑ x, π.real {x} * a x := by
    simp only [F, integral_const_mul, integral_finsetSum _ fun _ _ => (hint _ _).const_mul _,
      integral_indicator_one measurableSet_Ico, Real.volume_real_Ico_of_le (ha _), sub_zero]
  have hG : ∫ t, G t = ∑ x, ∑ y, π.real {x} * (κ x).real {y} * max (a x - a y) 0 := by
    simp only [G, integral_finsetSum _ fun _ _ =>
        integrable_finsetSum _ fun _ _ => (hint _ _).const_mul _,
      integral_finsetSum _ fun _ _ => (hint _ _).const_mul _, integral_const_mul,
      integral_indicator_one measurableSet_Ico, Real.volume_real_Ico]
  rw [← hF, ← hG]
  refine integral_mono hFi hGi fun t => ?_
  have hG₀ : 0 ≤ G t := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)
      (indicator_nonneg (fun _ _ => zero_le_one) _)
  rcases lt_or_ge t 0 with ht | ht
  · -- Below level `0` the left side vanishes.
    have h0 (x : S) : (Ico 0 (a x)).indicator (1 : ℝ → ℝ) t = 0 :=
      indicator_of_notMem (fun hx : t ∈ Ico 0 (a x) => (not_le.2 ht) hx.1) _
    simpa [F, h0] using hG₀
  · -- At level `t ≥ 0` the two sides are `c π(L)` and `Q(L, Lᶜ)` for `L = {a > t}`.
    set L := {x | t < a x}
    have hL : π.real L = ∑ x, π.real {x} * (Ico 0 (a x)).indicator 1 t := by
      rw [Measure.measureReal_eq_sum_indicator_one_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : t < a x <;> simp [L, hx, ht]
    have hQ : (π ⊗ₘ κ).real (L ×ˢ Lᶜ) = G t := by
      rw [Measure.measureReal_compProd_prod]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hx : t < a x <;> by_cases hy : t < a y <;> simp [L, hx, hy, not_lt.1, mul_comm]
    simpa only [F, ← hL, ← hQ] using h t ht

/-- For an invariant `π` and `h ≥ 0`, the positive part of the flux of `h ²` along the transitions
is half of its absolute value `|h x ² - h y ²| = |h x - h y| (h x + h y)`. -/
private theorem sum_sum_max_sq_sub_sq_eq (hπ : κ.Invariant π) {h : S → ℝ} (h0 : ∀ x, 0 ≤ h x) :
    ∑ x, ∑ y, π.real {x} * (κ x).real {y} * max (h x ^ 2 - h y ^ 2) 0 =
      (∑ x, ∑ y, π.real {x} * (κ x).real {y} * (|h x - h y| * (h x + h y))) / 2 := by
  -- By invariance the transitions carry as much `h ²` in as out.
  have hbal : ∑ x, ∑ y, π.real {x} * (κ x).real {y} * (h x ^ 2 - h y ^ 2) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, sum_sum_measureReal_mul_measureReal_mul_left,
      hπ.sum_sum_measureReal_mul_measureReal_mul_right, sub_self]
  have hpt (x y : S) : π.real {x} * (κ x).real {y} * max (h x ^ 2 - h y ^ 2) 0 =
      (π.real {x} * (κ x).real {y} * (|h x - h y| * (h x + h y)) +
        π.real {x} * (κ x).real {y} * (h x ^ 2 - h y ^ 2)) / 2 := by
    have habs : |h x - h y| * (h x + h y) = |h x ^ 2 - h y ^ 2| := by
      rw [show h x ^ 2 - h y ^ 2 = (h x - h y) * (h x + h y) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (h0 x) (h0 y))]
    rw [habs]
    rcases le_total (h x ^ 2 - h y ^ 2) 0 with hle | hle
    · rw [max_eq_right hle, abs_of_nonpos hle]
      ring
    · rw [max_eq_left hle, abs_of_nonneg hle]
      ring
  simp only [hpt, ← Finset.sum_div, Finset.sum_add_distrib, hbal, add_zero]

/-- The Cauchy–Schwarz inequality for the flux of `h ²`: for an invariant `π`,
`(Σ_{x,y} π {x} κ x {y} |h x - h y| (h x + h y)) ² ≤ 2 E(h) · 4 Σ_x π {x} h x ²`. -/
private theorem sq_sum_sum_abs_sub_mul_add_le (hπ : κ.Invariant π) (h : S → ℝ) :
    (∑ x, ∑ y, π.real {x} * (κ x).real {y} * (|h x - h y| * (h x + h y))) ^ 2 ≤
      2 * κ.dirichletForm π h * (4 * ∑ x, π.real {x} * h x ^ 2) := by
  set w : S → S → ℝ := fun x y => π.real {x} * (κ x).real {y}
  have hw (x y : S) : 0 ≤ w x y := mul_nonneg measureReal_nonneg measureReal_nonneg
  have hE : ∑ x, ∑ y, w x y * (h x - h y) ^ 2 = 2 * κ.dirichletForm π h := by
    rw [dirichletForm_def, mul_div_cancel₀ _ two_ne_zero]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  -- Bound `(h x + h y) ² ≤ 2 h x ² + 2 h y ²` and sum using the row sums and the invariance of `π`.
  have hsum : ∑ x, ∑ y, w x y * (h x + h y) ^ 2 ≤ 4 * ∑ x, π.real {x} * h x ^ 2 := by
    calc ∑ x, ∑ y, w x y * (h x + h y) ^ 2
        ≤ ∑ x, ∑ y, (2 * (π.real {x} * (κ x).real {y} * h x ^ 2) +
            2 * (π.real {x} * (κ x).real {y} * h y ^ 2)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
            have h2 : (h x + h y) ^ 2 ≤ 2 * h x ^ 2 + 2 * h y ^ 2 := by
              nlinarith [sq_nonneg (h x - h y)]
            refine (mul_le_mul_of_nonneg_left h2 (hw x y)).trans (le_of_eq ?_)
            simp only [w]
            ring
      _ = 4 * ∑ x, π.real {x} * h x ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
            sum_sum_measureReal_mul_measureReal_mul_left,
            hπ.sum_sum_measureReal_mul_measureReal_mul_right]
          ring
  rw [← hE]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum
    (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (hw x y)
      (sq_nonneg _)))
  simp only [← Fintype.sum_prod_type']
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun p _ => mul_nonneg (hw _ _) (sq_nonneg _))
    (fun p _ => mul_nonneg (hw _ _) (sq_nonneg _)) fun p _ => le_of_eq ?_
  linear_combination (w p.1 p.2 ^ 2 * (h p.1 + h p.2) ^ 2) * sq_abs (h p.1 - h p.2)

/-- For a nonnegative `h` whose support has `π`-mass at most `1/2`,
`Φ⋆² Σ_x π {x} h x ² ≤ 2 E(h)`. -/
private theorem bottleneckRatio_sq_mul_sum_le (hπ : κ.Invariant π) {h : S → ℝ}
    (h0 : ∀ x, 0 ≤ h x) (hsupp : π.real {x | 0 < h x} ≤ 1 / 2) :
    κ.bottleneckRatio π ^ 2 * ∑ x, π.real {x} * h x ^ 2 ≤ 2 * κ.dirichletForm π h := by
  set Φ := κ.bottleneckRatio π
  set N := ∑ x, π.real {x} * h x ^ 2
  set D := ∑ x, ∑ y, π.real {x} * (κ x).real {y} * (|h x - h y| * (h x + h y))
  -- The co-area inequality applied to `h ²`, whose superlevel sets lie in the support of `h`.
  have hco : Φ * N ≤ D / 2 := by
    rw [← sum_sum_max_sq_sub_sq_eq hπ h0]
    refine mul_sum_le_sum_sum_max_sub (fun x => sq_nonneg _) fun t ht => ?_
    have hsub : {x | t < h x ^ 2} ⊆ {x | 0 < h x} := fun x (hx : t < h x ^ 2) =>
      (h0 x).lt_of_ne fun hx0 => by simp [← hx0] at hx; linarith
    rcases (measureReal_nonneg (μ := π) (s := {x | t < h x ^ 2})).eq_or_lt with hz | hpos
    · rw [← hz, mul_zero]
      exact measureReal_nonneg
    · have hΦ := bottleneckRatio_le_bottleneckRatioOf (κ := κ) MeasurableSet.of_discrete hpos
        ((measureReal_mono hsub).trans hsupp)
      rwa [bottleneckRatioOf_def, le_div_iff₀ hpos] at hΦ
  -- Conclude from `(2 Φ N) ² ≤ D ² ≤ 8 E(h) N`.
  have hcs := sq_sum_sum_abs_sub_mul_add_le hπ h
  have hN : 0 ≤ N := Finset.sum_nonneg fun x _ => mul_nonneg measureReal_nonneg (sq_nonneg _)
  have hΦ : 0 ≤ Φ := bottleneckRatio_nonneg
  rcases hN.eq_or_lt with hN0 | hNpos
  · rw [← hN0, mul_zero]
    exact mul_nonneg zero_le_two (dirichletForm_nonneg κ π h)
  · have h2 : (2 * (Φ * N)) ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have : (Φ ^ 2 * N) * N ≤ (2 * κ.dirichletForm π h) * N := by nlinarith
    exact le_of_mul_le_mul_right this hNpos

/-- **Cheeger's inequality**, Poincaré form of the lower bound: for an invariant probability measure
`π` on a finite state space, every function satisfies `Φ⋆² Var_π f ≤ 2 E(f)`. -/
theorem Invariant.bottleneckRatio_sq_mul_variance_le (hπ : κ.Invariant π) (f : S → ℝ) :
    κ.bottleneckRatio π ^ 2 * Var[f; π] ≤ 2 * κ.dirichletForm π f := by
  obtain ⟨m, h₁, h₂⟩ := π.exists_measureReal_lt_le_half (f := f) Measurable.of_discrete.aemeasurable
  rw [← one_div] at h₁ h₂
  set g : S → ℝ := fun x => f x - m
  -- The variance is at most the mean square deviation from the median.
  have hvar : Var[f; π] ≤ ∑ x, π.real {x} * g⁺ x ^ 2 + ∑ x, π.real {x} * g⁻ x ^ 2 := by
    calc Var[f; π] = Var[g; π] :=
          (variance_sub_const Measurable.of_discrete.aestronglyMeasurable _).symm
      _ ≤ ∫ x, g x ^ 2 ∂π := variance_le_expectation_sq Measurable.of_discrete.aestronglyMeasurable
      _ = _ := by
          rw [integral_fintype Integrable.of_finite, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [smul_eq_mul, Pi.posPart_apply, Pi.negPart_apply]
          rcases le_total (g x) 0 with hx | hx <;>
            simp only [posPart_of_nonpos, posPart_of_nonneg, negPart_of_nonpos, negPart_of_nonneg,
              hx] <;>
            ring
  -- Each part is supported on a set of mass at most `1/2`.
  have hsp : {x | 0 < g⁺ x} ⊆ {x | m < f x} := fun x hx => by
    simpa only [mem_ofPred_eq, Pi.posPart_apply, posPart_pos_iff, g, sub_pos] using hx
  have hsn : {x | 0 < g⁻ x} ⊆ {x | f x < m} := fun x hx => by
    simpa only [mem_ofPred_eq, Pi.negPart_apply, negPart_pos_iff, g, sub_neg] using hx
  have hp := bottleneckRatio_sq_mul_sum_le (κ := κ) hπ (h := g⁺) (fun x => posPart_nonneg _)
    ((measureReal_mono hsp).trans h₁)
  have hn := bottleneckRatio_sq_mul_sum_le (κ := κ) hπ (h := g⁻) (fun x => negPart_nonneg _)
    ((measureReal_mono hsn).trans h₂)
  -- Splitting into the two parts does not increase the Dirichlet form of `g`, which is that of `f`.
  have hsplit := dirichletForm_posPart_add_dirichletForm_negPart_le κ π g
  have hEg : κ.dirichletForm π g = κ.dirichletForm π f := dirichletForm_sub_const κ π f m
  have hΦ := sq_nonneg (κ.bottleneckRatio π)
  nlinarith [mul_le_mul_of_nonneg_left hvar hΦ]

/-- **Cheeger's inequality**, lower bound: for an invariant probability measure `π` on a finite
state space, `Φ⋆² / 2 ≤ γ`. -/
theorem Invariant.bottleneckRatio_sq_div_two_le_spectralGap (hπ : κ.Invariant π) :
    κ.bottleneckRatio π ^ 2 / 2 ≤ κ.spectralGap π := by
  by_cases h : ∃ f : S → ℝ, Var[f; π] ≠ 0
  · refine le_spectralGap h fun f hf => ?_
    rw [le_div_iff₀ ((variance_nonneg f π).lt_of_ne' hf)]
    linarith [hπ.bottleneckRatio_sq_mul_variance_le f]
  · -- Otherwise no set has `0 < π(A) ≤ 1/2`: its indicator would have nonzero variance.
    push Not at h
    rw [bottleneckRatio_eq_zero_of_forall fun A hA h₀ => ?_]
    · simpa using spectralGap_nonneg (κ := κ) (π := π)
    · by_contra h₁
      have hv := h (A.indicator 1)
      rw [TauCeti.variance_indicator_one hA] at hv
      nlinarith

end Cheeger

end ProbabilityTheory.Kernel
