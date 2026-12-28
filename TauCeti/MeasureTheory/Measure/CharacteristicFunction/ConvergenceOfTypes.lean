/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Lattice.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform
import TauCeti.MeasureTheory.Measure.Portmanteau

/-!
# Convergence of types

A measure is *degenerate* (`TauCeti.IsDegenerate`) when it is a point mass. The affine image
`TauCeti.affineMap μ a b` of a probability law `μ` on `ℝ` is its image under `x ↦ a * x + b`.

The **convergence of types theorem** (Khintchine) says that a weak limit determines the affine
normalization that produces it: if `μ n → μ₀` and the affine images
`affineMap (μ n) (a n) (b n)` with `a n ≥ 0` converge to `ν₀`, where `μ₀` and `ν₀` are not
degenerate, then `a n → a₀ > 0`, `b n → b₀` and `ν₀ = affineMap μ₀ a₀ b₀`.

## Main definitions

* `TauCeti.affineMap μ a b`: the image of a probability law on `ℝ` under `x ↦ a * x + b`.

## Main results

* `TauCeti.isDegenerate_of_norm_charFun_eq_one`: a probability law on `ℝ` whose characteristic
  function has modulus one at two frequencies with irrational ratio is degenerate.
* `TauCeti.IsDegenerate.norm_charFun_eq_one`: the characteristic function of a degenerate measure
  has modulus one.
* `TauCeti.isDegenerate_of_frequently_norm_charFun_eq_one`: a measure on `ℝ` whose characteristic
  function has modulus one at nonzero frequencies arbitrarily close to `0` is degenerate.
* `TauCeti.eventually_norm_charFun_lt_one`: the characteristic function of a nondegenerate
  probability law on `ℝ` has modulus less than one at all small nonzero frequencies.
* `TauCeti.isDegenerate_of_norm_charFun_mul_eq`: if `‖charFun μ (c * t)‖ = ‖charFun μ t‖` for all
  `t` and some `0 ≤ c < 1`, then `μ` is degenerate.
* `TauCeti.isDegenerate_affineMap_iff`: a nonzero affine image of a law is degenerate exactly
  when the law is.
* `TauCeti.tendsto_affineMap`: affine images depend continuously on the law and the coefficients.
* `TauCeti.eq_and_eq_of_affineMap_eq`: a nondegenerate law determines the coefficients `a ≥ 0`
  and `b` of its affine images.
* `TauCeti.convergence_of_types`: the convergence of types theorem.
* `MeasureTheory.TendstoInDistribution.exists_tendsto_div_and_map_eq`: the theorem for two
  normalizations `(Y n - b n) / a n` and `(Y n - b' n) / a' n` of the same random variables.
* `MeasureTheory.TendstoInDistribution.exists_tendsto_sub_div_and_map_eq`: the theorem for two
  centerings `(Y n - b n) / a n` and `(Y n - b' n) / a n` with the same `a n`, of any signs.
* `MeasureTheory.TendstoInDistribution.tendsto_div_and_tendsto_sub_div`: if both normalizations have
  the same nondegenerate limit, then `a n / a' n → 1` and `(b n - b' n) / a' n → 0`.
* `MeasureTheory.TendstoInDistribution.tendsto_inv_zero_of_isDegenerate`: if `(Y - b i) / a i`
  converges to an almost surely constant limit and `Y` is not almost surely constant, then
  `1 / a i → 0`.

## References

* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975, Theorem I.13, p. 17.
* R. Durrett, *Probability: Theory and Examples*, fifth edition, Theorem 3.8.9.
-/

public section

noncomputable section

open MeasureTheory Filter Set Complex
open scoped Topology ENNReal NNReal

namespace TauCeti

/-! ### Degenerate laws -/

/-- **Degeneracy from the modulus of the characteristic function.** A probability law on `ℝ` whose
characteristic function has modulus one at two frequencies `s`, `t` with irrational ratio `s / t`
is degenerate: almost every point lies on two translated lattices of incommensurable spans. -/
theorem isDegenerate_of_norm_charFun_eq_one (μ : Measure ℝ) [IsProbabilityMeasure μ] {s t : ℝ}
    (hs : ‖charFun μ s‖ = 1) (ht : ‖charFun μ t‖ = 1) (hst : Irrational (s / t)) :
    IsDegenerate μ := by
  obtain ⟨c, hc⟩ := (norm_charFun_eq_one_iff s).1 hs
  obtain ⟨d, hd⟩ := (norm_charFun_eq_one_iff t).1 ht
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at hst
  set S := {x : ℝ | (∃ n : ℤ, s * x = c + n * (2 * Real.pi)) ∧
    ∃ m : ℤ, t * x = d + m * (2 * Real.pi)}
  have hS : ∀ᵐ x ∂μ, x ∈ S := by
    filter_upwards [hc, hd] with x hx hx'
    simpa [S] using And.intro hx hx'
  -- Two points of `S` differ by a common multiple of `2π / s` and `2π / t`.
  have hsub : S.Subsingleton := by
    rintro x ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ y ⟨⟨n', hn'⟩, ⟨m', hm'⟩⟩
    by_contra hxy
    have hxy' : x - y ≠ 0 := sub_ne_zero.2 hxy
    have h1 : (x - y) * s = ((n - n' : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
    have h2 : (x - y) * t = ((m - m' : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
    have hm0 : m - m' ≠ 0 := by
      rintro h0
      rw [h0, Int.cast_zero, zero_mul] at h2
      exact mul_ne_zero hxy' ht0 h2
    refine (irrational_iff_ne_rational _).1 hst (n - n') (m - m') hm0 ?_
    rw [← mul_div_mul_left s t hxy', h1, h2, mul_div_mul_right _ _ (by positivity)]
  obtain ⟨x₀, hx₀⟩ := hS.exists
  refine isDegenerate_iff.2 ⟨x₀, Measure.eq_dirac_of_measure_singleton_eq_one ?_⟩
  have h1 : ∀ᵐ x ∂μ, x ∈ ({x₀} : Set ℝ) := hS.mono fun x hx ↦ hsub hx hx₀
  exact (prob_compl_eq_zero_iff (measurableSet_singleton x₀)).1 (mem_ae_iff.1 h1)

/-- A measure on `ℝ` whose characteristic function has modulus one everywhere is degenerate. Its
total mass is then `‖charFun μ 0‖ = 1`. -/
theorem isDegenerate_of_forall_norm_charFun_eq_one (μ : Measure ℝ)
    (h : ∀ t, ‖charFun μ t‖ = 1) : IsDegenerate μ := by
  have : IsProbabilityMeasure μ := μ.norm_charFun_zero_eq_one_iff.1 (h 0)
  exact isDegenerate_of_norm_charFun_eq_one μ (h √2) (h 1) (by simpa using irrational_sqrt_two)

/-- A measure on `ℝ` whose characteristic function has modulus one at nonzero frequencies
arbitrarily close to `0` is degenerate. -/
theorem isDegenerate_of_frequently_norm_charFun_eq_one (μ : Measure ℝ)
    (h : ∃ᶠ t in 𝓝[≠] 0, ‖charFun μ t‖ = 1) : IsDegenerate μ := by
  have hclosed : IsClosed {t | ‖charFun μ t‖ = 1} :=
    isClosed_eq continuous_charFun_of_opensMeasurableSpace.norm continuous_const
  have h0 : ‖charFun μ 0‖ = 1 :=
    hclosed.mem_of_frequently_of_tendsto h (tendsto_id.mono_left nhdsWithin_le_nhds)
  have : IsProbabilityMeasure μ := μ.norm_charFun_zero_eq_one_iff.1 h0
  -- The frequencies at which the modulus is one form a subgroup, which is dense and closed.
  let S : AddSubgroup ℝ := AddSubgroup.ofSub {t | ‖charFun μ t‖ = 1} ⟨0, by simp⟩
    fun s hs t ht ↦ by
      simpa only [mem_ofPred_eq, ← sub_eq_add_neg] using norm_charFun_sub_eq_one hs ht
  have hmem (t : ℝ) : t ∈ S ↔ ‖charFun μ t‖ = 1 := Iff.rfl
  have hS : Dense (S : Set ℝ) := by
    refine S.dense_of_not_isolated_zero fun ε hε ↦ ?_
    obtain ⟨t, ht, ht0, htε⟩ := (h.and_eventually (eventually_mem_nhdsWithin.and
      (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hε)))).exists
    refine ⟨|t|, ?_, abs_pos.2 ht0, by simpa using htε⟩
    rcases abs_choice t with habs | habs <;> simpa [habs, hmem, charFun_neg] using ht
  exact isDegenerate_of_forall_norm_charFun_eq_one μ fun t ↦
    closure_minimal (fun s hs ↦ (hmem s).1 hs) hclosed (hS t)

/-- The characteristic function of a probability law on `ℝ` that is not a point mass has modulus
less than one at all small nonzero frequencies. -/
theorem eventually_norm_charFun_lt_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ¬ IsDegenerate μ) : ∀ᶠ t in 𝓝[≠] 0, ‖charFun μ t‖ < 1 :=
  (not_frequently.1 (mt (isDegenerate_of_frequently_norm_charFun_eq_one μ) hμ)).mono
    fun t ht ↦ (norm_charFun_le_one t).lt_of_ne ht

/-- If the modulus of the characteristic function of a probability law on `ℝ` is invariant under
the contraction `t ↦ c * t` for some `0 ≤ c < 1`, then the law is degenerate. -/
theorem isDegenerate_of_norm_charFun_mul_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (h : ∀ t, ‖charFun μ (c * t)‖ = ‖charFun μ t‖) :
    IsDegenerate μ := by
  refine isDegenerate_of_forall_norm_charFun_eq_one μ fun t ↦ ?_
  have hpow : ∀ k : ℕ, ‖charFun μ (c ^ k * t)‖ = ‖charFun μ t‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, h, ih]
  have hlim : Tendsto (fun k : ℕ ↦ ‖charFun μ (c ^ k * t)‖) atTop (𝓝 ‖charFun μ 0‖) := by
    refine ((continuous_charFun_of_opensMeasurableSpace.tendsto 0).comp ?_).norm
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const t
  simp_rw [hpow, charFun_zero, probReal_univ, ofReal_one, norm_one] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- The characteristic function of a degenerate measure has modulus one everywhere. -/
theorem IsDegenerate.norm_charFun_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
    (h : IsDegenerate μ) (t : E) : ‖charFun μ t‖ = 1 := by
  obtain ⟨c, rfl⟩ := isDegenerate_iff.1 h
  rw [charFun_dirac, norm_exp_ofReal_mul_I]

/-! ### Affine images -/

/-- The image of a probability law on `ℝ` under the affine map `x ↦ a * x + b`. -/
def affineMap (μ : ProbabilityMeasure ℝ) (a b : ℝ) : ProbabilityMeasure ℝ :=
  μ.map fun x ↦ a * x + b

/-- The affine image of a law is the image measure under `x ↦ a * x + b`. -/
@[simp]
theorem toMeasure_affineMap (μ : ProbabilityMeasure ℝ) (a b : ℝ) :
    (affineMap μ a b : Measure ℝ) = (μ : Measure ℝ).map fun x ↦ a * x + b :=
  ProbabilityMeasure.toMeasure_map μ

/-- The affine map `x ↦ 1 * x + 0` leaves a law unchanged. -/
@[simp]
theorem affineMap_one_zero (μ : ProbabilityMeasure ℝ) : affineMap μ 1 0 = μ := by
  refine ProbabilityMeasure.toMeasure_injective ?_
  simp [Measure.map_id']

/-- Affine images compose: the image of `affineMap μ a b` under `y ↦ c * y + d` is the image of
`μ` under `x ↦ (c * a) * x + (c * b + d)`. -/
@[simp]
theorem affineMap_affineMap (μ : ProbabilityMeasure ℝ) (a b c d : ℝ) :
    affineMap (affineMap μ a b) c d = affineMap μ (c * a) (c * b + d) := by
  refine ProbabilityMeasure.toMeasure_injective ?_
  simp only [toMeasure_affineMap]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x
  simp only [Function.comp_apply]
  ring

/-- For a nonzero scale `a`, the affine image `affineMap μ a b` is degenerate exactly when `μ`
is. -/
theorem isDegenerate_affineMap_iff (μ : ProbabilityMeasure ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    IsDegenerate (affineMap μ a b : Measure ℝ) ↔ IsDegenerate (μ : Measure ℝ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa using h.map (f := fun x ↦ a * x + b) (by fun_prop)⟩
  -- The map `y ↦ a⁻¹ * y - a⁻¹ * b` undoes the affine map.
  have := h.map (f := fun y ↦ a⁻¹ * y + -(a⁻¹ * b)) (by fun_prop)
  rwa [← toMeasure_affineMap, affineMap_affineMap, inv_mul_cancel₀ ha, add_neg_cancel,
    affineMap_one_zero] at this

/-- The image of a law under a constant map `x ↦ 0 * x + b` is degenerate. -/
theorem isDegenerate_affineMap_zero (μ : ProbabilityMeasure ℝ) (b : ℝ) :
    IsDegenerate (affineMap μ 0 b : Measure ℝ) :=
  isDegenerate_iff.2 ⟨b, by simp [Measure.map_const]⟩

/-- The characteristic function of an affine image:
`charFun (affineMap μ a b) t = charFun μ (a * t) * exp (i b t)`. -/
theorem charFun_affineMap (μ : ProbabilityMeasure ℝ) (a b t : ℝ) :
    charFun (affineMap μ a b : Measure ℝ) t =
      charFun (μ : Measure ℝ) (a * t) * cexp (↑(b * t) * I) := by
  have hf : (fun x : ℝ ↦ a * x + b) = (· + b) ∘ (a * ·) := rfl
  rw [toMeasure_affineMap, hf, ← Measure.map_map (by fun_prop) (by fun_prop),
    charFun_map_add_const, charFun_map_mul]
  simp [mul_comm]

/-- The modulus of the characteristic function of an affine image does not see the shift. -/
theorem norm_charFun_affineMap (μ : ProbabilityMeasure ℝ) (a b t : ℝ) :
    ‖charFun (affineMap μ a b : Measure ℝ) t‖ = ‖charFun (μ : Measure ℝ) (a * t)‖ := by
  rw [charFun_affineMap, norm_mul, norm_exp_ofReal_mul_I, mul_one]

/-- **Continuity of affine images.** If `μ n → μ₀`, `a n → a₀` and `b n → b₀`, then
`affineMap (μ n) (a n) (b n) → affineMap μ₀ a₀ b₀`. -/
theorem tendsto_affineMap {μ : ℕ → ProbabilityMeasure ℝ} {μ₀ : ProbabilityMeasure ℝ}
    {a b : ℕ → ℝ} {a₀ b₀ : ℝ} (hμ : Tendsto μ atTop (𝓝 μ₀)) (ha : Tendsto a atTop (𝓝 a₀))
    (hb : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun n ↦ affineMap (μ n) (a n) (b n)) atTop (𝓝 (affineMap μ₀ a₀ b₀)) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t ↦ ?_
  simp_rw [charFun_affineMap]
  exact (tendsto_charFun_apply_of_tendsto hμ (ha.mul_const t)).mul
    ((continuous_ofReal.tendsto _).comp (hb.mul_const t) |>.mul_const I |>.cexp)

/-- **Uniqueness of the normalization.** A nondegenerate law `μ` determines the coefficients
`a, b` with `a ≥ 0` of its affine images: `affineMap μ a b = affineMap μ a' b'` forces `a = a'`
and `b = b'`. -/
theorem eq_and_eq_of_affineMap_eq {μ : ProbabilityMeasure ℝ} (hμ : ¬ IsDegenerate (μ : Measure ℝ))
    {a b a' b' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (h : affineMap μ a b = affineMap μ a' b') :
    a = a' ∧ b = b' := by
  have hnorm : ∀ t, ‖charFun (μ : Measure ℝ) (a * t)‖ = ‖charFun (μ : Measure ℝ) (a' * t)‖ :=
    fun t ↦ by rw [← norm_charFun_affineMap μ a b, h, norm_charFun_affineMap]
  -- A strictly smaller scale would make the modulus invariant under a contraction.
  have key : ∀ {p q : ℝ}, 0 ≤ p →
      (∀ t, ‖charFun (μ : Measure ℝ) (p * t)‖ = ‖charFun (μ : Measure ℝ) (q * t)‖) → ¬ p < q := by
    intro p q hp hpq hlt
    have hq : 0 < q := hp.trans_lt hlt
    refine hμ (isDegenerate_of_norm_charFun_mul_eq _ (div_nonneg hp hq.le)
      ((div_lt_one hq).2 hlt) fun t ↦ ?_)
    have := hpq (t / q)
    rwa [mul_div_cancel₀ t hq.ne', mul_div_assoc', ← div_mul_eq_mul_div] at this
  have haa : a = a' :=
    le_antisymm (not_lt.1 (key ha' fun t ↦ (hnorm t).symm)) (not_lt.1 (key ha hnorm))
  subst haa
  refine ⟨rfl, ?_⟩
  -- With equal scales, the two images are translates of the same law.
  have hmap (c : ℝ) :
      (affineMap μ a c : Measure ℝ) = ((μ : Measure ℝ).map (a * ·)).map (· + c) := by
    rw [toMeasure_affineMap, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  refine Measure.eq_of_map_add_const_eq ((μ : Measure ℝ).map (a * ·)) ?_
  rw [← hmap, ← hmap, h]

/-! ### Convergence of types -/

section Types

variable {μ : ℕ → ProbabilityMeasure ℝ} {μ₀ ν₀ : ProbabilityMeasure ℝ} {a b : ℕ → ℝ}

/-- Nondegeneracy of the limit `μ₀` bounds the scales from above. -/
private theorem exists_eventually_le_of_tendsto_affineMap (hμ : Tendsto μ atTop (𝓝 μ₀))
    (hν : Tendsto (fun n ↦ affineMap (μ n) (a n) (b n)) atTop (𝓝 ν₀))
    (hμ₀ : ¬ IsDegenerate (μ₀ : Measure ℝ)) : ∃ A, ∀ᶠ n in atTop, a n ≤ A := by
  by_contra hcon
  push Not at hcon
  obtain ⟨φ, hφ, hφa⟩ :=
    extraction_forall_of_frequently (P := fun m n ↦ (m : ℝ) < a n) fun m ↦
      (hcon m).mono fun _ h ↦ h
  have hpos : ∀ m, 0 < a (φ m) := fun m ↦ (Nat.cast_nonneg m).trans_lt (hφa m)
  have htop : Tendsto (fun m ↦ a (φ m)) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ (hφa m).le) tendsto_natCast_atTop_atTop
  refine hμ₀ (isDegenerate_of_forall_norm_charFun_eq_one _ fun t ↦ ?_)
  have h1 := ((ProbabilityMeasure.tendsto_iff_tendsto_charFun.1
    (hμ.comp hφ.tendsto_atTop)) t).norm
  -- At the frequency `t / a n`, the images see the frequency `t` of `μ n`.
  have h2 := (tendsto_charFun_apply_of_tendsto (hν.comp hφ.tendsto_atTop)
    (tendsto_const_nhds.div_atTop htop : Tendsto (fun m ↦ t / a (φ m)) atTop (𝓝 0))).norm
  simp only [Function.comp_def, norm_charFun_affineMap, mul_div_cancel₀ _ (hpos _).ne',
    charFun_zero, probReal_univ, ofReal_one, norm_one] at h1 h2
  exact tendsto_nhds_unique h1 h2

/-- Given bounded scales, the shifts stay bounded, by tightness of `μ n` and of their images. -/
private theorem exists_eventually_abs_le_of_tendsto_affineMap (ha : ∀ n, 0 ≤ a n) {A : ℝ}
    (hA : ∀ᶠ n in atTop, a n ≤ A) (hμ : Tendsto μ atTop (𝓝 μ₀))
    (hν : Tendsto (fun n ↦ affineMap (μ n) (a n) (b n)) atTop (𝓝 ν₀)) :
    ∃ B, ∀ᶠ n in atTop, |b n| ≤ B := by
  set ε : ℝ≥0∞ := 2⁻¹ / 2
  have hε : 0 < ε := ENNReal.half_pos (by simp)
  have hεε : ε + ε < 1 := by
    rw [ENNReal.add_halves]
    exact ENNReal.inv_lt_one.2 ENNReal.one_lt_two
  obtain ⟨R, hR⟩ := ProbabilityMeasure.exists_measure_nndist_ge_le_of_tendsto hμ 0 hε
  obtain ⟨R', hR'⟩ := ProbabilityMeasure.exists_measure_nndist_ge_le_of_tendsto hν 0 hε
  refine ⟨R' + A * R, ?_⟩
  filter_upwards [hA, hR, hR'] with n hAn hRn hR'n
  by_contra hb
  push Not at hb
  have hmeas (r : ℝ≥0) : MeasurableSet {y : ℝ | r ≤ nnDist 0 y} :=
    (isClosed_le continuous_const (continuous_const.nnDist continuous_id)).measurableSet
  have hiff (r : ℝ≥0) (y : ℝ) : r ≤ nnDist 0 y ↔ (r : ℝ) ≤ |y| := by
    rw [← NNReal.coe_le_coe, coe_nnDist, Real.dist_eq, zero_sub, abs_neg]
  set S : Set ℝ := {y | R ≤ nnDist 0 y}
  -- Off `S`, the affine map lands outside the ball of radius `R'`.
  have hsub : Sᶜ ⊆ (fun x ↦ a n * x + b n) ⁻¹' {y | R' ≤ nnDist 0 y} := by
    intro x hx
    simp only [S, mem_compl_iff, mem_ofPred_eq, hiff, not_le] at hx
    simp only [mem_preimage, mem_ofPred_eq, hiff]
    have hax : |a n * x| ≤ A * R := by
      rw [abs_mul, abs_of_nonneg (ha n)]
      exact mul_le_mul hAn hx.le (abs_nonneg x) ((ha n).trans hAn)
    have := abs_sub_abs_le_abs_sub (b n) (-(a n * x))
    rw [abs_neg, sub_neg_eq_add, add_comm] at this
    linarith
  have hcompl : (μ n : Measure ℝ) Sᶜ ≤ ε := by
    refine (measure_mono hsub).trans (le_of_eq_of_le ?_ hR'n)
    rw [toMeasure_affineMap, Measure.map_apply (by fun_prop) (hmeas R')]
  have := measure_add_measure_compl (μ := (μ n : Measure ℝ)) (hmeas R)
  rw [measure_univ] at this
  exact (lt_irrefl (1 : ℝ≥0∞)) ((this.symm.le.trans (add_le_add hRn hcompl)).trans_lt hεε)

/-- Along a subsequence, the scales and shifts converge, the limit scale is positive and the limit
law is the corresponding affine image of `μ₀`. -/
private theorem exists_subseq_tendsto_of_tendsto_affineMap (ha : ∀ n, 0 ≤ a n)
    (hμ : Tendsto μ atTop (𝓝 μ₀))
    (hν : Tendsto (fun n ↦ affineMap (μ n) (a n) (b n)) atTop (𝓝 ν₀))
    (hμ₀ : ¬ IsDegenerate (μ₀ : Measure ℝ)) (hν₀ : ¬ IsDegenerate (ν₀ : Measure ℝ)) :
    ∃ φ : ℕ → ℕ, ∃ a₀ b₀ : ℝ, StrictMono φ ∧ 0 < a₀ ∧ Tendsto (a ∘ φ) atTop (𝓝 a₀) ∧
      Tendsto (b ∘ φ) atTop (𝓝 b₀) ∧ ν₀ = affineMap μ₀ a₀ b₀ := by
  obtain ⟨A, hA⟩ := exists_eventually_le_of_tendsto_affineMap hμ hν hμ₀
  obtain ⟨B, hB⟩ := exists_eventually_abs_le_of_tendsto_affineMap ha hA hμ hν
  obtain ⟨⟨a₀, b₀⟩, hp, φ, hφ, hlim⟩ := tendsto_subseq_of_frequently_bounded
    (s := Icc 0 A ×ˢ Icc (-B) B) (Metric.isBounded_Icc 0 A |>.prod (Metric.isBounded_Icc (-B) B))
    (x := fun n ↦ (a n, b n))
    ((hA.and hB).mono fun n h ↦ ⟨⟨ha n, h.1⟩, abs_le.1 h.2⟩).frequently
  rw [(isClosed_Icc.prod isClosed_Icc).closure_eq] at hp
  have haφ : Tendsto (a ∘ φ) atTop (𝓝 a₀) := (continuous_fst.tendsto _).comp hlim
  have hbφ : Tendsto (b ∘ φ) atTop (𝓝 b₀) := (continuous_snd.tendsto _).comp hlim
  have hν₀eq : ν₀ = affineMap μ₀ a₀ b₀ :=
    tendsto_nhds_unique (hν.comp hφ.tendsto_atTop)
      (tendsto_affineMap (hμ.comp hφ.tendsto_atTop) haφ hbφ)
  refine ⟨φ, a₀, b₀, hφ, hp.1.1.lt_of_ne fun h ↦ ?_, haφ, hbφ, hν₀eq⟩
  have h' : a₀ = 0 := h.symm
  rw [hν₀eq, h'] at hν₀
  exact hν₀ (isDegenerate_affineMap_zero μ₀ b₀)

/-- **Convergence of types** (Khintchine). If `μ n → μ₀` and the affine images
`affineMap (μ n) (a n) (b n)` with `a n ≥ 0` converge to `ν₀`, and `μ₀` and `ν₀` are not
degenerate, then `a n → a₀` for some `a₀ > 0`, `b n → b₀`, and `ν₀ = affineMap μ₀ a₀ b₀`. -/
theorem convergence_of_types (ha : ∀ n, 0 ≤ a n) (hμ : Tendsto μ atTop (𝓝 μ₀))
    (hν : Tendsto (fun n ↦ affineMap (μ n) (a n) (b n)) atTop (𝓝 ν₀))
    (hμ₀ : ¬ IsDegenerate (μ₀ : Measure ℝ)) (hν₀ : ¬ IsDegenerate (ν₀ : Measure ℝ)) :
    ∃ a₀ b₀ : ℝ, 0 < a₀ ∧ Tendsto a atTop (𝓝 a₀) ∧ Tendsto b atTop (𝓝 b₀) ∧
      ν₀ = affineMap μ₀ a₀ b₀ := by
  obtain ⟨-, a₀, b₀, -, ha₀, -, -, hν₀eq⟩ :=
    exists_subseq_tendsto_of_tendsto_affineMap ha hμ hν hμ₀ hν₀
  -- Every subsequence has a further subsequence along which `(a, b) → (a₀, b₀)`.
  have key : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ ms : ℕ → ℕ,
      Tendsto (fun n ↦ a (ns (ms n))) atTop (𝓝 a₀) ∧
        Tendsto (fun n ↦ b (ns (ms n))) atTop (𝓝 b₀) := by
    intro ns hns
    obtain ⟨ψ, a₁, b₁, -, ha₁, haψ, hbψ, hν₁⟩ := exists_subseq_tendsto_of_tendsto_affineMap
      (fun n ↦ ha (ns n)) (hμ.comp hns) (hν.comp hns) hμ₀ hν₀
    obtain ⟨rfl, rfl⟩ := eq_and_eq_of_affineMap_eq hμ₀ ha₁.le ha₀.le (hν₁.symm.trans hν₀eq)
    exact ⟨ψ, haψ, hbψ⟩
  exact ⟨a₀, b₀, ha₀, tendsto_of_subseq_tendsto fun ns hns ↦ (key ns hns).imp fun _ h ↦ h.1,
    tendsto_of_subseq_tendsto fun ns hns ↦ (key ns hns).imp fun _ h ↦ h.2, hν₀eq⟩

/-- **Two normalizations of the same random variables.** If `(Y n - b n) / a n` and
`(Y n - b' n) / a' n`, with `a n > 0` and `a' n > 0` for large `n`, converge in distribution to `Z`
and `Z'`, and neither limit is almost surely constant, then `a n / a' n → c` for some `c > 0`,
`(b n - b' n) / a' n → d`, and `Z'` has the law of `c Z + d`. -/
theorem _root_.MeasureTheory.TendstoInDistribution.exists_tendsto_div_and_map_eq
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {Q : Measure Ω₁} [IsProbabilityMeasure Q] {Q' : Measure Ω₂} [IsProbabilityMeasure Q']
    {Y : ∀ n, Ω n → ℝ} {Z : Ω₁ → ℝ} {Z' : Ω₂ → ℝ} {a' b' : ℕ → ℝ}
    (h : TendstoInDistribution (fun n ω ↦ (Y n ω - b n) / a n) atTop Z P Q)
    (h' : TendstoInDistribution (fun n ω ↦ (Y n ω - b' n) / a' n) atTop Z' P Q')
    (ha : ∀ᶠ n in atTop, 0 < a n) (ha' : ∀ᶠ n in atTop, 0 < a' n)
    (hZ : ¬ IsDegenerate (Q.map Z)) (hZ' : ¬ IsDegenerate (Q'.map Z')) :
    ∃ c d : ℝ, 0 < c ∧ Tendsto (fun n ↦ a n / a' n) atTop (𝓝 c) ∧
      Tendsto (fun n ↦ (b n - b' n) / a' n) atTop (𝓝 d) ∧
      Q'.map Z' = (Q.map Z).map fun x ↦ c * x + d := by
  -- `(Y n - b' n) / a' n` is an affine image of `(Y n - b n) / a n`, of scale `a n / a' n > 0`.
  have hpos : ∀ᶠ n in atTop, |a n / a' n| = a n / a' n := by
    filter_upwards [ha, ha'] with n hn hn' using abs_of_pos (div_pos hn hn')
  have key : Tendsto (fun n ↦ affineMap ((P n).map fun ω ↦ (Y n ω - b n) / a n).toProbabilityMeasure
      |a n / a' n| ((b n - b' n) / a' n)) atTop (𝓝 (Q'.map Z').toProbabilityMeasure) := by
    refine h'.tendsto.congr' ?_
    filter_upwards [ha, ha', hpos] with n hn hn' hn''
    refine ProbabilityMeasure.toMeasure_injective ?_
    rw [toMeasure_affineMap, Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) (h.forall_aemeasurable n)]
    congr 1 with ω
    rw [Function.comp_apply, hn'']
    field_simp
    ring
  obtain ⟨c, d, hc, hca, hd, heq⟩ :=
    convergence_of_types (fun n ↦ abs_nonneg _) h.tendsto key hZ hZ'
  exact ⟨c, d, hc, hca.congr' hpos, hd, by simpa using congrArg ProbabilityMeasure.toMeasure heq⟩

/-- **Two centerings with the same norming.** If `(Y n - b n) / a n` and `(Y n - b' n) / a n`
converge in distribution to `Z` and `Z'`, then `(b n - b' n) / a n → d` for some `d`, and `Z'` has
the law of `Z + d`. The signs of the `a n` play no role, and the limits can be almost surely
constant. -/
theorem _root_.MeasureTheory.TendstoInDistribution.exists_tendsto_sub_div_and_map_eq
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {Q : Measure Ω₁} [IsProbabilityMeasure Q] {Q' : Measure Ω₂} [IsProbabilityMeasure Q']
    {Y : ∀ n, Ω n → ℝ} {Z : Ω₁ → ℝ} {Z' : Ω₂ → ℝ} {b' : ℕ → ℝ}
    (h : TendstoInDistribution (fun n ω ↦ (Y n ω - b n) / a n) atTop Z P Q)
    (h' : TendstoInDistribution (fun n ω ↦ (Y n ω - b' n) / a n) atTop Z' P Q') :
    ∃ d : ℝ, Tendsto (fun n ↦ (b n - b' n) / a n) atTop (𝓝 d) ∧
      Q'.map Z' = (Q.map Z).map fun x ↦ x + d := by
  -- `(Y n - b' n) / a n` is the translate of `(Y n - b n) / a n` by `(b n - b' n) / a n`.
  have key : Tendsto (fun n ↦ affineMap ((P n).map fun ω ↦ (Y n ω - b n) / a n).toProbabilityMeasure
      1 ((b n - b' n) / a n)) atTop (𝓝 (Q'.map Z').toProbabilityMeasure) := by
    refine h'.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    rw [toMeasure_affineMap, Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) (h.forall_aemeasurable n)]
    congr 1 with ω
    rw [Function.comp_apply]
    ring
  obtain ⟨B, hB⟩ := exists_eventually_abs_le_of_tendsto_affineMap (fun _ ↦ zero_le_one)
    (.of_forall fun _ ↦ le_rfl) h.tendsto key
  -- Every subsequence of the translations has a convergent subsequence, and the law of `Z'`
  -- determines its limit.
  have hsub (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) : ∃ (ms : ℕ → ℕ) (d : ℝ),
      Tendsto (fun n ↦ (b (ns (ms n)) - b' (ns (ms n))) / a (ns (ms n))) atTop (𝓝 d) ∧
        Q'.map Z' = (Q.map Z).map fun x ↦ x + d := by
    obtain ⟨d, -, φ, hφ, hd⟩ := tendsto_subseq_of_frequently_bounded (Metric.isBounded_Icc (-B) B)
      ((hns.eventually hB).mono fun n hn ↦ abs_le.1 hn).frequently
    have hφ' := hns.comp hφ.tendsto_atTop
    have := tendsto_nhds_unique (key.comp hφ')
      (tendsto_affineMap (h.tendsto.comp hφ') tendsto_const_nhds hd)
    exact ⟨φ, d, hd, by simpa using congrArg ProbabilityMeasure.toMeasure this⟩
  obtain ⟨-, d, -, hd⟩ := hsub id tendsto_id
  refine ⟨d, tendsto_of_subseq_tendsto fun ns hns ↦ ?_, hd⟩
  obtain ⟨ms, d', hlim, hd'⟩ := hsub ns hns
  obtain rfl := Measure.eq_of_map_add_const_eq _ (hd'.symm.trans hd)
  exact ⟨ms, hlim⟩

/-- **Two normalizations with the same limit.** If `(Y n - b n) / a n` and `(Y n - b' n) / a' n`,
with `a n > 0` and `a' n > 0` for large `n`, both converge in distribution to `Z`, which is not
almost surely constant, then `a n / a' n → 1` and `(b n - b' n) / a' n → 0`. -/
theorem _root_.MeasureTheory.TendstoInDistribution.tendsto_div_and_tendsto_sub_div
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω₁ : Type*} [MeasurableSpace Ω₁] {Q : Measure Ω₁}
    [IsProbabilityMeasure Q] {Y : ∀ n, Ω n → ℝ} {Z : Ω₁ → ℝ} {a' b' : ℕ → ℝ}
    (h : TendstoInDistribution (fun n ω ↦ (Y n ω - b n) / a n) atTop Z P Q)
    (h' : TendstoInDistribution (fun n ω ↦ (Y n ω - b' n) / a' n) atTop Z P Q)
    (ha : ∀ᶠ n in atTop, 0 < a n) (ha' : ∀ᶠ n in atTop, 0 < a' n)
    (hZ : ¬ IsDegenerate (Q.map Z)) :
    Tendsto (fun n ↦ a n / a' n) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (b n - b' n) / a' n) atTop (𝓝 0) := by
  obtain ⟨c, d, hc, hlim, hlim', hmap⟩ := h.exists_tendsto_div_and_map_eq h' ha ha' hZ hZ
  have heq : affineMap (Q.map Z).toProbabilityMeasure c d =
      affineMap (Q.map Z).toProbabilityMeasure 1 0 :=
    ProbabilityMeasure.toMeasure_injective (by simpa using hmap.symm)
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_affineMap_eq (by simpa using hZ) hc.le zero_le_one heq
  exact ⟨hlim, hlim'⟩

end Types

/-- **Norming constants of a fixed random variable.** If `Y` is not almost surely constant and
`(Y - b i) / a i` converges in distribution to an almost surely constant limit along a filter, then
`1 / a i → 0`. The signs of the `a i` play no role, and `1 / a i = 0` when `a i = 0`. -/
theorem _root_.MeasureTheory.TendstoInDistribution.tendsto_inv_zero_of_isDegenerate
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q] {l : Filter ι} {Y : Ω → ℝ}
    {Z : Ω' → ℝ} {a b : ι → ℝ}
    (h : TendstoInDistribution (fun i ω ↦ (Y ω - b i) / a i) l Z (fun _ ↦ P) Q)
    (hZ : IsDegenerate (Q.map Z)) (hY : ¬ IsDegenerate (P.map Y)) :
    Tendsto (fun i ↦ (a i)⁻¹) l (𝓝 0) := by
  by_contra hcon
  obtain ⟨ε, hε, hfreq⟩ : ∃ ε > 0, ∃ᶠ i in l, ε ≤ |(a i)⁻¹| := by
    simpa only [Metric.tendsto_nhds, not_forall, not_eventually, not_lt, dist_zero_right,
      Real.norm_eq_abs, exists_prop] using hcon
  have hYm : AEMeasurable Y P := by
    obtain ⟨i, hi⟩ := hfreq.exists
    have hai : a i ≠ 0 := by simpa using abs_pos.1 (hε.trans_le hi)
    exact (((h.forall_aemeasurable i).mul_const (a i)).add_const (b i)).congr
      (.of_forall fun ω ↦ by simp [hai])
  obtain ⟨v, hv⟩ := (eventually_norm_charFun_lt_one hY).exists
  -- Along an ultrafilter `v * a i` converges, and there `‖φ v‖` is the modulus at `v * a i` of the
  -- characteristic function of `(Y - b i) / a i`, which tends to `1`.
  have := frequently_iff_neBot.1 hfreq
  obtain ⟨g, hg⟩ := Ultrafilter.exists_le (l ⊓ 𝓟 {i | ε ≤ |(a i)⁻¹|})
  have hgε : ∀ᶠ i in (g : Filter ι), ε ≤ |(a i)⁻¹| := hg (mem_inf_of_right (mem_principal_self _))
  obtain ⟨u, -, hu⟩ := (isCompact_closedBall (0 : ℝ) (|v| * ε⁻¹)).ultrafilter_le_nhds'
    (g.map fun i ↦ v * a i) <| hgε.mono fun i hi ↦ by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul]
      gcongr
      simpa [abs_inv] using inv_anti₀ hε hi
  have hlim := (tendsto_charFun_apply_of_tendsto (h.tendsto.mono_left (hg.trans inf_le_left))
    (s := fun i ↦ v * a i) hu).norm
  refine hv.ne (tendsto_nhds_unique (tendsto_const_nhds.congr' (hgε.mono fun i hi ↦ ?_))
    (hlim.trans_eq (by simp [hZ.norm_charFun_eq_one])))
  have hai : a i ≠ 0 := by simpa using abs_pos.1 (hε.trans_le hi)
  have hmap : ((P.map fun ω ↦ (Y ω - b i) / a i).toProbabilityMeasure) =
      affineMap (P.map Y).toProbabilityMeasure (a i)⁻¹ (-(b i / a i)) := by
    refine ProbabilityMeasure.toMeasure_injective ?_
    rw [toMeasure_affineMap, Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) hYm]
    congr 1 with ω
    rw [Function.comp_apply]
    ring
  rw [hmap, norm_charFun_affineMap, mul_comm v, inv_mul_cancel_left₀ hai,
    Measure.coe_toProbabilityMeasure]

end TauCeti
