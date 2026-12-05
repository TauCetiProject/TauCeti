/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Lattice.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform
import TauCeti.MeasureTheory.Measure.Dirac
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

* `TauCeti.IsDegenerate μ`: `μ` is a Dirac measure.
* `TauCeti.affineMap μ a b`: the image of a probability law on `ℝ` under `x ↦ a * x + b`.

## Main results

* `TauCeti.isDegenerate_of_norm_charFun_eq_one`: a probability law on `ℝ` whose characteristic
  function has modulus one at two frequencies with irrational ratio is degenerate.
* `TauCeti.isDegenerate_of_norm_charFun_mul_eq`: if `‖charFun μ (c * t)‖ = ‖charFun μ t‖` for all
  `t` and some `0 ≤ c < 1`, then `μ` is degenerate.
* `MeasureTheory.Measure.eq_of_map_add_const_eq`: no nonzero finite measure on `ℝ` is invariant
  under a nontrivial translation.
* `TauCeti.tendsto_affineMap`: affine images depend continuously on the law and the coefficients.
* `TauCeti.eq_and_eq_of_affineMap_eq`: a nondegenerate law determines the coefficients `a ≥ 0`
  and `b` of its affine images.
* `TauCeti.convergence_of_types`: the convergence of types theorem.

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

section Degenerate

variable {α : Type*} [MeasurableSpace α]

/-- A measure is degenerate when it is a point mass. -/
def IsDegenerate (μ : Measure α) : Prop := ∃ c : α, μ = Measure.dirac c

/-- The defining property of a degenerate measure. -/
theorem isDegenerate_iff {μ : Measure α} : IsDegenerate μ ↔ ∃ c : α, μ = Measure.dirac c :=
  Iff.rfl

/-- A Dirac measure is degenerate. -/
@[simp]
theorem isDegenerate_dirac (c : α) : IsDegenerate (Measure.dirac c) :=
  ⟨c, rfl⟩

end Degenerate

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
  refine ⟨x₀, Measure.eq_dirac_of_measure_singleton_eq_one ?_⟩
  have h1 : ∀ᵐ x ∂μ, x ∈ ({x₀} : Set ℝ) := hS.mono fun x hx ↦ hsub hx hx₀
  exact (prob_compl_eq_zero_iff (measurableSet_singleton x₀)).1 (mem_ae_iff.1 h1)

/-- A measure on `ℝ` whose characteristic function has modulus one everywhere is degenerate. Its
total mass is then `‖charFun μ 0‖ = 1`. -/
theorem isDegenerate_of_forall_norm_charFun_eq_one (μ : Measure ℝ)
    (h : ∀ t, ‖charFun μ t‖ = 1) : IsDegenerate μ := by
  have h0 := h 0
  rw [charFun_zero, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg] at h0
  have : IsProbabilityMeasure μ := ⟨(ENNReal.toReal_eq_one_iff _).1 h0⟩
  exact isDegenerate_of_norm_charFun_eq_one μ (h √2) (h 1) (by simpa using irrational_sqrt_two)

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

/-- **No nonzero finite measure on `ℝ` is invariant under a nontrivial translation**: if the
translates of `μ` by `b` and by `b'` agree, then `b = b'`. -/
theorem _root_.MeasureTheory.Measure.eq_of_map_add_const_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NeZero μ] {b b' : ℝ} (h : μ.map (· + b) = μ.map (· + b')) : b = b' := by
  -- The phases `exp (i b t)` and `exp (i b' t)` agree where `charFun μ` does not vanish.
  obtain ⟨δ, hδ, hδne⟩ := Metric.eventually_nhds_iff.1
    ((continuous_charFun_of_opensMeasurableSpace (μ := μ)).continuousAt.eventually_ne
      (by simp [charFun_zero, measureReal_univ_ne_zero] : charFun μ 0 ≠ 0))
  by_contra hbb
  set β := b - b'
  set t := δ / (2 * (|β| * δ + 1)) with ht
  have ht0 : 0 < t := by positivity
  have htδ : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg β) hδ.le) hδ.le]
  have hβt : |β * t| < 2 * Real.pi := by
    have : |β| * t < 1 := by
      rw [ht, mul_div_assoc', div_lt_one (by positivity)]
      nlinarith [mul_nonneg (abs_nonneg β) hδ.le]
    rw [abs_mul, abs_of_pos ht0]
    linarith [Real.two_le_pi]
  have hexp : cexp (↑(b * t) * I) = cexp (↑(b' * t) * I) := by
    have := congrArg (fun ν ↦ charFun ν t) h
    simp only [charFun_map_add_const] at this
    simpa [mul_comm] using mul_left_cancel₀ (hδne htδ) this
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have hk' : β * t = k * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, add_im, intCast_re, intCast_im,
      mul_re, re_ofNat, im_ofNat] at this
    simp only [β]
    linarith
  have hk0 : k = 0 := by
    rw [hk', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hβt
    have : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [hk0, Int.cast_zero, zero_mul] at hk'
  exact hbb (sub_eq_zero.1 ((mul_eq_zero.1 hk').resolve_right ht0.ne'))

/-! ### Affine images -/

/-- The image of a probability law on `ℝ` under the affine map `x ↦ a * x + b`. -/
def affineMap (μ : ProbabilityMeasure ℝ) (a b : ℝ) : ProbabilityMeasure ℝ :=
  μ.map fun x ↦ a * x + b

/-- The affine image of a law is the image measure under `x ↦ a * x + b`. -/
@[simp]
theorem toMeasure_affineMap (μ : ProbabilityMeasure ℝ) (a b : ℝ) :
    (affineMap μ a b : Measure ℝ) = (μ : Measure ℝ).map fun x ↦ a * x + b :=
  (rfl)

/-- The image of a law under a constant map `x ↦ 0 * x + b` is degenerate. -/
theorem isDegenerate_affineMap_zero (μ : ProbabilityMeasure ℝ) (b : ℝ) :
    IsDegenerate (affineMap μ 0 b : Measure ℝ) :=
  ⟨b, by simp [Measure.map_const]⟩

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
  set S : Set ℝ := {y | R ≤ nnDist 0 y}
  have hS : MeasurableSet S :=
    (isClosed_le continuous_const (continuous_const.nnDist continuous_id)).measurableSet
  -- Off `S`, the affine map lands outside the ball of radius `R'`.
  have hsub : Sᶜ ⊆ (fun x ↦ a n * x + b n) ⁻¹' {y | R' ≤ nnDist 0 y} := by
    intro x hx
    simp only [S, mem_compl_iff, mem_ofPred_eq, not_le, ← NNReal.coe_lt_coe, coe_nnDist,
      Real.dist_eq, zero_sub, abs_neg] at hx
    simp only [mem_preimage, mem_ofPred_eq, ← NNReal.coe_le_coe, coe_nnDist, Real.dist_eq,
      zero_sub, abs_neg]
    have hax : |a n * x| ≤ A * R := by
      rw [abs_mul, abs_of_nonneg (ha n)]
      exact mul_le_mul hAn hx.le (abs_nonneg x) ((ha n).trans hAn)
    have := abs_sub_abs_le_abs_sub (b n) (-(a n * x))
    rw [abs_neg, sub_neg_eq_add, add_comm] at this
    linarith
  have hcompl : (μ n : Measure ℝ) Sᶜ ≤ ε := by
    have hT : MeasurableSet {y : ℝ | R' ≤ nnDist 0 y} :=
      (isClosed_le continuous_const (continuous_const.nnDist continuous_id)).measurableSet
    refine (measure_mono hsub).trans (le_of_eq_of_le ?_ hR'n)
    rw [toMeasure_affineMap, Measure.map_apply (by fun_prop) hT]
  have := measure_add_measure_compl (μ := (μ n : Measure ℝ)) hS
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

end Types

end TauCeti
