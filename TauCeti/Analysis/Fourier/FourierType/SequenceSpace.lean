/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Fourier.FourierType.Basic
public import TauCeti.Analysis.Fourier.FourierType.Torus
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Data.ENNReal.Inv
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Fourier type of sequence spaces

Let `V` be a finite-dimensional real inner product space with its Lebesgue measure, `X` a complex
Banach space, `ι` an index type and `1 ≤ p, q, r ≤ ∞`. This file determines when the sequence space
`ℓʳ(ι; X)`, Mathlib's `lp (fun _ : ι ↦ X) r`, has a Fourier bound at `(p, q)` in the sense of
`TauCeti.FourierBound`.

* `TauCeti.FourierBound.lp`: for `p ≤ r ≤ q < ∞` and countable `ι`, a Fourier bound `A` for `X`
  is a Fourier bound for `ℓʳ(ι; X)`. The Fourier transform acts coordinatewise, and Minkowski's
  inequality for mixed norms (`TauCeti.eLpNorm_eLpNorm_swap_le`) moves the `ℓʳ` norm inside the
  `L^q` norm, since `r ≤ q`, and back outside the `Lᵖ` norm, since `p ≤ r`:
  `‖𝓕 f‖_{L^q(ℓʳ)} ≤ ‖(‖𝓕 fᵢ‖_q)ᵢ‖_{ℓʳ} ≤ A ‖(‖fᵢ‖_p)ᵢ‖_{ℓʳ} ≤ A ‖f‖_{Lᵖ(ℓʳ)}`.
* `TauCeti.not_fourierBound_lp_of_lt`: for `r < p`, a nonzero `V`, a nonzero `X` and an infinite
  `ι`, the space `ℓʳ(ι; X)` has no Fourier bound at `(p, q)`. Place `N` disjoint translates of
  `𝟙_{B(0, 1)}` in `N` different coordinates: the `Lᵖ` norm grows like `N ^ (1 / p)`, while the
  `L^q` norm of the Fourier transform grows like `N ^ (1 / r)`.
* `TauCeti.not_fourierBound_lp_of_gt`: in the same way for `q < r`, again for a nonzero `V`, a
  nonzero `X` and an infinite `ι`, with `𝟙_{B(0, 1)}` modulated by `N` well-separated
  frequencies: the `Lᵖ` norm grows like `N ^ (1 / r)`, while the `L^q` norm of the Fourier
  transform grows like `N ^ (1 / q)`.
* `TauCeti.FourierBound.exists_fourierBound_lp_iff`: for a nonzero `V`, if a nonzero `X` has a
  Fourier bound at the conjugate exponents `(p, q)` and `ι` is countably infinite, then
  `ℓʳ(ι; X)` has a Fourier bound at `(p, q)` if and only if `p ≤ r ≤ q`.
* `TauCeti.exists_fourierBound_lp_complex_iff`: by the Hausdorff–Young inequality, for a nonzero
  `V`, a countably infinite `ι` and `1 ≤ p ≤ 2` with conjugate exponent `q`, the scalar space
  `ℓʳ(ι)` has Fourier type `p` if and only if `p ≤ r ≤ q`, that is, if and only if `p` is at most
  both `r` and the conjugate exponent of `r`.

The same holds on the torus `𝕋ᵈ` and on the lattice `ℤᵈ` of positive dimension, for the torus and
lattice bounds `TauCeti.TorusBound` and `TauCeti.LatticeBound`. For conjugate exponents
`1 < p < ∞` and `q` these bounds exist exactly when a Euclidean Fourier bound on `ℝᵈ` does
(`TauCeti.exists_fourierBound_iff_exists_torusBound`,
`TauCeti.exists_fourierBound_iff_exists_latticeBound`), and at `p = 1` every space has them.

* `TauCeti.TorusBound.exists_torusBound_lp_iff`, `TauCeti.LatticeBound.exists_latticeBound_lp_iff`:
  if a nonzero `X` has a torus (lattice) bound at conjugate exponents `(p, q)` with `p < ∞` and `ι`
  is countably infinite, then `ℓʳ(ι; X)` has one if and only if `p ≤ r ≤ q`.
* `TauCeti.exists_torusBound_lp_complex_iff`, `TauCeti.exists_latticeBound_lp_complex_iff`: for
  `1 ≤ p ≤ 2` with conjugate exponent `q`, the scalar space `ℓʳ(ι)` has a torus (lattice) bound at
  `(p, q)` if and only if `p ≤ r ≤ q`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Section 2.4, on Fourier type.
* J. Peetre, *Sur la transformation de Fourier des fonctions à valeurs vectorielles*, Rend. Sem.
  Mat. Univ. Padova 42 (1969).
-/

public section

noncomputable section

open MeasureTheory Filter Set Finset
open scoped ENNReal NNReal FourierTransform Function

namespace TauCeti

variable {V X ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] {A : ℝ≥0}

/-- **Fourier bounds for `ℓʳ`-valued functions.** For `p ≤ r ≤ q < ∞` and a countable index type
`ι`, a Fourier bound for `X` at `(p, q)` is a Fourier bound for `ℓʳ(ι; X)`. -/
theorem FourierBound.lp [Countable ι] (hpr : p ≤ r) (hrq : r ≤ q) (hq : q ≠ ∞)
    (h : FourierBound X V p q A) : FourierBound (_root_.lp (fun _ : ι ↦ X) r) V p q A := by
  let _ : MeasurableSpace ι := ⊤
  have : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  have hr : r ≠ ∞ := (hrq.trans_lt hq.lt_top).ne
  have hp : p ≠ ∞ := (hpr.trans_lt hr.lt_top).ne
  refine fourierBound_of_forall_eLpNorm_fourier_le hp fun f hf hfp ↦ ?_
  -- The coordinates `fᵢ x = f x i` of `f`, and of its Fourier integral.
  let ev (i : ι) : _root_.lp (fun _ : ι ↦ X) r →L[ℂ] X := lp.evalCLM ℂ (fun _ : ι ↦ X) r i
  have hfi (i : ι) : Integrable (fun x ↦ f x i) := by
    simpa only [ev, lp.evalCLM_apply] using (ev i).integrable_comp hf
  have hfpi (i : ι) : MemLp (fun x ↦ f x i) p := hfp.of_le (hfi i).aestronglyMeasurable <|
    .of_forall fun x ↦ lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' (f x) i
  have hFf (ξ : V) (i : ι) : 𝓕 f ξ i = 𝓕 (fun x ↦ f x i) ξ := by
    simpa only [ev, lp.evalCLM_apply] using ((ev i).fourier_comp hf ξ).symm
  -- Both mixed norms are taken of jointly strongly measurable functions of `(i, x)`.
  obtain ⟨g, hg, hfg⟩ := hfp.aestronglyMeasurable
  have hF : AEStronglyMeasurable (fun z : ι × V ↦ 𝓕 (fun x ↦ f x z.1) z.2)
      ((Measure.count : Measure ι).prod volume) :=
    (stronglyMeasurable_uncurry_of_countable fun i ↦
      ((hfi i).continuous_fourier).stronglyMeasurable).aestronglyMeasurable
  have hG : AEStronglyMeasurable (fun z : V × ι ↦ f z.1 z.2)
      (volume.prod (Measure.count : Measure ι)) := by
    refine ⟨fun z ↦ g z.1 z.2, ?_, ?_⟩
    · refine (stronglyMeasurable_uncurry_of_countable (u := fun i x ↦ g x i) fun i ↦
        ?_).comp_measurable measurable_swap
      simpa only [ev, lp.evalCLM_apply] using (ev i).continuous.comp_stronglyMeasurable hg
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hfg] with z hz
      exact congrArg (fun y : _root_.lp (fun _ : ι ↦ X) r ↦ y z.2) hz
  calc eLpNorm (𝓕 f) q volume
      = eLpNorm (fun ξ ↦ eLpNorm (fun i ↦ 𝓕 (fun x ↦ f x i) ξ) r Measure.count) q volume := by
        rw [← eLpNorm_eNorm _ hf.continuous_fourier.aestronglyMeasurable]
        congr 1
        ext ξ
        rw [← lp.eLpNorm_count]
        exact congrArg (eLpNorm · r Measure.count) (funext (hFf ξ))
    _ ≤ eLpNorm (fun i ↦ eLpNorm (fun ξ ↦ 𝓕 (fun x ↦ f x i) ξ) q volume) r Measure.count :=
        eLpNorm_eLpNorm_swap_le hF hrq
    _ ≤ eLpNorm (fun i ↦ (A : ℝ≥0∞) * eLpNorm (fun x ↦ f x i) p volume) r Measure.count :=
        eLpNorm_mono_eNorm .of_discrete fun i ↦ by
          simpa only [eNorm_eq_self] using h.eLpNorm_fourier_le (hfi i) (hfpi i)
    _ = A * eLpNorm (fun i ↦ eLpNorm (fun x ↦ f x i) p volume) r Measure.count :=
        eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le Fact.out)
    _ ≤ A * eLpNorm (fun x ↦ eLpNorm (fun i ↦ f x i) r Measure.count) p volume := by
        gcongr
        exact eLpNorm_eLpNorm_swap_le hG hpr
    _ = A * eLpNorm f p volume := by
        rw [← eLpNorm_eNorm f hfp.aestronglyMeasurable]
        congr 2
        ext x
        exact lp.eLpNorm_count (f x)

/-! ### Necessity of `p ≤ r ≤ q` -/

section Necessity

/-- If `a N ^ s ≤ K N ^ t` for every natural number `N`, where `0 < s`, `t < s`, `a ≠ 0` and
`K < ∞`, we have a contradiction. This passes to real numbers and applies
`Real.le_of_forall_natCast_rpow_le_mul_rpow`. -/
private theorem false_of_forall_mul_natCast_rpow_le {s t : ℝ} (hs : 0 < s) (hts : t < s)
    {a K : ℝ≥0∞} (ha : a ≠ 0) (hK : K ≠ ∞)
    (h : ∀ N : ℕ, a * (N : ℝ≥0∞) ^ s ≤ K * (N : ℝ≥0∞) ^ t) : False := by
  -- Replace `a` by the finite nonzero `min a 1`, and pass to real numbers.
  set b := (min a 1).toReal
  have hb : 0 < b := ENNReal.toReal_pos (by simpa using ha)
    ((min_le_right a 1).trans_lt ENNReal.one_lt_top).ne
  refine hts.not_ge (Real.le_of_forall_natCast_rpow_le_mul_rpow (C := K.toReal / b) fun N ↦ ?_)
  rcases N.eq_zero_or_pos with rfl | hN
  · rw [Nat.cast_zero, Real.zero_rpow hs.ne']
    exact mul_nonneg (div_nonneg ENNReal.toReal_nonneg hb.le) (Real.rpow_nonneg le_rfl t)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNt : (N : ℝ≥0∞) ^ t ≠ ∞ :=
    ENNReal.rpow_ne_top_of_ne_zero (by exact_mod_cast hN0.ne') (ENNReal.natCast_ne_top N)
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hK hNt)
    ((mul_le_mul_left (min_le_left a 1) _).trans (h N))
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hb]
  linarith

/-- The Fourier transform of `𝟙_{B(0, 1)}` does not vanish at the origin, where it is
`|B(0, 1)|`. -/
private theorem fourier_indicator_ball_apply_zero_ne_zero :
    𝓕 ((Metric.ball (0 : V) 1).indicator fun _ ↦ (1 : ℂ)) 0 ≠ 0 := by
  rw [Real.fourier_apply_zero, integral_indicator measurableSet_ball, setIntegral_const,
    smul_ne_zero_iff_left one_ne_zero, measureReal_def]
  exact (ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne).ne'

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- For a unit vector `w`, the balls of radius `R` centred at the points `3 n R w`, `n ∈ ℕ`, are
pairwise disjoint. -/
private theorem pairwise_disjoint_ball_smul {w : V} (hw : ‖w‖ = 1) {R : ℝ} (hR : 0 < R) :
    Pairwise (Disjoint on fun n : ℕ ↦ Metric.ball ((3 * n * R : ℝ) • w) R) := by
  intro m n hmn
  have h1 : (1 : ℝ) ≤ |(m : ℝ) - n| := by
    have := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hmn : (m : ℤ) ≠ n))
    exact_mod_cast this
  refine Metric.ball_disjoint_ball ?_
  rw [dist_eq_norm, ← sub_smul, norm_smul, hw, mul_one, Real.norm_eq_abs,
    show 3 * (m : ℝ) * R - 3 * n * R = 3 * R * (m - n) by ring, abs_mul,
    abs_of_pos (by positivity)]
  nlinarith

/-- The indicator of a ball with a constant value is integrable. -/
private theorem integrable_indicator_ball {E : Type*} [NormedAddCommGroup E] (c : V) (R : ℝ)
    (v : E) : Integrable ((Metric.ball c R).indicator fun _ ↦ v) :=
  (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball

/-- Scaling by `N ^ s` for `0 ≤ s` multiplies the `Lᵖ` norm by `N ^ s`. -/
private theorem eLpNorm_natCast_rpow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) {s : ℝ} (hs : 0 ≤ s) (φ : V → E) (p : ℝ≥0∞) :
    eLpNorm (((N : ℝ) ^ s) • φ) p volume = (N : ℝ≥0∞) ^ s * eLpNorm φ p volume := by
  rw [eLpNorm_const_smul, Real.eNorm_rpow_of_nonneg (Nat.cast_nonneg N) hs, Real.eNorm_natCast]

/-- The `L^q` norm of the Fourier transform of `𝟙_{B(0, 1)}` is not zero. -/
private theorem eLpNorm_fourier_indicator_ball_ne_zero :
    eLpNorm (𝓕 ((Metric.ball (0 : V) 1).indicator fun _ ↦ (1 : ℂ))) q volume ≠ 0 := by
  have hc : Continuous (𝓕 ((Metric.ball (0 : V) 1).indicator fun _ ↦ (1 : ℂ))) :=
    (integrable_indicator_ball 0 1 (1 : ℂ)).continuous_fourier
  rw [Ne, eLpNorm_eq_zero_iff (zero_lt_one.trans_le Fact.out).ne']
  exact fun h ↦ fourier_indicator_ball_apply_zero_ne_zero
    (congrFun ((hc.ae_eq_iff_eq volume continuous_zero).1 h) 0)

/-! #### Finite sums of single-coordinate functions -/

section SumSingle

variable [DecidableEq ι]

variable (r) in
/-- The `ℓʳ(ι; X)`-valued function whose coordinate `i` is `z i` for `i ∈ S` and zero otherwise. -/
private def sumSingle (S : Finset ι) (z : ι → V → X) (x : V) : _root_.lp (fun _ : ι ↦ X) r :=
  ∑ i ∈ S, lp.single r i (z i x)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [NormedSpace ℂ X] [CompleteSpace X] [Fact (1 ≤ r)] in
private theorem sumSingle_apply (S : Finset ι) (z : ι → V → X) (x : V) (j : ι) :
    sumSingle r S z x j = if j ∈ S then z j x else 0 := by
  simp only [sumSingle, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single]
  exact Finset.sum_pi_single j (fun i ↦ z i x) S

omit [CompleteSpace X] in
private theorem integrable_sumSingle (S : Finset ι) {z : ι → V → X}
    (hz : ∀ i, Integrable (z i)) : Integrable (sumSingle r S z) :=
  integrable_finsetSum S fun i _ ↦ by
    simpa only [lp.singleContinuousLinearMap_apply] using
      (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ X) r i).integrable_comp (hz i)

/-- The Fourier transform of `sumSingle r S z` has the coordinates `𝓕 (z i)`, `i ∈ S`. -/
private theorem fourier_sumSingle_apply {S : Finset ι} {z : ι → V → X}
    (hz : ∀ i, Integrable (z i)) {j : ι} (hj : j ∈ S) (ξ : V) :
    𝓕 (sumSingle r S z) ξ j = 𝓕 (z j) ξ := by
  have := (lp.evalCLM ℂ (fun _ : ι ↦ X) r j).fourier_comp (integrable_sumSingle S hz) ξ
  simp only [lp.evalCLM_apply, sumSingle_apply, hj, ↓reduceIte] at this
  exact this.symm

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [NormedSpace ℂ X] [CompleteSpace X] in
/-- If its coordinates have norm at most `a`, then `‖sumSingle r S z x‖ ≤ |S| ^ (1 / r) a`. -/
private theorem norm_sumSingle_le {S : Finset ι} {z : ι → V → X} {x : V} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i ∈ S, ‖z i x‖ ≤ a) : ‖sumSingle r S z x‖ ≤ (#S : ℝ) ^ r.toReal⁻¹ * a := by
  rcases eq_or_ne r ∞ with rfl | hr
  · rw [ENNReal.toReal_top, inv_zero, Real.rpow_zero, one_mul]
    refine lp.norm_le_of_forall_le ha fun j ↦ ?_
    rw [sumSingle_apply]
    split_ifs with hj
    · exact h j hj
    · simpa using ha
  have hr' : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hr
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hr', Real.mul_rpow (by positivity) ha,
    Real.rpow_inv_rpow (Nat.cast_nonneg _) hr'.ne', sumSingle, lp.norm_sum_single hr']
  calc ∑ i ∈ S, ‖z i x‖ ^ r.toReal ≤ ∑ _ ∈ S, a ^ r.toReal :=
        Finset.sum_le_sum fun i hi ↦ Real.rpow_le_rpow (norm_nonneg _) (h i hi) hr'.le
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- For finite `r`, if the Fourier transforms of its coordinates have norm at least `a` at `ξ`,
then `|S| ^ (1 / r) a ≤ ‖𝓕 (sumSingle r S z) ξ‖`. -/
private theorem card_rpow_mul_le_norm_fourier_sumSingle (hr : r ≠ ∞) {S : Finset ι}
    {z : ι → V → X} (hz : ∀ i, Integrable (z i)) {ξ : V} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i ∈ S, a ≤ ‖𝓕 (z i) ξ‖) : (#S : ℝ) ^ r.toReal⁻¹ * a ≤ ‖𝓕 (sumSingle r S z) ξ‖ := by
  have hr' : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hr
  rw [← Real.rpow_le_rpow_iff (by positivity) (norm_nonneg _) hr', Real.mul_rpow (by positivity) ha,
    Real.rpow_inv_rpow (Nat.cast_nonneg _) hr'.ne']
  calc (#S : ℝ) * a ^ r.toReal = ∑ _ ∈ S, a ^ r.toReal := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, ‖𝓕 (sumSingle r S z) ξ i‖ ^ r.toReal :=
        Finset.sum_le_sum fun i hi ↦ Real.rpow_le_rpow ha
          ((h i hi).trans_eq (by rw [fourier_sumSingle_apply hz hi])) hr'.le
    _ ≤ _ := lp.sum_rpow_le_norm_rpow hr' _ S

end SumSingle

/-! #### Disjoint translates -/

section Translates

/-- `N` coordinates carrying the indicators of the disjoint unit balls centred at `3 n w`, with
value `v`. Here `g` enumerates the coordinates used. -/
private def translateTest (g : ℕ ↪ ι) (w : V) (v : X) (i : ι) : V → X :=
  (Metric.ball ((3 * Function.invFun g i : ℝ) • w) 1).indicator fun _ ↦ v

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedSpace ℂ X]
  [CompleteSpace X] in
/-- The coordinate `g n` carries the indicator of the ball centred at `3 n w`. -/
private theorem translateTest_apply (g : ℕ ↪ ι) (w : V) (v : X) (n : ℕ) :
    translateTest g w v (g n) = (Metric.ball ((3 * n : ℝ) • w) 1).indicator fun _ ↦ v := by
  rw [translateTest, Function.leftInverse_invFun g.injective n]

/-- `‖𝓕 (translateTest g w v i) ξ‖ = ‖𝓕 𝟙_{B(0, 1)} ξ‖` for a unit vector `v`. -/
private theorem norm_fourier_translateTest (g : ℕ ↪ ι) (w : V) {v : X} (hv : ‖v‖ = 1) (i : ι)
    (ξ : V) : ‖𝓕 (translateTest g w v i) ξ‖ =
      ‖𝓕 ((Metric.ball (0 : V) 1).indicator fun _ ↦ (1 : ℂ)) ξ‖ := by
  classical
  have : translateTest g w v i = fun x ↦
      (Metric.ball (0 : V) 1).indicator (fun _ ↦ (1 : ℂ))
        (x - (3 * Function.invFun g i : ℝ) • w) • v := by
    funext x
    simp only [translateTest, Set.indicator_apply, Metric.mem_ball, dist_eq_norm, sub_zero,
      ite_smul, one_smul, zero_smul]
  rw [this, fourier_smul_const, fourier_comp_sub_const, norm_smul, Circle.norm_smul, hv, mul_one]

omit [CompleteSpace X] [Fact (1 ≤ p)] in
/-- The translates have disjoint supports, so `‖sumSingle‖ ≤ 1` on their union and vanishes
elsewhere: `‖·‖_p ≤ (N |B(0, 1)|) ^ (1 / p)`. -/
private theorem eLpNorm_sumSingle_translateTest_le [DecidableEq ι] (g : ℕ ↪ ι) {w : V}
    (hw : ‖w‖ = 1) {v : X} (hv : ‖v‖ = 1) (N : ℕ) :
    eLpNorm (sumSingle r ((Finset.range N).map g) (translateTest g w v)) p volume ≤
      (N : ℝ≥0∞) ^ p.toReal⁻¹ * volume (Metric.ball (0 : V) 1) ^ p.toReal⁻¹ := by
  set U := ⋃ n ∈ Finset.range N, Metric.ball ((3 * n : ℝ) • w) 1
  have hz (i : ι) : Integrable (translateTest g w v i) := integrable_indicator_ball _ _ v
  have hd : Pairwise (Disjoint on fun n : ℕ ↦ Metric.ball ((3 * n : ℝ) • w) 1) := by
    simpa only [mul_one] using pairwise_disjoint_ball_smul hw one_pos
  have hnorm (x : V) : ‖sumSingle r ((Finset.range N).map g) (translateTest g w v) x‖ ≤
      U.indicator (fun _ ↦ (1 : ℝ)) x := by
    by_cases hx : x ∈ U
    · obtain ⟨n, hn, hxn⟩ : ∃ n ∈ Finset.range N, x ∈ Metric.ball ((3 * n : ℝ) • w) 1 := by
        simpa [U] using hx
      -- Only the coordinate `g n` is nonzero at `x`.
      have hF : sumSingle r ((Finset.range N).map g) (translateTest g w v) x =
          sumSingle r {g n} (translateTest g w v) x := by
        refine (Finset.sum_subset (Finset.singleton_subset_iff.2 (Finset.mem_map_of_mem g hn))
          fun i hi hin ↦ ?_).symm
        obtain ⟨m, -, rfl⟩ := Finset.mem_map.1 hi
        have hmn : n ≠ m := fun e ↦ hin (by simp [e])
        rw [translateTest_apply, Set.indicator_of_notMem (Set.disjoint_left.1 (hd hmn) hxn),
          lp.single_zero]
      rw [hF, Set.indicator_of_mem hx]
      simpa using norm_sumSingle_le (r := r) (S := {g n}) zero_le_one fun i hi ↦ by
        rw [Finset.mem_singleton.1 hi, translateTest_apply, Set.indicator_of_mem hxn, hv]
    · rw [Set.indicator_of_notMem hx]
      refine (norm_sumSingle_le le_rfl fun i hi ↦ ?_).trans_eq (mul_zero _)
      obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hi
      have hxm : x ∉ Metric.ball ((3 * m : ℝ) • w) 1 := fun h ↦ hx <| by
        simp only [U, Set.mem_iUnion]
        exact ⟨m, hm, h⟩
      rw [translateTest_apply, Set.indicator_of_notMem hxm, norm_zero]
  have hU : MeasurableSet U := Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_ball
  calc _ ≤ eLpNorm (U.indicator fun _ ↦ (1 : ℝ)) p volume :=
        eLpNorm_mono_real (integrable_sumSingle _ hz).aestronglyMeasurable hnorm
    _ ≤ ‖(1 : ℝ)‖ₑ * volume U ^ (1 / p.toReal) :=
        eLpNorm_indicator_const_le _ _ hU.nullMeasurableSet
    _ ≤ ((N : ℝ≥0∞) * volume (Metric.ball (0 : V) 1)) ^ p.toReal⁻¹ := by
        rw [eNorm_one, one_mul, one_div]
        gcongr
        calc _ ≤ ∑ n ∈ Finset.range N, volume (Metric.ball ((3 * n : ℝ) • w) 1) :=
              measure_biUnion_finset_le _ _
          _ = _ := by simp [Measure.addHaar_ball_center]
    _ = _ := ENNReal.mul_rpow_of_nonneg _ _ (by positivity)

omit [CompleteSpace X] [Fact (1 ≤ p)] in
private theorem memLp_sumSingle_translateTest [DecidableEq ι] (g : ℕ ↪ ι) {w : V}
    (hw : ‖w‖ = 1) {v : X} (hv : ‖v‖ = 1) (N : ℕ) :
    MemLp (sumSingle r ((Finset.range N).map g) (translateTest g w v)) p :=
  memLp_iff.2 <| (eLpNorm_sumSingle_translateTest_le g hw hv N).trans_lt <|
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.natCast_ne_top N))
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_ball_lt_top.ne)

end Translates

/-- **`ℓʳ` has no Fourier bound at `(p, q)` for `r < p`.** For a nonzero Banach space `X`, a nonzero
space `V` and an infinite index type `ι`, if `r < p`, then `ℓʳ(ι; X)` has no Fourier bound at
`(p, q)`. -/
theorem not_fourierBound_lp_of_lt [Nontrivial X] [Nontrivial V] [Infinite ι] (hrp : r < p) :
    ¬ FourierBound (_root_.lp (fun _ : ι ↦ X) r) V p q A := by
  classical
  intro h
  -- Test on `N` disjoint translates of `𝟙_{B(0, 1)}`, placed in `N` different coordinates: the
  -- `Lᵖ` norm grows like `N ^ (1 / p)`, while the `L^q` norm of the Fourier transform grows like
  -- `N ^ (1 / r)`.
  have hr0 : 0 < r.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hrp.ne_top
  obtain ⟨v, hv⟩ := exists_norm_eq X zero_le_one
  obtain ⟨w, hw⟩ := exists_norm_eq V zero_le_one
  let g : ℕ ↪ ι := Infinite.natEmbedding ι
  let φ : V → ℂ := (Metric.ball (0 : V) 1).indicator fun _ ↦ 1
  let F (N : ℕ) := sumSingle r ((Finset.range N).map g) (translateTest g w v)
  have hz (i : ι) : Integrable (translateTest g w v i) := integrable_indicator_ball _ _ v
  have hFp (N : ℕ) := eLpNorm_sumSingle_translateTest_le (r := r) (p := p) g hw hv N
  refine false_of_forall_mul_natCast_rpow_le (s := r.toReal⁻¹) (t := p.toReal⁻¹)
    (inv_pos.2 hr0) ?_
    (eLpNorm_fourier_indicator_ball_ne_zero (V := V) (q := q))
    (K := A * volume (Metric.ball (0 : V) 1) ^ p.toReal⁻¹) ?_ fun N ↦ ?_
  · exact ENNReal.toReal_inv_lt_toReal_inv (zero_lt_one.trans_le Fact.out).ne' hrp
  · exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne)
  have hFφ : Continuous (𝓕 φ) := (integrable_indicator_ball 0 1 (1 : ℂ)).continuous_fourier
  calc eLpNorm (𝓕 φ) q volume * (N : ℝ≥0∞) ^ r.toReal⁻¹
      = eLpNorm (((N : ℝ) ^ r.toReal⁻¹) • 𝓕 φ) q volume := by
        rw [eLpNorm_natCast_rpow_smul N (by positivity), mul_comm]
    -- On the Fourier side all `N` coordinates have the norm of `𝓕 φ`.
    _ ≤ eLpNorm (𝓕 (F N)) q volume :=
        eLpNorm_mono (hFφ.const_smul _).aestronglyMeasurable fun ξ ↦ by
          rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
          have := card_rpow_mul_le_norm_fourier_sumSingle (S := (Finset.range N).map g)
            hrp.ne_top hz (norm_nonneg _) fun i _ ↦ (norm_fourier_translateTest g w hv i ξ).ge
          rwa [Finset.card_map, Finset.card_range] at this
    _ ≤ A * eLpNorm (F N) p volume :=
        h.eLpNorm_fourier_le (integrable_sumSingle _ hz) (memLp_sumSingle_translateTest g hw hv N)
    _ ≤ A * ((N : ℝ≥0∞) ^ p.toReal⁻¹ * volume (Metric.ball (0 : V) 1) ^ p.toReal⁻¹) := by
        gcongr
        exact hFp N
    _ = _ := by ring

/-! #### Separated modulations -/

section Modulations

/-- `N` coordinates carrying `φ • v` modulated by the frequencies `3 n δ w`. Here `g` enumerates
the coordinates used. -/
private def modulationTest (g : ℕ ↪ ι) (δ : ℝ) (w : V) (φ : V → ℂ) (v : X) (i : ι) : V → X :=
  fun x ↦ 𝐞 (inner ℝ x ((3 * Function.invFun g i * δ : ℝ) • w)) • (φ x • v)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace X] in
/-- The coordinate `g n` carries `φ • v` modulated by the frequency `3 n δ w`. -/
private theorem modulationTest_apply (g : ℕ ↪ ι) (δ : ℝ) (w : V) (φ : V → ℂ) (v : X) (n : ℕ) :
    modulationTest g δ w φ v (g n) = fun x ↦ 𝐞 (inner ℝ x ((3 * n * δ : ℝ) • w)) • (φ x • v) := by
  unfold modulationTest
  rw [Function.leftInverse_invFun g.injective n]

omit [CompleteSpace X] in
private theorem integrable_modulationTest (g : ℕ ↪ ι) (δ : ℝ) (w : V) {φ : V → ℂ}
    (hφ : Integrable φ) (v : X) (i : ι) : Integrable (modulationTest g δ w φ v i) :=
  (hφ.smul_const v).fourierChar_smul (by fun_prop)

/-- If `‖𝓕 φ‖ > m` on `B(0, δ)`, then the Fourier transform of `N` coordinates modulated by
frequencies `3 n δ w` has `L^q` norm at least `m (N |B(0, δ)|) ^ (1 / q)`, since the balls
`B(3 n δ w, δ)` are disjoint. -/
private theorem le_eLpNorm_fourier_sumSingle_modulationTest [DecidableEq ι] (hq : q ≠ ∞)
    (g : ℕ ↪ ι) {δ : ℝ} (hδ : 0 < δ) {w : V} (hw : ‖w‖ = 1) {φ : V → ℂ} (hφ : Integrable φ)
    {v : X} (hv : ‖v‖ = 1) {m : ℝ} (hm : 0 < m)
    (hball : Metric.ball (0 : V) δ ⊆ {ξ | m < ‖𝓕 φ ξ‖}) (N : ℕ) :
    ‖m‖ₑ * volume (Metric.ball (0 : V) δ) ^ q.toReal⁻¹ * (N : ℝ≥0∞) ^ q.toReal⁻¹ ≤
      eLpNorm (𝓕 (sumSingle r ((Finset.range N).map g) (modulationTest g δ w φ v))) q volume := by
  set d : ℕ → V := fun n ↦ (3 * n * δ : ℝ) • w
  set U := ⋃ n ∈ Finset.range N, Metric.ball (d n) δ
  have hz := integrable_modulationTest g δ w hφ v
  -- On `B(d n, δ)` the coordinate `g n` of the Fourier transform has norm at least `m`.
  have hlow (ξ : V) : U.indicator (fun _ ↦ m) ξ ≤
      ‖𝓕 (sumSingle r ((Finset.range N).map g) (modulationTest g δ w φ v)) ξ‖ := by
    by_cases hξ : ξ ∈ U
    · obtain ⟨n, hn, hξn⟩ : ∃ n ∈ Finset.range N, ξ ∈ Metric.ball (d n) δ := by
        simpa [U] using hξ
      have hξ' : ξ - d n ∈ Metric.ball (0 : V) δ := by
        rwa [Metric.mem_ball, dist_eq_norm, sub_zero, ← dist_eq_norm]
      rw [Set.indicator_of_mem hξ]
      calc m ≤ ‖𝓕 φ (ξ - d n)‖ := (hball hξ').le
        _ = ‖𝓕 (sumSingle r ((Finset.range N).map g) (modulationTest g δ w φ v)) ξ (g n)‖ := by
          have hmod : modulationTest g δ w φ v (g n) =
              fun x ↦ 𝐞 (inner ℝ x (d n)) • (φ x • v) :=
            modulationTest_apply g δ w φ v n
          rw [fourier_sumSingle_apply hz (Finset.mem_map_of_mem g hn), hmod,
            fourier_fourierChar_smul, fourier_smul_const, norm_smul, hv, mul_one]
        _ ≤ _ := lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' _ _
    · rw [Set.indicator_of_notMem hξ]
      exact norm_nonneg _
  have hd : (Set.univ : Set ℕ).PairwiseDisjoint fun n ↦ Metric.ball (d n) δ :=
    fun _ _ _ _ hmn ↦ pairwise_disjoint_ball_smul hw hδ hmn
  have hU : MeasurableSet U := Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_ball
  calc _ = ‖m‖ₑ * volume U ^ (1 / q.toReal) := by
        rw [measure_biUnion_finset (hd.subset (Set.subset_univ _)) fun _ _ ↦ measurableSet_ball]
        simp only [Measure.addHaar_ball_center, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, one_div]
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        ring
    _ = eLpNorm (U.indicator fun _ ↦ m) q volume :=
        (eLpNorm_indicator_const hU.nullMeasurableSet (zero_lt_one.trans_le Fact.out).ne' hq).symm
    _ ≤ _ := eLpNorm_mono (aestronglyMeasurable_const.indicator hU) fun ξ ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hm.le) ξ)]
        exact hlow ξ

omit [CompleteSpace X] [Fact (1 ≤ p)] in
/-- All `N` coordinates of the modulated test function at `x` have the norm of `φ x`, so its `Lᵖ`
norm is at most `N ^ (1 / r) ‖φ‖_p`. -/
private theorem eLpNorm_sumSingle_modulationTest_le [DecidableEq ι] (g : ℕ ↪ ι) (δ : ℝ) (w : V)
    {φ : V → ℂ} (hφ : Integrable φ) {v : X} (hv : ‖v‖ = 1) (N : ℕ) :
    eLpNorm (sumSingle r ((Finset.range N).map g) (modulationTest g δ w φ v)) p volume ≤
      (N : ℝ≥0∞) ^ r.toReal⁻¹ * eLpNorm φ p volume := by
  have hz := integrable_modulationTest g δ w hφ v
  calc _ ≤ eLpNorm (((N : ℝ) ^ r.toReal⁻¹) • φ) p volume :=
        eLpNorm_mono (integrable_sumSingle _ hz).aestronglyMeasurable fun x ↦ by
          rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
          have := norm_sumSingle_le (r := r) (S := (Finset.range N).map g)
            (z := modulationTest g δ w φ v) (norm_nonneg (φ x)) fun i _ ↦ by
              unfold modulationTest
              rw [Circle.norm_smul, norm_smul, hv, mul_one]
          rwa [Finset.card_map, Finset.card_range] at this
    _ = _ := eLpNorm_natCast_rpow_smul N (by positivity) φ p

omit [CompleteSpace X] [Fact (1 ≤ p)] in
private theorem memLp_sumSingle_modulationTest [DecidableEq ι] (g : ℕ ↪ ι) (δ : ℝ) (w : V)
    {φ : V → ℂ} (hφ : Integrable φ) (hφp : MemLp φ p) {v : X} (hv : ‖v‖ = 1) (N : ℕ) :
    MemLp (sumSingle r ((Finset.range N).map g) (modulationTest g δ w φ v)) p :=
  memLp_iff.2 <| (eLpNorm_sumSingle_modulationTest_le g δ w hφ hv N).trans_lt <|
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.natCast_ne_top N))
      (memLp_iff.1 hφp)

end Modulations

/-- **`ℓʳ` has no Fourier bound at `(p, q)` for `q < r`.** For a nonzero Banach space `X`, a nonzero
space `V` and an infinite index type `ι`, if `q < r`, then `ℓʳ(ι; X)` has no Fourier bound at
`(p, q)`. -/
theorem not_fourierBound_lp_of_gt [Nontrivial X] [Nontrivial V] [Infinite ι] (hqr : q < r) :
    ¬ FourierBound (_root_.lp (fun _ : ι ↦ X) r) V p q A := by
  classical
  intro h
  -- Test on `𝟙_{B(0, 1)}` modulated by `N` well-separated frequencies, placed in `N` different
  -- coordinates: the `Lᵖ` norm grows like `N ^ (1 / r)`, while the `L^q` norm of the Fourier
  -- transform grows like `N ^ (1 / q)`.
  have hq0 : 0 < q.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hqr.ne_top
  obtain ⟨v, hv⟩ := exists_norm_eq X zero_le_one
  obtain ⟨w, hw⟩ := exists_norm_eq V zero_le_one
  let g : ℕ ↪ ι := Infinite.natEmbedding ι
  -- The Fourier transform of `φ = 𝟙_{B(0, 1)}` has norm greater than `m > 0` on a ball `B(0, δ)`.
  let φ : V → ℂ := (Metric.ball (0 : V) 1).indicator fun _ ↦ 1
  have hφ : Integrable φ := integrable_indicator_ball 0 1 1
  have hφ0 : 0 < ‖𝓕 φ 0‖ := norm_pos_iff.2 fourier_indicator_ball_apply_zero_ne_zero
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, Metric.ball (0 : V) δ ⊆ {ξ | ‖𝓕 φ 0‖ / 2 < ‖𝓕 φ ξ‖} :=
    Metric.isOpen_iff.1 (isOpen_lt continuous_const hφ.continuous_fourier.norm) 0
      (half_lt_self hφ0)
  let F (N : ℕ) := sumSingle r ((Finset.range N).map g) (modulationTest g δ w φ v)
  have hz := integrable_modulationTest g δ w hφ v
  have hφp : MemLp φ p :=
    memLp_indicator_const p measurableSet_ball.nullMeasurableSet (1 : ℂ)
      (Or.inr measure_ball_lt_top.ne)
  have hFp (N : ℕ) := eLpNorm_sumSingle_modulationTest_le (r := r) (p := p) g δ w hφ hv N
  refine false_of_forall_mul_natCast_rpow_le (s := q.toReal⁻¹) (t := r.toReal⁻¹)
    (inv_pos.2 hq0) ?_
    (a := ‖‖𝓕 φ 0‖ / 2‖ₑ * volume (Metric.ball (0 : V) δ) ^ q.toReal⁻¹) ?_
    (K := A * eLpNorm φ p volume) (ENNReal.mul_ne_top ENNReal.coe_ne_top (memLp_iff.1 hφp).ne)
    fun N ↦ ?_
  · exact ENNReal.toReal_inv_lt_toReal_inv (zero_lt_one.trans_le Fact.out).ne' hqr
  · exact mul_ne_zero (by simpa using hφ0.ne')
      (ENNReal.rpow_pos (Metric.measure_ball_pos volume 0 hδ) measure_ball_lt_top.ne).ne'
  calc _ ≤ eLpNorm (𝓕 (F N)) q volume :=
        le_eLpNorm_fourier_sumSingle_modulationTest hqr.ne_top g hδ hw hφ hv (half_pos hφ0)
          hball N
    _ ≤ A * eLpNorm (F N) p volume :=
        h.eLpNorm_fourier_le (integrable_sumSingle _ hz)
          (memLp_sumSingle_modulationTest g δ w hφ hφp hv N)
    _ ≤ A * ((N : ℝ≥0∞) ^ r.toReal⁻¹ * eLpNorm φ p volume) := by
        gcongr
        exact hFp N
    _ = _ := by ring

end Necessity

/-! ### Fourier type of `ℓʳ` -/

/-- **Fourier type of `ℓʳ(ι; X)`.** Let `X` be a nonzero Banach space with a Fourier bound at the
conjugate exponents `(p, q)` on a nonzero space `V`, and `ι` countably infinite. Then `ℓʳ(ι; X)`
has a Fourier bound at `(p, q)` if and only if `p ≤ r ≤ q`. -/
theorem FourierBound.exists_fourierBound_lp_iff [Nontrivial X] [Nontrivial V] [Countable ι]
    [Infinite ι] (hpq : p⁻¹ + q⁻¹ = 1) (h : FourierBound X V p q A) :
    (∃ B, FourierBound (_root_.lp (fun _ : ι ↦ X) r) V p q B) ↔ p ≤ r ∧ r ≤ q := by
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨not_lt.1 fun hrp ↦ not_fourierBound_lp_of_lt hrp hB,
    not_lt.1 fun hqr ↦ not_fourierBound_lp_of_gt hqr hB⟩, fun ⟨hpr, hrq⟩ ↦ ?_⟩
  rcases eq_or_ne q ∞ with rfl | hq
  · -- At `q = ∞` the exponent `p` is `1`, where every Banach space has the Fourier bound `1`.
    obtain rfl : p = 1 := by simpa using hpq
    exact ⟨1, fourierBound_one_top⟩
  · exact ⟨A, h.lp hpr hrq hq⟩

/-- **Fourier type of scalar `ℓʳ`.** For `1 ≤ p ≤ 2` with conjugate exponent `q`, a nonzero
space `V` and a countably infinite `ι`, the space `ℓʳ(ι)` has a Fourier bound at `(p, q)` on `V`
if and only if `p ≤ r ≤ q`. -/
theorem exists_fourierBound_lp_complex_iff [Nontrivial V] [Countable ι] [Infinite ι]
    (hp₂ : p ≤ 2) (hpq : p⁻¹ + q⁻¹ = 1) :
    (∃ B, FourierBound (_root_.lp (fun _ : ι ↦ ℂ) r) V p q B) ↔ p ≤ r ∧ r ≤ q :=
  (fourierBound_complex hp₂ hpq).exists_fourierBound_lp_iff hpq

/-! ### Torus and lattice bounds of `ℓʳ` -/

section Torus

variable {d : Type*} [Fintype d] [Nonempty d]

-- For conjugate exponents, `1 ≤ p` and `1 ≤ q` follow from `p.HolderConjugate q`.
omit [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **Torus bounds of `ℓʳ(ι; X)`.** Let `X` be a nonzero Banach space with a torus bound at the
conjugate exponents `(p, q)`, `p < ∞`, on a torus `𝕋ᵈ` of positive dimension, and `ι` countably
infinite. Then `ℓʳ(ι; X)` has a torus bound at `(p, q)` if and only if `p ≤ r ≤ q`. -/
theorem TorusBound.exists_torusBound_lp_iff [Nontrivial X] [Countable ι] [Infinite ι]
    [p.HolderConjugate q] (hp : p ≠ ∞) (h : TorusBound X d p q A) :
    (∃ B, TorusBound (_root_.lp (fun _ : ι ↦ X) r) d p q B) ↔ p ≤ r ∧ r ≤ q := by
  rcases (ENNReal.HolderConjugate.one_le p q).eq_or_lt with rfl | hp1
  · -- At `p = 1` the exponent `q` is `∞`, where every space has the torus bound `1`.
    obtain rfl : q = ∞ := by
      by_contra hq
      exact (ENNReal.HolderConjugate.ne_top_iff_ne_one q 1).1 hq rfl
    exact iff_of_true ⟨1, torusBound_one_top⟩ ⟨Fact.out, le_top⟩
  · have : Fact (1 ≤ p) := ⟨hp1.le⟩
    have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
    rw [← exists_fourierBound_iff_exists_torusBound hp1 hp]
    exact (h.fourierBound hp).exists_fourierBound_lp_iff
      (ENNReal.HolderConjugate.inv_add_inv_eq_one p q)

/-- **Lattice bounds of `ℓʳ(ι; X)`.** Let `X` be a nonzero Banach space with a lattice bound at the
conjugate exponents `(p, q)`, `p < ∞`, on a lattice `ℤᵈ` of positive rank, and `ι` countably
infinite. Then `ℓʳ(ι; X)` has a lattice bound at `(p, q)` if and only if `p ≤ r ≤ q`. -/
theorem LatticeBound.exists_latticeBound_lp_iff [Nontrivial X] [Countable ι] [Infinite ι]
    [p.HolderConjugate q] (hp : p ≠ ∞) (h : LatticeBound X d p q A) :
    (∃ B, LatticeBound (_root_.lp (fun _ : ι ↦ X) r) d p q B) ↔ p ≤ r ∧ r ≤ q := by
  rcases (ENNReal.HolderConjugate.one_le p q).eq_or_lt with rfl | hp1
  · -- At `p = 1` the exponent `q` is `∞`, where every space has the lattice bound `1`.
    obtain rfl : q = ∞ := by
      by_contra hq
      exact (ENNReal.HolderConjugate.ne_top_iff_ne_one q 1).1 hq rfl
    exact iff_of_true ⟨1, latticeBound_one_top⟩ ⟨Fact.out, le_top⟩
  · have : Fact (1 ≤ p) := ⟨hp1.le⟩
    have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
    rw [← exists_fourierBound_iff_exists_latticeBound hp1 hp]
    exact (h.fourierBound hp).exists_fourierBound_lp_iff
      (ENNReal.HolderConjugate.inv_add_inv_eq_one p q)

/-- **Torus bounds of scalar `ℓʳ`.** For `1 ≤ p ≤ 2` with conjugate exponent `q`, a torus `𝕋ᵈ` of
positive dimension and a countably infinite `ι`, the space `ℓʳ(ι)` has a torus bound at `(p, q)`
if and only if `p ≤ r ≤ q`. -/
theorem exists_torusBound_lp_complex_iff [Countable ι] [Infinite ι] [p.HolderConjugate q]
    (hp₂ : p ≤ 2) :
    (∃ B, TorusBound (_root_.lp (fun _ : ι ↦ ℂ) r) d p q B) ↔ p ≤ r ∧ r ≤ q :=
  (torusBound_complex hp₂).exists_torusBound_lp_iff (hp₂.trans_lt ENNReal.ofNat_lt_top).ne

/-- **Lattice bounds of scalar `ℓʳ`.** For `1 ≤ p ≤ 2` with conjugate exponent `q`, a lattice
`ℤᵈ` of positive rank and a countably infinite `ι`, the space `ℓʳ(ι)` has a lattice bound at
`(p, q)` if and only if `p ≤ r ≤ q`. -/
theorem exists_latticeBound_lp_complex_iff [Countable ι] [Infinite ι] [p.HolderConjugate q]
    (hp₂ : p ≤ 2) :
    (∃ B, LatticeBound (_root_.lp (fun _ : ι ↦ ℂ) r) d p q B) ↔ p ≤ r ∧ r ≤ q :=
  (latticeBound_complex hp₂).exists_latticeBound_lp_iff (hp₂.trans_lt ENNReal.ofNat_lt_top).ne

end Torus

end TauCeti
