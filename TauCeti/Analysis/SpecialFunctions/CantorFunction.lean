/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Real.OfDigits
public import TauCeti.MeasureTheory.Measure.Lebesgue.CantorSet
public import TauCeti.MeasureTheory.Measure.Stieltjes.Basic
public import TauCeti.Topology.Instances.CantorSet.Gap

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.Calculus.Monotone.Series
import TauCeti.Topology.Instances.CantorSet

/-!
# The Cantor–Lebesgue function

The Cantor–Lebesgue function (the "devil's staircase") `C : ℝ → ℝ` is the standard example of a
continuous monotone function of bounded variation whose derivative vanishes almost everywhere
but which is not constant. It is built from the ternary Cantor set by the dyadic-value
construction: the point `0.(2s₀)(2s₁)(2s₂)…` (in base `3`) of the Cantor set, for a Boolean
sequence `s`, is sent to the dyadic number `0.s₀s₁s₂…` (in base `2`), and the value at an
arbitrary `x` is the supremum of these values over the points of the Cantor set lying to the
left of `x`. In particular `C` is `0` on `(-∞, 0]` and `1` on `[1, ∞)`.

We prove that `C` is monotone and continuous, takes the values `C 0 = 0` and `C 1 = 1`, maps
the Cantor set onto `[0, 1]`, is locally constant off the Cantor set and hence has derivative
`0` almost everywhere, has total variation `1`, and is not absolutely continuous on `[0, 1]`.
Its Lebesgue–Stieltjes measure `dC` is an atomless probability measure concentrated on the
Lebesgue-null Cantor set, hence mutually singular with Lebesgue measure.

The Cantor function is self-similar, `C (x / 3) = C x / 2` and `C ((2 + x) / 3) = (1 + C x) / 2` on
the unit interval. It follows that `C` collapses exactly the closed middle thirds: two distinct
points of `[0, 1]` have the same image if and only if they lie in the closure of one of the
intervals removed in the construction of the Cantor set.

Since `C` is positive on `(0, ∞)`, the series `∑ₙ 2⁻ⁿ C (x - qₙ)` over a dense sequence `qₙ` is
strictly increasing. It is continuous, and its derivative is `0` almost everywhere by Fubini's
theorem on termwise differentiation: a continuous strictly increasing singular function.

## Main definitions

* `TauCeti.cantorFunction`: the Cantor–Lebesgue function.
* `TauCeti.cantorStieltjesFunction`: `cantorFunction` as a Stieltjes function, whose measure
  is the Cantor measure `dC`.
* `TauCeti.cantorReparam`: the increasing homeomorphism `t ↦ (t + C t) / 2` of `ℝ`.
* `TauCeti.cantorTranslateSum`: the series `∑ₙ 2⁻ⁿ C (x - qₙ)` of translates of the Cantor
  function.

## Main results

* `TauCeti.cantorFunction_cantorSetEquivNatToBool_symm`: the dyadic-value description of
  `cantorFunction` on the Cantor set.
* `TauCeti.continuous_cantorFunction`, `TauCeti.monotone_cantorFunction`.
* `TauCeti.cantorFunction_pos_iff`: `cantorFunction x` is positive exactly for `x > 0`.
* `TauCeti.image_cantorFunction_cantorSet`, `TauCeti.image_cantorFunction_unitInterval`:
  `cantorFunction` maps both the Cantor set and `[0, 1]` onto `[0, 1]`.
* `TauCeti.cantorFunction_div_three`, `TauCeti.cantorFunction_two_add_div_three`: self-similarity.
* `TauCeti.cantorFunction_eq_iff`: the pairs of points at which `cantorFunction` agrees.
* `TauCeti.cantorFunction_lt_one_iff`: `cantorFunction x` is less than `1` exactly for `x < 1`.
* `TauCeti.monotone_restrict_cantorFunction`, `TauCeti.isQuotientMap_restrict_cantorFunction`: on
  the unit interval, `cantorFunction` is a monotone quotient map onto the unit interval.
* `TauCeti.restrict_cantorFunction_eq_iff`: on the unit interval, `cantorFunction` identifies two
  distinct points exactly when they lie in one closed middle third.
* `TauCeti.ae_hasDerivAt_cantorFunction`: the derivative of `cantorFunction` is `0` almost
  everywhere.
* `TauCeti.eVariationOn_cantorFunction`: the total variation of `cantorFunction` is `1`.
* `TauCeti.ae_hasDerivAt_cantorReparam` and `TauCeti.integral_deriv_cantorReparam`: the
  derivative of `cantorReparam` is `1/2` almost everywhere, so `∫₀¹ cantorReparam' = 1/2`.
* `TauCeti.not_absolutelyContinuousOnInterval_cantorFunction`, and likewise
  `TauCeti.not_absolutelyContinuousOnInterval_cantorReparam`: an increasing homeomorphism of
  `[0, 1]` need not be absolutely continuous.
* `TauCeti.mutuallySingular_cantorStieltjesFunction_measure_volume`: `dC ⟂ volume`.
* `TauCeti.strictMono_cantorTranslateSum`, `TauCeti.continuous_cantorTranslateSum`,
  `TauCeti.ae_hasDerivAt_cantorTranslateSum`: `cantorTranslateSum` is strictly increasing and
  continuous, with derivative `0` almost everywhere.
* `TauCeti.exists_strictMono_ae_hasDerivAt_zero`: a continuous strictly increasing function whose
  derivative is `0` almost everywhere exists.

## References

* O. Dovgoshey, O. Martio, V. Ryazanov, M. Vuorinen, *The Cantor function*,
  Expo. Math. 24 (2006), 1–37.
* G. Leoni, *A First Course in Sobolev Spaces*, Theorem 1.37, p. 25, and E. Hewitt,
  K. Stromberg, *Real and Abstract Analysis*, (18.8), p. 278, for strictly increasing singular
  functions.
-/

public section

open Real Set MeasureTheory Filter Topology

namespace TauCeti

/-- The point `0.(2s₀)(2s₁)(2s₂)…` (in base `3`) of the Cantor set coded by `s`. -/
private noncomputable def ternary (s : ℕ → Bool) : ℝ := (cantorSetEquivNatToBool.symm s : ℝ)

/-- The dyadic number `0.s₀s₁s₂…` (in base `2`) coded by `s`. -/
private noncomputable def dyadic (s : ℕ → Bool) : ℝ := ofDigits fun i ↦ cond (s i) (1 : Fin 2) 0

/-- The *Cantor–Lebesgue function*. The value at `x` is the supremum of the dyadic numbers
`0.s₀s₁s₂…` (in base `2`) over the Boolean sequences `s` whose Cantor point
`0.(2s₀)(2s₁)(2s₂)…` (in base `3`) is at most `x`; the supremum of the empty set is `0`, so the
function vanishes on `(-∞, 0)`. -/
noncomputable def cantorFunction (x : ℝ) : ℝ :=
  sSup (dyadic '' {s | ternary s ≤ x})

/-- The defining formula of the Cantor function, stated without its private helpers. -/
theorem cantorFunction_eq_sSup (x : ℝ) :
    cantorFunction x = sSup ((fun s ↦ ofDigits fun i ↦ cond (s i) (1 : Fin 2) 0) ''
      {s | (cantorSetEquivNatToBool.symm s : ℝ) ≤ x}) := (rfl)

private lemma ternary_eq (s : ℕ → Bool) :
    ternary s = ofDigits fun i ↦ cond (s i) (2 : Fin 3) 0 :=
  coe_cantorSetEquivNatToBool_symm s

private lemma range_ternary : range ternary = cantorSet := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨cantorSetEquivNatToBool ⟨x, hx⟩, ?_⟩⟩
  · rintro ⟨s, rfl⟩
    exact (cantorSetEquivNatToBool.symm s).property
  · simp [ternary]

private lemma bddAbove_image_dyadic (S : Set (ℕ → Bool)) : BddAbove (dyadic '' S) :=
  ⟨1, forall_mem_image.2 fun _ _ ↦ ofDigits_le_one _⟩

/-- Comparing Cantor points compares their dyadic values. Ternary codes with digits `0` and `2`
are ordered strictly lexicographically, and binary codes weakly so. -/
private lemma dyadic_le_dyadic_of_ternary_le {s t : ℕ → Bool} (h : ternary s ≤ ternary t) :
    dyadic s ≤ dyadic t := by
  by_cases hst : s = t
  · rw [hst]
  obtain ⟨n, hn, hmin⟩ : ∃ n, s n ≠ t n ∧ ∀ i < n, s i = t i :=
    ⟨Nat.find (Function.ne_iff.mp hst), Nat.find_spec (Function.ne_iff.mp hst),
      fun i hi ↦ not_not.mp (Nat.find_min (Function.ne_iff.mp hst) hi)⟩
  cases hs : s n <;> cases ht : t n <;> simp only [hs, ht, ne_eq, not_true_eq_false] at hn
  · exact ofDigits_le_ofDigits_of_lt (n := n) (fun i hi ↦ by simp [hmin i hi]) (by simp [hs, ht])
  · refine absurd h (not_le.mpr ?_)
    rw [ternary_eq, ternary_eq]
    exact ofDigits_lt_ofDigits_of_add_one_lt (n := n) (fun i hi ↦ by simp [hmin i hi])
      (by simp [hs, ht])

/-- On the Cantor point coded by `s`, the Cantor function takes the dyadic value coded by `s`. -/
private lemma cantorFunction_ternary (s : ℕ → Bool) : cantorFunction (ternary s) = dyadic s :=
  le_antisymm
    (csSup_le ⟨_, mem_image_of_mem _ (le_refl (ternary s))⟩
      (forall_mem_image.2 fun _ ht ↦ dyadic_le_dyadic_of_ternary_le ht))
    (le_csSup (bddAbove_image_dyadic _) (mem_image_of_mem _ (le_refl (ternary s))))

/-- The *dyadic-value description* of the Cantor function: it sends the point
`0.(2s₀)(2s₁)(2s₂)…` (in base `3`) of the Cantor set to `0.s₀s₁s₂…` (in base `2`). -/
theorem cantorFunction_cantorSetEquivNatToBool_symm (s : ℕ → Bool) :
    cantorFunction (cantorSetEquivNatToBool.symm s) =
      ofDigits fun i ↦ cond (s i) (1 : Fin 2) 0 :=
  cantorFunction_ternary s

/-- On the Cantor set, the Cantor function reads the code `cantorSetEquivNatToBool` of a point
(its ternary digits halved) in base `2`. -/
theorem cantorFunction_of_mem_cantorSet {x : ℝ} (hx : x ∈ cantorSet) :
    cantorFunction x = ofDigits fun i ↦ cond (cantorSetEquivNatToBool ⟨x, hx⟩ i) (1 : Fin 2) 0 := by
  rw [← cantorFunction_cantorSetEquivNatToBool_symm, Equiv.symm_apply_apply]

/-- The Cantor function is nonnegative. -/
theorem cantorFunction_nonneg (x : ℝ) : 0 ≤ cantorFunction x :=
  Real.sSup_nonneg (forall_mem_image.2 fun _ _ ↦ ofDigits_nonneg _)

/-- The Cantor function is at most `1`. -/
theorem cantorFunction_le_one (x : ℝ) : cantorFunction x ≤ 1 :=
  Real.sSup_le (forall_mem_image.2 fun _ _ ↦ ofDigits_le_one _) zero_le_one

/-- The Cantor function is monotone. -/
theorem monotone_cantorFunction : Monotone cantorFunction := fun _ y hxy ↦
  Real.sSup_le (forall_mem_image.2 fun _ hs ↦
    le_csSup (bddAbove_image_dyadic _) (mem_image_of_mem _ (le_trans hs hxy)))
    (cantorFunction_nonneg y)

/-- The Cantor function vanishes at `0`. -/
theorem cantorFunction_zero : cantorFunction 0 = 0 := by
  have h := cantorFunction_ternary fun _ ↦ false
  -- The constant digits `cond false 2 0` and `cond false 1 0` are `0` by definition.
  rwa [ternary_eq, show (fun _ ↦ cond false (2 : Fin 3) 0) = fun _ ↦ 0 from rfl,
    ofDigits_const_zero, dyadic, show (fun _ ↦ cond false (1 : Fin 2) 0) = fun _ ↦ 0 from rfl,
    ofDigits_const_zero] at h

/-- The Cantor function equals `1` at `1`. -/
theorem cantorFunction_one : cantorFunction 1 = 1 := by
  have h := cantorFunction_ternary fun _ ↦ true
  -- `ofDigits_const_last_eq_one` is stated for the constant digit `Fin.last`.
  rwa [ternary_eq, show (fun _ ↦ cond true (2 : Fin 3) 0) = fun _ ↦ Fin.last 2 from rfl,
    ofDigits_const_last_eq_one, dyadic,
    show (fun _ ↦ cond true (1 : Fin 2) 0) = fun _ ↦ Fin.last 1 from rfl,
    ofDigits_const_last_eq_one] at h

/-- The Cantor function vanishes on `(-∞, 0]`. -/
@[simp]
theorem cantorFunction_of_nonpos {x : ℝ} (hx : x ≤ 0) : cantorFunction x = 0 :=
  le_antisymm (cantorFunction_zero ▸ monotone_cantorFunction hx) (cantorFunction_nonneg x)

/-- The Cantor function equals `1` on `[1, ∞)`. -/
@[simp]
theorem cantorFunction_of_one_le {x : ℝ} (hx : 1 ≤ x) : cantorFunction x = 1 :=
  le_antisymm (cantorFunction_le_one x) (cantorFunction_one ▸ monotone_cantorFunction hx)

/-- The Cantor function is positive exactly on `(0, ∞)`. -/
@[simp]
theorem cantorFunction_pos_iff {x : ℝ} : 0 < cantorFunction x ↔ 0 < x := by
  refine ⟨fun h ↦ not_le.1 fun hx ↦ h.ne' (cantorFunction_of_nonpos hx), fun hx ↦ ?_⟩
  -- Compare with the Cantor point `2 / 3 ^ (n + 1) ≤ x`, whose only nonzero digit is the `n`-th.
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx (by norm_num : ((3 : ℕ) : ℝ)⁻¹ < 1)
  let s : ℕ → Bool := fun i ↦ decide (i = n)
  have hs : ternary s ≤ x := by
    have h := abs_ofDigits_sub_ofDigits_le (n := n) (x := fun i ↦ cond (s i) (2 : Fin 3) 0)
      (y := fun _ ↦ 0) fun i hi ↦ by simp [s, hi.ne]
    rw [ofDigits_const_zero, sub_zero, ← inv_pow] at h
    rw [ternary_eq]
    exact (le_abs_self _).trans (h.trans hn.le)
  have hpos : 0 < dyadic s :=
    (Finset.sum_pos' (fun _ _ ↦ ofDigitsTerm_nonneg) ⟨n, Finset.self_mem_range_succ n, by
      simp [ofDigitsTerm, s]⟩).trans_le (sum_ofDigitsTerm_le_ofDigits _ (n + 1))
  exact hpos.trans_le ((cantorFunction_ternary s).symm.trans_le (monotone_cantorFunction hs))

private lemma range_cantorFunction_subset : range cantorFunction ⊆ Icc 0 1 :=
  range_subset_iff.2 fun x ↦ mem_Icc.2 ⟨cantorFunction_nonneg x, cantorFunction_le_one x⟩

/-- The Cantor function maps the Cantor set onto `[0, 1]`. -/
theorem image_cantorFunction_cantorSet : cantorFunction '' cantorSet = Icc 0 1 := by
  refine ((image_subset_range _ _).trans range_cantorFunction_subset).antisymm fun y hy ↦ ?_
  obtain ⟨a, -, rfl⟩ := ofDigits_SurjOn (b := 2) one_lt_two hy
  refine ⟨ternary fun i ↦ decide (a i = 1), range_ternary ▸ mem_range_self _, ?_⟩
  rw [cantorFunction_ternary, dyadic]
  congr 1
  funext i
  generalize a i = d
  fin_cases d <;> rfl

/-- The range of the Cantor function is `[0, 1]`. -/
theorem range_cantorFunction : range cantorFunction = Icc 0 1 :=
  range_cantorFunction_subset.antisymm
    (image_cantorFunction_cantorSet ▸ image_subset_range _ _)

/-- The Cantor function maps `[0, 1]` onto `[0, 1]`. -/
theorem image_cantorFunction_unitInterval : cantorFunction '' Icc 0 1 = Icc 0 1 :=
  ((image_subset_range _ _).trans range_cantorFunction_subset).antisymm <|
    image_cantorFunction_cantorSet.symm.le.trans (image_mono cantorSet_subset_unitInterval)

/-- The Cantor function is continuous, being monotone with an interval as its range. -/
@[fun_prop]
theorem continuous_cantorFunction : Continuous cantorFunction := by
  let g : ℝ → Icc (0 : ℝ) 1 := fun x ↦ ⟨cantorFunction x, cantorFunction_nonneg x,
    cantorFunction_le_one x⟩
  have hg : Monotone g := fun _ _ hxy ↦ monotone_cantorFunction hxy
  have hsurj : Function.Surjective g := fun y ↦ by
    obtain ⟨x, hx⟩ : (y : ℝ) ∈ range cantorFunction := by
      rw [range_cantorFunction]
      exact y.property
    exact ⟨x, Subtype.ext hx⟩
  exact continuous_subtypeVal.comp (hg.continuous_of_surjective hsurj)

/-- The Cantor function is measurable. -/
@[fun_prop]
theorem measurable_cantorFunction : Measurable cantorFunction :=
  continuous_cantorFunction.measurable

/-- The Cantor function is locally constant off the Cantor set. -/
theorem cantorFunction_eventuallyEq_of_notMem {x : ℝ} (hx : x ∉ cantorSet) :
    cantorFunction =ᶠ[𝓝 x] fun _ ↦ cantorFunction x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isClosed_cantorSet.isOpen_compl x hx
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  have hset : {s | ternary s ≤ y} = {s | ternary s ≤ x} := by
    ext s
    have hs : ternary s ∉ Metric.ball x ε := fun h ↦ hball h (range_ternary ▸ mem_range_self s)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy hs
    simp only [mem_ofPred_eq]
    constructor <;> intro h <;> by_contra h' <;> exact hs ⟨by linarith, by linarith⟩
  simp only [cantorFunction, hset]

/-- Off the Cantor set, the Cantor function has derivative `0`. -/
theorem hasDerivAt_cantorFunction_of_notMem {x : ℝ} (hx : x ∉ cantorSet) :
    HasDerivAt cantorFunction 0 x :=
  (hasDerivAt_const x _).congr_of_eventuallyEq (cantorFunction_eventuallyEq_of_notMem hx)

/-- The Cantor function has derivative `0` at almost every point. -/
theorem ae_hasDerivAt_cantorFunction : ∀ᵐ x, HasDerivAt cantorFunction 0 x :=
  (measure_eq_zero_iff_ae_notMem.mp volume_cantorSet).mono
    fun _ ↦ hasDerivAt_cantorFunction_of_notMem

/-- The Cantor function has variation `1` on `[0, 1]`. -/
theorem eVariationOn_cantorFunction_Icc : eVariationOn cantorFunction (Icc 0 1) = 1 := by
  simpa using (monotone_cantorFunction.monotoneOn univ).eVariationOn_eq (mem_univ 0) (mem_univ 1)

/-- The Cantor function has total variation `1` on the real line. -/
theorem eVariationOn_cantorFunction : eVariationOn cantorFunction univ = 1 := by
  refine le_antisymm ?_ (eVariationOn_cantorFunction_Icc ▸ eVariationOn.mono _ (subset_univ _))
  rw [eVariationOn.eq_biSup_inter_Icc]
  refine iSup₂_le fun p _ ↦ ?_
  rw [(monotone_cantorFunction.monotoneOn univ).eVariationOn_eq (mem_univ _) (mem_univ _)]
  refine ENNReal.ofReal_le_one.mpr ?_
  linarith [cantorFunction_le_one p.2, cantorFunction_nonneg p.1]

/-- The constantly extended Cantor function has bounded classical variation on the whole
line, despite not being integrable there. -/
theorem boundedVariationOn_cantorFunction : BoundedVariationOn cantorFunction univ := by
  rw [BoundedVariationOn, eVariationOn_cantorFunction]
  exact ENNReal.one_ne_top

/-- The Cantor function is not absolutely continuous on `[0, 1]`: its derivative vanishes almost
everywhere, so it would be constant by the fundamental theorem of calculus. -/
theorem not_absolutelyContinuousOnInterval_cantorFunction :
    ¬ AbsolutelyContinuousOnInterval cantorFunction 0 1 := fun h ↦ by
  have hftc := h.integral_deriv_eq_sub
  rw [intervalIntegral.integral_zero_ae (ae_hasDerivAt_cantorFunction.mono
    fun _ hx _ ↦ hx.deriv), cantorFunction_one, cantorFunction_zero] at hftc
  norm_num at hftc

/-- The increasing homeomorphism `t ↦ (t + C t) / 2` of `ℝ`, where `C` is the Cantor function.
It fixes `0` and `1`, so it restricts to an increasing homeomorphism of `[0, 1]`, and it is not
absolutely continuous there (`TauCeti.not_absolutelyContinuousOnInterval_cantorReparam`). Being
an order isomorphism of `ℝ`, it is a homeomorphism (`OrderIso.toHomeomorph`). -/
noncomputable def cantorReparam : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun t ↦ (t + cantorFunction t) / 2)
    (fun _ _ hst ↦ by
      have := monotone_cantorFunction hst.le
      dsimp only
      linarith)
    (Continuous.surjective (by fun_prop [continuous_cantorFunction])
      (tendsto_atTop_mono (fun t ↦ by simp only [id]; linarith [cantorFunction_nonneg t])
        (tendsto_id.atTop_div_const two_pos))
      (tendsto_atBot_mono (fun t ↦ by simp only [id]; linarith [cantorFunction_le_one t])
        ((tendsto_atBot_add_const_right _ 1 tendsto_id).atBot_div_const two_pos)))

/-- Evaluation of `cantorReparam`. -/
theorem cantorReparam_apply (t : ℝ) : cantorReparam t = (t + cantorFunction t) / 2 := (rfl)

/-- `cantorReparam` fixes `0`. -/
@[simp]
theorem cantorReparam_zero : cantorReparam 0 = 0 := by
  simp [cantorReparam_apply]

/-- `cantorReparam` fixes `1`. -/
@[simp]
theorem cantorReparam_one : cantorReparam 1 = 1 := by
  simp [cantorReparam_apply]

/-- Off the Cantor set, `cantorReparam` has derivative `1/2`. -/
theorem hasDerivAt_cantorReparam_of_notMem {t : ℝ} (ht : t ∉ cantorSet) :
    HasDerivAt cantorReparam (1 / 2) t := by
  convert ((hasDerivAt_id t).add (hasDerivAt_cantorFunction_of_notMem ht)).div_const 2 using 1
  · exact funext cantorReparam_apply
  · norm_num

/-- `cantorReparam` has derivative `1/2` at almost every point. -/
theorem ae_hasDerivAt_cantorReparam : ∀ᵐ t, HasDerivAt cantorReparam (1 / 2) t :=
  (measure_eq_zero_iff_ae_notMem.mp volume_cantorSet).mono
    fun _ ↦ hasDerivAt_cantorReparam_of_notMem

/-- `∫₀¹ cantorReparam' = 1/2`, while `cantorReparam 1 - cantorReparam 0 = 1`: the fundamental
theorem of calculus fails, as `cantorReparam` is not absolutely continuous
(`TauCeti.not_absolutelyContinuousOnInterval_cantorReparam`). -/
theorem integral_deriv_cantorReparam : ∫ t in (0 : ℝ)..1, deriv cantorReparam t = 1 / 2 := by
  rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (1 / 2 : ℝ))
    (ae_hasDerivAt_cantorReparam.mono fun _ ht _ ↦ ht.deriv)]
  simp

/-- The increasing homeomorphism `cantorReparam` is not absolutely continuous on `[0, 1]`. -/
theorem not_absolutelyContinuousOnInterval_cantorReparam :
    ¬ AbsolutelyContinuousOnInterval cantorReparam 0 1 := fun h ↦
  -- Otherwise the Cantor function `2 * cantorReparam t - t` would be absolutely continuous.
  not_absolutelyContinuousOnInterval_cantorFunction <|
    ((h.const_mul 2).sub LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).congr
      fun t _ ↦ by simp only [Pi.sub_apply, cantorReparam_apply, id]; ring

/-- The Cantor function as a Stieltjes function; it is continuous, so no right-limit
modification as in `Monotone.stieltjesFunction` is needed. Its measure `dC` is the Cantor
measure. -/
noncomputable def cantorStieltjesFunction : StieltjesFunction ℝ where
  toFun := cantorFunction
  mono' := monotone_cantorFunction
  right_continuous' _ := continuous_cantorFunction.continuousWithinAt

/-- The underlying function of `cantorStieltjesFunction` is the Cantor function. -/
@[simp]
theorem coe_cantorStieltjesFunction : ⇑cantorStieltjesFunction = cantorFunction := (rfl)

/-- The Cantor measure is a probability measure. -/
instance : IsProbabilityMeasure cantorStieltjesFunction.measure :=
  cantorStieltjesFunction.isProbabilityMeasure
    (tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun _ hx ↦
      (cantorFunction_of_nonpos hx).symm))
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun _ hx ↦
      (cantorFunction_of_one_le hx).symm))

/-- The Cantor measure has no atoms, since the Cantor function is continuous. -/
instance : NullSingletonClass cantorStieltjesFunction.measure :=
  cantorStieltjesFunction.nullSingletonClass_measure_of_continuous continuous_cantorFunction

/-- The Cantor measure is concentrated on the Cantor set. -/
theorem cantorStieltjesFunction_measure_compl_cantorSet :
    cantorStieltjesFunction.measure cantorSetᶜ = 0 := by
  refine measure_null_of_locally_null _ fun x hx ↦ ?_
  obtain ⟨ε, hε, hconst⟩ := Metric.eventually_nhds_iff.mp
    (cantorFunction_eventuallyEq_of_notMem hx)
  have hmem : ∀ y, |y - x| ≤ ε / 2 → cantorFunction y = cantorFunction x := fun y hy ↦
    hconst (by rw [Real.dist_eq]; linarith)
  refine ⟨Ioc (x - ε / 2) (x + ε / 2), mem_nhdsWithin_of_mem_nhds
    (Ioc_mem_nhds (by linarith) (by linarith)), ?_⟩
  rw [StieltjesFunction.measure_Ioc, coe_cantorStieltjesFunction,
    hmem (x + ε / 2) (abs_le.mpr ⟨by linarith, by linarith⟩),
    hmem (x - ε / 2) (abs_le.mpr ⟨by linarith, by linarith⟩),
    sub_self, ENNReal.ofReal_zero]

/-- The Cantor measure and Lebesgue measure are mutually singular: the former is concentrated
on the Cantor set, which is Lebesgue-null. -/
theorem mutuallySingular_cantorStieltjesFunction_measure_volume :
    cantorStieltjesFunction.measure ⟂ₘ volume :=
  ⟨cantorSetᶜ, isClosed_cantorSet.isOpen_compl.measurableSet,
    cantorStieltjesFunction_measure_compl_cantorSet, by rw [compl_compl, volume_cantorSet]⟩

/-! ### Self-similarity and the fibres of the Cantor function -/

private lemma ternary_eq_head_add_tail (s : ℕ → Bool) :
    ternary s = (cond (s 0) 2 0 + ternary fun i ↦ s (i + 1)) / 3 := by
  rw [ternary_eq, ofDigits_eq_add_tail, ternary_eq]
  cases s 0 <;> simp <;> ring

private lemma dyadic_eq_head_add_tail (s : ℕ → Bool) :
    dyadic s = (cond (s 0) 1 0 + dyadic fun i ↦ s (i + 1)) / 2 := by
  rw [dyadic, ofDigits_eq_add_tail, dyadic]
  cases s 0 <;> simp <;> ring

private lemma dyadic_nonneg (s : ℕ → Bool) : 0 ≤ dyadic s := by
  rw [dyadic]
  exact ofDigits_nonneg _

private lemma dyadic_le_one (s : ℕ → Bool) : dyadic s ≤ 1 := by
  rw [dyadic]
  exact ofDigits_le_one _

private lemma dyadic_le_cantorFunction {s : ℕ → Bool} {x : ℝ} (h : ternary s ≤ x) :
    dyadic s ≤ cantorFunction x :=
  cantorFunction_ternary s ▸ monotone_cantorFunction h

/-- A nonnegative upper bound of the dyadic values of the Cantor points up to `x` bounds the Cantor
function at `x`. -/
private lemma cantorFunction_le {x c : ℝ} (hc : 0 ≤ c) (h : ∀ s, ternary s ≤ x → dyadic s ≤ c) :
    cantorFunction x ≤ c := by
  rw [cantorFunction]
  exact Real.sSup_le (forall_mem_image.2 h) hc

/-- Putting the digit `b` in front of a Cantor point `ternary s ≤ x` bounds the Cantor function from
below at the image of `x` in the corresponding outer third. -/
private lemma cons_dyadic_le_cantorFunction (b : Bool) {s : ℕ → Bool} {x : ℝ}
    (h : ternary s ≤ x) :
    (cond b 1 0 + dyadic s) / 2 ≤ cantorFunction ((cond b 2 0 + x) / 3) := by
  have h3 := ternary_eq_head_add_tail fun i ↦ i.casesOn b s
  have h2 := dyadic_eq_head_add_tail fun i ↦ i.casesOn b s
  simp only [Nat.rec_zero] at h3 h2
  exact h2.symm.trans_le (dyadic_le_cantorFunction (h3.trans_le (by gcongr)))

/-- **Self-similarity of the Cantor function on the left third**: for all `x ≤ 1`, the value at
`x / 3` is half the value at `x`. So the graph over `[0, 1/3]` is the graph over `[0, 1]`, shrunk by
`3` horizontally and by `2` vertically. -/
theorem cantorFunction_div_three {x : ℝ} (hx : x ≤ 1) :
    cantorFunction (x / 3) = cantorFunction x / 2 := by
  refine le_antisymm (cantorFunction_le (div_nonneg (cantorFunction_nonneg x) zero_le_two)
    fun s hs ↦ ?_) ?_
  · rw [ternary_eq_head_add_tail] at hs
    rw [dyadic_eq_head_add_tail]
    have h0 : 0 ≤ ternary fun i ↦ s (i + 1) := by
      rw [ternary_eq]
      exact ofDigits_nonneg _
    cases h : s 0 <;> simp only [h, Bool.cond_true, Bool.cond_false] at hs ⊢
    · linarith [dyadic_le_cantorFunction (s := fun i ↦ s (i + 1)) (x := x) (by linarith)]
    · linarith
  · suffices cantorFunction x ≤ 2 * cantorFunction (x / 3) by linarith
    refine cantorFunction_le (mul_nonneg zero_le_two (cantorFunction_nonneg _)) fun s hs ↦ ?_
    have := cons_dyadic_le_cantorFunction false hs
    simp only [Bool.cond_false, zero_add] at this
    linarith

/-- **Self-similarity of the Cantor function on the right third**: for all `0 ≤ x`, the value at
`(2 + x) / 3` is the mean of `1` and the value at `x`. So the graph over `[2/3, 1]` is the graph
over `[0, 1]`, shrunk by `3` horizontally and by `2` vertically and moved to end at `(1, 1)`. -/
theorem cantorFunction_two_add_div_three {x : ℝ} (hx : 0 ≤ x) :
    cantorFunction ((2 + x) / 3) = (1 + cantorFunction x) / 2 := by
  refine le_antisymm (cantorFunction_le (by linarith [cantorFunction_nonneg x])
    fun s hs ↦ ?_) ?_
  · rw [ternary_eq_head_add_tail] at hs
    rw [dyadic_eq_head_add_tail]
    cases h : s 0 <;> simp only [h, Bool.cond_true, Bool.cond_false] at hs ⊢
    · linarith [cantorFunction_nonneg x, dyadic_le_one fun i ↦ s (i + 1)]
    · linarith [dyadic_le_cantorFunction (s := fun i ↦ s (i + 1)) (x := x) (by linarith)]
  · have key (s : ℕ → Bool) (hs : ternary s ≤ x) :
        dyadic s ≤ 2 * cantorFunction ((2 + x) / 3) - 1 := by
      have := cons_dyadic_le_cantorFunction true hs
      simp only [Bool.cond_true] at this
      linarith
    obtain ⟨s, hs⟩ : (0 : ℝ) ∈ range ternary := range_ternary ▸ zero_mem_cantorSet
    linarith [cantorFunction_le ((dyadic_nonneg s).trans (key s (hs.trans_le hx))) key]

/-- `cantorFunction_div_three` in the coordinate `x` of the left third. -/
private lemma cantorFunction_of_le_one_third {x : ℝ} (hx : x ≤ 1 / 3) :
    cantorFunction x = cantorFunction (3 * x) / 2 := by
  rw [← cantorFunction_div_three (by linarith), mul_div_cancel_left₀ _ three_ne_zero]

/-- `cantorFunction_two_add_div_three` in the coordinate `x` of the right third. -/
private lemma cantorFunction_of_two_thirds_le {x : ℝ} (hx : 2 / 3 ≤ x) :
    cantorFunction x = (1 + cantorFunction (3 * x - 2)) / 2 := by
  rw [← cantorFunction_two_add_div_three (by linarith), add_sub_cancel,
    mul_div_cancel_left₀ _ three_ne_zero]

/-- The Cantor function is `1/2` on the closed middle third `[1/3, 2/3]`. -/
theorem cantorFunction_eq_one_div_two_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (1 / 3) (2 / 3)) :
    cantorFunction x = 1 / 2 := by
  have h1 := cantorFunction_div_three le_rfl
  have h2 := cantorFunction_two_add_div_three le_rfl
  rw [cantorFunction_one] at h1
  rw [cantorFunction_zero, add_zero, add_zero] at h2
  exact (monotone_cantorFunction.eq_of_ge_of_le (h1.trans h2.symm) hx.1 hx.2).trans h1

/-- The Cantor function is less than `1` exactly on `(-∞, 1)`. -/
@[simp]
theorem cantorFunction_lt_one_iff {x : ℝ} : cantorFunction x < 1 ↔ x < 1 := by
  refine ⟨fun h ↦ not_le.1 fun hx ↦ h.ne (cantorFunction_of_one_le hx), fun hx ↦ ?_⟩
  -- The map `x ↦ 3 * x - 2` of the right third onto `[0, 1]` triples the distance to `1`.
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hx) (by norm_num : (1 / 3 : ℝ) < 1)
  induction n generalizing x with
  | zero => simp [cantorFunction_of_nonpos (x := x) (by linarith [pow_zero (1 / 3 : ℝ)])]
  | succ n ih =>
    rcases le_total x (2 / 3) with h | h
    · have := monotone_cantorFunction h
      rw [cantorFunction_eq_one_div_two_of_mem_Icc (x := 2 / 3) (by norm_num)] at this
      linarith
    · have := ih (x := 3 * x - 2) (by linarith) (by rw [pow_succ] at hn; linarith)
      linarith [cantorFunction_of_two_thirds_le h]

/-- The Cantor function takes the same value at the two ends of each gap of the Cantor set. As a
`simp` rule it is applied before the endpoint is simplified, so it also applies to explicit
words. -/
@[simp↓]
theorem cantorFunction_cantorGapRight (w : List Bool) :
    cantorFunction (cantorGapRight w) = cantorFunction (cantorGapLeft w) := by
  induction w with
  | nil =>
    rw [cantorGapLeft_nil, cantorGapRight_nil,
      cantorFunction_eq_one_div_two_of_mem_Icc (by norm_num),
      cantorFunction_eq_one_div_two_of_mem_Icc (by norm_num)]
  | cons b w ih =>
    have hl := cantorGapLeft_pos w
    have hr := cantorGapRight_lt_one w
    have hlr := cantorGapLeft_lt_cantorGapRight w
    cases b
    · rw [cantorGapLeft_false_cons, cantorGapRight_false_cons,
        cantorFunction_div_three (hlr.trans hr).le, cantorFunction_div_three hr.le, ih]
    · rw [cantorGapLeft_true_cons, cantorGapRight_true_cons,
        cantorFunction_two_add_div_three hl.le,
        cantorFunction_two_add_div_three (hl.trans hlr).le, ih]

/-- Two points of the unit interval at distance at least `(1 / 3) ^ n` at which the Cantor function
agrees lie in the closure of one gap of the Cantor set. -/
private lemma exists_mem_Icc_cantorGap_of_cantorFunction_eq (n : ℕ) {s t : ℝ} (hs : 0 ≤ s)
    (ht : t ≤ 1) (hn : (1 / 3) ^ n ≤ t - s) (h : cantorFunction s = cantorFunction t) :
    ∃ w, s ∈ Icc (cantorGapLeft w) (cantorGapRight w) ∧
      t ∈ Icc (cantorGapLeft w) (cantorGapRight w) := by
  -- As long as both points lie in one outer third, that third is blown up to the unit interval,
  -- which triples their distance; `n` bounds the number of steps.
  induction n generalizing s t with
  | zero =>
    rw [pow_zero] at hn
    rw [cantorFunction_of_nonpos (by linarith), cantorFunction_of_one_le (by linarith)] at h
    exact absurd h zero_ne_one
  | succ n ih =>
    have hst : s < t := sub_pos.1 (lt_of_lt_of_le (by positivity) hn)
    rw [pow_succ] at hn
    rcases le_or_gt t (1 / 3) with ht3 | ht3
    · rw [cantorFunction_of_le_one_third (x := s) (by linarith),
        cantorFunction_of_le_one_third ht3] at h
      obtain ⟨w, hw⟩ := ih (s := 3 * s) (t := 3 * t) (by linarith) (by linarith) (by linarith)
        (by linarith)
      exact ⟨false :: w, hw.imp mem_Icc_cantorGap_false_cons.2 mem_Icc_cantorGap_false_cons.2⟩
    rcases le_or_gt (2 / 3) s with hs3 | hs3
    · rw [cantorFunction_of_two_thirds_le hs3,
        cantorFunction_of_two_thirds_le (x := t) (by linarith)] at h
      obtain ⟨w, hw⟩ := ih (s := 3 * s - 2) (t := 3 * t - 2) (by linarith) (by linarith)
        (by linarith) (by linarith)
      exact ⟨true :: w, hw.imp mem_Icc_cantorGap_true_cons.2 mem_Icc_cantorGap_true_cons.2⟩
    -- Otherwise `s < 2 / 3` and `1 / 3 < t`, and both points lie in the middle third.
    have hs1 : 1 / 3 ≤ s := by
      by_contra! hs'
      have h1 := cantorFunction_lt_one_iff.2 (by linarith : 3 * s < 1)
      have h2 := monotone_cantorFunction ht3.le
      rw [cantorFunction_eq_one_div_two_of_mem_Icc (x := 1 / 3) (by norm_num)] at h2
      linarith [cantorFunction_of_le_one_third hs'.le]
    have ht2 : t ≤ 2 / 3 := by
      by_contra! ht'
      have h1 := cantorFunction_pos_iff.2 (by linarith : 0 < 3 * t - 2)
      have h2 := monotone_cantorFunction hs3.le
      rw [cantorFunction_eq_one_div_two_of_mem_Icc (x := 2 / 3) (by norm_num)] at h2
      linarith [cantorFunction_of_two_thirds_le ht'.le]
    refine ⟨[], ?_⟩
    rw [cantorGapLeft_nil, cantorGapRight_nil]
    exact ⟨⟨hs1, hs3.le⟩, ht3.le, ht2⟩

/-- **The fibres of the Cantor function.** The Cantor function agrees at two points `s < t` of the
real line exactly when both lie in `(-∞, 0]`, both lie in `[1, ∞)`, or both lie in the closure of
one of the middle thirds removed in the construction of the Cantor set. -/
theorem cantorFunction_eq_iff {s t : ℝ} (hst : s < t) :
    cantorFunction s = cantorFunction t ↔
      t ≤ 0 ∨ 1 ≤ s ∨ ∃ w, cantorGapLeft w ≤ s ∧ t ≤ cantorGapRight w := by
  constructor
  · intro h
    refine or_iff_not_imp_left.2 fun ht0 ↦ or_iff_not_imp_left.2 fun hs1 ↦ ?_
    rw [not_le] at ht0 hs1
    have hs0 : 0 < s := cantorFunction_pos_iff.1 (h ▸ cantorFunction_pos_iff.2 ht0)
    have ht1 : t < 1 := cantorFunction_lt_one_iff.1 (h ▸ cantorFunction_lt_one_iff.2 hs1)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hst) (by norm_num : (1 / 3 : ℝ) < 1)
    obtain ⟨w, hs, ht⟩ := exists_mem_Icc_cantorGap_of_cantorFunction_eq n hs0.le ht1.le hn.le h
    exact ⟨w, hs.1, ht.2⟩
  · rintro (h | h | ⟨w, hs, ht⟩)
    · rw [cantorFunction_of_nonpos h, cantorFunction_of_nonpos (hst.le.trans h)]
    · rw [cantorFunction_of_one_le h, cantorFunction_of_one_le (h.trans hst.le)]
    · have hw := (cantorFunction_cantorGapRight w).symm
      rw [monotone_cantorFunction.eq_of_ge_of_le hw hs (hst.le.trans ht),
        monotone_cantorFunction.eq_of_ge_of_le hw (hs.trans hst.le) ht]

/-! ### The Cantor function collapses the middle thirds -/

/-- The Cantor function maps the unit interval to itself. -/
theorem mapsTo_cantorFunction_unitInterval : MapsTo cantorFunction unitInterval unitInterval :=
  fun x _ ↦ ⟨cantorFunction_nonneg x, cantorFunction_le_one x⟩

/-- The Cantor function restricts to a monotone map of the unit interval to itself. -/
theorem monotone_restrict_cantorFunction :
    Monotone mapsTo_cantorFunction_unitInterval.restrict := fun s t hst ↦ by
  rw [← Subtype.coe_le_coe, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply]
  exact monotone_cantorFunction (Subtype.coe_le_coe.2 hst)

/-- The restriction of the Cantor function to the unit interval fixes `0`. -/
@[simp]
theorem restrict_cantorFunction_zero :
    MapsTo.restrict _ _ _ mapsTo_cantorFunction_unitInterval 0 = 0 :=
  Subtype.ext <| by rw [MapsTo.val_restrict_apply, Icc.coe_zero, cantorFunction_zero]

/-- The restriction of the Cantor function to the unit interval fixes `1`. -/
@[simp]
theorem restrict_cantorFunction_one :
    MapsTo.restrict _ _ _ mapsTo_cantorFunction_unitInterval 1 = 1 :=
  Subtype.ext <| by rw [MapsTo.val_restrict_apply, Icc.coe_one, cantorFunction_one]

/-- The Cantor function restricts to a surjection of the unit interval onto itself. -/
theorem surjective_restrict_cantorFunction :
    Function.Surjective mapsTo_cantorFunction_unitInterval.restrict :=
  mapsTo_cantorFunction_unitInterval.restrict_surjective_iff.2
    image_cantorFunction_unitInterval.ge

/-- The Cantor function restricts to a quotient map of the unit interval onto itself. -/
theorem isQuotientMap_restrict_cantorFunction :
    IsQuotientMap mapsTo_cantorFunction_unitInterval.restrict :=
  .of_surjective_continuous surjective_restrict_cantorFunction
    (continuous_cantorFunction.restrict _)

/-- **The Cantor function collapses the closed middle thirds**: on the unit interval it identifies
two distinct points exactly when they lie in the closure of one of the middle thirds removed in the
construction of the Cantor set. With `TauCeti.monotone_restrict_cantorFunction` and
`TauCeti.surjective_restrict_cantorFunction`, this is what
`Monotone.existsUnique_homeomorph_comp_eq_of_collapsing` needs to compare the Cantor function with
any other monotone surjection that identifies the same pairs. -/
theorem restrict_cantorFunction_eq_iff {s t : unitInterval} (hst : s < t) :
    MapsTo.restrict _ _ _ mapsTo_cantorFunction_unitInterval s =
        MapsTo.restrict _ _ _ mapsTo_cantorFunction_unitInterval t ↔
      ∃ w, cantorGapLeft w ≤ s ∧ t ≤ cantorGapRight w := by
  have hst' : (s : ℝ) < t := Subtype.coe_lt_coe.2 hst
  rw [Subtype.ext_iff, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply,
    cantorFunction_eq_iff hst', or_iff_right (s.property.1.trans_lt hst').not_ge,
    or_iff_right (hst'.trans_le t.property.2).not_ge]

/-! ### A strictly increasing singular function -/

/-- The series `∑ₙ 2⁻ⁿ C (x - qₙ)` of translates of the Cantor function `C`, where `qₙ` is the dense
sequence `TopologicalSpace.denseSeq ℝ`. It is a continuous strictly increasing function with
derivative `0` almost everywhere. -/
noncomputable def cantorTranslateSum (x : ℝ) : ℝ :=
  ∑' n : ℕ, (1 / 2) ^ n * cantorFunction (x - TopologicalSpace.denseSeq ℝ n)

/-- The defining series of `cantorTranslateSum`. -/
theorem cantorTranslateSum_def (x : ℝ) : cantorTranslateSum x =
    ∑' n : ℕ, (1 / 2) ^ n * cantorFunction (x - TopologicalSpace.denseSeq ℝ n) := (rfl)

/-- The terms of `cantorTranslateSum` are dominated by the geometric series. -/
private lemma norm_cantorTranslateSum_term_le (n : ℕ) (x : ℝ) :
    ‖(1 / 2 : ℝ) ^ n * cantorFunction (x - TopologicalSpace.denseSeq ℝ n)‖ ≤ (1 / 2) ^ n := by
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (cantorFunction_nonneg _))]
  exact mul_le_of_le_one_right (by positivity) (cantorFunction_le_one _)

/-- The series defining `cantorTranslateSum` converges at every point. -/
theorem summable_cantorTranslateSum (x : ℝ) :
    Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * cantorFunction (x - TopologicalSpace.denseSeq ℝ n) :=
  .of_norm_bounded summable_geometric_two fun n ↦ norm_cantorTranslateSum_term_le n x

private lemma monotone_cantorTranslateSum_term (n : ℕ) : Monotone fun x ↦
    (1 / 2 : ℝ) ^ n * cantorFunction (x - TopologicalSpace.denseSeq ℝ n) := fun _ _ hxy ↦
  mul_le_mul_of_nonneg_left (monotone_cantorFunction (sub_le_sub_right hxy _)) (by positivity)

/-- `cantorTranslateSum` is continuous. -/
@[fun_prop]
theorem continuous_cantorTranslateSum : Continuous cantorTranslateSum :=
  continuous_tsum (fun _ ↦ by fun_prop) summable_geometric_two norm_cantorTranslateSum_term_le

/-- `cantorTranslateSum` is strictly increasing. -/
theorem strictMono_cantorTranslateSum : StrictMono cantorTranslateSum := fun x y hxy ↦ by
  -- For `x < qₙ < y` the `n`-th term is `0` at `x` and positive at `y`.
  obtain ⟨n, hxn, hny⟩ := (TopologicalSpace.denseRange_denseSeq ℝ).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.2 hxy)
  refine (summable_cantorTranslateSum x).tsum_lt_tsum (i := n)
    (fun m ↦ monotone_cantorTranslateSum_term m hxy.le) ?_ (summable_cantorTranslateSum y)
  rw [cantorFunction_of_nonpos (sub_nonpos.2 hxn.le), mul_zero]
  exact mul_pos (by positivity) (cantorFunction_pos_iff.2 (sub_pos.2 hny))

/-- `cantorTranslateSum` has derivative `0` at almost every point. -/
theorem ae_hasDerivAt_cantorTranslateSum : ∀ᵐ x, HasDerivAt cantorTranslateSum 0 x := by
  have h (n : ℕ) : ∀ᵐ x, HasDerivAt
      (fun x ↦ (1 / 2 : ℝ) ^ n * cantorFunction (x - TopologicalSpace.denseSeq ℝ n)) 0 x := by
    filter_upwards [(measurePreserving_sub_right volume
      (TopologicalSpace.denseSeq ℝ n)).quasiMeasurePreserving.ae ae_hasDerivAt_cantorFunction]
      with x hx
    simpa using (hx.comp_sub_const x _).const_mul ((1 / 2 : ℝ) ^ n)
  filter_upwards [ae_hasDerivAt_tsum_of_monotone monotone_cantorTranslateSum_term
    summable_cantorTranslateSum, ae_all_iff.2 h] with x hx h0
  simpa only [(h0 _).deriv, tsum_zero, ← cantorTranslateSum_def] using hx.2

/-- **A strictly increasing singular function.** There is a continuous strictly increasing function
`ℝ → ℝ` with derivative `0` almost everywhere, for instance `cantorTranslateSum`. -/
theorem exists_strictMono_ae_hasDerivAt_zero :
    ∃ f : ℝ → ℝ, StrictMono f ∧ Continuous f ∧ ∀ᵐ x, HasDerivAt f 0 x :=
  ⟨cantorTranslateSum, strictMono_cantorTranslateSum, continuous_cantorTranslateSum,
    ae_hasDerivAt_cantorTranslateSum⟩

end TauCeti
