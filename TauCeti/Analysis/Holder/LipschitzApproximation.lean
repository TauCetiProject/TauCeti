/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Normed
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Holder.Inclusion
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Topology.MetricSpace.Lipschitz.Envelope

/-!
# Approximation of bounded functions by Lipschitz functions

For `θ ≤ 1`, a complex-valued bounded `θ`-Hölder function `f` is approximated at every scale
`0 < ε ≤ 1` by a bounded Lipschitz function at uniform distance at most `2 ‖f‖ ε^θ`, whose
Lipschitz norm is at most `2 ‖f‖ ε^(θ - 1)`, the norms being supremum-plus-Hölder norms
(`TauCeti.HolderSpace.exists_norm_sub_le_and_norm_le`). Balancing the two bounds turns an estimate
for Lipschitz functions into one for Hölder functions.

On a metric space with a finite Borel measure, the bounded `θ`-Hölder functions are dense in `Lᵖ`
for `θ ≤ 1` and `1 ≤ p < ∞` (`TauCeti.HolderSpace.denseRange_toLp`): a bounded continuous function
is the pointwise limit of the bounded sequence of its `n`-Lipschitz lower envelopes.

## Main results

* `TauCeti.HolderSpace.exists_norm_sub_le_and_norm_le`: Lipschitz approximation of Hölder
  functions.
* `TauCeti.HolderSpace.denseRange_toLp`: density of Hölder functions in `Lᵖ`.
-/

public section

open Filter MeasureTheory Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace TauCeti.HolderSpace

variable {X : Type*} [MetricSpace X] {θ : ℝ≥0}

/-- Two real `L`-Lipschitz functions with values in `[-M, M]` are the real and imaginary parts of a
bounded Lipschitz function. -/
private theorem exists_lipschitz_re_im {g₁ g₂ : X → ℝ} {L : ℝ≥0} {M : ℝ}
    (h₁ : LipschitzWith L g₁) (h₂ : LipschitzWith L g₂) (hM₁ : ∀ x, |g₁ x| ≤ M)
    (hM₂ : ∀ x, |g₂ x| ≤ M) (hM : 0 ≤ M) :
    ∃ g : HolderSpace 1 X ℂ, (∀ x, g x = g₁ x + g₂ x * Complex.I) ∧ (∀ x, ‖g x‖ ≤ 2 * M) ∧
      ‖g‖ ≤ 2 * M + 2 * L := by
  have hlip : LipschitzWith (2 * L) fun x ↦ (g₁ x + g₂ x * Complex.I : ℂ) := by
    refine .of_dist_le_mul fun x y ↦ ?_
    have h₁' := h₁.dist_le_mul x y
    have h₂' := h₂.dist_le_mul x y
    rw [Real.dist_eq] at h₁' h₂'
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im]
    push_cast
    simp only [mul_zero, mul_one, add_zero, zero_add]
    linarith
  have hnorm (x : X) : ‖(g₁ x + g₂ x * Complex.I : ℂ)‖ ≤ 2 * M := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
    simp only [Real.norm_eq_abs]
    linarith [hM₁ x, hM₂ x]
  let φ : X →ᵇ ℂ := .ofNormedAddCommGroup _ hlip.continuous _ hnorm
  have hφ : (φ : X → ℂ) = fun x ↦ (g₁ x + g₂ x * Complex.I : ℂ) := rfl
  have hφ' : HolderWith (2 * L) 1 φ := holderWith_one.2 (hφ ▸ hlip)
  have happly (x : X) : ofBoundedContinuousFunction φ hφ'.memHolder x =
      g₁ x + g₂ x * Complex.I := by rw [ofBoundedContinuousFunction_apply, hφ]
  have hbound (x : X) : ‖ofBoundedContinuousFunction φ hφ'.memHolder x‖ ≤ 2 * M := by
    rw [happly]
    exact hnorm x
  refine ⟨ofBoundedContinuousFunction φ hφ'.memHolder, happly, hbound, ?_⟩
  refine (norm_le_of_norm_le_of_holderWith (K := 2 * L) (by positivity) hbound ?_).trans ?_
  · rwa [funext (ofBoundedContinuousFunction_apply φ hφ'.memHolder)]
  push_cast
  rfl

/-- **Lipschitz approximation of Hölder functions.** For `θ ≤ 1` and `0 < ε ≤ 1`, a bounded
`θ`-Hölder function `f` is within `2 ‖f‖ ε^θ` of a bounded Lipschitz function of norm at most
`2 ‖f‖ ε^(θ - 1)`. -/
theorem exists_norm_sub_le_and_norm_le (f : HolderSpace θ X ℂ) (hθ : θ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) :
    ∃ g : HolderSpace 1 X ℂ, (∀ x, ‖f x - g x‖ ≤ 2 * ‖f‖ * ε ^ (θ : ℝ)) ∧
      ‖g‖ ≤ 2 * ‖f‖ * ε ^ ((θ : ℝ) - 1) := by
  lift ε to ℝ≥0 using hε.le
  set M : ℝ := ‖f.toBoundedContinuousFunction‖
  set H : ℝ≥0 := nnHolderNorm θ (f : X → ℂ)
  have hM (x : X) : ‖f x‖ ≤ M := by
    simpa using f.toBoundedContinuousFunction.norm_coe_le_norm x
  have hfM : ‖f‖ = M + H := by rw [norm_def, coe_toBoundedContinuousFunction]
  have hre : HolderWith H θ fun x ↦ (f x).re := by
    simpa [Function.comp_def] using
      (show LipschitzWith 1 Complex.re from .mk_one fun z w ↦ by
        simpa [dist_eq_norm] using Complex.abs_re_le_norm (z - w)).comp_holderWith f.holderWith
  have him : HolderWith H θ fun x ↦ (f x).im := by
    simpa [Function.comp_def] using
      (show LipschitzWith 1 Complex.im from .mk_one fun z w ↦ by
        simpa [dist_eq_norm] using Complex.abs_im_le_norm (z - w)).comp_holderWith f.holderWith
  have hreM (x : X) := abs_le.1 ((Complex.abs_re_le_norm (f x)).trans (hM x))
  have himM (x : X) := abs_le.1 ((Complex.abs_im_le_norm (f x)).trans (hM x))
  obtain ⟨g₁, hg₁, hle₁, hge₁, hm₁⟩ := hre.exists_lipschitzWith_le hθ (by exact_mod_cast hε)
  obtain ⟨g₂, hg₂, hle₂, hge₂, hm₂⟩ := him.exists_lipschitzWith_le hθ (by exact_mod_cast hε)
  obtain ⟨g, hg, -, hgn⟩ := exists_lipschitz_re_im hg₁ hg₂
    (fun x ↦ abs_le.2 ⟨hm₁ _ (fun y ↦ (hreM y).1) x, (hle₁ x).trans (hreM x).2⟩)
    (fun x ↦ abs_le.2 ⟨hm₂ _ (fun y ↦ (himM y).1) x, (hle₂ x).trans (himM x).2⟩) (norm_nonneg _)
  refine ⟨g, fun x ↦ ?_, hgn.trans ?_⟩
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hpos : (0 : ℝ) ≤ M * (ε : ℝ) ^ (θ : ℝ) := by positivity
    simp only [hg, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
    rw [abs_of_nonneg (sub_nonneg.2 (hle₁ x)), abs_of_nonneg (sub_nonneg.2 (hle₂ x)), hfM]
    linarith [hge₁ x, hge₂ x]
  · have h1 : (1 : ℝ) ≤ (ε : ℝ) ^ ((θ : ℝ) - 1) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (sub_nonpos.2 (by exact_mod_cast hθ))
    have := mul_le_mul_of_nonneg_left h1 (norm_nonneg f.toBoundedContinuousFunction)
    rw [hfM]
    push_cast
    linarith

/-- A bounded continuous real function is the pointwise limit of its `n`-Lipschitz lower envelopes,
which obey the same bound. -/
private theorem exists_lipschitzWith_tendsto {f : X → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) :
    ∃ g : ℕ → X → ℝ, (∀ n, LipschitzWith (n : ℕ) (g n)) ∧ (∀ n x, |g n x| ≤ M) ∧
      ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
  choose g hg hle hge using fun n : ℕ ↦
    exists_lipschitzWith_le_of_forall_le_add (f := f) (L := n) (e := 2 * M) fun x y ↦ by
      have : 0 ≤ ((n : ℝ≥0) : ℝ) * dist x y := by positivity
      linarith [(abs_le.1 (hM x)).2, (abs_le.1 (hM y)).1]
  refine ⟨g, hg, fun n x ↦ abs_le.2 ⟨hge n x _ fun y ↦ ?_, (hle n x).trans (abs_le.1 (hM x)).2⟩,
    fun x ↦ tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ .of_forall fun n ↦ (hle n x).trans_lt hc⟩⟩
  · exact (abs_le.1 (hM y)).1.trans (le_add_of_nonneg_right (by positivity))
  · obtain ⟨c', hcc', hc'⟩ := exists_between hc
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hf.continuousAt.eventually_const_lt hc')
    filter_upwards [eventually_ge_atTop ⌈(c' + M) / δ⌉₊] with n hn
    refine hcc'.trans_le (hge n x c' fun y ↦ ?_)
    rcases lt_or_ge (dist y x) δ with h | h
    · exact (hball h).le.trans (le_add_of_nonneg_right (by positivity))
    · have h₁ : c' + M ≤ n * δ := (div_le_iff₀ hδ).1 (Nat.ceil_le.1 hn)
      have h₂ : (n : ℝ) * δ ≤ n * dist x y := by rw [dist_comm]; gcongr
      push_cast
      linarith [(abs_le.1 (hM y)).1]

/-- **Density of Hölder functions.** On a metric space with a finite Borel measure, the classes of
bounded `θ`-Hölder functions are dense in `Lᵖ` for `θ ≤ 1` and `p < ∞`. -/
theorem denseRange_toLp [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hθ : θ ≤ 1) :
    DenseRange fun f : HolderSpace θ X ℂ ↦
      BoundedContinuousFunction.toLp p μ ℂ f.toBoundedContinuousFunction := by
  intro F
  refine (BoundedContinuousFunction.toLp_denseRange ℂ μ ℂ hp).induction_on
    (p := fun F ↦ F ∈ closure (Set.range fun f : HolderSpace θ X ℂ ↦
      BoundedContinuousFunction.toLp p μ ℂ f.toBoundedContinuousFunction)) F
    isClosed_closure fun f ↦ ?_
  have hM (x : X) : ‖f x‖ ≤ ‖f‖ := f.norm_coe_le_norm x
  obtain ⟨g₁, hg₁, hb₁, ht₁⟩ := exists_lipschitzWith_tendsto
    (Complex.continuous_re.comp f.continuous) fun x ↦ (Complex.abs_re_le_norm (f x)).trans (hM x)
  obtain ⟨g₂, hg₂, hb₂, ht₂⟩ := exists_lipschitzWith_tendsto
    (Complex.continuous_im.comp f.continuous) fun x ↦ (Complex.abs_im_le_norm (f x)).trans (hM x)
  choose g hg hbound _ using fun n ↦
    exists_lipschitz_re_im (hg₁ n) (hg₂ n) (hb₁ n) (hb₂ n) (norm_nonneg f)
  have hlim (x : X) : Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
    simp only [hg]
    have h₁ : Tendsto (fun n ↦ (g₁ n x : ℂ)) atTop (𝓝 ((f x).re : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (ht₁ x)
    have h₂ : Tendsto (fun n ↦ (g₂ n x : ℂ)) atTop (𝓝 ((f x).im : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (ht₂ x)
    simpa using h₁.add (h₂.mul_const Complex.I)
  refine mem_closure_of_tendsto (f := fun n ↦ BoundedContinuousFunction.toLp p μ ℂ
    (inclusionL hθ (g n)).toBoundedContinuousFunction) (b := atTop) ?_
    (.of_forall fun n ↦ ⟨inclusionL hθ (g n), rfl⟩)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (tendsto_eLpNorm_sub_of_ae_norm_le hp (fun n ↦ (g n).continuous.aestronglyMeasurable)
    (fun n ↦ .of_forall (hbound n)) (.of_forall hlim)).congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [BoundedContinuousFunction.coeFn_toLp p μ ℂ f, BoundedContinuousFunction.coeFn_toLp
    p μ ℂ (inclusionL hθ (g n)).toBoundedContinuousFunction] with x hx hx'
  rw [Pi.sub_apply, Pi.sub_apply, hx, hx']
  simp

end TauCeti.HolderSpace
