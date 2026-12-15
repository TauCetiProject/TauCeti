/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Dynamics.Ergodic.Ergodic
public import TauCeti.Probability.Ergodic.SubadditiveProcess
public import TauCeti.Probability.Percolation.FirstPassage
import TauCeti.Algebra.Group.Action.End
import TauCeti.Probability.Ergodic.Bernoulli.Action
import TauCeti.Probability.Ergodic.Kingman
import TauCeti.Probability.ProductMeasure

/-!
# First-passage percolation: the time constant

Let the edges of the lattice `ι → ℤ` (for `ι = Fin d`, the lattice `ℤ^d`) carry i.i.d. weights
of law `ν` on `ℝ≥0`, that is, let `τ` have the law `ν^{⊗E}` on the edge set
`E = ι × (ι → ℤ)`. Write `T(x, y)` for the first-passage time and `eᵢ` for the `i`-th unit vector.
For every `z`, the sequence `n ↦ T(0, n z)` is a subadditive process over the translation of the
weights by `z`, which preserves `ν^{⊗E}` and, for `z ≠ 0`, is ergodic, since its powers move
every finite set of edges off every finite set. If `E T(0, z) < ∞`, Kingman's subadditive
ergodic theorem gives the almost sure convergence of `T(0, n z) / n` to the constant
`inf_{n ≥ 1} E T(0, n z) / n`; for `z = e₀` this is the time constant.

## Main definitions

* `TauCeti.FirstPassage.timeConstant ν`: the time constant `inf_{n ≥ 1} E T(0, n e₀) / n` of
  `ℤ^d` along the first axis, in `ℝ≥0∞`.

## Main results

* `TauCeti.FirstPassage.measurable_passageTime`: the passage time is a measurable function of the
  weights.
* `TauCeti.FirstPassage.ergodic_translateWeights_infinitePi`: the translation of i.i.d. weights
  by a nonzero vector is ergodic.
* `TauCeti.FirstPassage.isSubadditiveProcess_passageTime`: `n ↦ T(0, n z)` is a subadditive
  process over the translation by `z`.
* `TauCeti.FirstPassage.integrable_passageTime_nsmul`: if `E T(0, z) < ∞`, every `T(0, n z)` is
  integrable.
* `TauCeti.FirstPassage.tendsto_passageTime_nsmul_div`: if `E T(0, z) < ∞`, then `T(0, n z) / n`
  converges almost surely to the finite constant `inf_{n ≥ 1} E T(0, n z) / n`.
* `TauCeti.FirstPassage.timeConstant_le_div` and `TauCeti.FirstPassage.le_timeConstant_iff`: the
  time constant is the greatest lower bound of `E T(0, n e₀) / n` over `n ≥ 1`.
* `TauCeti.FirstPassage.tendsto_passageTime_div`: if `E T(0, e₀) < ∞`, the time constant is finite
  and `T(0, n e₀) / n` converges to it almost surely.
* `TauCeti.FirstPassage.tendsto_passageTime_div_of_lintegral_lt_top`: the same when the weights
  have finite mean, since `T(0, e₀)` is at most the weight of the edge from `0` to `e₀`.
* `TauCeti.FirstPassage.timeConstant_dirac`: for constant weights `c` the time constant is `c`.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press, 2019,
  Example 6.5.4, p. 302.
-/

public section

open MeasureTheory Filter TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace TauCeti.FirstPassage

variable {ι : Type*}

/-! ### The translation of the weights -/

/-- The translation of the weights by `z` preserves the law of i.i.d. weights. -/
theorem measurePreserving_translateWeights (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (z : ι → ℤ) :
    MeasurePreserving (translateWeights z) (Measure.infinitePi fun _ ↦ ν)
      (Measure.infinitePi fun _ ↦ ν) := by
  -- `translateWeights z` reindexes the coordinates along the injective map `(i, x) ↦ (i, x + z)`.
  rw [funext fun τ ↦ funext (translateWeights_apply z τ)]
  exact measurePreserving_infinitePi_comp_of_injective (fun _ ↦ ν)
    (f := fun e : ι × (ι → ℤ) ↦ (e.1, e.2 + z)) fun e e' h ↦ by simpa [Prod.ext_iff] using h

/-- **The translation of i.i.d. weights is ergodic.** The translation of i.i.d. weights by a
nonzero vector `z` is ergodic: its powers move every finite set of edges off every finite set of
edges, so an invariant event is null or conull by the ergodicity of Bernoulli actions
(`TauCeti.Probability.ergodicSMul_arrowAction_infinitePi_const`). -/
theorem ergodic_translateWeights_infinitePi (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    {z : ι → ℤ} (hz : z ≠ 0) :
    Ergodic (translateWeights z) (Measure.infinitePi fun _ ↦ ν) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
  refine Ergodic.of_preimage_eq (measurePreserving_translateWeights ν _) fun s hs hinv ↦ ?_
  -- `Multiplicative ℤ` acts on the edges by the translations along `z`.
  -- In both action laws, `change` unfolds the local scalar action before simplification.
  let _ : MulAction (Multiplicative ℤ) (ι × (ι → ℤ)) :=
    { smul g e := (e.1, e.2 + Multiplicative.toAdd g • z)
      -- The action of `1` is the translation by `0`.
      one_smul e := Prod.ext rfl (by change e.2 + Multiplicative.toAdd 1 • _ = e.2; simp)
      -- The action of `g h` is the translation by `(toAdd g + toAdd h) z`.
      mul_smul g h e := Prod.ext rfl (by
        change e.2 + Multiplicative.toAdd (g * h) • _ = (e.2 + Multiplicative.toAdd h • _) +
          Multiplicative.toAdd g • _
        simp only [toAdd_mul, add_smul]
        abel) }
  have hsmul (g : Multiplicative ℤ) (e : ι × (ι → ℤ)) :
      g • e = (e.1, e.2 + Multiplicative.toAdd g • z) := rfl
  let _ := arrowAction (G := Multiplicative ℤ) (A := ι × (ι → ℤ)) (B := ℝ≥0)
  have : ErgodicSMul (Multiplicative ℤ) (ι × (ι → ℤ) → ℝ≥0) (Measure.infinitePi fun _ ↦ ν) := by
    refine ergodicSMul_arrowAction_infinitePi_const fun F Λ ↦ ?_
    -- Translating far enough along `z` moves `F` off `Λ`, as `z i ≠ 0`.
    set k : ℤ := 1 + ∑ e ∈ F, |e.2 i| + ∑ e ∈ Λ, |e.2 i|
    refine ⟨Multiplicative.ofAdd k, fun e he hmem ↦ ?_⟩
    have h₁ := Finset.single_le_sum (f := fun e : ι × (ι → ℤ) ↦ |e.2 i|)
      (fun _ _ ↦ abs_nonneg _) he
    have h₂ := Finset.single_le_sum (f := fun e : ι × (ι → ℤ) ↦ |e.2 i|)
      (fun _ _ ↦ abs_nonneg _) hmem
    simp only [hsmul, toAdd_ofAdd, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₂
    have hk : k ≤ |k * z i| := by
      rw [abs_mul]
      exact (le_abs_self k).trans (le_mul_of_one_le_right (abs_nonneg k) (Int.one_le_abs hi))
    have h₃ := abs_sub (e.2 i + k * z i) (e.2 i)
    rw [add_sub_cancel_left] at h₃
    linarith
  refine aeconst_of_forall_preimage_smul_ae_eq (Multiplicative ℤ) hs.nullMeasurableSet fun g ↦ ?_
  -- The action of `g` on the weights is the translation by `toAdd g⁻¹ • z`.
  have hg : (fun ω : ι × (ι → ℤ) → ℝ≥0 ↦ g • ω) =
      translateWeights (Multiplicative.toAdd g⁻¹ • z) :=
    funext fun ω ↦ funext fun e ↦ by rw [arrowAction_smul_apply, hsmul, translateWeights_apply]
  rw [hg, preimage_translateWeights_zsmul_eq hinv]

variable [DecidableEq ι]

/-! ### Measurability -/

/-- The travel time of a fixed path is a measurable function of the weights. -/
theorem measurable_pathWeight (x : ι → ℤ) (p : List (ι × Bool)) :
    Measurable fun τ : ι × (ι → ℤ) → ℝ≥0 ↦ pathWeight τ x p := by
  induction p generalizing x with
  | nil => simp only [pathWeight_nil, measurable_const]
  | cons s p ih =>
    simp only [pathWeight_cons]
    exact (measurable_pi_apply _).add (ih _)

/-- The passage time is a measurable function of the weights, on a lattice with countably many
directions. -/
theorem measurable_passageTime [Countable ι] (x y : ι → ℤ) :
    Measurable fun τ : ι × (ι → ℤ) → ℝ≥0 ↦ passageTime τ x y := by
  simp only [passageTime_def]
  exact Measurable.iInf fun p ↦ measurable_pathWeight x p.val

/-! ### The passage times along a direction form a subadditive process -/

/-- **The passage times along a direction form a subadditive process.** On a lattice with countably
many directions, `n ↦ T(0, n z)` is a subadditive process over the translation of the weights by
`z`, for every measure on the weights: `T(0, (m + n) z) ≤ T(0, m z) + T(m z, (m + n) z)` and
the last term is `T(0, n z)` for the translated weights. -/
theorem isSubadditiveProcess_passageTime [Countable ι] (μ : Measure (ι × (ι → ℤ) → ℝ≥0))
    (z : ι → ℤ) :
    IsSubadditiveProcess μ (translateWeights z) (fun n τ ↦ (passageTime τ 0 (n • z) : ℝ)) where
  aestronglyMeasurable n _ :=
    (measurable_passageTime 0 _).coe_nnreal_real.aestronglyMeasurable
  ae_le m n hm _ := .of_forall fun τ ↦ by
    rw [iterate_translateWeights, passageTime_translate, zero_add, ← add_smul, add_comm n]
    by_cases hz : ∃ p, pathEnd 0 p = m • z
    · exact_mod_cast passageTime_le_add_of_exists_pathEnd τ hz ((m + n) • z)
    · -- All positive multiples of `z` have the support of `z`, so `(m + n) z` is not joined to `0`.
      have hmn : ¬∃ p, pathEnd 0 p = (m + n) • z := by
        simp only [exists_pathEnd_eq_iff, sub_zero] at hz ⊢
        rw [Function.support_const_smul_of_ne_zero _ _ (by omega)] at hz ⊢
        exact hz
      rw [passageTime_eq_zero_of_not_exists_pathEnd τ hmn, NNReal.coe_zero]
      positivity

/-- The mean passage time across an edge is at most the mean weight `E τ`. -/
theorem lintegral_passageTime_zero_single_le (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (i : ι) :
    ∫⁻ τ, (passageTime τ 0 (Pi.single i 1) : ℝ≥0∞)
      ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) ≤ ∫⁻ t, (t : ℝ≥0∞) ∂ν := by
  calc _ ≤ ∫⁻ τ, (τ (i, 0) : ℝ≥0∞) ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) :=
        lintegral_mono fun τ ↦ ENNReal.coe_le_coe.2 (by
          simpa using passageTime_le_apply τ 0 i)
    _ = ∫⁻ t, (t : ℝ≥0∞) ∂ν :=
        (measurePreserving_eval_infinitePi (fun _ ↦ ν) (i, 0)).lintegral_comp
          measurable_coe_nnreal_ennreal

/-- **Integrability of the passage times along a direction.** For i.i.d. edge weights of law `ν`
on a lattice with countably many directions, if `E T(0, z) < ∞` then every `T(0, n z)` is
integrable. -/
theorem integrable_passageTime_nsmul [Countable ι] (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    {z : ι → ℤ} (hz : ∫⁻ τ, (passageTime τ 0 z : ℝ≥0∞)
      ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) < ∞) (n : ℕ) :
    Integrable (fun τ ↦ (passageTime τ 0 (n • z) : ℝ))
      (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  set μ := Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν
  have hf := isSubadditiveProcess_passageTime μ z
  have hf1 : Integrable (fun τ ↦ (passageTime τ 0 (1 • z) : ℝ)) μ := by
    refine ⟨hf.aestronglyMeasurable 1 one_pos, hasFiniteIntegral_iff_ofNNReal.2 ?_⟩
    simpa only [one_smul] using hz
  exact hf.integrable_of_ae_le (measurePreserving_translateWeights ν z)
    (hf1.congr (.of_forall fun τ ↦ (max_eq_left (NNReal.coe_nonneg _)).symm))
    (integrable_zero _ _ μ) hn (.of_forall fun τ ↦ NNReal.coe_nonneg _)

/-- **Convergence of the passage times along a direction.** For i.i.d. edge weights of law `ν` on
a lattice with countably many directions, if `E T(0, z) < ∞` then `inf_{n ≥ 1} E T(0, n z) / n` is
finite and `T(0, n z) / n` converges to it almost surely. -/
theorem tendsto_passageTime_nsmul_div [Countable ι] (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    {z : ι → ℤ} (hz : ∫⁻ τ, (passageTime τ 0 z : ℝ≥0∞)
      ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) < ∞) :
    ⨅ (n : ℕ) (_ : 0 < n), (∫⁻ τ, (passageTime τ 0 (n • z) : ℝ≥0∞)
      ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)) / n < ∞ ∧
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν),
      Tendsto (fun n : ℕ ↦ (passageTime τ 0 (n • z) : ℝ≥0∞) / n) atTop
        (𝓝 (⨅ (n : ℕ) (_ : 0 < n), (∫⁻ τ, (passageTime τ 0 (n • z) : ℝ≥0∞)
          ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)) / n)) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · -- The translation by `0` is not ergodic, but all the passage times vanish.
    have h0 : ⨅ (n : ℕ) (_ : 0 < n), (0 : ℝ≥0∞) = 0 := le_antisymm (iInf₂_le 1 one_pos) zero_le
    simp only [smul_zero, passageTime_self, ENNReal.coe_zero, lintegral_zero, ENNReal.zero_div, h0]
    exact ⟨ENNReal.zero_lt_top, .of_forall fun _ ↦ tendsto_const_nhds⟩
  set μ := Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν
  have hint (n : ℕ) (_ : 0 < n) := integrable_passageTime_nsmul ν hz n
  rw [iInf_lintegral_div_eq_ofReal_toReal_subadditiveRate hint]
  refine ⟨ENNReal.ofReal_lt_top, ?_⟩
  have hf := isSubadditiveProcess_passageTime μ z
  filter_upwards [hf.ae_tendsto_subadditiveRate_of_ergodic
    (ergodic_translateWeights_infinitePi ν hz0) hint] with τ hτ
  rw [← coe_toReal_subadditiveRate_of_nonneg fun _ _ ↦ .of_forall fun _ ↦ NNReal.coe_nonneg _]
    at hτ
  refine ((ENNReal.continuous_ofReal.tendsto _).comp (EReal.tendsto_coe.1 hτ)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Function.comp_apply, ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 hn), ENNReal.ofReal_natCast,
    ENNReal.ofReal_coe_nnreal]

/-! ### The time constant -/

section TimeConstant

variable {d : ℕ} [NeZero d]

/-- The time constant of first-passage percolation on `ℤ^d` along the first axis, for i.i.d. edge
weights of law `ν`: `inf_{n ≥ 1} E T(0, n e₀) / n`, in `ℝ≥0∞`. -/
noncomputable def timeConstant (ν : Measure ℝ≥0) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : 0 < n), (∫⁻ τ, (passageTime τ 0 (n • Pi.single 0 1) : ℝ≥0∞)
    ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν)) / n

/-- Unfolding `timeConstant`. -/
theorem timeConstant_def (ν : Measure ℝ≥0) :
    timeConstant (d := d) ν = ⨅ (n : ℕ) (_ : 0 < n),
      (∫⁻ τ, (passageTime τ 0 (n • Pi.single 0 1) : ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν)) / n :=
  (rfl)

/-- The time constant is at most `E T(0, n e₀) / n` for every `n ≥ 1`. -/
theorem timeConstant_le_div (ν : Measure ℝ≥0) {n : ℕ} (hn : 0 < n) :
    timeConstant (d := d) ν ≤ (∫⁻ τ, (passageTime τ 0 (n • Pi.single 0 1) : ℝ≥0∞)
      ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν)) / n := by
  rw [timeConstant_def]
  exact iInf₂_le n hn

/-- A lower bound on the time constant is a common lower bound on `E T(0, n e₀) / n` for `n ≥ 1`. -/
theorem le_timeConstant_iff {ν : Measure ℝ≥0} {a : ℝ≥0∞} :
    a ≤ timeConstant (d := d) ν ↔ ∀ n : ℕ, 0 < n →
      a ≤ (∫⁻ τ, (passageTime τ 0 (n • Pi.single 0 1) : ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν)) / n := by
  rw [timeConstant_def, le_iInf₂_iff]

/-- The time constant is at most `E T(0, e₀)`. -/
theorem timeConstant_le_lintegral (ν : Measure ℝ≥0) :
    timeConstant (d := d) ν ≤ ∫⁻ τ, (passageTime τ 0 (Pi.single 0 1) : ℝ≥0∞)
      ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν) := by
  simpa using timeConstant_le_div (d := d) ν one_pos

/-- For constant weights `c`, the time constant is `c`. -/
@[simp]
theorem timeConstant_dirac (c : ℝ≥0) : timeConstant (d := d) (Measure.dirac c) = c := by
  rw [timeConstant_def, Measure.infinitePi_dirac (fun _ ↦ c)]
  have h (n : ℕ) (hn : 0 < n) : (∫⁻ τ, (passageTime τ 0 (n • Pi.single (0 : Fin d) 1) : ℝ≥0∞)
      ∂Measure.dirac fun _ ↦ c) / n = c := by
    rw [lintegral_dirac' _ (measurable_passageTime 0 _).coe_nnreal_ennreal,
      passageTime_const_zero_nsmul_single, ENNReal.coe_mul, ENNReal.coe_natCast, mul_comm,
      ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.2 hn.ne') (ENNReal.natCast_ne_top n)]
  rw [iInf_congr fun n ↦ iInf_congr fun hn ↦ h n hn]
  exact le_antisymm (iInf₂_le 1 one_pos) (le_iInf₂ fun _ _ ↦ le_rfl)

/-- If every `T(0, n e₀)` is integrable, the time constant is the growth constant of the
subadditive process `n ↦ T(0, n e₀)` (`TauCeti.subadditiveRate`), which is then finite and
nonnegative. -/
theorem timeConstant_eq_ofReal_toReal_subadditiveRate (ν : Measure ℝ≥0)
    (hint : ∀ n, 0 < n → Integrable (fun τ ↦ (passageTime τ 0 (n • Pi.single 0 1) : ℝ))
      (Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν)) :
    timeConstant (d := d) ν = ENNReal.ofReal (subadditiveRate
      (Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν)
      fun n τ ↦ (passageTime τ 0 (n • Pi.single 0 1) : ℝ)).toReal := by
  rw [timeConstant_def]
  exact iInf_lintegral_div_eq_ofReal_toReal_subadditiveRate hint

/-- **The time constant of first-passage percolation.** For i.i.d. edge weights of law `ν` on
`ℤ^d` with `E T(0, e₀) < ∞`, the time constant is finite and `T(0, n e₀) / n` converges to it
almost surely. -/
theorem tendsto_passageTime_div (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hν : ∫⁻ τ, (passageTime τ 0 (Pi.single (0 : Fin d) 1) : ℝ≥0∞)
      ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν) < ∞) :
    timeConstant (d := d) ν < ∞ ∧
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν),
      Tendsto (fun n : ℕ ↦ (passageTime τ 0 (n • Pi.single 0 1) : ℝ≥0∞) / n) atTop
        (𝓝 (timeConstant (d := d) ν)) := by
  simpa only [timeConstant_def] using tendsto_passageTime_nsmul_div ν hν

/-- **The time constant under a first moment.** If the edge weights have finite mean, the time
constant is finite and `T(0, n e₀) / n` converges to it almost surely. -/
theorem tendsto_passageTime_div_of_lintegral_lt_top (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hν : ∫⁻ t, (t : ℝ≥0∞) ∂ν < ∞) :
    timeConstant (d := d) ν < ∞ ∧
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν),
      Tendsto (fun n : ℕ ↦ (passageTime τ 0 (n • Pi.single 0 1) : ℝ≥0∞) / n) atTop
        (𝓝 (timeConstant (d := d) ν)) :=
  tendsto_passageTime_div ν ((lintegral_passageTime_zero_single_le ν 0).trans_lt hν)

end TimeConstant

end TauCeti.FirstPassage
