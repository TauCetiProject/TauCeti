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
import TauCeti.Logic.Equiv.Pi
import TauCeti.Probability.ProductMeasure

/-!
# First-passage percolation: the time constant

Let the edges of the lattice `ι → ℤ` (for `ι = Fin d`, the lattice `ℤ^d`) carry i.i.d. weights
of law `ν` on `ℝ≥0`, that is, let `τ` have the law `ν^{⊗E}` on the edge set
`E = ι × (ι → ℤ)`. Write `T(x, y)` for the first-passage time and `eᵢ` for the `i`-th unit vector.
For every index type `ι` and every `z`, the translation of the weights by `z` preserves `ν^{⊗E}`
and, for `z ≠ 0`, is ergodic, since its powers move every finite set of edges off every finite set.

Let `ι` be countable. Then the passage times are measurable functions of the weights, and the
sequence `n ↦ T(0, n z)` is a subadditive process over the translation by `z`. If
`E T(0, z) < ∞`, Kingman's subadditive ergodic theorem gives the almost sure convergence of
`T(0, n z) / n` to the constant `inf_{n ≥ 1} E T(0, n z) / n`; on `ℤ^d` and for `z = e₀` this is
the time constant.

## Main definitions

* `TauCeti.FirstPassage.meanPassageTime ν x`: the expected passage time from the origin to `x`.
* `TauCeti.FirstPassage.timeConstantAt ν x`: the infimum of normalized means along `x`.
* `TauCeti.FirstPassage.timeConstant ν`: the time constant `inf_{n ≥ 1} E T(0, n e₀) / n` of
  `ℤ^d` along the first axis, in `ℝ≥0∞`.

## Main results

* `TauCeti.FirstPassage.measurable_passageTime`: for countable `ι`, the passage time is a
  measurable function of the weights.
* `TauCeti.FirstPassage.ergodic_translateWeights_infinitePi`: the translation of i.i.d. weights
  by a nonzero vector is ergodic, for every `ι`.
* `TauCeti.FirstPassage.isSubadditiveProcess_passageTime`: for countable `ι`, `n ↦ T(0, n z)` is a
  subadditive process over the translation by `z`.
* `TauCeti.FirstPassage.integrable_passageTime_nsmul`: for countable `ι`, if `E T(0, z) < ∞`, every
  `T(0, n z)` is integrable.
* `TauCeti.FirstPassage.tendsto_passageTime_nsmul_div`: for countable `ι`, if `E T(0, z) < ∞`, then
  `T(0, n z) / n` converges almost surely to the finite constant `inf_{n ≥ 1} E T(0, n z) / n`.
* `TauCeti.FirstPassage.timeConstantAt_le_div` and `TauCeti.FirstPassage.le_timeConstantAt_iff`:
  the directional constant is the greatest lower bound of `E T(0, n x) / n` over `n ≥ 1`.
* `TauCeti.FirstPassage.tendsto_passageTime_div`: if `E T(0, e₀) < ∞`, the time constant is finite
  and `T(0, n e₀) / n` converges to it almost surely.
* `TauCeti.FirstPassage.tendsto_passageTime_div_of_lintegral_lt_top`: the same when the weights
  have finite mean, since `T(0, e₀)` is at most the weight of the edge from `0` to `e₀`.
* `TauCeti.FirstPassage.meanPassageTime_lt_top`: on a lattice with countably many axes,
  finite mean passage time along one axis gives finite means in all directions.
* `TauCeti.FirstPassage.tendsto_meanPassageTime_nsmul_div`: for countable `ι`, the normalized
  means along a direction of finite mean converge to its time constant.
* `TauCeti.FirstPassage.timeConstantAt_add_le`, `timeConstantAt_nsmul`, `timeConstantAt_neg`,
  `timeConstantAt_comp_equiv`: subadditivity, homogeneity and symmetries on finite-dimensional
  lattices, without moment assumptions.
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
(`TauCeti.Probability.ergodicSMul_arrowAction_infinitePi_const_of_proper`). -/
theorem ergodic_translateWeights_infinitePi (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    {z : ι → ℤ} (hz : z ≠ 0) :
    Ergodic (translateWeights z) (Measure.infinitePi fun _ ↦ ν) := by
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
  -- The action is proper: as `z ≠ 0`, distinct multiples of `z` move an edge to distinct edges.
  have : ErgodicSMul (Multiplicative ℤ) (ι × (ι → ℤ) → ℝ≥0) (Measure.infinitePi fun _ ↦ ν) :=
    ergodicSMul_arrowAction_infinitePi_const_of_proper <|
      finite_setOf_exists_smul_mem_of_injective fun e g h hgh ↦
        Multiplicative.toAdd.injective (IsAddTorsionFree.zsmul_left_injective hz
          (add_left_cancel (congrArg Prod.snd hgh)))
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
  · -- The translation by `0` need not be ergodic, but all the passage times vanish.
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

/-! ### Directional time constants

For exponential weights on the plane, see openai/math, commit
`25d68c071b4859f800ddbe07a3d51f37830104d2`, in `lean/OAI/Probability/LatticePassage/`.
`MeanTimeConstant.lean` supplies the statements on means and their limit. We adapt the proofs of
translation invariance and subadditivity in `Stationarity.lean` and the symmetry argument of
`TimeConstantNorm.lean` to lower integrals. A common multiple lets us compare two normalized
means even when some expectations are infinite. See also Auffinger, Damron and Hanson,
*50 years of first-passage percolation*, §2.1, after (2.4).
-/

variable (ν : Measure ℝ≥0)

/-- Expected passage time from the origin to `x` for i.i.d. weights of law `ν`. -/
noncomputable def meanPassageTime (x : ι → ℤ) : ℝ≥0∞ :=
  ∫⁻ τ, (passageTime τ 0 x : ℝ≥0∞) ∂(Measure.infinitePi fun _ ↦ ν)

/-- The mean as a lower integral over edge configurations. -/
theorem meanPassageTime_def (x : ι → ℤ) :
    meanPassageTime ν x = ∫⁻ τ, (passageTime τ 0 x : ℝ≥0∞) ∂(Measure.infinitePi fun _ ↦ ν) :=
  (rfl)

@[simp↓]
theorem meanPassageTime_zero : meanPassageTime ν (0 : ι → ℤ) = 0 := by
  simp [meanPassageTime_def]

/-- The expected passage time vanishes when no finite path reaches the displacement. -/
@[simp]
theorem meanPassageTime_eq_zero_of_not_exists_pathEnd {x : ι → ℤ}
    (hx : ¬∃ p, pathEnd 0 p = x) : meanPassageTime ν x = 0 := by
  simp [meanPassageTime_def, passageTime_eq_zero_of_not_exists_pathEnd _ hx]

/-- Translation invariance of the expected passage time. -/
theorem lintegral_passageTime_add (x y : ι → ℤ) :
    (∫⁻ τ, (passageTime τ x (x + y) : ℝ≥0∞) ∂(Measure.infinitePi fun _ ↦ ν)) =
      meanPassageTime ν y := by
  rw [meanPassageTime_def]
  cases isEmpty_or_nonempty ι with
  | inl h => simp [Subsingleton.elim x 0]
  | inr h =>
    by_cases hν : IsProbabilityMeasure ν
    · have hT := measurePreserving_translateWeights ν x
      let e := (Equiv.refl ι).prodCongr (Equiv.addRight x)
      have he : MeasurableEmbedding (translateWeights x) := by
        rw [funext fun τ ↦ funext (translateWeights_apply x τ)]
        exact (MeasurableEquiv.arrowCongr' e.symm (MeasurableEquiv.refl ℝ≥0)).measurableEmbedding
      simpa only [passageTime_translate, zero_add, add_comm y x] using
        hT.lintegral_comp_emb he (fun τ ↦ (passageTime τ 0 y : ℝ≥0∞))
    · rw [MeasureTheory.Measure.infinitePi_const_of_not_isProbabilityMeasure hν]
      simp

@[simp]
theorem meanPassageTime_neg (x : ι → ℤ) :
    meanPassageTime ν (-x) = meanPassageTime ν x := by
  rw [← lintegral_passageTime_add ν x (-x), add_neg_cancel, meanPassageTime_def]
  simp_rw [passageTime_comm _ x 0]

/-- A reachable intermediate point gives an upper bound on the mean passage time. -/
theorem meanPassageTime_add_le_of_exists_pathEnd [Countable ι] {x : ι → ℤ}
    (hx : ∃ p, pathEnd 0 p = x) (y : ι → ℤ) :
    meanPassageTime ν (x + y) ≤ meanPassageTime ν x + meanPassageTime ν y := by
  rw [← lintegral_passageTime_add ν x y, meanPassageTime_def, meanPassageTime_def,
    ← lintegral_add_left (measurable_passageTime 0 x).coe_nnreal_ennreal]
  refine lintegral_mono fun τ ↦ ?_
  rw [← ENNReal.coe_add]
  exact ENNReal.coe_le_coe.mpr (passageTime_le_add_of_exists_pathEnd τ hx (x + y))

/-- Subadditivity of expected passage times on a finite-dimensional lattice. -/
theorem meanPassageTime_add_le [Finite ι] (x y : ι → ℤ) :
    meanPassageTime ν (x + y) ≤ meanPassageTime ν x + meanPassageTime ν y :=
  meanPassageTime_add_le_of_exists_pathEnd ν (exists_pathEnd_eq 0 x) y

/-- The directional time constant is the infimum of normalized expected passage times. -/
noncomputable def timeConstantAt (x : ι → ℤ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : 0 < n), meanPassageTime ν (n • x) / n

/-- The formula for the time constant along a lattice direction. -/
theorem timeConstantAt_def (x : ι → ℤ) :
    timeConstantAt ν x = ⨅ (n : ℕ) (_ : 0 < n), meanPassageTime ν (n • x) / n :=
  (rfl)

/-- Each positive multiple gives an upper bound on the time constant. -/
theorem timeConstantAt_le_div (x : ι → ℤ) {n : ℕ} (hn : 0 < n) :
    timeConstantAt ν x ≤ meanPassageTime ν (n • x) / n := by
  rw [timeConstantAt_def]
  exact iInf₂_le n hn

/-- Common lower bounds on the normalized means are exactly the lower bounds on the
directional time constant. -/
theorem le_timeConstantAt_iff {x : ι → ℤ} {a : ℝ≥0∞} :
    a ≤ timeConstantAt ν x ↔ ∀ n : ℕ, 0 < n → a ≤ meanPassageTime ν (n • x) / n := by
  rw [timeConstantAt_def, le_iInf₂_iff]

/-- The time constant is bounded by the mean passage time. -/
theorem timeConstantAt_le_meanPassageTime (x : ι → ℤ) :
    timeConstantAt ν x ≤ meanPassageTime ν x := by
  simpa using timeConstantAt_le_div ν x one_pos

@[simp↓]
theorem timeConstantAt_zero : timeConstantAt ν (0 : ι → ℤ) = 0 :=
  nonpos_iff_eq_zero.mp ((timeConstantAt_le_meanPassageTime ν _).trans_eq
    (meanPassageTime_zero ν))

/-- The directional constant vanishes when no finite path reaches the displacement. -/
@[simp]
theorem timeConstantAt_eq_zero_of_not_exists_pathEnd {x : ι → ℤ}
    (hx : ¬∃ p, pathEnd 0 p = x) : timeConstantAt ν x = 0 :=
  nonpos_iff_eq_zero.mp ((timeConstantAt_le_meanPassageTime ν x).trans_eq
    (meanPassageTime_eq_zero_of_not_exists_pathEnd ν hx))

/-- Reversing the entire displacement preserves the directional time constant without
any moment assumption. -/
@[simp]
theorem timeConstantAt_neg (x : ι → ℤ) : timeConstantAt ν (-x) = timeConstantAt ν x := by
  simp only [timeConstantAt_def, smul_neg, meanPassageTime_neg]

/-- Along a direction with finite mean passage time, the normalized means converge to the
finite directional time constant. -/
theorem tendsto_meanPassageTime_nsmul_div [Countable ι] {x : ι → ℤ}
    (hx : meanPassageTime ν x < ∞) :
    timeConstantAt ν x < ∞ ∧
      Tendsto (fun n : ℕ ↦ meanPassageTime ν (n • x) / n) atTop (𝓝 (timeConstantAt ν x)) := by
  refine ⟨(timeConstantAt_le_meanPassageTime ν x).trans_lt hx, ?_⟩
  cases isEmpty_or_nonempty ι with
  | inl h => simp [Subsingleton.elim x 0]
  | inr h =>
    simp only [timeConstantAt_def, meanPassageTime_def] at hx ⊢
    by_cases hν : IsProbabilityMeasure ν
    · have hint (n : ℕ) (_ : 0 < n) := integrable_passageTime_nsmul ν hx n
      rw [iInf_lintegral_div_eq_ofReal_toReal_subadditiveRate hint]
      have hf := isSubadditiveProcess_passageTime (Measure.infinitePi fun _ ↦ ν) x
      have ht := hf.tendsto_integral_div_of_coe_eq_subadditiveRate
        (measurePreserving_translateWeights ν x) hint
        (coe_toReal_subadditiveRate_of_nonneg fun _ _ ↦ .of_forall fun _ ↦ NNReal.coe_nonneg _)
      refine ((ENNReal.continuous_ofReal.tendsto _).comp ht).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Function.comp_apply, ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 hn),
        ENNReal.ofReal_natCast, ofReal_integral_eq_lintegral_ofReal (hint n hn)
          (.of_forall fun _ ↦ NNReal.coe_nonneg _)]
      simp only [ENNReal.ofReal_coe_nnreal]
    · rw [MeasureTheory.Measure.infinitePi_const_of_not_isProbabilityMeasure hν]
      simp only [lintegral_zero_measure, ENNReal.zero_div, tendsto_const_nhds_iff]
      exact le_antisymm zero_le (iInf₂_le 1 one_pos)

/-- A multiple of a given displacement costs at most the corresponding multiple of its mean. -/
theorem meanPassageTime_nsmul_le [Countable ι] (k : ℕ) (x : ι → ℤ) :
    meanPassageTime ν (k • x) ≤ k * meanPassageTime ν x := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hx : ∃ p, pathEnd 0 p = x
    · rw [succ_nsmul', Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
      exact (meanPassageTime_add_le_of_exists_pathEnd ν hx _).trans (add_le_add_right ih _)
    · have h : ¬∃ p, pathEnd 0 p = (k + 1) • x := by
        simp only [exists_pathEnd_eq_iff, sub_zero] at hx ⊢
        rwa [Function.support_const_smul_of_ne_zero _ _ (Nat.succ_ne_zero k)]
      exact (meanPassageTime_eq_zero_of_not_exists_pathEnd ν h).trans_le zero_le

private theorem div_meanPassageTime_mul_le [Countable ι] (x : ι → ℤ) (k : ℕ)
    (n : ℕ) :
    meanPassageTime ν ((k * n) • x) / ↑(k * n) ≤ meanPassageTime ν (n • x) / n := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  rw [mul_smul, Nat.cast_mul]
  exact (ENNReal.div_le_div_right (meanPassageTime_nsmul_le ν k _) _).trans_eq
    (ENNReal.mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top _))

/-- On a countable lattice, subadditivity holds for a reachable first displacement. -/
theorem timeConstantAt_add_le_of_exists_pathEnd [Countable ι] {x : ι → ℤ}
    (hx : ∃ p, pathEnd 0 p = x) (y : ι → ℤ) :
    timeConstantAt ν (x + y) ≤ timeConstantAt ν x + timeConstantAt ν y := by
  -- Compare the bounds at n and m by taking the common multiple m * n.
  rw [timeConstantAt_def ν x, timeConstantAt_def ν y]
  refine ENNReal.le_iInf₂_add_iInf₂ fun n hn m hm ↦ ?_
  have hmx : ∃ p, pathEnd 0 p = (m * n) • x := by
    simp only [exists_pathEnd_eq_iff, sub_zero] at hx ⊢
    rwa [Function.support_const_smul_of_ne_zero _ _ (Nat.mul_pos hm hn).ne']
  refine (timeConstantAt_le_div ν _ (Nat.mul_pos hm hn)).trans ?_
  rw [smul_add]
  refine (ENNReal.div_le_div_right
    (meanPassageTime_add_le_of_exists_pathEnd ν hmx _) _).trans ?_
  rw [ENNReal.add_div]
  exact add_le_add (div_meanPassageTime_mul_le ν x m n)
    (by rw [Nat.mul_comm m n]; exact div_meanPassageTime_mul_le ν y n m)

/-- The directional time constant is subadditive even without a moment assumption. -/
theorem timeConstantAt_add_le [Finite ι] (x y : ι → ℤ) :
    timeConstantAt ν (x + y) ≤ timeConstantAt ν x + timeConstantAt ν y :=
  timeConstantAt_add_le_of_exists_pathEnd ν (exists_pathEnd_eq 0 x) y

/-- Natural-number homogeneity of the directional time constant, including the zero scalar. -/
@[simp↓]
theorem timeConstantAt_nsmul [Countable ι] (k : ℕ) (x : ι → ℤ) :
    timeConstantAt ν (k • x) = k * timeConstantAt ν x := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  apply le_antisymm
  · rw [timeConstantAt_def ν x]
    simp only [ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top k),
      le_iInf_iff]
    intro n hn
    refine (timeConstantAt_le_div ν _ hn).trans ?_
    rw [smul_comm n k, ← mul_div_assoc]
    exact ENNReal.div_le_div_right (meanPassageTime_nsmul_le ν _ _) _
  · refine (le_timeConstantAt_iff ν).mpr fun n hn ↦ ?_
    have h := timeConstantAt_le_div ν x (Nat.mul_pos hn hk)
    rw [mul_smul, Nat.cast_mul, ENNReal.le_div_iff_mul_le
      (.inl (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr hk.ne')))
      (.inl (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)))] at h
    rw [ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.mpr hn.ne'))
      (.inl (ENNReal.natCast_ne_top _))]
    exact le_trans (le_of_eq (by ac_rfl)) h

/-- Equivalences of axis types preserve mean passage times. -/
@[simp]
theorem meanPassageTime_comp_equiv {κ : Type*} [DecidableEq κ] (σ : κ ≃ ι) (x : ι → ℤ) :
    meanPassageTime ν (x ∘ σ) = meanPassageTime ν x := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    have : IsEmpty κ := Function.isEmpty σ
    simp [Subsingleton.elim x 0, Pi.zero_comp]
  | inr h =>
    have : Nonempty κ := h.map σ.symm
    simp only [meanPassageTime_def]
    by_cases hν : IsProbabilityMeasure ν
    · let e := σ.symm.prodCongr (σ.symm.arrowCongr (Equiv.refl ℤ))
      have hp := measurePreserving_infinitePi_comp_of_injective (fun _ ↦ ν) e.injective
      -- The measurable arrow equivalence for e⁻¹ acts by precomposition with e.
      have he : MeasurableEmbedding (fun τ : κ × (κ → ℤ) → ℝ≥0 ↦ fun a ↦ τ (e a)) :=
        (MeasurableEquiv.arrowCongr' e.symm (MeasurableEquiv.refl ℝ≥0)).measurableEmbedding
      rw [← hp.lintegral_comp_emb he (fun τ ↦ (passageTime τ 0 x : ℝ≥0∞))]
      refine lintegral_congr fun τ ↦ ?_
      simpa only [Pi.zero_comp, e, Equiv.prodCongr_apply, Prod.map,
        Equiv.arrowCongr_refl_right_apply, Equiv.symm_symm] using
        congrArg ENNReal.ofNNReal (passageTime_comp_equiv τ σ 0 x)
    · simp [MeasureTheory.Measure.infinitePi_const_of_not_isProbabilityMeasure hν]

/-- Finite mean passage time along one axis implies finite mean in every direction. -/
theorem meanPassageTime_lt_top [Countable ι] {i : ι}
    (hi : meanPassageTime ν (Pi.single i 1) < ∞) (x : ι → ℤ) :
    meanPassageTime ν x < ∞ := by
  by_cases hx : ∃ p, pathEnd 0 p = x
  swap
  · rw [meanPassageTime_eq_zero_of_not_exists_pathEnd ν hx]
    exact ENNReal.zero_lt_top
  obtain ⟨p, rfl⟩ := hx
  induction p with
  | nil => simp
  | cons s p ih =>
    rw [pathEnd_cons, pathEnd_add]
    have hs : ∃ q, pathEnd 0 q = stepVec s.1 s.2 := ⟨[s], by simp⟩
    rw [add_comm]
    refine (meanPassageTime_add_le_of_exists_pathEnd ν hs _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨?_, ih⟩)
    rcases s with ⟨j, b⟩
    have hj := (meanPassageTime_comp_equiv ν (Equiv.swap i j) (Pi.single i 1)).trans_lt hi
    rw [Pi.single_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_left] at hj
    cases b <;> simpa using hj

/-- The directional constant is invariant under coordinate equivalences. -/
@[simp]
theorem timeConstantAt_comp_equiv {κ : Type*} [DecidableEq κ] (σ : κ ≃ ι) (x : ι → ℤ) :
    timeConstantAt ν (x ∘ σ) = timeConstantAt ν x := by
  simp only [timeConstantAt_def, ← Pi.smul_comp, meanPassageTime_comp_equiv]

/-! ### The time constant -/

section TimeConstant

variable {d : ℕ} [NeZero d]

/-- The time constant of first-passage percolation on `ℤ^d` along the first axis, for i.i.d. edge
weights of law `ν`: `inf_{n ≥ 1} E T(0, n e₀) / n`, in `ℝ≥0∞`. -/
noncomputable def timeConstant (ν : Measure ℝ≥0) : ℝ≥0∞ :=
  timeConstantAt ν (Pi.single (0 : Fin d) 1)

/-- Unfolding `timeConstant`. -/
theorem timeConstant_def (ν : Measure ℝ≥0) :
    timeConstant (d := d) ν = ⨅ (n : ℕ) (_ : 0 < n),
      (∫⁻ τ, (passageTime τ 0 (n • Pi.single 0 1) : ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν)) / n :=
  (rfl)

/-- Agreement of the directional and axial time constants. -/
@[simp]
theorem timeConstantAt_single_zero (ν : Measure ℝ≥0) :
    timeConstantAt ν (Pi.single (0 : Fin d) 1) = timeConstant (d := d) ν :=
  (rfl)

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
