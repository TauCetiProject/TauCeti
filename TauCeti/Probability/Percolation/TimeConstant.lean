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
import TauCeti.Analysis.Subadditive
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
`T(0, n z) / n` to the constant `μ(z) = inf_{n ≥ 1} E T(0, n z) / n`, also in `L¹`; on `ℤ^d` and
for `z = e₀` this is the time constant. As a function of the direction, `μ` is homogeneous,
subadditive, invariant under the symmetries of the lattice, and bounded by `‖x‖₁ E τ`.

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
* `TauCeti.FirstPassage.tendsto_eLpNorm_passageTime_nsmul_div_sub`: under the same hypotheses
  the convergence also holds in `L¹`.
* `TauCeti.FirstPassage.timeConstantAt_le_div` and `TauCeti.FirstPassage.le_timeConstantAt_iff`:
  the directional constant is the greatest lower bound of `E T(0, n x) / n` over `n ≥ 1`.
* `TauCeti.FirstPassage.tendsto_passageTime_div`: if `E T(0, e₀) < ∞`, the time constant is finite
  and `T(0, n e₀) / n` converges to it almost surely; by
  `TauCeti.FirstPassage.tendsto_eLpNorm_passageTime_div_sub` it also converges in `L¹`.
* `TauCeti.FirstPassage.tendsto_passageTime_div_of_lintegral_lt_top`: the same when the weights
  have finite mean, since `T(0, e₀)` is at most the weight of the edge from `0` to `e₀`.
* `TauCeti.FirstPassage.meanPassageTime_lt_top`: on a lattice with countably many axes,
  finite mean passage time along one axis gives finite means in all directions.
* `TauCeti.FirstPassage.tendsto_meanPassageTime_nsmul_div`: for countable `ι`, the normalized
  means along a direction of finite mean converge to its time constant.
* `TauCeti.FirstPassage.timeConstantAt_add_le`: subadditivity for finite `ι`. For countable `ι`,
  `timeConstantAt_add_le_of_exists_pathEnd` requires a reachable first displacement.
* `TauCeti.FirstPassage.timeConstantAt_nsmul` and `timeConstantAt_zsmul`: homogeneity
  `μ(k x) = |k| μ(x)` for countable `ι`.
* `TauCeti.FirstPassage.timeConstantAt_neg`, `timeConstantAt_comp_equiv` and
  `timeConstantAt_smul`: symmetry under negation, coordinate equivalences and sign changes of
  the coordinates, for arbitrary `ι`.
* `TauCeti.FirstPassage.timeConstantAt_le_sum_natAbs_mul_lintegral`: the bound
  `μ(x) ≤ ‖x‖₁ E τ` on a finite-dimensional lattice; on `ℤ^d`,
  `timeConstantAt_le_sum_natAbs_mul_timeConstant` gives `μ(x) ≤ ‖x‖₁ μ(e₀)`.
* `TauCeti.FirstPassage.timeConstantAt_single`: agreement with the axial constant on every axis
  of `ℤ^d`. These lattice laws require no moment assumption.
* `TauCeti.FirstPassage.timeConstant_dirac`: for constant weights `c` the time constant is `c`.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press, 2019,
  Theorem 6.4.1 (Kingman's theorem, with its `L¹` convergence) and Example 6.5.4, p. 302.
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
    · have hmn : ¬∃ p, pathEnd 0 p = (m + n) • z := by
        rw [exists_pathEnd_zero_nsmul_iff (by omega)] at hz ⊢
        exact hz
      rw [passageTime_eq_zero_of_not_exists_pathEnd τ hmn, NNReal.coe_zero]
      positivity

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

/-- The directional time constant is the infimum of normalized expected passage times. -/
noncomputable def timeConstantAt (x : ι → ℤ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : 0 < n), meanPassageTime ν (n • x) / n

/-- The formula for the time constant along a lattice direction. -/
theorem timeConstantAt_def (x : ι → ℤ) :
    timeConstantAt ν x = ⨅ (n : ℕ) (_ : 0 < n), meanPassageTime ν (n • x) / n :=
  (rfl)

/-- The mean passage time across an edge is at most the mean weight `E τ`. -/
theorem meanPassageTime_single_le (ν : Measure ℝ≥0) (i : ι) :
    meanPassageTime ν (Pi.single i 1) ≤ ∫⁻ t, (t : ℝ≥0∞) ∂ν := by
  rw [meanPassageTime_def]
  -- Unless `ν` is a probability measure, the law of the weights is `0`.
  by_cases hν : IsProbabilityMeasure ν
  swap
  · rw [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      fun h ↦ hν (h (i, 0)), lintegral_zero_measure]
    exact zero_le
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
    {z : ι → ℤ} (hz : meanPassageTime ν z < ∞) (n : ℕ) :
    Integrable (fun τ ↦ (passageTime τ 0 (n • z) : ℝ))
      (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  set μ := Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν
  have hf := isSubadditiveProcess_passageTime μ z
  have hf1 : Integrable (fun τ ↦ (passageTime τ 0 (1 • z) : ℝ)) μ := by
    refine ⟨hf.aestronglyMeasurable 1 one_pos, hasFiniteIntegral_iff_ofNNReal.2 ?_⟩
    simpa only [one_smul, meanPassageTime_def] using hz
  exact hf.integrable_of_ae_le (measurePreserving_translateWeights ν z)
    (hf1.congr (.of_forall fun τ ↦ (max_eq_left (NNReal.coe_nonneg _)).symm))
    (integrable_zero _ _ μ) hn (.of_forall fun τ ↦ NNReal.coe_nonneg _)

/-- **Convergence of the passage times along a direction.** For i.i.d. edge weights of law `ν` on
a lattice with countably many directions, if `E T(0, z) < ∞` then `inf_{n ≥ 1} E T(0, n z) / n` is
finite and `T(0, n z) / n` converges to it almost surely. -/
theorem tendsto_passageTime_nsmul_div [Countable ι] (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    {z : ι → ℤ} (hz : meanPassageTime ν z < ∞) :
    timeConstantAt ν z < ∞ ∧
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν),
      Tendsto (fun n : ℕ ↦ (passageTime τ 0 (n • z) : ℝ≥0∞) / n) atTop
        (𝓝 (timeConstantAt ν z)) := by
  simp only [timeConstantAt_def, meanPassageTime_def]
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
  let e := (Equiv.refl ι).prodCongr (Equiv.addRight x)
  rw [← lintegral_infinitePi_comp_equiv (fun _ ↦ ν) e (fun τ ↦ (passageTime τ 0 y : ℝ≥0∞))]
  refine lintegral_congr fun τ ↦ ?_
  have he : τ ∘ e = translateWeights x τ := by
    funext a
    rw [translateWeights_apply]
    rfl
  rw [he, passageTime_translate, zero_add, add_comm y x]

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

/-- For countable `ι`, the normalized means along a direction of finite mean passage time
converge to the finite directional time constant. -/
theorem tendsto_meanPassageTime_nsmul_div [Countable ι] {x : ι → ℤ}
    (hx : meanPassageTime ν x < ∞) :
    timeConstantAt ν x < ∞ ∧
      Tendsto (fun n : ℕ ↦ meanPassageTime ν (n • x) / n) atTop (𝓝 (timeConstantAt ν x)) := by
  refine ⟨(timeConstantAt_le_meanPassageTime ν x).trans_lt hx, ?_⟩
  have hu (m n : ℕ) : meanPassageTime ν ((m + n) • x) ≤
      meanPassageTime ν (m • x) + meanPassageTime ν (n • x) := by
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    by_cases h : ∃ p, pathEnd 0 p = x
    · rw [add_smul]
      exact meanPassageTime_add_le_of_exists_pathEnd ν
        ((exists_pathEnd_zero_nsmul_iff hm.ne').2 h) _
    · rw [meanPassageTime_eq_zero_of_not_exists_pathEnd ν
        (mt (exists_pathEnd_zero_nsmul_iff (by omega : m + n ≠ 0)).1 h)]
      exact zero_le
  have ht := tendsto_div_ennreal_of_subadditive (u := fun n ↦ meanPassageTime ν (n • x))
    hu (by simpa only [one_smul] using hx.ne)
  simp only [timeConstantAt_def, ← Nat.succ_le_iff, iInf_ge_eq_iInf_nat_add]
  simpa only [Nat.cast_succ] using ht

/-- For countable `ι`, the mean cost of a multiple is at most that multiple of the mean cost. -/
theorem meanPassageTime_nsmul_le [Countable ι] (k : ℕ) (x : ι → ℤ) :
    meanPassageTime ν (k • x) ≤ k * meanPassageTime ν x := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hx : ∃ p, pathEnd 0 p = x
    · rw [succ_nsmul', Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
      exact (meanPassageTime_add_le_of_exists_pathEnd ν hx _).trans (add_le_add_right ih _)
    · have h := mt (exists_pathEnd_zero_nsmul_iff (Nat.succ_ne_zero k)).1 hx
      exact (meanPassageTime_eq_zero_of_not_exists_pathEnd ν h).trans_le zero_le

/-- For countable `ι`, passing from `n` to the multiple `k n` does not increase the normalized
mean passage time: `E T(0, k n x) / (k n) ≤ E T(0, n x) / n`. -/
theorem meanPassageTime_nsmul_div_le [Countable ι] (x : ι → ℤ) (k : ℕ)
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
  have hmx := (exists_pathEnd_zero_nsmul_iff (Nat.mul_pos hm hn).ne').2 hx
  refine (timeConstantAt_le_div ν _ (Nat.mul_pos hm hn)).trans ?_
  rw [smul_add]
  refine (ENNReal.div_le_div_right
    (meanPassageTime_add_le_of_exists_pathEnd ν hmx _) _).trans ?_
  rw [ENNReal.add_div]
  exact add_le_add (meanPassageTime_nsmul_div_le ν x m n)
    (by rw [Nat.mul_comm m n]; exact meanPassageTime_nsmul_div_le ν y n m)

/-- On a finite-dimensional lattice the directional time constant is subadditive without
a moment assumption. For countable `ι`, see `timeConstantAt_add_le_of_exists_pathEnd`. -/
theorem timeConstantAt_add_le [Finite ι] (x y : ι → ℤ) :
    timeConstantAt ν (x + y) ≤ timeConstantAt ν x + timeConstantAt ν y :=
  timeConstantAt_add_le_of_exists_pathEnd ν (exists_pathEnd_eq 0 x) y

/-- For countable `ι`, the directional time constant is homogeneous under natural-number
scaling, including the zero scalar. -/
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

/-- For countable `ι`, the directional time constant is homogeneous under integer scaling:
`μ(k x) = |k| μ(x)`. -/
@[simp↓]
theorem timeConstantAt_zsmul [Countable ι] (k : ℤ) (x : ι → ℤ) :
    timeConstantAt ν (k • x) = k.natAbs * timeConstantAt ν x := by
  rcases Int.natAbs_eq k with h | h <;> rw [h]
  · rw [natCast_zsmul, timeConstantAt_nsmul, Int.natAbs_natCast]
  · rw [neg_smul, timeConstantAt_neg, natCast_zsmul, timeConstantAt_nsmul, Int.natAbs_neg,
      Int.natAbs_natCast]

/-- On a finite-dimensional lattice, the directional time constant is at most the combination of
the axial constants with the absolute values of the coordinates as coefficients:
`μ(x) ≤ ∑ᵢ |xᵢ| μ(eᵢ)`. -/
theorem timeConstantAt_le_sum_natAbs_mul [Fintype ι] (x : ι → ℤ) :
    timeConstantAt ν x ≤ ∑ i, (x i).natAbs * timeConstantAt ν (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  refine (Finset.le_sum_of_subadditive _ (timeConstantAt_zero ν).le (timeConstantAt_add_le ν) _
    _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hi : (Pi.single i (x i) : ι → ℤ) = x i • Pi.single i 1 := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [hi, timeConstantAt_zsmul]

/-- **The `ℓ¹` bound on the directional time constant.** On a finite-dimensional lattice,
`μ(x) ≤ ‖x‖₁ E τ`, where `‖x‖₁ = ∑ᵢ |xᵢ|`. -/
theorem timeConstantAt_le_sum_natAbs_mul_lintegral [Fintype ι] (x : ι → ℤ) :
    timeConstantAt ν x ≤ (∑ i, (x i).natAbs : ℕ) * ∫⁻ t, (t : ℝ≥0∞) ∂ν := by
  refine (timeConstantAt_le_sum_natAbs_mul ν x).trans ?_
  rw [Nat.cast_sum, Finset.sum_mul]
  gcongr with i
  exact (timeConstantAt_le_meanPassageTime ν _).trans (meanPassageTime_single_le ν i)

/-- Equivalences of axis types preserve mean passage times. -/
@[simp]
theorem meanPassageTime_comp_equiv {κ : Type*} [DecidableEq κ] (σ : κ ≃ ι) (x : ι → ℤ) :
    meanPassageTime ν (x ∘ σ) = meanPassageTime ν x := by
  let e := σ.symm.prodCongr (σ.symm.arrowCongr (Equiv.refl ℤ))
  rw [meanPassageTime_def, meanPassageTime_def,
    ← lintegral_infinitePi_comp_equiv (fun _ ↦ ν) e (fun τ ↦ (passageTime τ 0 x : ℝ≥0∞))]
  refine lintegral_congr fun τ ↦ ?_
  have h := passageTime_comp_equiv τ σ 0 x
  rw [Pi.zero_comp] at h
  simpa only [Function.comp_def, e, Equiv.prodCongr_apply, Prod.map,
    Equiv.arrowCongr_refl_right_apply, Equiv.symm_symm] using congrArg ENNReal.ofNNReal h

/-- For countable `ι`, finite mean passage time along one axis implies finite mean in
every direction. -/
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

/-- Sign changes of the coordinates preserve mean passage times: they reflect the edges, which
preserves the law of i.i.d. weights. -/
@[simp]
theorem meanPassageTime_smul (s : ι → ℤˣ) (x : ι → ℤ) :
    meanPassageTime ν (s • x) = meanPassageTime ν x := by
  rw [meanPassageTime_def, meanPassageTime_def,
    ← lintegral_infinitePi_comp_equiv (fun _ ↦ ν) ((reflectEdge_involutive s).toPerm _)
      (fun τ ↦ (passageTime τ 0 x : ℝ≥0∞))]
  refine lintegral_congr fun τ ↦ ?_
  rw [Function.Involutive.coe_toPerm, ← passageTime_smul, smul_zero]

/-- The directional constant is invariant under sign changes of the coordinates. -/
@[simp]
theorem timeConstantAt_smul (s : ι → ℤˣ) (x : ι → ℤ) :
    timeConstantAt ν (s • x) = timeConstantAt ν x := by
  simp only [timeConstantAt_def, smul_comm _ s, meanPassageTime_smul]

/-- **Convergence of the passage times along a direction in `L¹`.** For i.i.d. edge weights of law
`ν` on a lattice with countably many directions, if `E T(0, z) < ∞` then `T(0, n z) / n` converges
in `L¹` to the finite constant `inf_{n ≥ 1} E T(0, n z) / n`. -/
theorem tendsto_eLpNorm_passageTime_nsmul_div_sub [Countable ι] (ν : Measure ℝ≥0) {z : ι → ℤ}
    (hz : meanPassageTime ν z < ∞) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun τ ↦ (passageTime τ 0 (n • z) : ℝ) / n -
      (timeConstantAt ν z).toReal) 1 (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)) atTop
      (𝓝 0) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [timeConstantAt_zero]
  -- Unless `ν` is a probability measure, the law of the weights is `0`.
  by_cases hν : IsProbabilityMeasure ν
  swap
  · obtain ⟨i, -⟩ := Function.ne_iff.1 hz0
    rw [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ι × (ι → ℤ) ↦ ν) fun h ↦ hν (h (i, 0))]
    simp
  set μ := Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν
  have hf := isSubadditiveProcess_passageTime μ z
  have hint (n : ℕ) (_ : 0 < n) := integrable_passageTime_nsmul ν hz n
  have hγ : ⊥ < subadditiveRate μ fun n τ ↦ (passageTime τ 0 (n • z) : ℝ) :=
    EReal.bot_lt_zero.trans_le
      (subadditiveRate_nonneg fun _ _ ↦ .of_forall fun _ ↦ NNReal.coe_nonneg _)
  obtain ⟨g, -, -, hg_lim, hL1, -⟩ :=
    hf.exists_tendsto_integral_abs_sub_and_integral_eq_subadditiveRate
      (measurePreserving_translateWeights ν z) hint hγ
  obtain ⟨hfin, hae⟩ := tendsto_passageTime_nsmul_div ν hz
  -- Kingman's `L¹` limit `g` is almost surely the almost sure limit, the time constant.
  have hg : g =ᵐ[μ] fun _ ↦ (timeConstantAt ν z).toReal := by
    filter_upwards [hg_lim, hae] with τ hgτ hτ
    refine tendsto_nhds_unique hgτ (((ENNReal.tendsto_toReal hfin.ne).comp hτ).congr fun n ↦ ?_)
    rw [Function.comp_apply, ENNReal.toReal_div, ENNReal.coe_toReal, ENNReal.toReal_natCast]
  have hL1' := (ENNReal.continuous_ofReal.tendsto 0).comp hL1
  rw [ENNReal.ofReal_zero] at hL1'
  refine hL1'.congr fun n ↦ ?_
  have hc : (fun τ ↦ |(passageTime τ 0 (n • z) : ℝ) / n - g τ|) =ᵐ[μ]
      fun τ ↦ ‖(passageTime τ 0 (n • z) : ℝ) / n - (timeConstantAt ν z).toReal‖ :=
    hg.mono fun τ hτ ↦ by simp only [hτ, Real.norm_eq_abs]
  have hi : Integrable (fun τ ↦ (passageTime τ 0 (n • z) : ℝ) / n - (timeConstantAt ν z).toReal)
      μ := ((integrable_passageTime_nsmul ν hz n).div_const _).sub (integrable_const _)
  rw [Function.comp_apply, integral_congr_ae hc,
    eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ofReal_integral_norm_eq_lintegral_eNorm hi]

/-! ### The time constant -/

section TimeConstant

variable {d : ℕ} [NeZero d]

/-- The time constant of first-passage percolation on `ℤ^d` along the first axis, for i.i.d. edge
weights of law `ν`: `inf_{n ≥ 1} E T(0, n e₀) / n`, in `ℝ≥0∞`. -/
noncomputable def timeConstant (ν : Measure ℝ≥0) : ℝ≥0∞ :=
  timeConstantAt ν (Pi.single (0 : Fin d) 1)

/-- Unfolding `timeConstant`. -/
theorem timeConstant_def (ν : Measure ℝ≥0) :
    timeConstant (d := d) ν = timeConstantAt ν (Pi.single (0 : Fin d) 1) :=
  (rfl)

/-- The directional constant along any coordinate axis equals the axial time constant. -/
@[simp]
theorem timeConstantAt_single (ν : Measure ℝ≥0) (i : Fin d) :
    timeConstantAt ν (Pi.single i 1) = timeConstant (d := d) ν := by
  have h := timeConstantAt_comp_equiv ν (Equiv.swap 0 i) (Pi.single 0 1)
  rw [Pi.single_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_left] at h
  exact h

/-- On `ℤ^d`, the directional time constant is at most `‖x‖₁` times the time constant:
`μ(x) ≤ ‖x‖₁ μ(e₀)`. -/
theorem timeConstantAt_le_sum_natAbs_mul_timeConstant (ν : Measure ℝ≥0) (x : Fin d → ℤ) :
    timeConstantAt ν x ≤ (∑ i, (x i).natAbs : ℕ) * timeConstant (d := d) ν := by
  simpa only [timeConstantAt_single, ← Finset.sum_mul, Nat.cast_sum] using
    timeConstantAt_le_sum_natAbs_mul ν x

/-- For constant weights `c`, the time constant is `c`. -/
@[simp]
theorem timeConstant_dirac (c : ℝ≥0) : timeConstant (d := d) (Measure.dirac c) = c := by
  simp only [timeConstant_def, timeConstantAt_def, meanPassageTime_def,
    Measure.infinitePi_dirac (fun _ ↦ c)]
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
  simp only [timeConstant_def, timeConstantAt_def, meanPassageTime_def]
  exact iInf_lintegral_div_eq_ofReal_toReal_subadditiveRate hint

/-- **The time constant of first-passage percolation.** For i.i.d. edge weights of law `ν` on
`ℤ^d` with `E T(0, e₀) < ∞`, the time constant is finite and `T(0, n e₀) / n` converges to it
almost surely. -/
theorem tendsto_passageTime_div (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hν : meanPassageTime ν (Pi.single (0 : Fin d) 1) < ∞) :
    timeConstant (d := d) ν < ∞ ∧
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν),
      Tendsto (fun n : ℕ ↦ (passageTime τ 0 (n • Pi.single 0 1) : ℝ≥0∞) / n) atTop
        (𝓝 (timeConstant (d := d) ν)) := by
  simpa only [timeConstantAt_single] using tendsto_passageTime_nsmul_div ν hν

/-- **Convergence of the passage times to the time constant in `L¹`.** For i.i.d. edge weights of
law `ν` on `ℤ^d` with `E T(0, e₀) < ∞`, `T(0, n e₀) / n` converges in `L¹` to the time constant. -/
theorem tendsto_eLpNorm_passageTime_div_sub (ν : Measure ℝ≥0)
    (hν : meanPassageTime ν (Pi.single (0 : Fin d) 1) < ∞) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun τ ↦ (passageTime τ 0 (n • Pi.single 0 1) : ℝ) / n -
      (timeConstant (d := d) ν).toReal) 1
      (Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν)) atTop (𝓝 0) := by
  simpa only [timeConstantAt_single] using tendsto_eLpNorm_passageTime_nsmul_div_sub ν hν

/-- **The time constant under a first moment.** If the edge weights have finite mean, the time
constant is finite and `T(0, n e₀) / n` converges to it almost surely. -/
theorem tendsto_passageTime_div_of_lintegral_lt_top (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hν : ∫⁻ t, (t : ℝ≥0∞) ∂ν < ∞) :
    timeConstant (d := d) ν < ∞ ∧
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν),
      Tendsto (fun n : ℕ ↦ (passageTime τ 0 (n • Pi.single 0 1) : ℝ≥0∞) / n) atTop
        (𝓝 (timeConstant (d := d) ν)) :=
  tendsto_passageTime_div ν ((meanPassageTime_single_le ν 0).trans_lt hν)

end TimeConstant

end TauCeti.FirstPassage
