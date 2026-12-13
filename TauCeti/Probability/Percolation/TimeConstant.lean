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
import TauCeti.Probability.Ergodic.Bernoulli.Action
import TauCeti.Probability.Ergodic.Kingman
import TauCeti.Probability.ProductMeasure

/-!
# First-passage percolation: the time constant

Let the edges of the lattice `ι → ℤ` (for `ι = Fin d`, the lattice `ℤ^d`) carry i.i.d. weights
of law `ν` on `ℝ≥0`, that is, let `τ` have the law `ν^{⊗E}` on the edge set
`E = ι × (ι → ℤ)`. Write `T(x, y)` for the first-passage time and `eᵢ` for the `i`-th unit vector.
The sequence `n ↦ T(0, n eᵢ)` is a subadditive process over the translation of the weights by
`eᵢ`, which preserves `ν^{⊗E}` and is ergodic, since its powers move every finite set of edges off
every finite set. If `E T(0, eᵢ) < ∞`, Kingman's subadditive ergodic theorem gives the almost sure
convergence of `T(0, n eᵢ) / n` to the constant `inf_{n ≥ 1} E T(0, n eᵢ) / n`, the time constant.

## Main definitions

* `TauCeti.FirstPassage.translateWeights z`: the translation of the edge weights by `z`.
* `TauCeti.FirstPassage.timeConstant ν`: the time constant `inf_{n ≥ 1} E T(0, n e₀) / n` of
  `ℤ^d` along the first axis, in `ℝ≥0∞`.

## Main results

* `TauCeti.FirstPassage.measurable_passageTime`: the passage time is a measurable function of the
  weights.
* `TauCeti.FirstPassage.ergodic_translateWeights_infinitePi`: the translation of i.i.d. weights
  by a unit vector is ergodic.
* `TauCeti.FirstPassage.isSubadditiveProcess_passageTime`: `n ↦ T(0, n eᵢ)` is a subadditive
  process over that translation.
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

open MeasureTheory Filter Set TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace TauCeti.FirstPassage

variable {ι : Type*}

/-! ### The translation of the weights -/

/-- The translation of edge weights by `z`: the weight of the edge `(i, x)` becomes that of the
edge `(i, x + z)`. -/
def translateWeights (z : ι → ℤ) (τ : ι × (ι → ℤ) → ℝ≥0) : ι × (ι → ℤ) → ℝ≥0 :=
  fun e ↦ τ (e.1, e.2 + z)

/-- Unfolding `translateWeights`. -/
@[simp]
theorem translateWeights_apply (z : ι → ℤ) (τ : ι × (ι → ℤ) → ℝ≥0) (e : ι × (ι → ℤ)) :
    translateWeights z τ e = τ (e.1, e.2 + z) :=
  (rfl)

/-- The translation of the weights by `z` preserves the law of i.i.d. weights. -/
theorem measurePreserving_translateWeights (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (z : ι → ℤ) :
    MeasurePreserving (translateWeights z) (Measure.infinitePi fun _ ↦ ν)
      (Measure.infinitePi fun _ ↦ ν) :=
  -- `translateWeights z` reindexes the coordinates along the injective map `(i, x) ↦ (i, x + z)`.
  measurePreserving_infinitePi_comp_of_injective (fun _ ↦ ν)
    (f := fun e : ι × (ι → ℤ) ↦ (e.1, e.2 + z)) fun e e' h ↦ by simpa [Prod.ext_iff] using h

/-- Translating the weights by `0` leaves them unchanged. -/
@[simp]
theorem translateWeights_zero : translateWeights (0 : ι → ℤ) = id := by
  funext τ e
  simp

/-- Translating the weights by `z` and then by `w` is translating them by `w + z`. -/
theorem translateWeights_translateWeights (z w : ι → ℤ) (τ : ι × (ι → ℤ) → ℝ≥0) :
    translateWeights w (translateWeights z τ) = translateWeights (w + z) τ := by
  funext e
  simp only [translateWeights_apply, add_assoc]

/-- The translations of the weights by the multiples of `v` are the iterates of the translation
by `v`. -/
theorem iterate_translateWeights (v : ι → ℤ) (m : ℕ) :
    (translateWeights v)^[m] = translateWeights (m • v) := by
  induction m with
  | zero => funext τ e; simp
  | succ m ih =>
    funext τ
    rw [Function.iterate_succ_apply', ih, translateWeights_translateWeights, succ_nsmul']

/-- A set of weights invariant under the translation by `v` is invariant under the translation by
every integer multiple of `v`. -/
theorem preimage_translateWeights_zsmul_eq {s : Set (ι × (ι → ℤ) → ℝ≥0)} {v : ι → ℤ}
    (h : translateWeights v ⁻¹' s = s) (k : ℤ) : translateWeights (k • v) ⁻¹' s = s := by
  have hnat (n : ℕ) : translateWeights ((n : ℤ) • v) ⁻¹' s = s := by
    rw [natCast_zsmul, ← iterate_translateWeights, Set.preimage_iterate_eq]
    exact Function.iterate_fixed h n
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact hnat n
  -- The translation by `-n v` undoes the translation by `n v`.
  conv_lhs => rw [← hnat n]
  rw [← preimage_comp]
  convert preimage_id (s := s)
  funext τ
  simp [translateWeights_translateWeights]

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

/-- The passage time across one edge is at most the weight of that edge. -/
theorem passageTime_le_apply (τ : ι × (ι → ℤ) → ℝ≥0) (x : ι → ℤ) (i : ι) :
    passageTime τ x (x + Pi.single i 1) ≤ τ (i, x) :=
  (passageTime_le_pathWeight (p := [(i, true)]) (by simp)).trans_eq (by simp)

/-- **The translation of i.i.d. weights is ergodic.** On a lattice with finitely many directions,
the translation of i.i.d. weights by a unit vector `eᵢ` is ergodic: its powers move every finite
set of edges off every finite set of edges, so an invariant event is null or conull by the
zero-one law for Bernoulli actions (`TauCeti.Probability.eventuallyEmptyOrUniv_infinitePi_const`).
-/
theorem ergodic_translateWeights_infinitePi [Finite ι] (ν : Measure ℝ≥0)
    [IsProbabilityMeasure ν] (i : ι) :
    Ergodic (translateWeights (Pi.single i 1)) (Measure.infinitePi fun _ ↦ ν) := by
  have := Fintype.ofFinite ι
  refine Ergodic.of_preimage_eq (measurePreserving_translateWeights ν _) fun s hs hinv ↦ ?_
  -- `Multiplicative ℤ` acts on the edges by the translations along `eᵢ`.
  let _ : MulAction (Multiplicative ℤ) (ι × (ι → ℤ)) :=
    { smul g e := (e.1, e.2 + Multiplicative.toAdd g • Pi.single i 1)
      -- The action of `1` is the translation by `0`.
      one_smul e := Prod.ext rfl (by change e.2 + Multiplicative.toAdd 1 • _ = e.2; simp)
      -- The action of `g h` is the translation by `(toAdd g + toAdd h) eᵢ`.
      mul_smul g h e := Prod.ext rfl (by
        change e.2 + Multiplicative.toAdd (g * h) • _ = (e.2 + Multiplicative.toAdd h • _) +
          Multiplicative.toAdd g • _
        simp only [toAdd_mul, add_smul]
        abel) }
  have hsmul (g : Multiplicative ℤ) (e : ι × (ι → ℤ)) :
      g • e = (e.1, e.2 + Multiplicative.toAdd g • Pi.single i 1) := rfl
  refine eventuallyEmptyOrUniv_infinitePi_const (Γ := Multiplicative ℤ) (fun F Λ ↦ ?_)
    hs.nullMeasurableSet fun g ↦ ?_
  · -- Translating far enough along `eᵢ` moves `F` off `Λ`.
    refine ⟨Multiplicative.ofAdd (1 + ∑ e ∈ F, |e.2 i| + ∑ e ∈ Λ, |e.2 i|), fun e he hmem ↦ ?_⟩
    have h₁ := Finset.single_le_sum (f := fun e : ι × (ι → ℤ) ↦ |e.2 i|)
      (fun _ _ ↦ abs_nonneg _) he
    have h₂ := Finset.single_le_sum (f := fun e : ι × (ι → ℤ) ↦ |e.2 i|)
      (fun _ _ ↦ abs_nonneg _) hmem
    simp only [hsmul, toAdd_ofAdd, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one] at h₂
    linarith [neg_abs_le (e.2 i), le_abs_self (e.2 i + (1 + ∑ e ∈ F, |e.2 i| +
      ∑ e ∈ Λ, |e.2 i|))]
  · -- The action of `g` on the weights is the translation by `toAdd g⁻¹ • eᵢ`.
    have hg : (fun (ω : ι × (ι → ℤ) → ℝ≥0) e ↦ ω (g⁻¹ • e)) =
        translateWeights (Multiplicative.toAdd g⁻¹ • Pi.single i 1) :=
      funext fun ω ↦ funext fun e ↦ by rw [hsmul, translateWeights_apply]
    rw [hg, preimage_translateWeights_zsmul_eq hinv]

/-! ### The passage times along an axis form a subadditive process -/

/-- The passage time for the weights translated by `z` from `x` to `y` is the passage time from
`x + z` to `y + z`. -/
theorem passageTime_translateWeights (z x y : ι → ℤ) (τ : ι × (ι → ℤ) → ℝ≥0) :
    passageTime (translateWeights z τ) x y = passageTime τ (x + z) (y + z) :=
  passageTime_translate τ z x y

/-- **The passage times along an axis form a subadditive process.** On a lattice with finitely
many directions, `n ↦ T(0, n eᵢ)` is a subadditive process over the translation of the weights by
`eᵢ`, for every measure on the weights: `T(0, (m + n) eᵢ) ≤ T(0, m eᵢ) + T(m eᵢ, (m + n) eᵢ)` and
the last term is `T(0, n eᵢ)` for the translated weights. -/
theorem isSubadditiveProcess_passageTime [Finite ι] (μ : Measure (ι × (ι → ℤ) → ℝ≥0)) (i : ι) :
    IsSubadditiveProcess μ (translateWeights (Pi.single i 1))
      (fun n τ ↦ (passageTime τ 0 (n • Pi.single i 1) : ℝ)) where
  aestronglyMeasurable n _ :=
    (measurable_passageTime 0 _).coe_nnreal_real.aestronglyMeasurable
  ae_le m n _ _ := .of_forall fun τ ↦ by
    rw [iterate_translateWeights, passageTime_translateWeights, zero_add, ← add_smul, add_comm n]
    exact_mod_cast passageTime_le_add τ 0 (m • Pi.single i 1) ((m + n) • Pi.single i 1)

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
  exact iInf₂_le (f := fun (k : ℕ) (_ : 0 < k) ↦
    (∫⁻ τ, (passageTime τ 0 (k • Pi.single 0 1) : ℝ≥0∞)
      ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν)) / k) n hn

/-- The time constant is at most `E T(0, e₀)`. -/
theorem timeConstant_le_lintegral (ν : Measure ℝ≥0) :
    timeConstant (d := d) ν ≤ ∫⁻ τ, (passageTime τ 0 (Pi.single 0 1) : ℝ≥0∞)
      ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν) := by
  simpa using timeConstant_le_div (d := d) ν one_pos

/-- For constant weights `c`, the time constant is `c`. -/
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
  set μ := Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν
  set f : ℕ → (Fin d × (Fin d → ℤ) → ℝ≥0) → ℝ := fun n τ ↦ passageTime τ 0 (n • Pi.single 0 1)
  -- `E T(0, n e₀) / n = ofReal ((∫ f n) / n)` for `n ≥ 1`.
  have hdiv (n : ℕ) (hn : 0 < n) : (∫⁻ τ, (passageTime τ 0 (n • Pi.single 0 1) : ℝ≥0∞) ∂μ) / n =
      ENNReal.ofReal ((∫ τ, f n τ ∂μ) / n) := by
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 hn), ENNReal.ofReal_natCast,
      ofReal_integral_eq_lintegral_ofReal (hint n hn) (.of_forall fun τ ↦ NNReal.coe_nonneg _)]
    simp only [ENNReal.ofReal_coe_nnreal]
  have hnn (n : ℕ) : 0 ≤ (∫ τ, f n τ ∂μ) / n :=
    div_nonneg (integral_nonneg fun τ ↦ NNReal.coe_nonneg _) n.cast_nonneg
  have h0 : 0 ≤ subadditiveRate μ f := subadditiveRate_nonneg fun n τ ↦ NNReal.coe_nonneg _
  have hℓ := coe_toReal_subadditiveRate (EReal.bot_lt_zero.trans_le h0)
  set ℓ := (subadditiveRate μ f).toReal
  rw [timeConstant_def, iInf_congr fun n ↦ iInf_congr fun hn ↦ hdiv n hn]
  refine le_antisymm (not_lt.1 fun h ↦ ?_)
    (le_iInf₂ fun n hn ↦ ENNReal.ofReal_le_ofReal (EReal.coe_le_coe_iff.1
      (hℓ ▸ subadditiveRate_le_div hn)))
  -- Otherwise the infimum `c` exceeds some `(∫ f n) / n`, since `ℓ < c` is their infimum.
  set c := ⨅ (n : ℕ) (_ : 0 < n), ENNReal.ofReal ((∫ τ, f n τ ∂μ) / n)
  have hc : c ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf₂_le 1 one_pos)
  have hℓc := (ENNReal.ofReal_lt_iff_lt_toReal (EReal.coe_nonneg.1 (hℓ ▸ h0)) hc).1 h
  obtain ⟨n, hn, hlt⟩ := subadditiveRate_lt_iff.1 (hℓ ▸ EReal.coe_lt_coe_iff.2 hℓc)
  exact ((ENNReal.ofReal_lt_iff_lt_toReal (hnn n) hc).2 (EReal.coe_lt_coe_iff.1 hlt)).not_ge
    (iInf₂_le n hn)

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
  set μ := Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν
  set f : ℕ → (Fin d × (Fin d → ℤ) → ℝ≥0) → ℝ := fun n τ ↦ passageTime τ 0 (n • Pi.single 0 1)
  have hT := ergodic_translateWeights_infinitePi ν (0 : Fin d)
  have hf := isSubadditiveProcess_passageTime μ (0 : Fin d)
  have hf1 : Integrable (f 1) μ := by
    refine ⟨(hf.aestronglyMeasurable 1 one_pos), ?_⟩
    simpa [HasFiniteIntegral, f, enorm] using hν
  have hint (n : ℕ) (hn : 0 < n) : Integrable (f n) μ :=
    hf.integrable_of_ae_le hT.toMeasurePreserving
      (hf1.congr (.of_forall fun τ ↦ (max_eq_left (NNReal.coe_nonneg _)).symm))
      (integrable_zero _ _ μ) hn (.of_forall fun τ ↦ NNReal.coe_nonneg _)
  refine ⟨(timeConstant_le_lintegral ν).trans_lt hν, ?_⟩
  have hℓ := timeConstant_eq_ofReal_toReal_subadditiveRate ν hint
  have hℓ' := coe_toReal_subadditiveRate (μ := μ) (f := f) (EReal.bot_lt_zero.trans_le
    (subadditiveRate_nonneg fun n τ ↦ NNReal.coe_nonneg _))
  filter_upwards [hf.ae_tendsto_subadditiveRate_of_ergodic hT hint] with τ hτ
  rw [← hℓ'] at hτ
  rw [hℓ]
  refine ((ENNReal.continuous_ofReal.tendsto _).comp (EReal.tendsto_coe.1 hτ)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Function.comp_apply, ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 hn), ENNReal.ofReal_natCast,
    ENNReal.ofReal_coe_nnreal]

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
