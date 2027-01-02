/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import TauCeti.Probability.Ergodic.SubadditiveProcess

import Mathlib.Dynamics.Ergodic.Function
import Mathlib.Probability.HasLaw
import TauCeti.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.SpecificLimits.Cesaro.Basic
import TauCeti.Analysis.Subadditive
import TauCeti.Dynamics.BirkhoffSum.Basic
import TauCeti.Dynamics.BirkhoffSum.Integrable
import TauCeti.Dynamics.Ergodic.Conservative
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.MeasureTheory.Integral.Scheffe
import TauCeti.MeasureTheory.Measure.QuasiMeasurePreserving
import TauCeti.Probability.Ergodic.PointwiseErgodic
import TauCeti.Topology.Instances.EReal

/-!
# Kingman's subadditive ergodic theorem

This file proves Kingman's subadditive ergodic theorem in its almost-everywhere, `L¹`, and
ergodic forms for subadditive processes (`TauCeti.IsSubadditiveProcess`). Extending Birkhoff's
pointwise ergodic theorem from additive Birkhoff sums to subadditive sequences, it underpins the
Furstenberg–Kesten theorem, Lyapunov exponents of linear cocycles, and other subadditive limit
theorems. Almost-everywhere convergence assumes only integrability of the positive part
`max (f 1 ·) 0` (so the limit may take the value `⊥`); `L¹` convergence and the integral identity
assume `Integrable (f n) μ` for all `n > 0` together with `⊥ < subadditiveRate μ f`; and the
ergodic identification assumes `Integrable (f n) μ` for all `n > 0`, giving the normalized limit
`subadditiveRate μ f / (μ.real Set.univ : EReal)` on a general finite measure space (or
`subadditiveRate μ f` directly under `[IsZeroOrProbabilityMeasure μ]`).

## Main results

* `TauCeti.IsSubadditiveProcess.exists_ae_tendsto`: on a finite measure space
  (`[IsFiniteMeasure μ]`), for a measure-preserving map `T` and a subadditive process with
  `max (f 1 ·) 0` integrable, `f n / n` converges almost everywhere in `EReal` to an almost
  everywhere `T`-invariant limit `g` satisfying `g ≠ ⊤` almost everywhere with integrable positive
  part.
* `TauCeti.IsSubadditiveProcess.exists_tendsto_integral_abs_sub_and_integral_eq_subadditiveRate`:
  on a finite measure space (`[IsFiniteMeasure μ]`), for a measure-preserving map `T` and a
  subadditive process with `f n` integrable for all `n > 0` and `⊥ < subadditiveRate μ f`,
  `f n / n` converges almost everywhere and in `L¹` to a real-valued integrable almost everywhere
  `T`-invariant limit `g` with `∫ g = subadditiveRate μ f`.
* `TauCeti.IsSubadditiveProcess.ae_tendsto_subadditiveRate_div_measureReal_univ_of_ergodic`: on a
  finite measure space (`[IsFiniteMeasure μ]`), for an ergodic map `T` and a subadditive process
  with `f n` integrable for all `n > 0`, `f n / n → subadditiveRate μ f / (μ.real Set.univ : EReal)`
  almost everywhere in `EReal`.
* `TauCeti.IsSubadditiveProcess.ae_tendsto_subadditiveRate_of_ergodic`: on a zero or probability
  measure space (`[IsZeroOrProbabilityMeasure μ]`), for an ergodic map `T` and a subadditive
  process with `f n` integrable for all `n > 0`, `f n / n → subadditiveRate μ f` almost everywhere
  in `EReal`.
* `TauCeti.IsSubadditiveProcess.tendsto_eLpNorm_sub_subadditiveRate_of_ergodic`: if moreover
  `⊥ < subadditiveRate μ f`, then `f n / n` converges in `L¹` to the constant
  `subadditiveRate μ f`.

## References

* J. M. Steele, Kingman's subadditive ergodic theorem, Ann. Inst. Henri Poincaré Probab. Statist.
  **25**(1) (1989), 93–98 (followed for the almost-everywhere convergence proof).
* M. Viana, Lectures on Lyapunov Exponents, Cambridge University Press, 2014, Ch. 3.
* O. Kallenberg, Foundations of Modern Probability, 3rd ed., Springer, 2021, Thm. 25.20.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace TauCeti

section Kingman

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}

/-! ### Liminf, limsup, and orbit invariance -/

private abbrev posPartOne (f : ℕ → Ω → ℝ) (x : Ω) : ℝ :=
  max (f 1 x) 0

private abbrev fLiminf (f : ℕ → Ω → ℝ) (x : Ω) : EReal :=
  liminf (fun n : ℕ ↦ ((f n x / n : ℝ) : EReal)) atTop

private abbrev fLiminfReal (f : ℕ → Ω → ℝ) (x : Ω) : ℝ :=
  (fLiminf f x).toReal

private abbrev fLimsup (f : ℕ → Ω → ℝ) (x : Ω) : EReal :=
  limsup (fun n : ℕ ↦ ((f n x / n : ℝ) : EReal)) atTop

private lemma aestronglyMeasurable_div_natCast {f : ℕ → Ω → ℝ}
    (hf : ∀ n, 0 < n → AEStronglyMeasurable (f n) μ) (n : ℕ) :
    AEStronglyMeasurable (fun x ↦ f n x / n) μ :=
  (Nat.eq_zero_or_pos n).elim
    (fun h0 ↦ by subst h0; simpa only [Nat.cast_zero, div_zero] using aestronglyMeasurable_const)
    fun hn ↦ by simpa only [div_eq_mul_inv] using (hf n hn).mul_const ((n : ℝ)⁻¹)

private lemma integrable_div_natCast {f : ℕ → Ω → ℝ}
    (hint : ∀ n, 0 < n → Integrable (f n) μ) (n : ℕ) :
    Integrable (fun x ↦ f n x / n) μ :=
  (Nat.eq_zero_or_pos n).elim
    (fun h0 ↦ (integrable_zero Ω ℝ μ).congr (ae_of_all _ fun _ ↦ by simp [h0]))
    fun hn ↦ (hint n hn).div_const _

private lemma aemeasurable_fLiminf {f : ℕ → Ω → ℝ}
    (hf : ∀ n, 0 < n → AEStronglyMeasurable (f n) μ) :
    AEMeasurable (fLiminf f) μ :=
  AEMeasurable.liminf fun n ↦ measurable_coe_real_ereal.comp_aemeasurable
    (aestronglyMeasurable_div_natCast hf n).aemeasurable

private lemma aemeasurable_fLimsup {f : ℕ → Ω → ℝ}
    (hf : ∀ n, 0 < n → AEStronglyMeasurable (f n) μ) :
    AEMeasurable (fLimsup f) μ :=
  AEMeasurable.limsup fun n ↦ measurable_coe_real_ereal.comp_aemeasurable
    (aestronglyMeasurable_div_natCast hf n).aemeasurable

private lemma ae_fLiminf_le_comp {f : ℕ → Ω → ℝ}
    (hf : ∀ n, 0 < n → ∀ᵐ x ∂μ, f (1 + n) x ≤ f 1 x + f n (T x)) :
    ∀ᵐ x ∂μ, fLiminf f x ≤ fLiminf f (T x) := by
  filter_upwards [(ae_ball_iff (Set.to_countable (Set.Ioi (0 : ℕ)))).mpr hf] with x hx
  have hle : ∀ᶠ n in atTop, ((f (n + 1) x / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal) ≤
      (((f n (T x) + f 1 x) / ((n : ℝ) + 1) : ℝ) : EReal) :=
    (eventually_gt_atTop 0).mono fun n hn ↦ by
      have h1n := hx n hn
      rw [Nat.add_comm 1 n, add_comm (f 1 x)] at h1n
      rw [Nat.cast_add, Nat.cast_one]
      exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right h1n (by positivity))
  rw [fLiminf, ← liminf_nat_add _ 1]
  exact (liminf_le_liminf hle (by isBoundedDefault) (by isBoundedDefault)).trans_eq
    (EReal.liminf_add_div_natCast_add (fun n ↦ f n (T x)) (f 1 x) 1)

private lemma ae_fLiminf_comp_eq (hT : Conservative T μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) :
    fLiminf f ∘ T =ᵐ[μ] fLiminf f :=
  hT.comp_ae_eq_of_ae_le_comp (aemeasurable_fLiminf hf.aestronglyMeasurable).nullMeasurable
    (ae_fLiminf_le_comp fun n hn ↦ by simpa only [iterate_one] using hf.ae_le 1 n one_pos hn)

/-! ### Upper bound via block Birkhoff averaging -/

private lemma ae_fLimsup_le_condExp_iterate [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hf1 : Integrable (posPartOne f) μ) {m : ℕ} (hm : 0 < m)
    (hfm : Integrable (f m) μ) :
    ∀ᵐ x ∂μ, fLimsup f x ≤
      ((μ[f m | MeasurableSpace.invariants T^[m]] x / m : ℝ) : EReal) := by
  let Φ : Ω → ℝ := birkhoffSum T (posPartOne f) m
  have hΦ : Integrable Φ μ := integrable_birkhoffSum hT hf1
  filter_upwards [hf.ae_le_birkhoffSum_iterate_add_birkhoffSum_mod hm,
    (hT.iterate m).ae_tendsto_birkhoffAverage_condExp hfm,
    (hT.iterate m).ae_tendsto_birkhoffAverage_condExp hΦ] with x hx hbir hbirΦ
  have hmain : Tendsto (fun n : ℕ ↦ birkhoffSum T^[m] (f m) (n / m) x / n) atTop
      (𝓝 (μ[f m | MeasurableSpace.invariants T^[m]] x / m)) := by
    have hbir' : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • birkhoffSum T^[m] (f m) n x) atTop
        (𝓝 (μ[f m | MeasurableSpace.invariants T^[m]] x)) := by
      simpa only [birkhoffAverage] using hbir
    simpa only [smul_eq_mul, inv_mul_eq_div] using tendsto_inv_smul_natDiv m hbir'
  have hrem : Tendsto (fun n : ℕ ↦ Φ (T^[m]^[n / m] x) / n) atTop (𝓝 0) := by
    have hces := tendsto_inv_smul_of_cesaro (u := fun k ↦ Φ (T^[m]^[k] x))
      (by simpa only [birkhoffAverage, birkhoffSum] using hbirΦ)
    simpa only [smul_eq_mul, inv_mul_eq_div, mul_zero] using tendsto_inv_smul_natDiv m hces
  have hrhs : Tendsto
      (fun n : ℕ ↦ (birkhoffSum T^[m] (f m) (n / m) x + Φ (T^[m]^[n / m] x)) / n)
      atTop (𝓝 (μ[f m | MeasurableSpace.invariants T^[m]] x / m)) := by
    simpa only [add_zero, add_div] using hmain.add hrem
  rw [← (EReal.tendsto_coe.mpr hrhs).limsup_eq]
  refine limsup_le_limsup ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    (by isBoundedDefault) (by isBoundedDefault)
  have hmod_le : birkhoffSum T (f 1) (n % m) (T^[m]^[n / m] x) ≤ Φ (T^[m]^[n / m] x) := by
    simp_rw [Φ, birkhoffSum]
    exact (Finset.sum_le_sum fun _ _ ↦ le_max_left _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.mod_lt n hm).le)
        fun _ _ _ ↦ le_max_right _ _)
  exact EReal.coe_le_coe_iff.mpr
    (div_le_div_of_nonneg_right ((hx n hn).trans (add_le_add le_rfl hmod_le)) (Nat.cast_nonneg n))

private lemma ae_fLimsup_le_condExp [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hf1 : Integrable (posPartOne f) μ) :
    ∀ᵐ x ∂μ, fLimsup f x ≤ ((μ[posPartOne f | MeasurableSpace.invariants T] x : ℝ) : EReal) := by
  have hpos : Integrable (posPartOne fun n x ↦ max (f n x) ((0 : ℝ) * n)) μ :=
    hf1.congr (ae_of_all _ fun _ ↦ by simp only [posPartOne, zero_mul, max_assoc, max_self])
  have h1 : Integrable (fun x ↦ max (f 1 x) ((0 : ℝ) * (1 : ℕ))) μ :=
    hf1.congr (ae_of_all _ fun _ ↦ by simp only [posPartOne, zero_mul])
  have hmax : ∀ᵐ x ∂μ, fLimsup (fun n y ↦ max (f n y) ((0 : ℝ) * n)) x ≤
      ((μ[posPartOne f | MeasurableSpace.invariants T] x : ℝ) : EReal) := by
    simpa only [posPartOne, zero_mul, Function.iterate_one, Nat.cast_one, div_one] using
      ae_fLimsup_le_condExp_iterate hT (hf.max_const_mul_natCast 0) hpos one_pos h1
  filter_upwards [hmax] with x hx
  exact (limsup_le_limsup (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr
    (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n)))).trans hx

private lemma ae_fLiminf_le_condExp [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hf1 : Integrable (posPartOne f) μ) :
    ∀ᵐ x ∂μ, fLiminf f x ≤ ((μ[posPartOne f | MeasurableSpace.invariants T] x : ℝ) : EReal) :=
  (ae_fLimsup_le_condExp hT hf hf1).mono fun _ hx ↦ le_trans liminf_le_limsup hx

private lemma ae_fLimsup_ne_top [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hf1 : Integrable (posPartOne f) μ) :
    ∀ᵐ x ∂μ, fLimsup f x ≠ ⊤ :=
  (ae_fLimsup_le_condExp hT hf hf1).mono fun _ hx ↦ (lt_of_le_of_lt hx (EReal.coe_lt_top _)).ne

private lemma integral_fLimsup_le_subadditiveRate [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    (hg_int : Integrable (fun x ↦ (fLimsup f x).toReal) μ)
    (hg_bot : ∀ᵐ x ∂μ, fLimsup f x ≠ ⊥) :
    ((∫ x, (fLimsup f x).toReal ∂μ : ℝ) : EReal) ≤ subadditiveRate μ f := by
  refine le_subadditiveRate_iff.mpr fun m hm ↦ EReal.coe_le_coe_iff.mpr ?_
  refine (integral_mono_ae hg_int (integrable_condExp.div_const _) ?_).trans_eq <| by
    rw [integral_div, integral_condExp (MeasurableSpace.invariants_le T^[m])]
  filter_upwards [ae_fLimsup_le_condExp_iterate hT hf (hint 1 one_pos).pos_part hm (hint m hm),
    hg_bot] with x hx hb
  simpa using EReal.toReal_le_toReal hx hb (EReal.coe_ne_top _)

/-! ### Lower bound via greedy orbit decomposition -/

private abbrev truncGoodSet (f : ℕ → Ω → ℝ) (ψ : Ω → ℝ) (ε : ℝ) (N : ℕ) : Set Ω :=
  {x | ∃ n ∈ Finset.Icc 1 N, f n x ≤ n * (ψ x + ε)}

private noncomputable abbrev truncError (f : ℕ → Ω → ℝ) (ψ : Ω → ℝ) (ε : ℝ) (N : ℕ) : Ω → ℝ :=
  (truncGoodSet f ψ ε N)ᶜ.indicator (fun y ↦ max (f 1 y - (ψ y + ε)) 0)

omit [MeasurableSpace Ω] in
private lemma truncError_nonneg (f : ℕ → Ω → ℝ) (ψ : Ω → ℝ) (ε : ℝ) (N : ℕ) (x : Ω) :
    0 ≤ truncError f ψ ε N x :=
  Set.indicator_nonneg (fun _ _ ↦ le_max_right _ _) _

omit [MeasurableSpace Ω] in
private lemma truncError_le (f : ℕ → Ω → ℝ) (ψ : Ω → ℝ) (ε : ℝ) (N : ℕ) (x : Ω) :
    truncError f ψ ε N x ≤ max (f 1 x - (ψ x + ε)) 0 :=
  Set.indicator_le_self' (fun _ _ ↦ le_max_right _ _) _

private lemma nullMeasurableSet_truncGoodSet {f : ℕ → Ω → ℝ}
    (hf : ∀ n, 0 < n → AEStronglyMeasurable (f n) μ)
    {ψ : Ω → ℝ} (hψm : AEStronglyMeasurable ψ μ) (ε : ℝ) (N : ℕ) :
    NullMeasurableSet (truncGoodSet f ψ ε N) μ := by
  have hset : truncGoodSet f ψ ε N = ⋃ n ∈ Finset.Icc 1 N, {x | f n x ≤ n * (ψ x + ε)} := by
    ext; simp [truncGoodSet]
  rw [hset]
  exact Finset.nullMeasurableSet_biUnion _ fun n hn ↦
    (hf n (Finset.mem_Icc.mp hn).1).nullMeasurableSet_le
      ((hψm.add aestronglyMeasurable_const).const_mul _)

private lemma ae_fLiminf_ne_top [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hf1 : Integrable (posPartOne f) μ) :
    ∀ᵐ x ∂μ, fLiminf f x ≠ ⊤ :=
  (ae_fLimsup_ne_top hT hf hf1).mono fun _ hx ↦ ne_top_of_le_ne_top hx liminf_le_limsup

private lemma ae_coe_le_fLiminf {f : ℕ → Ω → ℝ} {K : ℕ}
    (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x) :
    ∀ᵐ x ∂μ, (-(K : ℝ) : EReal) ≤ fLiminf f x :=
  ((ae_ball_iff (Set.to_countable (Set.Ioi (0 : ℕ)))).mpr fun n hn ↦
    (hK n hn).mono fun x hx ↦
      EReal.coe_le_coe_iff.mpr ((le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr hx)).mono fun _ hx ↦
    le_liminf_of_le (by isBoundedDefault) ((eventually_gt_atTop 0).mono hx)

private lemma ae_coe_le_fLimsup {f : ℕ → Ω → ℝ} {K : ℕ}
    (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x) :
    ∀ᵐ x ∂μ, (-(K : ℝ) : EReal) ≤ fLimsup f x :=
  (ae_coe_le_fLiminf hK).mono fun _ hx ↦ hx.trans liminf_le_limsup

private lemma ae_fLiminf_ne_bot {f : ℕ → Ω → ℝ} {K : ℕ}
    (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x) :
    ∀ᵐ x ∂μ, fLiminf f x ≠ ⊥ :=
  (ae_coe_le_fLiminf hK).mono fun _ hx ↦ (lt_of_lt_of_le (EReal.bot_lt_coe _) hx).ne'

private lemma ae_fLimsup_ne_bot {f : ℕ → Ω → ℝ} {K : ℕ}
    (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x) :
    ∀ᵐ x ∂μ, fLimsup f x ≠ ⊥ :=
  (ae_fLiminf_ne_bot hK).mono fun _ hx ↦ ne_bot_of_le_ne_bot hx liminf_le_limsup

private lemma integrable_of_bddBelow [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hf1 : Integrable (posPartOne f) μ)
    {K : ℕ} (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x) :
    ∀ n, 0 < n → Integrable (f n) μ :=
  fun n hn ↦ hf.integrable_of_ae_le hT hf1 (integrable_const _) hn (hK n hn)

private lemma ae_le_toReal_fLiminf {f : ℕ → Ω → ℝ} {K : ℕ}
    (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x) :
    ∀ᵐ x ∂μ, -(K : ℝ) ≤ fLiminfReal f x := by
  filter_upwards [ae_coe_le_fLiminf hK] with x hl
  rcases eq_or_ne (fLiminf f x) ⊤ with htop | htop
  · rw [fLiminfReal, htop, EReal.toReal_top]
    exact neg_nonpos.mpr (Nat.cast_nonneg K)
  · exact EReal.coe_le_coe_iff.mp (hl.trans (EReal.le_coe_toReal htop))

private lemma integrable_fLiminf_toReal [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hf1 : Integrable (posPartOne f) μ)
    {K : ℕ} (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x) :
    Integrable (fLiminfReal f) μ :=
  (aemeasurable_fLiminf hf.aestronglyMeasurable).integrable_ereal_toReal_of_le_of_le
    (integrable_const (-(K : ℝ)))
    (integrable_condExp (m := MeasurableSpace.invariants T) (f := posPartOne f))
    (ae_coe_le_fLiminf hK) (ae_fLiminf_le_condExp hT hf hf1)

private lemma integrable_fLimsup_toReal [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hf1 : Integrable (posPartOne f) μ)
    {K : ℕ} (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x) :
    Integrable (fun x ↦ (fLimsup f x).toReal) μ :=
  (aemeasurable_fLimsup hf.aestronglyMeasurable).integrable_ereal_toReal_of_le_of_le
    (integrable_const (-(K : ℝ)))
    (integrable_condExp (m := MeasurableSpace.invariants T) (f := posPartOne f))
    (ae_coe_le_fLimsup hK) (ae_fLimsup_le_condExp hT hf hf1)

private lemma ae_orbit_setup (hT : Conservative T μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) :
    (∀ᵐ x ∂μ, ∀ j : ℕ, fLiminfReal f (T^[j] x) = fLiminfReal f x) ∧
    (∀ᵐ x ∂μ, ∀ k m n : ℕ, 0 < m → 0 < n →
      f (m + n) (T^[k] x) ≤ f m (T^[k] x) + f n (T^[k + m] x)) ∧
    (∀ᵐ x ∂μ, ∀ k r : ℕ, 0 < r →
      f r (T^[k] x) ≤ ∑ s ∈ Finset.Ico k (k + r), posPartOne f (T^[s] x)) := by
  have hinv_inf := ae_fLiminf_comp_eq hT hf
  have hψ_orb : ∀ᵐ x ∂μ, ∀ j : ℕ, fLiminfReal f (T^[j] x) = fLiminfReal f x :=
    ae_all_iff.mpr fun j ↦
      (hT.toQuasiMeasurePreserving.comp_iterate_ae_eq (S := id) hinv_inf j).mono fun _ hx ↦
        congrArg EReal.toReal (by simpa only [comp_apply, Function.iterate_id, id_eq] using hx)
  have hsub_orb : ∀ᵐ x ∂μ, ∀ k m : ℕ, 0 < m → ∀ n : ℕ, 0 < n →
      f (m + n) (T^[k] x) ≤ f m (T^[k] x) + f n (T^[k + m] x) :=
    ae_all_iff.mpr fun k ↦ (ae_ball_iff (Set.to_countable (Set.Ioi (0 : ℕ)))).mpr fun m hm ↦
      (ae_ball_iff (Set.to_countable (Set.Ioi (0 : ℕ)))).mpr fun n hn ↦
        ((hT.toQuasiMeasurePreserving.iterate k).ae (hf.ae_le m n hm hn)).mono fun x hx ↦ by
          rw [← iterate_add_apply, Nat.add_comm m k] at hx
          exact hx
  refine ⟨hψ_orb, hsub_orb.mono fun _ hx k m n hm hn ↦ hx k m hm n hn,
    ae_all_iff.mpr fun k ↦ (ae_ball_iff (Set.to_countable (Set.Ioi (0 : ℕ)))).mpr fun r hr ↦
      ((hT.toQuasiMeasurePreserving.iterate k).ae
        (hf.ae_le_birkhoffSum_max_zero hr)).mono fun x hx ↦ ?_⟩
  rw [sum_Ico_iterate_eq_birkhoffSum, Nat.add_sub_cancel_left]
  exact hx

private lemma ae_le_mul_add_birkhoffSum_truncError [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    {K : ℕ} (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x)
    {ε : ℝ} (hε : 0 ≤ ε) (N M : ℕ) (hN : 0 < N) (hM : 0 < M) :
    ∀ᵐ x ∂μ, f M x ≤ (M : ℝ) * (fLiminfReal f x + ε) + N * K +
      birkhoffSum T (truncError f (fLiminfReal f) ε N) M x +
      ∑ s ∈ Finset.Ico (M - N) M, posPartOne f (T^[s] x) := by
  obtain ⟨hψ_orb, hsub_orb, hbir_orb⟩ := ae_orbit_setup hT.conservative hf
  filter_upwards [hψ_orb, hsub_orb, hbir_orb, ae_le_toReal_fLiminf hK] with x hψx hsubx hbirx hbx
  have hh0 : ∀ s, 0 ≤ truncError f (fLiminfReal f) ε N (T^[s] x) :=
    fun _ ↦ truncError_nonneg f (fLiminfReal f) ε N _
  have hstep_ex : ∀ k, ∃ m, 1 ≤ m ∧ m ≤ N ∧ f m (T^[k] x) ≤
      (m : ℝ) * (fLiminfReal f x + ε) + truncError f (fLiminfReal f) ε N (T^[k] x) := fun k ↦ by
    by_cases hex : T^[k] x ∈ truncGoodSet f (fLiminfReal f) ε N
    · obtain ⟨m, hm, hfm⟩ := hex
      rw [hψx k] at hfm
      exact ⟨m, (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2, by linarith [hh0 k]⟩
    · refine ⟨1, le_rfl, hN, ?_⟩
      simp only [truncError, Set.indicator_of_mem (Set.mem_compl hex), hψx k, Nat.cast_one, one_mul]
      linarith [le_max_left (f 1 (T^[k] x) - (fLiminfReal f x + ε)) 0]
  choose t ht1 htN hstep using hstep_ex
  have hgp := le_mul_add_mul_add_sum_add_sum_of_subadditive (F := fun k m ↦ f m (T^[k] x))
    (b := fun s ↦ posPartOne f (T^[s] x)) (h := fun s ↦ truncError f (fLiminfReal f) ε N (T^[s] x))
    (c := fLiminfReal f x + ε) (N := N) (M := M) hsubx (fun k r hr _ ↦ hbirx k r hr)
    (fun _ ↦ le_max_right _ _) hh0 ht1 htN hstep hM
  have hNK : (N : ℝ) * max (-(fLiminfReal f x + ε)) 0 ≤ (N : ℝ) * K :=
    mul_le_mul_of_nonneg_left (max_le (by linarith) (Nat.cast_nonneg K)) (Nat.cast_nonneg N)
  rw [sum_Ico_iterate_eq_birkhoffSum] at hgp
  simp only [Nat.sub_zero, Function.iterate_zero, id_eq] at hgp
  linarith

private lemma integrable_truncError [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    (hf : ∀ n, 0 < n → AEStronglyMeasurable (f n) μ)
    (hf1 : Integrable (posPartOne f) μ)
    {ψ : Ω → ℝ} (hψ_int : Integrable ψ μ) (ε : ℝ) (N : ℕ) :
    Integrable (truncError f ψ ε N) μ :=
  integrable_of_le_of_le
    ((((hf 1 one_pos).sub (hψ_int.aestronglyMeasurable.add aestronglyMeasurable_const)).sup
      aestronglyMeasurable_const).indicator₀
      (nullMeasurableSet_truncGoodSet hf hψ_int.aestronglyMeasurable ε N).compl)
    (ae_of_all _ fun x ↦ truncError_nonneg f ψ ε N x)
    (ae_of_all _ fun y ↦ (truncError_le f ψ ε N y).trans
      (max_le (le_trans (sub_le_sub_right (le_max_left (f 1 y) 0) _) (le_max_left _ _))
        (le_max_right _ _)))
    (integrable_zero _ _ _) (hf1.sub (hψ_int.add (integrable_const ε))).pos_part

private lemma integral_f_le_of_bddBelow [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hf1 : Integrable (posPartOne f) μ)
    {K : ℕ} (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x)
    {ε : ℝ} (hε : 0 ≤ ε) (N M : ℕ) (hN : 0 < N) (hNM : N ≤ M) :
    ∫ x, f M x ∂μ ≤ (M : ℝ) * (∫ x, fLiminfReal f x ∂μ + ε * μ.real univ) +
      N * K * μ.real univ + M * ∫ x, truncError f (fLiminfReal f) ε N x ∂μ +
      N * ∫ x, posPartOne f x ∂μ := by
  have hfM := integrable_of_bddBelow hT hf hf1 hK M (lt_of_lt_of_le hN hNM)
  have hψ_int : Integrable (fLiminfReal f) μ := integrable_fLiminf_toReal hT hf hf1 hK
  have hh_int := integrable_truncError hf.aestronglyMeasurable hf1 hψ_int ε N
  have hbir_h := integrable_birkhoffSum hT hh_int (n := M)
  have htail_eq : (fun x ↦ ∑ s ∈ Finset.Ico (M - N) M, posPartOne f (T^[s] x)) =
      fun x ↦ birkhoffSum T (posPartOne f) N (T^[M - N] x) := by
    ext x
    rw [sum_Ico_iterate_eq_birkhoffSum, Nat.sub_sub_self hNM]
  have hbir_int := integrable_birkhoffSum hT hf1 (n := N)
  have htail_int : Integrable (fun x ↦ birkhoffSum T (posPartOne f) N (T^[M - N] x)) μ :=
    (hT.iterate (M - N)).integrable_comp_of_integrable hbir_int
  have hae := ae_le_mul_add_birkhoffSum_truncError hT hf hK hε N M hN (lt_of_lt_of_le hN hNM)
  simp_rw [congrFun htail_eq] at hae
  have hint_le := integral_mono_ae hfM (by fun_prop) hae
  have hsum : ∫ x, birkhoffSum T (posPartOne f) N (T^[M - N] x) ∂μ =
      (N : ℝ) * ∫ x, posPartOne f x ∂μ := by
    have hc := (hT.iterate (M - N)).hasLaw.integral_comp hbir_int.aestronglyMeasurable
    simpa only [Function.comp_apply, hT.integral_birkhoffSum hf1 N, nsmul_eq_mul] using hc
  have hint_rhs : ∫ x, ((M : ℝ) * (fLiminfReal f x + ε) + N * K +
      birkhoffSum T (truncError f (fLiminfReal f) ε N) M x +
      birkhoffSum T (posPartOne f) N (T^[M - N] x)) ∂μ =
      (M : ℝ) * (∫ x, fLiminfReal f x ∂μ + ε * μ.real univ) + N * K * μ.real univ +
        M * ∫ x, truncError f (fLiminfReal f) ε N x ∂μ + N * ∫ x, posPartOne f x ∂μ := by
    rw [integral_add (by fun_prop) htail_int, integral_add (by fun_prop) hbir_h,
      integral_add (by fun_prop) (integrable_const _)]
    simp only [integral_const_mul, integral_add hψ_int (integrable_const ε), integral_const,
      smul_eq_mul, hT.integral_birkhoffSum hh_int M, nsmul_eq_mul, hsum]
    ring
  linarith

private lemma tendsto_integral_truncError [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hf1 : Integrable (posPartOne f) μ)
    {K : ℕ} (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ ∫ x, truncError f (fLiminfReal f) ε N x ∂μ) atTop (𝓝 0) := by
  have hψ_int : Integrable (fLiminfReal f) μ := integrable_fLiminf_toReal hT hf hf1 hK
  have hlim0 : ∀ᵐ x ∂μ, Tendsto (fun N ↦ truncError f (fLiminfReal f) ε N x) atTop (𝓝 0) := by
    filter_upwards [ae_fLiminf_ne_top hT hf hf1, ae_fLiminf_ne_bot hK] with x htop hbot
    have hlt : fLiminf f x < ((fLiminfReal f x + ε : ℝ) : EReal) := by
      rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff]; dsimp [fLiminfReal]; linarith
    obtain ⟨n, hgn, hn⟩ := ((frequently_lt_of_liminf_lt (by isBoundedDefault) hlt).and_eventually
      (eventually_gt_atTop 0)).exists
    have hgn' : f n x ≤ n * (fLiminfReal f x + ε) :=
      (div_le_iff₀' (Nat.cast_pos.mpr hn)).mp (EReal.coe_lt_coe_iff.mp hgn).le
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun N hN ↦ ?_)
    have hxE : x ∈ truncGoodSet f (fLiminfReal f) ε N := ⟨n, Finset.mem_Icc.mpr ⟨hn, hN⟩, hgn'⟩
    simp [truncError, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hxE)]
  have hbound : ∀ N, ∀ᵐ x ∂μ, ‖truncError f (fLiminfReal f) ε N x‖ ≤ posPartOne f x + K :=
    fun N ↦ by
      filter_upwards [ae_le_toReal_fLiminf hK] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (truncError_nonneg f (fLiminfReal f) ε N x)]
      exact (truncError_le f (fLiminfReal f) ε N x).trans <|
        max_le (by linarith [le_max_left (f 1 x) 0, hx])
          (by linarith [le_max_right (f 1 x) 0, (Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
  simpa using tendsto_integral_of_dominated_convergence _
    (fun N ↦ (integrable_truncError hf.aestronglyMeasurable hf1 hψ_int ε N).aestronglyMeasurable)
    (hf1.add (integrable_const _)) hbound hlim0

private lemma integral_fLiminf_ge_rate [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hf1 : Integrable (posPartOne f) μ)
    {K : ℕ} (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x) :
    subadditiveRate μ f ≤ ((∫ x, fLiminfReal f x ∂μ : ℝ) : EReal) := by
  have hint := integrable_of_bddBelow hT hf hf1 hK
  have hrate_coe := coe_toReal_subadditiveRate
    (bot_lt_subadditiveRate_of_eventually_ae_mul_le (integrable_const (-(K : ℝ)))
      ((eventually_gt_atTop 0).mono hK))
  rw [← hrate_coe, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := δ / (μ.real univ + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hstep : ∀ N : ℕ, 0 < N → (subadditiveRate μ f).toReal ≤
      ∫ x, fLiminfReal f x ∂μ + ε * μ.real univ +
        ∫ x, truncError f (fLiminfReal f) ε N x ∂μ := fun N hN ↦ by
    have hrhs_t : Tendsto (fun M : ℕ ↦ (∫ x, fLiminfReal f x ∂μ + ε * μ.real univ) +
        ((N : ℝ) * K * μ.real univ + (N : ℝ) * ∫ x, posPartOne f x ∂μ) / M +
        ∫ x, truncError f (fLiminfReal f) ε N x ∂μ) atTop
        (𝓝 ((∫ x, fLiminfReal f x ∂μ + ε * μ.real univ) + 0 +
          ∫ x, truncError f (fLiminfReal f) ε N x ∂μ)) :=
      (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)).add tendsto_const_nhds
    refine le_of_tendsto_of_tendsto
      (hf.tendsto_integral_div_of_coe_eq_subadditiveRate hT hint hrate_coe)
      (by simpa only [add_zero] using hrhs_t) ((eventually_ge_atTop N).mono fun M hNM ↦ ?_)
    have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hle := integral_f_le_of_bddBelow hT hf hf1 hK hε.le N M hN hNM
    rw [div_le_iff₀ hM0]
    nlinarith [mul_div_cancel₀
      ((N : ℝ) * K * μ.real univ + (N : ℝ) * ∫ x, posPartOne f x ∂μ) hM0.ne']
  have hadd := (tendsto_const_nhds (x := ∫ x, fLiminfReal f x ∂μ + ε * μ.real univ)).add
    (tendsto_integral_truncError hT hf hf1 hK hε)
  have hlim_N :=
    ge_of_tendsto (by simpa only [add_zero] using hadd) ((eventually_gt_atTop 0).mono hstep)
  have hε_bound : ε * μ.real univ ≤ δ := by
    dsimp [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [le_of_lt hδ]
  linarith

private lemma ae_liminf_eq_limsup_of_bddBelow [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hf1 : Integrable (posPartOne f) μ)
    {K : ℕ} (hK : ∀ n, 0 < n → ∀ᵐ x ∂μ, -(K : ℝ) * n ≤ f n x) :
    fLiminf f =ᵐ[μ] fLimsup f := by
  have hint := integrable_of_bddBelow hT hf hf1 hK
  have hint_inf := integrable_fLiminf_toReal hT hf hf1 hK
  have hint_sup := integrable_fLimsup_toReal hT hf hf1 hK
  have hbot_inf := ae_fLiminf_ne_bot hK
  have htop_inf := ae_fLiminf_ne_top hT hf hf1
  have hbot_sup := ae_fLimsup_ne_bot hK
  have htop_sup := ae_fLimsup_ne_top hT hf hf1
  have hle : fLiminfReal f ≤ᵐ[μ] fun x ↦ (fLimsup f x).toReal := by
    filter_upwards [hbot_inf, htop_sup] with x hb ht
    exact EReal.toReal_le_toReal (liminf_le_limsup : fLiminf f x ≤ fLimsup f x) hb ht
  have hle_int : ∫ x, (fLimsup f x).toReal ∂μ ≤ ∫ x, fLiminfReal f x ∂μ :=
    EReal.coe_le_coe_iff.mp <|
      (integral_fLimsup_le_subadditiveRate hT hf hint hint_sup hbot_sup).trans
        (integral_fLiminf_ge_rate hT hf hf1 hK)
  have hae := (integral_eq_iff_of_ae_le hint_inf hint_sup hle).mp
    (le_antisymm (integral_mono_ae hint_inf hint_sup hle) hle_int)
  filter_upwards [htop_inf, hbot_inf, hbot_sup, htop_sup, hae] with x hti hbi hbs hts hxy
  dsimp only [fLiminfReal] at hxy
  rw [← EReal.coe_toReal hti hbi, ← EReal.coe_toReal hts hbs, hxy]

private lemma coe_max_mul_div_ereal (a c : ℝ) {n : ℕ} (hn : 0 < n) :
    ((max a (c * n) / n : ℝ) : EReal) = (c : EReal) ⊔ ((a / n : ℝ) : EReal) := by
  have hdiv : max a (c * n) / n = max c (a / n) := by
    rw [max_comm, ← max_div_div_right (Nat.cast_nonneg n),
      mul_div_cancel_right₀ c (Nat.cast_ne_zero.mpr hn.ne')]
  rw [hdiv]
  exact EReal.coe_strictMono.monotone.map_max

omit [MeasurableSpace Ω] in
private lemma fLiminf_max_const_mul_natCast (f : ℕ → Ω → ℝ) (c : ℝ) (x : Ω) :
    fLiminf (fun n y ↦ max (f n y) (c * n)) x = max (c : EReal) (fLiminf f x) := by
  have hcon : (fun n : ℕ ↦ ((max (f n x) (c * n) / n : ℝ) : EReal)) =ᶠ[atTop]
      fun n ↦ (c : EReal) ⊔ ((f n x / n : ℝ) : EReal) :=
    (eventually_gt_atTop 0).mono fun n hn ↦ coe_max_mul_div_ereal (f n x) c hn
  rw [fLiminf, liminf_congr hcon, ← sup_liminf]

omit [MeasurableSpace Ω] in
private lemma fLimsup_max_const_mul_natCast (f : ℕ → Ω → ℝ) (c : ℝ) (x : Ω) :
    fLimsup (fun n y ↦ max (f n y) (c * n)) x = max (c : EReal) (fLimsup f x) := by
  have hcon : (fun n : ℕ ↦ ((max (f n x) (c * n) / n : ℝ) : EReal)) =ᶠ[atTop]
      fun n ↦ (c : EReal) ⊔ ((f n x / n : ℝ) : EReal) :=
    (eventually_gt_atTop 0).mono fun n hn ↦ coe_max_mul_div_ereal (f n x) c hn
  rw [fLimsup, limsup_congr hcon, ← sup_limsup]

private lemma ae_fLiminf_eq_fLimsup [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hf1 : Integrable (posPartOne f) μ) :
    fLiminf f =ᵐ[μ] fLimsup f := by
  have htrunc : ∀ K : ℕ, fLiminf (fun n x ↦ max (f n x) (-(K : ℝ) * n)) =ᵐ[μ]
      fLimsup (fun n x ↦ max (f n x) (-(K : ℝ) * n)) := fun K ↦
    ae_liminf_eq_limsup_of_bddBelow hT (hf.max_const_mul_natCast (-(K : ℝ)))
      (hf1.congr (ae_of_all _ fun _ ↦ by simp [posPartOne, max_assoc]))
      (fun _ _ ↦ ae_of_all _ fun _ ↦ le_max_right _ _)
  have hall : ∀ᵐ x ∂μ, ∀ K : ℕ,
      max ((-(K : ℝ) : ℝ) : EReal) (fLiminf f x) = max ((-(K : ℝ) : ℝ) : EReal) (fLimsup f x) :=
    ae_all_iff.mpr fun K ↦ (htrunc K).mono fun x hx ↦ by
      rwa [fLiminf_max_const_mul_natCast, fLimsup_max_const_mul_natCast] at hx
  filter_upwards [hall] with x hx
  refine le_antisymm liminf_le_limsup ?_
  by_contra! hlt
  obtain ⟨q, _, hq2⟩ := EReal.exists_rat_btwn_of_lt hlt
  obtain ⟨K, hK⟩ := exists_nat_gt (-q : ℝ)
  have hK' : ((-(K : ℝ) : ℝ) : EReal) < fLimsup f x :=
    (EReal.coe_lt_coe_iff.mpr (by linarith)).trans hq2
  have hxK := hx K; rw [max_eq_right hK'.le] at hxK; exact (max_lt hK' hlt).ne hxK

/-- **Kingman's subadditive ergodic theorem**, almost everywhere form. On a finite measure space,
for a measure-preserving map `T` and a subadditive process whose positive part `max (f 1 ·) 0` is
integrable, `f n / n` converges almost everywhere in `EReal` to an almost everywhere `T`-invariant
limit `g` that satisfies `g x ≠ ⊤` almost everywhere and has integrable positive part. -/
theorem IsSubadditiveProcess.exists_ae_tendsto [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hf1 : Integrable (fun x ↦ max (f 1 x) 0) μ) :
    ∃ g : Ω → EReal, AEMeasurable g μ ∧ g ∘ T =ᵐ[μ] g ∧ (∀ᵐ x ∂μ, g x ≠ ⊤) ∧
      Integrable (fun x ↦ (max (g x) 0).toReal) μ ∧
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ ((f n x / n : ℝ) : EReal)) atTop (𝓝 (g x)) := by
  have heq := ae_fLiminf_eq_fLimsup hT hf hf1
  have hinv := ae_fLiminf_comp_eq hT.conservative hf
  have htop := ae_fLiminf_ne_top hT hf hf1
  have hpos_int : Integrable (fun x ↦ (max (fLiminf f x) 0).toReal) μ := by
    refine ((aemeasurable_fLiminf hf.aestronglyMeasurable).sup
      aemeasurable_const).integrable_ereal_toReal_of_le_of_le
      (integrable_zero _ _ _)
      (integrable_condExp (m := MeasurableSpace.invariants T) (f := posPartOne f))
      (ae_of_all _ fun _ ↦ by simp) ?_
    filter_upwards [ae_fLiminf_le_condExp hT hf hf1,
      condExp_nonneg (m := MeasurableSpace.invariants T)
        (ae_of_all _ fun x ↦ le_max_right (f 1 x) 0)] with x h1 h2
    exact max_le h1 (EReal.coe_nonneg.mpr h2)
  exact ⟨fLiminf f, aemeasurable_fLiminf hf.aestronglyMeasurable, hinv, htop, hpos_int,
    heq.mono fun _ hx ↦ tendsto_of_le_liminf_of_limsup_le le_rfl hx.ge⟩

/-! ### `L¹` convergence and the ergodic case -/

private abbrev avgSubDiv (T : Ω → Ω) (f : ℕ → Ω → ℝ) (n : ℕ) (x : Ω) : ℝ :=
  birkhoffAverage ℝ T (posPartOne f) n x - f n x / n

private lemma ae_birkhoffAverage_sub_nonneg {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (n : ℕ) : ∀ᵐ x ∂μ, 0 ≤ avgSubDiv T f n x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [avgSubDiv]
  · refine (hf.ae_le_birkhoffSum_max_zero (Nat.pos_of_ne_zero hn)).mono fun x hx ↦ ?_
    have hdiv : f n x / n ≤ birkhoffAverage ℝ T (posPartOne f) n x := by
      simpa [birkhoffAverage, div_eq_inv_mul] using
        div_le_div_of_nonneg_right hx (Nat.cast_nonneg n)
    dsimp only [avgSubDiv]; linarith

private lemma integrable_avgSubDiv (hT : MeasurePreserving T μ μ) {f : ℕ → Ω → ℝ}
    (hint : ∀ n, 0 < n → Integrable (f n) μ) (n : ℕ) :
    Integrable (avgSubDiv T f n) μ :=
  (integrable_birkhoffAverage hT (hint 1 one_pos).pos_part).sub (integrable_div_natCast hint n)

private lemma integral_birkhoffAverage_sub_div (hT : MeasurePreserving T μ μ)
    {φ fn : Ω → ℝ} (hφ : Integrable φ μ) (hfn : Integrable fn μ) {n : ℕ} (hn : n ≠ 0) :
    ∫ x, birkhoffAverage ℝ T φ n x - fn x / n ∂μ = ∫ x, φ x ∂μ - (∫ x, fn x ∂μ) / n := by
  rw [integral_sub (integrable_birkhoffAverage hT hφ) (hfn.div_const _),
    hT.integral_birkhoffAverage hφ hn, integral_div]

private lemma integral_avgSubDiv_le (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hint : ∀ n, 0 < n → Integrable (f n) μ) (hγ : ⊥ < subadditiveRate μ f)
    {n : ℕ} (hn : 0 < n) :
    ∫ x, avgSubDiv T f n x ∂μ ≤ ∫ x, posPartOne f x ∂μ - (subadditiveRate μ f).toReal := by
  rw [integral_birkhoffAverage_sub_div hT (hint 1 one_pos).pos_part (hint n hn) hn.ne']
  have hle : (subadditiveRate μ f).toReal ≤ (∫ x, f n x ∂μ) / n := by
    rw [← EReal.coe_le_coe_iff, coe_toReal_subadditiveRate hγ]
    exact subadditiveRate_le_div hn
  linarith

private lemma ae_liminf_ofReal_avgSubDiv_lt_top (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    (hγ : ⊥ < subadditiveRate μ f) :
    ∀ᵐ x ∂μ, liminf (fun n ↦ ENNReal.ofReal (avgSubDiv T f n x)) atTop < ⊤ := by
  have hu_lin : ∀ n, 0 < n → ∫⁻ x, ENNReal.ofReal (avgSubDiv T f n x) ∂μ ≤
      ENNReal.ofReal (∫ x, posPartOne f x ∂μ - (subadditiveRate μ f).toReal) := fun n hn ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_avgSubDiv hT hint n)
      (ae_birkhoffAverage_sub_nonneg hf n)]
    exact ENNReal.ofReal_le_ofReal (integral_avgSubDiv_le hT hint hγ hn)
  have hu_meas : ∀ n, AEMeasurable (fun x ↦ ENNReal.ofReal (avgSubDiv T f n x)) μ :=
    fun n ↦ (integrable_avgSubDiv hT hint n).aemeasurable.ennreal_ofReal
  have hfatou : ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (avgSubDiv T f n x)) atTop ∂μ ≤
      ENNReal.ofReal (∫ x, posPartOne f x ∂μ - (subadditiveRate μ f).toReal) :=
    (lintegral_liminf_le' hu_meas).trans
      (liminf_le_of_frequently_le' ((eventually_gt_atTop 0).mono hu_lin).frequently)
  exact ae_lt_top' (AEMeasurable.liminf hu_meas) (lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top).ne

private lemma ae_ne_bot_of_ae_liminf_lt_top {f : ℕ → Ω → ℝ}
    (hfin : ∀ᵐ x ∂μ, liminf (fun n ↦ ENNReal.ofReal (avgSubDiv T f n x)) atTop < ⊤)
    {gE : Ω → EReal}
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ((f n x / n : ℝ) : EReal)) atTop (𝓝 (gE x))) :
    ∀ᵐ x ∂μ, gE x ≠ ⊥ := by
  filter_upwards [hfin, hg_lim] with x hfx hgx hbot
  rw [hbot, EReal.tendsto_coe_nhds_bot_iff] at hgx
  have hu_nonneg : ∀ n, -(f n x / n) ≤ avgSubDiv T f n x := fun n ↦ by
    have hb0 : 0 ≤ birkhoffAverage ℝ T (posPartOne f) n x := by
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
    dsimp only [avgSubDiv]; linarith
  have hu_top : Tendsto (fun n ↦ avgSubDiv T f n x) atTop atTop :=
    tendsto_atTop_mono hu_nonneg (tendsto_neg_atTop_iff.mpr hgx)
  exact hfx.ne (ENNReal.tendsto_ofReal_atTop.comp hu_top).liminf_eq

private lemma ae_tendsto_avgSubDiv [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf1 : Integrable (posPartOne f) μ) {g : Ω → ℝ}
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x / n) atTop (𝓝 (g x))) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ avgSubDiv T f n x) atTop
      (𝓝 (μ[posPartOne f | MeasurableSpace.invariants T] x - g x)) := by
  filter_upwards [hT.ae_tendsto_birkhoffAverage_condExp hf1, hg_lim] with x hCx hgx
  exact hCx.sub hgx

private lemma ae_tendsto_toReal_and_le_integral_of_finite [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hint : ∀ n, 0 < n → Integrable (f n) μ) (hγ : ⊥ < subadditiveRate μ f) {gE : Ω → EReal}
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ((f n x / n : ℝ) : EReal)) atTop (𝓝 (gE x))) :
    (∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x / n) atTop (𝓝 (gE x).toReal)) ∧
      Integrable (fun x ↦ (gE x).toReal) μ ∧
      subadditiveRate μ f ≤ ((∫ x, (gE x).toReal ∂μ : ℝ) : EReal) := by
  have hφ₁ : Integrable (posPartOne f) μ := (hint 1 one_pos).pos_part
  have hg_top : ∀ᵐ x ∂μ, gE x ≠ ⊤ := by
    filter_upwards [ae_fLimsup_ne_top hT hf hφ₁, hg_lim] with x htop hgx
    rwa [← hgx.limsup_eq]
  have hg_bot := ae_ne_bot_of_ae_liminf_lt_top (ae_liminf_ofReal_avgSubDiv_lt_top hT hf hint hγ)
    hg_lim
  have hg_real_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x / n) atTop (𝓝 (gE x).toReal) := by
    filter_upwards [hg_lim, hg_top, hg_bot] with x hgx ht hb
    simpa only [Function.comp_def, EReal.toReal_coe] using (EReal.tendsto_toReal ht hb).comp hgx
  have hF : ∀ᶠ n in atTop, Integrable (avgSubDiv T f n) μ :=
    Eventually.of_forall (integrable_avgSubDiv hT hint)
  have hF₀ : ∀ᶠ n in atTop, 0 ≤ᵐ[μ] avgSubDiv T f n :=
    Eventually.of_forall (ae_birkhoffAverage_sub_nonneg hf)
  have hlim := ae_tendsto_avgSubDiv hT hφ₁ hg_real_lim
  have hD : ∃ᶠ n in atTop, ∫ x, avgSubDiv T f n x ∂μ ≤
      ∫ x, posPartOne f x ∂μ - (subadditiveRate μ f).toReal :=
    ((eventually_gt_atTop 0).mono fun _ hn ↦ integral_avgSubDiv_le hT hint hγ hn).frequently
  have hdiff_int := integrable_of_tendsto_of_integral_le hF hF₀ hlim hD
  have hint_le := integral_le_of_tendsto_of_integral_le hF hF₀ hlim hD
  have hg_int : Integrable (fun x ↦ (gE x).toReal) μ :=
    (integrable_condExp.sub hdiff_int).congr (ae_of_all _ fun _ ↦ by dsimp; ring)
  rw [integral_sub integrable_condExp hg_int, integral_condExp (MeasurableSpace.invariants_le T)]
    at hint_le
  have hrate_le : subadditiveRate μ f ≤ ((∫ x, (gE x).toReal ∂μ : ℝ) : EReal) := by
    rw [← coe_toReal_subadditiveRate hγ]
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  exact ⟨hg_real_lim, hg_int, hrate_le⟩

private lemma tendsto_L1_diff_aux [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    {g : Ω → ℝ} (hg_int : Integrable g μ)
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x / n) atTop (𝓝 (g x)))
    (hrate_eq : ((∫ x, g x ∂μ : ℝ) : EReal) = subadditiveRate μ f) :
    Tendsto (fun n ↦ ∫ x, |avgSubDiv T f n x -
      (μ[posPartOne f | MeasurableSpace.invariants T] x - g x)| ∂μ) atTop (𝓝 0) := by
  have hφ₁ : Integrable (posPartOne f) μ := (hint 1 one_pos).pos_part
  simpa only [Real.norm_eq_abs] using tendsto_integral_norm_sub_of_tendsto_integral
    (f := avgSubDiv T f) (g := fun x ↦ μ[posPartOne f | MeasurableSpace.invariants T] x - g x)
    (integrable_avgSubDiv hT hint)
    (integrable_condExp.sub hg_int)
    (ae_birkhoffAverage_sub_nonneg hf)
    (ae_tendsto_avgSubDiv hT hφ₁ hg_lim)
    (by
      have h1 : Tendsto (fun n ↦ ∫ x, avgSubDiv T f n x ∂μ) atTop
          (𝓝 (∫ x, posPartOne f x ∂μ - ∫ x, g x ∂μ)) :=
        (tendsto_const_nhds.sub
          (hf.tendsto_integral_div_of_coe_eq_subadditiveRate hT hint hrate_eq)).congr'
          ((eventually_gt_atTop 0).mono fun n hn ↦
            (integral_birkhoffAverage_sub_div hT hφ₁ (hint n hn) hn.ne').symm)
      rwa [← integral_condExp (MeasurableSpace.invariants_le T) (m := MeasurableSpace.invariants T),
        ← integral_sub integrable_condExp hg_int] at h1)

private lemma tendsto_L1_aux [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    {g : Ω → ℝ} (hg_int : Integrable g μ)
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x / n) atTop (𝓝 (g x)))
    (hrate_eq : ((∫ x, g x ∂μ : ℝ) : EReal) = subadditiveRate μ f) :
    Tendsto (fun n ↦ ∫ x, |f n x / n - g x| ∂μ) atTop (𝓝 0) := by
  have hφ₁ : Integrable (posPartOne f) μ := (hint 1 one_pos).pos_part
  let C : Ω → ℝ := μ[posPartOne f | MeasurableSpace.invariants T]
  have htri : ∀ n, ∫ x, |f n x / n - g x| ∂μ ≤
      ∫ x, ‖birkhoffAverage ℝ T (posPartOne f) n x - C x‖ ∂μ +
        ∫ x, |avgSubDiv T f n x - (C x - g x)| ∂μ := fun n ↦ by
    have hbn := integrable_birkhoffAverage (R := ℝ) hT hφ₁ (n := n)
    have hfn := integrable_div_natCast hint n
    have hiA := (hbn.sub (integrable_condExp (m := MeasurableSpace.invariants T)
      (f := posPartOne f))).norm
    have hiB := ((integrable_avgSubDiv hT hint n).sub
      ((integrable_condExp (m := MeasurableSpace.invariants T)
        (f := posPartOne f)).sub hg_int)).abs
    refine (integral_mono (hfn.sub hg_int).abs (hiA.add hiB) fun x ↦ ?_).trans_eq
      (integral_add hiA hiB)
    simp only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs]
    have hsplit : f n x / n - g x =
        (birkhoffAverage ℝ T (posPartOne f) n x - C x) - (avgSubDiv T f n x - (C x - g x)) := by
      dsimp [avgSubDiv]; ring
    rw [hsplit]
    exact abs_sub _ _
  have hL1_u := tendsto_L1_diff_aux hT hf hint hg_int hg_lim hrate_eq
  exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) htri
    (by simpa using (hT.tendsto_integral_norm_birkhoffAverage_sub_condExp hφ₁).add hL1_u)

private lemma integral_le_subadditiveRate_of_ae_tendsto [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hint : ∀ n, 0 < n → Integrable (f n) μ) {g : Ω → ℝ} (hg_int : Integrable g μ)
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ((f n x / n : ℝ) : EReal)) atTop (𝓝 (g x : EReal))) :
    ((∫ x, g x ∂μ : ℝ) : EReal) ≤ subadditiveRate μ f := by
  have hsup_eq : (fun x ↦ (fLimsup f x).toReal) =ᵐ[μ] g :=
    hg_lim.mono fun _ hx ↦ by dsimp only; rw [fLimsup, hx.limsup_eq, EReal.toReal_coe]
  rw [← integral_congr_ae hsup_eq]
  exact integral_fLimsup_le_subadditiveRate hT hf hint (hg_int.congr hsup_eq.symm)
    (hg_lim.mono fun _ hx ↦ by rw [fLimsup, hx.limsup_eq]; exact EReal.coe_ne_bot _)

/-- **Kingman's theorem, `L¹` form.** On a finite measure space, for a measure-preserving map `T`
and an integrable subadditive process with `⊥ < subadditiveRate μ f`, the limit `g` is real-valued,
integrable, and almost everywhere `T`-invariant, `f n / n` converges to `g` almost everywhere and
in `L¹`, and `∫ g = subadditiveRate μ f`. -/
theorem IsSubadditiveProcess.exists_tendsto_integral_abs_sub_and_integral_eq_subadditiveRate
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    (hγ : ⊥ < subadditiveRate μ f) :
    ∃ g : Ω → ℝ, Integrable g μ ∧ g ∘ T =ᵐ[μ] g ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x / n) atTop (𝓝 (g x))) ∧
      Tendsto (fun n ↦ ∫ x, |f n x / n - g x| ∂μ) atTop (𝓝 0) ∧
      ((∫ x, g x ∂μ : ℝ) : EReal) = subadditiveRate μ f := by
  obtain ⟨gE, _, hg_inv, _, _, hg_lim⟩ :=
    hf.exists_ae_tendsto hT (hint 1 one_pos).pos_part
  obtain ⟨hg_lim_real, hg_int, hrate_le⟩ :=
    ae_tendsto_toReal_and_le_integral_of_finite hT hf hint hγ hg_lim
  let g : Ω → ℝ := fun x ↦ (gE x).toReal
  have hrate_ge := integral_le_subadditiveRate_of_ae_tendsto hT hf hint hg_int
    (hg_lim_real.mono fun _ hx ↦ EReal.tendsto_coe.mpr hx)
  have hrate_eq := le_antisymm hrate_ge hrate_le
  exact ⟨g, hg_int, hg_inv.mono fun _ hx ↦ congrArg EReal.toReal hx, hg_lim_real,
    tendsto_L1_aux hT hf hint hg_int hg_lim_real hrate_eq, hrate_eq⟩

/-- **Kingman's theorem, finite-measure ergodic case.** For an ergodic map `T` on a finite measure
space and a subadditive process with `f n` integrable for all `n > 0`,
`f n / n → subadditiveRate μ f / (μ.real Set.univ : EReal)` almost everywhere in `EReal`, including
the case `subadditiveRate μ f = ⊥`. -/
theorem IsSubadditiveProcess.ae_tendsto_subadditiveRate_div_measureReal_univ_of_ergodic
    [IsFiniteMeasure μ] (hT : Ergodic T μ) {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hint : ∀ n, 0 < n → Integrable (f n) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ ((f n x / n : ℝ) : EReal)) atTop
      (𝓝 (subadditiveRate μ f / (μ.real Set.univ : EReal))) := by
  rcases eq_or_ne μ 0 with rfl | hμ0
  · simp
  have : NeZero μ := ⟨hμ0⟩
  have hμ_pos : 0 < μ.real univ := measureReal_univ_pos
  by_cases hγ : ⊥ < subadditiveRate μ f
  · obtain ⟨g, hg_int, hg_inv, hg_lim, _, hrate⟩ :=
      hf.exists_tendsto_integral_abs_sub_and_integral_eq_subadditiveRate
        hT.toMeasurePreserving hint hγ
    obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp_ae hg_int.aestronglyMeasurable hg_inv
    have hc_eq : (c : EReal) = subadditiveRate μ f / (μ.real univ : EReal) := by
      simp only [← hrate, integral_congr_ae hc, const_apply, integral_const, smul_eq_mul,
        ← EReal.coe_div, mul_div_cancel_left₀ _ hμ_pos.ne']
    filter_upwards [hg_lim, hc] with x hgx hcx
    rw [const_apply] at hcx
    rw [← hc_eq, ← hcx]
    exact EReal.tendsto_coe.mpr hgx
  · have hrate_bot : subadditiveRate μ f = ⊥ := le_bot_iff.mp (not_lt.mp hγ)
    have hdiv_bot : subadditiveRate μ f / (μ.real univ : EReal) = ⊥ := by
      rw [hrate_bot]
      exact EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hμ_pos) (EReal.coe_ne_top _)
    obtain ⟨gE, hg_meas, hg_inv, hg_top, _, hg_lim⟩ :=
      hf.exists_ae_tendsto hT.toMeasurePreserving (hint 1 one_pos).pos_part
    obtain ⟨c, hc_ae⟩ := hT.ae_eq_const_of_ae_eq_comp₀ hg_meas.nullMeasurable hg_inv
    have hc_top : c ≠ ⊤ := by
      obtain ⟨_, hx1, hx2⟩ := (hc_ae.and hg_top).exists
      rw [const_apply] at hx1
      rwa [← hx1]
    have hc_bot : c = ⊥ := by
      by_contra hnb
      lift c to ℝ using ⟨hc_top, hnb⟩
      have hle := integral_le_subadditiveRate_of_ae_tendsto hT.toMeasurePreserving hf hint
        (integrable_const c) ((hg_lim.and hc_ae).mono fun _ ⟨hx, hcx⟩ ↦ by
          rwa [hcx, const_apply] at hx)
      rw [hrate_bot] at hle
      exact (EReal.bot_lt_coe _).not_ge hle
    filter_upwards [hg_lim, hc_ae] with x hgx hcx
    rwa [hcx, const_apply, hc_bot, ← hdiv_bot] at hgx

/-- **Kingman's theorem, ergodic case.** For an ergodic map `T` on a zero or probability measure
space and a subadditive process with `f n` integrable for all `n > 0`,
`f n / n → subadditiveRate μ f` almost everywhere in `EReal`, including the case
`subadditiveRate μ f = ⊥`. -/
theorem IsSubadditiveProcess.ae_tendsto_subadditiveRate_of_ergodic [IsZeroOrProbabilityMeasure μ]
    (hT : Ergodic T μ) {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hint : ∀ n, 0 < n → Integrable (f n) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ ((f n x / n : ℝ) : EReal)) atTop
      (𝓝 (subadditiveRate μ f)) := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp
  · simpa only [probReal_univ, EReal.coe_one, div_one] using
      hf.ae_tendsto_subadditiveRate_div_measureReal_univ_of_ergodic hT hint

/-- **Kingman's theorem, ergodic `L¹` form.** For an ergodic map `T` on a zero or probability
measure space and a subadditive process with `f n` integrable for all `n > 0` and
`⊥ < subadditiveRate μ f`, `f n / n` converges in `L¹` to the constant `subadditiveRate μ f`. -/
theorem IsSubadditiveProcess.tendsto_eLpNorm_sub_subadditiveRate_of_ergodic
    [IsZeroOrProbabilityMeasure μ] (hT : Ergodic T μ) {f : ℕ → Ω → ℝ}
    (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ)
    (hγ : ⊥ < subadditiveRate μ f) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun x ↦ f n x / n - (subadditiveRate μ f).toReal) 1 μ) atTop
      (𝓝 0) := by
  obtain ⟨g, -, -, hg_lim, hL1, -⟩ :=
    hf.exists_tendsto_integral_abs_sub_and_integral_eq_subadditiveRate
      hT.toMeasurePreserving hint hγ
  -- The `L¹` limit `g` is almost everywhere the almost everywhere limit, the constant rate.
  have hg : g =ᵐ[μ] fun _ ↦ (subadditiveRate μ f).toReal := by
    filter_upwards [hg_lim, hf.ae_tendsto_subadditiveRate_of_ergodic hT hint] with x hgx hx
    rw [← coe_toReal_subadditiveRate hγ] at hx
    exact tendsto_nhds_unique hgx (EReal.tendsto_coe.1 hx)
  have hL1' := (ENNReal.continuous_ofReal.tendsto 0).comp hL1
  rw [ENNReal.ofReal_zero] at hL1'
  refine hL1'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hi : Integrable (fun x ↦ f n x / n - (subadditiveRate μ f).toReal) μ :=
    ((hint n hn).div_const _).sub (integrable_const _)
  rw [hi.eLpNorm_one_eq_ofReal_integral_norm, comp_apply]
  exact congrArg ENNReal.ofReal
    (integral_congr_ae (hg.mono fun x hx ↦ by simp only [hx, Real.norm_eq_abs]))

end Kingman

end TauCeti
