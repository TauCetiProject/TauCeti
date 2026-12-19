/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import TauCeti.MeasureTheory.Function.Lp.BallAverage
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.Lp.Subsequence
import TauCeti.Topology.UniformSpace.Cauchy

/-!
# Compactness of families with the super-mean-value property

Let `U` be an open subset of a proper normed additive group `E` with an additive Haar measure
`μ`, such as `ℝⁿ`. A locally integrable `f : E → ℝ` has the **super-mean-value property** on `U`
when, at almost every `x ∈ U`,

`⨍ z in ball x r, f z ∂μ ≤ f x` whenever `closedBall x r ⊆ U`.

Superharmonic functions have it. This file proves that a family of such functions which is bounded
in `L¹_loc(U)` is relatively compact in `L¹_loc(U)`: its restrictions to every compact `K ⊆ U`
form a totally bounded subset of `L¹(K)`
(`TauCeti.totallyBounded_of_setLIntegral_le_of_ae_setAverage_ball_le`), and every sequence of
such functions bounded in `L¹_loc(U)` has a subsequence converging in `L¹_loc(U)`
(`TauCeti.exists_subseq_tendsto_setLIntegral_enorm_sub_of_ae_setAverage_ball_le`). This is the
compactness half of Hartogs' lemma: for a sequence of superharmonic functions locally uniformly
bounded below whose ball means are locally bounded, as the Hartogs dichotomy
`TauCeti.forall_eventually_lt_or_exists_strictMono_ballMean_le` provides along a subsequence, it
gives a further subsequence converging in `L¹_loc(U)`.

## The argument

The key estimate (`TauCeti.setLIntegral_enorm_sub_ballAverage_le_of_ae_setAverage_ball_le`) says
that `f` is uniformly close in `L¹(K)` to its ball averages `A_r f` at small scales, with an error
controlled only by the `L¹` norm of `f` near `K`:

`∫_K |f - A_r f| ≤ (r / δ) ∫_{K_{δ + r}} |f|`,

where `K_t` is the closed `t`-neighbourhood of `K`, assumed to lie in `U`. By the super-mean-value
property, `f - A_r f ≥ 0` near `K`. So for a cutoff `ψ` equal to `1` on `K`, vanishing off the
`δ`-neighbourhood of `K` and `δ⁻¹`-Lipschitz, the integral over `K` is at most
`∫ ψ (f - A_r f)`. The ball average is self-adjoint (`TauCeti.integral_smul_ballAverage`), so this
equals `∫ (ψ - A_r ψ) f`, and `|ψ - A_r ψ| ≤ r / δ`.

At a fixed scale `r`, the ball averages of a family bounded in `L¹` are bounded in `L¹`, vanish
off a fixed bounded set, and have uniformly small translation increments
(`TauCeti.lintegral_enorm_ballAverage_comp_add_sub_le`); the Fréchet–Kolmogorov criterion
(`TauCeti.totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl`) makes them totally
bounded in `L¹`. Since the family lies within any prescribed distance of its ball averages at a
small enough scale, it is totally bounded as well
(`TauCeti.totallyBounded_of_forall_exists_totallyBounded`). A diagonal argument over compact
subsets of `U` (`TauCeti.exists_subseq_tendsto_eLpNorm_sub_of_isCompact_closure`) gives the
convergent subsequence.

The classical proofs pass through the Riesz representation, writing a superharmonic function
locally as a Green potential of its Riesz measure plus a harmonic function; the argument here
uses only the mean-value inequality.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 4.1.9.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, Proposition 4.21.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Theorem 4.26 (the Fréchet–Kolmogorov theorem).
-/

public section

noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U K : Set E}

omit [ProperSpace E] [μ.IsAddHaarMeasure] in
/-- Ball averages at scale `r` centred in the closed `δ`-neighbourhood of `K` see `f` only on the
closed `t`-neighbourhood of `K` for `t ≥ δ + r`. -/
private theorem ballAverage_indicator_cthickening {f : E → ℝ} {δ r t : ℝ} (hδ : 0 ≤ δ)
    (hr : 0 ≤ r) (ht : δ + r ≤ t) {x : E} (hx : x ∈ cthickening δ K) :
    ballAverage μ r ((cthickening t K).indicator f) x = ballAverage μ r f x := by
  have hball : closedBall x r ⊆ cthickening t K :=
    (closedBall_subset_cthickening hx r).trans ((cthickening_cthickening_subset hr hδ K).trans
      (cthickening_mono (by linarith) K))
  rw [ballAverage_apply, ballAverage_apply]
  exact setAverage_congr_fun measurableSet_ball (Eventually.of_forall fun y hy =>
    indicator_of_mem (hball (ball_subset_closedBall hy)) f)

omit [ProperSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The super-mean-value property on `U` gives `A_r f ≤ f` almost everywhere on the closed
`δ`-neighbourhood of `K` once the closed `(δ + r)`-neighbourhood of `K` lies in `U`. -/
private theorem ae_sub_ballAverage_nonneg_of_mem_cthickening {f : E → ℝ}
    (hsup : ∀ᵐ x ∂μ, x ∈ U → ∀ r, 0 < r → closedBall x r ⊆ U → ⨍ z in ball x r, f z ∂μ ≤ f x)
    {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 < r) (hKU : cthickening (δ + r) K ⊆ U) :
    ∀ᵐ x ∂μ, x ∈ cthickening δ K → 0 ≤ f x - ballAverage μ r f x := by
  filter_upwards [hsup] with x hx hxK
  have hball : closedBall x r ⊆ U := (closedBall_subset_cthickening hxK r).trans
    ((cthickening_cthickening_subset hr.le hδ K).trans_eq (by rw [add_comm])) |>.trans hKU
  rw [sub_nonneg, ballAverage_apply]
  exact hx (hball (mem_closedBall_self hr.le)) r hr hball

/-- **Ball averages approximate functions with the super-mean-value property.** Let `f` be
locally integrable on `U` with `⨍_{B(x, r)} f ≤ f x` at almost every `x ∈ U`, whenever
`closedBall x r ⊆ U`. If the closed `(δ + r)`-neighbourhood `K_{δ + r}` of a compact set `K` lies in
`U`, then `∫_K |f - A_r f| ≤ (r / δ) ∫_{K_{δ + r}} |f|`, where `A_r f` is the ball average of `f`
at scale `r`. The bound depends on `f` only through its `L¹` norm near `K`. -/
theorem setLIntegral_enorm_sub_ballAverage_le_of_ae_setAverage_ball_le {f : E → ℝ}
    (hf : LocallyIntegrableOn f U μ)
    (hsup : ∀ᵐ x ∂μ, x ∈ U → ∀ r, 0 < r → closedBall x r ⊆ U → ⨍ z in ball x r, f z ∂μ ≤ f x)
    (hK : IsCompact K) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hKU : cthickening (δ + r) K ⊆ U) :
    ∫⁻ x in K, ‖f x - ballAverage μ r f x‖ₑ ∂μ ≤
      ENNReal.ofReal (r / δ) * ∫⁻ x in cthickening (δ + r) K, ‖f x‖ₑ ∂μ := by
  set F := (cthickening (δ + r) K).indicator f
  have hF : Integrable F μ :=
    (hf.integrableOn_compact_subset hKU hK.cthickening).integrable_indicator
      isClosed_cthickening.measurableSet
  -- On the `δ`-neighbourhood of `K`, `F = f`, `A_r F = A_r f` and `A_r f ≤ f` almost everywhere.
  have hA {x : E} (hx : x ∈ cthickening δ K) : ballAverage μ r F x = ballAverage μ r f x :=
    ballAverage_indicator_cthickening hδ.le hr.le le_rfl hx
  have hFx {x : E} (hx : x ∈ cthickening δ K) : F x = f x := indicator_of_mem
    (cthickening_mono (by linarith) K hx) f
  have hle := ae_sub_ballAverage_nonneg_of_mem_cthickening hsup hδ.le hr hKU
  -- A `δ⁻¹`-Lipschitz cutoff `ψ`, `1` on `K` and `0` off the `δ`-neighbourhood of `K`; the
  -- weighted deviation `ψ (F - A_r F)` is nonnegative and dominates `|f - A_r f|` on `K`.
  set ψ : E → ℝ := fun x => thickenedIndicator hδ K x
  have hψ1 (x : E) : |ψ x| ≤ 1 := by
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast thickenedIndicator_le_one hδ K x
  have hψlip : LipschitzWith δ.toNNReal⁻¹ ψ :=
    one_mul δ.toNNReal⁻¹ ▸
      NNReal.isometry_coe.lipschitzWith.comp (lipschitzWith_thickenedIndicator hδ K)
  set g : E → ℝ := fun x => ψ x * (F x - ballAverage μ r F x)
  have hg : Integrable g μ := by
    refine (hF.sub ?_).bdd_mul hψlip.continuous.aestronglyMeasurable (.of_forall hψ1)
    exact memLp_one_iff_integrable.1
      (memLp_ballAverage (memLp_one_iff_integrable.2 hF) le_rfl ENNReal.one_ne_top)
  have hg0 : 0 ≤ᵐ[μ] g := by
    filter_upwards [hle] with x hx
    by_cases hxt : x ∈ thickening δ K
    · have hxc := thickening_subset_cthickening δ K hxt
      simp only [g, hFx hxc, hA hxc]
      exact mul_nonneg (NNReal.coe_nonneg _) (hx hxc)
    · simp only [Pi.zero_apply, g, ψ, thickenedIndicator_zero hδ K hxt, NNReal.coe_zero, zero_mul,
        le_refl]
  calc ∫⁻ x in K, ‖f x - ballAverage μ r f x‖ₑ ∂μ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
        refine le_trans (le_of_eq (setLIntegral_congr_fun_ae hK.measurableSet ?_))
          (setLIntegral_le_lintegral K _)
        filter_upwards [hle] with x hx hxK
        have hxc : x ∈ cthickening δ K := self_subset_cthickening K hxK
        simp only [g, hFx hxc, hA hxc, ψ, thickenedIndicator_one hδ K hxK, NNReal.coe_one, one_mul]
        rw [Real.eNorm_eq_ofReal (hx hxc)]
    _ ≤ ENNReal.ofReal (r / δ * ∫ x, |F x| ∂μ) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hg hg0]
        refine ENNReal.ofReal_le_ofReal ((integral_mul_sub_ballAverage_le_of_lipschitzWith hψlip
          hψ1 hF hr).trans_eq ?_)
        rw [NNReal.coe_inv, Real.coe_toNNReal _ hδ.le, inv_mul_eq_div]
    _ = ENNReal.ofReal (r / δ) * ∫⁻ x in cthickening (δ + r) K, ‖f x‖ₑ ∂μ := by
        rw [ENNReal.ofReal_mul (by positivity),
          ← lintegral_indicator isClosed_cthickening.measurableSet]
        simp_rw [← Real.norm_eq_abs, ofReal_integral_norm_eq_lintegral_eNorm hF, F,
          eNorm_indicator_eq_indicator_eNorm]

/-- At a fixed scale, the ball averages of the restrictions to a compact set `L` of a family
bounded in `L¹(L)`, restricted in turn to `K`, are totally bounded in `L¹(K)`. -/
private theorem totallyBounded_restrict_ballAverage_indicator {S : Set (E → ℝ)} {L : Set E}
    (hK : MeasurableSet K) (hL : IsCompact L) (hS : ∀ f ∈ S, IntegrableOn f L μ) {M : ℝ≥0}
    (hM : ∀ f ∈ S, ∫⁻ x in L, ‖f x‖ₑ ∂μ ≤ M) (r : ℝ) :
    TotallyBounded {g : Lp ℝ 1 (μ.restrict K) |
      ∃ v ∈ (fun f => ballAverage μ r (L.indicator f)) '' S, g =ᵐ[μ.restrict K] v} := by
  have hFint (f : E → ℝ) (hf : f ∈ S) : Integrable (L.indicator f) μ :=
    (hS f hf).integrable_indicator hL.measurableSet
  refine totallyBounded_restrict_of_forall_eqOn (g := id) hK ?_ (fun _ _ _ _ => rfl) ?_
  · rintro _ ⟨f, hf, rfl⟩
    exact memLp_ballAverage (memLp_one_iff_integrable.2 (hFint f hf)) le_rfl ENNReal.one_ne_top
  refine (totallyBounded_ballAverage_of_lintegral_le (S := L.indicator '' S) hL.isBounded
    (by rintro _ ⟨f, hf, rfl⟩; exact hFint f hf)
    (by rintro _ ⟨f, -, rfl⟩; exact .of_forall fun x hx => indicator_of_notMem hx f)
    ENNReal.coe_ne_top (by
      rintro _ ⟨f, hf, rfl⟩
      simp_rw [eNorm_indicator_eq_indicator_eNorm]
      rw [lintegral_indicator hL.measurableSet]
      exact hM f hf) r).subset ?_
  rintro g ⟨_, ⟨f, hf, rfl⟩, hg⟩
  exact ⟨_, ⟨f, hf, rfl⟩, hg⟩

/-- **Compactness of families with the super-mean-value property.** Let `S` be a family of
functions on an open set `U`, each locally integrable on `U` with `⨍_{B(x, r)} f ≤ f x` at almost
every `x ∈ U` whenever `closedBall x r ⊆ U`, and bounded in `L¹_loc(U)`: on each compact `L ⊆ U`,
`∫_L |f| ≤ M_L` for all `f ∈ S`. Then for every compact `K ⊆ U` the restrictions to `K` of the
members of `S` form a totally bounded subset of `L¹(K)`. -/
theorem totallyBounded_of_setLIntegral_le_of_ae_setAverage_ball_le {S : Set (E → ℝ)}
    (hU : IsOpen U) (hS : ∀ f ∈ S, LocallyIntegrableOn f U μ)
    (hsup : ∀ f ∈ S, ∀ᵐ x ∂μ, x ∈ U → ∀ r, 0 < r → closedBall x r ⊆ U →
      ⨍ z in ball x r, f z ∂μ ≤ f x)
    (hbdd : ∀ L, IsCompact L → L ⊆ U → ∃ M : ℝ≥0, ∀ f ∈ S, ∫⁻ x in L, ‖f x‖ₑ ∂μ ≤ M)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    TotallyBounded {g : Lp ℝ 1 (μ.restrict K) | ∃ f ∈ S, g =ᵐ[μ.restrict K] f} := by
  obtain ⟨ρ, hρ, hρU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨M, hM⟩ := hbdd _ hK.cthickening hρU
  refine totallyBounded_of_forall_exists_totallyBounded fun d hd => ?_
  obtain ⟨ε, hε, hεd⟩ := Metric.mem_uniformity_dist.1 hd
  -- A scale `r ≤ ρ / 2` at which the error `(r / (ρ / 2)) M` of the key estimate is below `ε`.
  have hlim : Tendsto (fun r => ENNReal.ofReal (r / (ρ / 2)) * M) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => r / (ρ / 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.div_const (ρ / 2)).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h) (Or.inr ENNReal.coe_ne_top)
  obtain ⟨r, herr, hr, hrρ⟩ := ((hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).and
    (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ρ / 2))).exists
  -- The family lies within `ε` of its ball averages at scale `r`, which are totally bounded.
  refine ⟨_, totallyBounded_restrict_ballAverage_indicator hK.measurableSet hK.cthickening
    (fun f hf => (hS f hf).integrableOn_compact_subset hρU hK.cthickening) hM r,
    fun g ⟨f, hf, hg⟩ => ?_⟩
  have hmemK := ((memLp_ballAverage (r := r) (memLp_one_iff_integrable.2
    (((hS f hf).integrableOn_compact_subset hρU hK.cthickening).integrable_indicator
      isClosed_cthickening.measurableSet)) le_rfl ENNReal.one_ne_top)).restrict K
  refine ⟨hmemK.toLp _, ⟨_, ⟨f, hf, rfl⟩, hmemK.coeFn_toLp⟩, hεd ?_⟩
  rw [← edist_lt_ofReal, Lp.edist_def, eLpNorm_one_eq_lintegral_eNorm
    ((Lp.aestronglyMeasurable g).sub (Lp.aestronglyMeasurable _))]
  calc ∫⁻ x, ‖(⇑g - ⇑(hmemK.toLp _)) x‖ₑ ∂μ.restrict K
      = ∫⁻ x in K, ‖f x - ballAverage μ r f x‖ₑ ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hg, hmemK.coeFn_toLp, ae_restrict_mem hK.measurableSet] with x h₁ h₂ hx
        rw [Pi.sub_apply, h₁, h₂, ballAverage_indicator_cthickening le_rfl hr.le
          (by linarith [hrρ]) (self_subset_cthickening K hx)]
    _ ≤ ENNReal.ofReal (r / (ρ / 2)) * ∫⁻ x in cthickening (ρ / 2 + r) K, ‖f x‖ₑ ∂μ :=
        setLIntegral_enorm_sub_ballAverage_le_of_ae_setAverage_ball_le (hS f hf) (hsup f hf) hK
          (by positivity) hr ((cthickening_mono (by linarith [hrρ]) K).trans hρU)
    _ ≤ ENNReal.ofReal (r / (ρ / 2)) * M := by
        gcongr
        exact (lintegral_mono_set (cthickening_mono (by linarith [hrρ]) K)).trans (hM f hf)
    _ < ENNReal.ofReal ε := herr

/-- **Sequential compactness of functions with the super-mean-value property**, the compactness
half of Hartogs' lemma. Let `u n` be locally integrable on an open set `U`, each with
`⨍_{B(x, r)} u n ≤ u n x` at almost every `x ∈ U` whenever `closedBall x r ⊆ U`, and bounded in
`L¹_loc(U)` uniformly in `n`. Then a subsequence converges in `L¹_loc(U)` to a locally integrable
function `v`: `∫_K |u (φ j) - v| → 0` for every compact `K ⊆ U`. -/
theorem exists_subseq_tendsto_setLIntegral_enorm_sub_of_ae_setAverage_ball_le {u : ℕ → E → ℝ}
    (hU : IsOpen U) (hu : ∀ n, LocallyIntegrableOn (u n) U μ)
    (hsup : ∀ n, ∀ᵐ x ∂μ, x ∈ U → ∀ r, 0 < r → closedBall x r ⊆ U →
      ⨍ z in ball x r, u n z ∂μ ≤ u n x)
    (hbdd : ∀ K, IsCompact K → K ⊆ U → ∃ M : ℝ≥0, ∀ n, ∫⁻ x in K, ‖u n x‖ₑ ∂μ ≤ M) :
    ∃ v : E → ℝ, LocallyIntegrableOn v U μ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ K, IsCompact K → K ⊆ U →
        Tendsto (fun j => ∫⁻ x in K, ‖u (φ j) x - v x‖ₑ ∂μ) atTop (𝓝 0) := by
  have hint (n : ℕ) (K : Set E) (hK : IsCompact K) (hKU : K ⊆ U) :
      MemLp (u n) 1 (μ.restrict K) :=
    memLp_one_iff_integrable.2 ((hu n).integrableOn_compact_subset hKU hK)
  obtain ⟨v, hv, φ, hφ, hlim⟩ := exists_subseq_tendsto_eLpNorm_sub_of_isCompact_closure hU hint
    fun K hK hKU => by
      simpa using (totallyBounded_of_setLIntegral_le_of_ae_setAverage_ball_le (S := range u) hU
        (by rintro _ ⟨n, rfl⟩; exact hu n) (by rintro _ ⟨n, rfl⟩; exact hsup n)
        (fun L hL hLU => (hbdd L hL hLU).imp fun M hM => by rintro _ ⟨n, rfl⟩; exact hM n) hK
        hKU).closure.isCompact_of_isClosed isClosed_closure
  refine ⟨v, (locallyIntegrableOn_iff hU.isLocallyClosed).2 fun K hKU hK =>
    memLp_one_iff_integrable.1 (hv K hK hKU), φ, hφ, fun K hK hKU =>
      (hlim K hK hKU).congr fun j => ?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm ((hint _ K hK hKU).aestronglyMeasurable.sub
    (hv K hK hKU).aestronglyMeasurable)]
  simp only [Pi.sub_apply]

end TauCeti
