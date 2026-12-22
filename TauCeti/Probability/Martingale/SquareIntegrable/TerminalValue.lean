/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import TauCeti.Probability.Martingale.SquareIntegrable.InnerProduct
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import TauCeti.MeasureTheory.Function.ConditionalExpectation.CondexpLp
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Martingale.SecondMoment

/-!
# Terminal values of square-integrable martingales in a Hilbert space

The values `X_t` of a square-integrable martingale in a Hilbert space `E` converge in `L²(P; E)` as
`t → ∞`, because the increments of a martingale over disjoint intervals are orthogonal. The limit
`X_∞` determines the martingale, since `X_t = E[X_∞ | 𝓕_t]`, and the norm and the inner product of
the space `ℳ²(E)` are those of the terminal values in `L²`:

`‖X‖ = ‖X_∞‖_{L²}` and `⟪X, Y⟫ = E⟪X_∞, Y_∞⟫`.

So `X ↦ X_∞` is a linear isometry of `ℳ²(E)` into the subspace of `L²(P; E)` of the classes which
are measurable for `⨆ t, 𝓕_t`.

## Main declarations

* `TauCeti.SquareIntegrable.toL2`: the terminal value `X_∞`, as a linear isometry from `ℳ²(E)` to
  `L²(P; E)`.
* `TauCeti.SquareIntegrable.tendsto_evalL2`: `X_t` tends to `X_∞` in `L²` as `t → ∞`.
* `TauCeti.SquareIntegrable.condExp_toL2`: `E[X_∞ | 𝓕_t] = X_t`.
* `TauCeti.SquareIntegrable.aestronglyMeasurable_toL2`: `X_∞` is measurable for `⨆ t, 𝓕_t`.
* `TauCeti.SquareIntegrable.inner_eq_integral_inner_toL2`: `⟪X, Y⟫ = E⟪X_∞, Y_∞⟫`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §17.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace TauCeti.SquareIntegrable

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Pythagoras for the increments** of a square-integrable martingale: for `s ≤ t`,
`‖X_t‖² = ‖X_s‖² + ‖X_t - X_s‖²` in `L²(P; E)`. -/
theorem norm_evalL2_sq_eq_add (X : SquareIntegrable E P 𝓕) {s t : ι} (hst : s ≤ t) :
    ‖evalL2 E P 𝓕 t X‖ ^ 2 =
      ‖evalL2 E P 𝓕 s X‖ ^ 2 + ‖evalL2 E P 𝓕 t X - evalL2 E P 𝓕 s X‖ ^ 2 := by
  have hsub : ⇑(evalL2 E P 𝓕 t X - evalL2 E P 𝓕 s X) =ᵐ[P] fun ω ↦ X t ω - X s ω :=
    (Lp.coeFn_sub _ _).trans ((coeFn_evalL2 t X).sub (coeFn_evalL2 s X))
  rw [Lp.norm_sq_eq_integral_of_ae_eq (coeFn_evalL2 t X),
    Lp.norm_sq_eq_integral_of_ae_eq (coeFn_evalL2 s X), Lp.norm_sq_eq_integral_of_ae_eq hsub]
  exact X.isSquareIntegrable.martingale.integral_norm_sq_eq_add hst
    (X.isSquareIntegrable.memLp_two t)

variable [Nonempty ι]

/-- The values of a square-integrable martingale form a Cauchy net in `L²(P; E)`. -/
private theorem cauchySeq_evalL2 (X : SquareIntegrable E P 𝓕) :
    CauchySeq fun t ↦ evalL2 E P 𝓕 t X := by
  refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
  obtain ⟨s, hs⟩ := ((X.tendsto_norm_evalL2.pow 2).eventually_const_lt
    (sub_lt_self (‖X‖ ^ 2) (pow_pos hε 2))).exists
  refine ⟨s, fun t hst ↦ ?_⟩
  rw [dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_evalL2_apply_le t X) 2
  linarith [X.norm_evalL2_sq_eq_add hst]

private theorem tendsto_limUnder_evalL2 (X : SquareIntegrable E P 𝓕) :
    Tendsto (fun t ↦ evalL2 E P 𝓕 t X) atTop (𝓝 (limUnder atTop fun t ↦ evalL2 E P 𝓕 t X)) :=
  X.cauchySeq_evalL2.tendsto_limUnder

variable (E P 𝓕) in
/-- The terminal value `X_∞ = lim_{t → ∞} X_t`, a limit in `L²(P; E)`, as a linear isometry from
`ℳ²(E)` to `L²(P; E)`. -/
def toL2 : SquareIntegrable E P 𝓕 →ₗᵢ[ℝ] Lp E 2 P where
  toFun X := limUnder atTop fun t ↦ evalL2 E P 𝓕 t X
  map_add' X Y := tendsto_nhds_unique (X + Y).tendsto_limUnder_evalL2 <| by
    simpa only [map_add] using X.tendsto_limUnder_evalL2.add Y.tendsto_limUnder_evalL2
  map_smul' c X := tendsto_nhds_unique (c • X).tendsto_limUnder_evalL2 <| by
    simpa only [map_smul, RingHom.id_apply] using X.tendsto_limUnder_evalL2.const_smul c
  norm_map' X := tendsto_nhds_unique X.tendsto_limUnder_evalL2.norm X.tendsto_norm_evalL2

/-- The values `X_t` of a square-integrable martingale tend to its terminal value in `L²(P; E)` as
`t → ∞`. -/
theorem tendsto_evalL2 (X : SquareIntegrable E P 𝓕) :
    Tendsto (fun t ↦ evalL2 E P 𝓕 t X) atTop (𝓝 (toL2 E P 𝓕 X)) :=
  X.tendsto_limUnder_evalL2

/-- When the index has a last time, the terminal value is the last value. -/
theorem toL2_eq_evalL2_top [OrderTop ι] (X : SquareIntegrable E P 𝓕) :
    toL2 E P 𝓕 X = evalL2 E P 𝓕 ⊤ X :=
  tendsto_nhds_unique X.tendsto_evalL2 <| by
    rw [OrderTop.atTop_eq]
    exact tendsto_pure_nhds (fun t ↦ evalL2 E P 𝓕 t X) ⊤

/-- The inner product of `ℳ²(E)` is that of the terminal values: `⟪X, Y⟫ = E⟪X_∞, Y_∞⟫`. -/
theorem inner_eq_integral_inner_toL2 (X Y : SquareIntegrable E P 𝓕) :
    ⟪X, Y⟫_ℝ = ∫ ω, ⟪toL2 E P 𝓕 X ω, toL2 E P 𝓕 Y ω⟫_ℝ ∂P := by
  rw [← L2.inner_def, LinearIsometry.inner_map_map]

/-- A square-integrable martingale is closed by its terminal value: `E[X_∞ | 𝓕_t] = X_t`. -/
theorem condExp_toL2 (X : SquareIntegrable E P 𝓕) (t : ι) :
    P[toL2 E P 𝓕 X | 𝓕 t] =ᵐ[P] X t := by
  have hlim := ((condExpLpCLM ℝ 2 (𝓕 t) P).continuous.tendsto _).comp X.tendsto_evalL2
  have hconst : ∀ᶠ s in atTop,
      condExpLpCLM ℝ 2 (𝓕 t) P (evalL2 E P 𝓕 s X) = evalL2 E P 𝓕 t X := by
    filter_upwards [eventually_ge_atTop t] with s hts
    refine Lp.ext <| (coeFn_condExpLpCLM _).trans ?_
    exact (condExp_congr_ae (coeFn_evalL2 s X)).trans <|
      (X.isSquareIntegrable.martingale.condExp_ae_eq hts).trans (coeFn_evalL2 t X).symm
  have heq : condExpLpCLM ℝ 2 (𝓕 t) P (toL2 E P 𝓕 X) = evalL2 E P 𝓕 t X :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))
  refine (coeFn_condExpLpCLM (𝕜 := ℝ) (toL2 E P 𝓕 X)).symm.trans ?_
  rw [heq]
  exact coeFn_evalL2 t X

/-- The terminal value of a square-integrable martingale is measurable for `⨆ t, 𝓕_t`. -/
theorem aestronglyMeasurable_toL2 (X : SquareIntegrable E P 𝓕) :
    AEStronglyMeasurable[⨆ t, 𝓕 t] (toL2 E P 𝓕 X) P :=
  (isClosed_aestronglyMeasurable (iSup_le 𝓕.le)).mem_of_tendsto X.tendsto_evalL2 <|
    .of_forall fun t ↦ (((X.isSquareIntegrable.martingale.stronglyAdapted t).mono
      (le_iSup 𝓕 t)).aestronglyMeasurable).congr (coeFn_evalL2 t X).symm

end TauCeti.SquareIntegrable
