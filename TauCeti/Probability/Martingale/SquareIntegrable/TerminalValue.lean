/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import Mathlib.Probability.Process.LimitProcess
public import TauCeti.Probability.Martingale.SquareIntegrable.CondExp
public import TauCeti.Probability.Martingale.SquareIntegrable.InnerProduct
import TauCeti.Probability.Martingale.Convergence
import TauCeti.Probability.Martingale.Convergence.Generated
import TauCeti.Probability.Martingale.Convergence.UniformIntegrable
import TauCeti.Probability.Martingale.SecondMoment

/-!
# Terminal values of square-integrable martingales in a Hilbert space

The values `X_t` of a square-integrable martingale in a Hilbert space `E` converge in `L²(P; E)` as
`t → ∞`, because the increments of a martingale over disjoint intervals are orthogonal. The limit
`X_∞` determines the martingale, since `X_t = E[X_∞ | 𝓕_t]`, and the norm and the inner product of
the space `ℳ²(E)` are those of the terminal values in `L²`:

`‖X‖ = ‖X_∞‖_{L²}` and `⟪X, Y⟫ = E⟪X_∞, Y_∞⟫`.

So `X ↦ X_∞` is a linear isometry of `ℳ²(E)` into the subspace of `L²(P; E)` of the classes which
are measurable for `⨆ t, 𝓕_t`. For a finite measure, `X_∞` is also the almost sure limit of the
paths, because they are right-continuous.

If the measure is finite and the filtration satisfies the usual conditions, this isometry is onto:
a class `ξ` which is measurable for `⨆ t, 𝓕_t` is the terminal value of the càdlàg version of
`t ↦ E[ξ | 𝓕_t]`. So `ℳ²(E)` is identified with an `L²` space, and a square-integrable martingale
can be prescribed by its terminal value.

## Main declarations

* `TauCeti.SquareIntegrable.toL2`: the terminal value `X_∞`, as a linear isometry from `ℳ²(E)` to
  `L²(P; E)`.
* `TauCeti.SquareIntegrable.tendsto_evalL2`: `X_t` tends to `X_∞` in `L²` as `t → ∞`.
* `TauCeti.SquareIntegrable.toL2_ae_eq_of_ae_tendsto`: if `X_t` converges almost surely as `t → ∞`,
  then `X_∞` is the limit.
* `TauCeti.SquareIntegrable.condExp_toL2`: `E[X_∞ | 𝓕_t] = X_t`, for a finite measure.
* `TauCeti.SquareIntegrable.aestronglyMeasurable_toL2`: `X_∞` is measurable for `⨆ t, 𝓕_t`.
* `TauCeti.SquareIntegrable.inner_eq_integral_inner_toL2`: `⟪X, Y⟫ = E⟪X_∞, Y_∞⟫`.
* `TauCeti.SquareIntegrable.ae_tendsto_toL2`: almost surely, `X_t` tends to `X_∞` as `t → ∞`.
* `TauCeti.SquareIntegrable.limitProcess_ae_eq_toL2`: `X_∞` is Mathlib's
  `MeasureTheory.Filtration.limitProcess`.
* `TauCeti.SquareIntegrable.toL2_ofL2`, `TauCeti.SquareIntegrable.ofL2_toL2`: the terminal value of
  the martingale closed by `ξ` is `E[ξ | ⨆ t, 𝓕_t]`, and a square-integrable martingale is closed by
  its terminal value.
* `TauCeti.SquareIntegrable.range_toL2`: the terminal values are the elements of `L²(P; E)` which
  are measurable for `⨆ t, 𝓕_t`.
* `TauCeti.SquareIntegrable.toL2Isom`: the linear isometry equivalence of `ℳ²(E)` with this
  subspace.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §17.
* S.-W. He, J.-G. Wang, J.-A. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press
  and CRC Press, 1992, Chapter VI.

## Provenance

The definitions of `toL2` and `toL2Isom` follow brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/SquareIntegrable.lean` by Rémy Degenne, with code by Etienne
Marion and Yongxi Lin. The construction and the proofs differ. There `toL2` is defined from the
almost sure limit of the paths, and the inverse of `toL2Isom` from the càdlàg modification of a
Banach-valued martingale. Here `toL2` is a limit in `L²`, and the inverse is `ofL2`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace TauCeti.SquareIntegrable

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Pythagoras for the increments** of a square-integrable martingale: for `s ≤ t`,
`‖X_t‖² = ‖X_s‖² + ‖X_t - X_s‖²` in `L²(P; E)`. -/
theorem norm_evalL2_sq_eq_add (X : SquareIntegrable E P 𝓕) {s t : ι} (hst : s ≤ t) :
    ‖evalL2 E P 𝓕 t X‖ ^ 2 =
      ‖evalL2 E P 𝓕 s X‖ ^ 2 + ‖evalL2 E P 𝓕 t X - evalL2 E P 𝓕 s X‖ ^ 2 := by
  simpa only [evalL2_eq_toLp] using X.isSquareIntegrable.martingale.norm_toLp_sq_eq_add hst
    (X.isSquareIntegrable.memLp_two s) (X.isSquareIntegrable.memLp_two t)

variable [Nonempty ι]

/-- The values of a square-integrable martingale form a Cauchy net in `L²(P; E)`. -/
private theorem cauchySeq_evalL2 (X : SquareIntegrable E P 𝓕) :
    CauchySeq fun t ↦ evalL2 E P 𝓕 t X := by
  simpa only [evalL2_eq_toLp] using X.isSquareIntegrable.martingale.cauchySeq_toLp
    X.isSquareIntegrable.memLp_two X.isSquareIntegrable.iSup_eLpNorm_lt_top.ne

private theorem tendsto_limUnder_evalL2 (X : SquareIntegrable E P 𝓕) :
    Tendsto (fun t ↦ evalL2 E P 𝓕 t X) atTop (𝓝 (limUnder atTop fun t ↦ evalL2 E P 𝓕 t X)) :=
  X.cauchySeq_evalL2.tendsto_limUnder

variable (E P 𝓕) in
/-- The terminal value `X_∞ = lim_{t → ∞} X_t`, a limit in `L²(P; E)`, as a linear isometry from
`ℳ²(E)` to `L²(P; E)`. -/
def toL2 : SquareIntegrable E P 𝓕 →ₗᵢ[ℝ] Lp E 2 P where
  toLinearMap := linearMapOfTendsto (fun X ↦ limUnder atTop fun t ↦ evalL2 E P 𝓕 t X)
    (fun t ↦ (evalL2 E P 𝓕 t).toLinearMap) (tendsto_pi_nhds.2 tendsto_limUnder_evalL2)
  norm_map' X := tendsto_nhds_unique X.tendsto_limUnder_evalL2.norm X.tendsto_norm_evalL2

/-- The values `X_t` of a square-integrable martingale tend to its terminal value in `L²(P; E)` as
`t → ∞`. -/
theorem tendsto_evalL2 (X : SquareIntegrable E P 𝓕) :
    Tendsto (fun t ↦ evalL2 E P 𝓕 t X) atTop (𝓝 (toL2 E P 𝓕 X)) :=
  X.tendsto_limUnder_evalL2

/-- If the paths of a square-integrable martingale converge almost surely to `Z` as `t → ∞`, then
its terminal value is `Z`. -/
theorem toL2_ae_eq_of_ae_tendsto (X : SquareIntegrable E P 𝓕) {Z : Ω → E}
    (h : ∀ᵐ ω ∂P, Tendsto (X · ω) atTop (𝓝 (Z ω))) : toL2 E P 𝓕 X =ᵐ[P] Z := by
  obtain ⟨u, hu, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp X.tendsto_evalL2).exists_seq_tendsto_ae'
  filter_upwards [h, hlim, ae_all_iff.2 fun n ↦ coeFn_evalL2 (u n) X] with ω hZ hω hX
  exact tendsto_nhds_unique hω ((hZ.comp hu).congr fun n ↦ (hX n).symm)

/-- When the index has a last time, the terminal value is the last value. -/
theorem toL2_eq_evalL2_top [OrderTop ι] (X : SquareIntegrable E P 𝓕) :
    toL2 E P 𝓕 X = evalL2 E P 𝓕 ⊤ X :=
  tendsto_nhds_unique X.tendsto_evalL2 (OrderTop.tendsto_atTop_nhds fun t ↦ evalL2 E P 𝓕 t X)

/-- The inner product of `ℳ²(E)` is that of the terminal values: `⟪X, Y⟫ = E⟪X_∞, Y_∞⟫`. -/
theorem inner_eq_integral_inner_toL2 (X Y : SquareIntegrable E P 𝓕) :
    ⟪X, Y⟫_ℝ = ∫ ω, ⟪toL2 E P 𝓕 X ω, toL2 E P 𝓕 Y ω⟫_ℝ ∂P := by
  rw [← L2.inner_def, LinearIsometry.inner_map_map]

/-- For a finite measure, a square-integrable martingale is closed by its terminal value:
`E[X_∞ | 𝓕_t] = X_t`. -/
theorem condExp_toL2 [IsFiniteMeasure P] (X : SquareIntegrable E P 𝓕) (t : ι) :
    P[toL2 E P 𝓕 X | 𝓕 t] =ᵐ[P] X t := by
  have hlim : Tendsto (fun s ↦ eLpNorm (X s - (toL2 E P 𝓕 X : Ω → E)) 2 P) atTop (𝓝 0) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 X.tendsto_evalL2).congr fun s ↦
      eLpNorm_congr_ae ((coeFn_evalL2 s X).sub .rfl)
  exact ((X.isSquareIntegrable.martingale.martingaleOnCover.isRelativeCondExp_of_tendsto_eLpNorm
    one_le_two hlim t).ae_eq_condExp ((Lp.memLp _).integrable one_le_two)).symm

/-- The terminal value of a square-integrable martingale is measurable for `⨆ t, 𝓕_t`. -/
theorem aestronglyMeasurable_toL2 (X : SquareIntegrable E P 𝓕) :
    AEStronglyMeasurable[⨆ t, 𝓕 t] (toL2 E P 𝓕 X) P :=
  (isClosed_aestronglyMeasurable (iSup_le 𝓕.le)).mem_of_tendsto X.tendsto_evalL2 <|
    .of_forall fun t ↦ (((X.isSquareIntegrable.martingale.stronglyAdapted t).mono
      (le_iSup 𝓕 t)).aestronglyMeasurable).congr (coeFn_evalL2 t X).symm

/-! ### The terminal value as an almost sure limit -/

variable [IsFiniteMeasure P]

/-- Almost surely, the paths of a square-integrable martingale tend to its terminal value as
`t → ∞`. -/
theorem ae_tendsto_toL2 (X : SquareIntegrable E P 𝓕) :
    ∀ᵐ ω ∂P, Tendsto (X · ω) atTop (𝓝 (toL2 E P 𝓕 X ω)) :=
  X.isSquareIntegrable.martingale.ae_tendsto_of_ae_eq_condExp
    (.of_forall fun ω ↦ (X.isSquareIntegrable.isCadlag ω).isRightContinuous)
    X.aestronglyMeasurable_toL2 ((Lp.memLp _).integrable one_le_two)
    fun t ↦ (X.condExp_toL2 t).symm

/-- The limit process of a square-integrable martingale is its terminal value. -/
theorem limitProcess_ae_eq_toL2 (X : SquareIntegrable E P 𝓕) :
    𝓕.limitProcess X P =ᵐ[P] toL2 E P 𝓕 X :=
  (X.isSquareIntegrable.martingale.limitProcess_ae_eq_condExp_iSup
    (.of_forall fun ω ↦ (X.isSquareIntegrable.isCadlag ω).isRightContinuous)
    fun t ↦ (X.condExp_toL2 t).symm).trans <|
    condExp_of_aestronglyMeasurable' (iSup_le 𝓕.le) X.aestronglyMeasurable_toL2
      ((Lp.memLp _).integrable one_le_two)

/-- The inner product in `ℳ²(E)` of the classes of two processes is `E⟪X_∞, Y_∞⟫`, where `X_∞` and
`Y_∞` are their almost sure limits. -/
theorem inner_mk_eq_integral_inner_limitProcess {X Y : ι → Ω → E}
    (hX : IsAESquareIntegrable X 𝓕 P) (hY : IsAESquareIntegrable Y 𝓕 P) :
    ⟪mk X hX, mk Y hY⟫_ℝ = ∫ ω, ⟪𝓕.limitProcess X P ω, 𝓕.limitProcess Y P ω⟫_ℝ ∂P := by
  rw [inner_eq_integral_inner_toL2]
  refine integral_congr_ae ?_
  filter_upwards [(mk X hX).limitProcess_ae_eq_toL2, (mk Y hY).limitProcess_ae_eq_toL2,
    Filtration.limitProcess_congr (𝓕 := 𝓕) (coeFn_mk X hX),
    Filtration.limitProcess_congr (𝓕 := 𝓕) (coeFn_mk Y hY)] with ω h₁ h₂ h₃ h₄
  rw [← h₁, ← h₂, h₃, h₄]

/-! ### The isometry onto the terminal values -/

variable [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- A square-integrable martingale is the martingale closed by its terminal value. -/
@[simp]
theorem ofL2_toL2 (X : SquareIntegrable E P 𝓕) : ofL2 E P 𝓕 (toL2 E P 𝓕 X) = X :=
  (eq_ofL2_iff.2 fun t ↦ (X.condExp_toL2 t).symm).symm

/-- The terminal value of the martingale closed by `ξ` is `E[ξ | ⨆ t, 𝓕_t]`. -/
@[simp]
theorem toL2_ofL2 (ξ : Lp E 2 P) :
    toL2 E P 𝓕 (ofL2 E P 𝓕 ξ) = condExpLpCLM ℝ 2 (⨆ t, 𝓕 t) P ξ := by
  refine tendsto_nhds_unique (tendsto_evalL2 _) ?_
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine ((Lp.memLp ξ).tendsto_eLpNorm_condExp (ℱ := 𝓕) ENNReal.ofNat_ne_top).congr fun t ↦ ?_
  rw [evalL2_ofL2]
  exact eLpNorm_congr_ae ((coeFn_condExpLpCLM ξ).sub (coeFn_condExpLpCLM ξ)).symm

variable (E P 𝓕) in
/-- The terminal values of the square-integrable martingales are the elements of `L²(P; E)` which
are measurable for `⨆ t, 𝓕_t`. -/
theorem range_toL2 :
    LinearMap.range (toL2 E P 𝓕).toLinearMap = lpMeas E ℝ (⨆ t, 𝓕 t) 2 P := by
  refine le_antisymm ?_ fun ξ hξ ↦ ⟨ofL2 E P 𝓕 ξ, ?_⟩
  · rintro _ ⟨X, rfl⟩
    exact mem_lpMeas_iff_aestronglyMeasurable.2 X.aestronglyMeasurable_toL2
  · exact (toL2_ofL2 ξ).trans <| condExpLpCLM_of_aestronglyMeasurable' (iSup_le 𝓕.le) <|
      mem_lpMeas_iff_aestronglyMeasurable.1 hξ

variable (E P 𝓕) in
/-- **Square-integrable martingales are the square-integrable terminal values.** Under the usual
conditions, the terminal value `X ↦ X_∞` is a linear isometry equivalence from `ℳ²(E)` to the
subspace of `L²(P; E)` of the classes which are measurable for `⨆ t, 𝓕_t`. Its inverse sends `ξ` to
the martingale closed by `ξ`: see `toL2Isom_symm_apply`. -/
def toL2Isom : SquareIntegrable E P 𝓕 ≃ₗᵢ[ℝ] lpMeas E ℝ (⨆ t, 𝓕 t) 2 P :=
  (toL2 E P 𝓕).equivRange.trans (LinearIsometryEquiv.ofEq _ _ (range_toL2 E P 𝓕))

@[simp]
theorem coe_toL2Isom (X : SquareIntegrable E P 𝓕) :
    (toL2Isom E P 𝓕 X : Lp E 2 P) = toL2 E P 𝓕 X :=
  (rfl)

/-- The square-integrable martingale with terminal value `ξ` is the càdlàg version of
`t ↦ E[ξ | 𝓕_t]`. -/
@[simp]
theorem toL2Isom_symm_apply (ξ : lpMeas E ℝ (⨆ t, 𝓕 t) 2 P) :
    (toL2Isom E P 𝓕).symm ξ = ofL2 E P 𝓕 ξ := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  rw [coe_toL2Isom, toL2_ofL2, condExpLpCLM_of_aestronglyMeasurable' (iSup_le 𝓕.le)
    (lpMeas.aestronglyMeasurable ξ)]

end TauCeti.SquareIntegrable
