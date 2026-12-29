/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.CondexpLp
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
public import TauCeti.Probability.Martingale.SquareIntegrable.Space
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.Probability.Martingale.Convergence.UniformIntegrable
import TauCeti.Probability.Martingale.RightLimit

/-!
# The square-integrable martingale closed by a random variable

Let `E` be a Banach space, `P` a finite measure and `𝓕` a filtration satisfying the usual
conditions: it is right-continuous and contains the null sets. For `ξ ∈ L²(P; E)`, the martingale
`t ↦ E[ξ | 𝓕_t]` has a modification all of whose paths are càdlàg. This modification is unique up to
indistinguishability, so that it defines an element of the space `ℳ²(E)` of square-integrable
martingales, which depends linearly and continuously on `ξ`.

This is how the elements of `ℳ²(E)` are constructed in practice. For a Hilbert space `E`, the
martingale is recovered from its terminal value in this way: see
`TauCeti.Probability.Martingale.SquareIntegrable.TerminalValue`.

If `E` has the Radon–Nikodým property, for instance if `E` is a Hilbert space, then every martingale
bounded in `L²` is closed by a random variable in `L²`, and therefore has a càdlàg modification.

The space `E` need not be separable. The time index is any linear order whose order topology is
second countable; it need not have a least element.

## Main declarations

* `TauCeti.SquareIntegrable.ofL2`: the càdlàg version of `t ↦ E[ξ | 𝓕_t]`, as a continuous linear
  map from `L²(P; E)` to `ℳ²(E)`.
* `TauCeti.SquareIntegrable.coeFn_ofL2`, `TauCeti.SquareIntegrable.eq_ofL2_iff`: it is characterized
  by `ofL2 ξ t = E[ξ | 𝓕_t]` almost surely, for every `t`.
* `MeasureTheory.MemLp.exists_isSquareIntegrable_ae_eq_condExp`: the existence of the càdlàg
  version, for functions.
* `MeasureTheory.Martingale.exists_isSquareIntegrable_ae_eq`: a martingale bounded in `L²`, with
  values in a space with the Radon–Nikodým property, has a modification which is a square-integrable
  martingale.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §17.
* S.-W. He, J.-G. Wang, J.-A. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press
  and CRC Press, 1992, Chapter VI.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

namespace SquareIntegrable

/-! ### Existence -/

/-- Every `ξ ∈ L²(P; E)` closes an element of `ℳ²(E)`. -/
private theorem exists_evalL2_eq_condExpLpCLM [𝓕.IsRightContinuous] [𝓕.IsComplete P]
    (ξ : Lp E 2 P) : ∃ X : SquareIntegrable E P 𝓕,
      ∀ t, evalL2 E P 𝓕 t X = condExpLpCLM ℝ 2 (𝓕 t) P ξ := by
  obtain ⟨Y, hY, hYc, hYξ⟩ := (martingale_condExp ξ 𝓕 P).exists_isCadlag_modification
  have hYs := hY.stronglyAdapted.isSquareIntegrable_of_ae_eq_condExp hYc (Lp.memLp ξ) hYξ
  refine ⟨mk _ hYs.isAESquareIntegrable, fun t ↦ Lp.ext ?_⟩
  rw [evalL2_mk]
  exact (MemLp.coeFn_toLp _).trans ((hYξ t).trans (coeFn_condExpLpCLM ξ).symm)

/-! ### The martingale closed by a random variable -/

variable [𝓕.IsRightContinuous] [𝓕.IsComplete P]

variable (E P 𝓕) in
/-- The element of `ℳ²(E)` closed by `ξ ∈ L²(P; E)`, that is the càdlàg version of the martingale
`t ↦ E[ξ | 𝓕_t]`, as a continuous linear map from `L²(P; E)` to `ℳ²(E)`. The filtration satisfies
the usual conditions. -/
def ofL2 : Lp E 2 P →L[ℝ] SquareIntegrable E P 𝓕 :=
  LinearMap.mkContinuous
    { toFun ξ := (exists_evalL2_eq_condExpLpCLM ξ).choose
      map_add' ξ η := ext_evalL2 fun t ↦ by
        rw [(exists_evalL2_eq_condExpLpCLM (ξ + η)).choose_spec t, map_add, map_add,
          (exists_evalL2_eq_condExpLpCLM ξ).choose_spec t,
          (exists_evalL2_eq_condExpLpCLM η).choose_spec t]
      map_smul' c ξ := ext_evalL2 fun t ↦ by
        rw [(exists_evalL2_eq_condExpLpCLM (c • ξ)).choose_spec t, RingHom.id_apply, map_smul,
          map_smul, (exists_evalL2_eq_condExpLpCLM ξ).choose_spec t] }
    1 fun ξ ↦ (norm_le_iff (by positivity)).2 fun t ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk,
        (exists_evalL2_eq_condExpLpCLM ξ).choose_spec t]
      exact norm_condExpLpCLM_apply_le ξ

/-- The value at time `t` of the martingale closed by `ξ` is `E[ξ | 𝓕_t]`, in `L²(P; E)`. -/
@[simp]
theorem evalL2_ofL2 (ξ : Lp E 2 P) (t : ι) :
    evalL2 E P 𝓕 t (ofL2 E P 𝓕 ξ) = condExpLpCLM ℝ 2 (𝓕 t) P ξ :=
  (exists_evalL2_eq_condExpLpCLM ξ).choose_spec t

/-- The value at time `t` of the martingale closed by `ξ` is almost surely `E[ξ | 𝓕_t]`. -/
theorem coeFn_ofL2 (ξ : Lp E 2 P) (t : ι) : ofL2 E P 𝓕 ξ t =ᵐ[P] P[ξ | 𝓕 t] :=
  (coeFn_evalL2 t _).symm.trans <| by
    rw [evalL2_ofL2]
    exact coeFn_condExpLpCLM ξ

/-- An element of `ℳ²(E)` is the martingale closed by `ξ` iff it is a version of
`t ↦ E[ξ | 𝓕_t]`. -/
theorem eq_ofL2_iff {X : SquareIntegrable E P 𝓕} {ξ : Lp E 2 P} :
    X = ofL2 E P 𝓕 ξ ↔ ∀ t, X t =ᵐ[P] P[ξ | 𝓕 t] := by
  refine ⟨fun h t ↦ h ▸ coeFn_ofL2 ξ t, fun h ↦ ext_evalL2 fun t ↦ Lp.ext ?_⟩
  rw [evalL2_ofL2]
  exact (coeFn_evalL2 t X).trans ((h t).trans (coeFn_condExpLpCLM ξ).symm)

variable (E P 𝓕) in
/-- The map from `ξ` to the martingale it closes is a contraction from `L²(P; E)` to `ℳ²(E)`. -/
theorem norm_ofL2_le : ‖ofL2 E P 𝓕‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end SquareIntegrable

/-! ### Càdlàg modifications of martingales bounded in `L²` -/

variable [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- Under the usual conditions, the martingale `t ↦ E[ξ | 𝓕_t]` closed by a random variable
`ξ ∈ L²` with values in a Banach space has a modification which is a square-integrable martingale.
All paths of this modification are càdlàg. -/
theorem _root_.MeasureTheory.MemLp.exists_isSquareIntegrable_ae_eq_condExp {ξ : Ω → E}
    (hξ : MemLp ξ 2 P) :
    ∃ Y : ι → Ω → E, IsSquareIntegrable Y 𝓕 P ∧ ∀ t, Y t =ᵐ[P] P[ξ | 𝓕 t] :=
  ⟨_, (SquareIntegrable.ofL2 E P 𝓕 (hξ.toLp ξ)).isSquareIntegrable, fun t ↦
    (SquareIntegrable.coeFn_ofL2 _ t).trans (condExp_congr_ae hξ.coeFn_toLp)⟩

omit [CompleteSpace E] in
/-- **Càdlàg modification of a martingale bounded in `L²`.** Under the usual conditions, a
martingale bounded in `L²`, with values in a space with the Radon–Nikodým property, has a
modification which is a square-integrable martingale. All paths of this modification are càdlàg. -/
theorem _root_.MeasureTheory.Martingale.exists_isSquareIntegrable_ae_eq (hE : HasRNP E)
    {X : ι → Ω → E} (hX : Martingale X 𝓕 P) (hbdd : ⨆ t, eLpNorm (X t) 2 P ≠ ∞) :
    ∃ Y : ι → Ω → E, IsSquareIntegrable Y 𝓕 P ∧ ∀ t, Y t =ᵐ[P] X t := by
  have := hE.completeSpace
  cases isEmpty_or_nonempty ι
  · exact ⟨0, 𝓕.isSquareIntegrable_zero P, isEmptyElim⟩
  have hUI : UniformIntegrable X 1 P := uniformIntegrable_of_eLpNorm_le ENNReal.one_lt_two hbdd
    (le_iSup fun t ↦ eLpNorm (X t) 2 P)
  obtain ⟨Z, -, -, hXZ, hlim⟩ := hX.exists_ae_eq_condExp_of_uniformIntegrable hE hUI
  -- The limit `Z` of `X` in `L¹` is in `L²`, because the `L²` norm is lower semicontinuous for the
  -- convergence in measure.
  have hZ : MemLp Z 2 P := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
    (eLpNorm_le_of_tendstoInMeasure (.of_forall (le_iSup fun t ↦ eLpNorm (X t) 2 P))
      (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hlim)
      fun t ↦ (hX.integrable t).aestronglyMeasurable).trans_lt hbdd.lt_top
  obtain ⟨Y, hY, hYZ⟩ := hZ.exists_isSquareIntegrable_ae_eq_condExp (𝓕 := 𝓕)
  exact ⟨Y, hY, fun t ↦ (hYZ t).trans (hXZ t).symm⟩

end TauCeti
