/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.DyadicCubes.Doubling
public import TauCeti.MeasureTheory.Integral.Average
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
import Mathlib.MeasureTheory.Function.Piecewise
import TauCeti.MeasureTheory.Covering.DyadicCubes.Average

/-!
# The dyadic maximal function of a dyadic system and the uncentred maximal function

Let `𝒟` be a dyadic system on a pseudometric measurable space `X`. The dyadic maximal
function of `f : X → F` for a measure `ν` is the supremum of the averages of `‖f‖ₑ`
against `ν` over the cubes of `𝒟` containing `x`. It is the analogue, for a dyadic system,
of `TauCeti.dyadicMaximalFunction` (the standard dyadic cubes on `ℝⁿ` with Lebesgue measure).

When `ν` is doubling, the comparison `M_𝒟 f ≤ C M_u f` proved below carries bounds for the
uncentred maximal function `M_u` over to `M_𝒟`, as stopping-time arguments over a dyadic
system need.

## Main results

* `TauCeti.DyadicSystem.dyadicMaximalFunction`: the dyadic maximal function `M_𝒟 f`.
* `TauCeti.DyadicSystem.setLIntegral_cube_le_measure_mul_dyadicMaximalFunction`: the integral of
  `‖f‖ₑ` over a cube of finite measure containing `x` is at most its measure times `M_𝒟 f x`.
* `TauCeti.DyadicSystem.dyadicMaximalFunction_mono_ae`,
  `TauCeti.DyadicSystem.dyadicMaximalFunction_congr_ae`: `M_𝒟 f x ≤ M_𝒟 g x` when `‖f‖ₑ ≤ ‖g‖ₑ`
  holds `ν`-almost everywhere, with equality when `‖f‖ₑ = ‖g‖ₑ` does.
* `TauCeti.DyadicSystem.measurable_dyadicMaximalFunction`: `M_𝒟 f` is measurable, for every `f`.
* `TauCeti.DyadicSystem.exists_measurable_le_dyadicMaximalFunction_eq`: every `f` has a measurable
  minorant `v ≤ ‖f ·‖ₑ` with `M_𝒟 v = M_𝒟 f`.
* `TauCeti.DyadicSystem.dyadicMaximalFunction_add_le`: `M_𝒟 (f + g) ≤ M_𝒟 f + M_𝒟 g`.
* `TauCeti.DyadicSystem.dyadicMaximalFunction_le_eLpNormEssSup`,
  `TauCeti.DyadicSystem.dyadicMaximalFunction_lt_top_of_eLpNorm_top_ne_top`: `M_𝒟 f x ≤ ‖f‖_∞`,
  and `M_𝒟 f x < ∞` when `f` has finite `L^∞` seminorm.
* `TauCeti.DyadicSystem.dyadicMaximalFunction_const_le`,
  `TauCeti.DyadicSystem.dyadicMaximalFunction_const_of_mem_cube`,
  `TauCeti.DyadicSystem.dyadicMaximalFunction_const`: `M_𝒟 c ≤ ‖c‖ₑ` for a constant `c`, with
  equality at every point of a cube of finite positive measure, and hence everywhere for an open
  positive, locally finite measure.
* `TauCeti.DyadicSystem.ae_enorm_le_dyadicMaximalFunction` bounds `‖f‖ₑ` by `M_𝒟 f` almost
  everywhere for a locally finite doubling measure and an a.e. measurable extended norm.
* `TauCeti.DyadicSystem.dyadicMaximalFunction_le_mul_uncenteredMaximalFunction`: if `ν` is
  doubling with constant `D`, then `M_𝒟 f x` is at most
  `D (C₀ / c₀) ^ (log₂ D) * M_u f x`, at every `x`.

## References

* Euclidean lower bound: `TauCeti.ae_enorm_le_dyadicMaximalFunction`.
* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628.
-/

public section

open MeasureTheory Metric
open scoped ENNReal NNReal

namespace TauCeti.DyadicSystem

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ ν : Measure X} [ENorm F]

/-- **Dyadic maximal function:** for `f : X → F` with an extended norm and a measure `ν`,
`M_𝒟 f x = ⨆_{Q ∈ 𝒟, x ∈ Q} ⨍⁻_Q ‖f‖ₑ ∂ν`. -/
noncomputable def dyadicMaximalFunction (𝒟 : DyadicSystem X μ) (ν : Measure X) (f : X → F)
    (x : X) : ℝ≥0∞ :=
  ⨆ (k : ℤ) (z : 𝒟.centers k) (_ : x ∈ 𝒟.cube k z),
    ⨍⁻ y in 𝒟.cube k z, ‖f y‖ₑ ∂ν

/-- Definitional unfolding of `TauCeti.DyadicSystem.dyadicMaximalFunction`. -/
theorem dyadicMaximalFunction_def (𝒟 : DyadicSystem X μ) (ν : Measure X) (f : X → F) (x : X) :
    𝒟.dyadicMaximalFunction ν f x =
      ⨆ (k : ℤ) (z : 𝒟.centers k) (_ : x ∈ 𝒟.cube k z),
        ⨍⁻ y in 𝒟.cube k z, ‖f y‖ₑ ∂ν :=
  (rfl)

/-- Every dyadic average over a cube containing `x` is at most `M_𝒟 f x`. -/
theorem setLAverage_le_dyadicMaximalFunction (𝒟 : DyadicSystem X μ) (ν : Measure X)
    (f : X → F) {k : ℤ} {z : 𝒟.centers k} {x : X} (hx : x ∈ 𝒟.cube k z) :
    ⨍⁻ y in 𝒟.cube k z, ‖f y‖ₑ ∂ν ≤ 𝒟.dyadicMaximalFunction ν f x :=
  le_iSup_of_le k (le_iSup_of_le z (le_iSup_of_le hx le_rfl))

/-- The integral of `‖f‖ₑ` over a cube of finite measure containing `x` is at most the measure of
the cube times `M_𝒟 f x`. -/
theorem setLIntegral_cube_le_measure_mul_dyadicMaximalFunction (𝒟 : DyadicSystem X μ)
    (ν : Measure X) (f : X → F) {k : ℤ} {z : 𝒟.centers k} {x : X} (hν : ν (𝒟.cube k z) ≠ ∞)
    (hx : x ∈ 𝒟.cube k z) :
    ∫⁻ y in 𝒟.cube k z, ‖f y‖ₑ ∂ν ≤ ν (𝒟.cube k z) * 𝒟.dyadicMaximalFunction ν f x := by
  rw [← measure_mul_setLAverage _ hν]
  gcongr
  exact 𝒟.setLAverage_le_dyadicMaximalFunction ν f hx

/-- If the average of `‖f‖ₑ` over every cube containing `x` is at most `a`, then
`M_𝒟 f x ≤ a`. -/
theorem dyadicMaximalFunction_le (𝒟 : DyadicSystem X μ) (ν : Measure X) {f : X → F}
    {x : X} {a : ℝ≥0∞} (h : ∀ (k : ℤ) (z : 𝒟.centers k), x ∈ 𝒟.cube k z →
      ⨍⁻ y in 𝒟.cube k z, ‖f y‖ₑ ∂ν ≤ a) :
    𝒟.dyadicMaximalFunction ν f x ≤ a :=
  iSup_le fun k ↦ iSup_le fun z ↦ iSup_le (h k z)

/-- `t < M_𝒟 f x` exactly when the average of `‖f‖ₑ` over some cube of `𝒟` containing `x`
exceeds `t`. -/
theorem lt_dyadicMaximalFunction_iff (𝒟 : DyadicSystem X μ) (ν : Measure X)
    {f : X → F} {x : X} {t : ℝ≥0∞} :
    t < 𝒟.dyadicMaximalFunction ν f x ↔
      ∃ (k : ℤ) (z : 𝒟.centers k), x ∈ 𝒟.cube k z ∧
        t < ⨍⁻ y in 𝒟.cube k z, ‖f y‖ₑ ∂ν := by
  simp only [dyadicMaximalFunction, lt_iSup_iff, exists_prop]

/-- The dyadic maximal function is the supremum of the averages over the unique cube of each
level that contains `x`. -/
theorem dyadicMaximalFunction_eq_iSup_centerOf (𝒟 : DyadicSystem X μ) (ν : Measure X)
    (f : X → F) (x : X) :
    𝒟.dyadicMaximalFunction ν f x =
      ⨆ k : ℤ, ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), ‖f y‖ₑ ∂ν := by
  refine le_antisymm (𝒟.dyadicMaximalFunction_le ν fun k z hx ↦ ?_) (iSup_le fun k ↦ ?_)
  · rw [𝒟.mem_cube_iff_eq_centerOf.1 hx]
    exact le_iSup (fun k : ℤ ↦ ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), ‖f y‖ₑ ∂ν) k
  · exact 𝒟.setLAverage_le_dyadicMaximalFunction ν f (𝒟.mem_cube_centerOf k x)

/-- The dyadic maximal function `M_𝒟 f` is measurable, for every `f`, measurable or not. -/
@[fun_prop]
theorem measurable_dyadicMaximalFunction (𝒟 : DyadicSystem X μ) (ν : Measure X) (f : X → F) :
    Measurable (𝒟.dyadicMaximalFunction ν f) := by
  rw [show 𝒟.dyadicMaximalFunction ν f = _ from
    funext (𝒟.dyadicMaximalFunction_eq_iSup_centerOf ν f)]
  -- The average over the level-`k` cube containing `x` is constant on each of the countably many
  -- measurable cubes of level `k`.
  refine .iSup fun k ↦ ?_
  have := (𝒟.countable_centers k).to_subtype
  simp only [← partition_index]
  exact (𝒟.partition k).measurable_piecewise (𝒟.measurableSet_cube k)
    (f := fun z _ ↦ ⨍⁻ y in 𝒟.cube k z, ‖f y‖ₑ ∂ν) fun _ ↦ measurable_const

/-- If `‖f‖ₑ ≤ ‖g‖ₑ` holds `ν`-almost everywhere, then `M_𝒟 f x ≤ M_𝒟 g x`. -/
theorem dyadicMaximalFunction_mono_ae (𝒟 : DyadicSystem X μ) (ν : Measure X) {F' : Type*}
    [ENorm F'] {f : X → F} {g : X → F'} {x : X} (h : ∀ᵐ y ∂ν, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    𝒟.dyadicMaximalFunction ν f x ≤ 𝒟.dyadicMaximalFunction ν g x :=
  𝒟.dyadicMaximalFunction_le ν fun _ _ hx =>
    (setLAverage_mono_ae _ h).trans (𝒟.setLAverage_le_dyadicMaximalFunction ν g hx)

/-- If `‖f‖ₑ = ‖g‖ₑ` holds `ν`-almost everywhere, then `M_𝒟 f x = M_𝒟 g x`. -/
theorem dyadicMaximalFunction_congr_ae (𝒟 : DyadicSystem X μ) (ν : Measure X) {F' : Type*}
    [ENorm F'] {f : X → F} {g : X → F'} {x : X} (h : ∀ᵐ y ∂ν, ‖f y‖ₑ = ‖g y‖ₑ) :
    𝒟.dyadicMaximalFunction ν f x = 𝒟.dyadicMaximalFunction ν g x :=
  le_antisymm (𝒟.dyadicMaximalFunction_mono_ae ν (h.mono fun _ hy => hy.le))
    (𝒟.dyadicMaximalFunction_mono_ae ν (h.mono fun _ hy => hy.ge))

/-- Replacing `f` by `‖f‖ₑ` leaves `M_𝒟 f` unchanged. -/
@[simp]
theorem dyadicMaximalFunction_enorm (𝒟 : DyadicSystem X μ) (ν : Measure X) (f : X → F) :
    𝒟.dyadicMaximalFunction ν (fun y => ‖f y‖ₑ) = 𝒟.dyadicMaximalFunction ν f :=
  funext fun _ => 𝒟.dyadicMaximalFunction_congr_ae ν (.of_forall fun _ => by simp)

/-- Every `f : X → F` admits a measurable minorant `v ≤ ‖f ·‖ₑ` with the same dyadic maximal
function. The measure `ν` need not be s-finite, since there are only countably many cubes. -/
theorem exists_measurable_le_dyadicMaximalFunction_eq (𝒟 : DyadicSystem X μ)
    (ν : Measure X) (f : X → F) :
    ∃ v : X → ℝ≥0∞, Measurable v ∧ (∀ x, v x ≤ ‖f x‖ₑ) ∧
      𝒟.dyadicMaximalFunction ν v = 𝒟.dyadicMaximalFunction ν f := by
  have (k : ℤ) := (𝒟.countable_centers k).to_subtype
  choose g hgm hgle hg using fun q : Σ k, 𝒟.centers k ↦
    exists_measurable_le_lintegral_eq (ν.restrict (𝒟.cube q.1 q.2)) fun x ↦ ‖f x‖ₑ
  have hle (x : X) : ⨆ q, g q x ≤ ‖f x‖ₑ := iSup_le fun q ↦ hgle q x
  refine ⟨fun x ↦ ⨆ q, g q x, .iSup hgm, hle, funext fun x ↦ le_antisymm
    (𝒟.dyadicMaximalFunction_mono_ae ν (.of_forall fun y ↦ by simpa using hle y))
    (𝒟.dyadicMaximalFunction_le ν fun k z hx ↦ ?_)⟩
  refine le_trans ?_ (𝒟.setLAverage_le_dyadicMaximalFunction ν _ hx)
  rw [setLAverage_eq, setLAverage_eq, hg ⟨k, z⟩]
  gcongr with y
  exact le_iSup (fun q ↦ g q y) ⟨k, z⟩

/-- The `L^∞` endpoint of the dyadic maximal inequality: `M_𝒟 f` is bounded by the essential
supremum of `‖f‖ₑ` against `ν`, with constant `1`. -/
theorem dyadicMaximalFunction_le_eLpNormEssSup (𝒟 : DyadicSystem X μ) (ν : Measure X) (f : X → F)
    (x : X) : 𝒟.dyadicMaximalFunction ν f x ≤ eLpNormEssSup f ν := by
  rw [eLpNormEssSup_eq_essSup_eNorm]
  exact 𝒟.dyadicMaximalFunction_le ν fun _ _ _ ↦ setLAverage_le_essSup _ _

/-- The dyadic maximal function of a function with finite `L^∞` seminorm is finite at every
point. -/
theorem dyadicMaximalFunction_lt_top_of_eLpNorm_top_ne_top [TopologicalSpace F]
    (𝒟 : DyadicSystem X μ) {f : X → F} (hf_top : eLpNorm f ∞ ν ≠ ∞) (x : X) :
    𝒟.dyadicMaximalFunction ν f x < ∞ :=
  (𝒟.dyadicMaximalFunction_le_eLpNormEssSup ν f x).trans_lt
    (eLpNormEssSup_le_eLpNorm_top.trans_lt hf_top.lt_top)

/-- The dyadic maximal function of a constant is at most its extended norm. No hypothesis on `ν` is
needed. -/
theorem dyadicMaximalFunction_const_le (𝒟 : DyadicSystem X μ) (ν : Measure X) (c : F) (x : X) :
    𝒟.dyadicMaximalFunction ν (fun _ ↦ c) x ≤ ‖c‖ₑ :=
  (𝒟.dyadicMaximalFunction_le_eLpNormEssSup ν _ x).trans
    (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun _ ↦ le_rfl))

/-- The dyadic maximal function of a constant is its extended norm at every point of a cube whose
measure is neither `0` nor `∞`. -/
theorem dyadicMaximalFunction_const_of_mem_cube (𝒟 : DyadicSystem X μ) {k : ℤ}
    {z : 𝒟.centers k} {x : X} (hx : x ∈ 𝒟.cube k z) (h0 : ν (𝒟.cube k z) ≠ 0)
    (htop : ν (𝒟.cube k z) ≠ ∞) (c : F) :
    𝒟.dyadicMaximalFunction ν (fun _ ↦ c) x = ‖c‖ₑ :=
  le_antisymm (𝒟.dyadicMaximalFunction_const_le ν c x) <|
    (setLAverage_const h0 htop ‖c‖ₑ).ge.trans (𝒟.setLAverage_le_dyadicMaximalFunction ν _ hx)

/-- The dyadic maximal function of a constant is its extended norm for any open positive, locally
finite measure, as for the uncentred maximal function
(`TauCeti.uncenteredMaximalFunction_const`). -/
@[simp]
theorem dyadicMaximalFunction_const (𝒟 : DyadicSystem X μ) (ν : Measure X) [ν.IsOpenPosMeasure]
    [IsLocallyFiniteMeasure ν] (c : F) (x : X) :
    𝒟.dyadicMaximalFunction ν (fun _ ↦ c) x = ‖c‖ₑ := by
  -- The cubes containing `x` shrink to `x`, so one of them has finite measure.
  obtain ⟨r, hr, hfin⟩ := (ν.finiteAt_nhds x).exists_mem_basis nhds_basis_ball
  have hC : 0 < 2 * 𝒟.C₀ := mul_pos two_pos 𝒟.C₀_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hr hC) 𝒟.δ_lt_one
  rw [lt_div_iff₀ hC, ← zpow_natCast] at hn
  have hx := 𝒟.mem_cube_centerOf n x
  have hsub : 𝒟.cube n (𝒟.centerOf n x) ⊆ ball x r :=
    (𝒟.cube_subset_ball n _).trans <| ball_subset_ball' <| by
      linarith [mem_ball'.1 (𝒟.cube_subset_ball n _ hx)]
  refine 𝒟.dyadicMaximalFunction_const_of_mem_cube hx ?_ (measure_ne_top_of_subset hsub hfin.ne) c
  exact ((measure_ball_pos ν _ (mul_pos 𝒟.c₀_pos (𝒟.δ_zpow_pos n))).trans_le
    (measure_mono (𝒟.ball_subset_cube n _))).ne'

/-- `M_𝒟` is positively homogeneous: `M_𝒟 (c • f) x = ‖c‖ₑ * M_𝒟 f x`. -/
@[simp]
theorem dyadicMaximalFunction_const_smul {𝕜 : Type*} [NNNorm 𝕜] [SMul 𝕜 F]
    [ENormSMulClass 𝕜 F] (𝒟 : DyadicSystem X μ) (ν : Measure X) (c : 𝕜) (f : X → F) (x : X) :
    𝒟.dyadicMaximalFunction ν (c • f) x = ‖c‖ₑ * 𝒟.dyadicMaximalFunction ν f x := by
  simp only [dyadicMaximalFunction, Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]
  exact iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ =>
    laverage_const_mul eNorm_ne_top _

/-- The dyadic maximal function of the zero function is zero. -/
@[simp]
theorem dyadicMaximalFunction_zero {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]
    (𝒟 : DyadicSystem X μ) (ν : Measure X) (x : X) :
    𝒟.dyadicMaximalFunction ν (0 : X → G) x = 0 := by
  simp [dyadicMaximalFunction]

/-- The dyadic maximal function is subadditive. Only the norm of the first summand need be
measurable. -/
theorem dyadicMaximalFunction_add_le {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]
    (𝒟 : DyadicSystem X μ) {ν : Measure X} {f g : X → G} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) ν)
    (x : X) :
    𝒟.dyadicMaximalFunction ν (f + g) x ≤
      𝒟.dyadicMaximalFunction ν f x + 𝒟.dyadicMaximalFunction ν g x :=
  𝒟.dyadicMaximalFunction_le ν fun _ _ hx ↦ (laverage_enorm_add_le hf.restrict).trans <|
    add_le_add (𝒟.setLAverage_le_dyadicMaximalFunction ν f hx)
      (𝒟.setLAverage_le_dyadicMaximalFunction ν g hx)

/-- Almost everywhere a function is dominated in extended norm by its dyadic maximal
function. Only the extended norm needs to be measurable. -/
theorem ae_enorm_le_dyadicMaximalFunction (𝒟 : DyadicSystem X μ) {D : ℝ≥0}
    [BorelSpace X] [IsLocallyFiniteMeasure ν]
    (hD : IsDoubling ν D) {f : X → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) ν) :
    ∀ᵐ x ∂ν, ‖f x‖ₑ ≤ 𝒟.dyadicMaximalFunction ν f x := by
  have hk (k : ℕ) : ∀ᵐ x ∂ν, min ‖f x‖ₑ k ≤ 𝒟.dyadicMaximalFunction ν f x := by
    let u := fun y ↦ (min ‖f y‖ₑ (k : ℝ≥0∞)).toReal
    have hu (y : X) : ‖u y‖ₑ = min ‖f y‖ₑ k :=
      (Real.eNorm_of_nonneg ENNReal.toReal_nonneg).trans
        (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) (min_le_right _ _)))
    have hi : LocallyIntegrable u ν := by
      refine (locallyIntegrable_const (k : ℝ)).mono_eNorm
        (hf.min aemeasurable_const).ennreal_toReal.aestronglyMeasurable ?_
      exact .of_forall fun y ↦ by simp [hu]
    filter_upwards [𝒟.ae_tendsto_setAverage_cube hD hi] with x hx
    rw [← hu]
    refine le_of_tendsto' hx.eNorm fun j ↦ (enorm_setAverage_le_setLAverage _ _ _).trans ?_
    exact (setLAverage_mono_ae _ (.of_forall fun y ↦ (hu y).trans_le (min_le_left _ _))).trans
      (𝒟.setLAverage_le_dyadicMaximalFunction ν f (𝒟.mem_cube_centerOf j x))
  filter_upwards [ae_all_iff.2 hk] with x hx
  by_contra! hlt
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hlt.ne_top
  exact (lt_min hlt hk).not_ge (hx k)

/-- **Comparison with the uncentred maximal function.** Let `𝒟` be a dyadic system on a
pseudometric measurable space and `ν` a measure that is doubling with constant `D`. Then at every
`x`, the dyadic maximal function `M_𝒟 f x` is at most
`D (C₀ / c₀) ^ (log₂ D)` times the uncentred maximal function of `f`. -/
theorem dyadicMaximalFunction_le_mul_uncenteredMaximalFunction (𝒟 : DyadicSystem X μ) {D : ℝ≥0}
    (hD : IsDoubling ν D) (f : X → F) (x : X) :
    𝒟.dyadicMaximalFunction ν f x ≤
      ENNReal.ofReal ((D : ℝ) * (𝒟.C₀ / 𝒟.c₀) ^ Real.logb 2 D) *
        uncenteredMaximalFunction ν f x := by
  refine 𝒟.dyadicMaximalFunction_le ν fun k z hx ↦ ?_
  have hν := hD.measure_ball_le_mul_measure_cube 𝒟 k z
  refine le_trans ?_ (mul_le_mul_right
    (setLAverage_le_uncenteredMaximalFunction ν f (𝒟.cube_subset_ball k z hx)) _)
  rcases eq_or_ne (ν (𝒟.cube k z)) ∞ with htop | hfin
  · rw [setLAverage_eq, htop, ENNReal.div_top]; exact zero_le
  have hBfin : ν (ball z.val (𝒟.C₀ * 𝒟.δ ^ k)) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hν
  exact (setLAverage_le_div_mul_setLAverage_of_subset (𝒟.cube_subset_ball k z) hBfin).trans
    (mul_le_mul_left (ENNReal.div_le_of_le_mul hν) _)

end TauCeti.DyadicSystem
