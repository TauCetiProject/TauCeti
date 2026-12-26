/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.OfMeasureLE
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
public import TauCeti.Probability.Process.Predictable.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.SetLIntegral

/-!
# The `L²` space of predictable processes

For a filtration `𝓕` indexed by a linear order `ι` with a least element and a measure `ν` on
`ι × Ω`, `L2Predictable E 𝓕 ν` is the space `L²(ι × Ω, 𝒫, ν|_𝒫; E)`, where `𝒫` is the predictable
σ-algebra and `ν|_𝒫` is the restriction of `ν` to `𝒫`. For the Doléans measure of the predictable
quadratic variation of a square-integrable martingale, it is the space of integrands of the
isometric stochastic integral. The measure `ν` is not assumed to be a product: a Doléans measure is
not one in general.

An `E`-valued strongly predictable process `V` which is square integrable for `ν` has a class
`IsStronglyPredictable.toL2Predictable` in this space. Its norm is the `L²(ν)` norm of `V`, two
processes have the same class exactly when they are equal `ν`-almost everywhere, and every element
of the space is such a class. No separability of `E` is assumed: only strong measurability is used,
so operator-valued integrands are covered.

## Main definitions

* `TauCeti.L2Predictable E 𝓕 ν`: the `L²` space of predictable processes for `ν`.
* `TauCeti.L2Predictable.ofMeasureLE`: the contraction to a smaller measure, preserving
  representatives and compatible with successive changes of measure.
* `TauCeti.L2Predictable.indicatorCLM`: multiplication by the indicator of a predictable set.
* `MeasureTheory.IsStronglyPredictable.toL2Predictable`: the class of a square-integrable
  predictable process.

## Main statements

* `MeasureTheory.IsStronglyPredictable.memLp_trim`: a strongly predictable process in `Lᵖ(ν)` is
  in `Lᵖ` of the restriction of `ν` to the predictable σ-algebra.
* `MeasureTheory.IsStronglyPredictable.norm_toL2Predictable`: the norm of the class of `V` is the
  `L²(ν)` norm of `V`.
* `TauCeti.L2Predictable.exists_toL2Predictable_eq`: every element is the class of a predictable
  process.
* `TauCeti.L2Predictable.continuous_setLIntegral_eNorm_sq`: the integral of `‖V‖²` over a
  predictable set is a continuous function of `V`.
* `TauCeti.L2Predictable.tendsto_indicatorCLM`: the cut-offs of `V` to a converging sequence of
  predictable sets converge in `L²(ν)`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §20.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/L2M.lean` by Rémy Degenne, declarations `L2Predictable`,
`IsStronglyPredictable.memLp_trim`, `IsStronglyPredictable.toL2Predictable`,
`IsStronglyPredictable.coeFn_toL2Predictable` and `IsStronglyPredictable.norm_toL2Predictable`.
-/

public section

open Filter MeasureTheory Function
open scoped ENNReal Topology

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderClosedTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] {𝓕 : Filtration ι mΩ} {ν : Measure (ι × Ω)} {V W : ι → Ω → E}

namespace TauCeti

/-- The `L²` space of predictable processes with values in `E`, for a measure `ν` on `ι × Ω`: the
space `L²(ι × Ω, 𝒫, ν|_𝒫; E)`, where `𝒫` is the predictable σ-algebra of `𝓕`. -/
abbrev L2Predictable (E : Type*) [NormedAddCommGroup E] (𝓕 : Filtration ι mΩ)
    (ν : Measure (ι × Ω)) : Type _ :=
  Lp E 2 (ν.trim 𝓕.predictable_le_prod)

end TauCeti

open TauCeti

namespace MeasureTheory.IsStronglyPredictable

/-- A strongly predictable process in `Lᵖ(ν)` is in `Lᵖ` of the restriction of `ν` to the
predictable σ-algebra. -/
theorem memLp_trim {p : ℝ≥0∞} (hV : IsStronglyPredictable 𝓕 V) (hV_mem : MemLp (uncurry V) p ν) :
    MemLp (uncurry V) p (ν.trim 𝓕.predictable_le_prod) :=
  memLp_iff.2 ((inhmgELpNorm_trim 𝓕.predictable_le_prod hV.stronglyMeasurable_uncurry).trans_lt
    (memLp_iff.1 hV_mem))

/-- The class in `L2Predictable E 𝓕 ν` of a strongly predictable process which is square integrable
for `ν`. -/
noncomputable def toL2Predictable (hV : IsStronglyPredictable 𝓕 V)
    (hV_mem : MemLp (uncurry V) 2 ν) : L2Predictable E 𝓕 ν :=
  (hV.memLp_trim hV_mem).toLp (uncurry V)

/-- The class of a square-integrable predictable process is its class in `Lp`. -/
theorem toL2Predictable_def (hV : IsStronglyPredictable 𝓕 V) (hV_mem : MemLp (uncurry V) 2 ν) :
    hV.toL2Predictable hV_mem = (hV.memLp_trim hV_mem).toLp (uncurry V) :=
  (rfl)

/-- The class of a square-integrable predictable process is represented by this process. -/
theorem coeFn_toL2Predictable (hV : IsStronglyPredictable 𝓕 V) (hV_mem : MemLp (uncurry V) 2 ν) :
    hV.toL2Predictable hV_mem =ᵐ[ν.trim 𝓕.predictable_le_prod] uncurry V :=
  MemLp.coeFn_toLp _

/-- Two square-integrable predictable processes have the same class exactly when they are equal
`ν`-almost everywhere. -/
@[simp]
theorem toL2Predictable_eq_toL2Predictable_iff (hV : IsStronglyPredictable 𝓕 V)
    (hV_mem : MemLp (uncurry V) 2 ν) (hW : IsStronglyPredictable 𝓕 W)
    (hW_mem : MemLp (uncurry W) 2 ν) :
    hV.toL2Predictable hV_mem = hW.toL2Predictable hW_mem ↔ uncurry V =ᵐ[ν] uncurry W :=
  (MemLp.toLp_eq_toLp_iff _ _).trans
    (hV.stronglyMeasurable_uncurry.ae_eq_trim_iff _ hW.stronglyMeasurable_uncurry)

/-- The extended norm of the class of a predictable process is its `L²(ν)` seminorm. -/
@[simp]
theorem eNorm_toL2Predictable (hV : IsStronglyPredictable 𝓕 V)
    (hV_mem : MemLp (uncurry V) 2 ν) :
    ‖hV.toL2Predictable hV_mem‖ₑ = eLpNorm (uncurry V) 2 ν := by
  rw [toL2Predictable_def, Lp.eNorm_toLp,
    eLpNorm_trim 𝓕.predictable_le_prod hV.stronglyMeasurable_uncurry]

/-- The norm of the class of a predictable process is its `L²(ν)` norm. -/
@[simp]
theorem norm_toL2Predictable (hV : IsStronglyPredictable 𝓕 V)
    (hV_mem : MemLp (uncurry V) 2 ν) :
    ‖hV.toL2Predictable hV_mem‖ = (eLpNorm (uncurry V) 2 ν).toReal := by
  rw [toL2Predictable_def, Lp.norm_toLp,
    eLpNorm_trim 𝓕.predictable_le_prod hV.stronglyMeasurable_uncurry]

-- In the statements below, `by exact` identifies the uncurrying of a pointwise operation on
-- processes with the pointwise operation on their uncurryings.

/-- The class of the zero process is zero. -/
@[simp]
theorem toL2Predictable_zero (h : IsStronglyPredictable 𝓕 (0 : ι → Ω → E))
    (h_mem : MemLp (uncurry (0 : ι → Ω → E)) 2 ν) : h.toL2Predictable h_mem = 0 :=
  MemLp.toLp_zero _

/-- The class of a sum of square-integrable predictable processes is the sum of their classes. -/
theorem toL2Predictable_add (hV : IsStronglyPredictable 𝓕 V) (hV_mem : MemLp (uncurry V) 2 ν)
    (hW : IsStronglyPredictable 𝓕 W) (hW_mem : MemLp (uncurry W) 2 ν) :
    toL2Predictable (V := V + W) (by exact hV.add hW) (by exact hV_mem.add hW_mem) =
      hV.toL2Predictable hV_mem + hW.toL2Predictable hW_mem :=
  MemLp.toLp_add _ _

/-- The class of the opposite of a square-integrable predictable process is the opposite of its
class. -/
theorem toL2Predictable_neg (hV : IsStronglyPredictable 𝓕 V) (hV_mem : MemLp (uncurry V) 2 ν) :
    toL2Predictable (V := -V)
      (by exact .of_stronglyMeasurable_uncurry hV.stronglyMeasurable_uncurry.neg)
      (by exact hV_mem.neg) = -hV.toL2Predictable hV_mem :=
  MemLp.toLp_neg _

/-- The class of a difference of square-integrable predictable processes is the difference of their
classes. -/
theorem toL2Predictable_sub (hV : IsStronglyPredictable 𝓕 V) (hV_mem : MemLp (uncurry V) 2 ν)
    (hW : IsStronglyPredictable 𝓕 W) (hW_mem : MemLp (uncurry W) 2 ν) :
    toL2Predictable (V := V - W)
      (by
        exact .of_stronglyMeasurable_uncurry
          (hV.stronglyMeasurable_uncurry.sub hW.stronglyMeasurable_uncurry))
      (by exact hV_mem.sub hW_mem) = hV.toL2Predictable hV_mem - hW.toL2Predictable hW_mem :=
  MemLp.toLp_sub _ _

/-- The class of a constant multiple of a square-integrable predictable process is the multiple of
its class. -/
theorem toL2Predictable_const_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (c : 𝕜) (hV : IsStronglyPredictable 𝓕 V) (hV_mem : MemLp (uncurry V) 2 ν) :
    toL2Predictable (V := c • V)
      (by exact .of_stronglyMeasurable_uncurry (hV.stronglyMeasurable_uncurry.const_smul c))
      (by exact hV_mem.const_smul c) = c • hV.toL2Predictable hV_mem :=
  MemLp.toLp_const_smul c _

end MeasureTheory.IsStronglyPredictable

/-- Every element of `L2Predictable E 𝓕 ν` is the class of a strongly predictable process which is
square integrable for `ν`. -/
theorem TauCeti.L2Predictable.exists_toL2Predictable_eq (f : L2Predictable E 𝓕 ν) :
    ∃ (V : ι → Ω → E) (hV : IsStronglyPredictable 𝓕 V) (hV_mem : MemLp (uncurry V) 2 ν),
      hV.toL2Predictable hV_mem = f := by
  have hV : IsStronglyPredictable 𝓕 (curry f) := by
    rw [IsStronglyPredictable, uncurry_curry]
    exact Lp.stronglyMeasurable f
  have hV_mem : MemLp (uncurry (curry f)) 2 ν := by
    rw [uncurry_curry]
    exact memLp_of_memLp_trim 𝓕.predictable_le_prod (Lp.memLp f)
  refine ⟨curry f, hV, hV_mem, Lp.ext ?_⟩
  simpa only [uncurry_curry] using hV.coeFn_toL2Predictable hV_mem

namespace TauCeti.L2Predictable

/-- The integral of `‖V‖²` over a predictable set is a continuous function of the predictable
process `V ∈ L²(ν)`. -/
theorem continuous_setLIntegral_eNorm_sq {S : Set (ι × Ω)} (hS : MeasurableSet[𝓕.predictable] S) :
    Continuous fun V : L2Predictable E 𝓕 ν ↦ ∫⁻ q in S, ‖V q‖ₑ ^ 2 ∂ν := by
  have h (V : L2Predictable E 𝓕 ν) : ∫⁻ q in S, ‖V q‖ₑ ^ 2 ∂ν =
      ∫⁻ q in S, ‖V q‖ₑ ^ 2 ∂(ν.trim 𝓕.predictable_le_prod) :=
    (setLIntegral_trim 𝓕.predictable_le_prod ((Lp.stronglyMeasurable V).eNorm.pow_const 2) hS).symm
  simp_rw [h]
  exact Lp.continuous_setLIntegral_eNorm_sq S

variable [NormedSpace ℝ E] {μ : Measure (ι × Ω)}

/-- Multiply a predictable process by the indicator of a predictable set, as a continuous linear map
of `L²(ν)`. For the stochastic interval `⟦⊥, τ⟧` of a stopping time `τ` this cuts an integrand off
after `τ`. -/
noncomputable abbrev indicatorCLM {S : Set (ι × Ω)} (hS : MeasurableSet[𝓕.predictable] S) :
    L2Predictable E 𝓕 ν →L[ℝ] L2Predictable E 𝓕 ν :=
  letI := 𝓕.predictable
  Lp.indicatorMultiplication ℝ 2 hS

/-- The product of a predictable process by the indicator of a predictable set is represented by
the pointwise product. -/
theorem coeFn_indicatorCLM {S : Set (ι × Ω)} (hS : MeasurableSet[𝓕.predictable] S)
    (V : L2Predictable E 𝓕 ν) :
    indicatorCLM hS V =ᵐ[ν.trim 𝓕.predictable_le_prod] S.indicator V := by
  let := 𝓕.predictable
  exact Lp.indicatorMultiplication_ae hS V

/-- Multiplication by the indicator of a predictable set commutes with forming the class of a
predictable process. -/
theorem indicatorCLM_toL2Predictable {S : Set (ι × Ω)} (hS : MeasurableSet[𝓕.predictable] S)
    (hV : IsStronglyPredictable 𝓕 V) (hV_mem : MemLp (uncurry V) 2 ν)
    (hW : IsStronglyPredictable 𝓕 W) (hW_mem : MemLp (uncurry W) 2 ν)
    (h : uncurry W = S.indicator (uncurry V)) :
    indicatorCLM hS (hV.toL2Predictable hV_mem) = hW.toL2Predictable hW_mem := by
  refine Lp.ext ((coeFn_indicatorCLM hS _).trans ?_)
  exact (hV.coeFn_toL2Predictable hV_mem).indicator.trans
    (h ▸ (hW.coeFn_toL2Predictable hW_mem).symm)

/-- Multiplication by the indicator of a predictable set does not increase the norm. -/
theorem norm_indicatorCLM_apply_le {S : Set (ι × Ω)} (hS : MeasurableSet[𝓕.predictable] S)
    (V : L2Predictable E 𝓕 ν) : ‖indicatorCLM hS V‖ ≤ ‖V‖ := by
  let := 𝓕.predictable
  exact Lp.norm_indicatorMultiplication_apply_le hS V

/-- The cut-offs of a predictable process to a predictable set and to its complement add up to the
process. -/
theorem indicatorCLM_add_compl {S : Set (ι × Ω)} (hS : MeasurableSet[𝓕.predictable] S)
    (V : L2Predictable E 𝓕 ν) : indicatorCLM hS V + indicatorCLM hS.compl V = V := by
  let := 𝓕.predictable
  exact Lp.indicatorMultiplication_add_compl hS V

/-- If almost every point belongs to `S n` for large `n` if and only if it belongs to `T`, then the
cut-offs of `V ∈ L²(ν)` to the predictable sets `S n` converge in `L²(ν)` to the cut-off to `T`. -/
theorem tendsto_indicatorCLM {S : ℕ → Set (ι × Ω)} {T : Set (ι × Ω)}
    (hS : ∀ n, MeasurableSet[𝓕.predictable] (S n)) (hT : MeasurableSet[𝓕.predictable] T)
    (h : ∀ᵐ q ∂ν.trim 𝓕.predictable_le_prod, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ T)
    (V : L2Predictable E 𝓕 ν) :
    Tendsto (fun n ↦ indicatorCLM (hS n) V) atTop (𝓝 (indicatorCLM hT V)) := by
  let := 𝓕.predictable
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine tendsto_eLpNorm_sub_of_ae_tendsto_of_eNorm_le ENNReal.ofNat_ne_top
    (.of_forall fun n ↦ Lp.aestronglyMeasurable _) (Lp.memLp V).eNorm (.of_forall fun n ↦ ?_) ?_
  · filter_upwards [coeFn_indicatorCLM (hS n) V] with q hq
    exact hq ▸ eNorm_indicator_le_eNorm_self _ _
  · filter_upwards [ae_all_iff.2 fun n ↦ coeFn_indicatorCLM (hS n) V, coeFn_indicatorCLM hT V, h]
      with q hq hqT hqS
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hqS] with n hn
    rw [hq n, hqT]
    exact Set.indicator_eq_indicator hn.symm rfl

variable (E 𝓕) in
/-- Pass to a smaller measure on time × sample space, keeping the same predictable process.
For stochastic integration this transports an integrand to the measure of a stopped martingale. -/
noncomputable abbrev ofMeasureLE (h : μ ≤ ν) :
    L2Predictable E 𝓕 ν →L[ℝ] L2Predictable E 𝓕 μ :=
  Lp.ofMeasureLE (trim_mono 𝓕.predictable_le_prod h)

/-- Changing measure commutes with forming the class of a predictable process. -/
@[simp]
theorem ofMeasureLE_toL2Predictable (h : μ ≤ ν) (hV : IsStronglyPredictable 𝓕 V)
    (hmem : MemLp (uncurry V) 2 ν) :
    ofMeasureLE E 𝓕 h (hV.toL2Predictable hmem) =
      hV.toL2Predictable (hmem.mono_measure h) := by
  rw [ofMeasureLE, hV.toL2Predictable_def, hV.toL2Predictable_def, Lp.ofMeasureLE_toLp]

end TauCeti.L2Predictable
