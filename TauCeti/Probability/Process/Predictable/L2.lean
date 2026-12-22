/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.OfMeasureLE
public import TauCeti.Probability.Process.Predictable.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim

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
* `MeasureTheory.IsStronglyPredictable.toL2Predictable`: the class of a square-integrable
  predictable process.

## Main statements

* `MeasureTheory.IsStronglyPredictable.memLp_trim`: a strongly predictable process in `Lᵖ(ν)` is
  in `Lᵖ` of the restriction of `ν` to the predictable σ-algebra.
* `MeasureTheory.IsStronglyPredictable.norm_toL2Predictable`: the norm of the class of `V` is the
  `L²(ν)` norm of `V`.
* `TauCeti.L2Predictable.exists_toL2Predictable_eq`: every element is the class of a predictable
  process.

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

open MeasureTheory Function
open scoped ENNReal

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

variable [NormedSpace ℝ E] {μ ρ : Measure (ι × Ω)}

variable (E 𝓕) in
/-- Pass to a smaller measure on time × sample space, keeping the same predictable process.
For stochastic integration this transports an integrand to the measure of a stopped martingale. -/
noncomputable def ofMeasureLE (h : μ ≤ ν) :
    L2Predictable E 𝓕 ν →L[ℝ] L2Predictable E 𝓕 μ :=
  Lp.ofMeasureLE (trim_mono 𝓕.predictable_le_prod h)

variable (E 𝓕) in
/-- Predictable transport acts by ordinary Lᵖ transport on the predictable σ-algebra. -/
theorem ofMeasureLE_eq (h : μ ≤ ν) :
    ofMeasureLE E 𝓕 h = Lp.ofMeasureLE (trim_mono 𝓕.predictable_le_prod h) := (rfl)

variable (E 𝓕) in
/-- Predictable transport is Mathlib's change of measure on the trimmed measures. -/
theorem ofMeasureLE_def (h : μ ≤ ν) :
    ofMeasureLE E 𝓕 h = Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top
      ((trim_mono 𝓕.predictable_le_prod h).trans_eq (one_smul _ _).symm) := by
  rw [ofMeasureLE_eq, Lp.ofMeasureLE_def]

/-- The transported class has the same representative almost everywhere for the smaller
measure trimmed to the predictable σ-algebra. -/
theorem coeFn_ofMeasureLE (h : μ ≤ ν) (f : L2Predictable E 𝓕 ν) :
    ofMeasureLE E 𝓕 h f =ᵐ[μ.trim 𝓕.predictable_le_prod] f := by
  rw [ofMeasureLE_eq]
  exact Lp.coeFn_ofMeasureLE _ f

/-- Changing measure commutes with forming the class of a predictable process. -/
@[simp]
theorem ofMeasureLE_toL2Predictable (h : μ ≤ ν) (hV : IsStronglyPredictable 𝓕 V)
    (hmem : MemLp (uncurry V) 2 ν) :
    ofMeasureLE E 𝓕 h (hV.toL2Predictable hmem) =
      hV.toL2Predictable (hmem.mono_measure h) := by
  apply Lp.ext
  have hle := ae_mono (trim_mono 𝓕.predictable_le_prod h)
  exact (coeFn_ofMeasureLE h _).trans <|
    ((hV.coeFn_toL2Predictable hmem).filter_mono hle).trans (hV.coeFn_toL2Predictable _).symm

/-- Passing to a smaller measure is contractive. -/
theorem norm_ofMeasureLE_le (h : μ ≤ ν) : ‖ofMeasureLE E 𝓕 h‖ ≤ 1 := by
  rw [ofMeasureLE_def]
  simpa using Lp.norm_LpToLpOfMeasureLeSMul_le (p := 2) (E := E) ENNReal.one_ne_top
    (show μ.trim 𝓕.predictable_le_prod ≤ (1 : ℝ≥0∞) • ν.trim 𝓕.predictable_le_prod by
      rw [one_smul]
      exact trim_mono 𝓕.predictable_le_prod h)

/-- Keeping the measure fixed acts by the identity. -/
@[simp]
theorem ofMeasureLE_refl :
    ofMeasureLE E 𝓕 (le_refl ν) = ContinuousLinearMap.id ℝ (L2Predictable E 𝓕 ν) := by
  rw [ofMeasureLE_eq, Lp.ofMeasureLE_refl]

/-- Successive changes of measure keep the original representative. -/
@[simp]
theorem ofMeasureLE_ofMeasureLE (h : μ ≤ ν) (k : ρ ≤ μ) (f : L2Predictable E 𝓕 ν) :
    ofMeasureLE E 𝓕 k (ofMeasureLE E 𝓕 h f) = ofMeasureLE E 𝓕 (k.trans h) f := by
  simp only [ofMeasureLE_eq]
  exact Lp.ofMeasureLE_ofMeasureLE (trim_mono 𝓕.predictable_le_prod h)
    (trim_mono 𝓕.predictable_le_prod k) f

end TauCeti.L2Predictable
