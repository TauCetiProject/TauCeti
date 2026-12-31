/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.Convergence
public import TauCeti.MeasureTheory.Measure.Lebesgue.WeightedArea
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Bergman spaces on open subsets of the complex plane

For an open set `U ⊆ ℂ` and a measure `μ` on `ℂ`, the weighted Bergman space
`TauCeti.weightedBergmanSpace F U μ` is the subspace of native `L²(μ)` classes with a
representative holomorphic on `U`. Its norm is the actual `L²(μ)` norm, rather than an auxiliary
supremum norm. Values may lie in a complete complex normed space; in particular, scalar values give
the classical spaces. The Bergman space `TauCeti.bergmanSpace F U` is the case
`μ = volume.restrict U`.

The theory uses two hypotheses on `μ`, bundled as the class `TauCeti.IsBergmanMeasure U μ`: `μ` is
concentrated on `U`, and on each compact subset of `U` Lebesgue measure is at most a finite
multiple of `μ`. Lebesgue measure on `U` satisfies both. Every weighted area measure `w dA` on `U`
is concentrated on `U` (`TauCeti.ae_mem_weightedAreaMeasure`), and a weight continuous and positive
on `U` gives the domination (`TauCeti.exists_restrict_le_smul_weightedAreaMeasure`), so such a
weighted area measure is a Bergman measure (`TauCeti.isBergmanMeasure_weightedAreaMeasure`).

Under these hypotheses, for complete values, the mean-value property bounds the values of a
holomorphic representative on a compact subset of `U` by its `L²(μ)` norm, so the weighted Bergman
space is closed (`TauCeti.WeightedBergmanSpace.isClosed`), hence a Banach space
(`TauCeti.WeightedBergmanSpace.instCompleteSpace`), and evaluation of the holomorphic representative
at a point of `U` is a continuous linear map (`TauCeti.WeightedBergmanSpace.evalCLM`).

The unweighted spaces are the analytic Banach stages used for holomorphic Čech cochains in
Forster's finiteness argument for compact Riemann-surface cohomology. Weighted area measures such as
`y ^ α dx dy` on the upper half-plane give the setting of the holomorphic discrete series of
`PSL₂(ℝ)`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, §14.
* J. B. Conway, *Functions of One Complex Variable II*, Chapter 18, §1.
* Goodman–de la Harpe–Jones, *Coxeter Graphs and Towers of Algebras*, §3.3, pp. 142–148
  (square-integrable representations and the holomorphic discrete series of `PSL₂(ℝ)`).
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology
open scoped ENNReal

namespace TauCeti

/-- A measure `μ` on `ℂ` is a *Bergman measure* for the open set `U` if it is concentrated on `U`
and, on each compact subset of `U`, Lebesgue measure is at most a finite multiple of `μ`. Under
these hypotheses the classes in `L²(μ)` with a holomorphic representative on `U` have continuous
point evaluations and, for complete `F`, form a Banach space. -/
class IsBergmanMeasure (U : Opens ℂ) (μ : Measure ℂ) : Prop where
  /-- The measure is concentrated on `U`. -/
  ae_mem : ∀ᵐ x ∂μ, x ∈ U
  /-- On each compact subset of `U`, Lebesgue measure is at most a finite multiple of `μ`. -/
  exists_restrict_le_smul :
    ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∃ c ≠ ∞, volume.restrict K ≤ c • μ

/-- Lebesgue measure on `U` is a Bergman measure for `U`. -/
instance (U : Opens ℂ) : IsBergmanMeasure U (volume.restrict (U : Set ℂ)) where
  ae_mem := ae_restrict_mem U.isOpen.measurableSet
  exists_restrict_le_smul _ _ hKU :=
    ⟨1, ENNReal.one_ne_top, by simpa using Measure.restrict_mono_set volume hKU⟩

/-- A weighted area measure on `U` whose weight is continuous and positive on `U` is a Bergman
measure for `U`. -/
theorem isBergmanMeasure_weightedAreaMeasure {U : Opens ℂ} {w : ℂ → ℝ} (hw : ContinuousOn w U)
    (hpos : ∀ z ∈ U, 0 < w z) : IsBergmanMeasure U (weightedAreaMeasure U w) where
  ae_mem := ae_mem_weightedAreaMeasure U.isOpen.measurableSet
  exists_restrict_le_smul _ hK hKU := exists_restrict_le_smul_weightedAreaMeasure hw hpos hK hKU

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] (U : Opens ℂ) (μ : Measure ℂ)

/-- The weighted Bergman space: the native `L²(μ)` subspace of classes admitting a representative
holomorphic on `U`. -/
def weightedBergmanSpace : Submodule ℂ (Lp F 2 μ) where
  carrier := {u | ∃ f : ℂ → F, DifferentiableOn ℂ f U ∧ u =ᵐ[μ] f}
  zero_mem' := ⟨0, differentiableOn_const 0, by simpa using Lp.coeFn_zero F 2 μ⟩
  add_mem' := by
    rintro u v ⟨f, hf, hu⟩ ⟨g, hg, hv⟩
    exact ⟨f + g, hf.add hg, (Lp.coeFn_add u v).trans (hu.add hv)⟩
  smul_mem' := by
    rintro c u ⟨f, hf, hu⟩
    exact ⟨c • f, hf.const_smul c, (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩

/-- Membership in the weighted Bergman space means that the class has a representative
holomorphic on `U`. -/
@[simp]
theorem mem_weightedBergmanSpace_iff {u : Lp F 2 μ} :
    u ∈ weightedBergmanSpace F U μ ↔ ∃ f : ℂ → F, DifferentiableOn ℂ f U ∧ u =ᵐ[μ] f :=
  Iff.rfl

/-- The Bergman space: the native `L²` subspace, for Lebesgue measure on `U`, of classes admitting
a holomorphic representative on `U`. -/
abbrev bergmanSpace : Submodule ℂ (Lp F 2 (volume.restrict (U : Set ℂ))) :=
  weightedBergmanSpace F U (volume.restrict (U : Set ℂ))

namespace WeightedBergmanSpace

variable {F U μ}

section Representatives

/-- An ambient representative, holomorphic on `U`. For a Bergman measure its values on `U` are
unique (`TauCeti.WeightedBergmanSpace.eqOn_representative`). -/
def representative (u : weightedBergmanSpace F U μ) : ℂ → F := u.property.choose

/-- The chosen representative is holomorphic on the defining open set. -/
theorem differentiableOn_representative (u : weightedBergmanSpace F U μ) :
    DifferentiableOn ℂ (representative u) U := u.property.choose_spec.1

/-- The chosen representative represents the original native `L²` class. -/
theorem coeFn_ae_eq_representative (u : weightedBergmanSpace F U μ) :
    (u : Lp F 2 μ) =ᵐ[μ] representative u := u.property.choose_spec.2

/-- The norm of an element of the Bergman space is the `L²(μ)` norm of its chosen
representative. -/
theorem eLpNorm_representative (u : weightedBergmanSpace F U μ) :
    eLpNorm (representative u) 2 μ = ENNReal.ofReal ‖u‖ := by
  rw [← Submodule.norm_coe, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
    eLpNorm_congr_ae (coeFn_ae_eq_representative u)]

/-- The square norm of an element of the Bergman space is the integral of the square norm of its
chosen representative. -/
theorem lintegral_enorm_representative_sq (u : weightedBergmanSpace F U μ) :
    ∫⁻ z, ‖representative u z‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖u‖ ^ 2) := by
  have h := eLpNorm_representative u
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    ((Lp.aestronglyMeasurable _).congr (coeFn_ae_eq_representative u))] at h
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h
  rw [ENNReal.ofReal_pow (norm_nonneg u), ← h, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Construct a weighted Bergman class from an actual holomorphic square-integrable function. -/
def of (f : ℂ → F) (hf : DifferentiableOn ℂ f U) (hm : MemLp f 2 μ) :
    weightedBergmanSpace F U μ :=
  ⟨hm.toLp f, (mem_weightedBergmanSpace_iff F U μ).mpr ⟨f, hf, hm.coeFn_toLp⟩⟩

/-- The constructor preserves its function almost everywhere. -/
theorem coeFn_of (f : ℂ → F) (hf : DifferentiableOn ℂ f U) (hm : MemLp f 2 μ) :
    (of f hf hm : Lp F 2 μ) =ᵐ[μ] f :=
  hm.coeFn_toLp

/-- The norm of a constructed weighted Bergman class is the actual `L²(μ)` norm of its
function. -/
theorem norm_of (f : ℂ → F) (hf : DifferentiableOn ℂ f U) (hm : MemLp f 2 μ) :
    ‖of f hf hm‖ = (eLpNorm f 2 μ).toReal :=
  Lp.norm_toLp f hm

variable [IsBergmanMeasure U μ]

/-- For a Bergman measure, any holomorphic representative agrees with the chosen one on `U`. -/
theorem eqOn_representative {u : weightedBergmanSpace F U μ} {f : ℂ → F}
    (hf : DifferentiableOn ℂ f U) (hu : (u : Lp F 2 μ) =ᵐ[μ] f) :
    EqOn (representative u) f U := by
  intro x hx
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 U.isOpen x hx
  obtain ⟨c, -, hle⟩ := IsBergmanMeasure.exists_restrict_le_smul (U := U) (μ := μ) _
    (isCompact_closedBall x (r / 2))
    ((closedBall_subset_ball (half_lt_self hr)).trans hrU)
  have hac : volume.restrict (ball x (r / 2)) ≪ μ := Measure.absolutelyContinuous_of_le_smul
    ((Measure.restrict_mono_set volume ball_subset_closedBall).trans hle)
  have hball : ball x (r / 2) ⊆ U := (ball_subset_ball (half_le_self hr.le)).trans hrU
  exact Measure.eqOn_open_of_ae_eq (μ := volume) (U := ball x (r / 2))
    (hac.ae_le ((coeFn_ae_eq_representative u).symm.trans hu)) isOpen_ball
    ((differentiableOn_representative u).continuousOn.mono hball) (hf.continuousOn.mono hball)
    (mem_ball_self (half_pos hr))

/-- For a Bergman measure, classes are determined by their holomorphic representatives on the open
set. -/
@[ext]
theorem ext {u v : weightedBergmanSpace F U μ}
    (h : ∀ x ∈ U, representative u x = representative v x) : u = v := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [coeFn_ae_eq_representative u, coeFn_ae_eq_representative v,
    IsBergmanMeasure.ae_mem (U := U) (μ := μ)] with x h1 h2 hx
  rw [h1, h2, h x hx]

@[simp]
theorem representative_of (f : ℂ → F) (hf : DifferentiableOn ℂ f U) (hm : MemLp f 2 μ) {x : ℂ}
    (hx : x ∈ U) : representative (of f hf hm) x = f x :=
  eqOn_representative hf (coeFn_of f hf hm) hx

@[simp]
theorem representative_zero {x : ℂ} (hx : x ∈ U) :
    representative (0 : weightedBergmanSpace F U μ) x = 0 :=
  eqOn_representative (differentiableOn_const 0) (Lp.coeFn_zero F 2 _) hx

@[simp]
theorem representative_add (u v : weightedBergmanSpace F U μ) {x : ℂ} (hx : x ∈ U) :
    representative (u + v) x = representative u x + representative v x :=
  eqOn_representative ((differentiableOn_representative u).add
    (differentiableOn_representative v)) ((Lp.coeFn_add _ _).trans
      ((coeFn_ae_eq_representative u).add (coeFn_ae_eq_representative v))) hx

@[simp]
theorem representative_smul (c : ℂ) (u : weightedBergmanSpace F U μ) {x : ℂ} (hx : x ∈ U) :
    representative (c • u) x = c • representative u x :=
  eqOn_representative ((differentiableOn_representative u).const_smul c)
    ((Lp.coeFn_smul c _).trans ((coeFn_ae_eq_representative u).const_smul c)) hx

@[simp]
theorem representative_neg (u : weightedBergmanSpace F U μ) {x : ℂ} (hx : x ∈ U) :
    representative (-u) x = -representative u x :=
  eqOn_representative (differentiableOn_representative u).neg
    ((Lp.coeFn_neg _).trans (coeFn_ae_eq_representative u).neg) hx

@[simp]
theorem representative_sub (u v : weightedBergmanSpace F U μ) {x : ℂ} (hx : x ∈ U) :
    representative (u - v) x = representative u x - representative v x :=
  eqOn_representative ((differentiableOn_representative u).sub
    (differentiableOn_representative v)) ((Lp.coeFn_sub _ _).trans
      ((coeFn_ae_eq_representative u).sub (coeFn_ae_eq_representative v))) hx

end Representatives

variable [CompleteSpace F] [IsBergmanMeasure U μ]

/-- **Weighted Bergman spaces are closed.** For a Bergman measure and complete values, the classes
with a holomorphic representative form a closed subspace of native `L²(μ)`. -/
theorem isClosed : IsClosed (weightedBergmanSpace F U μ : Set (Lp F 2 μ)) := by
  refine IsSeqClosed.isClosed fun v u hv hlim ↦ ?_
  choose f hf hu using hv
  obtain ⟨g, hg, hfg⟩ := HolomorphicFunctions.exists_tendstoLocallyUniformlyOn_of_cauchySeq
    IsBergmanMeasure.exists_restrict_le_smul hf hu hlim.cauchySeq
  refine ⟨g, hg, ?_⟩
  obtain ⟨ns, hns, hns_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hae : ∀ᵐ x ∂μ, ∀ n, (v n : ℂ → F) x = f n x := ae_all_iff.2 hu
  filter_upwards [hns_lim, hae, IsBergmanMeasure.ae_mem (U := U) (μ := μ)] with x hx hxu hxU
  exact tendsto_nhds_unique hx ((hfg.tendsto_at hxU).comp hns.tendsto_atTop |>.congr
    (fun n ↦ (hxu (ns n)).symm))

/-- Weighted Bergman spaces of a Bergman measure, with complete values, are Banach spaces. -/
instance instCompleteSpace : CompleteSpace (weightedBergmanSpace F U μ) :=
  isClosed.completeSpace_coe

/-- For a Bergman measure and complete values, on a compact subset the values of every holomorphic
representative are uniformly controlled by its native `L²(μ)` norm. The constant depends only on the
compact set, the containing open set and `μ`. -/
theorem exists_norm_representative_le {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : weightedBergmanSpace F U μ, ∀ x ∈ K,
      ‖representative u x‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC0, hC⟩ := HolomorphicFunctions.exists_norm_le_mul_Lp_norm (F := F)
    (IsBergmanMeasure.exists_restrict_le_smul (U := U) (μ := μ)) hK hKU
  exact ⟨C, hC0, fun u x hx ↦ hC u _ (differentiableOn_representative u)
    (coeFn_ae_eq_representative u) x hx⟩

/-- For a Bergman measure and complete values, evaluation of the holomorphic representative at a
point of the open set is a continuous linear map from the weighted Bergman space to the values. -/
def evalCLM {z : ℂ} (hz : z ∈ U) : weightedBergmanSpace F U μ →L[ℂ] F :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun u ↦ representative u z
      map_add' := fun u v ↦ representative_add u v hz
      map_smul' := fun c u ↦ representative_smul c u hz }
    (by
      obtain ⟨C, -, hC⟩ := exists_norm_representative_le (F := F) (μ := μ) isCompact_singleton
        (Set.singleton_subset_iff.2 hz)
      exact ⟨C, fun u ↦ hC u z (Set.mem_singleton z)⟩)

@[simp]
theorem evalCLM_apply {z : ℂ} (hz : z ∈ U) (u : weightedBergmanSpace F U μ) :
    evalCLM hz u = representative u z := (rfl)

end WeightedBergmanSpace

end TauCeti
