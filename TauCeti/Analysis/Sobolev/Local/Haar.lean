/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.Analysis.Sobolev.Local.Norm
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Sobolev.WeakDeriv.AddHaar
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving

/-!
# Haar-measure independence and linear transport for local Sobolev classes

This file establishes two invariance properties of the local Sobolev classes `TauCeti.MemWkpLoc`
(building on the corresponding results for `TauCeti.MemLpLoc` in
`TauCeti/MeasureTheory/Function/MemLpLoc.lean`):

1. **Scaling and Haar-measure independence.** Multiplying the reference measure `μ` by a finite
   constant `c : ℝ≥0∞` preserves `MemWkpLoc` (`TauCeti.MemWkpLoc.smul_measure`), and a positive
   finite factor leaves `MemWkpLoc` unchanged (`TauCeti.memWkpLoc_smul_measure_iff`) while scaling
   `TauCeti.eLpNormWkp` by `c ^ (1 / p).toReal` (`TauCeti.eLpNormWkp_smul_measure`). Because any
   two additive Haar measures on a locally compact, second-countable Hausdorff topological group
   differ by a positive finite scalar (`MeasureTheory.Measure.isAddLeftInvariant_eq_smul`), the
   predicate `MemWkpLoc` is independent of the choice of additive Haar measure
   (`TauCeti.memWkpLoc_iff_of_isAddHaarMeasure`).

2. **Linear transport.** Any continuous linear equivalence `e : E ≃L[ℝ] E'` between
   finite-dimensional real normed spaces pushes an additive Haar measure `μ` on `E` forward to an
   additive Haar measure `μ.map e` on `E'`. Combining Haar independence with the weak chain rule
   `TauCeti.HasWeakFDerivOn.comp_continuousLinearEquiv_of_isAddHaarMeasure` and
   `TauCeti.MemLpLoc.comp_continuousLinearEquiv` carries `MemWkpLoc` of every order `k` across `e`
   for arbitrary additive Haar measures `μ` on `E` and `ν` on `E'`
   (`TauCeti.MemWkpLoc.comp_continuousLinearEquiv`,
   `ContinuousLinearEquiv.memWkpLoc_comp_right_iff`).
   In particular, replacing a norm on `E` by an equivalent norm (not necessarily an inner product
   norm) leaves the local Lebesgue and Sobolev classes unchanged.

## References

* W. Arendt and M. Kreuter, *Mapping theorems for Sobolev spaces of vector-valued functions*,
  Studia Math. 240 (2018), §2, pp. 2–3.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

/-! ### Measure scaling and Haar-measure independence of `MemWkpLoc` and `eLpNormWkp` -/

section SmulMeasure

universe u v

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} {p : ℝ≥0∞} {U : Set E} {k : ℕ}
  {f : E → F}

private theorem memWkpLoc_smul_measure_max {F : Type max u v} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} (hf : MemWkpLoc p U k f μ) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    MemWkpLoc p U k f (c • μ) := by
  induction k generalizing F with
  | zero => exact memWkpLoc_zero_iff.2 ((memWkpLoc_zero_iff.1 hf).of_measure_le_smul hc le_rfl)
  | succ k ih =>
    obtain ⟨hLp, D, hD, hDk⟩ := memWkpLoc_succ_iff.1 hf
    exact memWkpLoc_succ_iff.2
      ⟨hLp.of_measure_le_smul hc le_rfl, D, hD.smul_measure hc, ih hDk⟩

/-- Scaling the reference measure by a finite constant preserves local Sobolev membership of every
order. -/
theorem MemWkpLoc.smul_measure (hf : MemWkpLoc p U k f μ) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    MemWkpLoc p U k f (c • μ) := by
  cases k with
  | zero => exact memWkpLoc_zero_iff.2 ((memWkpLoc_zero_iff.1 hf).of_measure_le_smul hc le_rfl)
  | succ k =>
    obtain ⟨hLp, D, hD, hDk⟩ := memWkpLoc_succ_iff.1 hf
    exact memWkpLoc_succ_iff.2
      ⟨hLp.of_measure_le_smul hc le_rfl, D, hD.smul_measure hc, memWkpLoc_smul_measure_max hDk hc⟩

/-- Scaling the reference measure by a positive finite constant leaves local Sobolev membership of
every order unchanged. -/
theorem memWkpLoc_smul_measure_iff {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    MemWkpLoc p U k f (c • μ) ↔ MemWkpLoc p U k f μ := by
  refine ⟨fun h => ?_, fun h => h.smul_measure hc⟩
  have h' := h.smul_measure (c := c⁻¹) (ENNReal.inv_ne_top.2 hc0)
  rwa [smul_smul, ENNReal.inv_mul_cancel hc0 hc, one_smul] at h'

private theorem eLpNormWkp_smul_measure_max {F : Type max u v} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    eLpNormWkp p U k f (c • μ) = c ^ (1 / p).toReal * eLpNormWkp p U k f μ := by
  have ha0 : c ^ (1 / p).toReal ≠ 0 :=
    (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hc0) ENNReal.toReal_nonneg).ne'
  have hat : c ^ (1 / p).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc
  induction k generalizing F with
  | zero =>
    rw [eLpNormWkp_zero, eLpNormWkp_zero, Measure.restrict_smul,
      eLpNorm_smul_measure_of_ne_zero hc0, smul_eq_mul]
  | succ k ih =>
    rw [eLpNormWkp_succ, eLpNormWkp_succ, Measure.restrict_smul,
      eLpNorm_smul_measure_of_ne_zero hc0, smul_eq_mul, mul_add]
    congr 1
    simp_rw [hasWeakFDerivOn_smul_measure_iff hc0 hc, ih, ENNReal.mul_iInf_of_ne ha0 hat]

/-- Scaling the reference measure by a positive finite constant `c` scales the extended `W^{k,p}`
norm by `c ^ (1 / p).toReal`, for every order `k` and every exponent `p` including `0` and `∞`. -/
theorem eLpNormWkp_smul_measure {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    eLpNormWkp p U k f (c • μ) = c ^ (1 / p).toReal * eLpNormWkp p U k f μ := by
  have ha0 : c ^ (1 / p).toReal ≠ 0 :=
    (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hc0) ENNReal.toReal_nonneg).ne'
  have hat : c ^ (1 / p).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc
  cases k with
  | zero =>
    rw [eLpNormWkp_zero, eLpNormWkp_zero, Measure.restrict_smul,
      eLpNorm_smul_measure_of_ne_zero hc0, smul_eq_mul]
  | succ k =>
    rw [eLpNormWkp_succ, eLpNormWkp_succ, Measure.restrict_smul,
      eLpNorm_smul_measure_of_ne_zero hc0, smul_eq_mul, mul_add]
    congr 1
    simp_rw [hasWeakFDerivOn_smul_measure_iff hc0 hc,
      eLpNormWkp_smul_measure_max.{u, v} (F := E →L[ℝ] F) hc0 hc, ENNReal.mul_iInf_of_ne ha0 hat]

private theorem hasWeakFDerivOn_zero_measure {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {Ω : Opens E} {f : E → F} :
    HasWeakFDerivOn (0 : Measure E) Ω f 0 :=
  hasWeakFDerivOn_iff.2 fun _ => hasWeakLineDerivOn_iff_testFunction.2
    ⟨inferInstance, fun _ _ => ⟨Set.univ, Filter.univ_mem, by simp [IntegrableOn]⟩,
      locallyIntegrableOn_zero, fun _ => by simp⟩

private theorem memWkpLoc_zero_measure_max {F : Type max u v} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} :
    MemWkpLoc p U k f (0 : Measure E) := by
  induction k generalizing F with
  | zero =>
    exact memWkpLoc_zero_iff.2 (memLpLoc_iff.2 fun _ _ _ => by
      rw [Measure.restrict_zero]; exact memLp_measure_zero)
  | succ k ih =>
    exact memWkpLoc_succ_iff.2 ⟨memLpLoc_iff.2 fun _ _ _ => by
      rw [Measure.restrict_zero]; exact memLp_measure_zero,
      0, hasWeakFDerivOn_zero_measure, ih⟩

/-- Every function belongs to every local Sobolev class with respect to the zero measure when the
codomain is complete. -/
@[simp]
theorem memWkpLoc_zero_measure [CompleteSpace F] : MemWkpLoc p U k f (0 : Measure E) := by
  cases k with
  | zero =>
    exact memWkpLoc_zero_iff.2 (memLpLoc_iff.2 fun _ _ _ => by
      rw [Measure.restrict_zero]; exact memLp_measure_zero)
  | succ k =>
    exact memWkpLoc_succ_iff.2 ⟨memLpLoc_iff.2 fun _ _ _ => by
      rw [Measure.restrict_zero]; exact memLp_measure_zero,
      0, hasWeakFDerivOn_zero_measure, memWkpLoc_zero_measure_max⟩

private theorem eLpNormWkp_zero_measure_max {F : Type max u v} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} :
    eLpNormWkp p U k f (0 : Measure E) = 0 := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    rw [eLpNormWkp_succ]
    simp only [Measure.restrict_zero, eLpNorm_measure_zero, zero_add]
    exact le_antisymm (iInf₂_le_of_le 0 hasWeakFDerivOn_zero_measure ih.le) zero_le

/-- The extended `W^{k,p}` norm vanishes with respect to the zero measure when the codomain is
complete. -/
@[simp]
theorem eLpNormWkp_zero_measure [CompleteSpace F] :
    eLpNormWkp p U k f (0 : Measure E) = 0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [eLpNormWkp_succ]
    simp only [Measure.restrict_zero, eLpNorm_measure_zero, zero_add]
    exact le_antisymm (iInf₂_le_of_le 0 hasWeakFDerivOn_zero_measure
      (eLpNormWkp_zero_measure_max.{u, v} (F := E →L[ℝ] F)).le) zero_le

end SmulMeasure

section HaarMemWkpLoc

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {U : Set E} {k : ℕ} {f : E → F}

/-- On a locally compact, second-countable real normed space with its Borel σ-algebra (in
particular, any finite-dimensional real normed space), local Sobolev membership of every order is
independent of the choice of additive Haar measure. -/
theorem memWkpLoc_iff_of_isAddHaarMeasure (μ ν : Measure E) [μ.IsAddHaarMeasure]
    [ν.IsAddHaarMeasure] :
    MemWkpLoc p U k f μ ↔ MemWkpLoc p U k f ν := by
  have hμν : μ = (Measure.addHaarScalarFactor μ ν : ℝ≥0∞) • ν :=
    Measure.isAddLeftInvariant_eq_smul μ ν
  have hc0 : (Measure.addHaarScalarFactor μ ν : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν).ne'
  conv_lhs => rw [hμν]
  exact memWkpLoc_smul_measure_iff hc0 ENNReal.coe_ne_top

end HaarMemWkpLoc

/-! ### Source transport by continuous linear equivalences -/

section ContinuousLinearEquivWkp

universe u₁ u₂ v

variable {E : Type u₁} {E' : Type u₂} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']

section

variable {μ : Measure E} {ν : Measure E'} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]

private theorem memWkpLoc_comp_continuousLinearEquiv_max {F : Type max u₁ u₂ v}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {U : Set E} {V : Set E'} {k : ℕ}
    {u : E' → F} (hu : MemWkpLoc p V k u ν) (e : E ≃L[ℝ] E') (hUV : MapsTo e U V) :
    MemWkpLoc p U k (u ∘ e) μ := by
  have : FiniteDimensional ℝ E := e.symm.toLinearEquiv.finiteDimensional
  have hUV_int : MapsTo e (Opens.interior U) (Opens.interior V) :=
    e.toHomeomorph.isOpenMap.mapsTo_interior hUV
  induction k generalizing F with
  | zero => exact memWkpLoc_zero_iff.2 ((memWkpLoc_zero_iff.1 hu).comp_continuousLinearEquiv e hUV)
  | succ k ih =>
    obtain ⟨hLp, D, hD, hDk⟩ := memWkpLoc_succ_iff.1 hu
    have : CompleteSpace F := hD.completeSpace
    refine memWkpLoc_succ_iff.2 ⟨hLp.comp_continuousLinearEquiv e hUV,
      fun x => (D (e x)).comp (e : E →L[ℝ] E'),
      hD.comp_continuousLinearEquiv_of_isAddHaarMeasure (μ := μ) e hUV_int, ?_⟩
    exact (ih hDk).clm_comp ((ContinuousLinearMap.compL ℝ E E' F).flip (e : E →L[ℝ] E'))

/-- **Linear transport of local Sobolev classes.** Precomposing with a continuous linear equivalence
`e : E ≃L[ℝ] E'` carries `MemWkpLoc p V k u ν` to `MemWkpLoc p U k (u ∘ e) μ` for every order `k`
whenever `e` maps `U` into `V`, for arbitrary additive Haar measures `μ` on `E` and `ν` on `E'`. -/
theorem MemWkpLoc.comp_continuousLinearEquiv {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} {U : Set E} {V : Set E'} {k : ℕ} {u : E' → F} (hu : MemWkpLoc p V k u ν)
    (e : E ≃L[ℝ] E') (hUV : MapsTo e U V) : MemWkpLoc p U k (u ∘ e) μ := by
  let lift : F ≃L[ℝ] ULift.{max u₁ u₂} F := (ContinuousLinearEquiv.ulift (R₁ := ℝ) (M₁ := F)).symm
  have hu' : MemWkpLoc p V k (fun y => lift (u y)) ν := lift.comp_memWkpLoc_iff.2 hu
  have h' : MemWkpLoc p U k (fun x => lift ((u ∘ e) x)) μ :=
    memWkpLoc_comp_continuousLinearEquiv_max hu' e hUV
  exact lift.comp_memWkpLoc_iff.1 h'

end

/-- **Equivalence of local Sobolev classes under a continuous linear equivalence.** For arbitrary
additive Haar measures `μ` on `E` and `ν` on `E'` and every order `k`, `u ∘ e` lies in
`W^{k,p}_loc(e ⁻¹' V; μ)` exactly when `u` lies in `W^{k,p}_loc(V; ν)`. -/
theorem _root_.ContinuousLinearEquiv.memWkpLoc_comp_right_iff {F : Type v}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {V : Set E'} {k : ℕ} {u : E' → F}
    (e : E ≃L[ℝ] E') (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure E')
    [ν.IsAddHaarMeasure] :
    MemWkpLoc p (e ⁻¹' V) k (u ∘ e) μ ↔ MemWkpLoc p V k u ν := by
  have : FiniteDimensional ℝ E := e.symm.toLinearEquiv.finiteDimensional
  refine ⟨fun h => ?_, fun h => h.comp_continuousLinearEquiv e (mapsTo_preimage e V)⟩
  have hVU : MapsTo e.symm V (e ⁻¹' V) := fun y hy => by simpa using hy
  have h' : MemWkpLoc p V k ((u ∘ e) ∘ e.symm) ν := h.comp_continuousLinearEquiv e.symm hVU
  have heq : (u ∘ e) ∘ e.symm = u := funext fun y => by simp
  rwa [heq] at h'

end ContinuousLinearEquivWkp

end TauCeti
