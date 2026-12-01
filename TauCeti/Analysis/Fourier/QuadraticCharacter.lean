/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import TauCeti.Algebra.Group.AddSubgroup.CharacterAnnihilator
import TauCeti.Analysis.Fourier.CharacterAnnihilator
import TauCeti.MeasureTheory.Group.CosetAverage

/-!
# Integrals of a character of a quadratic map over growing subgroups

Let `ψ : AddChar R Circle`, let `Q : QuadraticMap R V R` with polar form
`B = QuadraticMap.polarBilin Q`, so that `Q (v + m) = Q v + Q m + B v m`, and let `μ` be a
translation-invariant measure on `V`. This file shows that the integral of `ψ ∘ Q` over a
subgroup `L` stops changing once `L` contains the character annihilator of a subgroup `M` on
which `ψ ∘ Q` is trivial.

The reason is that on a coset `v + M` the phase is `ψ (Q (v + m)) = ψ (Q v) ψ (B v m)`, and the
character `m ↦ ψ (B v m)` of `M` is nontrivial, so has integral zero over `M`, as soon as `v` lies
outside the annihilator `M⊥ = {w | ψ (B m w) = 1 for all m ∈ M}`. Averaging over `M` therefore
kills the integral of `ψ ∘ Q` over `L₂ \ L₁` whenever `M ≤ L₁ ≤ L₂` and `M⊥ ≤ L₁`.

Over a nonarchimedean local field this is the stabilization of the quadratic Gauss integrals
`∫_L ψ (Q x) dx` for large lattices `L`, whose limit defines the Weil index of `Q`
(`TauCeti/NumberTheory/LocalField/AddChar/WeilIndex.lean`). No topology, nondegeneracy or Haar
normalization is assumed here beyond what each statement uses.

## Main results

* `QuadraticMap.setIntegral_char_polar_eq_zero`: `∫_M ψ (B v m) dm = 0` for `v ∉ M⊥`.
* `QuadraticMap.setIntegral_char_polar_eq_indicator`: `∫_M ψ (B v m) dm` is `vol M` for `v ∈ M⊥`
  and `0` otherwise.
* `QuadraticMap.setIntegral_char_add_eq_zero`: `∫_{v + M} ψ ∘ Q = 0` for `v ∉ M⊥` when `ψ ∘ Q`
  is trivial on `M`.
* `QuadraticMap.setIntegral_char_eq_of_le`: `∫_{L₂} ψ ∘ Q = ∫_{L₁} ψ ∘ Q` for `M ≤ L₁ ≤ L₂`
  with `ψ ∘ Q = 1` on `M` and `M⊥ ≤ L₁`.

-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace QuadraticMap

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [MeasurableSpace V]
  (ψ : AddChar R Circle) (Q : QuadraticMap R V R) (μ : Measure V)

omit [MeasurableSpace V] in
/-- The character of a quadratic map at a sum: `ψ (Q (v + m)) = ψ (Q v) ψ (Q m) ψ (B v m)`. -/
theorem char_apply_add (v m : V) :
    (ψ (Q (v + m)) : ℂ) = ψ (Q v) * ψ (Q m) * ψ (polar Q v m) := by
  have h : Q (v + m) = Q v + Q m + polar Q v m := by rw [polar]; ring
  rw [h, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  push_cast
  ring

variable [MeasurableAdd V] [μ.IsAddRightInvariant]

/-- **A nontrivial character integrates to zero.** If `v` lies outside the annihilator of `M`
for the polar form of `Q`, the character `m ↦ ψ (B v m)` of `M` has integral zero over `M`. -/
theorem setIntegral_char_polar_eq_zero {M : AddSubgroup V} (hM : MeasurableSet (M : Set V))
    {v : V} (hv : v ∉ M.characterAnnihilator ψ (polarBilin Q)) :
    ∫ m in M, (ψ (polar Q v m) : ℂ) ∂μ = 0 := by
  have h := congrFun (VectorFourier.fourierIntegral_indicator_addSubgroup ψ μ (polarBilin Q) hM
    (1 : ℂ)) (-v)
  rw [indicator_of_notMem (fun h ↦ hv (by simpa using neg_mem h))] at h
  rw [← h, VectorFourier.fourierIntegral, ← integral_indicator hM]
  congr 1 with m
  by_cases hm : m ∈ (M : Set V)
  · rw [indicator_of_mem hm, indicator_of_mem hm, polarBilin_apply_apply, polar_neg_right,
      neg_neg, polar_comm, Circle.smul_def, smul_eq_mul, mul_one]
  · rw [indicator_of_notMem hm, indicator_of_notMem hm, smul_zero]

/-- The character `m ↦ ψ (B v m)` of `M` integrates over `M` to the volume of `M` when `v` lies in
the annihilator of `M` for the polar form of `Q`, and to zero otherwise. -/
theorem setIntegral_char_polar_eq_indicator {M : AddSubgroup V} (hM : MeasurableSet (M : Set V))
    (v : V) :
    ∫ m in M, (ψ (polar Q v m) : ℂ) ∂μ =
      (M.characterAnnihilator ψ (polarBilin Q) : Set V).indicator (fun _ ↦ (μ.real M : ℂ)) v := by
  by_cases hv : v ∈ (M.characterAnnihilator ψ (polarBilin Q) : Set V)
  · rw [indicator_of_mem hv, setIntegral_congr_fun hM (g := fun _ ↦ (1 : ℂ)) fun m hm ↦ by
      have h := AddSubgroup.mem_characterAnnihilator.mp hv m hm
      rw [polarBilin_apply_apply, polar_comm] at h
      simp [h], setIntegral_const, Complex.real_smul, mul_one]
  · rw [indicator_of_notMem hv]
    exact setIntegral_char_polar_eq_zero ψ Q μ hM hv

/-- On a coset `v + M` with `v` outside the annihilator of `M`, `ψ ∘ Q` has integral zero when
it is trivial on `M`. -/
theorem setIntegral_char_add_eq_zero {M : AddSubgroup V} (hM : MeasurableSet (M : Set V))
    (hQM : ∀ m ∈ M, ψ (Q m) = 1) {v : V} (hv : v ∉ M.characterAnnihilator ψ (polarBilin Q)) :
    ∫ m in M, (ψ (Q (v + m)) : ℂ) ∂μ = 0 := by
  calc ∫ m in M, (ψ (Q (v + m)) : ℂ) ∂μ = ∫ m in M, (ψ (Q v) : ℂ) * ψ (polar Q v m) ∂μ := by
        refine setIntegral_congr_fun hM fun m hm ↦ ?_
        rw [char_apply_add, hQM m hm]
        simp
    _ = 0 := by rw [integral_const_mul, setIntegral_char_polar_eq_zero ψ Q μ hM hv, mul_zero]

/-- **Stabilization of quadratic Gauss integrals.** Let `M ≤ L₁ ≤ L₂` be measurable subgroups with
`ψ ∘ Q` trivial on `M`, the annihilator of `M` for the polar form contained in `L₁`, `M` of
positive measure and `L₂` of finite measure. Then `ψ ∘ Q` has the same integral over `L₁` and
over `L₂`. -/
theorem setIntegral_char_eq_of_le [MeasurableAdd₂ V] [SFinite μ] {M L₁ L₂ : AddSubgroup V}
    (hM : MeasurableSet (M : Set V)) (hL₁ : MeasurableSet (L₁ : Set V))
    (hL₂ : MeasurableSet (L₂ : Set V)) (hML₁ : M ≤ L₁) (hL₁₂ : L₁ ≤ L₂)
    (hQM : ∀ m ∈ M, ψ (Q m) = 1) (hann : M.characterAnnihilator ψ (polarBilin Q) ≤ L₁)
    (hμM : μ M ≠ 0) (hμL₂ : μ L₂ ≠ ∞) (hmeas : Measurable fun v ↦ (ψ (Q v) : ℂ)) :
    ∫ v in L₂, (ψ (Q v) : ℂ) ∂μ = ∫ v in L₁, (ψ (Q v) : ℂ) ∂μ := by
  have hint : IntegrableOn (fun v ↦ (ψ (Q v) : ℂ)) L₂ μ :=
    Measure.integrableOn_of_bounded (M := 1) hμL₂ hmeas.aestronglyMeasurable
      (Eventually.of_forall fun v ↦ by simp)
  have hL₁₂' : (L₁ : Set V) ⊆ L₂ := SetLike.coe_subset_coe.mpr hL₁₂
  rw [← union_sdiff_cancel hL₁₂', setIntegral_union disjoint_sdiff_right (hL₂.diff hL₁)
    (hint.mono_set hL₁₂') (hint.mono_set sdiff_subset), add_eq_left]
  refine setIntegral_eq_zero_of_forall_setIntegral_add_eq_zero μ hM (hL₂.diff hL₁)
    (fun m hm v ↦ ?_) hμM (ne_top_of_le_ne_top hμL₂ (measure_mono (hML₁.trans hL₁₂)))
    hmeas.stronglyMeasurable (hint.mono_set sdiff_subset)
    fun v hv ↦ setIntegral_char_add_eq_zero ψ Q μ hM hQM fun h ↦ hv.2 (hann h)
  simp only [Set.mem_sdiff, SetLike.mem_coe]
  rw [L₂.add_mem_cancel_right (hL₁₂ (hML₁ hm)), L₁.add_mem_cancel_right (hML₁ hm)]

end QuadraticMap
