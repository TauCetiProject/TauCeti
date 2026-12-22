/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Boundary.Basic
public import TauCeti.Analysis.Normed.Group.LocallyBounded
import TauCeti.Analysis.Complex.Conformal.Vitali
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Weak convergence in Hardy spaces of the upper half-plane

Let `1 < p < ∞`. Taking boundary functions identifies `H^p(ℂ₊)` isometrically with a subspace of
`L^p(ℝ)`. If the boundary functions `u n` of `F n ∈ H^p(ℂ₊)` converge weakly in `L^p(ℝ)` to the
boundary function `v` of `G ∈ H^p(ℂ₊)`, then `F n → G` locally uniformly on `ℂ₊`
(`TauCeti.MemUpperHalfPlaneHardy.tendstoLocallyUniformlyOn_of_tendsto_toWeakSpace`).

Evaluation at `z ∈ ℂ₊` is the pairing of the boundary function with the Poisson kernel `P(z, ·)`,
which is in the conjugate space, so `F n → G` pointwise. A weakly convergent sequence is bounded,
and by the point bound a norm-bounded family in `H^p(ℂ₊)` is locally bounded on `ℂ₊`
(`TauCeti.isLocallyBoundedOn_of_upperHalfPlaneHardyNorm_le`), so Vitali's argument applies.

## References

* L. Mauth, *On pointwise convergence of the non-linear Fourier transform*, arXiv:2210.12286
  (2022), Lemma 11.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal Real
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {p : ℝ≥0∞}

/-- For `0 < p < ∞`, a norm-bounded family in `H^p(ℂ₊)` is locally bounded on `ℂ₊`. -/
theorem isLocallyBoundedOn_of_upperHalfPlaneHardyNorm_le {ι : Type*} {F : ι → ℂ → ℂ} (hp : p ≠ 0)
    (hp_top : p ≠ ∞) (hF : ∀ i, MemUpperHalfPlaneHardy p (F i)) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hle : ∀ i, upperHalfPlaneHardyNorm p (F i) ≤ C) : IsLocallyBoundedOn F upperHalfPlaneSet := by
  refine isLocallyBoundedOn_def.2 fun K hK hKc ↦ ?_
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp hp_top
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, δ ≤ z.im := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨z, hz, hmin⟩ := hKc.exists_isMinOn hne continuous_im.continuousOn
      exact ⟨z.im, hK hz, fun w hw ↦ hmin hw⟩
  refine ⟨(2 * C.toReal ^ p.toReal / (π * δ)) ^ p.toReal⁻¹, fun i z hz ↦ ?_⟩
  have hz0 : 0 < z.im := hK hz
  have hb := MemUpperHalfPlaneHardy.rpow_norm_le (p := p.toReal) hr
    (by rw [ENNReal.ofReal_toReal hp_top]; exact hF i) hz0
  rw [ENNReal.ofReal_toReal hp_top] at hb
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hr,
    Real.rpow_inv_rpow (by positivity) hr.ne']
  refine hb.trans ?_
  have h1 := ENNReal.toReal_mono hC (hle i)
  have h2 := hδK z hz
  gcongr

/-- **Weak convergence in `H^p(ℂ₊)` implies locally uniform convergence**, `1 < p < ∞`. If
`F n, G ∈ H^p(ℂ₊)` have boundary functions `u n`, `v`, and `u n → v` weakly in `L^p(ℝ)`, then
`F n → G` locally uniformly on `ℂ₊`. -/
theorem MemUpperHalfPlaneHardy.tendstoLocallyUniformlyOn_of_tendsto_toWeakSpace [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ}
    (hF : ∀ n, MemUpperHalfPlaneHardy p (F n)) (hG : MemUpperHalfPlaneHardy p G)
    {u : ℕ → Lp ℂ p (volume : Measure ℝ)} {v : Lp ℂ p (volume : Measure ℝ)}
    (hu : ∀ n, ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F n (x + y * I)) (𝓝[>] 0) (𝓝 (u n x)))
    (hv : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ G (x + y * I)) (𝓝[>] 0) (𝓝 (v x)))
    (huv : Tendsto (fun n ↦ toWeakSpace ℂ _ (u n)) atTop (𝓝 (toWeakSpace ℂ _ v))) :
    TendstoLocallyUniformlyOn F G atTop upperHalfPlaneSet := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 huv.isBounded_range_of_toWeakSpace
  refine tendstoLocallyUniformlyOn_of_isLocallyBoundedOn_of_forall_tendsto
    UpperHalfPlane.isOpen_upperHalfPlaneSet (fun n ↦ (hF n).differentiableOn)
    (isLocallyBoundedOn_of_upperHalfPlaneHardyNorm_le (zero_lt_one.trans hp).ne' hp_top hF
      (C := ENNReal.ofReal C) ENNReal.ofReal_ne_top fun n ↦ ?_) fun z hz ↦ ?_
  · rw [(hF n).upperHalfPlaneHardyNorm_eq_eLpNorm_of_ae_tendsto_slice hp hp_top (hu n),
      ← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC _ (mem_range_self n))
  · set q := ENNReal.conjExponent p
    have : q.HolderConjugate p := (ENNReal.HolderConjugate.conjExponent Fact.out).symm
    have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
    have h := tendsto_toWeakSpace_iff_forall_eval_tendsto.1 huv
      ((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume q p
        (z.memLp_upperHalfPlanePoissonKernel_ofReal_of_one_le.toLp _))
    simp only [Complex.lpPairing_upperHalfPlanePoissonKernel] at h
    rw [hG.eq_upperHalfPlanePoissonIntegralFun_of_ae_tendsto_slice hp hp_top hv hz]
    exact h.congr fun n ↦
      ((hF n).eq_upperHalfPlanePoissonIntegralFun_of_ae_tendsto_slice hp hp_top (hu n) hz).symm

end TauCeti
