/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.TransmissionLimit
import TauCeti.Analysis.ODE.DiracSystem.Scattering.RealPotential
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Real-potential symmetry of the infinite Dirac scattering function

Almost-everywhere equality on the positive half-line preserves the infinite scattering
function. Finite-time conjugation symmetry then passes to the limit. For real potentials the
limit on the positive imaginary axis is real and at least one.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Interval Topology

namespace TauCeti

variable {q : ℝ → ℂ} {z : ℂ}

/-- Conjugating the potential sends the infinite scattering function at the reflected
spectral point to the conjugate value. -/
theorem diracScatteringALimit_conj_potential
    (hq : MemLp q 2 (volume.restrict (Ici 0))) (hz : 0 < z.im) :
    diracScatteringALimit (fun s ↦ conj (q s)) (-conj z) = conj (diracScatteringALimit q z) := by
  have hqc : MemLp (fun s ↦ conj (q s)) 2 (volume.restrict (Ici 0)) :=
    hq.congr_norm (continuous_conj.comp_aestronglyMeasurable hq.aestronglyMeasurable)
      (.of_forall fun s ↦ (norm_conj (q s)).symm)
  have hzc : 0 < (-conj z).im := by simpa only [neg_im, conj_im, neg_neg] using hz
  apply diracScatteringALimit_eq_of_tendsto hqc hzc
  have hm : z ∈ {w : ℂ | z.im ≤ w.im} := by simp
  have hA := (tendstoUniformlyOn_diracScatteringA hq hz).tendsto_at hm
  apply (continuous_conj.continuousAt.tendsto.comp hA).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (diracScatteringA_conj_potential (hq.integrableOn_Icc_of_Ici one_le_two) ht z).symm

/-- A potential that is real almost everywhere gives reflection symmetry of its infinite
scattering function across the positive imaginary axis. -/
theorem diracScatteringALimit_neg_conj_of_ae_im_eq_zero
    (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (hre : ∀ᵐ s ∂volume.restrict (Ici 0), (q s).im = 0) (hz : 0 < z.im) :
    diracScatteringALimit q (-conj z) = conj (diracScatteringALimit q z) := by
  have hzc : 0 < (-conj z).im := by simpa only [neg_im, conj_im, neg_neg] using hz
  have hc : q =ᵐ[volume.restrict (Ici 0)] fun s ↦ conj (q s) :=
    hre.mono fun _ hs ↦ (conj_eq_iff_im.mpr hs).symm
  exact (diracScatteringALimit_congr_ae hq hc hzc).trans
    (diracScatteringALimit_conj_potential hq hz)

/-- For an almost-everywhere real potential the infinite scattering function is real and
at least one on the positive imaginary axis. -/
theorem diracScatteringALimit_I_mul_real_ge_one
    (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (hre : ∀ᵐ s ∂volume.restrict (Ici 0), (q s).im = 0)
    {y : ℝ} (hy : 0 < y) :
    (diracScatteringALimit q (I * y)).im = 0 ∧ 1 ≤ (diracScatteringALimit q (I * y)).re := by
  have hz : 0 < (I * (y : ℂ)).im := by simpa [mul_comm I] using hy
  have hs := diracScatteringALimit_neg_conj_of_ae_im_eq_zero hq hre hz
  rw [map_mul, conj_I, conj_ofReal, neg_mul, neg_neg] at hs
  have him := conj_eq_iff_im.mp hs.symm
  let p : ℝ → ℂ := fun s ↦ (q s).re
  have he : q =ᵐ[volume.restrict (Ici 0)] p :=
    hre.mono fun s hs ↦ Complex.ext (by simp [p]) (by simpa [p] using hs)
  have hp := hq.ae_eq he
  have hm : I * (y : ℂ) ∈ {w : ℂ | (I * (y : ℂ)).im ≤ w.im} := by simp
  have hpA := (tendstoUniformlyOn_diracScatteringA hp hz).tendsto_at hm
  have hpos : 0 ≤ (diracScatteringALimit p (I * y)).re := by
    apply ge_of_tendsto (continuous_re.continuousAt.tendsto.comp hpA)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (re_diracScatteringA_I_mul_pos (hp.integrableOn_Icc_of_Ici one_le_two)
      (fun _ _ ↦ ofReal_im _) ht hy.le).le
  have hqpos : 0 ≤ (diracScatteringALimit q (I * y)).re := by
    rwa [diracScatteringALimit_congr_ae hq he hz]
  have hn := one_le_norm_diracScatteringALimit (hq.locallyIntegrableOn one_le_two)
    (integrableOn_mul_diracScatteringRiccati hq hz) hz.le
  rw [← abs_re_eq_norm.mpr him, abs_of_nonneg hqpos] at hn
  exact ⟨him, hn⟩

end TauCeti
