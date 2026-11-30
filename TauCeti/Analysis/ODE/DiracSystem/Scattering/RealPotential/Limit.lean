/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.TransmissionLimit
import TauCeti.Analysis.ODE.DiracSystem.Scattering.RealPotential.Basic
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Real-potential symmetry of the infinite Dirac scattering function

Conjugating a locally integrable potential reflects the infinite scattering function across
the imaginary axis and conjugates its values. Almost-everywhere real potentials therefore give
reflection symmetry and real values on the imaginary axis. For a square-integrable potential,
the real value is at least one on the positive imaginary axis.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Interval Topology

namespace TauCeti

variable {q : ℝ → ℂ} {z : ℂ}

private theorem diracScatteringRiccati_conj_potential
    {t : ℝ} (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (z : ℂ) :
    diracScatteringRiccati (fun s ↦ conj (q s)) t (-conj z) =
      conj (diracScatteringRiccati q t z) := by
  have hB : diracScatteringB (fun s ↦ conj (q s)) t (conj (-conj z)) =
      conj (diracScatteringB q t (conj z)) := by
    simpa only [map_neg, conj_conj] using diracScatteringB_conj_potential hq ht (conj z)
  rw [diracScatteringRiccati_def, diracScatteringRiccati_def, hB, conj_conj,
    diracScatteringA_conj_potential hq ht]
  simp only [map_div₀, map_mul, map_ofNat, conj_I, conj_ofReal, conj_conj, ← exp_conj]
  ring_nf

/-- Conjugating a locally integrable potential conjugates the infinite scattering function
at the spectral point reflected across the imaginary axis. -/
theorem diracScatteringALimit_conj_potential
    (hq : LocallyIntegrableOn q (Ici 0)) (z : ℂ) :
    diracScatteringALimit (fun s ↦ conj (q s)) (-conj z) = conj (diracScatteringALimit q z) := by
  rw [diracScatteringALimit_def, diracScatteringALimit_def, ← exp_conj, ← integral_conj]
  apply congrArg Complex.exp
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hqi : IntegrableOn q (Icc 0 t) :=
    hq.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc
  simpa only [map_mul] using
    congrArg (conj (q t) * ·) (diracScatteringRiccati_conj_potential hqi (mem_Ioi.mp ht).le z)

/-- A potential that is real almost everywhere gives reflection symmetry of its infinite
scattering function across the imaginary axis. -/
theorem diracScatteringALimit_neg_conj_of_ae_im_eq_zero
    (hq : LocallyIntegrableOn q (Ici 0))
    (hre : ∀ᵐ s ∂volume.restrict (Ici 0), (q s).im = 0) (z : ℂ) :
    diracScatteringALimit q (-conj z) = conj (diracScatteringALimit q z) := by
  have hc : q =ᵐ[volume.restrict (Ici 0)] fun s ↦ conj (q s) :=
    hre.mono fun _ hs ↦ (conj_eq_iff_im.mpr hs).symm
  exact (diracScatteringALimit_congr_ae hc (-conj z)).trans
    (diracScatteringALimit_conj_potential hq z)

/-- The infinite transmission of an almost-everywhere real potential has zero imaginary part
on the imaginary axis. -/
theorem im_diracScatteringALimit_I_mul
    (hq : LocallyIntegrableOn q (Ici 0))
    (hre : ∀ᵐ s ∂volume.restrict (Ici 0), (q s).im = 0) (y : ℝ) :
    (diracScatteringALimit q (I * y)).im = 0 := by
  have hs := diracScatteringALimit_neg_conj_of_ae_im_eq_zero hq hre (I * y)
  rw [map_mul, conj_I, conj_ofReal, neg_mul, neg_neg] at hs
  exact conj_eq_iff_im.mp hs.symm

/-- For a square-integrable, almost-everywhere real potential on the positive half-line, the
real part of the infinite transmission is at least one on the positive imaginary axis. -/
theorem one_le_re_diracScatteringALimit_I_mul
    (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (hre : ∀ᵐ s ∂volume.restrict (Ici 0), (q s).im = 0)
    {y : ℝ} (hy : 0 < y) :
    1 ≤ (diracScatteringALimit q (I * y)).re := by
  have hz : 0 < (I * (y : ℂ)).im := by simpa [mul_comm I] using hy
  have him := im_diracScatteringALimit_I_mul (hq.locallyIntegrableOn one_le_two) hre y
  let p : ℝ → ℂ := fun s ↦ (q s).re
  have he : q =ᵐ[volume.restrict (Ici 0)] p :=
    hre.mono fun s hs ↦ Complex.ext (by simp [p]) (by simpa [p] using hs)
  have hp := hq.ae_eq he
  have hpos : 0 ≤ (diracScatteringALimit p (I * y)).re := by
    apply ge_of_tendsto (continuous_re.continuousAt.tendsto.comp (tendsto_diracScatteringA hp hz))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (re_diracScatteringA_I_mul_pos (hp.integrableOn_Icc_of_Ici one_le_two)
      (fun _ _ ↦ ofReal_im _) ht hy.le).le
  have hqpos : 0 ≤ (diracScatteringALimit q (I * y)).re := by
    rwa [diracScatteringALimit_congr_ae he (I * y)]
  have hn := one_le_norm_diracScatteringALimit (hq.locallyIntegrableOn one_le_two)
    (integrableOn_mul_diracScatteringRiccati hq hz) hz.le
  rw [← abs_re_eq_norm.mpr him, abs_of_nonneg hqpos] at hn
  exact hn

end TauCeti
