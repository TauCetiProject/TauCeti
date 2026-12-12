/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.NumeratorLimit
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.TransmissionLimit
import TauCeti.Analysis.ODE.DiracSystem.Scattering.RealPotential.Basic
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Real-potential symmetry of the infinite Dirac scattering function

Conjugating a locally integrable potential reflects the infinite scattering function across
the imaginary axis and conjugates its values. Almost-everywhere real potentials therefore give
reflection symmetry and real values on the imaginary axis. For a square-integrable potential,
the real value is at least one on the positive imaginary axis.

For a square-integrable potential and `Im z > 0`, the same holds for the non-linear Fourier
transform `q^ = ρ(∞, ·)` and for `b(∞, ·)`: `(conj q)^(-conj z) = conj q^(z)`, and
`q^(-conj z) = conj q^(z)` for potentials real almost everywhere
(`TauCeti.diracScatteringRhoLimit_conj_potential`,
`TauCeti.diracScatteringRhoLimit_neg_conj_of_ae_im_eq_zero` and the companions for `b`).

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Interval Topology

namespace TauCeti

variable {q : ℝ → ℂ} {z : ℂ}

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

/-! ### The non-linear Fourier transform and `b(∞, ·)` -/

section Conjugation

private theorem im_neg_conj_pos (hz : 0 < z.im) : 0 < (-conj z).im := by
  simpa using hz

variable (hq : MemLp q 2 (volume.restrict (Ici 0))) (hz : 0 < z.im)
include hq hz

/-- **The conjugate potential.** For `Im z > 0`, `(conj q)^(-conj z) = conj q^(z)`. -/
theorem diracScatteringRhoLimit_conj_potential :
    diracScatteringRhoLimit (fun s ↦ conj (q s)) (-conj z) =
      conj (diracScatteringRhoLimit q z) := by
  have hq' : MemLp (fun s ↦ conj (q s)) 2 (volume.restrict (Ici 0)) := hq.star
  refine tendsto_nhds_unique (tendsto_diracScatteringRho hq' (im_neg_conj_pos hz))
    (((continuous_conj.tendsto _).comp (tendsto_diracScatteringRho hq hz)).congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hqt := hq.integrableOn_Icc_of_Ici one_le_two (b := t)
  simp only [Function.comp_apply, diracScatteringRho_def, map_div₀,
    diracScatteringA_conj_potential hqt ht, diracScatteringB_conj_potential hqt ht]

/-- **The conjugate potential.** For `Im z > 0`, `b_{conj q}(∞, -conj z) = conj b_q(∞, z)`. -/
theorem diracScatteringBLimit_conj_potential :
    diracScatteringBLimit (fun s ↦ conj (q s)) (-conj z) = conj (diracScatteringBLimit q z) := by
  rw [diracScatteringBLimit_def, diracScatteringBLimit_def, map_mul,
    diracScatteringRhoLimit_conj_potential hq hz,
    diracScatteringALimit_conj_potential (hq.locallyIntegrableOn one_le_two)]

variable (hre : ∀ᵐ s ∂volume.restrict (Ici 0), (q s).im = 0)
include hre

/-- **Real potentials.** For a potential real almost everywhere and `Im z > 0`,
`q^(-conj z) = conj q^(z)`. -/
theorem diracScatteringRhoLimit_neg_conj_of_ae_im_eq_zero :
    diracScatteringRhoLimit q (-conj z) = conj (diracScatteringRhoLimit q z) := by
  have hc : q =ᵐ[volume.restrict (Ici 0)] fun s ↦ conj (q s) :=
    hre.mono fun _ hs ↦ (conj_eq_iff_im.mpr hs).symm
  have hq' : MemLp (fun s ↦ conj (q s)) 2 (volume.restrict (Ici 0)) := hq.ae_eq hc
  refine tendsto_nhds_unique (tendsto_diracScatteringRho hq (im_neg_conj_pos hz)) ?_
  rw [← diracScatteringRhoLimit_conj_potential hq hz]
  refine (tendsto_diracScatteringRho hq' (im_neg_conj_pos hz)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hct : ∀ᵐ u, u ∈ Ι 0 t → q u = conj (q u) := by
    rw [uIoc_of_le ht]
    exact (ae_restrict_iff' measurableSet_Ioc).mp
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self) hc)
  rw [diracScatteringRho_def, diracScatteringRho_def, diracScatteringA_congr_ae hct,
    diracScatteringB_congr_ae hct]

/-- **Real potentials.** For a potential real almost everywhere and `Im z > 0`,
`b(∞, -conj z) = conj b(∞, z)`. -/
theorem diracScatteringBLimit_neg_conj_of_ae_im_eq_zero :
    diracScatteringBLimit q (-conj z) = conj (diracScatteringBLimit q z) := by
  rw [diracScatteringBLimit_def, diracScatteringBLimit_def, map_mul,
    diracScatteringRhoLimit_neg_conj_of_ae_im_eq_zero hq hz hre,
    diracScatteringALimit_neg_conj_of_ae_im_eq_zero (hq.locallyIntegrableOn one_le_two) hre]

end Conjugation

end TauCeti
