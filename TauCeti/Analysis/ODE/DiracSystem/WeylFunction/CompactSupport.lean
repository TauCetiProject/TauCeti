/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction
public import TauCeti.Analysis.ODE.DiracSystem.Scattering
import TauCeti.Analysis.ODE.DiracSystem.ChainRule
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.LocallyIntegrable.Indicator

/-!
# The Weyl function of a compactly supported potential

Let `q` be locally integrable on `[0, ∞)` and let `E`, `E~` be the Hermite–Biehler functions of
the Dirac system (`TauCeti.diracHermiteBiehler`, `TauCeti.diracHermiteBiehlerDirichlet`), with
Weyl function `m` (`TauCeti.diracWeylFunction`).

In terms of the scattering functions `a`, `b` (`TauCeti.diracScatteringA`,
`TauCeti.diracScatteringB`), `E(t, z) = e^{-itz} (a + b)` and `E~(t, z) = -i e^{-itz} (a - b)`, so
`-E~(t, z) / E(t, z) = i (a(t, z) - b(t, z)) / (a(t, z) + b(t, z))`
(`TauCeti.neg_div_diracHermiteBiehler_eq`). If `q = 0` almost everywhere on `(T, t]`, the
scattering matrix does not change between `T` and `t`
(`TauCeti.diracScatteringMatrix_eq_of_ae_eq_zero`), so neither does `-E~/E`
(`TauCeti.neg_div_diracHermiteBiehler_eq_of_ae_eq_zero`). Since `-E~(t, z) / E(t, z) → m(z)`
(`TauCeti.tendsto_neg_div_diracWeylFunction`), a potential vanishing almost everywhere on
`(T, ∞)`, `T ≥ 0`, has `m = -E~(T, ·) / E(T, ·)` on the upper half-plane
(`TauCeti.diracWeylFunction_eq_of_ae_eq_zero`).

Cutting `q` off to `[0, T]` does not change `E(T, ·)` and `E~(T, ·)`
(`TauCeti.diracHermiteBiehler_indicator`, `TauCeti.diracHermiteBiehlerDirichlet_indicator`), so the
Weyl function of the truncated potential is `-E~(T, ·) / E(T, ·)`
(`TauCeti.diracWeylFunction_indicator_Icc`), and these converge to `m` as `T → ∞`
(`TauCeti.tendsto_diracWeylFunction_indicator_Icc`).

## References

* R. Romanov, *Canonical systems and de Branges spaces*, arXiv:1408.6022, §8, Theorem 15.
-/

public section

open MeasureTheory Set Complex Filter Topology

namespace TauCeti

variable {q : ℝ → ℂ} {t : ℝ} {z : ℂ}

/-- `-E~(t, z) / E(t, z) = i (a(t, z) - b(t, z)) / (a(t, z) + b(t, z))` in terms of the scattering
functions. -/
theorem neg_div_diracHermiteBiehler_eq (hq : IntegrableOn q (uIcc 0 t)) (z : ℂ) :
    -diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z =
      I * (diracScatteringA q t z - diracScatteringB q t z) /
        (diracScatteringA q t z + diracScatteringB q t z) := by
  rw [diracHermiteBiehler_eq_exp_mul_diracScatteringA_add hq,
    diracHermiteBiehlerDirichlet_eq_neg_I_mul_exp_mul_diracScatteringA_sub hq,
    show -(-I * exp (-I * (t * z)) * (diracScatteringA q t z - diracScatteringB q t z)) =
      exp (-I * (t * z)) * (I * (diracScatteringA q t z - diracScatteringB q t z)) by ring,
    mul_div_mul_left _ _ (exp_ne_zero _)]

/-- **Locality after the support.** If `q` is integrable on `[0, t]` and vanishes almost
everywhere on `(T, t]` for some `T ∈ [0, t]`, then `-E~(t, z) / E(t, z) = -E~(T, z) / E(T, z)`. -/
theorem neg_div_diracHermiteBiehler_eq_of_ae_eq_zero (hq : IntegrableOn q (Icc 0 t)) {T : ℝ}
    (hT : T ∈ Icc 0 t) (h : ∀ᵐ u, u ∈ Ioc T t → q u = 0) (z : ℂ) :
    -diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z =
      -diracHermiteBiehlerDirichlet q T z / diracHermiteBiehler q T z := by
  have hqT : IntegrableOn q (uIcc 0 T) :=
    uIcc_of_le hT.1 ▸ hq.mono_set (Icc_subset_Icc_right hT.2)
  have hG := diracScatteringMatrix_eq_of_ae_eq_zero hq hT h z
  rw [neg_div_diracHermiteBiehler_eq (uIcc_of_le (hT.1.trans hT.2) ▸ hq),
    neg_div_diracHermiteBiehler_eq hqT, diracScatteringA_def, diracScatteringB_def,
    diracScatteringA_def, diracScatteringB_def, hG]

/-- **The Weyl function of a compactly supported potential.** If `q` is locally integrable on
`[0, ∞)` and vanishes almost everywhere on `(T, ∞)` for some `T ≥ 0`, then
`m(z) = -E~(T, z) / E(T, z)` on the upper half-plane. -/
theorem diracWeylFunction_eq_of_ae_eq_zero (hq : LocallyIntegrableOn q (Ici 0)) {T : ℝ}
    (hT : 0 ≤ T) (h : ∀ᵐ u, u ∈ Ioi T → q u = 0) (hz : 0 < z.im) :
    diracWeylFunction q z = -diracHermiteBiehlerDirichlet q T z / diracHermiteBiehler q T z := by
  refine tendsto_nhds_unique (tendsto_neg_div_diracWeylFunction hq hz)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop T] with t ht
  refine (neg_div_diracHermiteBiehler_eq_of_ae_eq_zero
    (hq.integrableOn_Icc_of_Ici t) ⟨hT, ht⟩ ?_ z).symm
  filter_upwards [h] with u hu hmem using hu hmem.1

/-! ### Truncated potentials -/

/-- Truncating the potential to `[0, t]` preserves `E(t, ·)`. -/
theorem diracHermiteBiehler_indicator (ht : 0 ≤ t) (z : ℂ) :
    diracHermiteBiehler ((Icc 0 t).indicator q) t z = diracHermiteBiehler q t z := by
  simp only [diracHermiteBiehler_def, diracFundamentalMatrix_indicator ht]

/-- Truncating the potential to `[0, t]` preserves `E~(t, ·)`. -/
theorem diracHermiteBiehlerDirichlet_indicator (ht : 0 ≤ t) (z : ℂ) :
    diracHermiteBiehlerDirichlet ((Icc 0 t).indicator q) t z =
      diracHermiteBiehlerDirichlet q t z := by
  simp only [diracHermiteBiehlerDirichlet_def, diracFundamentalMatrix_indicator ht]

/-- **The Weyl function of a truncated potential** is the Weyl approximant: for the potential cut
off to `[0, T]`, `m_T(z) = -E~(T, z) / E(T, z)`. -/
theorem diracWeylFunction_indicator_Icc (hq : LocallyIntegrableOn q (Ici 0)) {T : ℝ} (hT : 0 ≤ T)
    (hz : 0 < z.im) :
    diracWeylFunction ((Icc 0 T).indicator q) z =
      -diracHermiteBiehlerDirichlet q T z / diracHermiteBiehler q T z := by
  rw [diracWeylFunction_eq_of_ae_eq_zero (hq.indicator_Icc T) hT
    (ae_indicator_Icc_eq_zero q 0 T) hz,
    diracHermiteBiehler_indicator hT, diracHermiteBiehlerDirichlet_indicator hT]

/-- The Weyl functions of the truncated potentials converge to that of the potential. -/
theorem tendsto_diracWeylFunction_indicator_Icc (hq : LocallyIntegrableOn q (Ici 0))
    (hz : 0 < z.im) :
    Tendsto (fun T ↦ diracWeylFunction ((Icc 0 T).indicator q) z) atTop
      (𝓝 (diracWeylFunction q z)) :=
  (tendsto_neg_div_diracWeylFunction hq hz).congr' <| by
    filter_upwards [eventually_ge_atTop 0] with T hT
    exact (diracWeylFunction_indicator_Icc hq hT hz).symm

end TauCeti
