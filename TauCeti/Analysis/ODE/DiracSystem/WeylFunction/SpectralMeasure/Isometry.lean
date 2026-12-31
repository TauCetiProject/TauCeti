/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.DeBranges.L2Embedding
public import TauCeti.Analysis.ODE.DiracSystem.DeBranges.IsometricChain
public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.SpectralMeasure
public import TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Asymptotics
import TauCeti.Analysis.Complex.DeBranges.Boundary
import TauCeti.Analysis.Fourier.PaleyWiener.MeasureUniqueness
import TauCeti.Analysis.Fourier.PaleyWiener.NormExtension
import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Reflection
import TauCeti.Analysis.ODE.DiracSystem.RealAxis
import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.SpectralMeasure.Truncation
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.WeightL2Isometry

/-!
# The isometric embedding into `L²` of the spectral measure of a Dirac system

Let `q` be locally integrable on `[0, ∞)`, let `μ_q` and `μ~_q` be the Neumann and Dirichlet
spectral measures of the Dirac system with potential `q`, and let `E(t, ·)` and `E~(t, ·)` be its
Hermite–Biehler functions. For every `t ≥ 0` and every `F` in the Paley–Wiener space `PW_t`,

`∫ |F|² dμ_q = ‖F‖²_{B(E(t,·))}` and `∫ |F|² dμ~_q = ‖F‖²_{B(E~(t,·))}`,

and `μ_q`, `μ~_q` are the only Poisson-finite measures with these properties for all `t > 0`. For
`t > 0`, when `E(t, ·)` and `E~(t, ·)` are Hermite–Biehler functions, restriction to the real line
is therefore an isometric embedding of the Hilbert space `B(E(t, ·))` into `L²(μ_q)`, and of
`B(E~(t, ·))` into `L²(μ~_q)`.

For the potential cut off to `[0, T]` the spectral measure is `μ_T = dx / |E(T, x)|²`, so that
`∫ |F|² dμ_T = ‖F‖²_{B(E(T,·))}`, which is `‖F‖²_{B(E(t,·))}` for `T ≥ t` by the isometric chain.
If `z F ∈ PW_t` as well, then `(1 + x²) |F(x)|² → 0` at `±∞`, and the weak convergence of the circle
measures of the `μ_T` (`TauCeti.tendsto_toCircle_diracSpectralMeasure_indicator_Icc`) gives
`∫ |F|² dμ_T → ∫ |F|² dμ_q`. Such `F` are dense in `PW_t`, and the identity extends
(`TauCeti.eLpNorm_eq_of_forall_mul_mem_paleyWienerSpace`). The Dirichlet statements are the Neumann
statements for the potential `-q`.

## Main results

* `TauCeti.eLpNorm_diracSpectralMeasure`, `TauCeti.eLpNorm_diracDirichletSpectralMeasure`: the norm
  of `L²` of the spectral measure is the de Branges norm on `PW_t`.
* `TauCeti.integral_norm_sq_diracSpectralMeasure`,
  `TauCeti.integral_norm_sq_diracDirichletSpectralMeasure`: the same for squared norms.
* `TauCeti.lintegral_enorm_sq_diracSpectralMeasure`,
  `TauCeti.lintegral_enorm_sq_diracDirichletSpectralMeasure`: the same as
  `∫ |F|² dμ_q = ∫ |F(x) / E(t, x)|² dx`.
* `TauCeti.eq_diracSpectralMeasure_iff`, `TauCeti.eq_diracDirichletSpectralMeasure_iff`: a measure
  is the spectral measure if and only if it is Poisson-finite and has this property for all `t > 0`.
* `TauCeti.diracSpectralEmbedding`, `TauCeti.diracDirichletSpectralEmbedding`: the isometric
  embeddings, compatible with the inclusions of the isometric chain
  (`TauCeti.diracSpectralEmbedding_diracDeBrangesInclusion`,
  `TauCeti.diracDirichletSpectralEmbedding_diracDeBrangesInclusionDirichlet`).

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §2.
* R. Romanov, *Canonical systems and de Branges spaces*, arXiv:1408.6022, §8, Theorem 16.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {q : ℝ → ℂ} {t : ℝ} {F : ℂ → ℂ}

section Neumann

/-- For `F ∈ PW_t`, the norm of `F` in `L²(dx / |E(t, x)|²)` is the de Branges norm. -/
private theorem eLpNorm_withDensity_inv_norm_sq_diracHermiteBiehler (hq : IntegrableOn q (Icc 0 t))
    (ht : 0 ≤ t) (hF : F ∈ paleyWienerSpace t ht) :
    eLpNorm (fun x : ℝ ↦ F x) 2
        (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (‖diracHermiteBiehler q t x‖ ^ 2)⁻¹) =
      ENNReal.ofReal (deBrangesNorm (diracHermiteBiehler q t) F) := by
  have hE := differentiable_diracHermiteBiehler (uIcc_of_le ht ▸ hq)
  have hEc : Continuous fun x : ℝ ↦ diracHermiteBiehler q t x :=
    hE.continuous.comp continuous_ofReal
  have hF' := (memDeBranges_diracHermiteBiehler_iff hq ht).2 hF
  rw [eLpNorm_withDensity_inv_norm_sq (memLp_of_mem_paleyWienerSpace ht hF).aestronglyMeasurable
    hEc.aestronglyMeasurable, hF'.deBrangesNorm_eq_eLpNorm hE,
    ENNReal.ofReal_toReal (hF'.memLp_div_ofReal hE).eLpNorm_ne_top]

/-- The isometry for `F ∈ PW_t` with `z F ∈ PW_t`, from the weak convergence of the spectral
measures of the truncated potentials. -/
private theorem eLpNorm_diracSpectralMeasure_of_mul_mem (hq : LocallyIntegrableOn q (Ici 0))
    (ht : 0 ≤ t) (hF : F ∈ paleyWienerSpace t ht)
    (hzF : (fun z ↦ z * F z) ∈ paleyWienerSpace t ht) :
    eLpNorm (fun x : ℝ ↦ F x) 2 (diracSpectralMeasure q) =
      ENNReal.ofReal (deBrangesNorm (diracHermiteBiehler q t) F) := by
  have hc : Continuous fun x : ℝ ↦ F x :=
    (differentiable_of_mem_paleyWienerSpace ht hF).continuous.comp continuous_ofReal
  have hc2 : Continuous fun x : ℝ ↦ ‖F x‖ ^ 2 := hc.norm.pow 2
  have h0 := tendsto_one_add_sq_mul_norm_sq_of_mul_mem_paleyWienerSpace ht hF hzF
  have hμ := isPoissonFinite_diracSpectralMeasure hq
  obtain ⟨β, hβ⟩ := exists_im_diracWeylFunction_eq hq
  have hlim := IsPoissonFinite.tendsto_integral_of_tendsto_toCircle _ hμ
    (tendsto_toCircle_diracSpectralMeasure_indicator_Icc hq hβ) hc2 h0
  -- For `T ≥ t` the integrals on the left do not depend on `T`, by the isometric chain.
  have hT : ∀ᶠ T in atTop, ∫ x : ℝ, ‖F x‖ ^ 2 ∂diracSpectralMeasure ((Icc 0 T).indicator q) =
      deBrangesNorm (diracHermiteBiehler q t) F ^ 2 := by
    filter_upwards [eventually_ge_atTop t] with T htT
    have hqT := hq.integrableOn_Icc_of_Ici T
    rw [integral_norm_sq_eq_toReal_eLpNorm_sq hc.aestronglyMeasurable,
      diracSpectralMeasure_indicator_Icc hqT (ht.trans htT),
      eLpNorm_withDensity_inv_norm_sq_diracHermiteBiehler hqT (ht.trans htT)
        (paleyWienerSpace_mono ht _ htT hF), ENNReal.toReal_ofReal (deBrangesNorm_nonneg _ _),
      deBrangesNorm_diracHermiteBiehler_eq_of_mem_paleyWienerSpace hqT ht htT hF]
  have h := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hT.mono fun _ ↦ Eq.symm))
  have hL : MemLp (fun x : ℝ ↦ F x) 2 (diracSpectralMeasure q) := by
    have := hμ.isFiniteMeasureOnCompacts
    refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
      (hc2.locallyIntegrable.integrable_of_isBigO_cocompact
        (g := fun x : ℝ ↦ (1 + x ^ 2)⁻¹) ?_ (((isPoissonFinite_iff _).1 hμ).integrableAtFilter _))
    refine ((h0.isBigO_one ℝ).mul (Asymptotics.isBigO_refl (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) _)).congr
      (fun x ↦ ?_) fun x ↦ one_mul _
    rw [mul_comm, inv_mul_cancel_left₀ (by positivity)]
  rw [integral_norm_sq_eq_toReal_eLpNorm_sq hc.aestronglyMeasurable,
    sq_eq_sq₀ ENNReal.toReal_nonneg (deBrangesNorm_nonneg _ _)] at h
  rw [← h, ENNReal.ofReal_toReal hL.eLpNorm_ne_top]

/-- **The isometric embedding for the Neumann spectral measure.** For `q` locally integrable on
`[0, ∞)`, `t ≥ 0` and `F ∈ PW_t`, `‖F‖_{L²(μ_q)} = ‖F‖_{B(E(t,·))}`. -/
theorem eLpNorm_diracSpectralMeasure (hq : LocallyIntegrableOn q (Ici 0)) (ht : 0 ≤ t)
    (hF : F ∈ paleyWienerSpace t ht) :
    eLpNorm (fun x : ℝ ↦ F x) 2 (diracSpectralMeasure q) =
      ENNReal.ofReal (deBrangesNorm (diracHermiteBiehler q t) F) := by
  have hqt := hq.integrableOn_Icc_of_Ici t
  rw [← eLpNorm_withDensity_inv_norm_sq_diracHermiteBiehler hqt ht hF]
  set m := Real.exp (-|∫ s in (0 : ℝ)..t, ‖q s‖|)
  refine eLpNorm_eq_of_forall_mul_mem_paleyWienerSpace ht (c := ENNReal.ofReal (m ^ 2)⁻¹)
    ENNReal.ofReal_ne_top ?_ (fun G hG hzG ↦ ?_) hF
  · rw [← withDensity_const]
    refine withDensity_mono (.of_forall fun x ↦ ENNReal.ofReal_le_ofReal ?_)
    have : 0 < m := Real.exp_pos _
    gcongr
    exact exp_neg_le_norm_diracHermiteBiehler_ofReal (uIcc_of_le ht ▸ hqt) x
  · rw [eLpNorm_diracSpectralMeasure_of_mul_mem hq ht hG hzG,
      eLpNorm_withDensity_inv_norm_sq_diracHermiteBiehler hqt ht hG]

/-- The functions of `PW_t` are square integrable for the Neumann spectral measure. -/
theorem memLp_diracSpectralMeasure (hq : LocallyIntegrableOn q (Ici 0)) (ht : 0 ≤ t)
    (hF : F ∈ paleyWienerSpace t ht) : MemLp (fun x : ℝ ↦ F x) 2 (diracSpectralMeasure q) :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((eLpNorm_diracSpectralMeasure hq ht hF).trans_lt ENNReal.ofReal_lt_top)

/-- For `F ∈ PW_t`, `∫ |F|² dμ_q = ‖F‖²_{B(E(t,·))}`. -/
theorem integral_norm_sq_diracSpectralMeasure (hq : LocallyIntegrableOn q (Ici 0)) (ht : 0 ≤ t)
    (hF : F ∈ paleyWienerSpace t ht) :
    ∫ x : ℝ, ‖F x‖ ^ 2 ∂diracSpectralMeasure q =
      deBrangesNorm (diracHermiteBiehler q t) F ^ 2 := by
  rw [integral_norm_sq_eq_toReal_eLpNorm_sq
    (memLp_diracSpectralMeasure hq ht hF).aestronglyMeasurable,
    eLpNorm_diracSpectralMeasure hq ht hF, ENNReal.toReal_ofReal (deBrangesNorm_nonneg _ _)]

/-- For `F ∈ PW_t`, `∫ |F|² dμ_q = ∫ |F(x) / E(t, x)|² dx`. -/
theorem lintegral_enorm_sq_diracSpectralMeasure (hq : LocallyIntegrableOn q (Ici 0)) (ht : 0 ≤ t)
    (hF : F ∈ paleyWienerSpace t ht) :
    ∫⁻ x : ℝ, ‖F x‖ₑ ^ 2 ∂diracSpectralMeasure q =
      ∫⁻ x : ℝ, ‖F x / diracHermiteBiehler q t x‖ₑ ^ 2 := by
  have hqt := hq.integrableOn_Icc_of_Ici t
  have hE := differentiable_diracHermiteBiehler (uIcc_of_le ht ▸ hqt)
  have hF' := (memDeBranges_diracHermiteBiehler_iff hqt ht).2 hF
  have hL := hF'.memLp_div_ofReal hE
  rw [← eLpNorm_two_sq_eq_lintegral (memLp_diracSpectralMeasure hq ht hF).aestronglyMeasurable,
    ← eLpNorm_two_sq_eq_lintegral hL.aestronglyMeasurable, eLpNorm_diracSpectralMeasure hq ht hF,
    hF'.deBrangesNorm_eq_eLpNorm hE, ENNReal.ofReal_toReal hL.eLpNorm_ne_top]

/-- **Uniqueness of the Neumann spectral measure.** `μ_q` is the only Poisson-finite measure `ν`
with `∫ |F|² dν = ‖F‖²_{B(E(t,·))}` for all `t > 0` and `F ∈ PW_t`. -/
theorem eq_diracSpectralMeasure_iff (hq : LocallyIntegrableOn q (Ici 0)) {ν : Measure ℝ} :
    ν = diracSpectralMeasure q ↔ IsPoissonFinite ν ∧
      ∀ (t : ℝ) (ht : 0 < t), ∀ F ∈ paleyWienerSpace t ht.le,
        ∫ x : ℝ, ‖F x‖ ^ 2 ∂ν = deBrangesNorm (diracHermiteBiehler q t) F ^ 2 := by
  refine ⟨?_, fun ⟨hν, h⟩ ↦ hν.eq_of_paleyWiener_integral_norm_sq_eq
    (isPoissonFinite_diracSpectralMeasure hq) fun t ht F hF ↦ ?_⟩
  · rintro rfl
    exact ⟨isPoissonFinite_diracSpectralMeasure hq,
      fun t ht F hF ↦ integral_norm_sq_diracSpectralMeasure hq ht.le hF⟩
  · rw [h t ht F hF, integral_norm_sq_diracSpectralMeasure hq ht.le hF]

/-- **The isometric embedding `B(E(t, ·)) → L²(μ_q)`** for `q` locally integrable on `[0, ∞)`,
given by restriction to the real line (`TauCeti.diracSpectralEmbedding_ae_eq`). The function
`E(t, ·)` is assumed to be Hermite–Biehler. This holds for `t > 0`
(`TauCeti.isHermiteBiehler_diracHermiteBiehler`) but not for `t = 0`, where `E(0, ·) = 1`. -/
noncomputable def diracSpectralEmbedding [Fact (IsHermiteBiehler (diracHermiteBiehler q t))]
    (hq : LocallyIntegrableOn q (Ici 0)) (ht : 0 ≤ t) :
    DeBrangesSpace (diracHermiteBiehler q t) →ₗᵢ[ℂ] Lp ℂ 2 (diracSpectralMeasure q) :=
  DeBrangesSpace.toLp fun _ hF ↦ eLpNorm_diracSpectralMeasure hq ht
    ((memDeBranges_diracHermiteBiehler_iff (hq.integrableOn_Icc_of_Ici t) ht).1 hF)

/-- `TauCeti.diracSpectralEmbedding` is the embedding `TauCeti.DeBrangesSpace.toLp` for
`E(t, ·)` and `μ_q`. -/
theorem diracSpectralEmbedding_def [Fact (IsHermiteBiehler (diracHermiteBiehler q t))]
    (hq : LocallyIntegrableOn q (Ici 0)) (ht : 0 ≤ t) :
    diracSpectralEmbedding hq ht = DeBrangesSpace.toLp fun _ hF ↦
      eLpNorm_diracSpectralMeasure hq ht
        ((memDeBranges_diracHermiteBiehler_iff (hq.integrableOn_Icc_of_Ici t) ht).1 hF) :=
  (rfl)

/-- The embedding `B(E(t, ·)) → L²(μ_q)` sends `F` to its restriction to the real line. -/
theorem diracSpectralEmbedding_ae_eq [Fact (IsHermiteBiehler (diracHermiteBiehler q t))]
    (hq : LocallyIntegrableOn q (Ici 0)) (ht : 0 ≤ t)
    (F : DeBrangesSpace (diracHermiteBiehler q t)) :
    diracSpectralEmbedding hq ht F =ᵐ[diracSpectralMeasure q]
      fun x : ℝ ↦ DeBrangesSpace.toFun F x := by
  rw [diracSpectralEmbedding_def]
  exact DeBrangesSpace.toLp_ae_eq _ F

/-- The embeddings into `L²(μ_q)` are compatible with the inclusions
`B(E(s, ·)) → B(E(t, ·))` of the isometric chain. -/
@[simp]
theorem diracSpectralEmbedding_diracDeBrangesInclusion {s : ℝ}
    [Fact (IsHermiteBiehler (diracHermiteBiehler q s))]
    [Fact (IsHermiteBiehler (diracHermiteBiehler q t))] (hq : LocallyIntegrableOn q (Ici 0))
    (hs : 0 ≤ s) (hst : s ≤ t) (F : DeBrangesSpace (diracHermiteBiehler q s)) :
    diracSpectralEmbedding hq (hs.trans hst)
        (diracDeBrangesInclusion (hq.integrableOn_Icc_of_Ici t) hs hst F) =
      diracSpectralEmbedding hq hs F := by
  simp only [diracSpectralEmbedding_def, diracDeBrangesInclusion_def,
    DeBrangesSpace.toLp_inclusion]

end Neumann

section Dirichlet

/-- **The isometric embedding for the Dirichlet spectral measure.** For `q` locally integrable on
`[0, ∞)`, `t ≥ 0` and `F ∈ PW_t`, `‖F‖_{L²(μ~_q)} = ‖F‖_{B(E~(t,·))}`. -/
theorem eLpNorm_diracDirichletSpectralMeasure (hq : LocallyIntegrableOn q (Ici 0)) (ht : 0 ≤ t)
    (hF : F ∈ paleyWienerSpace t ht) :
    eLpNorm (fun x : ℝ ↦ F x) 2 (diracDirichletSpectralMeasure q) =
      ENNReal.ofReal (deBrangesNorm (diracHermiteBiehlerDirichlet q t) F) := by
  rw [← diracSpectralMeasure_neg_potential hq, eLpNorm_diracSpectralMeasure hq.neg ht hF,
    deBrangesNorm_diracHermiteBiehler_neg_potential (hq.integrableOn_Icc_of_Ici t) ht]

/-- The functions of `PW_t` are square integrable for the Dirichlet spectral measure. -/
theorem memLp_diracDirichletSpectralMeasure (hq : LocallyIntegrableOn q (Ici 0)) (ht : 0 ≤ t)
    (hF : F ∈ paleyWienerSpace t ht) :
    MemLp (fun x : ℝ ↦ F x) 2 (diracDirichletSpectralMeasure q) :=
  diracSpectralMeasure_neg_potential hq ▸ memLp_diracSpectralMeasure hq.neg ht hF

/-- For `F ∈ PW_t`, `∫ |F|² dμ~_q = ‖F‖²_{B(E~(t,·))}`. -/
theorem integral_norm_sq_diracDirichletSpectralMeasure (hq : LocallyIntegrableOn q (Ici 0))
    (ht : 0 ≤ t) (hF : F ∈ paleyWienerSpace t ht) :
    ∫ x : ℝ, ‖F x‖ ^ 2 ∂diracDirichletSpectralMeasure q =
      deBrangesNorm (diracHermiteBiehlerDirichlet q t) F ^ 2 := by
  rw [← diracSpectralMeasure_neg_potential hq, integral_norm_sq_diracSpectralMeasure hq.neg ht hF,
    deBrangesNorm_diracHermiteBiehler_neg_potential (hq.integrableOn_Icc_of_Ici t) ht]

/-- For `F ∈ PW_t`, `∫ |F|² dμ~_q = ∫ |F(x) / E~(t, x)|² dx`. -/
theorem lintegral_enorm_sq_diracDirichletSpectralMeasure (hq : LocallyIntegrableOn q (Ici 0))
    (ht : 0 ≤ t) (hF : F ∈ paleyWienerSpace t ht) :
    ∫⁻ x : ℝ, ‖F x‖ₑ ^ 2 ∂diracDirichletSpectralMeasure q =
      ∫⁻ x : ℝ, ‖F x / diracHermiteBiehlerDirichlet q t x‖ₑ ^ 2 := by
  rw [← diracSpectralMeasure_neg_potential hq,
    lintegral_enorm_sq_diracSpectralMeasure hq.neg ht hF]
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ← ofReal_norm, norm_div, norm_div,
    norm_diracHermiteBiehler_neg_potential hq ht]

/-- **Uniqueness of the Dirichlet spectral measure.** `μ~_q` is the only Poisson-finite measure `ν`
with `∫ |F|² dν = ‖F‖²_{B(E~(t,·))}` for all `t > 0` and `F ∈ PW_t`. -/
theorem eq_diracDirichletSpectralMeasure_iff (hq : LocallyIntegrableOn q (Ici 0))
    {ν : Measure ℝ} :
    ν = diracDirichletSpectralMeasure q ↔ IsPoissonFinite ν ∧
      ∀ (t : ℝ) (ht : 0 < t), ∀ F ∈ paleyWienerSpace t ht.le,
        ∫ x : ℝ, ‖F x‖ ^ 2 ∂ν = deBrangesNorm (diracHermiteBiehlerDirichlet q t) F ^ 2 := by
  rw [← diracSpectralMeasure_neg_potential hq, eq_diracSpectralMeasure_iff hq.neg]
  refine and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ forall₂_congr fun F _ ↦ ?_
  rw [deBrangesNorm_diracHermiteBiehler_neg_potential (hq.integrableOn_Icc_of_Ici t) ht.le]

/-- **The isometric embedding `B(E~(t, ·)) → L²(μ~_q)`** for `q` locally integrable on `[0, ∞)`,
given by restriction to the real line (`TauCeti.diracDirichletSpectralEmbedding_ae_eq`). The
function `E~(t, ·)` is assumed to be Hermite–Biehler. This holds for `t > 0`
(`TauCeti.isHermiteBiehler_diracHermiteBiehlerDirichlet`) but not for `t = 0`, where
`E~(0, ·) = -i`. -/
noncomputable def diracDirichletSpectralEmbedding
    [Fact (IsHermiteBiehler (diracHermiteBiehlerDirichlet q t))]
    (hq : LocallyIntegrableOn q (Ici 0)) (ht : 0 ≤ t) :
    DeBrangesSpace (diracHermiteBiehlerDirichlet q t) →ₗᵢ[ℂ]
      Lp ℂ 2 (diracDirichletSpectralMeasure q) :=
  DeBrangesSpace.toLp fun _ hF ↦ eLpNorm_diracDirichletSpectralMeasure hq ht
    ((memDeBranges_diracHermiteBiehlerDirichlet_iff (hq.integrableOn_Icc_of_Ici t) ht).1 hF)

/-- `TauCeti.diracDirichletSpectralEmbedding` is the embedding `TauCeti.DeBrangesSpace.toLp` for
`E~(t, ·)` and `μ~_q`. -/
theorem diracDirichletSpectralEmbedding_def
    [Fact (IsHermiteBiehler (diracHermiteBiehlerDirichlet q t))]
    (hq : LocallyIntegrableOn q (Ici 0)) (ht : 0 ≤ t) :
    diracDirichletSpectralEmbedding hq ht = DeBrangesSpace.toLp fun _ hF ↦
      eLpNorm_diracDirichletSpectralMeasure hq ht
        ((memDeBranges_diracHermiteBiehlerDirichlet_iff (hq.integrableOn_Icc_of_Ici t) ht).1 hF) :=
  (rfl)

/-- The embedding `B(E~(t, ·)) → L²(μ~_q)` sends `F` to its restriction to the real line. -/
theorem diracDirichletSpectralEmbedding_ae_eq
    [Fact (IsHermiteBiehler (diracHermiteBiehlerDirichlet q t))]
    (hq : LocallyIntegrableOn q (Ici 0)) (ht : 0 ≤ t)
    (F : DeBrangesSpace (diracHermiteBiehlerDirichlet q t)) :
    diracDirichletSpectralEmbedding hq ht F =ᵐ[diracDirichletSpectralMeasure q]
      fun x : ℝ ↦ DeBrangesSpace.toFun F x := by
  rw [diracDirichletSpectralEmbedding_def]
  exact DeBrangesSpace.toLp_ae_eq _ F

/-- The embeddings into `L²(μ~_q)` are compatible with the inclusions
`B(E~(s, ·)) → B(E~(t, ·))` of the isometric chain. -/
@[simp]
theorem diracDirichletSpectralEmbedding_diracDeBrangesInclusionDirichlet {s : ℝ}
    [Fact (IsHermiteBiehler (diracHermiteBiehlerDirichlet q s))]
    [Fact (IsHermiteBiehler (diracHermiteBiehlerDirichlet q t))]
    (hq : LocallyIntegrableOn q (Ici 0)) (hs : 0 ≤ s) (hst : s ≤ t)
    (F : DeBrangesSpace (diracHermiteBiehlerDirichlet q s)) :
    diracDirichletSpectralEmbedding hq (hs.trans hst)
        (diracDeBrangesInclusionDirichlet (hq.integrableOn_Icc_of_Ici t) hs hst F) =
      diracDirichletSpectralEmbedding hq hs F := by
  simp only [diracDirichletSpectralEmbedding_def, diracDeBrangesInclusionDirichlet_def,
    DeBrangesSpace.toLp_inclusion]

end Dirichlet

end TauCeti
