/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Analysis.SpecialFunctions.Exp.Taylor
import TauCeti.MeasureTheory.Function.Lp.Bounded
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.QuadraticSums
import TauCeti.Probability.Process.Adapted
import TauCeti.Probability.Process.QuadraticVariation
import TauCeti.Probability.Process.UniformGrid
import TauCeti.Topology.Instances.NNReal.UniformGrid

/-!
# Complex exponential martingales for bounded continuous martingales

Proves that for a bounded, almost-surely continuous real martingale `X` on a raw filtration `ℱ`
under a finite measure `P` and a nondecreasing Lipschitz process `A` with `A 0 = 0` such that
`X ^ 2 - A` is a martingale, `t ↦ exp (I * α * X t + α ^ 2 / 2 * A t)` is a martingale for every
`α : ℝ`, via uniform-partition telescoping and martingale increment orthogonality.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Theorem 3.3.16.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition,
  Springer, 1999, Chapter IV, Theorem 3.6.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace MeasureTheory.Martingale

variable {Ω : Type*}

private abbrev expProc (X A : ℝ≥0 → Ω → ℝ) (α : ℝ) (t : ℝ≥0) (ω : Ω) : ℂ :=
  exp (I * α * X t ω + ((α ^ 2 / 2 * A t ω : ℝ) : ℂ))

private def expRem (α x a : ℝ) : ℂ := exp (I * α * x + ((α ^ 2 / 2 * a : ℝ) : ℂ)) - 1 -
  (I * α * x + ((α ^ 2 / 2 : ℝ) : ℂ) * ((a - x ^ 2 : ℝ) : ℂ))

private abbrev remTerm (X A : ℝ≥0 → Ω → ℝ) (α : ℝ) (u v : ℝ≥0) (ω : Ω) : ℂ :=
  expProc X A α u ω * expRem α (X v ω - X u ω) (A v ω - A u ω)

private abbrev remBound (X : ℝ≥0 → Ω → ℝ) (c : ℝ) (s t : ℝ≥0) (m : ℕ) (ω : Ω) : ℝ :=
  uniformGridMaxAbsSub X s t m ω * quadraticSum X (uniformGridFin s t m) ω +
    c * ((t : ℝ) - s) * uniformGridMaxAbsSub X s t m ω + (c * ((t : ℝ) - s)) ^ 2 / (m + 1 : ℝ)

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma ae_norm_expProc_le {X A : ℝ≥0 → Ω → ℝ} {c : ℝ} (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0)
    (hA_step : ∀ u v, u ≤ v → ∀ᵐ ω ∂P, 0 ≤ A v ω - A u ω ∧ A v ω - A u ω ≤ c * ((v : ℝ) - u))
    (α : ℝ) (u : ℝ≥0) : ∀ᵐ ω ∂P, ‖expProc X A α u ω‖ ≤ Real.exp (α ^ 2 / 2 * (c * (u : ℝ))) :=
  hA0.mp <| (hA_step 0 u bot_le).mono fun _ hA h0 ↦ by
    simpa [expProc, Complex.norm_exp, ← Complex.ofReal_pow] using Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (a := α ^ 2 / 2) (by simpa [h0] using hA.2) (by positivity))

private lemma exists_ae_norm_sum_expRem_le {X A : ℝ≥0 → Ω → ℝ} {R c : ℝ}
    (hXR : ∀ u, ∀ᵐ ω ∂P, |X u ω| ≤ R) (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0)
    (hA_step : ∀ u v, u ≤ v → ∀ᵐ ω ∂P, 0 ≤ A v ω - A u ω ∧ A v ω - A u ω ≤ c * ((v : ℝ) - u))
    (hc : 0 ≤ c) (α : ℝ) {s t : ℝ≥0} (hst : s ≤ t) : ∃ K ≥ 0, ∀ m : ℕ, ∀ᵐ ω ∂P, ‖∑ k : Fin (m + 1),
      remTerm X A α (uniformGridFin s t m k.castSucc) (uniformGridFin s t m k.succ) ω‖ ≤
      Real.exp (α ^ 2 / 2 * (c * (t : ℝ))) * K * remBound X c s t m ω := by
  let L := c * ((t : ℝ) - s); let Mz := Real.exp (α ^ 2 / 2 * (c * (t : ℝ)))
  have hL : 0 ≤ L := mul_nonneg hc (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))
  obtain ⟨K, hK0, hK⟩ := Complex.exists_norm_exp_I_mul_add_sub_le α (2 * R) hL
  refine ⟨K, hK0, fun m ↦ ?_⟩; let g := uniformGridFin s t m
  filter_upwards [ae_all_iff.2 fun k : Fin (m + 1) ↦
      ae_abs_sub_le_two_mul (hXR (g k.succ)) (hXR (g k.castSucc)),
    ae_all_iff.2 fun k : Fin (m + 1) ↦
      (hA_step _ _ (uniformGridFin_monotone s t m (Fin.castSucc_le_succ k))).mono fun _ hω ↦ by
        rw [coe_uniformGridFin_succ_sub_castSucc hst m k, ← mul_div_assoc] at hω; exact hω,
    ae_all_iff.2 fun k : Fin (m + 1) ↦
      (ae_norm_expProc_le (X := X) hA0 hA_step α (g k.castSucc)).mono fun _ hω ↦
        hω.trans (Real.exp_le_exp.2 <| mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (NNReal.coe_le_coe.2 (uniformGridFin_mem_Icc hst m k.castSucc).2) hc) (by positivity))]
    with ω hXω hAω hZω
  let D := uniformGridMaxAbsSub X s t m ω; have hD0 := uniformGridMaxAbsSub_nonneg X s t m ω
  have hMz : 0 ≤ Mz := (Real.exp_pos _).le; have hmne : (m : ℝ) + 1 ≠ 0 := by positivity
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun k : Fin (m + 1) ↦ Mz * K *
      (D * (X (g k.succ) ω - X (g k.castSucc) ω) ^ 2 +
        D * (L / (m + 1 : ℝ)) + (L / (m + 1 : ℝ)) ^ 2)) fun k _ ↦ ?_).trans_eq ?_
  · let x := X (g k.succ) ω - X (g k.castSucc) ω; let a := A (g k.succ) ω - A (g k.castSucc) ω
    have hDx : |x| ≤ D := abs_sub_le_uniformGridMaxAbsSub X s t m k ω
    have ha1 : 0 ≤ a := (hAω k).1; have ha2 : a ≤ L / (m + 1 : ℝ) := (hAω k).2
    have hrem : ‖expRem α x a‖ ≤ K * (D * x ^ 2 + D * a + a ^ 2) :=
      (hK (hXω k) ha1 (ha2.trans (div_le_self hL (by linarith [Nat.cast_nonneg (α := ℝ) m])))).trans
        (mul_le_mul_of_nonneg_left (by
          have : |x| ^ 3 ≤ D * x ^ 2 := by rw [pow_succ, sq_abs, mul_comm]; gcongr
          gcongr) hK0)
    exact ((norm_mul _ _).trans_le (mul_le_mul (hZω k) hrem (norm_nonneg _) hMz)).trans
      (by dsimp only [Mz]; rw [mul_assoc]; gcongr)
  · rw [← Finset.mul_sum]; congr 1; simp only [Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast; dsimp only [remBound, L, g, D]; rw [quadraticSum_def]; field_simp [hmne]

variable [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}

section PartitionEstimates

variable {X A : ℝ≥0 → Ω → ℝ} {R c : ℝ} (hX : Martingale X ℱ P)
  (hQ : Martingale (fun u ω ↦ X u ω ^ 2 - A u ω) ℱ P) (hXR : ∀ u, ∀ᵐ ω ∂P, |X u ω| ≤ R)
  (hA_step : ∀ u v, u ≤ v → ∀ᵐ ω ∂P, 0 ≤ A v ω - A u ω ∧ A v ω - A u ω ≤ c * ((v : ℝ) - u))
include hX hQ hXR hA_step

private lemma setIntegral_expProc_step (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0) (α : ℝ)
    (hZ_adapt : StronglyAdapted ℱ (expProc X A α)) (hZ_int : ∀ u, Integrable (expProc X A α u) P)
    {s u v : ℝ≥0} (huv : u ≤ v) (hsu : s ≤ u) {E : Set Ω} (hE : MeasurableSet[ℱ s] E) :
    IntegrableOn (fun ω ↦ remTerm X A α u v ω) E P ∧
      ∫ ω in E, (expProc X A α v ω - expProc X A α u ω) ∂P = ∫ ω in E, remTerm X A α u v ω ∂P := by
  have hA : StronglyAdapted ℱ A := hX.stronglyAdapted.of_sq_sub hQ.stronglyAdapted
  have hZ_bd := ae_norm_expProc_le (X := X) hA0 hA_step α u
  have hZ_asm := ((hZ_adapt u).mono (ℱ.le u)).aestronglyMeasurable (μ := P)
  have hmul {f : Ω → ℝ} (hf : Integrable f P) (c₀ : ℂ) :
      IntegrableOn (fun ω ↦ c₀ * (f ω • expProc X A α u ω)) E P :=
    (((Complex.ofRealCLM.integrable_comp hf).mul_bdd hZ_asm hZ_bd).const_mul c₀).integrableOn
  have hZs := ((hZ_int v).sub (hZ_int u)).integrableOn (s := E)
  have h1 := hmul (f := fun ω ↦ X v ω - X u ω) ((hX.integrable v).sub (hX.integrable u)) (I * α)
  have h2 := hmul (f := fun ω ↦ (X v ω - X u ω) ^ 2 - (A v ω - A u ω))
    (((memLp_sub_sq_of_bound 2 ((hX.stronglyAdapted v).mono (ℱ.le v)).aestronglyMeasurable
      ((hX.stronglyAdapted u).mono (ℱ.le u)).aestronglyMeasurable (hXR v)
      (hXR u)).integrable one_le_two).sub (hA.integrable_sub_of_nonneg_le (hA_step u v huv)))
    ((α ^ 2 / 2 : ℝ) : ℂ)
  have hdec (ω : Ω) : remTerm X A α u v ω = (expProc X A α v ω - expProc X A α u ω) -
      (I * (α : ℂ)) * ((X v ω - X u ω) • expProc X A α u ω) +
      ((α ^ 2 / 2 : ℝ) : ℂ) * (((X v ω - X u ω) ^ 2 - (A v ω - A u ω)) • expProc X A α u ω) := by
    have hexp_mul : expProc X A α u ω *
        exp (I * α * ((X v ω - X u ω : ℝ) : ℂ) + ((α ^ 2 / 2 * (A v ω - A u ω) : ℝ) : ℂ)) =
        expProc X A α v ω := by rw [← Complex.exp_add]; congr 1; push_cast; ring
    dsimp only [remTerm, expRem]; rw [mul_sub, mul_sub, mul_one, hexp_mul]
    simp [Complex.real_smul]; ring
  have hZs1 := hZs.sub h1; simp only [Pi.sub_def] at hZs hZs1
  refine ⟨by simp_rw [hdec]; exact hZs1.add h2, ?_⟩; simp_rw [hdec]
  rw [integral_add hZs1 h2, integral_sub hZs h1, integral_const_mul, integral_const_mul,
    hX.setIntegral_sub_smul_eq_zero huv (ℱ.mono hsu _ hE) (hZ_adapt u).aestronglyMeasurable
      (((hX.integrable v).sub (hX.integrable u)).smul_bdd _ hZ_asm hZ_bd).integrableOn,
    hX.setIntegral_sq_sub_smul_eq_zero hQ huv (ℱ.mono hsu _ hE) (hZ_adapt u).aestronglyMeasurable
      (((hQ.integrable v).sub (hQ.integrable u)).smul_bdd _ hZ_asm hZ_bd).integrableOn
      (((hX.integrable v).sub (hX.integrable u)).smul_bdd _
        (((hX.stronglyAdapted u).mono (ℱ.le u)).aestronglyMeasurable.smul hZ_asm)
        (MeasureTheory.ae_norm_smul_le (f := X u)
          ((hXR u).mono fun _ h ↦ (Real.norm_eq_abs _).trans_le h) hZ_bd)).integrableOn]; simp

private lemma integral_uniformGridMaxAbsSub_remBound_le (hc : 0 ≤ c) {s t : ℝ≥0} (hst : s ≤ t)
    (m : ℕ) : let L := c * ((t : ℝ) - s)
    Integrable (remBound X c s t m) P ∧ ∫ ω, remBound X c s t m ω ∂P ≤
      (√((4 * R ^ 2 * L + 2 * L ^ 2) * P.real univ) + L * √(P.real univ)) *
        √(∫ ω, uniformGridMaxAbsSub X s t m ω ^ 2 ∂P) + L ^ 2 * P.real univ / (m + 1 : ℝ) := by
  intro L
  let g := uniformGridFin s t m; let D := uniformGridMaxAbsSub X s t m; let S := quadraticSum X g
  have hXa := hX.stronglyAdapted
  have hL : 0 ≤ L := mul_nonneg hc (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))
  have hD_lp := memLp_uniformGridMaxAbsSub 2 s t m
    (fun k ↦ ((hXa (g k)).mono (ℱ.le _)).aestronglyMeasurable) (fun _ ↦ hXR _)
  have hS_lp := memLp_quadraticSum_of_bound 2 g
    (fun k ↦ ((hXa (g k)).mono (ℱ.le _)).aestronglyMeasurable) (fun _ ↦ hXR _)
  have hCS := (le_abs_self (∫ ω, D ω * S ω ∂P)).trans <|
    (abs_integral_mul_le_sqrt_integral_sq_mul_sqrt_integral_sq hD_lp hS_lp).trans <|
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt <| by
        simpa only [S, g, L, uniformGridFin_zero, uniformGridFin_last hst] using
          hX.integral_quadraticSum_sq_le hQ hA_step hc (uniformGridFin_monotone s t m)
            (fun _ ↦ hXR _)) (Real.sqrt_nonneg _)
  have hD1 : ∫ ω, D ω ∂P ≤ √(∫ ω, D ω ^ 2 ∂P) * √(P.real univ) := by
    simpa only [Measure.restrict_univ] using (le_abs_self _).trans
      (abs_setIntegral_le_sqrt_integral_sq_mul_sqrt_measureReal hD_lp (measure_ne_top P univ))
  have hDS := hD_lp.integrable_mul hS_lp; have hLD := (hD_lp.integrable one_le_two).const_mul L
  have hterm : P.real univ * (L ^ 2 / (m + 1 : ℝ)) = L ^ 2 * P.real univ / (m + 1 : ℝ) := by ring
  refine ⟨(hDS.add hLD).add (integrable_const _), ?_⟩; dsimp only [remBound]
  rw [integral_add (f := fun ω ↦ D ω * S ω + L * D ω) (hDS.add hLD) (integrable_const _),
    integral_add (f := fun ω ↦ D ω * S ω) hDS hLD, integral_const_mul, integral_const, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hD1 hL, hterm]

private lemma exists_norm_setIntegral_expProc_sub_le (hc : 0 ≤ c) (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0)
    (α : ℝ) (hZ_adapt : StronglyAdapted ℱ (expProc X A α))
    (hZ_int : ∀ u, Integrable (expProc X A α u) P) {s t : ℝ≥0} (hst : s ≤ t)
    {E : Set Ω} (hE : MeasurableSet[ℱ s] E) :
    ∃ C₁ C₂ : ℝ, ∀ m : ℕ, ‖∫ ω in E, (expProc X A α t ω - expProc X A α s ω) ∂P‖ ≤
      C₁ * √(∫ ω, uniformGridMaxAbsSub X s t m ω ^ 2 ∂P) + C₂ / (m + 1 : ℝ) := by
  let L := c * ((t : ℝ) - s); let Mz := Real.exp (α ^ 2 / 2 * (c * (t : ℝ)))
  obtain ⟨K, hK0, hK⟩ := exists_ae_norm_sum_expRem_le hXR hA0 hA_step hc α hst
  refine ⟨Mz * K * (√((4 * R ^ 2 * L + 2 * L ^ 2) * P.real univ) + L * √(P.real univ)),
    Mz * K * (L ^ 2 * P.real univ), fun m ↦ ?_⟩; let g := uniformGridFin s t m
  have hstepk (k : Fin (m + 1)) := setIntegral_expProc_step hX hQ hXR hA_step hA0 α hZ_adapt
    hZ_int (uniformGridFin_monotone s t m (Fin.castSucc_le_succ k))
    (uniformGridFin_mem_Icc hst m k.castSucc).1 hE
  obtain ⟨hf_int, hf_le⟩ := integral_uniformGridMaxAbsSub_remBound_le hX hQ hXR hA_step hc hst m
  have htele : ∫ ω in E, (expProc X A α t ω - expProc X A α s ω) ∂P =
      ∫ ω in E, ∑ k : Fin (m + 1), remTerm X A α (g k.castSucc) (g k.succ) ω ∂P := by
    rw [integral_finsetSum _ fun k _ ↦ (hstepk k).1, ← Finset.sum_congr rfl fun k _ ↦ (hstepk k).2,
      ← integral_finsetSum Finset.univ fun _ _ ↦ by
        simpa only [IntegrableOn, Pi.sub_def] using ((hZ_int _).sub (hZ_int _)).integrableOn]
    congr 1; ext ω; rw [Fin.sum_univ_succ_sub_castSucc (fun k ↦ expProc X A α (g k) ω)]
    dsimp only [g]; rw [uniformGridFin_zero, uniformGridFin_last hst]
  rw [htele]; refine ((norm_integral_le_integral_norm _).trans ((integral_mono_ae
    (integrable_finsetSum _ fun k _ ↦ (hstepk k).1).norm (hf_int.const_mul (Mz * K)).integrableOn
    (ae_restrict_of_ae (hK m))).trans (setIntegral_le_integral (hf_int.const_mul (Mz * K))
      (ae_of_all P fun ω ↦ by
        have := uniformGridMaxAbsSub_nonneg X s t m ω; have := quadraticSum_nonneg X g ω
        dsimp [Pi.zero_apply, remBound]; have := NNReal.coe_le_coe.2 hst; positivity)))).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hf_le (by positivity)).trans_eq (by ring)

end PartitionEstimates

/-- **Complex exponential martingale for a bounded continuous martingale with Lipschitz bracket.**
If `X` is a bounded, almost-surely continuous real martingale, `A` is a nondecreasing Lipschitz
process starting at `0`, and `X ^ 2 - A` is a martingale, then
`t ↦ exp (I * α * X t + α ^ 2 / 2 * A t)` is a martingale for every `α : ℝ`. -/
theorem exp_I_mul_add_of_bounded {X A : ℝ≥0 → Ω → ℝ} {R c : ℝ}
    (hX : Martingale X ℱ P) (hQ : Martingale (fun u ω ↦ X u ω ^ 2 - A u ω) ℱ P)
    (hcont : ∀ᵐ ω ∂P, Continuous (X · ω)) (hXR : ∀ u, ∀ᵐ ω ∂P, |X u ω| ≤ R)
    (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0)
    (hA_step : ∀ u v, u ≤ v → ∀ᵐ ω ∂P, 0 ≤ A v ω - A u ω ∧ A v ω - A u ω ≤ c * ((v : ℝ) - u))
    (α : ℝ) : Martingale (fun t ω ↦ exp (I * α * X t ω + ((α ^ 2 / 2 * A t ω : ℝ) : ℂ))) ℱ P := by
  have hA_adapt : StronglyAdapted ℱ A := hX.stronglyAdapted.of_sq_sub hQ.stronglyAdapted
  have hA_step' u v (huv : u ≤ v) := (hA_step u v huv).mono fun _ hω ↦ And.intro hω.1 <| hω.2.trans
    (mul_le_mul_of_nonneg_right (le_max_left c 0) (sub_nonneg.2 (NNReal.coe_le_coe.2 huv)))
  have hZ_adapt : StronglyAdapted ℱ (expProc X A α) := fun u ↦
    Complex.continuous_exp.comp_stronglyMeasurable <| (stronglyMeasurable_const.mul <|
      Complex.continuous_ofReal.comp_stronglyMeasurable (hX.stronglyAdapted u)).add <|
      Complex.continuous_ofReal.comp_stronglyMeasurable (stronglyMeasurable_const.mul (hA_adapt u))
  have hZ_int u : Integrable (expProc X A α u) P := (integrable_const _).mono'
    ((hZ_adapt u).mono (ℱ.le u)).aestronglyMeasurable (ae_norm_expProc_le (X := X) hA0 hA_step' α u)
  rw [hZ_adapt.martingale_iff_setIntegral_eq hZ_int]; intro s t hst E hE
  rw [eq_comm, ← sub_eq_zero, ← integral_sub (hZ_int t).integrableOn (hZ_int s).integrableOn,
    ← norm_eq_zero]
  obtain ⟨C₁, C₂, hbd⟩ := exists_norm_setIntegral_expProc_sub_le hX hQ hXR hA_step'
    (le_max_right c 0) hA0 α hZ_adapt hZ_int hst hE
  exact le_antisymm (ge_of_tendsto' (by
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero, mul_one_div, add_zero] using
      ((Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_integral_uniformGridMaxAbsSub_sq hst
        (fun u _ ↦ ((hX.stronglyAdapted u).mono (ℱ.le u)).aestronglyMeasurable)
        (hcont.mono fun _ hω ↦ hω.continuousOn) (fun u _ ↦ hXR u))).const_mul C₁).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C₂)) hbd) (norm_nonneg _)

end MeasureTheory.Martingale
