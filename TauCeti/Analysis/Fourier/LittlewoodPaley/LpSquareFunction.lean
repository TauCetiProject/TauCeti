/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
public import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.SequenceValued
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# The Littlewood–Paley square function theorem on `Lᵖ`

Let `φ` be a smooth bump function on a finite-dimensional real inner product space `E`, let
`ψ₀ = φ, ψ₁, ψ₂, …` be the inhomogeneous Littlewood–Paley partition built from it, and let
`Δⱼ` be the Littlewood–Paley blocks, the Fourier multipliers with symbols `ψⱼ` on tempered
distributions. On `Lᵖ`, `1 ≤ p ≤ ∞`, they are the bounded operators
`TemperedDistribution.littlewoodPaleyBlockLp`. This file proves the Littlewood–Paley theorem for
every function in `Lᵖ`: for a complex Hilbert space `H` and `1 < p < ∞` there is a constant `C`,
depending on `φ`, `p` and `H`, such that the square function
`S f = (∑ⱼ ‖Δⱼ f‖²)^{1/2}` satisfies

`‖S f‖_p ≤ C ‖f‖_p` and `‖f‖_p ≤ C ‖S f‖_p`

for every `f ∈ Lᵖ(E, H)`
(`TemperedDistribution.exists_eLpNorm_tsum_enorm_littlewoodPaleyBlockLp_sq_rpow_le` and
`TemperedDistribution.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_littlewoodPaleyBlockLp_sq_rpow`).
So `‖f‖_p` and `‖S f‖_p` are equivalent norms on `Lᵖ`.

The two inequalities are known for `f ∈ L²` with the blocks taken as `L²` Fourier multipliers
(`TauCeti.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le` and
`TauCeti.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow`). On a function
in `Lᵖ ∩ L²` the two kinds of blocks agree almost everywhere
(`TemperedDistribution.littlewoodPaleyBlockLp_ae_eq_fourierMultiplierCLM`): both are the Fourier
multiplier with symbol `ψⱼ` applied to the same tempered distribution. The theorems for `Lᵖ`
follow by density of the Schwartz functions in `Lᵖ`, `p < ∞`.

* **`‖S f‖_p ≤ C ‖f‖_p`.** For a finite set `s` of indices, the truncated square function
  `(∑_{j ∈ s} ‖Δⱼ f‖²)^{1/2}` is the pointwise norm of the `ℓ²`-valued function `(Δⱼ f)_{j ∈ s}`
  (`MeasureTheory.Lp.lpPi`), which depends continuously on `f ∈ Lᵖ`. So the inequality for it
  passes from the Schwartz functions to all of `Lᵖ`, and the full square function is the
  increasing limit of the truncated ones.
* **`‖f‖_p ≤ C ‖S f‖_p`.** The square function is subadditive, by Minkowski's inequality in `ℓ²`,
  so `‖S g‖_p ≤ ‖S f‖_p + C ‖g - f‖_p` by the first inequality. For Schwartz functions `g`
  converging to `f` in `Lᵖ`, the inequality for `g` gives the one for `f` in the limit.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249,
  Springer, 2014, Theorem 6.1.2.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter IV,
  Section 1.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal SchwartzMap

namespace TemperedDistribution

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (φ : ContDiffBump (0 : E)) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The symbol `ψⱼ` is essentially bounded. -/
private theorem memLp_top_inhomogeneousLittlewoodPaley (j : ℕ) :
    MemLp (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) ∞ (volume : Measure E) :=
  ((φ.contDiff_inhomogeneousLittlewoodPaley j (n := 0)).continuous.memLp_top_of_hasCompactSupport
    (φ.hasCompactSupport_inhomogeneousLittlewoodPaley j) volume).ofReal

/-- **The `Lᵖ` and the `L²` Littlewood–Paley blocks agree.** If `f ∈ Lᵖ` and `f' ∈ L²` are
almost everywhere equal, then the block `Δⱼ f` in `Lᵖ` is almost everywhere equal to the `L²`
Fourier multiplier with symbol `ψⱼ` applied to `f'`. The symbol enters as any element of `L^∞`
almost everywhere equal to `ψⱼ`. -/
theorem littlewoodPaleyBlockLp_ae_eq_fourierMultiplierCLM (j : ℕ)
    {m : Lp ℂ ∞ (volume : Measure E)}
    (hm : m =ᵐ[volume] fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ))
    {f : Lp H p (volume : Measure E)} {f' : Lp H 2 (volume : Measure E)}
    (hf : f =ᵐ[volume] f') :
    littlewoodPaleyBlockLp H φ p j f =ᵐ[volume] Lp.fourierMultiplierCLM H m f' := by
  have hψ := memLp_top_inhomogeneousLittlewoodPaley φ j
  have hm' : m = hψ.toLp _ := Lp.ext (hm.trans hψ.coeFn_toLp.symm)
  -- `f` and `f'` are the same tempered distribution.
  have hff' : (f : 𝓢'(E, H)) = (f' : 𝓢'(E, H)) := by
    ext g
    simp only [Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hf.mono fun x hx ↦ by simp only [hx])
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _
    ((Lp.memLp _).locallyIntegrable one_le_two) fun g ↦ ?_
  rw [toTemperedDistribution_littlewoodPaleyBlockLp, hff', littlewoodPaleyBlock_apply,
    Lp.fourierMultiplierCLM_toTemperedDistribution_eq f'
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) hψ, ← hm',
    Lp.toTemperedDistribution_apply]

/-- On a Schwartz function, the blocks in `Lᵖ` agree almost everywhere, simultaneously for all `j`,
with the `L²` Fourier multipliers. -/
private theorem ae_littlewoodPaleyBlockLp_toLp_eq (g : 𝓢(E, H)) :
    ∀ᵐ x ∂(volume : Measure E), ∀ j, littlewoodPaleyBlockLp H φ p j (g.toLp p) x =
      Lp.fourierMultiplierCLM H ((memLp_top_inhomogeneousLittlewoodPaley φ j).toLp _)
        (g.toLp 2) x :=
  ae_all_iff.2 fun j ↦ littlewoodPaleyBlockLp_ae_eq_fourierMultiplierCLM φ j
    (memLp_top_inhomogeneousLittlewoodPaley φ j).coeFn_toLp
    ((g.coeFn_toLp p volume).trans (g.coeFn_toLp 2 volume).symm)

/-- The square function inequality for finitely many blocks of a Schwartz function. -/
private theorem exists_eLpNorm_sum_toLp_le (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (s : Finset ℕ) (g : 𝓢(E, H)),
      eLpNorm (fun x ↦ (∑ j ∈ s, ‖littlewoodPaleyBlockLp H φ p j (g.toLp p) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
        p volume ≤ C * eLpNorm g p volume := by
  obtain ⟨C, hC⟩ :=
    TauCeti.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le (F := H) φ hp hp_top
  refine ⟨C, fun s g ↦ ?_⟩
  have hM := hC (fun j ↦ (memLp_top_inhomogeneousLittlewoodPaley φ j).toLp _)
    (fun j ↦ (memLp_top_inhomogeneousLittlewoodPaley φ j).coeFn_toLp) (g.toLp 2)
  rw [eLpNorm_congr_ae (g.coeFn_toLp 2 volume)] at hM
  refine le_trans (eLpNorm_mono_eNorm_ae ((Finset.aemeasurable_fun_sum _ fun j _ ↦
    (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable ?_) hM
  filter_upwards [ae_littlewoodPaleyBlockLp_toLp_eq (p := p) φ g] with x hx
  simp only [eNorm_eq_self, hx]
  exact ENNReal.rpow_le_rpow (_root_.sum_le_tsum s) (by norm_num)

/-- **The Littlewood–Paley square function inequality on `Lᵖ`.** Let `E` be a finite-dimensional
real inner product space, let `φ` be a smooth bump function on `E`, let `1 < p < ∞`, and let `Δⱼ`
be the Littlewood–Paley blocks on `Lᵖ` with the pieces `ψ₀ = φ`,
`ψⱼ = φ (2^{-j} ·) - φ (2^{1-j} ·)` of the inhomogeneous partition as symbols. For every complex
Hilbert space `H` there is a constant `C` such that for every `f ∈ Lᵖ(E, H)`,

`‖(∑ⱼ ‖Δⱼ f‖²)^{1/2}‖_p ≤ C ‖f‖_p`. -/
theorem exists_eLpNorm_tsum_enorm_littlewoodPaleyBlockLp_sq_rpow_le (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp H p (volume : Measure E),
      eLpNorm (fun x ↦ (∑' j, ‖littlewoodPaleyBlockLp H φ p j f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
        C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_sum_toLp_le (H := H) φ hp hp_top
  refine ⟨C, fun f ↦ ?_⟩
  set B : ℕ → Lp H p (volume : Measure E) →L[ℂ] Lp H p (volume : Measure E) :=
    littlewoodPaleyBlockLp H φ p
  set G : ℕ → Lp H p (volume : Measure E) → E → ℝ≥0∞ :=
    fun n u x ↦ (∑ j ∈ Finset.range n, ‖B j u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hmeas : ∀ n u, AEMeasurable (G n u) volume := fun n u ↦
    (Finset.aemeasurable_fun_sum _ fun j _ ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
  -- The truncated square function is the pointwise norm of `(Δⱼ u)_{j < n}` in `ℓ²`.
  have hT : ∀ n u, eLpNorm (G n u) p volume = ‖Lp.lpPi 2 (Finset.range n) B u‖ₑ := fun n u ↦ by
    rw [Lp.eNorm_def, ← eLpNorm_eNorm _ (Lp.aestronglyMeasurable _)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_lpPi 2 (Finset.range n) B u] with x hx
    rw [hx, lp.enorm_sum_single]
  -- The truncated inequality extends from the Schwartz functions to `Lᵖ` by continuity.
  have hG : ∀ n, eLpNorm (G n f) p volume ≤ C * eLpNorm f p volume := fun n ↦ by
    rw [hT, ← Lp.eNorm_def]
    refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (F := H) hp_top) f
      (isClosed_le (continuous_eNorm.comp (Lp.lpPi 2 (Finset.range n) B).continuous)
        ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp continuous_eNorm)) fun g ↦ ?_
    rw [SchwartzMap.toLpCLM_apply, ← hT, Lp.eNorm_def, eLpNorm_congr_ae (g.coeFn_toLp p volume)]
    exact hC _ g
  -- The full square function is the increasing limit of the truncated ones.
  have hsup : ∀ x, (∑' j, ‖B j f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) = ⨆ n, G n f x := fun x ↦ by
    rw [← ENNReal.iSup_rpow_of_pos (by norm_num), ENNReal.tsum_eq_iSup_nat]
  have hmono : ∀ x, Monotone fun n ↦ G n f x := fun x a b hab ↦ ENNReal.rpow_le_rpow
    (Finset.sum_le_sum_of_subset (Finset.range_mono hab)) (by norm_num)
  simp_rw [hsup]
  rw [eLpNorm_iSup_eq_iSup_eLpNorm (fun n ↦ hmeas n f) (.of_forall hmono)]
  exact iSup_le hG

/-- **The Littlewood–Paley square function is subadditive.** Almost everywhere,
`S v ≤ S u + S (v - u)` for the square function `S = (∑ⱼ ‖Δⱼ ·‖²)^{1/2}`, by Minkowski's
inequality in `ℓ²`. -/
private theorem ae_tsum_enorm_sq_rpow_le_add (u v : Lp H p (volume : Measure E)) :
    ∀ᵐ x ∂(volume : Measure E),
      (∑' j, ‖littlewoodPaleyBlockLp H φ p j v x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ≤
        (∑' j, ‖littlewoodPaleyBlockLp H φ p j u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) +
          (∑' j, ‖littlewoodPaleyBlockLp H φ p j (v - u) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
  filter_upwards [ae_all_iff.2 fun j ↦ (map_sub (littlewoodPaleyBlockLp H φ p j) v u).symm ▸
    Lp.coeFn_sub (littlewoodPaleyBlockLp H φ p j v) (littlewoodPaleyBlockLp H φ p j u)]
    with x hx
  have h := ENNReal.Lp_add_le_tsum (fun j ↦ ‖littlewoodPaleyBlockLp H φ p j u x‖ₑ)
    (fun j ↦ ‖littlewoodPaleyBlockLp H φ p j (v - u) x‖ₑ) one_le_two
  simp only [ENNReal.rpow_two, one_div] at h
  refine le_trans ?_ h
  gcongr with j
  rw [hx j, Pi.sub_apply]
  exact (eNorm_add_le _ _).trans_eq' (by rw [add_sub_cancel])

/-- The reverse square function inequality holds up to an error controlled by the distance to a
Schwartz function: `‖f‖_p ≤ C ‖S f‖_p + K ‖f - g‖_p` for every `f ∈ Lᵖ` and every Schwartz
function `g`. -/
private theorem exists_eLpNorm_le_add_mul_eNorm_sub (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C K : ℝ≥0, ∀ (f : Lp H p (volume : Measure E)) (g : 𝓢(E, H)),
      eLpNorm f p volume ≤ C *
        eLpNorm (fun x ↦ (∑' j, ‖littlewoodPaleyBlockLp H φ p j f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
          volume + K * ‖f - g.toLp p volume‖ₑ := by
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_tsum_enorm_littlewoodPaleyBlockLp_sq_rpow_le (H := H) φ hp
    hp_top
  obtain ⟨C₂, hC₂⟩ :=
    TauCeti.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow (F := H) φ hp
      hp_top
  refine ⟨C₂, 1 + C₂ * C₁, fun f g ↦ ?_⟩
  set S : Lp H p (volume : Measure E) → E → ℝ≥0∞ :=
    fun u x ↦ (∑' j, ‖littlewoodPaleyBlockLp H φ p j u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hSmeas : ∀ u, AEStronglyMeasurable (S u) volume := fun u ↦
    ((AEMeasurable.tsum fun j ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
  set G := g.toLp p (volume : Measure E)
  -- The reverse inequality for `g`, from the one in `L²`.
  have hg : ‖G‖ₑ ≤ C₂ * eLpNorm (S G) p volume := by
    have h := hC₂ (fun j ↦ (memLp_top_inhomogeneousLittlewoodPaley φ j).toLp _)
      (fun j ↦ (memLp_top_inhomogeneousLittlewoodPaley φ j).coeFn_toLp) (g.toLp 2)
    rw [eLpNorm_congr_ae ((g.coeFn_toLp 2 volume).trans (g.coeFn_toLp p volume).symm),
      ← Lp.eNorm_def] at h
    refine h.trans_eq ?_
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_littlewoodPaleyBlockLp_toLp_eq (p := p) φ g] with x hx
    simp only [S, G, hx]
  -- By subadditivity and the square function inequality, `‖S G‖_p ≤ ‖S f‖_p + C₁ ‖f - G‖_p`.
  have hS : eLpNorm (S G) p volume ≤ eLpNorm (S f) p volume + C₁ * ‖f - G‖ₑ := by
    have h₁ : eLpNorm (S G) p volume ≤ eLpNorm (S f + S (G - f)) p volume :=
      eLpNorm_mono_eNorm_ae (hSmeas G) ((ae_tsum_enorm_sq_rpow_le_add φ f G).mono
        fun x hx ↦ by simpa only [S, eNorm_eq_self, Pi.add_apply] using hx)
    have h₂ := hC₁ (G - f)
    rw [← Lp.eNorm_def, eNorm_sub_rev] at h₂
    refine h₁.trans ((eLpNorm_add_le (Fact.out : 1 ≤ p)).trans ?_)
    gcongr
  calc eLpNorm f p volume = ‖(f - G) + G‖ₑ := by rw [sub_add_cancel, Lp.eNorm_def]
    _ ≤ ‖f - G‖ₑ + ‖G‖ₑ := eNorm_add_le _ _
    _ ≤ ‖f - G‖ₑ + C₂ * (eLpNorm (S f) p volume + C₁ * ‖f - G‖ₑ) := by grw [hg, hS]
    _ = C₂ * eLpNorm (S f) p volume + ↑(1 + C₂ * C₁) * ‖f - G‖ₑ := by push_cast; ring

/-- **The reverse Littlewood–Paley square function inequality on `Lᵖ`.** Let `E` be a
finite-dimensional real inner product space, let `φ` be a smooth bump function on `E`, let
`1 < p < ∞`, and let `Δⱼ` be the Littlewood–Paley blocks on `Lᵖ` with the pieces `ψ₀ = φ`,
`ψⱼ = φ (2^{-j} ·) - φ (2^{1-j} ·)` of the inhomogeneous partition as symbols. For every complex
Hilbert space `H` there is a constant `C` such that for every `f ∈ Lᵖ(E, H)`,

`‖f‖_p ≤ C ‖(∑ⱼ ‖Δⱼ f‖²)^{1/2}‖_p`. -/
theorem exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_littlewoodPaleyBlockLp_sq_rpow (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp H p (volume : Measure E),
      eLpNorm f p volume ≤ C *
        eLpNorm (fun x ↦ (∑' j, ‖littlewoodPaleyBlockLp H φ p j f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
          volume := by
  obtain ⟨C, K, hCK⟩ := exists_eLpNorm_le_add_mul_eNorm_sub (H := H) φ hp hp_top
  refine ⟨C, fun f ↦ ?_⟩
  -- Let Schwartz functions `gₙ` tend to `f` in `Lᵖ`; the error term `K ‖f - gₙ‖_p` vanishes.
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ H p (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM hp_top
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (hd.closure_range ▸ Set.mem_univ f)
  have hc : Continuous fun G : Lp H p (volume : Measure E) ↦ ‖f - G‖ₑ :=
    continuous_eNorm.comp (continuous_const.sub continuous_id)
  have hsub : Tendsto (fun n ↦ ‖f - u n‖ₑ) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hc.tendsto f).comp hlim
  have hT := (tendsto_const_nhds (x := (C : ℝ≥0∞) *
    eLpNorm (fun x ↦ (∑' j, ‖littlewoodPaleyBlockLp H φ p j f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume)).add
      (ENNReal.Tendsto.const_mul (a := K) hsub (Or.inr ENNReal.coe_ne_top))
  rw [mul_zero, add_zero] at hT
  refine ge_of_tendsto' hT fun n ↦ ?_
  obtain ⟨g, hg⟩ := hu n
  rw [← hg, SchwartzMap.toLpCLM_apply]
  exact hCK f g

end TemperedDistribution
