/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
public import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.SequenceValued
import TauCeti.MeasureTheory.Function.Lp.SquareFunction

/-!
# The Littlewood–Paley square function theorem on `Lᵖ`

Let `ψ₀, ψ₁, ψ₂, …` be a smooth inhomogeneous dyadic partition (`TauCeti.IsDyadicPartition`) of a
finite-dimensional real inner product space `E`, and let `Δⱼ` be its frequency blocks, the Fourier
multipliers with symbols `ψⱼ` on tempered distributions. On `Lᵖ`, `1 ≤ p ≤ ∞`, they are the bounded
operators `TauCeti.IsDyadicFamily.blockLp`. This file proves the Littlewood–Paley theorem for every
function in `Lᵖ`: for a complex Hilbert space `H` and `1 < p < ∞` there is a constant `C`, depending
on `ψ`, `p` and `H`, such that the square function `S f = (∑ⱼ ‖Δⱼ f‖²)^{1/2}` satisfies

`‖S f‖_p ≤ C ‖f‖_p` and `‖f‖_p ≤ C ‖S f‖_p`

for every `f ∈ Lᵖ(E, H)`
(`TauCeti.IsDyadicFamily.exists_eLpNorm_tsum_enorm_blockLp_sq_rpow_le` and
`TauCeti.IsDyadicPartition.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_blockLp_sq_rpow`).
So `‖f‖_p` and `‖S f‖_p` are equivalent norms on `Lᵖ`. The first inequality does not use that the
pieces sum to `1`, and holds for every smooth dyadic family. The square functions of two dyadic
partitions therefore have equivalent `Lᵖ` norms
(`TauCeti.IsDyadicPartition.exists_eLpNorm_tsum_enorm_blockLp_sq_rpow_le_mul`).

These statements apply to the partition `χ, χ (2⁻¹ ·) - χ, χ (2⁻² ·) - χ (2⁻¹ ·), …` of any smooth
compactly supported `χ` equal to `1` near the origin (`TauCeti.isDyadicPartition_telescope`). When
`χ = φ` is a bump function, the blocks are `TemperedDistribution.littlewoodPaleyBlockLp`, and the
two inequalities are
`TemperedDistribution.exists_eLpNorm_tsum_enorm_littlewoodPaleyBlockLp_sq_rpow_le` and
`TemperedDistribution.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_littlewoodPaleyBlockLp_sq_rpow`.

The two inequalities are known for `f ∈ L²` with the blocks taken as `L²` Fourier multipliers
(`TauCeti.IsDyadicFamily.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le` and
`TauCeti.IsDyadicPartition.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow`).
On a function in `Lᵖ ∩ L²` the two kinds of blocks agree almost everywhere
(`TauCeti.IsDyadicFamily.blockLp_ae_eq_fourierMultiplierCLM`): both are the Fourier multiplier with
symbol `ψⱼ` applied to the same tempered distribution. The theorems for `Lᵖ` follow by density of
the Schwartz functions in `Lᵖ`, `p < ∞`.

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

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {ψ : ℕ → E → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem ne_zero_of_fact_one_le (q : ℝ≥0∞) [Fact (1 ≤ q)] : q ≠ 0 :=
  (zero_lt_one.trans_le Fact.out).ne'

/-- On a Schwartz function, the blocks in `Lᵖ` agree almost everywhere, simultaneously for all `j`,
with the `L²` Fourier multipliers. -/
private theorem IsDyadicFamily.ae_blockLp_toLp_eq (hψ : IsDyadicFamily ψ) (g : 𝓢(E, H)) :
    ∀ᵐ x ∂(volume : Measure E), ∀ j, hψ.blockLp H p j (g.toLp p) x =
      Lp.fourierMultiplierCLM H ((hψ.memLp_top_ofReal j volume).toLp _) (g.toLp 2) x :=
  ae_all_iff.2 fun j ↦ hψ.blockLp_ae_eq_fourierMultiplierCLM j
    (hψ.memLp_top_ofReal j volume).coeFn_toLp
    ((g.coeFn_toLp (ne_zero_of_fact_one_le p) volume).trans
      (g.coeFn_toLp two_ne_zero volume).symm)

/-- The square function inequality for finitely many blocks of a Schwartz function. -/
private theorem IsDyadicFamily.exists_eLpNorm_sum_toLp_le (hψ : IsDyadicFamily ψ) (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (s : Finset ℕ) (g : 𝓢(E, H)),
      eLpNorm (fun x ↦ (∑ j ∈ s, ‖hψ.blockLp H p j (g.toLp p) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
        p volume ≤ C * eLpNorm g p volume := by
  obtain ⟨C, hC⟩ :=
    hψ.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le (F := H) hp hp_top
  refine ⟨C, fun s g ↦ ?_⟩
  have hM := hC (fun j ↦ (hψ.memLp_top_ofReal j volume).toLp _)
    (fun j ↦ (hψ.memLp_top_ofReal j volume).coeFn_toLp) (g.toLp 2)
  rw [eLpNorm_congr_ae (g.coeFn_toLp two_ne_zero volume)] at hM
  refine le_trans (eLpNorm_mono_eNorm_ae ((Finset.aemeasurable_fun_sum _ fun j _ ↦
    (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable ?_) hM
  filter_upwards [hψ.ae_blockLp_toLp_eq (p := p) g] with x hx
  simp only [eNorm_eq_self, hx]
  exact ENNReal.rpow_le_rpow (_root_.sum_le_tsum s) (by norm_num)

/-- **The square function inequality on `Lᵖ` for a smooth dyadic family.** Let `E` be a
finite-dimensional real inner product space, let `ψ₀, ψ₁, …` be a smooth dyadic family on `E`, whose
pieces need not sum to `1`, let `1 < p < ∞`, and let `Δⱼ` be the Fourier multipliers with symbols
`ψⱼ` on `Lᵖ`. For every complex Hilbert space `H` there is a constant `C` such that for every
`f ∈ Lᵖ(E, H)`,

`‖(∑ⱼ ‖Δⱼ f‖²)^{1/2}‖_p ≤ C ‖f‖_p`. -/
theorem IsDyadicFamily.exists_eLpNorm_tsum_enorm_blockLp_sq_rpow_le (hψ : IsDyadicFamily ψ)
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp H p (volume : Measure E),
      eLpNorm (fun x ↦ (∑' j, ‖hψ.blockLp H p j f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
        C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := hψ.exists_eLpNorm_sum_toLp_le (H := H) hp hp_top
  refine ⟨C, fun f ↦ ?_⟩
  set B : ℕ → Lp H p (volume : Measure E) →L[ℂ] Lp H p (volume : Measure E) :=
    hψ.blockLp H p
  set G : ℕ → Lp H p (volume : Measure E) → E → ℝ≥0∞ :=
    fun n u x ↦ (∑ j ∈ Finset.range n, ‖B j u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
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
    rw [SchwartzMap.toLpCLM_apply, ← hT, Lp.eNorm_def,
      eLpNorm_congr_ae (g.coeFn_toLp (ne_zero_of_fact_one_le p) volume)]
    exact hC _ g
  -- The full square function is the increasing limit of the truncated ones.
  rw [eLpNorm_tsum_enorm_sq_rpow_eq_iSup fun j ↦ Lp.aestronglyMeasurable _]
  exact iSup_le hG

/-- **The Littlewood–Paley square function is subadditive.** Almost everywhere,
`S v ≤ S u + S (v - u)` for the square function `S = (∑ⱼ ‖Δⱼ ·‖²)^{1/2}`, by Minkowski's
inequality in `ℓ²`. -/
private theorem IsDyadicFamily.ae_tsum_enorm_sq_rpow_le_add (hψ : IsDyadicFamily ψ)
    (u v : Lp H p (volume : Measure E)) :
    ∀ᵐ x ∂(volume : Measure E),
      (∑' j, ‖hψ.blockLp H p j v x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ≤
        (∑' j, ‖hψ.blockLp H p j u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) +
          (∑' j, ‖hψ.blockLp H p j (v - u) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
  filter_upwards [ae_all_iff.2 fun j ↦ Lp.coeFn_map_sub (hψ.blockLp H p j) v u] with x hx
  have h := ENNReal.Lp_add_le_tsum (fun j ↦ ‖hψ.blockLp H p j u x‖ₑ)
    (fun j ↦ ‖hψ.blockLp H p j (v - u) x‖ₑ) one_le_two
  simp only [ENNReal.rpow_two, one_div] at h
  refine le_trans ?_ h
  gcongr with j
  rw [hx j, Pi.sub_apply]
  exact (eNorm_add_le _ _).trans_eq' (by rw [add_sub_cancel])

/-- The reverse square function inequality holds up to an error controlled by the distance to a
Schwartz function: `‖f‖_p ≤ C ‖S f‖_p + K ‖f - g‖_p` for every `f ∈ Lᵖ` and every Schwartz
function `g`. -/
private theorem IsDyadicPartition.exists_eLpNorm_le_add_mul_eNorm_sub (hψ : IsDyadicPartition ψ)
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C K : ℝ≥0, ∀ (f : Lp H p (volume : Measure E)) (g : 𝓢(E, H)),
      eLpNorm f p volume ≤ C *
        eLpNorm (fun x ↦ (∑' j, ‖hψ.blockLp H p j f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
          volume + K * ‖f - g.toLp p volume‖ₑ := by
  obtain ⟨C₁, hC₁⟩ := hψ.exists_eLpNorm_tsum_enorm_blockLp_sq_rpow_le (H := H) hp hp_top
  obtain ⟨C₂, hC₂⟩ :=
    hψ.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow (F := H) hp hp_top
  refine ⟨C₂, 1 + C₂ * C₁, fun f g ↦ ?_⟩
  set S : Lp H p (volume : Measure E) → E → ℝ≥0∞ :=
    fun u x ↦ (∑' j, ‖hψ.blockLp H p j u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hSmeas : ∀ u, AEStronglyMeasurable (S u) volume := fun u ↦
    ((AEMeasurable.tsum fun j ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
  set G := g.toLp p (volume : Measure E)
  -- The reverse inequality for `g`, from the one in `L²`.
  have hg : ‖G‖ₑ ≤ C₂ * eLpNorm (S G) p volume := by
    have h := hC₂ (fun j ↦ (hψ.memLp_top_ofReal j volume).toLp _)
      (fun j ↦ (hψ.memLp_top_ofReal j volume).coeFn_toLp) (g.toLp 2)
    rw [eLpNorm_congr_ae ((g.coeFn_toLp two_ne_zero volume).trans
        (g.coeFn_toLp (ne_zero_of_fact_one_le p) volume).symm),
      ← Lp.eNorm_def] at h
    refine h.trans_eq ?_
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [hψ.ae_blockLp_toLp_eq (p := p) g] with x hx
    simp only [S, G, hx]
  -- By subadditivity and the square function inequality, `‖S G‖_p ≤ ‖S f‖_p + C₁ ‖f - G‖_p`.
  have hS : eLpNorm (S G) p volume ≤ eLpNorm (S f) p volume + C₁ * ‖f - G‖ₑ := by
    have h₁ : eLpNorm (S G) p volume ≤ eLpNorm (S f + S (G - f)) p volume :=
      eLpNorm_mono_eNorm_ae (hSmeas G) ((hψ.ae_tsum_enorm_sq_rpow_le_add f G).mono
        fun x hx ↦ by simpa only [S, eNorm_eq_self, Pi.add_apply] using hx)
    have h₂ := hC₁ (G - f)
    rw [← Lp.eNorm_def, eNorm_sub_rev] at h₂
    refine h₁.trans ((eLpNorm_add_le (Fact.out : 1 ≤ p)).trans ?_)
    gcongr
  calc eLpNorm f p volume = ‖(f - G) + G‖ₑ := by rw [sub_add_cancel, Lp.eNorm_def]
    _ ≤ ‖f - G‖ₑ + ‖G‖ₑ := eNorm_add_le _ _
    _ ≤ ‖f - G‖ₑ + C₂ * (eLpNorm (S f) p volume + C₁ * ‖f - G‖ₑ) := by grw [hg, hS]
    _ = C₂ * eLpNorm (S f) p volume + ↑(1 + C₂ * C₁) * ‖f - G‖ₑ := by push_cast; ring

/-- **The reverse square function inequality on `Lᵖ` for a smooth dyadic partition.** Let `E` be a
finite-dimensional real inner product space, let `ψ₀, ψ₁, …` be a smooth inhomogeneous dyadic
partition on `E`, let `1 < p < ∞`, and let `Δⱼ` be the Fourier multipliers with symbols `ψⱼ` on
`Lᵖ`. For every complex Hilbert space `H` there is a constant `C` such that for every
`f ∈ Lᵖ(E, H)`,

`‖f‖_p ≤ C ‖(∑ⱼ ‖Δⱼ f‖²)^{1/2}‖_p`. -/
theorem IsDyadicPartition.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_blockLp_sq_rpow
    (hψ : IsDyadicPartition ψ) (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp H p (volume : Measure E),
      eLpNorm f p volume ≤ C *
        eLpNorm (fun x ↦ (∑' j, ‖hψ.blockLp H p j f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
          volume := by
  obtain ⟨C, K, hCK⟩ := hψ.exists_eLpNorm_le_add_mul_eNorm_sub (H := H) hp hp_top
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
    eLpNorm (fun x ↦ (∑' j, ‖hψ.blockLp H p j f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume)).add
      (ENNReal.Tendsto.const_mul (a := K) hsub (Or.inr ENNReal.coe_ne_top))
  rw [mul_zero, add_zero] at hT
  refine ge_of_tendsto' hT fun n ↦ ?_
  obtain ⟨g, hg⟩ := hu n
  rw [← hg, SchwartzMap.toLpCLM_apply]
  exact hCK f g

/-- **The `Lᵖ` norm of the square function does not depend on the dyadic partition.** For
`1 < p < ∞`, a smooth dyadic partition `ψ` and a smooth dyadic family `ψ'`, such as another
partition, there is a constant `C` such that for every `f ∈ Lᵖ(E, H)`,

`‖(∑ⱼ ‖ψ'ⱼ(D) f‖²)^{1/2}‖_p ≤ C ‖(∑ⱼ ‖ψⱼ(D) f‖²)^{1/2}‖_p`.

For two partitions the two sides are therefore equivalent. -/
theorem IsDyadicPartition.exists_eLpNorm_tsum_enorm_blockLp_sq_rpow_le_mul {ψ' : ℕ → E → ℝ}
    (hψ : IsDyadicPartition ψ) (hψ' : IsDyadicFamily ψ') (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp H p (volume : Measure E),
      eLpNorm (fun x ↦ (∑' j, ‖hψ'.blockLp H p j f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
        C * eLpNorm (fun x ↦ (∑' j, ‖hψ.blockLp H p j f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  obtain ⟨C₁, hC₁⟩ := hψ'.exists_eLpNorm_tsum_enorm_blockLp_sq_rpow_le (H := H) hp hp_top
  obtain ⟨C₂, hC₂⟩ :=
    hψ.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_blockLp_sq_rpow (H := H) hp hp_top
  refine ⟨C₁ * C₂, fun f ↦ (hC₁ f).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  exact hC₂ f

end TauCeti

namespace TemperedDistribution

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (φ : ContDiffBump (0 : E)) {p : ℝ≥0∞} [Fact (1 ≤ p)]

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
  simpa only [blockLp_inhomogeneousLittlewoodPaley] using
    φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily
      |>.exists_eLpNorm_tsum_enorm_blockLp_sq_rpow_le (H := H) hp hp_top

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
  simpa only [blockLp_inhomogeneousLittlewoodPaley] using
    φ.isDyadicPartition_inhomogeneousLittlewoodPaley
      |>.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_blockLp_sq_rpow (H := H) hp hp_top

end TemperedDistribution
