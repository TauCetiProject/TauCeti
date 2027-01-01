/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley.HomogeneousDyadicPartition
public import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Operator.CodRestrict
import TauCeti.MeasureTheory.Function.Lp.SquareFunction

/-!
# The Littlewood–Paley square function theorem on `Lᵖ`

Let `E` be a finite-dimensional real inner product space, `H` a complex Hilbert space and
`1 < p < ∞`. This file proves the Littlewood–Paley theorem for every function in `Lᵖ(E, H)`, for
two kinds of smooth dyadic partitions of the frequency space.

* **The inhomogeneous partition** `ψ₀ = φ, ψ₁, ψ₂, …` of a smooth bump function `φ`. The
  Littlewood–Paley blocks `Δⱼ`, the Fourier multipliers with symbols `ψⱼ` on tempered
  distributions, are the bounded operators `TemperedDistribution.littlewoodPaleyBlockLp` on `Lᵖ`,
  `1 ≤ p ≤ ∞`. There is a constant `C`, depending on `φ`, `p` and `H`, such that the square function
  `S f = (∑ⱼ ‖Δⱼ f‖²)^{1/2}` satisfies `‖S f‖_p ≤ C ‖f‖_p` and `‖f‖_p ≤ C ‖S f‖_p` for every
  `f ∈ Lᵖ(E, H)`
  (`TemperedDistribution.exists_eLpNorm_tsum_enorm_littlewoodPaleyBlockLp_sq_rpow_le` and
  `TemperedDistribution.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_littlewoodPaleyBlockLp_sq_rpow`).
* **Any smooth homogeneous dyadic partition** `ψⱼ`, `j ∈ ℤ`
  (`TauCeti.IsHomogeneousDyadicPartition`), such as the dilates of `χ (2⁻¹ ·) - χ` for a smooth
  cutoff function `χ` (`TauCeti.isHomogeneousDyadicPartition_telescope`). The blocks `ψⱼ(D) f` of
  `f ∈ Lᵖ` are `Lᵖ` functions, and the same two inequalities hold for
  `S f = (∑_{j ∈ ℤ} ‖ψⱼ(D) f‖²)^{1/2}`, the second one on a nontrivial `E`
  (`TauCeti.IsHomogeneousDyadicFamily.exists_eLpNorm_tsum_enorm_sq_rpow_le`, where the pieces need
  not sum to `1`, and
  `TauCeti.IsHomogeneousDyadicPartition.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow`). So the
  square functions of two partitions have comparable norms
  (`TauCeti.IsHomogeneousDyadicPartition.exists_eLpNorm_tsum_enorm_sq_rpow_le_mul`).

So `‖f‖_p` and `‖S f‖_p` are equivalent norms on `Lᵖ`.

The inequalities are known for `f ∈ L²` with the blocks taken as `L²` Fourier multipliers
(`TauCeti.Analysis.Fourier.LittlewoodPaley`). On a function in `Lᵖ ∩ L²` the two kinds of blocks
agree almost everywhere: both are the Fourier multiplier with symbol `ψⱼ` applied to the same
tempered distribution. The theorems for `Lᵖ` follow by density of the Schwartz functions in `Lᵖ`,
`p < ∞`, since both inequalities extend from a dense subset
(`TauCeti.eLpNorm_tsum_enorm_sq_rpow_le_of_dense` and
`TauCeti.enorm_le_mul_eLpNorm_tsum_enorm_sq_rpow_of_dense`).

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

/-! ### From `L²` to `Lᵖ` -/

private theorem ne_zero_of_fact_one_le (q : ℝ≥0∞) [Fact (1 ≤ q)] : q ≠ 0 :=
  (zero_lt_one.trans_le Fact.out).ne'

section Transfer

variable {ι : Type*} [Countable ι] {m : ι → Lp ℂ ∞ (volume : Measure E)}
  {B : ι → Lp H p (volume : Measure E) →L[ℂ] Lp H p (volume : Measure E)}

omit [InnerProductSpace ℂ H] [CompleteSpace H] [Fact (1 ≤ p)] in
/-- The square functions of two families of functions that agree almost everywhere have the same
`Lᵖ` norm. -/
private theorem eLpNorm_tsum_enorm_sq_rpow_congr {u : ι → E → H} {v : ι → E → H}
    (h : ∀ i, u i =ᵐ[volume] v i) :
    eLpNorm (fun x ↦ (∑' i, ‖u i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume =
      eLpNorm (fun x ↦ (∑' i, ‖v i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume :=
  eLpNorm_congr_ae <| (ae_all_iff.2 h).mono fun x hx ↦ by simp only [hx]

/-- A square function inequality for `L²` Fourier multipliers holds for the operators `Bᵢ` on `Lᵖ`
which agree with them on Schwartz functions. -/
private theorem eLpNorm_tsum_enorm_sq_rpow_le_of_ae_eq (hp_top : p ≠ ∞)
    (hB : ∀ i (g : 𝓢(E, H)), B i (g.toLp p) =ᵐ[volume] Lp.fourierMultiplierCLM H (m i) (g.toLp 2))
    {C : ℝ≥0} (hC : ∀ f : Lp H 2 (volume : Measure E), eLpNorm
      (fun x ↦ (∑' i, ‖Lp.fourierMultiplierCLM H (m i) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
        C * eLpNorm f p volume) (f : Lp H p (volume : Measure E)) :
    eLpNorm (fun x ↦ (∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤ C * eLpNorm f p volume := by
  rw [← Lp.eNorm_def]
  refine TauCeti.eLpNorm_tsum_enorm_sq_rpow_le_of_dense
    (SchwartzMap.denseRange_toLpCLM (F := H) hp_top) ?_ f
  rintro _ ⟨g, rfl⟩
  rw [SchwartzMap.toLpCLM_apply, eLpNorm_tsum_enorm_sq_rpow_congr (hB · g), Lp.eNorm_def,
    eLpNorm_congr_ae ((g.coeFn_toLp (ne_zero_of_fact_one_le p) volume).trans
      (g.coeFn_toLp two_ne_zero volume).symm)]
  exact hC _

/-- A reverse square function inequality for `L²` Fourier multipliers holds for the operators `Bᵢ`
on `Lᵖ` which agree with them on Schwartz functions, if the square function of the `Bᵢ` is bounded
on `Lᵖ`. -/
private theorem eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow_of_ae_eq (hp_top : p ≠ ∞)
    (hB : ∀ i (g : 𝓢(E, H)), B i (g.toLp p) =ᵐ[volume] Lp.fourierMultiplierCLM H (m i) (g.toLp 2))
    {C K : ℝ≥0} (hC : ∀ f : Lp H p (volume : Measure E),
      eLpNorm (fun x ↦ (∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤ C * eLpNorm f p volume)
    (hK : ∀ f : Lp H 2 (volume : Measure E), eLpNorm f p volume ≤ K * eLpNorm
      (fun x ↦ (∑' i, ‖Lp.fourierMultiplierCLM H (m i) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume)
    (f : Lp H p (volume : Measure E)) :
    eLpNorm f p volume ≤
      K * eLpNorm (fun x ↦ (∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  simp only [← Lp.eNorm_def] at hC
  rw [← Lp.eNorm_def]
  refine TauCeti.enorm_le_mul_eLpNorm_tsum_enorm_sq_rpow_of_dense
    (SchwartzMap.denseRange_toLpCLM (F := H) hp_top) hC ?_ f
  rintro _ ⟨g, rfl⟩
  rw [SchwartzMap.toLpCLM_apply, eLpNorm_tsum_enorm_sq_rpow_congr (hB · g), Lp.eNorm_def,
    eLpNorm_congr_ae ((g.coeFn_toLp (ne_zero_of_fact_one_le p) volume).trans
      (g.coeFn_toLp two_ne_zero volume).symm)]
  exact hK _

end Transfer

/-! ### The inhomogeneous blocks -/

/-- On a Schwartz function, the blocks in `Lᵖ` agree almost everywhere with the `L²` Fourier
multipliers. -/
private theorem littlewoodPaleyBlockLp_toLp_ae_eq (j : ℕ) (g : 𝓢(E, H)) :
    littlewoodPaleyBlockLp H φ p j (g.toLp p) =ᵐ[volume] Lp.fourierMultiplierCLM H
      ((φ.memLp_top_ofReal_inhomogeneousLittlewoodPaley j volume).toLp _) (g.toLp 2) :=
  littlewoodPaleyBlockLp_ae_eq_fourierMultiplierCLM φ j
    (φ.memLp_top_ofReal_inhomogeneousLittlewoodPaley j volume).coeFn_toLp
    ((g.coeFn_toLp (ne_zero_of_fact_one_le p) volume).trans
      (g.coeFn_toLp two_ne_zero volume).symm)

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
  obtain ⟨C, hC⟩ :=
    TauCeti.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le (F := H) φ hp hp_top
  exact ⟨C, eLpNorm_tsum_enorm_sq_rpow_le_of_ae_eq hp_top (littlewoodPaleyBlockLp_toLp_ae_eq φ)
    (hC _ fun _ ↦ MemLp.coeFn_toLp _)⟩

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
  obtain ⟨C, hC⟩ := exists_eLpNorm_tsum_enorm_littlewoodPaleyBlockLp_sq_rpow_le (H := H) φ hp
    hp_top
  obtain ⟨K, hK⟩ :=
    TauCeti.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow (F := H) φ hp
      hp_top
  exact ⟨K, eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow_of_ae_eq hp_top
    (littlewoodPaleyBlockLp_toLp_ae_eq φ) hC (hK _ fun _ ↦ MemLp.coeFn_toLp _)⟩

end TemperedDistribution

/-! ### The blocks of a homogeneous dyadic partition -/

namespace TauCeti

open TemperedDistribution

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {p : ℝ≥0∞} [Fact (1 ≤ p)] {ψ ψ' : ℤ → E → ℝ}

variable (H p) in
/-- The blocks of a homogeneous dyadic family are bounded operators on `Lᵖ`, which agree with the
`L²` Fourier multipliers on Schwartz functions. -/
private theorem IsHomogeneousDyadicFamily.exists_clm_eq (hψ : IsHomogeneousDyadicFamily ψ) :
    ∃ B : ℤ → Lp H p (volume : Measure E) →L[ℂ] Lp H p (volume : Measure E),
      (∀ j (f g : Lp H p (volume : Measure E)),
        fourierMultiplierCLM H (fun ξ ↦ (ψ j ξ : ℂ)) (f : 𝓢'(E, H)) = g → B j f = g) ∧
      ∀ j (g : 𝓢(E, H)), B j (g.toLp p) =ᵐ[volume]
        Lp.fourierMultiplierCLM H ((hψ.memLp_top_ofReal j volume).toLp _) (g.toLp 2) := by
  obtain ⟨C, hC⟩ := hψ.exists_fourierMultiplierCLM_eq_and_norm_le (F := H)
  let i : Lp H p (volume : Measure E) →ₗ[ℂ] 𝓢'(E, H) :=
    (Lp.toTemperedDistributionCLM H volume p).toLinearMap
  let M (j : ℤ) : Lp H p (volume : Measure E) →ₗ[ℂ] 𝓢'(E, H) :=
    (fourierMultiplierCLM H fun ξ ↦ (ψ j ξ : ℂ)).toLinearMap ∘ₗ i
  have hM (j : ℤ) : ∃ C : ℝ, ∀ f, ∃ g, i g = M j f ∧ ‖g‖ ≤ C * ‖f‖ :=
    ⟨C, fun f ↦ (hC j f).imp fun _ hg ↦ ⟨hg.1.symm, hg.2⟩⟩
  let B (j : ℤ) := (M j).mkContinuousCodRestrictOfInjective i Lp.toTemperedDistribution_injective
    (hM j)
  have hB (j : ℤ) (f : Lp H p (volume : Measure E)) :
      (B j f : 𝓢'(E, H)) = fourierMultiplierCLM H (fun ξ ↦ (ψ j ξ : ℂ)) (f : 𝓢'(E, H)) :=
    (M j).mkContinuousCodRestrictOfInjective_comp_apply i Lp.toTemperedDistribution_injective
      (hM j) f
  refine ⟨B, fun j f g h ↦ Lp.toTemperedDistribution_injective ((hB j f).trans h), fun j g ↦ ?_⟩
  refine Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 ?_
  rw [hB, Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2
      ((g.coeFn_toLp (zero_lt_one.trans_le Fact.out).ne' volume).trans
        (g.coeFn_toLp two_ne_zero volume).symm),
    Lp.fourierMultiplierCLM_toTemperedDistribution_eq _ (hψ.hasTemperateGrowth_ofReal j)
      (hψ.memLp_top_ofReal j volume)]

/-- **The homogeneous Littlewood–Paley square function inequality on `Lᵖ`.** Let `E` be a
finite-dimensional real inner product space, let `ψⱼ`, `j ∈ ℤ`, be a smooth homogeneous dyadic
family on `E`, and let `1 < p < ∞`. For every complex Hilbert space `H` there is a constant `C` such
that for every `f ∈ Lᵖ(E, H)`, whose blocks `ψⱼ(D) f` are the `Lᵖ` functions `gⱼ`,

`‖(∑_{j ∈ ℤ} ‖gⱼ‖²)^{1/2}‖_p ≤ C ‖f‖_p`.

The blocks of `f` are `Lᵖ` functions by
`TauCeti.IsHomogeneousDyadicFamily.exists_fourierMultiplierCLM_eq_and_norm_le`. The pieces need not
sum to `1`. -/
theorem IsHomogeneousDyadicFamily.exists_eLpNorm_tsum_enorm_sq_rpow_le
    (hψ : IsHomogeneousDyadicFamily ψ) (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (f : Lp H p (volume : Measure E)) (g : ℤ → Lp H p (volume : Measure E)),
      (∀ j, fourierMultiplierCLM H (fun ξ ↦ (ψ j ξ : ℂ)) (f : 𝓢'(E, H)) = g j) →
      eLpNorm (fun x ↦ (∑' j, ‖g j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤ C * eLpNorm f p volume := by
  obtain ⟨B, hBg, hB⟩ := hψ.exists_clm_eq H p
  obtain ⟨C, hC⟩ := hψ.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le (F := H) hp hp_top
  refine ⟨C, fun f g hg ↦ ?_⟩
  simp only [← hBg _ f _ (hg _)]
  exact eLpNorm_tsum_enorm_sq_rpow_le_of_ae_eq hp_top hB (hC _ fun _ ↦ MemLp.coeFn_toLp _) f

/-- **The reverse homogeneous Littlewood–Paley square function inequality on `Lᵖ`.** Let `E` be a
real inner product space of finite dimension `n ≥ 1`, let `ψⱼ`, `j ∈ ℤ`, be a smooth homogeneous
dyadic partition of `E`, and let `1 < p < ∞`. For every complex Hilbert space `H` there is a
constant `C` such that for every `f ∈ Lᵖ(E, H)`, whose blocks `ψⱼ(D) f` are the `Lᵖ` functions `gⱼ`,

`‖f‖_p ≤ C ‖(∑_{j ∈ ℤ} ‖gⱼ‖²)^{1/2}‖_p`.

In particular a function in `Lᵖ` with vanishing blocks is zero. This fails for a general tempered
distribution, since the homogeneous blocks annihilate the polynomials. -/
theorem IsHomogeneousDyadicPartition.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow
    [Nontrivial E] (hψ : IsHomogeneousDyadicPartition ψ) (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (f : Lp H p (volume : Measure E)) (g : ℤ → Lp H p (volume : Measure E)),
      (∀ j, fourierMultiplierCLM H (fun ξ ↦ (ψ j ξ : ℂ)) (f : 𝓢'(E, H)) = g j) →
      eLpNorm f p volume ≤ C * eLpNorm (fun x ↦ (∑' j, ‖g j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  obtain ⟨B, hBg, hB⟩ := hψ.exists_clm_eq H p
  obtain ⟨C, hC⟩ := hψ.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le (F := H) hp hp_top
  obtain ⟨K, hK⟩ :=
    hψ.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow (F := H) hp hp_top
  refine ⟨K, fun f g hg ↦ ?_⟩
  simp only [← hBg _ f _ (hg _)]
  exact eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow_of_ae_eq hp_top hB
    (eLpNorm_tsum_enorm_sq_rpow_le_of_ae_eq hp_top hB (hC _ fun _ ↦ MemLp.coeFn_toLp _))
    (hK _ fun _ ↦ MemLp.coeFn_toLp _) f

/-- **The homogeneous square functions of two partitions are comparable.** Let `ψⱼ` be a smooth
homogeneous dyadic partition of a nontrivial `E` and `ψ'ⱼ` a smooth homogeneous dyadic family, such
as another partition, and let `1 < p < ∞`. There is a constant `C` such that for every
`f ∈ Lᵖ(E, H)`, whose blocks `ψⱼ(D) f` and `ψ'ⱼ(D) f` are the `Lᵖ` functions `gⱼ` and `g'ⱼ`,

`‖(∑_{j ∈ ℤ} ‖g'ⱼ‖²)^{1/2}‖_p ≤ C ‖(∑_{j ∈ ℤ} ‖gⱼ‖²)^{1/2}‖_p`. -/
theorem IsHomogeneousDyadicPartition.exists_eLpNorm_tsum_enorm_sq_rpow_le_mul [Nontrivial E]
    (hψ : IsHomogeneousDyadicPartition ψ) (hψ' : IsHomogeneousDyadicFamily ψ') (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (f : Lp H p (volume : Measure E)) (g g' : ℤ → Lp H p (volume : Measure E)),
      (∀ j, fourierMultiplierCLM H (fun ξ ↦ (ψ j ξ : ℂ)) (f : 𝓢'(E, H)) = g j) →
      (∀ j, fourierMultiplierCLM H (fun ξ ↦ (ψ' j ξ : ℂ)) (f : 𝓢'(E, H)) = g' j) →
      eLpNorm (fun x ↦ (∑' j, ‖g' j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
        C * eLpNorm (fun x ↦ (∑' j, ‖g j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  obtain ⟨C, hC⟩ := hψ'.exists_eLpNorm_tsum_enorm_sq_rpow_le (H := H) hp hp_top
  obtain ⟨K, hK⟩ := hψ.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow (H := H) hp hp_top
  refine ⟨C * K, fun f g g' hg hg' ↦ (hC f g' hg').trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  exact hK f g hg

end TauCeti
