/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicPartition
public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley.HomogeneousDyadicPartition
public import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.MeasureTheory.Function.Lp.SquareFunction

/-!
# The Littlewood–Paley square function theorem on `Lᵖ`

Let `E` be a finite-dimensional real inner product space, `H` a complex Hilbert space and
`1 < p < ∞`. This file proves the Littlewood–Paley theorem for every function in `Lᵖ(E, H)`, for
two kinds of smooth dyadic partitions of the frequency space.

* **Any smooth inhomogeneous dyadic partition** `ψ₀, ψ₁, ψ₂, …` (`TauCeti.IsDyadicPartition`),
  such as the partition `χ, χ (2⁻¹ ·) - χ, χ (2⁻² ·) - χ (2⁻¹ ·), …` of a smooth compactly supported
  `χ` equal to `1` near the origin (`TauCeti.IsDyadicTelescope.isDyadicPartition`), in particular
  the inhomogeneous Littlewood–Paley partition of a bump function
  (`ContDiffBump.isDyadicPartition_inhomogeneousLittlewoodPaley`). Its frequency blocks `Δⱼ`, the
  Fourier multipliers with symbols `ψⱼ` on tempered distributions, are the bounded operators
  `TauCeti.IsDyadicFamily.blockLp` on `Lᵖ`, `1 ≤ p ≤ ∞`. There is a constant `C`, depending on `ψ`,
  `p` and `H`, such that the square function `S f = (∑ⱼ ‖Δⱼ f‖²)^{1/2}` satisfies
  `‖S f‖_p ≤ C ‖f‖_p` and `‖f‖_p ≤ C ‖S f‖_p` for every `f ∈ Lᵖ(E, H)`
  (`TauCeti.IsDyadicFamily.exists_eLpNorm_tsum_enorm_blockLp_sq_rpow_le`, where the pieces need not
  sum to `1`, and
  `TauCeti.IsDyadicPartition.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_blockLp_sq_rpow`).
  So the square functions of two partitions have equivalent norms
  (`TauCeti.IsDyadicPartition.exists_eLpNorm_tsum_enorm_blockLp_sq_rpow_le_mul`).
* **Any smooth homogeneous dyadic partition** `ψⱼ`, `j ∈ ℤ`
  (`TauCeti.IsHomogeneousDyadicPartition`), such as the dilates of `χ (2⁻¹ ·) - χ` for a smooth
  cutoff function `χ` (`TauCeti.isHomogeneousDyadicPartition_telescope`). The blocks `ψⱼ(D)` are the
  bounded operators `TauCeti.IsHomogeneousDyadicFamily.blockLp` on `Lᵖ`, `1 ≤ p ≤ ∞`, and the same
  two inequalities hold for `S f = (∑_{j ∈ ℤ} ‖ψⱼ(D) f‖²)^{1/2}`, the second one on a nontrivial `E`
  (`TauCeti.IsHomogeneousDyadicFamily.exists_eLpNorm_tsum_enorm_blockLp_sq_rpow_le`, where the
  pieces need not sum to `1`, and
  `TauCeti.IsHomogeneousDyadicPartition.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_blockLp_sq_rpow`).
  So the square functions of two partitions have comparable norms
  (`TauCeti.IsHomogeneousDyadicPartition.exists_eLpNorm_tsum_enorm_blockLp_sq_rpow_le_mul`).

So `‖f‖_p` and `‖S f‖_p` are equivalent norms on `Lᵖ`.

The inequalities are known for `f ∈ L²` with the blocks taken as `L²` Fourier multipliers
(`TauCeti.Analysis.Fourier.LittlewoodPaley`). On a function in `Lᵖ ∩ L²` the two kinds of blocks
agree almost everywhere (`TauCeti.IsDyadicFamily.blockLp_ae_eq_fourierMultiplierCLM` and
`TauCeti.IsHomogeneousDyadicFamily.blockLp_ae_eq_fourierMultiplierCLM`): both are the Fourier
multiplier with symbol `ψⱼ` applied to the same tempered distribution. The theorems for `Lᵖ` follow
by density of the Schwartz functions in `Lᵖ`, `p < ∞`: the direct inequality extends from a dense
subset (`TauCeti.eLpNorm_tsum_enorm_sq_rpow_le_of_dense`), and once it holds on all of `Lᵖ`, the
reverse inequality extends as well (`TauCeti.enorm_le_mul_eLpNorm_tsum_enorm_sq_rpow_of_dense`).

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
  [CompleteSpace H] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### From `L²` to `Lᵖ` -/

private theorem ne_zero_of_fact_one_le (q : ℝ≥0∞) [Fact (1 ≤ q)] : q ≠ 0 :=
  (zero_lt_one.trans_le Fact.out).ne'

section Transfer

variable {ι : Type*} [Countable ι] {m : ι → Lp ℂ ∞ (volume : Measure E)}
  {B : ι → Lp H p (volume : Measure E) →L[ℂ] Lp H p (volume : Measure E)}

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
  rw [SchwartzMap.toLpCLM_apply, TauCeti.eLpNorm_tsum_enorm_sq_rpow_congr (hB · g), Lp.eNorm_def,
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
  rw [SchwartzMap.toLpCLM_apply, TauCeti.eLpNorm_tsum_enorm_sq_rpow_congr (hB · g), Lp.eNorm_def,
    eLpNorm_congr_ae ((g.coeFn_toLp (ne_zero_of_fact_one_le p) volume).trans
      (g.coeFn_toLp two_ne_zero volume).symm)]
  exact hK _

end Transfer

/-! ### The blocks of an inhomogeneous dyadic partition -/

section Inhomogeneous

variable {ψ ψ' : ℕ → E → ℝ}

/-- On a Schwartz function, the blocks of a dyadic family in `Lᵖ` agree almost everywhere with the
`L²` Fourier multipliers. -/
private theorem IsDyadicFamily.blockLp_toLp_ae_eq (hψ : IsDyadicFamily ψ) (j : ℕ) (g : 𝓢(E, H)) :
    hψ.blockLp H p j (g.toLp p) =ᵐ[volume]
      Lp.fourierMultiplierCLM H ((hψ.memLp_top_ofReal j volume).toLp _) (g.toLp 2) :=
  hψ.blockLp_ae_eq_fourierMultiplierCLM j (hψ.memLp_top_ofReal j volume).coeFn_toLp
    ((g.coeFn_toLp (ne_zero_of_fact_one_le p) volume).trans
      (g.coeFn_toLp two_ne_zero volume).symm)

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
  obtain ⟨C, hC⟩ := hψ.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le (F := H) hp hp_top
  exact ⟨C, eLpNorm_tsum_enorm_sq_rpow_le_of_ae_eq hp_top hψ.blockLp_toLp_ae_eq
    (hC _ fun _ ↦ MemLp.coeFn_toLp _)⟩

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
  obtain ⟨C, hC⟩ := hψ.exists_eLpNorm_tsum_enorm_blockLp_sq_rpow_le (H := H) hp hp_top
  obtain ⟨K, hK⟩ :=
    hψ.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow (F := H) hp hp_top
  exact ⟨K, eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow_of_ae_eq hp_top hψ.blockLp_toLp_ae_eq hC
    (hK _ fun _ ↦ MemLp.coeFn_toLp _)⟩

/-- **The `Lᵖ` norm of the square function does not depend on the dyadic partition.** For
`1 < p < ∞`, a smooth dyadic partition `ψ` and a smooth dyadic family `ψ'`, such as another
partition, there is a constant `C` such that for every `f ∈ Lᵖ(E, H)`,

`‖(∑ⱼ ‖ψ'ⱼ(D) f‖²)^{1/2}‖_p ≤ C ‖(∑ⱼ ‖ψⱼ(D) f‖²)^{1/2}‖_p`.

For two partitions the two sides are therefore equivalent. -/
theorem IsDyadicPartition.exists_eLpNorm_tsum_enorm_blockLp_sq_rpow_le_mul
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

end Inhomogeneous

/-! ### The blocks of a homogeneous dyadic partition -/

section Homogeneous

variable {ψ ψ' : ℤ → E → ℝ}

/-- On a Schwartz function, the blocks of a homogeneous dyadic family in `Lᵖ` agree almost
everywhere with the `L²` Fourier multipliers. -/
private theorem IsHomogeneousDyadicFamily.blockLp_toLp_ae_eq (hψ : IsHomogeneousDyadicFamily ψ)
    (j : ℤ) (g : 𝓢(E, H)) : hψ.blockLp H p j (g.toLp p) =ᵐ[volume]
      Lp.fourierMultiplierCLM H ((hψ.memLp_top_ofReal j volume).toLp _) (g.toLp 2) :=
  hψ.blockLp_ae_eq_fourierMultiplierCLM j (hψ.memLp_top_ofReal j volume).coeFn_toLp
    ((g.coeFn_toLp (ne_zero_of_fact_one_le p) volume).trans
      (g.coeFn_toLp two_ne_zero volume).symm)

/-- **The homogeneous Littlewood–Paley square function inequality on `Lᵖ`.** Let `E` be a
finite-dimensional real inner product space, let `ψⱼ`, `j ∈ ℤ`, be a smooth homogeneous dyadic
family on `E`, and let `1 < p < ∞`. For every complex Hilbert space `H` there is a constant `C` such
that for every `f ∈ Lᵖ(E, H)`, with blocks `ψⱼ(D) f ∈ Lᵖ(E, H)`
(`TauCeti.IsHomogeneousDyadicFamily.blockLp`),

`‖(∑_{j ∈ ℤ} ‖ψⱼ(D) f‖²)^{1/2}‖_p ≤ C ‖f‖_p`.

The pieces need not sum to `1`. -/
theorem IsHomogeneousDyadicFamily.exists_eLpNorm_tsum_enorm_blockLp_sq_rpow_le
    (hψ : IsHomogeneousDyadicFamily ψ) (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp H p (volume : Measure E),
      eLpNorm (fun x ↦ (∑' j, ‖hψ.blockLp H p j f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
        C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := hψ.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le (F := H) hp hp_top
  exact ⟨C, eLpNorm_tsum_enorm_sq_rpow_le_of_ae_eq hp_top hψ.blockLp_toLp_ae_eq
    (hC _ fun _ ↦ MemLp.coeFn_toLp _)⟩

/-- **The reverse homogeneous Littlewood–Paley square function inequality on `Lᵖ`.** Let `E` be a
real inner product space of finite dimension `n ≥ 1`, let `ψⱼ`, `j ∈ ℤ`, be a smooth homogeneous
dyadic partition of `E`, and let `1 < p < ∞`. For every complex Hilbert space `H` there is a
constant `C` such that for every `f ∈ Lᵖ(E, H)`, with blocks `ψⱼ(D) f ∈ Lᵖ(E, H)`
(`TauCeti.IsHomogeneousDyadicFamily.blockLp`),

`‖f‖_p ≤ C ‖(∑_{j ∈ ℤ} ‖ψⱼ(D) f‖²)^{1/2}‖_p`.

In particular a function in `Lᵖ` with vanishing blocks is zero. This fails for a general tempered
distribution, since the homogeneous blocks annihilate the polynomials. -/
theorem IsHomogeneousDyadicPartition.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_blockLp_sq_rpow
    [Nontrivial E] (hψ : IsHomogeneousDyadicPartition ψ) (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp H p (volume : Measure E),
      eLpNorm f p volume ≤
        C * eLpNorm (fun x ↦ (∑' j, ‖hψ.blockLp H p j f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  obtain ⟨C, hC⟩ := hψ.exists_eLpNorm_tsum_enorm_blockLp_sq_rpow_le (H := H) hp hp_top
  obtain ⟨K, hK⟩ :=
    hψ.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow (F := H) hp hp_top
  exact ⟨K, eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow_of_ae_eq hp_top hψ.blockLp_toLp_ae_eq hC
    (hK _ fun _ ↦ MemLp.coeFn_toLp _)⟩

/-- **The homogeneous square functions of two partitions are comparable.** Let `ψⱼ` be a smooth
homogeneous dyadic partition of `E` and `ψ'ⱼ` a smooth homogeneous dyadic family, such as another
partition, and let `1 < p < ∞`. There is a constant `C` such that for every
`f ∈ Lᵖ(E, H)`,

`‖(∑_{j ∈ ℤ} ‖ψ'ⱼ(D) f‖²)^{1/2}‖_p ≤ C ‖(∑_{j ∈ ℤ} ‖ψⱼ(D) f‖²)^{1/2}‖_p`. -/
theorem IsHomogeneousDyadicPartition.exists_eLpNorm_tsum_enorm_blockLp_sq_rpow_le_mul
    (hψ : IsHomogeneousDyadicPartition ψ) (hψ' : IsHomogeneousDyadicFamily ψ')
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp H p (volume : Measure E),
      eLpNorm (fun x ↦ (∑' j, ‖hψ'.blockLp H p j f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
        C * eLpNorm (fun x ↦ (∑' j, ‖hψ.blockLp H p j f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- On the zero space every piece vanishes, since it vanishes at the origin.
    have h0 (j : ℤ) (f : Lp H p (volume : Measure E)) : hψ'.blockLp H p j f = 0 := by
      have hsymb : (fun ξ ↦ (ψ' j ξ : ℂ)) = fun _ ↦ 0 :=
        funext fun ξ ↦ by simp [Subsingleton.elim ξ 0, hψ'.apply_zero]
      rw [hψ'.blockLp_eq_iff, hsymb, TemperedDistribution.fourierMultiplierCLM_const, zero_smul]
      exact (map_zero (Lp.toTemperedDistributionCLM H volume p)).symm
    refine ⟨0, fun f ↦ ?_⟩
    rw [eLpNorm_tsum_enorm_sq_rpow_congr (h := fun _ ↦ 0) fun j ↦ by
      rw [h0]; exact Lp.coeFn_zero _ _ _]
    simp
  obtain ⟨C, hC⟩ := hψ'.exists_eLpNorm_tsum_enorm_blockLp_sq_rpow_le (H := H) hp hp_top
  obtain ⟨K, hK⟩ := hψ.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_blockLp_sq_rpow (H := H) hp hp_top
  refine ⟨C * K, fun f ↦ (hC f).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  exact hK f

end Homogeneous

end TauCeti
