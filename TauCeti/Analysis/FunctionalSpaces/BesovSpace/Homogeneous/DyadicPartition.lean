/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley.HomogeneousDyadicPartition
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.Normed.Operator.CodRestrict

/-!
# Homogeneous Besov norms from an arbitrary smooth homogeneous dyadic partition

The homogeneous Besov space `\dot B^s_{p,q}` (`TauCeti.HomogeneousBesovSpace`) is defined through
the homogeneous Littlewood–Paley partition of a bump function. This file shows that every smooth
homogeneous dyadic partition `ψⱼ`, `j ∈ ℤ` (`TauCeti.IsHomogeneousDyadicPartition`), gives the same
space with an equivalent seminorm: for `1 ≤ p, q ≤ ∞` and every real `s`, a tempered distribution
`u` lies in `\dot B^s_{p,q}` exactly when its blocks `ψⱼ(D) u = 𝓕⁻ (ψⱼ 𝓕 u)` are `Lᵖ` functions with
`(2^{js} ‖ψⱼ(D) u‖_p)ⱼ ∈ ℓ^q(ℤ)`, and the `ℓ^q` norm of that sequence is comparable to the seminorm
of `u` with constants that depend neither on `p` nor on `q`.

In particular this applies to the blocks `ψ (2^{-j} D)` with `ψ = χ (2⁻¹ ·) - χ`, for any smooth
compactly supported `χ` equal to `1` near the origin
(`TauCeti.isHomogeneousDyadicPartition_telescope`), whether or not `χ` is radial, nonnegative or
comes from a bump function. The inhomogeneous counterpart is
`TauCeti.BesovSpace.exists_norm_weightedDyadicBlocks_le_and_norm_le`.

The argument compares two partitions directly. A block `ψ'ⱼ(D) u` is the sum of the
`ψ'ⱼ(D) ψₖ(D) u` with `j - L ≤ k < j + L`, and `ψ'ⱼ(D)` is bounded on `Lᵖ` uniformly in `j`. So the
weighted norms of the blocks for `ψ'` are at most a constant times window sums of those for `ψ`, and
over `ℤ` such window sums are bounded on `ℓ^q`.

## Main declarations

* `TauCeti.IsHomogeneousDyadicPartition.exists_lp_eq_smul_and_norm_le`: the weighted blocks of a
  tempered distribution for a homogeneous dyadic family are bounded in `ℓ^q(ℤ, Lᵖ)` by those for a
  homogeneous dyadic partition; applied both ways, two partitions give comparable norms.
* `TemperedDistribution.memHomogeneousBesov_iff_of_isHomogeneousDyadicPartition`: membership in
  `\dot B^s_{p,q}` is read off from the blocks of any homogeneous dyadic partition.
* `TauCeti.HomogeneousBesovSpace.dyadicBlock`: the blocks `ψⱼ(D) u` of a homogeneous dyadic family
  as `Lᵖ` functions, without weights; for `1 ≤ q` they are continuous
  (`TauCeti.HomogeneousBesovSpace.continuous_dyadicBlock`) and bounded by the weighted blocks
  (`TauCeti.HomogeneousBesovSpace.rpow_mul_norm_dyadicBlock_le`).
* `TauCeti.HomogeneousBesovSpace.weightedDyadicBlocks`: the weighted blocks `(2^{js} ψⱼ(D) u)ⱼ` of a
  homogeneous dyadic family as a continuous linear map `\dot B^s_{p,q} → ℓ^q(ℤ, Lᵖ)`.
* `TauCeti.HomogeneousBesovSpace.exists_norm_weightedDyadicBlocks_le_and_norm_le`: the equivalence
  of seminorms.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.3.
* H. Triebel, *Theory of Function Spaces*, Chapter 5.
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {ψ ψ' : ℤ → E → ℝ}

namespace TauCeti

/-- **Homogeneous dyadic partitions control homogeneous dyadic families.** If the weighted blocks
`2^{js} ψⱼ(D) u` of a tempered distribution for a homogeneous dyadic partition form an element `v`
of `ℓ^q(ℤ, Lᵖ)`, then so do its weighted blocks for any homogeneous dyadic family, with norm at most
`C ‖v‖`. The constant `C` depends on `ψ`, `ψ'` and `s`, but not on `1 ≤ p, q ≤ ∞` or `u`. For two
homogeneous dyadic partitions this is an equivalence. -/
theorem IsHomogeneousDyadicPartition.exists_lp_eq_smul_and_norm_le
    (hψ : IsHomogeneousDyadicPartition ψ) (hψ' : IsHomogeneousDyadicFamily ψ') (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {u : 𝓢'(E, F)}
      (v : lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q),
      (∀ j : ℤ, (v j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
        fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u) →
      ∃ v' : lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q,
        (∀ j : ℤ, (v' j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
          fourierMultiplierCLM F (fun ξ ↦ (ψ' j ξ : ℂ)) u) ∧ ‖v'‖ ≤ C * ‖v‖ := by
  obtain ⟨K, L, hK, hKL⟩ :=
    hψ.exists_fourierMultiplierCLM_eq_and_two_rpow_mul_norm_le (F := F) hψ' s
  refine ⟨K * (2 * L), by positivity, fun {p q} _ _ {u} v hv ↦ ?_⟩
  obtain ⟨f', hf', hle⟩ := exists_eq_smul_and_norm_le_of_exists_eq_and_mul_norm_le
    (fun k : ℤ ↦ by positivity) (fun j : ℤ ↦ by positivity)
    (fun j a ↦ K * ∑ i ∈ Finset.Ico (-(L : ℤ)) L, a (j + i)) hKL (fun k ↦ v k) hv
  obtain ⟨v', hv', hv'n⟩ := lp.exists_eq_and_norm_le_of_forall_norm_le_sum_Ico_add hK v hle
  exact ⟨v', fun j ↦ by rw [hv', hf'], hv'n⟩

namespace HomogeneousBesovSpace

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The weighted blocks of `u`, with the multipliers written out. -/
private theorem coe_weightedBlocks_apply' (u : HomogeneousBesovSpace F φ s p q) (j : ℤ) :
    (u.weightedBlocks j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
      fourierMultiplierCLM F (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) u.toDistr := by
  rw [coe_weightedBlocks_apply, homogeneousLittlewoodPaleyBlock_apply]

/-- **The block `ψⱼ(D) u` of a homogeneous dyadic family**, as a linear map from `\dot B^s_{p,q}` to
`Lᵖ`. For the Littlewood–Paley partition of `φ` it is `TauCeti.HomogeneousBesovSpace.block`. -/
def dyadicBlock (hψ : IsHomogeneousDyadicFamily ψ) (j : ℤ) :
    HomogeneousBesovSpace F φ s p q →ₗ[ℂ] Lp F p (volume : Measure E) :=
  LinearMap.codRestrictOfInjective
    ((fourierMultiplierCLM F fun ξ ↦ (ψ j ξ : ℂ)).toLinearMap ∘ₗ toDistrₗ F φ s p q)
    (Lp.toTemperedDistributionCLM F volume p).toLinearMap
    (LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot) fun u ↦ by
      obtain ⟨K, L, -, h⟩ := φ.isHomogeneousDyadicPartition_littlewoodPaley
        |>.exists_fourierMultiplierCLM_eq_and_two_rpow_mul_norm_le (F := F) hψ s
      obtain ⟨f, hf, -⟩ := h (fun k ↦ u.block k) (u := u.toDistr) fun k ↦ by
        rw [coe_block, homogeneousLittlewoodPaleyBlock_apply]
      exact ⟨f j, by
        simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
          LinearMap.comp_apply, toDistrₗ_apply, hf]⟩

/-- The `Lᵖ` function `dyadicBlock hψ j u` is the Fourier multiplier `ψⱼ(D) u`. -/
@[simp]
theorem coe_dyadicBlock (hψ : IsHomogeneousDyadicFamily ψ) (j : ℤ)
    (u : HomogeneousBesovSpace F φ s p q) :
    (dyadicBlock hψ j u : 𝓢'(E, F)) = fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u.toDistr := by
  rw [← Lp.toTemperedDistributionCLM_apply, ← ContinuousLinearMap.coe_coe, dyadicBlock,
    LinearMap.codRestrictOfInjective_comp_apply, LinearMap.comp_apply, toDistrₗ_apply,
    ContinuousLinearMap.coe_coe]

/-- The block `dyadicBlock hψ j u` is the only `Lᵖ` function which represents the tempered
distribution `ψⱼ(D) u`. -/
theorem dyadicBlock_eq_iff (hψ : IsHomogeneousDyadicFamily ψ) {j : ℤ}
    {u : HomogeneousBesovSpace F φ s p q} {f : Lp F p (volume : Measure E)} :
    dyadicBlock hψ j u = f ↔ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u.toDistr = f := by
  rw [← coe_dyadicBlock hψ, Lp.toTemperedDistribution_injective.eq_iff]

/-- For the Littlewood–Paley partition of the bump function that defines the homogeneous Besov
space, the blocks are `TauCeti.HomogeneousBesovSpace.block`. -/
@[simp]
theorem dyadicBlock_littlewoodPaley (j : ℤ) (u : HomogeneousBesovSpace F φ s p q) :
    dyadicBlock φ.isHomogeneousDyadicPartition_littlewoodPaley.toIsHomogeneousDyadicFamily j u =
      u.block j :=
  (dyadicBlock_eq_iff _).2 <| by rw [coe_block, homogeneousLittlewoodPaleyBlock_apply]

variable [Fact (1 ≤ q)]

/-- The linear map `u ↦ (2^{js} ψⱼ(D) u)ⱼ` from a homogeneous Besov space into sequences of
tempered distributions. -/
private def weightedDyadicBlocksPi (ψ : ℤ → E → ℝ) :
    HomogeneousBesovSpace F φ s p q →ₗ[ℂ] (ℤ → 𝓢'(E, F)) :=
  LinearMap.pi fun j : ℤ ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
    ((fourierMultiplierCLM F fun ξ ↦ (ψ j ξ : ℂ)).toLinearMap ∘ₗ toDistrₗ F φ s p q)

private theorem exists_lp_eq_weightedDyadicBlocksPi_and_norm_le (hψ : IsHomogeneousDyadicFamily ψ) :
    ∃ C : ℝ, ∀ u : HomogeneousBesovSpace F φ s p q,
      ∃ v : lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q,
        lp.toTemperedDistributionPi v = weightedDyadicBlocksPi ψ u ∧ ‖v‖ ≤ C * ‖u‖ := by
  obtain ⟨C, -, hC⟩ :=
    φ.isHomogeneousDyadicPartition_littlewoodPaley.exists_lp_eq_smul_and_norm_le (F := F) hψ s
  refine ⟨C, fun u ↦ ?_⟩
  obtain ⟨v, hv, hvn⟩ := hC u.weightedBlocks (coe_weightedBlocks_apply' u)
  exact ⟨v, funext fun j ↦ by simpa [weightedDyadicBlocksPi, toDistrₗ_apply] using hv j,
    by rwa [← norm_weightedBlocks]⟩

/-- **The blocks of a homogeneous dyadic family on a homogeneous Besov space:** the continuous
linear map `u ↦ (2^{js} ψⱼ(D) u)ⱼ` from `\dot B^s_{p,q}` to `ℓ^q(ℤ, Lᵖ)`, for any smooth homogeneous
dyadic family `ψ`. When `ψ` is a homogeneous dyadic partition, its norm is equivalent to the
seminorm of `\dot B^s_{p,q}`
(`TauCeti.HomogeneousBesovSpace.exists_norm_weightedDyadicBlocks_le_and_norm_le`). -/
def weightedDyadicBlocks (hψ : IsHomogeneousDyadicFamily ψ) :
    HomogeneousBesovSpace F φ s p q →L[ℂ] lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q :=
  (weightedDyadicBlocksPi ψ).mkContinuousCodRestrictOfInjective lp.toTemperedDistributionPi
    lp.toTemperedDistributionPi_injective (exists_lp_eq_weightedDyadicBlocksPi_and_norm_le hψ)

/-- The `j`-th entry of `TauCeti.HomogeneousBesovSpace.weightedDyadicBlocks` is the `Lᵖ` function
`2^{js} ψⱼ(D) u`. -/
@[simp]
theorem coe_weightedDyadicBlocks_apply (hψ : IsHomogeneousDyadicFamily ψ)
    (u : HomogeneousBesovSpace F φ s p q) (j : ℤ) :
    (weightedDyadicBlocks hψ u j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
      fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u.toDistr := by
  rw [← lp.toTemperedDistributionPi_apply, weightedDyadicBlocks,
    LinearMap.mkContinuousCodRestrictOfInjective_comp_apply]
  simp [weightedDyadicBlocksPi, toDistrₗ_apply]

/-- The entries `2^{js} ψⱼ(D) u` characterise
`TauCeti.HomogeneousBesovSpace.weightedDyadicBlocks`. -/
theorem weightedDyadicBlocks_eq_iff (hψ : IsHomogeneousDyadicFamily ψ)
    {u : HomogeneousBesovSpace F φ s p q}
    {v : lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q} :
    weightedDyadicBlocks hψ u = v ↔
      ∀ j : ℤ, (v j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
        fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u.toDistr :=
  ⟨fun h j ↦ h ▸ coe_weightedDyadicBlocks_apply hψ u j,
    fun h ↦ lp.ext_toTemperedDistribution fun j ↦
      (coe_weightedDyadicBlocks_apply hψ u j).trans (h j).symm⟩

/-- If the block `ψⱼ(D) u` is the `Lᵖ` function `f`, then the `j`-th entry of
`TauCeti.HomogeneousBesovSpace.weightedDyadicBlocks` has norm `2^{js} ‖f‖_p`. -/
theorem norm_weightedDyadicBlocks_apply_of_eq (hψ : IsHomogeneousDyadicFamily ψ)
    {u : HomogeneousBesovSpace F φ s p q} {j : ℤ} {f : Lp F p (volume : Measure E)}
    (hf : fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u.toDistr = f) :
    ‖weightedDyadicBlocks hψ u j‖ = 2 ^ (s * j) * ‖f‖ := by
  have h : weightedDyadicBlocks hψ u j = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f :=
    Lp.toTemperedDistribution_injective <| (coe_weightedDyadicBlocks_apply hψ u j).trans <|
      (congrArg _ hf).trans (Lp.toTemperedDistribution_smul _ f).symm
  rw [h, norm_smul, Complex.norm_of_nonneg (by positivity)]

/-- The weighted block of index `j` is `2^{js} ψⱼ(D) u`, as an `Lᵖ` function. -/
theorem weightedDyadicBlocks_apply (hψ : IsHomogeneousDyadicFamily ψ)
    (u : HomogeneousBesovSpace F φ s p q) (j : ℤ) :
    weightedDyadicBlocks hψ u j = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • dyadicBlock hψ j u :=
  Lp.toTemperedDistribution_injective <| by
    simp only [Lp.toTemperedDistribution_smul, coe_weightedDyadicBlocks_apply, coe_dyadicBlock]

/-- The weighted block of index `j` has norm `2^{js} ‖ψⱼ(D) u‖_p`. -/
theorem norm_weightedDyadicBlocks_apply (hψ : IsHomogeneousDyadicFamily ψ)
    (u : HomogeneousBesovSpace F φ s p q) (j : ℤ) :
    ‖weightedDyadicBlocks hψ u j‖ = 2 ^ (s * j) * ‖dyadicBlock hψ j u‖ := by
  rw [weightedDyadicBlocks_apply, norm_smul, Complex.norm_of_nonneg (by positivity)]

/-- The weighted norm `2^{js} ‖ψⱼ(D) u‖_p` of a block is at most the norm of the sequence of
weighted blocks. -/
theorem rpow_mul_norm_dyadicBlock_le (hψ : IsHomogeneousDyadicFamily ψ)
    (u : HomogeneousBesovSpace F φ s p q) (j : ℤ) :
    2 ^ (s * j) * ‖dyadicBlock hψ j u‖ ≤ ‖weightedDyadicBlocks hψ u‖ :=
  (norm_weightedDyadicBlocks_apply hψ u j).symm.trans_le
    (lp.norm_apply_le_norm (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' _ j)

/-- For `1 ≤ q`, the block `u ↦ ψⱼ(D) u` is continuous from `\dot B^s_{p,q}` to `Lᵖ`. -/
theorem continuous_dyadicBlock (hψ : IsHomogeneousDyadicFamily ψ) (j : ℤ) :
    Continuous
      (dyadicBlock hψ j : HomogeneousBesovSpace F φ s p q → Lp F p (volume : Measure E)) := by
  have h : ⇑(dyadicBlock hψ j : HomogeneousBesovSpace F φ s p q →ₗ[ℂ] _) =
      fun u ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹ • weightedDyadicBlocks hψ u j :=
    funext fun u ↦ by
      rw [weightedDyadicBlocks_apply, inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (by positivity))]
  rw [h]
  exact (continuous_const (y := (((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹)).smul
    ((lp.evalCLM ℂ (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q j).continuous.comp
      (weightedDyadicBlocks hψ).continuous)

/-- The weighted block norm `2^{js} ‖ψⱼ(D) u‖_p` is the extended norm of the `j`-th weighted
block. -/
theorem ofReal_mul_eNorm_dyadicBlock (hψ : IsHomogeneousDyadicFamily ψ)
    (u : HomogeneousBesovSpace F φ s p q) (j : ℤ) :
    ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖dyadicBlock hψ j u‖ₑ =
      ‖weightedDyadicBlocks hψ u j‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
    norm_weightedDyadicBlocks_apply, ← Real.rpow_intCast, ← Real.rpow_mul zero_le_two, mul_comm s]

/-- For `q = 1`, the sum of the weighted block norms `2^{js} ‖ψⱼ(D) u‖_p` of a homogeneous dyadic
family is at most a constant times the homogeneous Besov seminorm, the constant being the norm of
`TauCeti.HomogeneousBesovSpace.weightedDyadicBlocks`. -/
theorem tsum_ofReal_mul_eNorm_dyadicBlock_le (hψ : IsHomogeneousDyadicFamily ψ)
    (u : HomogeneousBesovSpace F φ s p 1) :
    ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖dyadicBlock hψ j u‖ₑ ≤
      ‖(weightedDyadicBlocks hψ : HomogeneousBesovSpace F φ s p 1 →L[ℂ] _)‖ₑ * ‖u‖ₑ := by
  simp_rw [ofReal_mul_eNorm_dyadicBlock]
  rw [(lp.hasSum_enorm_one _).tsum_eq]
  exact ContinuousLinearMap.le_opENorm _ u

/-- For the Littlewood–Paley partition of the bump function that defines the homogeneous Besov
space, the blocks are `TauCeti.HomogeneousBesovSpace.weightedBlocks`. -/
@[simp]
theorem weightedDyadicBlocks_littlewoodPaley (u : HomogeneousBesovSpace F φ s p q) :
    weightedDyadicBlocks
      φ.isHomogeneousDyadicPartition_littlewoodPaley.toIsHomogeneousDyadicFamily u =
        u.weightedBlocks :=
  (weightedDyadicBlocks_eq_iff _).2 (coe_weightedBlocks_apply' u)

/-- **Every smooth homogeneous dyadic partition defines the homogeneous Besov seminorm.** There is a
constant `C`, depending on the homogeneous dyadic partition `ψ`, on `φ` and on `s` but not on
`1 ≤ p, q ≤ ∞`, such that `‖(2^{js} ψⱼ(D) u)ⱼ‖ ≤ C ‖u‖` and `‖u‖ ≤ C ‖(2^{js} ψⱼ(D) u)ⱼ‖` for all
`u ∈ \dot B^s_{p,q}`, where the blocks are measured in `ℓ^q(ℤ, Lᵖ)`. -/
theorem exists_norm_weightedDyadicBlocks_le_and_norm_le (hψ : IsHomogeneousDyadicPartition ψ)
    (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (u : HomogeneousBesovSpace F φ s p q),
      ‖weightedDyadicBlocks hψ.toIsHomogeneousDyadicFamily u‖ ≤ C * ‖u‖ ∧
        ‖u‖ ≤ C * ‖weightedDyadicBlocks hψ.toIsHomogeneousDyadicFamily u‖ := by
  obtain ⟨C₁, h₁, hC₁⟩ :=
    φ.isHomogeneousDyadicPartition_littlewoodPaley.exists_lp_eq_smul_and_norm_le (F := F)
      hψ.toIsHomogeneousDyadicFamily s
  obtain ⟨C₂, -, hC₂⟩ := hψ.exists_lp_eq_smul_and_norm_le (F := F)
    φ.isHomogeneousDyadicPartition_littlewoodPaley.toIsHomogeneousDyadicFamily s
  refine ⟨max C₁ C₂, le_max_of_le_left h₁, fun {p q} _ _ u ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨v, hv, hvn⟩ := hC₁ u.weightedBlocks (coe_weightedBlocks_apply' u)
    rw [(weightedDyadicBlocks_eq_iff _).2 hv, ← norm_weightedBlocks]
    exact hvn.trans (by gcongr; exact le_max_left _ _)
  · obtain ⟨v, hv, hvn⟩ := hC₂ (weightedDyadicBlocks hψ.toIsHomogeneousDyadicFamily u)
      (coe_weightedDyadicBlocks_apply _ u)
    rw [← norm_weightedBlocks, ← weightedDyadicBlocks_littlewoodPaley,
      (weightedDyadicBlocks_eq_iff _).2 hv]
    exact hvn.trans (by gcongr; exact le_max_right _ _)

end HomogeneousBesovSpace

end TauCeti

namespace TemperedDistribution

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Homogeneous Besov membership through any homogeneous dyadic partition.** For every smooth
homogeneous dyadic partition `ψ`, a tempered distribution `u` lies in `\dot B^s_{p,q}` exactly when
its blocks `ψⱼ(D) u` are `Lᵖ` functions `fⱼ` and the sequence `2^{js} ‖fⱼ‖_p`, `j ∈ ℤ`, lies in
`ℓ^q`. -/
theorem memHomogeneousBesov_iff_of_isHomogeneousDyadicPartition
    (hψ : TauCeti.IsHomogeneousDyadicPartition ψ) {u : 𝓢'(E, F)} :
    u.MemHomogeneousBesov φ s p q ↔ ∃ f : ℤ → Lp F p (volume : Measure E),
      (∀ j, fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u = f j) ∧
        Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s * j) * ‖f j‖) q := by
  -- One implication, between two arbitrary partitions.
  have key {ψ ψ' : ℤ → E → ℝ} (hψ : TauCeti.IsHomogeneousDyadicPartition ψ)
      (hψ' : TauCeti.IsHomogeneousDyadicPartition ψ') :
      (∃ f : ℤ → Lp F p (volume : Measure E),
        (∀ j, fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u = f j) ∧
          Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s * j) * ‖f j‖) q) →
      ∃ f : ℤ → Lp F p (volume : Measure E),
        (∀ j, fourierMultiplierCLM F (fun ξ ↦ (ψ' j ξ : ℂ)) u = f j) ∧
          Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s * j) * ‖f j‖) q := by
    rintro ⟨f, hf, hmem⟩
    obtain ⟨K, L, -, hKL⟩ := hψ.exists_fourierMultiplierCLM_eq_and_two_rpow_mul_norm_le (F := F)
      hψ'.toIsHomogeneousDyadicFamily s
    obtain ⟨f', hf', hle⟩ := hKL f hf
    refine ⟨f', hf', ((hmem.sum_add (Finset.Ico (-(L : ℤ)) L)).const_mul K).mono fun j ↦ ?_⟩
    rw [Real.norm_of_nonneg (by positivity)]
    exact hle j
  have hφ := φ.isHomogeneousDyadicPartition_littlewoodPaley
  rw [memHomogeneousBesov_iff]
  simp_rw [homogeneousLittlewoodPaleyBlock_apply]
  exact ⟨key hφ hψ, key hψ hφ⟩

end TemperedDistribution
