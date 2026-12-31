/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley.HomogeneousDyadicPartition
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Reindex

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

/-- **The blocks of a homogeneous dyadic partition control those of a homogeneous dyadic family.**
If the blocks `ψₖ(D) u` of a tempered distribution for a homogeneous dyadic partition are `Lᵖ`
functions `fₖ`, then the blocks `ψ'ⱼ(D) u` for any homogeneous dyadic family, such as another
partition, are `Lᵖ` functions `f'ⱼ`, with
`2^{js} ‖f'ⱼ‖_p ≤ K ∑_{-L ≤ i < L} 2^{(j + i)s} ‖f_{j + i}‖_p`. The constants `K` and `L` do not
depend on `p` or `u`. -/
theorem IsHomogeneousDyadicPartition.exists_fourierMultiplierCLM_eq_and_two_rpow_mul_norm_le
    (hψ : IsHomogeneousDyadicPartition ψ) (hψ' : IsHomogeneousDyadicFamily ψ') (s : ℝ) :
    ∃ K : ℝ, ∃ L : ℕ, 0 ≤ K ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : 𝓢'(E, F)}
      (f : ℤ → Lp F p (volume : Measure E)),
      (∀ k, fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) u = f k) →
      ∃ f' : ℤ → Lp F p (volume : Measure E),
        (∀ j, fourierMultiplierCLM F (fun ξ ↦ (ψ' j ξ : ℂ)) u = f' j) ∧
        ∀ j : ℤ, 2 ^ (s * j) * ‖f' j‖ ≤
          K * ∑ i ∈ Finset.Ico (-(L : ℤ)) L, 2 ^ (s * (j + i : ℤ)) * ‖f (j + i)‖ := by
  obtain ⟨L, hL⟩ := hψ.exists_fourierMultiplierCLM_eq_sum_Ico (F := F) hψ'
  obtain ⟨C, hC⟩ := hψ'.exists_fourierMultiplierCLM_eq_and_norm_le (F := F)
  refine ⟨max C 0 * 2 ^ (|s| * L), L, by positivity, fun {p _ u} f hf ↦ ?_⟩
  simpa only [sub_zero] using exists_eq_and_two_rpow_mul_norm_le_of_eq_sum_Ico s (t := 0)
    (T := fun j ↦ fourierMultiplierCLM F fun ξ ↦ (ψ' j ξ : ℂ))
    (fun j f ↦ by simpa only [zero_mul, Real.rpow_zero, mul_one] using hC j f) f
    fun j ↦ by simpa only [hf] using hL j u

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
  have h2 (j : ℤ) : (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hnorm (j : ℤ) (g : Lp F p (volume : Measure E)) :
      2 ^ (s * j) * ‖g‖ = ‖(((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • g‖ := by
    rw [norm_smul, Complex.norm_of_nonneg (by positivity)]
  -- Divide out the weights, compare the unweighted blocks, and put the weights back.
  obtain ⟨f', hf', hle⟩ := hKL (fun k : ℤ ↦ (((2 : ℝ) ^ (s * k) : ℝ) : ℂ)⁻¹ • v k) fun k ↦ by
    rw [Lp.toTemperedDistribution_smul, hv, inv_smul_smul₀ (h2 k)]
  simp only [hnorm, smul_inv_smul₀ (h2 _)] at hle
  obtain ⟨v', hv', hv'n⟩ := lp.exists_eq_and_norm_le_of_forall_norm_le_sum_Ico_add hK v hle
  exact ⟨v', fun j ↦ by rw [hv', Lp.toTemperedDistribution_smul, hf'], hv'n⟩

namespace HomogeneousBesovSpace

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The weighted blocks of `u`, with the multipliers written out. -/
private theorem coe_weightedBlocks_apply' (u : HomogeneousBesovSpace F φ s p q) (j : ℤ) :
    (u.weightedBlocks j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
      fourierMultiplierCLM F (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) u.toDistr := by
  rw [coe_weightedBlocks_apply, homogeneousLittlewoodPaleyBlock_apply]

variable [Fact (1 ≤ q)]

private theorem exists_lp_eq_smul (hψ : IsHomogeneousDyadicFamily ψ)
    (u : HomogeneousBesovSpace F φ s p q) :
    ∃ v : lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q,
      ∀ j : ℤ, (v j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
        fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u.toDistr := by
  obtain ⟨C, -, hC⟩ :=
    φ.isHomogeneousDyadicPartition_littlewoodPaley.exists_lp_eq_smul_and_norm_le (F := F) hψ s
  exact (hC u.weightedBlocks (coe_weightedBlocks_apply' u)).imp fun _ hv ↦ hv.1

/-- The weighted blocks for a homogeneous dyadic family, as a linear map. -/
private def weightedDyadicBlocksₗ (hψ : IsHomogeneousDyadicFamily ψ) :
    HomogeneousBesovSpace F φ s p q →ₗ[ℂ] lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q where
  toFun u := (exists_lp_eq_smul hψ u).choose
  map_add' u v := lp.ext <| funext fun j ↦ Lp.toTemperedDistribution_injective <| by
    refine ((exists_lp_eq_smul hψ (u + v)).choose_spec j).trans ?_
    simp [Lp.toTemperedDistribution_add, (exists_lp_eq_smul hψ _).choose_spec]
  map_smul' c u := lp.ext <| funext fun j ↦ Lp.toTemperedDistribution_injective <| by
    refine ((exists_lp_eq_smul hψ (c • u)).choose_spec j).trans ?_
    simp [Lp.toTemperedDistribution_smul, (exists_lp_eq_smul hψ _).choose_spec, smul_comm c]

private theorem coe_weightedDyadicBlocksₗ_apply (hψ : IsHomogeneousDyadicFamily ψ)
    (u : HomogeneousBesovSpace F φ s p q) (j : ℤ) :
    (weightedDyadicBlocksₗ hψ u j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
      fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u.toDistr :=
  (exists_lp_eq_smul hψ u).choose_spec j

private theorem exists_norm_weightedDyadicBlocksₗ_le (hψ : IsHomogeneousDyadicFamily ψ)
    (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (u : HomogeneousBesovSpace F φ s p q), ‖weightedDyadicBlocksₗ hψ u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    φ.isHomogeneousDyadicPartition_littlewoodPaley.exists_lp_eq_smul_and_norm_le (F := F) hψ s
  refine ⟨C, hC0, fun {p q} _ _ u ↦ ?_⟩
  obtain ⟨v, hv, hvn⟩ := hC u.weightedBlocks (coe_weightedBlocks_apply' u)
  have h : weightedDyadicBlocksₗ hψ u = v := lp.ext <| funext fun j ↦
    Lp.toTemperedDistribution_injective <|
      (coe_weightedDyadicBlocksₗ_apply hψ u j).trans (hv j).symm
  rwa [h, ← norm_weightedBlocks]

/-- **The blocks of a homogeneous dyadic family on a homogeneous Besov space:** the continuous
linear map `u ↦ (2^{js} ψⱼ(D) u)ⱼ` from `\dot B^s_{p,q}` to `ℓ^q(ℤ, Lᵖ)`, for any smooth homogeneous
dyadic family `ψ`. When `ψ` is a homogeneous dyadic partition, its norm is equivalent to the
seminorm of `\dot B^s_{p,q}`
(`TauCeti.HomogeneousBesovSpace.exists_norm_weightedDyadicBlocks_le_and_norm_le`). -/
def weightedDyadicBlocks (hψ : IsHomogeneousDyadicFamily ψ) :
    HomogeneousBesovSpace F φ s p q →L[ℂ] lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q :=
  (weightedDyadicBlocksₗ hψ).mkContinuousOfExistsBound <| by
    obtain ⟨C, -, hC⟩ := exists_norm_weightedDyadicBlocksₗ_le (F := F) hψ φ s
    exact ⟨C, fun u ↦ hC u⟩

/-- The `j`-th entry of `TauCeti.HomogeneousBesovSpace.weightedDyadicBlocks` is the `Lᵖ` function
`2^{js} ψⱼ(D) u`. -/
@[simp]
theorem coe_weightedDyadicBlocks_apply (hψ : IsHomogeneousDyadicFamily ψ)
    (u : HomogeneousBesovSpace F φ s p q) (j : ℤ) :
    (weightedDyadicBlocks hψ u j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
      fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u.toDistr :=
  coe_weightedDyadicBlocksₗ_apply hψ u j

/-- The entries `2^{js} ψⱼ(D) u` characterise
`TauCeti.HomogeneousBesovSpace.weightedDyadicBlocks`. -/
theorem weightedDyadicBlocks_eq_iff (hψ : IsHomogeneousDyadicFamily ψ)
    {u : HomogeneousBesovSpace F φ s p q}
    {v : lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q} :
    weightedDyadicBlocks hψ u = v ↔
      ∀ j : ℤ, (v j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
        fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u.toDistr :=
  ⟨fun h j ↦ h ▸ coe_weightedDyadicBlocks_apply hψ u j,
    fun h ↦ lp.ext <| funext fun j ↦ Lp.toTemperedDistribution_injective <|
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
    exists_norm_weightedDyadicBlocksₗ_le (F := F) hψ.toIsHomogeneousDyadicFamily φ s
  obtain ⟨C₂, -, hC₂⟩ := hψ.exists_lp_eq_smul_and_norm_le (F := F)
    φ.isHomogeneousDyadicPartition_littlewoodPaley.toIsHomogeneousDyadicFamily s
  refine ⟨max C₁ C₂, le_max_of_le_left h₁, fun {p q} _ _ u ↦
    ⟨(hC₁ u).trans (by gcongr; exact le_max_left _ _), ?_⟩⟩
  obtain ⟨v, hv, hvn⟩ := hC₂ (weightedDyadicBlocks hψ.toIsHomogeneousDyadicFamily u)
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
    refine ⟨f', hf', ((hmem.sum_Ico_add L).const_mul K).mono fun j ↦ ?_⟩
    rw [Real.norm_of_nonneg (by positivity)]
    exact hle j
  have hφ := φ.isHomogeneousDyadicPartition_littlewoodPaley
  rw [memHomogeneousBesov_iff]
  simp_rw [homogeneousLittlewoodPaleyBlock_apply]
  exact ⟨key hφ hψ, key hψ hφ⟩

end TemperedDistribution
