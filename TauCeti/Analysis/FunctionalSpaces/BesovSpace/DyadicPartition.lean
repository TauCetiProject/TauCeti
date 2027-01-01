/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicPartition
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LowPass
import TauCeti.Analysis.Distribution.SchwartzSpace.DyadicPartition
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Annulus
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.Normed.Operator.OfTendsto
import TauCeti.Topology.Algebra.Monoid.WindowSum

/-!
# Besov norms from an arbitrary smooth dyadic partition

The inhomogeneous Besov space `B^s_{p,q}` (`TauCeti.BesovSpace`) is defined through the
Littlewood–Paley partition of a bump function. This file shows that every smooth inhomogeneous
dyadic partition `ψ₀, ψ₁, ψ₂, …` (`TauCeti.IsDyadicPartition`) gives the same space with an
equivalent norm: for `1 ≤ p, q ≤ ∞` and every real `s`, a tempered distribution `u` lies in
`B^s_{p,q}` exactly when its blocks `ψⱼ(D) u = 𝓕⁻ (ψⱼ 𝓕 u)` are `Lᵖ` functions with
`(2^{js} ‖ψⱼ(D) u‖_p)ⱼ ∈ ℓ^q`, and the `ℓ^q` norm of that sequence is comparable to the norm of `u`
with constants that depend neither on `p` nor on `q`.

Conversely, for every smooth dyadic family `Ψ` (`TauCeti.IsDyadicFamily`) the synthesis map
`b ↦ ∑ⱼ Ψⱼ(D) (2^{-js} bⱼ)` is bounded from `ℓ^q(ℕ, Lᵖ)` to `B^s_{p,q}`. When `Ψⱼ` equals `1` on the
support of `ψⱼ`, it recovers `u` from its weighted blocks, because `Ψⱼ(D) ψⱼ(D) u = ψⱼ(D) u` and
these sum to `u`. So `B^s_{p,q}` is a retract of `ℓ^q(ℕ, Lᵖ)` through any smooth dyadic partition.

## Main declarations

* `TauCeti.IsDyadicPartition.exists_lp_eq_smul_and_norm_le`: the weighted blocks of a tempered
  distribution for a dyadic family are bounded in `ℓ^q(Lᵖ)` by those for a dyadic partition;
  applied both ways, two partitions give comparable norms.
* `TemperedDistribution.memBesov_iff_of_isDyadicPartition`: membership in `B^s_{p,q}` is read off
  from the blocks of any dyadic partition.
* `TauCeti.BesovSpace.weightedDyadicBlocks`: the weighted blocks `(2^{js} ψⱼ(D) u)ⱼ` of a dyadic
  family as a continuous linear map `B^s_{p,q} → ℓ^q(ℕ, Lᵖ)`.
* `TauCeti.BesovSpace.dyadicBlock`: a single unweighted block `ψⱼ(D) u` as a continuous linear map
  `B^s_{p,q} → Lᵖ`, with `TauCeti.BesovSpace.weightedDyadicBlocks_apply` relating it to the
  weighted blocks, and `TauCeti.BesovSpace.dyadicLowPass`: the low-frequency cut-offs
  `∑_{k < m} ψₖ(D) u`.
* `TauCeti.BesovSpace.exists_coe_dyadicLowPass_eq_sum` and
  `TauCeti.BesovSpace.eventually_lowPass_eq_dyadicLowPass`: the cut-offs of a dyadic family and
  those of the bump function `φ` absorb each other.
* `TauCeti.BesovSpace.exists_norm_weightedDyadicBlocks_le`: the weighted blocks of a dyadic family
  are bounded, and `TauCeti.BesovSpace.exists_norm_weightedDyadicBlocks_le_and_norm_le`: the
  equivalence of norms for a dyadic partition.
* `TauCeti.BesovSpace.exists_norm_weightedDyadicBlocks_apply_le`,
  `TauCeti.BesovSpace.tendsto_norm_weightedDyadicBlocks_of_tendsto` and
  `TauCeti.BesovSpace.tendsto_norm_weightedDyadicBlocks_iff`: the comparison of single blocks, and
  the independence of their decay from the partition, with
  `TauCeti.BesovSpace.tendsto_norm_weightedDyadicBlocks_iff_tendsto_norm_block` for the comparison
  with the blocks that define the Besov space.
* `TauCeti.BesovSpace.exists_toDistr_eq_dyadicLowPass_and_norm_sub_le` and
  `TauCeti.BesovSpace.exists_toDistr_eq_dyadicLowPass_and_tendsto`: the low-frequency cut-offs
  `∑_{k < m} ψₖ(D) u` of a dyadic partition converge to `u` in every space `B^{s'}_{p,q'}` below
  the regularity of `u`.
* `TauCeti.BesovSpace.ofWeightedDyadicBlocks`: the synthesis map `ℓ^q(ℕ, Lᵖ) → B^s_{p,q}` of a
  dyadic family, given by the series `TauCeti.BesovSpace.hasSum_ofWeightedDyadicBlocks` and bounded
  uniformly in `p` and `q` (`TauCeti.BesovSpace.exists_norm_ofWeightedDyadicBlocks_le`).
* `TauCeti.BesovSpace.ofWeightedDyadicBlocks_weightedDyadicBlocks`: reconstruction of an element of
  `B^s_{p,q}` from its blocks.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.2 and
  Theorem 6.4.3.
* H. Triebel, *Theory of Function Spaces*, Section 2.3.2.
-/

public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory TemperedDistribution Topology
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {ψ ψ' : ℕ → E → ℝ}

namespace TauCeti

/-- The weighted comparison of the blocks of a dyadic partition and of a dyadic family, for
sequences of `Lᵖ` functions that are the weighted blocks `2^{ks} ψₖ(D) u`. -/
private theorem IsDyadicPartition.exists_smul_eq_and_norm_le (hψ : IsDyadicPartition ψ)
    (hψ' : IsDyadicFamily ψ') (s : ℝ) :
    ∃ K : ℝ, ∃ L : ℕ, 0 ≤ K ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : 𝓢'(E, F)}
      (v : ℕ → Lp F p (volume : Measure E)),
      (∀ k : ℕ, (v k : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * k) : ℝ) : ℂ) •
        fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) u) →
      ∃ v' : ℕ → Lp F p (volume : Measure E),
        (∀ j : ℕ, (v' j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
          fourierMultiplierCLM F (fun ξ ↦ (ψ' j ξ : ℂ)) u) ∧
        ∀ j : ℕ, ‖v' j‖ ≤ K * ∑ k ∈ Finset.Ico (j - L) (j + L), ‖v k‖ := by
  obtain ⟨K, L, hK, hKL⟩ :=
    hψ.exists_fourierMultiplierCLM_eq_and_two_rpow_mul_norm_le (F := F) hψ' s
  refine ⟨K, L, hK, fun {p} _ {u} v hv ↦ ?_⟩
  have h2 (j : ℕ) : (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hnorm (j : ℕ) (g : Lp F p (volume : Measure E)) :
      2 ^ (s * j) * ‖g‖ = ‖(((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • g‖ := by
    rw [norm_smul, Complex.norm_of_nonneg (by positivity)]
  -- Divide out the weights, compare the unweighted blocks, and put the weights back.
  obtain ⟨f', hf', hle⟩ := hKL (fun k : ℕ ↦ (((2 : ℝ) ^ (s * k) : ℝ) : ℂ)⁻¹ • v k) fun k ↦ by
    rw [Lp.toTemperedDistribution_smul, hv, inv_smul_smul₀ (h2 k)]
  refine ⟨fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f' j,
    fun j ↦ by rw [Lp.toTemperedDistribution_smul, hf'], fun j ↦ ?_⟩
  simpa only [hnorm, smul_inv_smul₀ (h2 _)] using hle j

/-- **Dyadic partitions control dyadic families.** If the weighted blocks `2^{js} ψⱼ(D) u` of a
tempered distribution for a dyadic partition form an element `v` of `ℓ^q(ℕ, Lᵖ)`, then so do its
weighted blocks for any dyadic family, with norm at most `C ‖v‖`. The constant `C` depends on `ψ`,
`ψ'` and `s`, but not on `1 ≤ p, q ≤ ∞` or `u`. For two dyadic partitions this is an equivalence. -/
theorem IsDyadicPartition.exists_lp_eq_smul_and_norm_le (hψ : IsDyadicPartition ψ)
    (hψ' : IsDyadicFamily ψ') (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {u : 𝓢'(E, F)}
      (v : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q),
      (∀ j : ℕ, (v j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
        fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u) →
      ∃ v' : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q,
        (∀ j : ℕ, (v' j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
          fourierMultiplierCLM F (fun ξ ↦ (ψ' j ξ : ℂ)) u) ∧ ‖v'‖ ≤ C * ‖v‖ := by
  obtain ⟨K, L, hK, hKL⟩ := hψ.exists_smul_eq_and_norm_le (F := F) hψ' s
  refine ⟨K * (2 * L), by positivity, fun {p q} _ _ {u} v hv ↦ ?_⟩
  obtain ⟨f', hf', hle⟩ := hKL (fun k ↦ v k) hv
  obtain ⟨v', hv', hv'n⟩ := lp.exists_eq_and_norm_le_of_forall_norm_le_sum_Ico_sub_add hK v hle
  exact ⟨v', fun j ↦ by rw [hv', hf'], hv'n⟩

end TauCeti

namespace TauCeti.BesovSpace

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

omit [Fact (1 ≤ q)] in
/-- The weighted blocks of `u`, with the multipliers written out. -/
private theorem coe_weightedBlocks_apply' (u : BesovSpace F φ s p q) (j : ℕ) :
    (u.weightedBlocks j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
      fourierMultiplierCLM F (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) u.toDistr := by
  rw [coe_weightedBlocks_apply, littlewoodPaleyBlock_apply]

private theorem exists_lp_eq_smul (hψ : IsDyadicFamily ψ) (u : BesovSpace F φ s p q) :
    ∃ v : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q,
      ∀ j : ℕ, (v j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
        fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u.toDistr := by
  obtain ⟨C, -, hC⟩ :=
    φ.isDyadicPartition_inhomogeneousLittlewoodPaley.exists_lp_eq_smul_and_norm_le (F := F)
      hψ s
  obtain ⟨v, hv, -⟩ := hC u.weightedBlocks (coe_weightedBlocks_apply' u)
  exact ⟨v, hv⟩

omit [Fact (1 ≤ q)] in
/-- An element of `ℓ^q(ℕ, Lᵖ)` is determined by the tempered distributions of its entries. -/
private theorem lp_ext {v w : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q}
    (h : ∀ j, (v j : 𝓢'(E, F)) = w j) : v = w :=
  lp.ext (funext fun j ↦ Lp.toTemperedDistribution_injective (h j))

/-- The linear map `u ↦ (2^{js} ψⱼ(D) u)ⱼ` from a Besov space into sequences of tempered
distributions. -/
private def weightedDyadicBlocksPi (ψ : ℕ → E → ℝ) :
    BesovSpace F φ s p q →ₗ[ℂ] (ℕ → 𝓢'(E, F)) :=
  LinearMap.pi fun j : ℕ ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
    ((fourierMultiplierCLM F fun ξ ↦ (ψ j ξ : ℂ)).toLinearMap ∘ₗ
      (toDistrCLM F φ s p q).toLinearMap)

/-- The inclusion of `ℓ^q(ℕ, Lᵖ)` into sequences of tempered distributions. -/
private def lpToDistrPi :
    lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q →ₗ[ℂ] (ℕ → 𝓢'(E, F)) :=
  LinearMap.pi fun j : ℕ ↦ (Lp.toTemperedDistributionCLM F volume p).toLinearMap ∘ₗ
    lp.evalₗ (𝕜 := ℂ) (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q j

omit [Fact (1 ≤ q)] in
private theorem lpToDistrPi_injective :
    Function.Injective (lpToDistrPi (F := F) (E := E) (p := p) (q := q)) :=
  fun _ _ h ↦ lp_ext fun j ↦ congrFun h j

private theorem weightedDyadicBlocksPi_mem_range (hψ : IsDyadicFamily ψ)
    (u : BesovSpace F φ s p q) :
    weightedDyadicBlocksPi ψ u ∈
      LinearMap.range (lpToDistrPi (F := F) (E := E) (p := p) (q := q)) :=
  (exists_lp_eq_smul hψ u).imp fun _ hv ↦
    funext fun j ↦ by simpa [weightedDyadicBlocksPi, lpToDistrPi] using hv j

/-- The weighted blocks for a dyadic family, as a linear map: the linear map
`u ↦ (2^{js} ψⱼ(D) u)ⱼ` into sequences of tempered distributions, factored through the injective
inclusion of `ℓ^q(ℕ, Lᵖ)`. -/
private def weightedDyadicBlocksₗ (hψ : IsDyadicFamily ψ) :
    BesovSpace F φ s p q →ₗ[ℂ] lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q :=
  LinearMap.codRestrictOfInjective (weightedDyadicBlocksPi ψ) lpToDistrPi lpToDistrPi_injective
    (weightedDyadicBlocksPi_mem_range hψ)

private theorem coe_weightedDyadicBlocksₗ_apply (hψ : IsDyadicFamily ψ)
    (u : BesovSpace F φ s p q) (j : ℕ) :
    (weightedDyadicBlocksₗ hψ u j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
      fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u.toDistr := by
  refine (congrFun (LinearMap.codRestrictOfInjective_comp_apply _ _ lpToDistrPi_injective
    (weightedDyadicBlocksPi_mem_range hψ) u) j).trans ?_
  simp [weightedDyadicBlocksPi]

private theorem exists_norm_weightedDyadicBlocksₗ_le (hψ : IsDyadicFamily ψ)
    (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (u : BesovSpace F φ s p q), ‖weightedDyadicBlocksₗ hψ u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    φ.isDyadicPartition_inhomogeneousLittlewoodPaley.exists_lp_eq_smul_and_norm_le (F := F)
      hψ s
  refine ⟨C, hC0, fun {p q} _ _ u ↦ ?_⟩
  obtain ⟨v, hv, hvn⟩ := hC u.weightedBlocks (coe_weightedBlocks_apply' u)
  rwa [lp_ext fun j ↦ (coe_weightedDyadicBlocksₗ_apply hψ u j).trans (hv j).symm,
    ← norm_weightedBlocks]

/-- **The blocks of a dyadic family on a Besov space:** the continuous linear map
`u ↦ (2^{js} ψⱼ(D) u)ⱼ` from `B^s_{p,q}` to `ℓ^q(ℕ, Lᵖ)`, for any smooth dyadic family `ψ`. When
`ψ` is a dyadic partition, its norm is equivalent to that of `B^s_{p,q}`
(`TauCeti.BesovSpace.exists_norm_weightedDyadicBlocks_le_and_norm_le`). -/
def weightedDyadicBlocks (hψ : IsDyadicFamily ψ) :
    BesovSpace F φ s p q →L[ℂ] lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q :=
  (weightedDyadicBlocksₗ hψ).mkContinuousOfExistsBound <| by
    obtain ⟨C, -, hC⟩ := exists_norm_weightedDyadicBlocksₗ_le (F := F) hψ φ s
    exact ⟨C, fun u ↦ hC u⟩

/-- **The weighted blocks of a dyadic family are bounded on a Besov space.** There is a constant
`C ≥ 0`, depending on the dyadic family `ψ`, on `φ` and on `s` but not on `1 ≤ p, q ≤ ∞`, such that
`‖(2^{js} ψⱼ(D) u)ⱼ‖ ≤ C ‖u‖` for all `u ∈ B^s_{p,q}`, where the blocks are measured in
`ℓ^q(ℕ, Lᵖ)`. -/
theorem exists_norm_weightedDyadicBlocks_le (hψ : IsDyadicFamily ψ) (φ : ContDiffBump (0 : E))
    (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace F φ s p q),
      ‖weightedDyadicBlocks hψ u‖ ≤ C * ‖u‖ :=
  exists_norm_weightedDyadicBlocksₗ_le hψ φ s

/-- The `j`-th entry of `TauCeti.BesovSpace.weightedDyadicBlocks` is the `Lᵖ` function
`2^{js} ψⱼ(D) u`. -/
@[simp]
theorem coe_weightedDyadicBlocks_apply (hψ : IsDyadicFamily ψ) (u : BesovSpace F φ s p q)
    (j : ℕ) :
    (weightedDyadicBlocks hψ u j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
      fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u.toDistr :=
  coe_weightedDyadicBlocksₗ_apply hψ u j

/-- The entries `2^{js} ψⱼ(D) u` characterise `TauCeti.BesovSpace.weightedDyadicBlocks`. -/
theorem weightedDyadicBlocks_eq_iff (hψ : IsDyadicFamily ψ) {u : BesovSpace F φ s p q}
    {v : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q} :
    weightedDyadicBlocks hψ u = v ↔
      ∀ j : ℕ, (v j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
        fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u.toDistr :=
  ⟨fun h j ↦ h ▸ coe_weightedDyadicBlocks_apply hψ u j,
    fun h ↦ lp_ext fun j ↦ (coe_weightedDyadicBlocks_apply hψ u j).trans (h j).symm⟩

/-- If the block `ψⱼ(D) u` is the `Lᵖ` function `f`, then the `j`-th entry of
`TauCeti.BesovSpace.weightedDyadicBlocks` has norm `2^{js} ‖f‖_p`. -/
theorem norm_weightedDyadicBlocks_apply_of_eq (hψ : IsDyadicFamily ψ) {u : BesovSpace F φ s p q}
    {j : ℕ} {f : Lp F p (volume : Measure E)}
    (hf : fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u.toDistr = f) :
    ‖weightedDyadicBlocks hψ u j‖ = 2 ^ (s * j) * ‖f‖ := by
  have h : weightedDyadicBlocks hψ u j = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f :=
    Lp.toTemperedDistribution_injective <| (coe_weightedDyadicBlocks_apply hψ u j).trans <|
      (congrArg _ hf).trans (Lp.toTemperedDistribution_smul _ f).symm
  rw [h, norm_smul, Complex.norm_of_nonneg (by positivity)]

/-- **A single block of a dyadic family on a Besov space:** the continuous linear map
`u ↦ ψⱼ(D) u` from `B^s_{p,q}` to `Lᵖ`, for any smooth dyadic family `ψ`. It is the `j`-th entry of
`TauCeti.BesovSpace.weightedDyadicBlocks` without its weight `2^{js}`. -/
def dyadicBlock (hψ : IsDyadicFamily ψ) (j : ℕ) :
    BesovSpace F φ s p q →L[ℂ] Lp F p (volume : Measure E) :=
  (((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹ •
    (lp.evalCLM ℂ (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q j ∘L weightedDyadicBlocks hψ)

/-- The `Lᵖ` function `TauCeti.BesovSpace.dyadicBlock hψ j u` is the block `ψⱼ(D) u`. -/
@[simp]
theorem coe_dyadicBlock (hψ : IsDyadicFamily ψ) (j : ℕ) (u : BesovSpace F φ s p q) :
    (dyadicBlock hψ j u : 𝓢'(E, F)) = fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u.toDistr := by
  have h : dyadicBlock hψ j u =
      (((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹ • weightedDyadicBlocks hψ u j := by simp [dyadicBlock]
  rw [h, Lp.toTemperedDistribution_smul, coe_weightedDyadicBlocks_apply,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (by positivity))]

/-- The `j`-th entry of `TauCeti.BesovSpace.weightedDyadicBlocks` is the block `ψⱼ(D) u` weighted
by `2^{js}`. -/
theorem weightedDyadicBlocks_apply (hψ : IsDyadicFamily ψ) (u : BesovSpace F φ s p q) (j : ℕ) :
    weightedDyadicBlocks hψ u j = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • dyadicBlock hψ j u := by
  have h : (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  simp [dyadicBlock, smul_inv_smul₀ h]

/-- The Fourier transform of `ψⱼ(D) u` vanishes outside the closed support of `ψⱼ`. -/
theorem isVanishingOn_fourier_dyadicBlock (hψ : IsDyadicFamily ψ) (u : BesovSpace F φ s p q)
    (j : ℕ) :
    IsVanishingOn (𝓕 (dyadicBlock hψ j u : 𝓢'(E, F)) : 𝓢'(E, F)) (tsupport (ψ j))ᶜ := by
  rw [coe_dyadicBlock]
  exact isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ by
    rw [image_eq_zero_of_notMem_tsupport hξ, Complex.ofReal_zero]) _

/-- The entries of `TauCeti.BesovSpace.weightedDyadicBlocks` have norm `2^{js} ‖ψⱼ(D) u‖_p`. -/
theorem norm_weightedDyadicBlocks_apply (hψ : IsDyadicFamily ψ) (u : BesovSpace F φ s p q)
    (j : ℕ) : ‖weightedDyadicBlocks hψ u j‖ = 2 ^ (s * j) * ‖dyadicBlock hψ j u‖ := by
  rw [weightedDyadicBlocks_apply, norm_smul, Complex.norm_of_nonneg (by positivity)]

/-- Elements of two Besov spaces with the same tempered distribution have the same blocks. -/
theorem dyadicBlock_eq_of_toDistr_eq (hψ : IsDyadicFamily ψ) {φ' : ContDiffBump (0 : E)} {s' : ℝ}
    {q' : ℝ≥0∞} [Fact (1 ≤ q')] {u : BesovSpace F φ s p q} {v : BesovSpace F φ' s' p q'}
    (h : u.toDistr = v.toDistr) (j : ℕ) : dyadicBlock hψ j u = dyadicBlock hψ j v :=
  Lp.toTemperedDistribution_injective <| (coe_dyadicBlock hψ j u).trans <|
    h ▸ (coe_dyadicBlock hψ j v).symm

/-- For the Littlewood–Paley partition of the bump function that defines the Besov space, the blocks
are `TauCeti.BesovSpace.block`. -/
@[simp]
theorem dyadicBlock_inhomogeneousLittlewoodPaley (j : ℕ) (u : BesovSpace F φ s p q) :
    dyadicBlock φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily j u =
      u.block j :=
  Lp.toTemperedDistribution_injective <| (coe_dyadicBlock _ j u).trans <|
    (littlewoodPaleyBlock_apply φ j u.toDistr).symm.trans (u.coe_block j).symm

/-- **The low-frequency cut-off of a dyadic family on a Besov space:** the continuous linear map
`u ↦ ∑_{k < m} ψₖ(D) u` from `B^s_{p,q}` to `Lᵖ`. -/
def dyadicLowPass (hψ : IsDyadicFamily ψ) (m : ℕ) :
    BesovSpace F φ s p q →L[ℂ] Lp F p (volume : Measure E) :=
  ∑ k ∈ Finset.range m, dyadicBlock hψ k

/-- Unfolding `TauCeti.BesovSpace.dyadicLowPass`. -/
theorem dyadicLowPass_apply (hψ : IsDyadicFamily ψ) (m : ℕ) (u : BesovSpace F φ s p q) :
    dyadicLowPass hψ m u = ∑ k ∈ Finset.range m, dyadicBlock hψ k u := by
  simp [dyadicLowPass]

/-- The `Lᵖ` function `TauCeti.BesovSpace.dyadicLowPass hψ m u` is `∑_{k < m} ψₖ(D) u`. -/
@[simp]
theorem coe_dyadicLowPass (hψ : IsDyadicFamily ψ) (m : ℕ) (u : BesovSpace F φ s p q) :
    (dyadicLowPass hψ m u : 𝓢'(E, F)) =
      ∑ k ∈ Finset.range m, fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) u.toDistr := by
  simp [dyadicLowPass_apply, Lp.toTemperedDistribution_sum]

/-- Elements of two Besov spaces with the same tempered distribution have the same low-frequency
cut-offs. -/
theorem dyadicLowPass_eq_of_toDistr_eq (hψ : IsDyadicFamily ψ) {φ' : ContDiffBump (0 : E)} {s' : ℝ}
    {q' : ℝ≥0∞} [Fact (1 ≤ q')] {u : BesovSpace F φ s p q} {v : BesovSpace F φ' s' p q'}
    (h : u.toDistr = v.toDistr) (m : ℕ) : dyadicLowPass hψ m u = dyadicLowPass hψ m v := by
  simp only [dyadicLowPass_apply, dyadicBlock_eq_of_toDistr_eq hψ h]

/-- The low-frequency cut-off with no blocks is zero. -/
@[simp]
theorem dyadicLowPass_zero_right (hψ : IsDyadicFamily ψ) :
    dyadicLowPass hψ 0 = (0 : BesovSpace F φ s p q →L[ℂ] Lp F p (volume : Measure E)) := by
  simp [dyadicLowPass]

/-- The low-frequency cut-off `∑_{k < m + 1} ψₖ(D)` adds the block `ψₘ(D)` to `∑_{k < m} ψₖ(D)`. -/
theorem dyadicLowPass_succ (hψ : IsDyadicFamily ψ) (m : ℕ) :
    dyadicLowPass hψ (m + 1) =
      (dyadicLowPass hψ m + dyadicBlock hψ m : BesovSpace F φ s p q →L[ℂ] Lp F p volume) := by
  simp [dyadicLowPass, Finset.sum_range_succ]

/-- **The cut-offs of a dyadic family only see the low frequencies.** There is `L`, depending only
on `ψ` and `φ`, such that for `m ≤ j` the cut-off `∑_{i < m} ψᵢ(D) u` is unchanged if `u` is
replaced by its cut-off `S_{j+L} u` for the bump function `φ`. -/
theorem exists_coe_dyadicLowPass_eq_sum (hψ : IsDyadicFamily ψ) (φ : ContDiffBump (0 : E)) :
    ∃ L : ℕ, ∀ {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace F φ s p q)
      (m j : ℕ), m ≤ j → (dyadicLowPass hψ m u : 𝓢'(E, F)) = ∑ i ∈ Finset.range m,
        fourierMultiplierCLM F (fun ξ ↦ (ψ i ξ : ℂ)) (u.lowPass (j + L) : 𝓢'(E, F)) := by
  obtain ⟨L, hL⟩ := φ.isDyadicPartition_inhomogeneousLittlewoodPaley
    |>.exists_fourierMultiplierCLM_sum_range_eq (F := F) hψ
  refine ⟨L, fun u m j hmj ↦ ?_⟩
  rw [coe_dyadicLowPass, coe_lowPass, littlewoodPaleyLowPass_apply]
  simp only [littlewoodPaleyBlock_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ((hL i _ ?_ u.toDistr).1).symm
  rw [Finset.mem_range] at hi
  omega

/-- **The cut-offs of the bump function absorb those of a dyadic family.** If `y` is an element of a
Besov space whose tempered distribution is the cut-off `∑_{k < m} ψₖ(D) u`, then its cut-offs
`S_n y` for the bump function `φ` are equal to that cut-off for all large `n`. -/
theorem eventually_lowPass_eq_dyadicLowPass (hψ : IsDyadicFamily ψ)
    {φ : ContDiffBump (0 : E)} {s s' : ℝ} {p q q' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : BesovSpace F φ s p q) (m : ℕ) {y : BesovSpace F φ s' p q'}
    (hy : y.toDistr = (dyadicLowPass hψ m u : 𝓢'(E, F))) :
    ∀ᶠ n in atTop, y.lowPass n = dyadicLowPass hψ m u := by
  obtain ⟨L, hL⟩ := φ.isDyadicPartition_inhomogeneousLittlewoodPaley
    |>.exists_fourierMultiplierCLM_sum_range_eq (F := F) hψ
  filter_upwards [eventually_ge_atTop (m + L)] with n hn
  refine Lp.toTemperedDistribution_injective <|
    ((y.coe_lowPass n).trans ?_).trans (coe_dyadicLowPass hψ m u).symm
  rw [hy, coe_dyadicLowPass, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  simpa only [littlewoodPaleyLowPass_apply, littlewoodPaleyBlock_apply] using
    (hL k n (by omega) u.toDistr).2

/-- For the Littlewood–Paley partition of the bump function that defines the Besov space, the
low-frequency cut-offs are `TauCeti.BesovSpace.lowPass`. -/
@[simp]
theorem dyadicLowPass_inhomogeneousLittlewoodPaley (m : ℕ) (u : BesovSpace F φ s p q) :
    dyadicLowPass φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily m u =
      u.lowPass m := by
  simp [dyadicLowPass_apply, lowPass_eq_sum]

/-- For the Littlewood–Paley partition of the bump function that defines the Besov space, the blocks
are `TauCeti.BesovSpace.weightedBlocks`. -/
@[simp]
theorem weightedDyadicBlocks_inhomogeneousLittlewoodPaley (u : BesovSpace F φ s p q) :
    weightedDyadicBlocks φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily u =
      u.weightedBlocks :=
  (weightedDyadicBlocks_eq_iff _).2 (coe_weightedBlocks_apply' u)

/-- **Every smooth dyadic partition defines the Besov norm.** There is a constant `C`, depending on
the dyadic partition `ψ`, on `φ` and on `s` but not on `1 ≤ p, q ≤ ∞`, such that
`‖(2^{js} ψⱼ(D) u)ⱼ‖ ≤ C ‖u‖` and `‖u‖ ≤ C ‖(2^{js} ψⱼ(D) u)ⱼ‖` for all `u ∈ B^s_{p,q}`, where the
blocks are measured in `ℓ^q(ℕ, Lᵖ)`. -/
theorem exists_norm_weightedDyadicBlocks_le_and_norm_le (hψ : IsDyadicPartition ψ)
    (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace F φ s p q),
      ‖weightedDyadicBlocks hψ.toIsDyadicFamily u‖ ≤ C * ‖u‖ ∧
        ‖u‖ ≤ C * ‖weightedDyadicBlocks hψ.toIsDyadicFamily u‖ := by
  obtain ⟨C₁, h₁, hC₁⟩ := exists_norm_weightedDyadicBlocks_le (F := F) hψ.toIsDyadicFamily φ s
  obtain ⟨C₂, -, hC₂⟩ := hψ.exists_lp_eq_smul_and_norm_le (F := F)
    φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily s
  refine ⟨max C₁ C₂, le_max_of_le_left h₁, fun {p q} _ _ u ↦
    ⟨(hC₁ u).trans (by gcongr; exact le_max_left _ _), ?_⟩⟩
  obtain ⟨v, hv, hvn⟩ :=
    hC₂ (weightedDyadicBlocks hψ.toIsDyadicFamily u) (coe_weightedDyadicBlocks_apply _ u)
  rw [← norm_weightedBlocks, ← weightedDyadicBlocks_inhomogeneousLittlewoodPaley,
    (weightedDyadicBlocks_eq_iff _).2 hv]
  exact hvn.trans (by gcongr; exact le_max_right _ _)

/-- **The blocks of a dyadic partition control those of a dyadic family, entry by entry.** The norm
of the `j`-th weighted block of `u ∈ B^s_{p,q}` for `ψ'` is at most a constant times the sum of the
norms of its weighted blocks for `ψ` with index in `[j - L, j + L)`. The constants do not depend on
`p`, `q`, `u` or `j`. -/
theorem exists_norm_weightedDyadicBlocks_apply_le (hψ : IsDyadicPartition ψ)
    (hψ' : IsDyadicFamily ψ') (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ K : ℝ, ∃ L : ℕ, 0 ≤ K ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (u : BesovSpace F φ s p q) (j : ℕ), ‖weightedDyadicBlocks hψ' u j‖ ≤
        K * ∑ k ∈ Finset.Ico (j - L) (j + L), ‖weightedDyadicBlocks hψ.toIsDyadicFamily u k‖ := by
  obtain ⟨K, L, hK, hKL⟩ := hψ.exists_smul_eq_and_norm_le (F := F) hψ' s
  refine ⟨K, L, hK, fun {p q} _ _ u j ↦ ?_⟩
  obtain ⟨f', hf', hle⟩ := hKL (fun k ↦ weightedDyadicBlocks hψ.toIsDyadicFamily u k)
    (coe_weightedDyadicBlocks_apply _ u)
  rw [show weightedDyadicBlocks hψ' u j = f' j from Lp.toTemperedDistribution_injective <|
    (coe_weightedDyadicBlocks_apply hψ' u j).trans (hf' j).symm]
  exact hle j

/-- **Decay of the weighted blocks passes from a dyadic partition to a dyadic family:** if
`2^{js} ‖ψⱼ(D) u‖_p` tends to `0` as `j → ∞` for a smooth dyadic partition `ψ`, then so does
`2^{js} ‖ψ'ⱼ(D) u‖_p` for any smooth dyadic family `ψ'`. -/
theorem tendsto_norm_weightedDyadicBlocks_of_tendsto (hψ : IsDyadicPartition ψ)
    (hψ' : IsDyadicFamily ψ') {u : BesovSpace F φ s p q}
    (h : Tendsto (fun j ↦ ‖weightedDyadicBlocks hψ.toIsDyadicFamily u j‖) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ‖weightedDyadicBlocks hψ' u j‖) atTop (𝓝 0) := by
  obtain ⟨K, L, -, hKL⟩ := exists_norm_weightedDyadicBlocks_apply_le (F := F) hψ hψ' φ s
  refine squeeze_zero (fun j ↦ norm_nonneg _) (hKL u) ?_
  simpa using (h.sum_Ico_sub_add L).const_mul K

/-- **Decay of the weighted blocks does not depend on the dyadic partition:** `2^{js} ‖ψⱼ(D) u‖_p`
tends to `0` as `j → ∞` for one smooth dyadic partition exactly when it does for any other one. -/
theorem tendsto_norm_weightedDyadicBlocks_iff (hψ : IsDyadicPartition ψ)
    (hψ' : IsDyadicPartition ψ') {u : BesovSpace F φ s p q} :
    Tendsto (fun j ↦ ‖weightedDyadicBlocks hψ.toIsDyadicFamily u j‖) atTop (𝓝 0) ↔
      Tendsto (fun j ↦ ‖weightedDyadicBlocks hψ'.toIsDyadicFamily u j‖) atTop (𝓝 0) :=
  ⟨tendsto_norm_weightedDyadicBlocks_of_tendsto hψ hψ'.toIsDyadicFamily,
    tendsto_norm_weightedDyadicBlocks_of_tendsto hψ' hψ.toIsDyadicFamily⟩

/-- For any smooth dyadic partition `ψ`, `2^{js} ‖ψⱼ(D) u‖_p` tends to `0` as `j → ∞` exactly when
`2^{js} ‖Δⱼ u‖_p` does, for the Littlewood–Paley blocks `Δⱼ u` that define the Besov space. -/
theorem tendsto_norm_weightedDyadicBlocks_iff_tendsto_norm_block (hψ : IsDyadicPartition ψ)
    {u : BesovSpace F φ s p q} :
    Tendsto (fun j ↦ ‖weightedDyadicBlocks hψ.toIsDyadicFamily u j‖) atTop (𝓝 0) ↔
      Tendsto (fun j : ℕ ↦ 2 ^ (s * j) * ‖u.block j‖) atTop (𝓝 0) := by
  rw [tendsto_norm_weightedDyadicBlocks_iff hψ φ.isDyadicPartition_inhomogeneousLittlewoodPaley]
  simp only [weightedDyadicBlocks_inhomogeneousLittlewoodPaley, norm_weightedBlocks_apply]

/-- For `s' < s`, the weighted blocks `2^{s' j} ‖ψⱼ(D) u‖` of index `j ≥ m` of `u ∈ B^s_{p,q}` are
dominated by an `ℓ^{q'}` sequence of norm at most `K (1 - ρ)⁻¹ ρ^m ‖u‖`, where `ρ = 2^{s' - s}`:
the geometric sequence `ρ^j K ‖u‖` from the index `m` on. -/
private theorem exists_lp_two_rpow_mul_norm_dyadicBlock_le (hψ : IsDyadicFamily ψ)
    (φ : ContDiffBump (0 : E)) {s s' : ℝ} (hs : s' < s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p q q' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
      (u : BesovSpace F φ s p q) (m : ℕ), ∃ c : lp (fun _ : ℕ ↦ ℝ) q',
        (∀ j : ℕ, 2 ^ (s' * j) * ‖if j < m then 0 else dyadicBlock hψ j u‖ ≤ c j) ∧
        ‖c‖ ≤ K * (1 - 2 ^ (s' - s))⁻¹ * (2 ^ (s' - s)) ^ m * ‖u‖ := by
  obtain ⟨K, hK, hKu⟩ := exists_norm_weightedDyadicBlocks_le (F := F) hψ φ s
  refine ⟨K, hK, fun {p q q'} _ _ _ u m ↦ ?_⟩
  set ρ : ℝ := 2 ^ (s' - s)
  have _ : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  -- The geometric sequence `ρ^m K ‖u‖ ρ^i`, moved `m` places to the right.
  let g : lp (fun _ : ℕ ↦ ℝ) q' := ⟨fun i ↦ ρ ^ m * (K * ‖u‖) * ρ ^ i,
    Memℓp.of_norm_le_geometric hρ1 (fun _ ↦ (Real.norm_of_nonneg (by positivity)).le)
      (zero_lt_one.trans_le Fact.out).ne'⟩
  have hinj : {j : ℕ | m ≤ j}.InjOn fun j ↦ j - m := fun a ha b hb h ↦ by
    simp only [Set.mem_ofPred_eq] at ha hb h
    omega
  let c : lp (fun _ : ℕ ↦ ℝ) q' :=
    ⟨{j | m ≤ j}.indicator (g ∘ fun j ↦ j - m), (lp.memℓp g).indicator_comp hinj⟩
  -- The entries of `g` and `c`, sequences built with the anonymous constructor of `lp`.
  have hg_apply (i : ℕ) : g i = ρ ^ m * (K * ‖u‖) * ρ ^ i := rfl
  have hc_apply (j : ℕ) : c j = {j | m ≤ j}.indicator (g ∘ fun j ↦ j - m) j := rfl
  refine ⟨c, fun j ↦ ?_, ?_⟩
  · rw [hc_apply]
    split_ifs with hj
    · rw [norm_zero, mul_zero, Set.indicator_of_notMem (by simpa using hj)]
    have h1 : 2 ^ (s * j) * ‖dyadicBlock hψ j u‖ ≤ K * ‖u‖ := by
      rw [← norm_weightedDyadicBlocks_apply]
      exact (lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' _ j).trans (hKu u)
    rw [Set.indicator_of_mem (show j ∈ {j | m ≤ j} from not_lt.1 hj), Function.comp_apply,
      hg_apply]
    calc 2 ^ (s' * j) * ‖dyadicBlock hψ j u‖ = ρ ^ j * (2 ^ (s * j) * ‖dyadicBlock hψ j u‖) := by
          rw [← mul_assoc, ← Real.rpow_natCast ρ, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_add two_pos]
          ring_nf
      _ ≤ ρ ^ j * (K * ‖u‖) := by gcongr
      _ = ρ ^ m * (K * ‖u‖) * ρ ^ (j - m) := by
          rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' (not_lt.1 hj)]
  · refine (lp.norm_le_of_forall_eq_indicator_comp hinj hc_apply).trans <|
      (lp.norm_le_of_norm_le_geometric hρ1 fun i ↦ by
        rw [hg_apply]
        exact (Real.norm_of_nonneg (by positivity)).le).trans_eq (by ring)

/-- **The low-frequency cut-offs of a dyadic partition converge in the Besov scale.** Let `ψ` be a
smooth dyadic partition and `s' < s`. There is `C ≥ 0`, depending only on `ψ`, `φ`, `s` and `s'`,
such that, for `u ∈ B^s_{p,q}` and every fine index `q'`, the cut-off `∑_{k < m} ψₖ(D) u` is an
element of `B^{s'}_{p,q'}` at distance at most `C 2^{-(s - s') m} ‖u‖` from `u`. -/
theorem exists_toDistr_eq_dyadicLowPass_and_norm_sub_le (hψ : IsDyadicPartition ψ)
    (φ : ContDiffBump (0 : E)) {s s' : ℝ} (hs : s' < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q q' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
      (u : BesovSpace F φ s p q) (m : ℕ), ∃ y : BesovSpace F φ s' p q',
        y.toDistr = (dyadicLowPass hψ.toIsDyadicFamily m u : 𝓢'(E, F)) ∧
        ‖y - inclusionOfLT F φ p q q' hs u‖ ≤ C * (2 ^ (s' - s)) ^ m * ‖u‖ := by
  obtain ⟨L, hL⟩ := hψ.toIsDyadicFamily.exists_fourierMultiplierCLM_fourierMultiplierCLM_eq_zero
    (F := F) φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily
  obtain ⟨C, hC, hsum⟩ :=
    exists_hasSum_toDistr_and_norm_le_of_littlewoodPaleyBlock_eq_zero (F := F) φ s' L
  obtain ⟨K, hK, hKc⟩ :=
    exists_lp_two_rpow_mul_norm_dyadicBlock_le (F := F) hψ.toIsDyadicFamily φ hs
  have _ : 0 ≤ (1 - (2 : ℝ) ^ (s' - s))⁻¹ := inv_nonneg.2 (sub_nonneg.2
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)).le)
  refine ⟨C * (K * (1 - 2 ^ (s' - s))⁻¹), by positivity, fun {p q q'} _ _ _ u m ↦ ?_⟩
  -- The blocks of index at least `m` add up to `u - ∑_{k < m} ψₖ(D) u`, and are small in `B^{s'}`.
  obtain ⟨c, hc, hcn⟩ := hKc (q' := q') u m
  obtain ⟨v, hv, hvn⟩ := hsum (q := q')
    (fun j ↦ if j < m then 0 else dyadicBlock hψ.toIsDyadicFamily j u) c (fun j k hjk ↦ by
      split_ifs with hj
      · simp
      · rw [coe_dyadicBlock, littlewoodPaleyBlock_apply]
        exact hL j k hjk _) hc
  refine ⟨inclusionOfLT F φ p q q' hs u - v, ?_, ?_⟩
  · have h1 := (hψ.hasSum_fourierMultiplierCLM u.toDistr).sub hv
    rw [toDistr_sub, toDistr_inclusionOfLT, coe_dyadicLowPass]
    rw [h1.unique (hasSum_sum_of_ne_finset_zero (s := Finset.range m) fun j hj ↦ ?_)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_left (Finset.mem_range.1 hj), Lp.toTemperedDistribution_zero, sub_zero]
    · rw [ite_eq_right (fun h ↦ hj (Finset.mem_range.2 h)), coe_dyadicBlock, sub_self]
  · rw [sub_sub_cancel_left, norm_neg]
    exact hvn.trans ((mul_le_mul_of_nonneg_left hcn hC).trans_eq (by ring))

/-- **Convergence of the low-frequency cut-offs of a dyadic partition.** For `s' < s`,
`u ∈ B^s_{p,q}` and every fine index `q'`, the cut-offs `∑_{k < m} ψₖ(D) u` of a smooth dyadic
partition `ψ` are elements of `B^{s'}_{p,q'}` that converge to `u` in norm. -/
theorem exists_toDistr_eq_dyadicLowPass_and_tendsto (hψ : IsDyadicPartition ψ)
    {s s' : ℝ} (hs : s' < s) {q' : ℝ≥0∞} [Fact (1 ≤ q')] (u : BesovSpace F φ s p q) :
    ∃ y : ℕ → BesovSpace F φ s' p q',
      (∀ m, (y m).toDistr = (dyadicLowPass hψ.toIsDyadicFamily m u : 𝓢'(E, F))) ∧
      Tendsto y atTop (𝓝 (inclusionOfLT F φ p q q' hs u)) := by
  obtain ⟨C, -, hC⟩ := exists_toDistr_eq_dyadicLowPass_and_norm_sub_le (F := F) hψ φ hs
  choose y hy hyn using hC (q' := q') u
  refine ⟨y, hy, tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ norm_nonneg _) hyn ?_⟩
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith : s' - s < 0))).const_mul
      C).mul_const ‖u‖

/-! ### Synthesis from the blocks -/

section Synthesis

variable {Ψ : ℕ → E → ℝ}

/-- For every `b` in `ℓ^q(ℕ, Lᵖ)`, the series `∑ⱼ Ψⱼ(D) (2^{-js} bⱼ)` converges in `𝓢'(E, F)` to an
element of `B^s_{p,q}` of norm at most `C ‖b‖`, with `C` independent of `p` and `q`. This is
`TauCeti.BesovSpace.exists_hasSum_toDistr_and_norm_le_of_littlewoodPaleyBlock_eq_zero` for the
`Lᵖ` functions `Ψⱼ(D) (2^{-js} bⱼ)`. -/
private theorem exists_hasSum_fourierMultiplierCLM_smul_and_norm_le (hΨ : IsDyadicFamily Ψ)
    (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (b : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q),
      ∃ v : BesovSpace F φ s p q,
        HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (Ψ j ξ : ℂ))
          (((((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹ • b j : Lp F p (volume : Measure E)) : 𝓢'(E, F)))
          v.toDistr ∧ ‖v‖ ≤ C * ‖b‖ := by
  obtain ⟨L, hL⟩ := hΨ.exists_fourierMultiplierCLM_fourierMultiplierCLM_eq_zero (F := F)
    φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily
  simp only [← littlewoodPaleyBlock_apply] at hL
  obtain ⟨C, hC0, hC⟩ :=
    exists_hasSum_toDistr_and_norm_le_of_littlewoodPaleyBlock_eq_zero (F := F) φ s L
  obtain ⟨C₁, hC₁⟩ := hΨ.exists_fourierMultiplierCLM_eq_and_norm_le (F := F)
  refine ⟨C * max C₁ 0, by positivity, fun {p q} _ _ b ↦ ?_⟩
  set a : ℕ → Lp F p (volume : Measure E) := fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹ • b j
  have ha (j : ℕ) : (2 : ℝ) ^ (s * j) * ‖a j‖ = ‖b j‖ := by
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg (by positivity),
      mul_inv_cancel_left₀ (by positivity)]
  -- The terms of the series are the `Lᵖ` functions `hⱼ = Ψⱼ(D) aⱼ`.
  choose h hh hhn using fun j ↦ hC₁ (p := p) j (a j)
  have hhw (j : ℕ) : 2 ^ (s * j) * ‖h j‖ ≤ (max C₁ 0 • lp.toNorm b) j := by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.coe_toNorm, ← ha, mul_left_comm]
    gcongr
    exact (hhn j).trans (by gcongr; exact le_max_left _ _)
  obtain ⟨v, hv, hvn⟩ :=
    hC h (max C₁ 0 • lp.toNorm b) (fun j k hjk ↦ hh j ▸ hL j k hjk _) hhw
  refine ⟨v, hv.congr_fun fun j ↦ hh j, hvn.trans_eq ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (le_max_right _ _), lp.norm_toNorm, mul_assoc]

variable (F φ s p q) in
/-- **Synthesis from a dyadic family.** For every smooth dyadic family `Ψ`, the continuous linear
map `b ↦ ∑ⱼ Ψⱼ(D) (2^{-js} bⱼ)` from `ℓ^q(ℕ, Lᵖ)` to `B^s_{p,q}`. The series converges in `𝓢'(E, F)`
(`TauCeti.BesovSpace.hasSum_ofWeightedDyadicBlocks`). If `Ψⱼ ψⱼ = ψⱼ` for a dyadic partition `ψ`, it
is a left inverse of `TauCeti.BesovSpace.weightedDyadicBlocks`
(`TauCeti.BesovSpace.ofWeightedDyadicBlocks_weightedDyadicBlocks`). -/
def ofWeightedDyadicBlocks (hΨ : IsDyadicFamily Ψ) :
    lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q →L[ℂ] BesovSpace F φ s p q :=
  .ofTendstoOfInjective (toDistrCLM F φ s p q) toDistrCLM_injective (l := atTop)
    (fun t ↦ ∑ j ∈ t, (fourierMultiplierCLM F (fun ξ ↦ (Ψ j ξ : ℂ)) ∘L
      Lp.toTemperedDistributionCLM F volume p ∘L
      ((((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹ •
        lp.evalCLM ℂ (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q j) :
        lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q →ₗ[ℂ] 𝓢'(E, F)))
    fun b ↦ ((exists_hasSum_fourierMultiplierCLM_smul_and_norm_le (F := F) hΨ φ s).choose_spec.2
      b).imp fun _ hv ↦ ⟨by
        -- An unconditional sum is the `atTop` limit of the partial sums over finsets.
        have h := hv.1
        rw [HasSum, SummationFilter.unconditional_filter] at h
        rw [toDistrCLM_apply]
        exact h.congr fun t ↦ by simp, hv.2⟩

/-- **The synthesis series.** The tempered distribution of
`TauCeti.BesovSpace.ofWeightedDyadicBlocks F φ s p q hΨ b` is the unconditional sum
`∑ⱼ Ψⱼ(D) (2^{-js} bⱼ)` in `𝓢'(E, F)`. -/
theorem hasSum_ofWeightedDyadicBlocks (hΨ : IsDyadicFamily Ψ)
    (b : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q) :
    HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (Ψ j ξ : ℂ))
      (((((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹ • b j : Lp F p (volume : Measure E)) : 𝓢'(E, F)))
      (ofWeightedDyadicBlocks F φ s p q hΨ b).toDistr := by
  -- An unconditional sum is the `atTop` limit of the partial sums over finsets.
  rw [← toDistrCLM_apply, HasSum, SummationFilter.unconditional_filter]
  exact (ContinuousLinearMap.tendsto_ofTendstoOfInjective _ _ _ _ b).congr fun t ↦ by simp

/-- **Synthesis is bounded uniformly in `p` and `q`:** the operator norm of
`TauCeti.BesovSpace.ofWeightedDyadicBlocks` is at most a constant depending only on the dyadic
family `Ψ`, on `φ` and on `s`. -/
theorem exists_norm_ofWeightedDyadicBlocks_le (hΨ : IsDyadicFamily Ψ) (φ : ContDiffBump (0 : E))
    (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (b : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q),
      ‖ofWeightedDyadicBlocks F φ s p q hΨ b‖ ≤ C * ‖b‖ :=
  ⟨(exists_hasSum_fourierMultiplierCLM_smul_and_norm_le (F := F) hΨ φ s).choose,
    (exists_hasSum_fourierMultiplierCLM_smul_and_norm_le (F := F) hΨ φ s).choose_spec.1,
    fun _ ↦ ContinuousLinearMap.norm_ofTendstoOfInjective_apply_le _ _ _ _ _⟩

/-- **Reconstruction in Besov spaces** (Bergh–Löfström, Theorem 6.4.3). If the dyadic family `Ψ`
satisfies `Ψⱼ ψⱼ = ψⱼ` for a dyadic partition `ψ`, then synthesis with `Ψ` recovers every element of
`B^s_{p,q}` from its weighted blocks for `ψ`. Such a `Ψ` exists for every `ψ`
(`TauCeti.IsDyadicPartition.exists_isDyadicFamily_mul_eq`). -/
theorem ofWeightedDyadicBlocks_weightedDyadicBlocks (hΨ : IsDyadicFamily Ψ)
    (hψ : IsDyadicPartition ψ) (h : ∀ j ξ, Ψ j ξ * ψ j ξ = ψ j ξ) (u : BesovSpace F φ s p q) :
    ofWeightedDyadicBlocks F φ s p q hΨ (weightedDyadicBlocks hψ.toIsDyadicFamily u) = u := by
  refine ext ((hasSum_ofWeightedDyadicBlocks hΨ _).unique
    ((hψ.hasSum_fourierMultiplierCLM u.toDistr).congr_fun fun j ↦ ?_))
  rw [Lp.toTemperedDistribution_smul, coe_weightedDyadicBlocks_apply,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (by positivity)),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (hψ.hasTemperateGrowth_ofReal j)
      (hΨ.hasTemperateGrowth_ofReal j)]
  congr 2
  funext ξ
  rw [Pi.mul_apply, mul_comm, ← Complex.ofReal_mul, h]

omit [Fact (1 ≤ q)] in
/-- The synthesis of a sequence depends, as a tempered distribution, only on the unweighted entries
`2^{-js} bⱼ`, and not on the smoothness `s`, the fine index `q` or the bump function. -/
theorem toDistr_ofWeightedDyadicBlocks_eq_of_forall (hΨ : IsDyadicFamily Ψ)
    {φ' : ContDiffBump (0 : E)} {s₀ s₁ : ℝ} {q₀ q₁ : ℝ≥0∞} [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    {b₀ : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q₀}
    {b₁ : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q₁}
    (h : ∀ j : ℕ, (((2 : ℝ) ^ (s₀ * j) : ℝ) : ℂ)⁻¹ • b₀ j =
      (((2 : ℝ) ^ (s₁ * j) : ℝ) : ℂ)⁻¹ • b₁ j) :
    (ofWeightedDyadicBlocks F φ s₀ p q₀ hΨ b₀).toDistr =
      (ofWeightedDyadicBlocks F φ' s₁ p q₁ hΨ b₁).toDistr :=
  (hasSum_ofWeightedDyadicBlocks hΨ b₀).unique <|
    (hasSum_ofWeightedDyadicBlocks hΨ b₁).congr_fun fun j ↦ by rw [← h j]

end Synthesis

end TauCeti.BesovSpace

namespace TemperedDistribution

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Besov membership through any dyadic partition.** For every smooth dyadic partition `ψ`, a
tempered distribution `u` lies in `B^s_{p,q}` exactly when its blocks `ψⱼ(D) u` are `Lᵖ` functions
`fⱼ` and the sequence `2^{js} ‖fⱼ‖_p` lies in `ℓ^q`. -/
theorem memBesov_iff_of_isDyadicPartition (hψ : TauCeti.IsDyadicPartition ψ) {u : 𝓢'(E, F)} :
    u.MemBesov φ s p q ↔ ∃ f : ℕ → Lp F p (volume : Measure E),
      (∀ j, fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u = f j) ∧
        Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ‖f j‖) q := by
  -- One implication, between two arbitrary partitions.
  have key {ψ ψ' : ℕ → E → ℝ} (hψ : TauCeti.IsDyadicPartition ψ)
      (hψ' : TauCeti.IsDyadicPartition ψ') :
      (∃ f : ℕ → Lp F p (volume : Measure E),
        (∀ j, fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u = f j) ∧
          Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ‖f j‖) q) →
      ∃ f : ℕ → Lp F p (volume : Measure E),
        (∀ j, fourierMultiplierCLM F (fun ξ ↦ (ψ' j ξ : ℂ)) u = f j) ∧
          Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ‖f j‖) q := by
    rintro ⟨f, hf, hmem⟩
    obtain ⟨K, L, -, hKL⟩ :=
      hψ.exists_fourierMultiplierCLM_eq_and_two_rpow_mul_norm_le (F := F) hψ'.toIsDyadicFamily s
    obtain ⟨f', hf', hle⟩ := hKL f hf
    refine ⟨f', hf', ((hmem.sum_Ico_sub_add L).const_mul K).mono fun j ↦ ?_⟩
    rw [Real.norm_of_nonneg (by positivity)]
    exact hle j
  have hφ := φ.isDyadicPartition_inhomogeneousLittlewoodPaley
  rw [memBesov_iff]
  simp_rw [littlewoodPaleyBlock_apply]
  exact ⟨key hφ hψ, key hψ hφ⟩

end TemperedDistribution
