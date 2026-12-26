/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicPartition
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Reindex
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

## Main declarations

* `TauCeti.IsDyadicPartition.exists_lp_eq_smul_and_norm_le`: the weighted blocks of a tempered
  distribution for two dyadic partitions have comparable `ℓ^q(Lᵖ)` norms.
* `TemperedDistribution.memBesov_iff_of_isDyadicPartition`: membership in `B^s_{p,q}` is read off
  from the blocks of any dyadic partition.
* `TauCeti.BesovSpace.weightedDyadicBlocks`: the weighted blocks `(2^{js} ψⱼ(D) u)ⱼ` as a
  continuous linear map `B^s_{p,q} → ℓ^q(ℕ, Lᵖ)`.
* `TauCeti.BesovSpace.exists_norm_weightedDyadicBlocks_le_and_norm_le`: the equivalence of norms.
* `TauCeti.BesovSpace.exists_norm_weightedDyadicBlocks_apply_le` and
  `TauCeti.BesovSpace.tendsto_norm_weightedDyadicBlocks_iff`: the comparison of single blocks, and
  the independence of their decay from the partition.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.2.
* H. Triebel, *Theory of Function Spaces*, Section 2.3.2.
-/

public section

noncomputable section

open Filter MeasureTheory TemperedDistribution Topology
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {ψ ψ' : ℕ → E → ℝ}

namespace TauCeti

/-- The weighted comparison of the blocks of two dyadic partitions, for sequences of `Lᵖ` functions
that are the weighted blocks `2^{ks} ψₖ(D) u`. -/
private theorem IsDyadicPartition.exists_smul_eq_and_norm_le (hψ : IsDyadicPartition ψ)
    (hψ' : IsDyadicPartition ψ') (s : ℝ) :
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

/-- **Equivalence of dyadic partitions.** If the weighted blocks `2^{js} ψⱼ(D) u` of a tempered
distribution for one dyadic partition form an element `v` of `ℓ^q(ℕ, Lᵖ)`, then so do its weighted
blocks for any other one, with norm at most `C ‖v‖`. The constant `C` depends on the partitions and
on `s`, but not on `1 ≤ p, q ≤ ∞` or `u`. -/
theorem IsDyadicPartition.exists_lp_eq_smul_and_norm_le (hψ : IsDyadicPartition ψ)
    (hψ' : IsDyadicPartition ψ') (s : ℝ) :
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
  -- The window sums of the norms of the entries of `v`, as an element of `ℓ^q`.
  obtain ⟨w, hw, hwn⟩ := lp.exists_eq_sum_Ico_sub_add_and_norm_le (lp.toNorm v) L
  have hle' (j : ℕ) : ‖f' j‖ ≤ (K • w) j := by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hw]
    simpa only [lp.coe_toNorm] using hle j
  set v' : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q := ⟨f', (lp.memℓp (K • w)).mono hle'⟩
  have hv' (j : ℕ) : v' j = f' j := rfl
  refine ⟨v', fun j ↦ by rw [hv', hf'], ?_⟩
  calc ‖v'‖ ≤ ‖K • w‖ :=
        lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun j ↦ by
          rw [hv']; exact (hle' j).trans (Real.le_norm_self _)
    _ = K * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hK]
    _ ≤ K * (2 * L * ‖lp.toNorm v‖) := by gcongr
    _ = K * (2 * L) * ‖v‖ := by rw [lp.norm_toNorm, mul_assoc K]

end TauCeti

namespace TauCeti.BesovSpace

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

omit [Fact (1 ≤ q)] in
/-- The weighted blocks of `u`, with the multipliers written out. -/
private theorem coe_weightedBlocks_apply' (u : BesovSpace F φ s p q) (j : ℕ) :
    (u.weightedBlocks j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
      fourierMultiplierCLM F (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) u.toDistr := by
  rw [coe_weightedBlocks_apply, littlewoodPaleyBlock_apply]

private theorem exists_lp_eq_smul (hψ : IsDyadicPartition ψ) (u : BesovSpace F φ s p q) :
    ∃ v : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q,
      ∀ j : ℕ, (v j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
        fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u.toDistr := by
  obtain ⟨C, -, hC⟩ :=
    φ.isDyadicPartition_inhomogeneousLittlewoodPaley.exists_lp_eq_smul_and_norm_le (F := F) hψ s
  obtain ⟨v, hv, -⟩ := hC u.weightedBlocks (coe_weightedBlocks_apply' u)
  exact ⟨v, hv⟩

omit [Fact (1 ≤ q)] in
/-- An element of `ℓ^q(ℕ, Lᵖ)` is determined by the tempered distributions of its entries. -/
private theorem lp_ext {v w : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q}
    (h : ∀ j, (v j : 𝓢'(E, F)) = w j) : v = w :=
  lp.ext (funext fun j ↦ Lp.toTemperedDistribution_injective (h j))

/-- The weighted blocks for a dyadic partition, as a linear map. -/
private def weightedDyadicBlocksₗ (hψ : IsDyadicPartition ψ) :
    BesovSpace F φ s p q →ₗ[ℂ] lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q where
  toFun u := (exists_lp_eq_smul hψ u).choose
  map_add' u v := lp_ext fun j ↦ by
    rw [FunLike.coe_add, Pi.add_apply, Lp.toTemperedDistribution_add,
      (exists_lp_eq_smul hψ (u + v)).choose_spec, (exists_lp_eq_smul hψ u).choose_spec,
      (exists_lp_eq_smul hψ v).choose_spec, toDistr_add, map_add, smul_add]
  map_smul' c u := lp_ext fun j ↦ by
    rw [FunLike.coe_smul, Pi.smul_apply, Lp.toTemperedDistribution_smul,
      (exists_lp_eq_smul hψ (c • u)).choose_spec, (exists_lp_eq_smul hψ u).choose_spec,
      toDistr_smul, map_smul, RingHom.id_apply, smul_comm]

private theorem coe_weightedDyadicBlocksₗ_apply (hψ : IsDyadicPartition ψ)
    (u : BesovSpace F φ s p q) (j : ℕ) :
    (weightedDyadicBlocksₗ hψ u j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
      fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u.toDistr :=
  (exists_lp_eq_smul hψ u).choose_spec j

private theorem exists_norm_weightedDyadicBlocksₗ_le (hψ : IsDyadicPartition ψ)
    (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (u : BesovSpace F φ s p q), ‖weightedDyadicBlocksₗ hψ u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    φ.isDyadicPartition_inhomogeneousLittlewoodPaley.exists_lp_eq_smul_and_norm_le (F := F) hψ s
  refine ⟨C, hC0, fun {p q} _ _ u ↦ ?_⟩
  obtain ⟨v, hv, hvn⟩ := hC u.weightedBlocks (coe_weightedBlocks_apply' u)
  rwa [lp_ext fun j ↦ (coe_weightedDyadicBlocksₗ_apply hψ u j).trans (hv j).symm,
    ← norm_weightedBlocks]

/-- **The blocks of a dyadic partition on a Besov space:** the continuous linear map
`u ↦ (2^{js} ψⱼ(D) u)ⱼ` from `B^s_{p,q}` to `ℓ^q(ℕ, Lᵖ)`, for any smooth dyadic partition `ψ`. By
`TauCeti.BesovSpace.exists_norm_weightedDyadicBlocks_le_and_norm_le` its norm is equivalent to that
of `B^s_{p,q}`. -/
def weightedDyadicBlocks (hψ : IsDyadicPartition ψ) :
    BesovSpace F φ s p q →L[ℂ] lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q :=
  (weightedDyadicBlocksₗ hψ).mkContinuousOfExistsBound <| by
    obtain ⟨C, -, hC⟩ := exists_norm_weightedDyadicBlocksₗ_le (F := F) hψ φ s
    exact ⟨C, fun u ↦ hC u⟩

/-- The `j`-th entry of `TauCeti.BesovSpace.weightedDyadicBlocks` is the `Lᵖ` function
`2^{js} ψⱼ(D) u`. -/
@[simp]
theorem coe_weightedDyadicBlocks_apply (hψ : IsDyadicPartition ψ) (u : BesovSpace F φ s p q)
    (j : ℕ) :
    (weightedDyadicBlocks hψ u j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
      fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u.toDistr :=
  coe_weightedDyadicBlocksₗ_apply hψ u j

/-- The entries `2^{js} ψⱼ(D) u` characterise `TauCeti.BesovSpace.weightedDyadicBlocks`. -/
theorem weightedDyadicBlocks_eq_iff (hψ : IsDyadicPartition ψ) {u : BesovSpace F φ s p q}
    {v : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q} :
    weightedDyadicBlocks hψ u = v ↔
      ∀ j : ℕ, (v j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
        fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u.toDistr :=
  ⟨fun h j ↦ h ▸ coe_weightedDyadicBlocks_apply hψ u j,
    fun h ↦ lp_ext fun j ↦ (coe_weightedDyadicBlocks_apply hψ u j).trans (h j).symm⟩

/-- For the Littlewood–Paley partition of the bump function that defines the Besov space, the blocks
are `TauCeti.BesovSpace.weightedBlocks`. -/
@[simp]
theorem weightedDyadicBlocks_inhomogeneousLittlewoodPaley (u : BesovSpace F φ s p q) :
    weightedDyadicBlocks φ.isDyadicPartition_inhomogeneousLittlewoodPaley u = u.weightedBlocks :=
  (weightedDyadicBlocks_eq_iff _).2 (coe_weightedBlocks_apply' u)

/-- **Every smooth dyadic partition defines the Besov norm.** There is a constant `C`, depending on
the dyadic partition `ψ`, on `φ` and on `s` but not on `1 ≤ p, q ≤ ∞`, such that
`‖(2^{js} ψⱼ(D) u)ⱼ‖ ≤ C ‖u‖` and `‖u‖ ≤ C ‖(2^{js} ψⱼ(D) u)ⱼ‖` for all `u ∈ B^s_{p,q}`, where the
blocks are measured in `ℓ^q(ℕ, Lᵖ)`. -/
theorem exists_norm_weightedDyadicBlocks_le_and_norm_le (hψ : IsDyadicPartition ψ)
    (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace F φ s p q),
      ‖weightedDyadicBlocks hψ u‖ ≤ C * ‖u‖ ∧
        ‖u‖ ≤ C * ‖weightedDyadicBlocks hψ u‖ := by
  obtain ⟨C₁, h₁, hC₁⟩ := exists_norm_weightedDyadicBlocksₗ_le (F := F) hψ φ s
  obtain ⟨C₂, -, hC₂⟩ := hψ.exists_lp_eq_smul_and_norm_le (F := F)
    φ.isDyadicPartition_inhomogeneousLittlewoodPaley s
  refine ⟨max C₁ C₂, le_max_of_le_left h₁, fun {p q} _ _ u ↦
    ⟨(hC₁ u).trans (by gcongr; exact le_max_left _ _), ?_⟩⟩
  obtain ⟨v, hv, hvn⟩ :=
    hC₂ (weightedDyadicBlocks hψ u) (coe_weightedDyadicBlocks_apply hψ u)
  rw [← norm_weightedBlocks, ← weightedDyadicBlocks_inhomogeneousLittlewoodPaley,
    (weightedDyadicBlocks_eq_iff _).2 hv]
  exact hvn.trans (by gcongr; exact le_max_right _ _)

/-- **The blocks of two dyadic partitions, entry by entry.** The norm of the `j`-th weighted block
of `u ∈ B^s_{p,q}` for `ψ'` is at most a constant times the sum of the norms of its weighted blocks
for `ψ` with index in `[j - L, j + L)`. The constants do not depend on `p`, `q`, `u` or `j`. -/
theorem exists_norm_weightedDyadicBlocks_apply_le (hψ : IsDyadicPartition ψ)
    (hψ' : IsDyadicPartition ψ') (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ K : ℝ, ∃ L : ℕ, 0 ≤ K ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (u : BesovSpace F φ s p q) (j : ℕ), ‖weightedDyadicBlocks hψ' u j‖ ≤
        K * ∑ k ∈ Finset.Ico (j - L) (j + L), ‖weightedDyadicBlocks hψ u k‖ := by
  obtain ⟨K, L, hK, hKL⟩ := hψ.exists_smul_eq_and_norm_le (F := F) hψ' s
  refine ⟨K, L, hK, fun {p q} _ _ u j ↦ ?_⟩
  obtain ⟨f', hf', hle⟩ :=
    hKL (fun k ↦ weightedDyadicBlocks hψ u k) (coe_weightedDyadicBlocks_apply hψ u)
  rw [show weightedDyadicBlocks hψ' u j = f' j from Lp.toTemperedDistribution_injective <|
    (coe_weightedDyadicBlocks_apply hψ' u j).trans (hf' j).symm]
  exact hle j

/-- **Decay of the weighted blocks does not depend on the dyadic partition:** `2^{js} ‖ψⱼ(D) u‖_p`
tends to `0` as `j → ∞` for one smooth dyadic partition exactly when it does for any other one. -/
theorem tendsto_norm_weightedDyadicBlocks_iff (hψ : IsDyadicPartition ψ)
    (hψ' : IsDyadicPartition ψ') {u : BesovSpace F φ s p q} :
    Tendsto (fun j ↦ ‖weightedDyadicBlocks hψ u j‖) atTop (𝓝 0) ↔
      Tendsto (fun j ↦ ‖weightedDyadicBlocks hψ' u j‖) atTop (𝓝 0) := by
  have key {ψ ψ' : ℕ → E → ℝ} (hψ : IsDyadicPartition ψ) (hψ' : IsDyadicPartition ψ')
      (h : Tendsto (fun j ↦ ‖weightedDyadicBlocks hψ u j‖) atTop (𝓝 0)) :
      Tendsto (fun j ↦ ‖weightedDyadicBlocks hψ' u j‖) atTop (𝓝 0) := by
    obtain ⟨K, L, -, hKL⟩ := exists_norm_weightedDyadicBlocks_apply_le (F := F) hψ hψ' φ s
    refine squeeze_zero (fun j ↦ norm_nonneg _) (hKL u) ?_
    simpa using (h.sum_Ico_sub_add L).const_mul K
  exact ⟨key hψ hψ', key hψ' hψ⟩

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
      hψ.exists_fourierMultiplierCLM_eq_and_two_rpow_mul_norm_le (F := F) hψ' s
    obtain ⟨f', hf', hle⟩ := hKL f hf
    refine ⟨f', hf', ((hmem.sum_Ico_sub_add L).const_mul K).mono fun j ↦ ?_⟩
    rw [Real.norm_of_nonneg (by positivity)]
    exact hle j
  have hφ := φ.isDyadicPartition_inhomogeneousLittlewoodPaley
  rw [memBesov_iff]
  simp_rw [littlewoodPaleyBlock_apply]
  exact ⟨key hφ hψ, key hψ hφ⟩

end TemperedDistribution
