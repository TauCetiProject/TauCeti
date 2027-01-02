/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.Little
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.DyadicSeries
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.Normed.Operator.OfTendsto
import TauCeti.Topology.Algebra.Monoid.WindowSum

/-!
# Periodic Besov norms from an arbitrary smooth dyadic partition

The periodic Besov space `B^s_{p,q}(𝕋ᵈ)` (`TauCeti.UnitAddTorus.BesovSpace`) is defined through the
Littlewood–Paley partition of a bump function. This file shows that every smooth inhomogeneous
dyadic partition `ψ₀, ψ₁, ψ₂, …` of `ℝᵈ` (`TauCeti.IsDyadicPartition`) gives the same space with an
equivalent norm: for `1 ≤ p, q ≤ ∞` and every real `s`, a formal Fourier series `c : ℤᵈ → ℂ` lies in
`B^s_{p,q}(𝕋ᵈ)` exactly when the `Lᵖ` norms of its blocks `ψⱼ(D) c = ∑ₙ ψⱼ(n) c(n) eₙ` satisfy
`(2^{js} ‖ψⱼ(D) c‖_p)ⱼ ∈ ℓ^q`, and the `ℓ^q` norm of that sequence is comparable to the norm of `c`
with constants that depend neither on `p` nor on `q`. In particular the pieces
`ψ₀ = χ`, `ψⱼ = χ (2^{-j} ·) - χ (2^{1-j} ·)` of any smooth cutoff `χ` equal to `1` near the origin
and vanishing outside a ball may be used (`TauCeti.IsDyadicTelescope.isDyadicPartition`), with no
symmetry or monotonicity of `χ`.

Conversely, for every smooth dyadic family `Ψ` (`TauCeti.IsDyadicFamily`) the synthesis map
`b ↦ ∑ⱼ Ψⱼ(D) (2^{-js} bⱼ)` is bounded from `ℓ^q(ℕ, Lᵖ(𝕋ᵈ))` to `B^s_{p,q}(𝕋ᵈ)`. When `Ψⱼ` equals
`1` on the support of `ψⱼ`, it recovers `u` from its weighted blocks. So `B^s_{p,q}(𝕋ᵈ)` is a
retract of `ℓ^q(ℕ, Lᵖ(𝕋ᵈ))` through any smooth dyadic partition.

These are the periodic counterparts of the results on `ℝᵈ` in
`TauCeti.Analysis.FunctionalSpaces.BesovSpace.DyadicPartition`.

## Main declarations

* `TauCeti.UnitAddTorus.memBesov_iff_of_isDyadicPartition`: membership in `B^s_{p,q}(𝕋ᵈ)` is read
  off from the blocks of any dyadic partition.
* `TauCeti.UnitAddTorus.BesovSpace.weightedDyadicBlocks`: the weighted blocks `(2^{js} ψⱼ(D) u)ⱼ` of
  a dyadic family as a continuous linear map `B^s_{p,q}(𝕋ᵈ) → ℓ^q(ℕ, Lᵖ(𝕋ᵈ))`.
* `TauCeti.UnitAddTorus.BesovSpace.exists_norm_weightedDyadicBlocks_le`: the weighted blocks of a
  dyadic family are bounded uniformly in the exponents.
* `TauCeti.UnitAddTorus.BesovSpace.exists_norm_weightedDyadicBlocks_le_and_norm_le`: the equivalence
  of norms for a dyadic partition.
* `TauCeti.UnitAddTorus.BesovSpace.exists_norm_weightedDyadicBlocks_apply_le` and
  `TauCeti.UnitAddTorus.BesovSpace.tendsto_norm_weightedDyadicBlocks_iff`: the comparison of single
  blocks, and the independence of their decay from the partition.
* `TauCeti.UnitAddTorus.BesovSpace.mem_littleBesov_iff_tendsto_norm_weightedDyadicBlocks`: the
  periodic little Besov space is described by the blocks of any dyadic partition.
* `TauCeti.UnitAddTorus.BesovSpace.ofWeightedDyadicBlocks`: the synthesis map
  `ℓ^q(ℕ, Lᵖ(𝕋ᵈ)) → B^s_{p,q}(𝕋ᵈ)` of a dyadic family, given by the series
  `TauCeti.UnitAddTorus.BesovSpace.hasSum_coeff_ofWeightedDyadicBlocks` and bounded uniformly in `p`
  and `q` (`TauCeti.UnitAddTorus.BesovSpace.exists_norm_ofWeightedDyadicBlocks_le`).
* `TauCeti.UnitAddTorus.BesovSpace.ofWeightedDyadicBlocks_weightedDyadicBlocks`: reconstruction of
  an element of `B^s_{p,q}(𝕋ᵈ)` from its blocks.

## References

* H.-J. Schmeisser and H. Triebel, *Topics in Fourier Analysis and Function Spaces*, Wiley, 1987,
  Chapter 3.
* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.2 and
  Theorem 6.4.3 (the results on `ℝᵈ`).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

-- The periodic Besov spaces live on `Lᵖ` for the product of the Haar probability measures on the
-- circle factors, the volume this scope gives; use it here as well.
open scoped TauCeti.UnitAddTorus.Haar

variable {d : Type*} [Fintype d] {φ : ContDiffBump (0 : EuclideanSpace ℝ d)} {s : ℝ}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] {ψ ψ' : ℕ → EuclideanSpace ℝ d → ℝ}

/-! ### Membership -/

/-- **Periodic Besov membership through any dyadic partition.** For every smooth dyadic partition
`ψ`, a formal Fourier series `c` lies in `B^s_{p,q}(𝕋ᵈ)` exactly when the sequence
`2^{js} ‖ψⱼ(D) c‖_p` lies in `ℓ^q`. -/
theorem memBesov_iff_of_isDyadicPartition (hψ : IsDyadicPartition ψ) {c : (d → ℤ) → ℂ} :
    MemBesov φ s p q c ↔
      Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ‖dyadicBlockLp hψ.toIsDyadicFamily p j c‖) q := by
  refine ⟨fun hc ↦ hc.memℓp_dyadicBlockLp hψ.toIsDyadicFamily, fun h ↦ memBesov_def.2 ?_⟩
  simpa only [dyadicBlockLp_inhomogeneousLittlewoodPaley] using
    memℓp_dyadicBlockLp_of_isDyadicPartition hψ
      φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily h

namespace BesovSpace

/-! ### The weighted blocks -/

/-- The weighted blocks for a dyadic family, as a linear map. -/
private def weightedDyadicBlocksₗ (hψ : IsDyadicFamily ψ) :
    BesovSpace φ s p q →ₗ[ℂ] lp (fun _ : ℕ ↦ Lp ℂ p (volume : Measure (UnitAddTorus d))) q where
  toFun u := ⟨fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • dyadicBlockLp hψ p j u.coeff,
    (u.memBesov_coeff.memℓp_dyadicBlockLp hψ).mono fun j ↦ by
      rw [norm_smul, Complex.norm_of_nonneg (by positivity)]⟩
  map_add' u v := lp.ext <| funext fun j ↦ by simp [smul_add]
  map_smul' a u := lp.ext <| funext fun j ↦ by
    simpa using smul_comm _ _ (dyadicBlockLp hψ p j u.coeff)

private theorem weightedDyadicBlocksₗ_apply (hψ : IsDyadicFamily ψ) (u : BesovSpace φ s p q)
    (j : ℕ) : weightedDyadicBlocksₗ hψ u j =
      (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • dyadicBlockLp hψ p j u.coeff := (rfl)

private theorem norm_weightedDyadicBlocksₗ_apply (hψ : IsDyadicFamily ψ) (u : BesovSpace φ s p q)
    (j : ℕ) : ‖weightedDyadicBlocksₗ hψ u j‖ = 2 ^ (s * j) * ‖dyadicBlockLp hψ p j u.coeff‖ := by
  rw [weightedDyadicBlocksₗ_apply, norm_smul, Complex.norm_of_nonneg (by positivity)]

private theorem weightedDyadicBlocksₗ_inhomogeneousLittlewoodPaley (u : BesovSpace φ s p q) :
    weightedDyadicBlocksₗ φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily u =
      u.weightedBlocks :=
  lp.ext <| funext fun j ↦ by
    rw [weightedDyadicBlocksₗ_apply, weightedBlocks_apply,
      dyadicBlockLp_inhomogeneousLittlewoodPaley]

variable [Fact (1 ≤ q)]

/-- The weighted blocks for a dyadic partition control those for a dyadic family in `ℓ^q(ℕ, Lᵖ)`,
with a constant that does not depend on `p` or `q`. -/
private theorem exists_norm_weightedDyadicBlocksₗ_le (hψ : IsDyadicPartition ψ)
    (hψ' : IsDyadicFamily ψ') (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace φ s p q),
      ‖weightedDyadicBlocksₗ hψ' u‖ ≤ C * ‖weightedDyadicBlocksₗ hψ.toIsDyadicFamily u‖ := by
  obtain ⟨K, L, hK, hKL⟩ := exists_two_rpow_mul_norm_dyadicBlockLp_le_sum_Ico hψ' hψ s
  refine ⟨K * (2 * L), by positivity, fun {p q} _ _ u ↦ ?_⟩
  obtain ⟨v, hv, hvn⟩ := lp.exists_eq_and_norm_le_of_forall_norm_le_sum_Ico_sub_add hK
    (weightedDyadicBlocksₗ hψ.toIsDyadicFamily u) (f := fun j ↦ weightedDyadicBlocksₗ hψ' u j)
    fun j ↦ by simpa only [norm_weightedDyadicBlocksₗ_apply] using hKL p j u.coeff
  rwa [lp.ext (funext hv)] at hvn

/-- **The blocks of a dyadic family on a periodic Besov space:** the continuous linear map
`u ↦ (2^{js} ψⱼ(D) u)ⱼ` from `B^s_{p,q}(𝕋ᵈ)` to `ℓ^q(ℕ, Lᵖ(𝕋ᵈ))`, for any smooth dyadic family `ψ`.
When `ψ` is a dyadic partition, its norm is equivalent to that of `B^s_{p,q}(𝕋ᵈ)`
(`TauCeti.UnitAddTorus.BesovSpace.exists_norm_weightedDyadicBlocks_le_and_norm_le`). -/
def weightedDyadicBlocks (hψ : IsDyadicFamily ψ) :
    BesovSpace φ s p q →L[ℂ] lp (fun _ : ℕ ↦ Lp ℂ p (volume : Measure (UnitAddTorus d))) q :=
  (weightedDyadicBlocksₗ hψ).mkContinuousOfExistsBound <| by
    obtain ⟨C, -, hC⟩ := exists_norm_weightedDyadicBlocksₗ_le
      φ.isDyadicPartition_inhomogeneousLittlewoodPaley hψ φ s
    refine ⟨C, fun u ↦ (hC u).trans_eq ?_⟩
    rw [weightedDyadicBlocksₗ_inhomogeneousLittlewoodPaley, norm_weightedBlocks]

/-- The `j`-th entry of `TauCeti.UnitAddTorus.BesovSpace.weightedDyadicBlocks` is `2^{js} ψⱼ(D) u`.
-/
theorem weightedDyadicBlocks_apply (hψ : IsDyadicFamily ψ) (u : BesovSpace φ s p q) (j : ℕ) :
    weightedDyadicBlocks hψ u j =
      (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • dyadicBlockLp hψ p j u.coeff := (rfl)

/-- The `j`-th entry of `TauCeti.UnitAddTorus.BesovSpace.weightedDyadicBlocks` has norm
`2^{js} ‖ψⱼ(D) u‖_p`. -/
theorem norm_weightedDyadicBlocks_apply (hψ : IsDyadicFamily ψ) (u : BesovSpace φ s p q) (j : ℕ) :
    ‖weightedDyadicBlocks hψ u j‖ = 2 ^ (s * j) * ‖dyadicBlockLp hψ p j u.coeff‖ :=
  norm_weightedDyadicBlocksₗ_apply hψ u j

/-- For the Littlewood–Paley partition of the bump function that defines the periodic Besov space,
the blocks are `TauCeti.UnitAddTorus.BesovSpace.weightedBlocks`. -/
@[simp]
theorem weightedDyadicBlocks_inhomogeneousLittlewoodPaley (u : BesovSpace φ s p q) :
    weightedDyadicBlocks φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily u =
      u.weightedBlocks :=
  weightedDyadicBlocksₗ_inhomogeneousLittlewoodPaley u

/-- **The weighted blocks of a dyadic family are bounded on periodic Besov spaces,** uniformly in
the exponents: there is a constant `C`, depending on the dyadic family `ψ`, on `φ` and on `s` but
not on `1 ≤ p, q ≤ ∞`, such that `‖(2^{js} ψⱼ(D) u)ⱼ‖ ≤ C ‖u‖` for all `u ∈ B^s_{p,q}(𝕋ᵈ)`. -/
theorem exists_norm_weightedDyadicBlocks_le (hψ : IsDyadicFamily ψ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace φ s p q),
      ‖weightedDyadicBlocks hψ u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, h⟩ :=
    exists_norm_weightedDyadicBlocksₗ_le φ.isDyadicPartition_inhomogeneousLittlewoodPaley hψ φ s
  refine ⟨C, hC, fun {p q} _ _ u ↦ (h u).trans_eq ?_⟩
  rw [weightedDyadicBlocksₗ_inhomogeneousLittlewoodPaley, norm_weightedBlocks]

/-- **A single weighted block is bounded by the sequence of weighted blocks:**
`2^{js} ‖ψⱼ(D) u‖_p ≤ ‖(2^{ks} ψₖ(D) u)ₖ‖`. -/
theorem rpow_mul_norm_dyadicBlockLp_le (hψ : IsDyadicFamily ψ) (u : BesovSpace φ s p q) (j : ℕ) :
    2 ^ (s * j) * ‖dyadicBlockLp hψ p j u.coeff‖ ≤ ‖weightedDyadicBlocks hψ u‖ :=
  (norm_weightedDyadicBlocks_apply hψ u j).symm.trans_le
    (lp.norm_apply_le_norm (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' _ j)

/-- **Every smooth dyadic partition defines the periodic Besov norm.** There is a constant `C`,
depending on the dyadic partition `ψ`, on `φ` and on `s` but not on `1 ≤ p, q ≤ ∞`, such that
`‖(2^{js} ψⱼ(D) u)ⱼ‖ ≤ C ‖u‖` and `‖u‖ ≤ C ‖(2^{js} ψⱼ(D) u)ⱼ‖` for all `u ∈ B^s_{p,q}(𝕋ᵈ)`, where
the blocks are measured in `ℓ^q(ℕ, Lᵖ(𝕋ᵈ))`. -/
theorem exists_norm_weightedDyadicBlocks_le_and_norm_le (hψ : IsDyadicPartition ψ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace φ s p q),
      ‖weightedDyadicBlocks hψ.toIsDyadicFamily u‖ ≤ C * ‖u‖ ∧
        ‖u‖ ≤ C * ‖weightedDyadicBlocks hψ.toIsDyadicFamily u‖ := by
  obtain ⟨C₁, h₁, hC₁⟩ := exists_norm_weightedDyadicBlocks_le hψ.toIsDyadicFamily φ s
  obtain ⟨C₂, -, hC₂⟩ := exists_norm_weightedDyadicBlocksₗ_le hψ
    φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily φ s
  refine ⟨max C₁ C₂, le_max_of_le_left h₁, fun {p q} _ _ u ↦ ?_⟩
  have h₂' := hC₂ u
  rw [weightedDyadicBlocksₗ_inhomogeneousLittlewoodPaley, norm_weightedBlocks] at h₂'
  exact ⟨(hC₁ u).trans (by gcongr; exact le_max_left _ _),
    h₂'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

omit [Fact (1 ≤ q)] in
/-- **The blocks of a dyadic partition control those of a dyadic family, entry by entry.** The norm
of the `j`-th weighted block of `u ∈ B^s_{p,q}(𝕋ᵈ)` for `ψ'` is at most a constant times the sum of
the norms of its weighted blocks for `ψ` with index in `[j - L, j + L)`. The constants do not depend
on `p`, `q`, `u` or `j`. -/
theorem exists_norm_weightedDyadicBlocks_apply_le (hψ : IsDyadicPartition ψ)
    (hψ' : IsDyadicFamily ψ') (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) (s : ℝ) :
    ∃ K : ℝ, ∃ L : ℕ, 0 ≤ K ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (u : BesovSpace φ s p q) (j : ℕ), ‖weightedDyadicBlocks hψ' u j‖ ≤
        K * ∑ k ∈ Finset.Ico (j - L) (j + L), ‖weightedDyadicBlocks hψ.toIsDyadicFamily u k‖ := by
  obtain ⟨K, L, hK, hKL⟩ := exists_two_rpow_mul_norm_dyadicBlockLp_le_sum_Ico hψ' hψ s
  refine ⟨K, L, hK, fun {p q} _ _ u j ↦ ?_⟩
  simpa only [norm_weightedDyadicBlocks_apply] using hKL p j u.coeff

/-- **Decay of the weighted blocks passes from a dyadic partition to a dyadic family:** if
`2^{js} ‖ψⱼ(D) u‖_p` tends to `0` as `j → ∞` for a smooth dyadic partition `ψ`, then so does
`2^{js} ‖ψ'ⱼ(D) u‖_p` for any smooth dyadic family `ψ'`. -/
theorem tendsto_norm_weightedDyadicBlocks_of_tendsto (hψ : IsDyadicPartition ψ)
    (hψ' : IsDyadicFamily ψ') {u : BesovSpace φ s p q}
    (h : Tendsto (fun j ↦ ‖weightedDyadicBlocks hψ.toIsDyadicFamily u j‖) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ‖weightedDyadicBlocks hψ' u j‖) atTop (𝓝 0) := by
  obtain ⟨K, L, -, hKL⟩ := exists_norm_weightedDyadicBlocks_apply_le hψ hψ' φ s
  refine squeeze_zero (fun j ↦ norm_nonneg _) (hKL u) ?_
  simpa using (h.sum_Ico_sub_add L).const_mul K

/-- **Decay of the weighted blocks does not depend on the dyadic partition:** `2^{js} ‖ψⱼ(D) u‖_p`
tends to `0` as `j → ∞` for one smooth dyadic partition exactly when it does for any other one. -/
theorem tendsto_norm_weightedDyadicBlocks_iff (hψ : IsDyadicPartition ψ)
    (hψ' : IsDyadicPartition ψ') {u : BesovSpace φ s p q} :
    Tendsto (fun j ↦ ‖weightedDyadicBlocks hψ.toIsDyadicFamily u j‖) atTop (𝓝 0) ↔
      Tendsto (fun j ↦ ‖weightedDyadicBlocks hψ'.toIsDyadicFamily u j‖) atTop (𝓝 0) :=
  ⟨tendsto_norm_weightedDyadicBlocks_of_tendsto hψ hψ'.toIsDyadicFamily,
    tendsto_norm_weightedDyadicBlocks_of_tendsto hψ' hψ.toIsDyadicFamily⟩

/-- **The periodic little Besov space through any dyadic partition.** For every smooth dyadic
partition `ψ`, an element `u` of `B^s_{p,∞}(𝕋ᵈ)` lies in the closure of the trigonometric
polynomials exactly when `2^{js} ‖ψⱼ(D) u‖_p` tends to `0` as `j → ∞`. -/
theorem mem_littleBesov_iff_tendsto_norm_weightedDyadicBlocks (hψ : IsDyadicPartition ψ)
    {u : BesovSpace φ s p ∞} :
    u ∈ littleBesov φ s p ↔
      Tendsto (fun j ↦ ‖weightedDyadicBlocks hψ.toIsDyadicFamily u j‖) atTop (𝓝 0) := by
  rw [tendsto_norm_weightedDyadicBlocks_iff hψ φ.isDyadicPartition_inhomogeneousLittlewoodPaley,
    mem_littleBesov_iff_tendsto]
  simp only [weightedDyadicBlocks_inhomogeneousLittlewoodPaley, norm_weightedBlocks_apply]

/-! ### Synthesis from the blocks -/

section Synthesis

variable {Ψ : ℕ → EuclideanSpace ℝ d → ℝ}

/-- For every `b` in `ℓ^q(ℕ, Lᵖ(𝕋ᵈ))`, the series `∑ⱼ Ψⱼ(D) (2^{-js} bⱼ)` converges, coefficient by
coefficient, to an element of `B^s_{p,q}(𝕋ᵈ)` of norm at most `C ‖b‖`, with `C` independent of `p`
and `q`. -/
private theorem exists_hasSum_coeff_and_norm_le_of_isDyadicFamily (hΨ : IsDyadicFamily Ψ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (b : lp (fun _ : ℕ ↦ Lp ℂ p (volume : Measure (UnitAddTorus d))) q),
      ∃ v : BesovSpace φ s p q,
        HasSum (fun j n ↦ (Ψ j (latticePoint n) : ℂ) *
          ((((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹ * mFourierCoeff (b j) n)) v.coeff ∧
        ‖v‖ ≤ C * ‖b‖ := by
  obtain ⟨L, hL⟩ := exists_dyadicBlockLp_dyadicBlockLp_eq_zero hΨ
    φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily
  obtain ⟨C, hC0, hC⟩ :=
    exists_hasSum_coeff_and_norm_le_of_littlewoodPaleyBlockLp_eq_zero φ s L
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_dyadicBlockLp_mFourierCoeff_le hΨ
  refine ⟨C * C₁, by positivity, fun {p q} _ _ b ↦ ?_⟩
  set a : ℕ → Lp ℂ p (volume : Measure (UnitAddTorus d)) :=
    fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹ • b j
  have ha (j : ℕ) : (2 : ℝ) ^ (s * j) * ‖a j‖ = ‖b j‖ := by
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg (by positivity),
      mul_inv_cancel_left₀ (by positivity)]
  have hcoeff (j : ℕ) (n : d → ℤ) : mFourierCoeff (a j) n =
      (((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹ * mFourierCoeff (b j) n := by
    rw [← mFourierCoeffCLM_apply, map_smul, mFourierCoeffCLM_apply, smul_eq_mul]
  -- The terms of the series are the coefficients of the `Lᵖ` functions `Ψⱼ(D) aⱼ`.
  obtain ⟨v, hv, hvn⟩ := hC (fun j ↦ dyadicBlockLp hΨ p j (mFourierCoeff (a j)))
    (C₁ • lp.toNorm b)
    (fun j k hjk ↦ by
      rw [← dyadicBlockLp_inhomogeneousLittlewoodPaley]
      exact hL p p j k hjk _)
    fun j ↦ by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.coe_toNorm, ← ha, mul_left_comm]
      gcongr
      exact hC₁ p j (a j)
  refine ⟨v, hv.congr_fun fun j ↦ funext fun n ↦ ?_, hvn.trans_eq ?_⟩
  · rw [mFourierCoeff_dyadicBlockLp, hcoeff]
  · rw [norm_smul, Real.norm_of_nonneg hC₁0, lp.norm_toNorm, mul_assoc]

variable (φ s p q) in
/-- **Synthesis from a dyadic family.** For every smooth dyadic family `Ψ`, the continuous linear
map `b ↦ ∑ⱼ Ψⱼ(D) (2^{-js} bⱼ)` from `ℓ^q(ℕ, Lᵖ(𝕋ᵈ))` to `B^s_{p,q}(𝕋ᵈ)`. The series converges
coefficient by coefficient
(`TauCeti.UnitAddTorus.BesovSpace.hasSum_coeff_ofWeightedDyadicBlocks`). If `Ψⱼ ψⱼ = ψⱼ` for a
dyadic partition `ψ`, it is a left inverse of
`TauCeti.UnitAddTorus.BesovSpace.weightedDyadicBlocks`
(`TauCeti.UnitAddTorus.BesovSpace.ofWeightedDyadicBlocks_weightedDyadicBlocks`). -/
def ofWeightedDyadicBlocks (hΨ : IsDyadicFamily Ψ) :
    lp (fun _ : ℕ ↦ Lp ℂ p (volume : Measure (UnitAddTorus d))) q →L[ℂ] BesovSpace φ s p q :=
  .ofTendstoOfInjective (coeffₗ φ s p q) coeffₗ_injective (l := atTop)
    (fun t ↦ ∑ j ∈ t, LinearMap.pi fun n ↦
      ((Ψ j (latticePoint n) : ℂ) * (((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹) •
        ((mFourierCoeffCLM p n).toLinearMap ∘ₗ
          lp.evalₗ (𝕜 := ℂ) (fun _ : ℕ ↦ Lp ℂ p (volume : Measure (UnitAddTorus d))) q j))
    fun b ↦ ((exists_hasSum_coeff_and_norm_le_of_isDyadicFamily hΨ φ s).choose_spec.2 b).imp
      fun _ hv ↦ ⟨by
        -- An unconditional sum is the `atTop` limit of the partial sums over finsets.
        have h := hv.1
        rw [HasSum, SummationFilter.unconditional_filter] at h
        rw [coeffₗ_apply]
        exact h.congr fun t ↦ by ext n; simp [mul_assoc], hv.2⟩

/-- **The synthesis series.** The Fourier coefficients of
`TauCeti.UnitAddTorus.BesovSpace.ofWeightedDyadicBlocks φ s p q hΨ b` are the sums
`∑ⱼ Ψⱼ(n) 2^{-js} b̂ⱼ(n)`, each of which has finitely many nonzero terms. -/
theorem hasSum_coeff_ofWeightedDyadicBlocks (hΨ : IsDyadicFamily Ψ)
    (b : lp (fun _ : ℕ ↦ Lp ℂ p (volume : Measure (UnitAddTorus d))) q) :
    HasSum (fun j n ↦ (Ψ j (latticePoint n) : ℂ) *
      ((((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹ * mFourierCoeff (b j) n))
      (ofWeightedDyadicBlocks φ s p q hΨ b).coeff := by
  -- An unconditional sum is the `atTop` limit of the partial sums over finsets.
  rw [← coeffₗ_apply, HasSum, SummationFilter.unconditional_filter]
  exact (ContinuousLinearMap.tendsto_ofTendstoOfInjective _ _ _ _ b).congr fun t ↦ by
    ext n; simp [mul_assoc]

/-- **Synthesis is bounded uniformly in `p` and `q`:** the operator norm of
`TauCeti.UnitAddTorus.BesovSpace.ofWeightedDyadicBlocks` is at most a constant depending only on the
dyadic family `Ψ`, on `φ` and on `s`. -/
theorem exists_norm_ofWeightedDyadicBlocks_le (hΨ : IsDyadicFamily Ψ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (b : lp (fun _ : ℕ ↦ Lp ℂ p (volume : Measure (UnitAddTorus d))) q),
      ‖ofWeightedDyadicBlocks φ s p q hΨ b‖ ≤ C * ‖b‖ :=
  ⟨(exists_hasSum_coeff_and_norm_le_of_isDyadicFamily hΨ φ s).choose,
    (exists_hasSum_coeff_and_norm_le_of_isDyadicFamily hΨ φ s).choose_spec.1,
    fun _ ↦ ContinuousLinearMap.norm_ofTendstoOfInjective_apply_le _ _ _ _ _⟩

/-- **Reconstruction in periodic Besov spaces.** If the dyadic family `Ψ` satisfies `Ψⱼ ψⱼ = ψⱼ` for
a dyadic partition `ψ`, then synthesis with `Ψ` recovers every element of `B^s_{p,q}(𝕋ᵈ)` from its
weighted blocks for `ψ`. Such a `Ψ` exists for every `ψ`
(`TauCeti.IsDyadicPartition.exists_isDyadicFamily_mul_eq`). -/
theorem ofWeightedDyadicBlocks_weightedDyadicBlocks (hΨ : IsDyadicFamily Ψ)
    (hψ : IsDyadicPartition ψ) (h : ∀ j ξ, Ψ j ξ * ψ j ξ = ψ j ξ) (u : BesovSpace φ s p q) :
    ofWeightedDyadicBlocks φ s p q hΨ (weightedDyadicBlocks hψ.toIsDyadicFamily u) = u := by
  refine ext ((hasSum_coeff_ofWeightedDyadicBlocks hΨ _).unique
    ((hasSum_mFourierCoeff_dyadicBlockLp (p := p) hψ u.coeff).congr_fun fun j ↦ funext fun n ↦ ?_))
  have h2 : (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  rw [weightedDyadicBlocks_apply, ← mFourierCoeffCLM_apply, map_smul, mFourierCoeffCLM_apply,
    smul_eq_mul, inv_mul_cancel_left₀ h2, mFourierCoeff_dyadicBlockLp, ← mul_assoc,
    ← Complex.ofReal_mul, h]

end Synthesis

end BesovSpace

end TauCeti.UnitAddTorus
