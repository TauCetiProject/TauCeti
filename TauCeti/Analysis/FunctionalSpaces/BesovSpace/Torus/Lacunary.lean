/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.Little
import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.InnerProductSpace.Euclidean.IntegerPoints

/-!
# Lacunary Fourier series in the periodic Besov spaces

A **lacunary** Fourier series on the torus `𝕋ᵈ` has its frequencies on a sequence of lattice points
`ν j` with `‖ν j‖ = 2^j`, one in each dyadic shell. If the bump function `φ` has `1 ≤ φ.rIn` and
`φ.rOut ≤ 2`, the piece `ψⱼ` of its Littlewood–Paley partition equals `1` at the frequencies of norm
`2^j` and vanishes at the other dyadic frequencies
(`ContDiffBump.inhomogeneousLittlewoodPaley_eq_ite_of_norm_eq_two_pow`). So the `j`-th block of a
formal Fourier series `c` supported on the `ν j` is the single monomial `c(ν j) e_{ν j}`
(`TauCeti.UnitAddTorus.littlewoodPaleyBlockLp_eq_smul_mFourierLp`), of `Lᵖ` norm `‖c(ν j)‖`
for every `1 ≤ p ≤ ∞`. Its periodic Besov norms are therefore computed exactly by the coefficients:

`‖c‖_{B^s_{p,q}} = ‖(2^{js} ‖c(ν j)‖)ⱼ‖_{ℓ^q}`,

and it lies in the little space `b^s_{p,∞}(𝕋ᵈ)` exactly when `2^{js} ‖c(ν j)‖ → 0`.

This makes lacunary series the standard test functions of the Besov scale. With the coefficients
`2^{-js}` along a coordinate axis every weighted block equals `1`: the series has norm `1` in
`B^s_{p,∞}(𝕋ᵈ)` and is at distance `1` from the little space, the closure of the trigonometric
polynomials (`TauCeti.UnitAddTorus.BesovSpace.exists_norm_eq_one_infDist_littleBesov_eq_one`).
Hence, for every bump function, every `s` and every `1 ≤ p ≤ ∞`, the trigonometric polynomials
are not dense in `B^s_{p,∞}(𝕋ᵈ)` in positive dimension
(`TauCeti.UnitAddTorus.BesovSpace.littleBesov_ne_top`), even at `p = 2`. This is the periodic
counterpart of `TauCeti.BesovSpace.littleBesov_ne_top` on `ℝⁿ`.

## Main results

* `TauCeti.UnitAddTorus.littlewoodPaleyBlockLp_eq_smul_mFourierLp` and
  `TauCeti.UnitAddTorus.norm_littlewoodPaleyBlockLp_eq_norm_apply`: the blocks of a lacunary
  series are its monomials.
* `TauCeti.UnitAddTorus.memBesov_iff_memℓp_of_support_subset_range` and
  `TauCeti.UnitAddTorus.memBesov_extend_iff`: membership of a lacunary series in `B^s_{p,q}(𝕋ᵈ)`
  is the condition `(2^{js} ‖c(ν j)‖)ⱼ ∈ ℓ^q`.
* `TauCeti.UnitAddTorus.BesovSpace.norm_eq_ciSup_of_support_subset_range` and
  `TauCeti.UnitAddTorus.BesovSpace.norm_eq_tsum_rpow_of_support_subset_range`: the norm of a
  lacunary series.
* `TauCeti.UnitAddTorus.BesovSpace.mem_littleBesov_iff_tendsto_of_support_subset_range`: a
  lacunary series lies in `b^s_{p,∞}(𝕋ᵈ)` exactly when `2^{js} ‖c(ν j)‖ → 0`.
* `TauCeti.UnitAddTorus.BesovSpace.exists_norm_eq_one_infDist_littleBesov_eq_one` and
  `TauCeti.UnitAddTorus.BesovSpace.littleBesov_ne_top`: the little space is a proper closed
  subspace of `B^s_{p,∞}(𝕋ᵈ)`.

## References

* H. Triebel, *Theory of Function Spaces*, Section 2.3.3 (the closure of the smooth functions in
  `B^s_{p,∞}`) and Chapter 9 (periodic spaces).
* H.-J. Schmeisser and H. Triebel, *Topics in Fourier Analysis and Function Spaces*, Wiley, 1987,
  Chapter 3 (periodic distributions and the periodic Besov spaces).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

-- The periodic Besov spaces are built on `Lᵖ` for the product of the Haar probability measures on
-- the circle factors, given by this instance; use it here so that the blocks below live on the
-- same spaces.
attribute [local instance 2000] instMeasureSpaceUnitAddCircle

variable {φ : ContDiffBump (0 : EuclideanSpace ℝ d)} {ν : ℕ → d → ℤ} {s : ℝ} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-! ### The blocks of a lacunary series -/

/-- **The blocks of a lacunary series.** If `1 ≤ φ.rIn`, `φ.rOut ≤ 2` and `‖ν j‖ = 2^j` for every
`j`, the `j`-th block of a formal Fourier series supported on the frequencies `ν j` is the monomial
`c(ν j) e_{ν j}`. -/
theorem littlewoodPaleyBlockLp_eq_smul_mFourierLp (hIn : 1 ≤ φ.rIn) (hOut : φ.rOut ≤ 2)
    (hν : ∀ j, ‖latticePoint (ν j)‖ = 2 ^ j) {c : (d → ℤ) → ℂ}
    (hc : Function.support c ⊆ Set.range ν) (j : ℕ) :
    littlewoodPaleyBlockLp φ p j c = c (ν j) • mFourierLp p (ν j) := by
  have hψ (i : ℕ) := φ.inhomogeneousLittlewoodPaley_eq_ite_of_norm_eq_two_pow hIn hOut (hν i) j
  rw [littlewoodPaleyBlockLp_eq_sum fun n hn ↦ inhomogeneousLittlewoodPaley_eq_zero_of_notMem j hn,
    Finset.sum_eq_single (ν j)]
  · simp [hψ j]
  · intro n _ hn
    by_cases hcn : c n = 0
    · simp [hcn]
    obtain ⟨i, rfl⟩ := hc hcn
    have hji : j ≠ i := fun h ↦ hn (h ▸ rfl)
    simp [hψ i, hji]
  · intro hj
    simp [inhomogeneousLittlewoodPaley_eq_zero_of_notMem j hj]

/-- The `j`-th block of a lacunary series has `Lᵖ` norm `‖c(ν j)‖`, for every `1 ≤ p ≤ ∞`. -/
theorem norm_littlewoodPaleyBlockLp_eq_norm_apply (hIn : 1 ≤ φ.rIn) (hOut : φ.rOut ≤ 2)
    (hν : ∀ j, ‖latticePoint (ν j)‖ = 2 ^ j) {c : (d → ℤ) → ℂ}
    (hc : Function.support c ⊆ Set.range ν) (j : ℕ) :
    ‖littlewoodPaleyBlockLp φ p j c‖ = ‖c (ν j)‖ := by
  rw [littlewoodPaleyBlockLp_eq_smul_mFourierLp hIn hOut hν hc, norm_smul, norm_mFourierLp,
    mul_one]

/-- **Lacunary series in the periodic Besov spaces.** A formal Fourier series supported on the
frequencies `ν j`, `‖ν j‖ = 2^j`, lies in `B^s_{p,q}(𝕋ᵈ)` exactly when its weighted coefficients
`2^{js} ‖c(ν j)‖` form an `ℓ^q` sequence. -/
theorem memBesov_iff_memℓp_of_support_subset_range (hIn : 1 ≤ φ.rIn) (hOut : φ.rOut ≤ 2)
    (hν : ∀ j, ‖latticePoint (ν j)‖ = 2 ^ j) {c : (d → ℤ) → ℂ}
    (hc : Function.support c ⊆ Set.range ν) :
    MemBesov φ s p q c ↔ Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ‖c (ν j)‖) q := by
  simp only [memBesov_def, norm_littlewoodPaleyBlockLp_eq_norm_apply hIn hOut hν hc]

/-- Frequencies `ν j` with `‖ν j‖ = 2^j` are distinct, since their norms are. -/
theorem injective_of_norm_latticePoint_eq_two_pow
    (hν : ∀ j, ‖latticePoint (ν j)‖ = 2 ^ j) : Function.Injective ν := fun j k h ↦
  Nat.pow_right_injective le_rfl (by exact_mod_cast (hν j).symm.trans (h ▸ hν k))

/-- The lacunary series `∑ⱼ aⱼ e_{ν j}`, with coefficients `Function.extend ν a 0`, lies in
`B^s_{p,q}(𝕋ᵈ)` exactly when `(2^{js} ‖aⱼ‖)ⱼ` is an `ℓ^q` sequence. -/
theorem memBesov_extend_iff (hIn : 1 ≤ φ.rIn) (hOut : φ.rOut ≤ 2)
    (hν : ∀ j, ‖latticePoint (ν j)‖ = 2 ^ j) {a : ℕ → ℂ} :
    MemBesov φ s p q (Function.extend ν a 0) ↔
      Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ‖a j‖) q := by
  rw [memBesov_iff_memℓp_of_support_subset_range hIn hOut hν
    (Function.support_extend_zero_subset.trans (Set.image_subset_range _ _))]
  simp only [(injective_of_norm_latticePoint_eq_two_pow hν).extend_apply]

namespace BesovSpace

variable [Fact (1 ≤ q)]

/-- **The norm of a lacunary series.** For `u ∈ B^s_{p,∞}(𝕋ᵈ)` supported on the frequencies `ν j`,
`‖ν j‖ = 2^j`, the norm is `‖u‖ = supⱼ 2^{js} ‖u(ν j)‖`. -/
theorem norm_eq_ciSup_of_support_subset_range (hIn : 1 ≤ φ.rIn) (hOut : φ.rOut ≤ 2)
    (hν : ∀ j, ‖latticePoint (ν j)‖ = 2 ^ j) {u : BesovSpace φ s p ∞}
    (hu : Function.support u.coeff ⊆ Set.range ν) :
    ‖u‖ = ⨆ j : ℕ, 2 ^ (s * j) * ‖u.coeff (ν j)‖ := by
  simp only [norm_eq_ciSup, norm_littlewoodPaleyBlockLp_eq_norm_apply hIn hOut hν hu]

/-- **The norm of a lacunary series.** For `q < ∞` and `u ∈ B^s_{p,q}(𝕋ᵈ)` supported on the
frequencies `ν j`, `‖ν j‖ = 2^j`, the norm is `‖u‖ = (∑ⱼ (2^{js} ‖u(ν j)‖)^q)^{1/q}`. -/
theorem norm_eq_tsum_rpow_of_support_subset_range (hIn : 1 ≤ φ.rIn) (hOut : φ.rOut ≤ 2)
    (hν : ∀ j, ‖latticePoint (ν j)‖ = 2 ^ j) (hq : q ≠ ∞) {u : BesovSpace φ s p q}
    (hu : Function.support u.coeff ⊆ Set.range ν) :
    ‖u‖ = (∑' j : ℕ, (2 ^ (s * j) * ‖u.coeff (ν j)‖) ^ q.toReal) ^ (1 / q.toReal) := by
  simp only [norm_eq_tsum_rpow hq, norm_littlewoodPaleyBlockLp_eq_norm_apply hIn hOut hν hu]

/-- **Lacunary series in the little space.** An element of `B^s_{p,∞}(𝕋ᵈ)` supported on the
frequencies `ν j`, `‖ν j‖ = 2^j`, lies in `b^s_{p,∞}(𝕋ᵈ)` exactly when its weighted coefficients
`2^{js} ‖u(ν j)‖` tend to `0`. -/
theorem mem_littleBesov_iff_tendsto_of_support_subset_range (hIn : 1 ≤ φ.rIn)
    (hOut : φ.rOut ≤ 2) (hν : ∀ j, ‖latticePoint (ν j)‖ = 2 ^ j) {u : BesovSpace φ s p ∞}
    (hu : Function.support u.coeff ⊆ Set.range ν) :
    u ∈ littleBesov φ s p ↔
      Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ‖u.coeff (ν j)‖) atTop (𝓝 0) := by
  simp only [mem_littleBesov_iff_tendsto, norm_littlewoodPaleyBlockLp_eq_norm_apply hIn hOut hν hu]

/-! ### The little space is a proper subspace -/

/-- **A lacunary series far from the little space.** If `1 ≤ φ.rIn` and `φ.rOut ≤ 2`, the
lacunary series `∑ⱼ 2^{-js} e_{2^j eᵢ}` along a coordinate axis has all its weighted blocks equal to
`1`. It has norm `1` in `B^s_{p,∞}(𝕋ᵈ)` and lies at distance `1` from the little space
`b^s_{p,∞}(𝕋ᵈ)`, so at distance at least `1` from every trigonometric polynomial. -/
theorem exists_norm_eq_one_infDist_littleBesov_eq_one [Nonempty d] (hIn : 1 ≤ φ.rIn)
    (hOut : φ.rOut ≤ 2) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ u : BesovSpace φ s p ∞, ‖u‖ = 1 ∧
      Metric.infDist u (littleBesov φ s p : Set (BesovSpace φ s p ∞)) = 1 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty d›
  set ν : ℕ → d → ℤ := fun j ↦ Pi.single i (2 ^ j)
  have hν (j : ℕ) : ‖latticePoint (ν j)‖ = 2 ^ j := by
    simp [ν, PiLp.norm_single]
  set a : ℕ → ℂ := fun j ↦ (((2 : ℝ) ^ (-(s * j)) : ℝ) : ℂ)
  have ha (j : ℕ) : (2 : ℝ) ^ (s * j) * ‖a j‖ = 1 := by
    rw [Complex.norm_of_nonneg (by positivity), Real.rpow_neg zero_le_two,
      mul_inv_cancel₀ (by positivity)]
  have hmem : MemBesov φ s p ∞ (Function.extend ν a 0) := by
    refine (memBesov_extend_iff hIn hOut hν).2 (memℓp_infty ⟨1, ?_⟩)
    rintro _ ⟨j, rfl⟩
    simp [ha j]
  set u : BesovSpace φ s p ∞ := ⟨Function.extend ν a 0, hmem⟩
  have hsupp : Function.support u.coeff ⊆ Set.range ν :=
    Function.support_extend_zero_subset.trans (Set.image_subset_range _ _)
  have hcoeff (j : ℕ) : u.coeff (ν j) = a j :=
    (injective_of_norm_latticePoint_eq_two_pow hν).extend_apply _ _ _
  have hblock (j : ℕ) : 2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ p j u.coeff‖ = 1 := by
    rw [norm_littlewoodPaleyBlockLp_eq_norm_apply hIn hOut hν hsupp, hcoeff, ha]
  have hnorm : ‖u‖ = 1 := by simp [norm_eq_ciSup, hblock]
  refine ⟨u, hnorm, le_antisymm ?_ ?_⟩
  · exact (Metric.infDist_le_dist_of_mem (x := u) (zero_mem _)).trans_eq
      (by rw [dist_zero_right, hnorm])
  · refine (Metric.le_infDist ⟨0, zero_mem _⟩).2 fun v hv ↦ ?_
    rw [dist_eq_norm]
    exact le_norm_sub_of_frequently_le hv (Frequently.of_forall fun j ↦ (hblock j).ge)

/-- **The trigonometric polynomials are not dense in `B^s_{p,∞}(𝕋ᵈ)`.** In positive dimension, for
every bump function `φ`, every `s` and every `1 ≤ p ≤ ∞`, the little space `b^s_{p,∞}(𝕋ᵈ)`, the
closure of the trigonometric polynomials, is a proper subspace of `B^s_{p,∞}(𝕋ᵈ)`. -/
theorem littleBesov_ne_top [Nonempty d] (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : littleBesov φ s p ≠ ⊤ := by
  intro h
  let φ₀ : ContDiffBump (0 : EuclideanSpace ℝ d) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨u, -, hdist⟩ :=
    exists_norm_eq_one_infDist_littleBesov_eq_one (φ := φ₀) le_rfl le_rfl s p
  have hmem : bumpEquiv φ₀ φ s p ∞ u ∈ littleBesov φ s p := h ▸ Submodule.mem_top
  rw [bumpEquiv_mem_littleBesov_iff] at hmem
  have h0 := Metric.infDist_zero_of_mem (s := (littleBesov φ₀ s p : Set (BesovSpace φ₀ s p ∞)))
    hmem
  rw [hdist] at h0
  exact one_ne_zero h0

end BesovSpace

end TauCeti.UnitAddTorus
