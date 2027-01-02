/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.LowPass
public import TauCeti.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.Torus.ProductSpectrum
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.AlmostDiagonal
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.DyadicSeries
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.Paraproduct.Decay
import TauCeti.Analysis.Normed.Lp.Holder
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecificLimits.DyadicSum

/-!
# Bony's paraproducts and resonant term on the torus

Let `ψ` be the dyadic partition of a smooth cutoff function `χ` on `ℝᵈ`, equal to `1` on the ball of
radius `ρ` and to `0` outside the ball of radius `R` (`TauCeti.IsDyadicTelescope`). Let `Pⱼ = ψⱼ(D)`
be its periodic blocks (`TauCeti.UnitAddTorus.dyadicBlockLp`) and `S_m = ∑_{k < m} Pₖ` its
low-frequency cut-offs (`TauCeti.UnitAddTorus.dyadicLowPassLp`). For formal Fourier series `u` and
`v` on the torus `𝕋ᵈ = UnitAddTorus d`, every product `Pₖ u · Pₗ v` is a trigonometric polynomial.
Grouping these products by the relative size of the two frequencies, with a gap `N`, gives **Bony's
decomposition** `u v = T_u v + T_v u + R(u, v)` of the product into

`T_u v = ∑ⱼ S_{j-N} u · Pⱼ v`, `T_v u = ∑ⱼ S_{j-N} v · Pⱼ u`,
`R(u, v) = ∑ⱼ Pⱼ u · ∑_{|k - j| ≤ N} Pₖ v`.

If `R < 2^N ρ`, the `j`-th term of a paraproduct has frequencies in an annulus of size `2^j`. In the
borderline case `R = 2^N ρ`, for instance `N = 1` and a cutoff function equal to `1` on the unit
ball and supported in the ball of radius `2`, the spectra of the two factors touch and the term may
also have low frequencies, but its `k`-th Littlewood–Paley block still decays like `2^{-M |k - j|}`
for every `M`, by
`TauCeti.UnitAddTorus.exists_norm_littlewoodPaleyBlockLp_dyadicLowPassLp_smul_dyadicBlockLp_le`. So
for `R ≤ 2^N ρ` the paraproduct is bounded between periodic Besov spaces of arbitrary regularity of
the high-frequency factor. The `j`-th term of the resonant part `R(u, v)` only has frequencies in a
ball of size `2^j`, so `R(u, v)` is defined when the sum of the two regularities is positive; here
`ψ` may be any smooth dyadic family. In these estimates `1/r = 1/p₁ + 1/p₂`, `1/q = 1/q₁ + 1/q₂`,
all exponents lie in `[1, ∞]`, and the constants do not depend on them. A series of trigonometric
polynomials converges here in the sense that each of its Fourier coefficients converges.

The periodic Besov spaces are those of a bump function `φ`, which need not be related to `χ`. The
paraproducts built from the Littlewood–Paley blocks of `φ` itself are the case `χ = φ`, `ρ = φ.rIn`,
`R = φ.rOut` (`ContDiffBump.isDyadicTelescope_inhomogeneousLittlewoodPaley`).

These are the periodic counterparts of
`TauCeti.IsDyadicTelescope.exists_hasSum_dyadicLowPass_smul_dyadicBlock_and_norm_le`,
`TauCeti.IsDyadicTelescope.exists_hasSum_dyadicLowPass_smul_dyadicBlock_and_norm_le_of_neg` and
`TauCeti.IsDyadicFamily.exists_hasSum_dyadicBlock_smul_sum_dyadicBlock_and_norm_le` on `ℝᵈ`.
Functions on the torus are scalar here, so the products commute and `T_v u` is the paraproduct
`T_u v` with the roles of `u` and `v` exchanged.

## Main declarations

* `TauCeti.UnitAddTorus.dyadicLowPassLp_smul_dyadicLowPassLp`: Bony's decomposition of
  `S_M u · S_M v`.
* `TauCeti.UnitAddTorus.BesovSpace.paraproductLpCLM`: the paraproduct
  `L^{p₁} × B^β_{p₂,q} → B^β_{r,q}`, `(f, v) ↦ T_f v`, for `β : ℝ`.
* `TauCeti.UnitAddTorus.BesovSpace.paraproductNegCLM`: the paraproduct
  `B^α_{p₁,q₁} × B^β_{p₂,q₂} → B^{α+β}_{r,q}`, `(u, v) ↦ T_u v`, for `α < 0` and `β : ℝ`.
* `TauCeti.UnitAddTorus.BesovSpace.resonantCLM`: the resonant term
  `B^α_{p₁,q₁} × B^β_{p₂,q₂} → B^{α+β}_{r,q}` for `α + β > 0`.
* `TauCeti.UnitAddTorus.BesovSpace.exists_norm_paraproductLpCLM_le`,
  `TauCeti.UnitAddTorus.BesovSpace.exists_norm_paraproductNegCLM_le` and
  `TauCeti.UnitAddTorus.BesovSpace.exists_norm_resonantCLM_le`: their operator norms are bounded
  uniformly in the exponents.
* `TauCeti.UnitAddTorus.BesovSpace.paraproductLpCLM_eq_zero_of_dyadicBlockLp_eq_zero`,
  `TauCeti.UnitAddTorus.BesovSpace.paraproductNegCLM_eq_zero_of_dyadicBlockLp_eq_zero` and
  `TauCeti.UnitAddTorus.BesovSpace.coeff_resonantCLM_of_dyadicBlockLp_eq_zero`: for two
  factors carried by the same block, both paraproducts vanish and the resonant term is the product.

## References

* J.-M. Bony, *Calcul symbolique et propagation des singularités pour les équations aux dérivées
  partielles non linéaires*, Ann. Sci. École Norm. Sup. (4) 14 (1981), 209–246.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.8
  (Theorems 2.82 and 2.85).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal FourierTransform lp

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

-- The periodic Besov spaces live on `Lᵖ` for the product of the Haar probability measures on the
-- circle factors, the volume this scope gives; use it here as well.
open scoped TauCeti.UnitAddTorus.Haar

/-! ### Products of blocks -/

section Products

variable {ψ : ℕ → EuclideanSpace ℝ d → ℝ} {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
  [p₁.HolderTriple p₂ r]

/-- **Bony's decomposition.** For every gap `N`, the product of the low-frequency cut-offs
`S_M c · S_M c' = ∑_{k, l < M} Pₖ c · Pₗ c'` splits into the truncated paraproducts
`∑_{j < M} S_{j-N} c · Pⱼ c'` (the pairs with `k + N < l`) and `∑_{j < M} Pⱼ c · S_{j-N} c'` (the
pairs with `l + N < k`) and the truncated resonant part, the pairs with `|k - l| ≤ N`. -/
theorem dyadicLowPassLp_smul_dyadicLowPassLp (hψ : IsDyadicFamily ψ) (N M : ℕ)
    (c c' : (d → ℤ) → ℂ) :
    (dyadicLowPassLp hψ p₁ M c • dyadicLowPassLp hψ p₂ M c' :
      Lp ℂ r (volume : Measure (UnitAddTorus d))) =
      ∑ j ∈ Finset.range M, (dyadicLowPassLp hψ p₁ (j - N) c • dyadicBlockLp hψ p₂ j c' :
        Lp ℂ r (volume : Measure (UnitAddTorus d))) +
      ∑ j ∈ Finset.range M, (dyadicBlockLp hψ p₁ j c • dyadicLowPassLp hψ p₂ (j - N) c' :
        Lp ℂ r (volume : Measure (UnitAddTorus d))) +
      ∑ j ∈ Finset.range M, (dyadicBlockLp hψ p₁ j c •
        ∑ k ∈ (Finset.range M).filter (fun k ↦ k ≤ j + N ∧ j ≤ k + N),
          dyadicBlockLp hψ p₂ k c' : Lp ℂ r (volume : Measure (UnitAddTorus d))) := by
  rw [dyadicLowPassLp_eq_sum, dyadicLowPassLp_eq_sum, Lp.sum_smul,
    Finset.sum_congr rfl fun k _ ↦ Lp.smul_sum _ _ _, Finset.sum_range_sum_range_split_gap N]
  simp only [dyadicLowPassLp_eq_sum, Lp.sum_smul, Lp.smul_sum]

/-- **The frequencies of a term of the resonant part.** Suppose that the pieces `ψⱼ` of a smooth
dyadic family are supported in the balls of radius `2^j b`. If every index in `t` is at most
`j + N`, then the Fourier coefficients of `Pⱼ c · ∑_{k ∈ t} Pₖ c'` vanish outside the ball of
radius `2^j (1 + 2^N) b`. -/
theorem mFourierCoeff_dyadicBlockLp_smul_sum_eq_zero (hψ : IsDyadicFamily ψ) {b : ℝ} (hb : 0 ≤ b)
    (hψb : ∀ (j : ℕ) (ξ : EuclideanSpace ℝ d), ψ j ξ ≠ 0 → ‖ξ‖ ≤ 2 ^ j * b) {N j : ℕ} {t : Finset ℕ}
    (ht : ∀ k ∈ t, k ≤ j + N) (c c' : (d → ℤ) → ℂ) {n : d → ℤ}
    (hn : 2 ^ j * ((1 + 2 ^ N) * b) < ‖latticePoint n‖) :
    mFourierCoeff (dyadicBlockLp hψ p₁ j c • ∑ k ∈ t, dyadicBlockLp hψ p₂ k c' :
      Lp ℂ r (volume : Measure (UnitAddTorus d))) n = 0 := by
  have hblock {p : ℝ≥0∞} [Fact (1 ≤ p)] {i : ℕ} {c : (d → ℤ) → ℂ} {m : d → ℤ}
      (hm : 2 ^ i * b < ‖latticePoint m‖) : mFourierCoeff (dyadicBlockLp hψ p i c) m = 0 := by
    rw [mFourierCoeff_dyadicBlockLp, not_imp_comm.1 (hψb i _) hm.not_ge, Complex.ofReal_zero,
      zero_mul]
  refine mFourierCoeff_lpSMul_eq_zero_of_add_lt_norm (R₂ := 2 ^ (j + N) * b)
    (fun _ ↦ hblock) (fun m hm ↦ ?_) (lt_of_eq_of_lt (by ring) hn)
  rw [← mFourierCoeffCLM_apply, map_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [mFourierCoeffCLM_apply]
  refine hblock (lt_of_le_of_lt ?_ hm)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (ht k hk)) hb

/-- **Vanishing of a term of the paraproduct `T_c c'`.** If for every `k` with `k + N < j` one of
the blocks `Pₖ c` and `Pⱼ c'` vanishes, then `S_{j-N} c · Pⱼ c' = 0`. -/
theorem dyadicLowPassLp_smul_dyadicBlockLp_eq_zero (hψ : IsDyadicFamily ψ) (N j : ℕ)
    {c c' : (d → ℤ) → ℂ}
    (h : ∀ k, k + N < j → dyadicBlockLp hψ p₁ k c = 0 ∨ dyadicBlockLp hψ p₂ j c' = 0) :
    (dyadicLowPassLp hψ p₁ (j - N) c • dyadicBlockLp hψ p₂ j c' :
      Lp ℂ r (volume : Measure (UnitAddTorus d))) = 0 := by
  by_cases hj : dyadicBlockLp hψ p₂ j c' = 0
  · rw [hj, Lp.smul_zero]
  · rw [dyadicLowPassLp_eq_sum, Finset.sum_eq_zero fun k hk ↦
      (h k (by rw [Finset.mem_range] at hk; omega)).resolve_right hj, Lp.zero_smul]

end Products

namespace BesovSpace

/-! ### The paraproducts -/

section Paraproduct

variable {φ : ContDiffBump (0 : EuclideanSpace ℝ d)} {ψ : ℕ → EuclideanSpace ℝ d → ℝ}
  {χ : EuclideanSpace ℝ d → ℝ} {ρ R : ℝ} {N : ℕ} {α β : ℝ}
  {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)] [p₁.HolderTriple p₂ r]
  [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)]

variable (p₁ p₂ r) in
/-- The coefficients of the `j`-th term `S_{j-N} c · Pⱼ c'` of a paraproduct, as a bilinear map. -/
private def paraproductTerm (hψ : IsDyadicFamily ψ) (N j : ℕ) :
    ((d → ℤ) → ℂ) →ₗ[ℂ] ((d → ℤ) → ℂ) →ₗ[ℂ] (d → ℤ) → ℂ :=
  ((Lp.lpSMulₗ ℂ (r := r)).compl₁₂ (dyadicLowPassLp hψ p₁ (j - N))
    (dyadicBlockLp hψ p₂ j)).compr₂ (mFourierCoeffLpₗ r)

private theorem paraproductTerm_apply (hψ : IsDyadicFamily ψ) (N j : ℕ) (c c' : (d → ℤ) → ℂ) :
    paraproductTerm p₁ p₂ r hψ N j c c' =
      mFourierCoeff (dyadicLowPassLp hψ p₁ (j - N) c • dyadicBlockLp hψ p₂ j c' :
        Lp ℂ r (volume : Measure (UnitAddTorus d))) := by
  simp [paraproductTerm]

/-- **The paraproduct estimate** for weighted sequences: if `2^{jα} ‖S_j c‖_{p₁} ≤ aⱼ` and
`2^{jβ} ‖Pⱼ c'‖_{p₂} ≤ bⱼ` with `a ∈ ℓ^{q₁}` and `b ∈ ℓ^{q₂}`, the paraproduct `T_c c'` lies in
`B^{α+β}_{r,q}(𝕋ᵈ)`, with norm at most `C ‖a‖ ‖b‖`. The regularity `α + β` is called `γ`. -/
private theorem exists_hasSum_paraproductTerm (h : IsDyadicTelescope χ ρ R ψ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) (hN : R ≤ 2 ^ N * ρ) {α β γ : ℝ}
    (hγ : α + β = γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q]
      (c c' : (d → ℤ) → ℂ) (a : lp (fun _ : ℕ ↦ ℝ) q₁) (b : lp (fun _ : ℕ ↦ ℝ) q₂),
      (∀ j : ℕ, 2 ^ (α * j) * ‖dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p₁ j c‖ ≤ a j) →
      (∀ j : ℕ, 2 ^ (β * j) * ‖dyadicBlockLp h.isDyadicPartition.toIsDyadicFamily p₂ j c'‖ ≤ b j) →
      ∃ w : BesovSpace φ γ r q,
        HasSum (fun j ↦ paraproductTerm p₁ p₂ r h.isDyadicPartition.toIsDyadicFamily N j c c')
          w.coeff ∧ ‖w‖ ≤ C * (‖a‖ * ‖b‖) := by
  obtain ⟨C, hC, hdecay⟩ :=
    exists_norm_littlewoodPaleyBlockLp_dyadicLowPassLp_smul_dyadicBlockLp_le h φ hN (⌊|γ|⌋₊ + 1)
  refine ⟨C * ∑' i : ℤ, ((2 : ℝ) ^ (|γ| - (⌊|γ|⌋₊ + 1 : ℕ))) ^ i.natAbs,
    mul_nonneg hC (tsum_nonneg fun _ ↦ by positivity),
    fun {p₁ p₂ r q₁ q₂ q} _ _ _ _ _ _ _ _ c c' a b ha hb ↦ ?_⟩
  obtain ⟨w, hw, hwn⟩ := exists_hasSum_coeff_and_norm_le_of_littlewoodPaleyBlockLp_le (φ := φ)
    (p := r) (s := γ) (by exact_mod_cast Nat.lt_floor_add_one |γ|) hC
    (fun j ↦ paraproductTerm p₁ p₂ r h.isDyadicPartition.toIsDyadicFamily N j c c')
    (lp.mulL ℝ ℝ q a b) fun k j ↦ by
      rw [paraproductTerm_apply, lp.mulL_apply_apply]
      refine (mul_le_mul_of_nonneg_left (hdecay c c' k j) (by positivity)).trans ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc 2 ^ (γ * j) * (‖dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p₁ j c‖ *
            ‖dyadicBlockLp h.isDyadicPartition.toIsDyadicFamily p₂ j c'‖)
          = (2 ^ (α * j) * ‖dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p₁ j c‖) *
              (2 ^ (β * j) * ‖dyadicBlockLp h.isDyadicPartition.toIsDyadicFamily p₂ j c'‖) := by
            rw [← hγ, add_mul, Real.rpow_add two_pos]
            ring
        _ ≤ a j * b j := mul_le_mul (ha j) (hb j) (by positivity)
            ((by positivity : (0 : ℝ) ≤ _).trans (ha j))
  refine ⟨w, hw, hwn.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (lp.norm_mulL_apply_apply_le ℝ ℝ q a b)
    (mul_nonneg hC (tsum_nonneg fun _ ↦ by positivity))

/-- The paraproduct `T_f v` for `f ∈ L^{p₁}(𝕋ᵈ)`. -/
private theorem exists_paraproductLp (h : IsDyadicTelescope χ ρ R ψ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) (hN : R ≤ 2 ^ N * ρ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q)] (f : Lp ℂ p₁ (volume : Measure (UnitAddTorus d)))
      (v : BesovSpace φ β p₂ q), ∃ w : BesovSpace φ β r q,
        HasSum (fun j ↦ (paraproductTerm p₁ p₂ r h.isDyadicPartition.toIsDyadicFamily N j).compl₁₂
          (mFourierCoeffLpₗ p₁) (coeffₗ φ β p₂ q) f v) w.coeff ∧ ‖w‖ ≤ C * ‖f‖ * ‖v‖ := by
  obtain ⟨C, hC, hsum⟩ := exists_hasSum_paraproductTerm h φ hN (zero_add β)
  obtain ⟨K, hK, hKv⟩ :=
    exists_norm_weightedDyadicBlocks_le h.isDyadicPartition.toIsDyadicFamily φ β
  set A : ℝ := ∫ x, ‖𝓕⁻ (fun ξ ↦ (χ ξ : ℂ)) x‖
  have : 0 ≤ A := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨C * A * K, by positivity, fun {p₁ p₂ r q} _ _ _ _ _ f v ↦ ?_⟩
  -- The cut-offs `S_j f` are bounded by the constant sequence `A ‖f‖ ∈ ℓ^∞`.
  set a : lp (fun _ : ℕ ↦ ℝ) ∞ := ⟨fun _ ↦ A * ‖f‖, memℓp_infty ⟨_, by rintro _ ⟨_, rfl⟩; rfl⟩⟩
  -- The entries of the anonymous `lp` element `a` are its defining constant sequence by
  -- definition: `lp` coerces through `Subtype.val` and has no lemma evaluating an anonymous
  -- constructor.
  have ha (j : ℕ) : a j = A * ‖f‖ := rfl
  obtain ⟨w, hw, hwn⟩ := hsum (p₁ := p₁) (r := r) (q := q) (mFourierCoeff f) v.coeff a
    (lp.toNorm (weightedDyadicBlocks h.isDyadicPartition.toIsDyadicFamily v)) (fun j ↦ by
      rw [ha, zero_mul, Real.rpow_zero, one_mul]
      exact norm_dyadicLowPassLp_mFourierCoeff_le h _ f)
    fun j ↦ by rw [lp.coe_toNorm, norm_weightedDyadicBlocks_apply]
  refine ⟨w, by simpa using hw, hwn.trans ?_⟩
  have han : ‖a‖ ≤ A * ‖f‖ := lp.norm_le_of_forall_le (by positivity) fun j ↦ by
    rw [ha, Real.norm_of_nonneg (by positivity)]
  rw [lp.norm_toNorm]
  calc C * (‖a‖ * ‖weightedDyadicBlocks h.isDyadicPartition.toIsDyadicFamily v‖)
      ≤ C * (A * ‖f‖ * (K * ‖v‖)) := by gcongr; exact hKv v
    _ = _ := by ring

variable (r) in
/-- **Bony's paraproduct on the torus with a low-frequency factor in `L^{p₁}(𝕋ᵈ)`** (Bahouri, Chemin
and Danchin, Theorem 2.82). Let `ψ` be the dyadic partition of a smooth cutoff function with radii
`ρ` and `R`. For `R ≤ 2^N ρ` and any `β : ℝ`, the series `T_f v = ∑ⱼ S_{j-N} f · Pⱼ v` defines a
continuous bilinear map `L^{p₁}(𝕋ᵈ) × B^β_{p₂,q}(𝕋ᵈ) → B^β_{r,q}(𝕋ᵈ)` for `1/r = 1/p₁ + 1/p₂`. -/
def paraproductLpCLM (h : IsDyadicTelescope χ ρ R ψ) (hN : R ≤ 2 ^ N * ρ) :
    Lp ℂ p₁ (volume : Measure (UnitAddTorus d)) →L[ℂ] BesovSpace φ β p₂ q →L[ℂ]
      BesovSpace φ β r q :=
  mkContinuousOfHasSum₂ _ (exists_paraproductLp h φ hN β).choose_spec.2

/-- The Fourier coefficients of `paraproductLpCLM r h hN f v` are those of the series
`∑ⱼ S_{j-N} f · Pⱼ v`. -/
theorem hasSum_paraproductLpCLM (h : IsDyadicTelescope χ ρ R ψ) (hN : R ≤ 2 ^ N * ρ)
    (f : Lp ℂ p₁ (volume : Measure (UnitAddTorus d))) (v : BesovSpace φ β p₂ q) :
    HasSum (fun j ↦ mFourierCoeff
      (dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p₁ (j - N) (mFourierCoeff f) •
        dyadicBlockLp h.isDyadicPartition.toIsDyadicFamily p₂ j v.coeff :
          Lp ℂ r (volume : Measure (UnitAddTorus d))))
      (paraproductLpCLM r h hN f v).coeff := by
  rw [paraproductLpCLM]
  exact (hasSum_mkContinuousOfHasSum₂ _ _ f v).congr_fun fun j ↦ by
    simp [paraproductTerm_apply]

/-- **The operator norm of `paraproductLpCLM`** is bounded by a constant depending only on `ψ`, `φ`,
`N` and `β`, independently of the exponents. -/
theorem exists_norm_paraproductLpCLM_le (h : IsDyadicTelescope χ ρ R ψ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) (hN : R ≤ 2 ^ N * ρ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q)],
      ‖paraproductLpCLM (φ := φ) (β := β) (p₁ := p₁) (p₂ := p₂) (q := q) r h hN‖ ≤ C :=
  ⟨_, (exists_paraproductLp h φ hN β).choose_spec.1, fun {_ _ _ _} _ _ _ _ _ ↦ by
    rw [paraproductLpCLM]
    exact norm_mkContinuousOfHasSum₂_le _ _ (exists_paraproductLp h φ hN β).choose_spec.1⟩

/-- The paraproduct `T_u v` for `u` of negative regularity. -/
private theorem exists_paraproductNeg (h : IsDyadicTelescope χ ρ R ψ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) (hN : R ≤ 2 ^ N * ρ) (hα : α < 0) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q]
      (u : BesovSpace φ α p₁ q₁) (v : BesovSpace φ β p₂ q₂), ∃ w : BesovSpace φ (α + β) r q,
        HasSum (fun j ↦ (paraproductTerm p₁ p₂ r h.isDyadicPartition.toIsDyadicFamily N j).compl₁₂
          (coeffₗ φ α p₁ q₁) (coeffₗ φ β p₂ q₂) u v) w.coeff ∧ ‖w‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨C, hC, hsum⟩ := exists_hasSum_paraproductTerm (α := α) (β := β) h φ hN rfl
  obtain ⟨K₁, hK₁, hKu⟩ :=
    exists_norm_weightedDyadicBlocks_le h.isDyadicPartition.toIsDyadicFamily φ α
  obtain ⟨K₂, hK₂, hKv⟩ :=
    exists_norm_weightedDyadicBlocks_le h.isDyadicPartition.toIsDyadicFamily φ β
  have hden : 0 ≤ ((2 : ℝ) ^ (-α) - 1)⁻¹ :=
    inv_nonneg.2 (sub_nonneg.2 (Real.one_lt_rpow one_lt_two (neg_pos.2 hα)).le)
  refine ⟨C * (2 ^ (-α) - 1)⁻¹ * K₁ * K₂, by positivity,
    fun {p₁ p₂ r q₁ q₂ q} _ _ _ _ _ _ _ _ u v ↦ ?_⟩
  obtain ⟨a, ha, han⟩ :=
    exists_lp_dyadicLowPassLp_sub_le_of_neg h.isDyadicPartition.toIsDyadicFamily hα 0 u
  obtain ⟨w, hw, hwn⟩ := hsum (r := r) (q := q) u.coeff v.coeff a
    (lp.toNorm (weightedDyadicBlocks h.isDyadicPartition.toIsDyadicFamily v)) ha
    fun j ↦ by rw [lp.coe_toNorm, norm_weightedDyadicBlocks_apply]
  refine ⟨w, by simpa using hw, hwn.trans ?_⟩
  rw [lp.norm_toNorm]
  calc C * (‖a‖ * ‖weightedDyadicBlocks h.isDyadicPartition.toIsDyadicFamily v‖)
      ≤ C * ((2 ^ (-α) - 1)⁻¹ * (K₁ * ‖u‖) * (K₂ * ‖v‖)) := by
        gcongr
        exacts [han.trans (by gcongr; exact hKu u), hKv v]
    _ = _ := by ring

variable [q₁.HolderTriple q₂ q]

variable (r q) in
/-- **Bony's paraproduct on the torus at negative regularity** (Bahouri, Chemin and Danchin,
Theorem 2.82). Let `ψ` be the dyadic partition of a smooth cutoff function with radii `ρ` and
`R`. For `R ≤ 2^N ρ`, `α < 0` and any `β : ℝ`, the series
`T_u v = ∑ⱼ S_{j-N} u · Pⱼ v` defines a continuous bilinear map
`B^α_{p₁,q₁}(𝕋ᵈ) × B^β_{p₂,q₂}(𝕋ᵈ) → B^{α+β}_{r,q}(𝕋ᵈ)` for `1/r = 1/p₁ + 1/p₂` and
`1/q = 1/q₁ + 1/q₂`. -/
def paraproductNegCLM (h : IsDyadicTelescope χ ρ R ψ) (hN : R ≤ 2 ^ N * ρ) (hα : α < 0) :
    BesovSpace φ α p₁ q₁ →L[ℂ] BesovSpace φ β p₂ q₂ →L[ℂ] BesovSpace φ (α + β) r q :=
  mkContinuousOfHasSum₂ _ (exists_paraproductNeg h φ hN hα β).choose_spec.2

/-- The Fourier coefficients of `paraproductNegCLM r q h hN hα u v` are those of the series
`∑ⱼ S_{j-N} u · Pⱼ v`. -/
theorem hasSum_paraproductNegCLM (h : IsDyadicTelescope χ ρ R ψ) (hN : R ≤ 2 ^ N * ρ) (hα : α < 0)
    (u : BesovSpace φ α p₁ q₁) (v : BesovSpace φ β p₂ q₂) :
    HasSum (fun j ↦ mFourierCoeff
      (dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p₁ (j - N) u.coeff •
        dyadicBlockLp h.isDyadicPartition.toIsDyadicFamily p₂ j v.coeff :
          Lp ℂ r (volume : Measure (UnitAddTorus d))))
      (paraproductNegCLM r q h hN hα u v).coeff := by
  rw [paraproductNegCLM]
  exact (hasSum_mkContinuousOfHasSum₂ _ _ u v).congr_fun fun j ↦ by simp [paraproductTerm_apply]

omit [q₁.HolderTriple q₂ q] in
/-- **The operator norm of `paraproductNegCLM`** is bounded by a constant depending only on `ψ`,
`φ`, `N`, `α` and `β`, independently of the exponents. -/
theorem exists_norm_paraproductNegCLM_le (h : IsDyadicTelescope χ ρ R ψ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) (hN : R ≤ 2 ^ N * ρ) (hα : α < 0) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q],
      ‖paraproductNegCLM (φ := φ) (β := β) (p₁ := p₁) (p₂ := p₂) (q₁ := q₁) (q₂ := q₂)
        r q h hN hα‖ ≤ C :=
  ⟨_, (exists_paraproductNeg h φ hN hα β).choose_spec.1, fun {_ _ _ _ _ _} _ _ _ _ _ _ _ _ ↦ by
    rw [paraproductNegCLM]
    exact norm_mkContinuousOfHasSum₂_le _ _ (exists_paraproductNeg h φ hN hα β).choose_spec.1⟩

end Paraproduct

/-! ### The resonant term -/

section Resonant

variable {φ : ContDiffBump (0 : EuclideanSpace ℝ d)} {ψ : ℕ → EuclideanSpace ℝ d → ℝ} {α β : ℝ}
  {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)] [p₁.HolderTriple p₂ r]
  [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)]

variable (p₁ p₂ r) in
/-- The coefficients of the `j`-th term `Pⱼ c · ∑_{|k - j| ≤ N} Pₖ c'` of the resonant part, as a
bilinear map. -/
private def resonantTerm (hψ : IsDyadicFamily ψ) (N j : ℕ) :
    ((d → ℤ) → ℂ) →ₗ[ℂ] ((d → ℤ) → ℂ) →ₗ[ℂ] (d → ℤ) → ℂ :=
  ((Lp.lpSMulₗ ℂ (r := r)).compl₁₂ (dyadicBlockLp hψ p₁ j)
    (∑ k ∈ Finset.Icc (j - N) (j + N), dyadicBlockLp hψ p₂ k)).compr₂ (mFourierCoeffLpₗ r)

private theorem resonantTerm_apply (hψ : IsDyadicFamily ψ) (N j : ℕ) (c c' : (d → ℤ) → ℂ) :
    resonantTerm p₁ p₂ r hψ N j c c' = mFourierCoeff (dyadicBlockLp hψ p₁ j c •
      ∑ k ∈ Finset.Icc (j - N) (j + N), dyadicBlockLp hψ p₂ k c' :
        Lp ℂ r (volume : Measure (UnitAddTorus d))) := by
  simp only [resonantTerm, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    Lp.lpSMulₗ_apply_apply, LinearMap.coe_sum, Finset.sum_apply, mFourierCoeffLpₗ_apply]

omit [Fact (1 ≤ r)] in
/-- The product of a block with a sum of blocks of nearby index `k`, `|k - j| ≤ N`. -/
private theorem norm_block_smul_sum_le (hψ : IsDyadicFamily ψ) {N j : ℕ} {t : Finset ℕ}
    (ht : t ⊆ Finset.Icc (j - N) (j + N)) (c c' : (d → ℤ) → ℂ) :
    ‖(dyadicBlockLp hψ p₁ j c • ∑ k ∈ t, dyadicBlockLp hψ p₂ k c' :
        Lp ℂ r (volume : Measure (UnitAddTorus d)))‖ ≤
      ‖dyadicBlockLp hψ p₁ j c‖ *
        ∑ k ∈ Finset.Icc (j - N) (j + N), ‖dyadicBlockLp hψ p₂ k c'‖ := by
  refine (Lp.norm_smul_le _ _).trans ?_
  gcongr
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg ht fun _ _ _ ↦ norm_nonneg _)

/-- The resonant term, for `α + β > 0`. -/
private theorem exists_resonant (hψ : IsDyadicFamily ψ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) (N : ℕ) (hαβ : 0 < α + β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q]
      (u : BesovSpace φ α p₁ q₁) (v : BesovSpace φ β p₂ q₂), ∃ w : BesovSpace φ (α + β) r q,
        HasSum (fun j ↦ (resonantTerm p₁ p₂ r hψ N j).compl₁₂ (coeffₗ φ α p₁ q₁)
          (coeffₗ φ β p₂ q₂) u v) w.coeff ∧ ‖w‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨_, b₀, -, hb₀⟩ := hψ.exists_norm_le_and_le_one_add_norm
  have hb0 : 0 ≤ max b₀ 0 := le_max_right _ _
  have hψb (j : ℕ) (ξ : EuclideanSpace ℝ d) (hξ : ψ j ξ ≠ 0) : ‖ξ‖ ≤ 2 ^ j * max b₀ 0 :=
    (hb₀ j ξ hξ).1.trans (by gcongr; exact le_max_left _ _)
  obtain ⟨C, hC, h⟩ := exists_hasSum_coeff_and_norm_le_of_ball φ hαβ ((1 + 2 ^ N) * max b₀ 0)
  obtain ⟨K₁, hK₁, hKu⟩ := exists_norm_weightedDyadicBlocks_le hψ φ α
  obtain ⟨K₂, hK₂, hKv⟩ := exists_norm_weightedDyadicBlocks_le hψ φ β
  set K : ℝ := 2 ^ (|β| * (N + 1 : ℕ))
  have hK : 0 ≤ K := by positivity
  refine ⟨C * K * (2 * (N + 1 : ℕ)) * K₁ * K₂, by positivity,
    fun {p₁ p₂ r q₁ q₂ q} _ _ _ _ _ _ _ _ u v ↦ ?_⟩
  obtain ⟨b, hb, hbn⟩ :=
    lp.exists_eq_sum_Ico_sub_add_and_norm_le (lp.toNorm (weightedDyadicBlocks hψ v)) (N + 1)
  obtain ⟨w, hw, hwn⟩ := h
    (fun j ↦ (dyadicBlockLp hψ p₁ j u.coeff •
      ∑ k ∈ Finset.Icc (j - N) (j + N), dyadicBlockLp hψ p₂ k v.coeff :
        Lp ℂ r (volume : Measure (UnitAddTorus d))))
    (K • lp.mulL ℝ ℝ q (lp.toNorm (weightedDyadicBlocks hψ u)) b)
    (fun j n ↦ mFourierCoeff_dyadicBlockLp_smul_sum_eq_zero hψ hb0 hψb
      (fun k hk ↦ (Finset.mem_Icc.1 hk).2) _ _) fun j ↦ by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.mulL_apply_apply, hb]
      simp only [lp.coe_toNorm, norm_weightedDyadicBlocks_apply]
      exact (mul_le_mul_of_nonneg_left (norm_block_smul_sum_le hψ subset_rfl _ _)
        (by positivity)).trans (two_rpow_mul_mul_sum_Icc_le α β N j
          (x := fun i ↦ ‖dyadicBlockLp hψ p₁ i u.coeff‖) (norm_nonneg _)
          fun _ _ ↦ norm_nonneg _)
  refine ⟨w, by simpa [resonantTerm_apply] using hw, hwn.trans ?_⟩
  rw [lp.norm_toNorm] at hbn
  rw [norm_smul, Real.norm_of_nonneg hK]
  calc C * (K * ‖lp.mulL ℝ ℝ q (lp.toNorm (weightedDyadicBlocks hψ u)) b‖)
      ≤ C * (K * (K₁ * ‖u‖ * (2 * (N + 1 : ℕ) * (K₂ * ‖v‖)))) := by
        gcongr
        refine (lp.norm_mulL_apply_apply_le ℝ ℝ q _ b).trans ?_
        rw [lp.norm_toNorm]
        gcongr
        exacts [hKu u, hbn.trans (by gcongr; exact hKv v)]
    _ = _ := by ring

section CLM

variable [q₁.HolderTriple q₂ q]

variable (r q) in
/-- **Bony's resonant term on the torus** (Bahouri, Chemin and Danchin, Theorem 2.85). For a smooth
dyadic family `ψ`, any gap `N : ℕ` and `0 < α + β`, the series
`R(u, v) = ∑ⱼ Pⱼ u · ∑_{|k - j| ≤ N} Pₖ v` defines a continuous bilinear map
`B^α_{p₁,q₁}(𝕋ᵈ) × B^β_{p₂,q₂}(𝕋ᵈ) → B^{α+β}_{r,q}(𝕋ᵈ)` for `1/r = 1/p₁ + 1/p₂` and
`1/q = 1/q₁ + 1/q₂`. -/
def resonantCLM (hψ : IsDyadicFamily ψ) (N : ℕ) (hαβ : 0 < α + β) :
    BesovSpace φ α p₁ q₁ →L[ℂ] BesovSpace φ β p₂ q₂ →L[ℂ] BesovSpace φ (α + β) r q :=
  mkContinuousOfHasSum₂ _ (exists_resonant hψ φ N hαβ).choose_spec.2

/-- The Fourier coefficients of `resonantCLM r q hψ N hαβ u v` are those of the resonant series
`∑ⱼ Pⱼ u · ∑_{|k - j| ≤ N} Pₖ v`. -/
theorem hasSum_resonantCLM (hψ : IsDyadicFamily ψ) (N : ℕ) (hαβ : 0 < α + β)
    (u : BesovSpace φ α p₁ q₁) (v : BesovSpace φ β p₂ q₂) :
    HasSum (fun j ↦ mFourierCoeff (dyadicBlockLp hψ p₁ j u.coeff •
      ∑ k ∈ Finset.Icc (j - N) (j + N), dyadicBlockLp hψ p₂ k v.coeff :
        Lp ℂ r (volume : Measure (UnitAddTorus d)))) (resonantCLM r q hψ N hαβ u v).coeff := by
  rw [resonantCLM]
  exact (hasSum_mkContinuousOfHasSum₂ _ _ u v).congr_fun fun j ↦ by simp [resonantTerm_apply]

omit [q₁.HolderTriple q₂ q] in
/-- **The operator norm of `resonantCLM`** is bounded by a constant depending only on `ψ`, `φ`, `N`,
`α` and `β`, independently of the exponents. -/
theorem exists_norm_resonantCLM_le (hψ : IsDyadicFamily ψ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) (N : ℕ) (hαβ : 0 < α + β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q],
      ‖resonantCLM (φ := φ) (p₁ := p₁) (p₂ := p₂) (q₁ := q₁) (q₂ := q₂) r q hψ N hαβ‖ ≤ C :=
  ⟨_, (exists_resonant hψ φ N hαβ).choose_spec.1, fun {_ _ _ _ _ _} _ _ _ _ _ _ _ _ ↦ by
    rw [resonantCLM]
    exact norm_mkContinuousOfHasSum₂_le _ _ (exists_resonant hψ φ N hαβ).choose_spec.1⟩

end CLM

/-- The resonant series is absolutely summable in `Lʳ(𝕋ᵈ)`, uniformly over restrictions of the inner
sums. -/
private theorem summable_norm_mul_sum_norm (hψ : IsDyadicFamily ψ) (N : ℕ) (hαβ : 0 < α + β)
    (u : BesovSpace φ α p₁ q₁) (v : BesovSpace φ β p₂ q₂) :
    Summable fun j ↦ ‖dyadicBlockLp hψ p₁ j u.coeff‖ *
      ∑ k ∈ Finset.Icc (j - N) (j + N), ‖dyadicBlockLp hψ p₂ k v.coeff‖ := by
  have hρ : (2 : ℝ) ^ (-(α + β)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hαβ)
  have hle (j : ℕ) : ∑ k ∈ Finset.Ico (j - (N + 1)) (j + (N + 1)),
      2 ^ (β * k) * ‖dyadicBlockLp hψ p₂ k v.coeff‖ ≤
        (2 * N + 2) • ‖weightedDyadicBlocks hψ v‖ :=
    (Finset.sum_le_card_nsmul _ _ _ fun k _ ↦ rpow_mul_norm_dyadicBlockLp_le hψ v k).trans
      (nsmul_le_nsmul_left (norm_nonneg _) (by rw [Nat.card_Ico]; omega))
  refine ((summable_geometric_of_lt_one (by positivity) hρ).mul_left
    (2 ^ (|β| * (N + 1 : ℕ)) *
      (‖weightedDyadicBlocks hψ u‖ * (2 * N + 2) • ‖weightedDyadicBlocks hψ v‖))).of_nonneg_of_le
    (fun j ↦ by positivity) fun j ↦ Real.le_mul_rpow_neg_pow_of_rpow_mul_le two_pos ?_
  refine (two_rpow_mul_mul_sum_Icc_le α β N j
    (x := fun i ↦ ‖dyadicBlockLp hψ p₁ i u.coeff‖) (norm_nonneg _)
    fun _ _ ↦ norm_nonneg _).trans ?_
  gcongr
  exacts [rpow_mul_norm_dyadicBlockLp_le hψ u j, hle j]

/-- **Convergence of the truncated resonant sums.** For `0 < α + β`, the truncated resonant sums
`∑_{j < M} Pⱼ u · ∑_{k < M, |k - j| ≤ N} Pₖ v` of Bony's decomposition of `S_M u · S_M v`
(`TauCeti.UnitAddTorus.dyadicLowPassLp_smul_dyadicLowPassLp`) converge to
`resonantCLM r q hψ N hαβ u v`. -/
theorem tendsto_mFourierCoeff_sum_resonantCLM [q₁.HolderTriple q₂ q] (hψ : IsDyadicFamily ψ)
    (N : ℕ) (hαβ : 0 < α + β) (u : BesovSpace φ α p₁ q₁) (v : BesovSpace φ β p₂ q₂) (n : d → ℤ) :
    Tendsto (fun M ↦ mFourierCoeff (∑ j ∈ Finset.range M, dyadicBlockLp hψ p₁ j u.coeff •
        ∑ k ∈ (Finset.range M).filter (fun k ↦ k ≤ j + N ∧ j ≤ k + N),
          dyadicBlockLp hψ p₂ k v.coeff : Lp ℂ r (volume : Measure (UnitAddTorus d))) n)
      atTop (𝓝 ((resonantCLM r q hψ N hαβ u v).coeff n)) := by
  have hsum := summable_norm_mul_sum_norm hψ N hαβ u v
  set R : ℕ → Lp ℂ r (volume : Measure (UnitAddTorus d)) := fun j ↦
    dyadicBlockLp hψ p₁ j u.coeff •
      ∑ k ∈ Finset.Icc (j - N) (j + N), dyadicBlockLp hψ p₂ k v.coeff
  set w : ℕ → ℕ → Lp ℂ r (volume : Measure (UnitAddTorus d)) := fun M j ↦
    dyadicBlockLp hψ p₁ j u.coeff •
      ∑ k ∈ (Finset.range M).filter (fun k ↦ k ≤ j + N ∧ j ≤ k + N),
        dyadicBlockLp hψ p₂ k v.coeff
  -- Dominated convergence in `Lʳ`, for the sum over `j`: each term is eventually equal to `R j`.
  have hlim : Tendsto (fun M ↦ ∑' j, if j ∈ Finset.range M then w M j else 0) atTop
      (𝓝 (∑' j, R j)) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun j ↦ ?_) (.of_forall fun M j ↦ ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (j + N)] with M hM
      have hk : (Finset.range M).filter (fun k ↦ k ≤ j + N ∧ j ≤ k + N) =
          Finset.Icc (j - N) (j + N) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
        omega
      rw [ite_eq_left (Finset.mem_range.2 (by omega))]
      simp only [w, R, hk]
    · split_ifs
      · refine norm_block_smul_sum_le hψ (fun k hk ↦ ?_) _ _
        simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
        omega
      · rw [norm_zero]
        positivity
  have hRs : HasSum R (∑' j, R j) :=
    (hsum.of_norm_bounded fun j ↦ norm_block_smul_sum_le hψ subset_rfl _ _).hasSum
  have hcoeff : mFourierCoeffCLM r n (∑' j, R j) = (resonantCLM r q hψ N hαβ u v).coeff n := by
    refine (hRs.mapL (mFourierCoeffCLM r n)).unique ?_
    simpa only [mFourierCoeffCLM_apply] using
      Pi.hasSum.1 (hasSum_resonantCLM (r := r) (q := q) hψ N hαβ u v) n
  rw [← hcoeff]
  refine (((mFourierCoeffCLM r n).continuous.tendsto _).comp hlim).congr fun M ↦ ?_
  rw [Function.comp_apply, tsum_eq_sum fun j hj ↦ ite_eq_right hj,
    Finset.sum_congr rfl fun j hj ↦ ite_eq_left hj, mFourierCoeffCLM_apply]

end Resonant

/-! ### Factors carried by a single block -/

section SingleBlock

variable {φ : ContDiffBump (0 : EuclideanSpace ℝ d)} {ψ : ℕ → EuclideanSpace ℝ d → ℝ}
  {χ : EuclideanSpace ℝ d → ℝ} {ρ R : ℝ} {N : ℕ} {α β : ℝ}
  {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)] [p₁.HolderTriple p₂ r]
  [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q] {j₀ : ℕ}
  {u : BesovSpace φ α p₁ q₁} {v : BesovSpace φ β p₂ q₂}

/-- **The paraproduct of two factors of the same frequency vanishes**, for a low-frequency factor
in `L^{p₁}(𝕋ᵈ)`. If every block of `f` and of `v` other than the `j₀`-th vanishes, then
`T_f v = 0`. -/
theorem paraproductLpCLM_eq_zero_of_dyadicBlockLp_eq_zero (h : IsDyadicTelescope χ ρ R ψ)
    (hN : R ≤ 2 ^ N * ρ) {f : Lp ℂ p₁ (volume : Measure (UnitAddTorus d))} {v : BesovSpace φ β p₂ q}
    (hf : ∀ k ≠ j₀, dyadicBlockLp h.isDyadicPartition.toIsDyadicFamily p₁ k (mFourierCoeff f) = 0)
    (hv : ∀ k ≠ j₀, dyadicBlockLp h.isDyadicPartition.toIsDyadicFamily p₂ k v.coeff = 0) :
    paraproductLpCLM r h hN f v = 0 := by
  refine ext ((hasSum_paraproductLpCLM (r := r) h hN f v).unique
    (hasSum_zero.congr_fun fun j ↦ funext fun n ↦ ?_))
  rw [dyadicLowPassLp_smul_dyadicBlockLp_eq_zero _ N j fun k hkj ↦
      (eq_or_ne j j₀).imp (fun hj ↦ hf k (by omega)) (hv j),
    ← mFourierCoeffCLM_apply, map_zero, Pi.zero_apply]

/-- **The paraproduct of two factors of the same frequency vanishes.** If every block of `u` and of
`v` other than the `j₀`-th vanishes, as for two exponentials `eₙ` with `‖n‖ = 2^{j₀}` when
`1 ≤ ρ` and `R ≤ 2`, then `T_u v = 0`. -/
theorem paraproductNegCLM_eq_zero_of_dyadicBlockLp_eq_zero (h : IsDyadicTelescope χ ρ R ψ)
    (hN : R ≤ 2 ^ N * ρ) (hα : α < 0)
    (hu : ∀ k ≠ j₀, dyadicBlockLp h.isDyadicPartition.toIsDyadicFamily p₁ k u.coeff = 0)
    (hv : ∀ k ≠ j₀, dyadicBlockLp h.isDyadicPartition.toIsDyadicFamily p₂ k v.coeff = 0) :
    paraproductNegCLM r q h hN hα u v = 0 := by
  refine ext ((hasSum_paraproductNegCLM (r := r) (q := q) h hN hα u v).unique
    (hasSum_zero.congr_fun fun j ↦ funext fun n ↦ ?_))
  rw [dyadicLowPassLp_smul_dyadicBlockLp_eq_zero _ N j fun k hkj ↦
      (eq_or_ne j j₀).imp (fun hj ↦ hu k (by omega)) (hv j),
    ← mFourierCoeffCLM_apply, map_zero, Pi.zero_apply]

/-- **The resonant term of two factors of the same frequency is their product.** If every block of
`u` and of `v` other than the `j₀`-th vanishes, then `R(u, v) = P_{j₀} u · P_{j₀} v`. -/
theorem coeff_resonantCLM_of_dyadicBlockLp_eq_zero (hψ : IsDyadicFamily ψ) (N : ℕ) (hαβ : 0 < α + β)
    (hu : ∀ k ≠ j₀, dyadicBlockLp hψ p₁ k u.coeff = 0)
    (hv : ∀ k ≠ j₀, dyadicBlockLp hψ p₂ k v.coeff = 0) :
    (resonantCLM r q hψ N hαβ u v).coeff =
      mFourierCoeff (dyadicBlockLp hψ p₁ j₀ u.coeff •
        dyadicBlockLp hψ p₂ j₀ v.coeff : Lp ℂ r (volume : Measure (UnitAddTorus d))) := by
  refine (hasSum_resonantCLM (r := r) (q := q) hψ N hαβ u v).unique ?_
  have hsum : ∑ k ∈ Finset.Icc (j₀ - N) (j₀ + N), dyadicBlockLp hψ p₂ k v.coeff =
      dyadicBlockLp hψ p₂ j₀ v.coeff :=
    Finset.sum_eq_single_of_mem j₀ (Finset.mem_Icc.2 (by omega)) fun k _ hk ↦ hv k hk
  rw [← hsum]
  refine hasSum_single j₀ fun j hj ↦ funext fun n ↦ ?_
  rw [hu j hj, Lp.zero_smul, ← mFourierCoeffCLM_apply, map_zero, Pi.zero_apply]

end SingleBlock

end BesovSpace

end TauCeti.UnitAddTorus
