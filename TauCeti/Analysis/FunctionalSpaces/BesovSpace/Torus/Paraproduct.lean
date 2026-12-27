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
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.DyadicSeries
import TauCeti.Analysis.Normed.Lp.Holder
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.Normed.Operator.OfTendsto
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecificLimits.DyadicSum

/-!
# Bony's paraproducts and resonant term on the torus

Let `Δⱼ` be the periodic Littlewood–Paley blocks of a bump function `φ` on `ℝᵈ` and
`S_m = ∑_{k < m} Δₖ` the low-frequency cut-offs (`TauCeti.UnitAddTorus.lowPassLp`). For formal
Fourier series `u` and `v` on the torus `𝕋ᵈ = UnitAddTorus d`, every product `Δₖ u · Δₗ v` is a
trigonometric polynomial. Grouping these products by the relative size of the two frequencies, with
a gap `N`, gives **Bony's decomposition** `u v = T_u v + T_v u + R(u, v)` of the product into

`T_u v = ∑ⱼ S_{j-N} u · Δⱼ v`, `T_v u = ∑ⱼ S_{j-N} v · Δⱼ u`,
`R(u, v) = ∑ⱼ Δⱼ u · ∑_{|k - j| ≤ N} Δₖ v`.

If `φ.rOut < 2^N φ.rIn`, the `j`-th term of a paraproduct has frequencies in an annulus of size
`2^j`, so the paraproduct is bounded between periodic Besov spaces of arbitrary regularity of the
high-frequency factor. The `j`-th term of the resonant part `R(u, v)` only has frequencies in a ball
of size `2^j`, so `R(u, v)` is defined when the sum of the two regularities is positive. In these
estimates `1/r = 1/p₁ + 1/p₂`, `1/q = 1/q₁ + 1/q₂`, all exponents lie in `[1, ∞]`, and the constants
do not depend on them. A series of trigonometric polynomials converges here in the sense that each
of its Fourier coefficients converges.

These are the periodic counterparts of `TauCeti.BesovSpace.paraproductLpCLM`,
`TauCeti.BesovSpace.paraproductNegCLM` and `TauCeti.BesovSpace.resonantCLM` on `ℝᵈ`. Functions on
the torus are scalar here, so the products commute and `T_v u` is the paraproduct `T_u v` with the
roles of `u` and `v` exchanged.

## Main declarations

* `TauCeti.UnitAddTorus.lowPassLp_smul_lowPassLp`: Bony's decomposition of `S_M u · S_M v`.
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
* `TauCeti.UnitAddTorus.BesovSpace.paraproductNegCLM_eq_zero_of_forall_ne` and
  `TauCeti.UnitAddTorus.BesovSpace.coeff_resonantCLM_of_forall_ne`: for two factors carried by the
  same block, the paraproduct vanishes and the resonant term is the product.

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

variable {φ : ContDiffBump (0 : EuclideanSpace ℝ d)} {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)]
  [Fact (1 ≤ p₂)] [p₁.HolderTriple p₂ r]

/-- **Bony's decomposition.** For every gap `N`, the product of the low-frequency cut-offs
`S_M c · S_M c' = ∑_{k, l < M} Δₖ c · Δₗ c'` splits into the truncated paraproducts
`∑_{j < M} S_{j-N} c · Δⱼ c'` (the pairs with `k + N < l`) and `∑_{j < M} Δⱼ c · S_{j-N} c'` (the
pairs with `l + N < k`) and the truncated resonant part, the pairs with `|k - l| ≤ N`. -/
theorem lowPassLp_smul_lowPassLp (N M : ℕ) (c c' : (d → ℤ) → ℂ) :
    (lowPassLp φ p₁ M c • lowPassLp φ p₂ M c' : Lp ℂ r (volume : Measure (UnitAddTorus d))) =
      ∑ j ∈ Finset.range M, (lowPassLp φ p₁ (j - N) c • littlewoodPaleyBlockLp φ p₂ j c' :
        Lp ℂ r (volume : Measure (UnitAddTorus d))) +
      ∑ j ∈ Finset.range M, (littlewoodPaleyBlockLp φ p₁ j c • lowPassLp φ p₂ (j - N) c' :
        Lp ℂ r (volume : Measure (UnitAddTorus d))) +
      ∑ j ∈ Finset.range M, (littlewoodPaleyBlockLp φ p₁ j c •
        ∑ k ∈ (Finset.range M).filter (fun k ↦ k ≤ j + N ∧ j ≤ k + N),
          littlewoodPaleyBlockLp φ p₂ k c' : Lp ℂ r (volume : Measure (UnitAddTorus d))) := by
  rw [lowPassLp_eq_sum, lowPassLp_eq_sum, Lp.sum_smul,
    Finset.sum_congr rfl fun k _ ↦ Lp.smul_sum _ _ _, Finset.sum_range_sum_range_split_gap N]
  simp only [lowPassLp_eq_sum, Lp.sum_smul, Lp.smul_sum]

/-- The block `Δⱼ c` has frequencies in the ball of radius `2^j φ.rOut`. -/
private theorem mFourierCoeff_block_eq_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {j : ℕ} {c : (d → ℤ) → ℂ}
    {n : d → ℤ} (hn : 2 ^ j * φ.rOut < ‖latticePoint n‖) :
    mFourierCoeff (littlewoodPaleyBlockLp φ p j c) n = 0 := by
  rw [mFourierCoeff_littlewoodPaleyBlockLp,
    φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm hn.le, Complex.ofReal_zero, zero_mul]

/-- **The frequencies of a term of the paraproduct `T_c c'`.** The Fourier coefficients of
`S_{j-N} c · Δⱼ c'` vanish at the frequencies outside the annulus
`2^{j-1} (φ.rIn - 2^{-N} φ.rOut) ≤ ‖n‖ ≤ 2^{j+1} φ.rOut`. The inner radius is positive when
`2^N φ.rIn > φ.rOut`. -/
theorem mFourierCoeff_lowPassLp_smul_littlewoodPaleyBlockLp_eq_zero (N j : ℕ)
    (c c' : (d → ℤ) → ℂ) {n : d → ℤ}
    (hn : 2 ^ j * (2 * φ.rOut) < ‖latticePoint n‖ ∨
      ‖latticePoint n‖ < 2 ^ j * ((φ.rIn - φ.rOut / 2 ^ N) / 2)) :
    mFourierCoeff (lowPassLp φ p₁ (j - N) c • littlewoodPaleyBlockLp φ p₂ j c' :
      Lp ℂ r (volume : Measure (UnitAddTorus d))) n = 0 := by
  rcases le_or_gt j N with hjN | hjN
  · -- For `j ≤ N` the cut-off `S_{j-N} = S_0` vanishes.
    rw [Nat.sub_eq_zero_of_le hjN, lowPassLp_zero, LinearMap.zero_apply, Lp.zero_smul,
      mFourierCoeff_congr_ae (Lp.coeFn_zero ℂ r volume)]
    simp [mFourierCoeff]
  obtain ⟨m, rfl⟩ : ∃ m, j = m + N + 1 := ⟨j - N - 1, by omega⟩
  rw [show m + N + 1 - N = m + 1 by omega]
  have := φ.rOut_pos
  rcases hn with hn | hn
  · refine mFourierCoeff_lpSMul_eq_zero_of_add_lt_norm
      (fun _ ↦ mFourierCoeff_lowPassLp_succ_eq_zero c) (fun _ ↦ mFourierCoeff_block_eq_zero)
      (lt_of_le_of_lt ?_ hn)
    have h : (2 : ℝ) ^ m ≤ 2 ^ (m + N + 1) := pow_le_pow_right₀ one_le_two (by omega)
    nlinarith
  · refine mFourierCoeff_lpSMul_eq_zero_of_norm_lt_sub (R₂ := 2 ^ (m + N) * φ.rIn)
      (fun _ ↦ mFourierCoeff_lowPassLp_succ_eq_zero c) (fun k hk ↦ ?_) (hn.trans_eq ?_)
    · rw [mFourierCoeff_littlewoodPaleyBlockLp,
        φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le hk.le, Complex.ofReal_zero, zero_mul]
    · rw [pow_succ, pow_add]
      field_simp

/-- **The frequencies of a term of the resonant part.** If every index in `t` is at most `j + N`,
then the Fourier coefficients of `Δⱼ c · ∑_{k ∈ t} Δₖ c'` vanish outside the ball of radius
`2^j (1 + 2^N) φ.rOut`. -/
theorem mFourierCoeff_littlewoodPaleyBlockLp_smul_sum_eq_zero {N j : ℕ} {t : Finset ℕ}
    (ht : ∀ k ∈ t, k ≤ j + N) (c c' : (d → ℤ) → ℂ) {n : d → ℤ}
    (hn : 2 ^ j * ((1 + 2 ^ N) * φ.rOut) < ‖latticePoint n‖) :
    mFourierCoeff (littlewoodPaleyBlockLp φ p₁ j c • ∑ k ∈ t, littlewoodPaleyBlockLp φ p₂ k c' :
      Lp ℂ r (volume : Measure (UnitAddTorus d))) n = 0 := by
  refine mFourierCoeff_lpSMul_eq_zero_of_add_lt_norm (R₂ := 2 ^ (j + N) * φ.rOut)
    (fun _ ↦ mFourierCoeff_block_eq_zero) (fun m hm ↦ ?_) (lt_of_eq_of_lt (by ring) hn)
  rw [← mFourierCoeffCLM_apply, map_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [mFourierCoeffCLM_apply]
  refine mFourierCoeff_block_eq_zero (lt_of_le_of_lt ?_ hm)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (ht k hk)) φ.rOut_pos.le

end Products

namespace BesovSpace

/-! ### Bilinear series -/

section BilinearSeries

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y] {φ : ContDiffBump (0 : EuclideanSpace ℝ d)} {γ : ℝ} {r q : ℝ≥0∞}
  [Fact (1 ≤ r)] [Fact (1 ≤ q)] (term : ℕ → X →ₗ[ℂ] Y →ₗ[ℂ] (d → ℤ) → ℂ) {C : ℝ}

omit [Fact (1 ≤ q)] in
private theorem coeffₗ_injective : Function.Injective (coeffₗ φ γ r q) :=
  fun _ _ h ↦ ext (by simpa using h)

/-- The continuous bilinear map into `B^γ_{r,q}(𝕋ᵈ)` given by a bilinear series of coefficient
sequences whose sums lie in `B^γ_{r,q}(𝕋ᵈ)`, with a bilinear bound for their norms. -/
private def ofHasSum₂ (h : ∀ x y, ∃ w : BesovSpace φ γ r q,
    HasSum (fun j ↦ term j x y) w.coeff ∧ ‖w‖ ≤ C * ‖x‖ * ‖y‖) :
    X →L[ℂ] Y →L[ℂ] BesovSpace φ γ r q :=
  ContinuousLinearMap.ofTendstoOfInjective₂ (l := atTop) (coeffₗ φ γ r q) coeffₗ_injective
    (fun t : Finset ℕ ↦ ∑ j ∈ t, term j) fun x y ↦ by simpa [HasSum] using h x y

private theorem hasSum_ofHasSum₂ (h : ∀ x y, ∃ w : BesovSpace φ γ r q,
    HasSum (fun j ↦ term j x y) w.coeff ∧ ‖w‖ ≤ C * ‖x‖ * ‖y‖) (x : X) (y : Y) :
    HasSum (fun j ↦ term j x y) (ofHasSum₂ term h x y).coeff := by
  simpa [HasSum, ofHasSum₂] using ContinuousLinearMap.tendsto_ofTendstoOfInjective₂ (l := atTop)
    (coeffₗ φ γ r q) coeffₗ_injective (fun t : Finset ℕ ↦ ∑ j ∈ t, term j) (C := C) _ x y

private theorem norm_ofHasSum₂_le (h : ∀ x y, ∃ w : BesovSpace φ γ r q,
    HasSum (fun j ↦ term j x y) w.coeff ∧ ‖w‖ ≤ C * ‖x‖ * ‖y‖) (hC : 0 ≤ C) :
    ‖ofHasSum₂ term h‖ ≤ C := by
  rw [ofHasSum₂]
  exact ContinuousLinearMap.norm_ofTendstoOfInjective₂_le (coeffₗ φ γ r q) _ _ _ hC

end BilinearSeries

/-- The Fourier coefficients of functions in `Lᵖ(𝕋ᵈ)`, as a linear map. -/
private def mFourierCoeffₗ (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (volume : Measure (UnitAddTorus d)) →ₗ[ℂ] (d → ℤ) → ℂ :=
  LinearMap.pi fun n ↦ (mFourierCoeffCLM p n).toLinearMap

private theorem mFourierCoeffₗ_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure (UnitAddTorus d))) : mFourierCoeffₗ p f = mFourierCoeff f := by
  funext n
  simp [mFourierCoeffₗ]

/-! ### The paraproducts -/

section Paraproduct

variable {φ : ContDiffBump (0 : EuclideanSpace ℝ d)} {N : ℕ} {α β : ℝ}
  {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)] [p₁.HolderTriple p₂ r]
  [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)]

variable (φ p₁ p₂ r) in
/-- The coefficients of the `j`-th term `S_{j-N} c · Δⱼ c'` of a paraproduct, as a bilinear map. -/
private def paraproductTerm (N j : ℕ) :
    ((d → ℤ) → ℂ) →ₗ[ℂ] ((d → ℤ) → ℂ) →ₗ[ℂ] (d → ℤ) → ℂ :=
  ((Lp.lpSMulₗ ℂ (r := r)).compl₁₂ (lowPassLp φ p₁ (j - N)) (littlewoodPaleyBlockLp φ p₂ j)).compr₂
    (mFourierCoeffₗ r)

private theorem paraproductTerm_apply (N j : ℕ) (c c' : (d → ℤ) → ℂ) :
    paraproductTerm φ p₁ p₂ r N j c c' =
      mFourierCoeff (lowPassLp φ p₁ (j - N) c • littlewoodPaleyBlockLp φ p₂ j c' :
        Lp ℂ r (volume : Measure (UnitAddTorus d))) := by
  simp [paraproductTerm, mFourierCoeffₗ_apply]

/-- **The paraproduct estimate** for weighted sequences: if `2^{jα} ‖S_{j-N} c‖_{p₁} ≤ aⱼ` and
`2^{jβ} ‖Δⱼ c'‖_{p₂} ≤ bⱼ` with `a ∈ ℓ^{q₁}` and `b ∈ ℓ^{q₂}`, the paraproduct `T_c c'` lies in
`B^{α+β}_{r,q}(𝕋ᵈ)`, with norm at most `C ‖a‖ ‖b‖`. The regularity `α + β` is called `γ`. -/
private theorem exists_hasSum_paraproductTerm (hN : φ.rOut < 2 ^ N * φ.rIn) {α β γ : ℝ}
    (hγ : α + β = γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q]
      (c c' : (d → ℤ) → ℂ) (a : lp (fun _ : ℕ ↦ ℝ) q₁) (b : lp (fun _ : ℕ ↦ ℝ) q₂),
      (∀ j : ℕ, 2 ^ (α * j) * ‖lowPassLp φ p₁ (j - N) c‖ ≤ a j) →
      (∀ j : ℕ, 2 ^ (β * j) * ‖littlewoodPaleyBlockLp φ p₂ j c'‖ ≤ b j) →
      ∃ w : BesovSpace φ γ r q,
        HasSum (fun j ↦ paraproductTerm φ p₁ p₂ r N j c c') w.coeff ∧ ‖w‖ ≤ C * (‖a‖ * ‖b‖) := by
  have h0 : 0 < (φ.rIn - φ.rOut / 2 ^ N) / 2 := by
    have := (div_lt_iff₀' (by positivity)).2 hN
    linarith
  obtain ⟨C, hC, h⟩ := exists_hasSum_coeff_and_norm_le_of_annulus φ γ h0 (2 * φ.rOut)
  refine ⟨C, hC, fun {p₁ p₂ r q₁ q₂ q} _ _ _ _ _ _ _ _ c c' a b ha hb ↦ ?_⟩
  obtain ⟨w, hw, hwn⟩ := h
    (fun j ↦ (lowPassLp φ p₁ (j - N) c • littlewoodPaleyBlockLp φ p₂ j c' :
      Lp ℂ r (volume : Measure (UnitAddTorus d)))) (lp.mulL ℝ ℝ q a b)
    (fun j n hn ↦ mFourierCoeff_lowPassLp_smul_littlewoodPaleyBlockLp_eq_zero N j c c' (.inl hn))
    (fun j n _ hn ↦ mFourierCoeff_lowPassLp_smul_littlewoodPaleyBlockLp_eq_zero N j c c' (.inr hn))
    fun j ↦ by
      rw [lp.mulL_apply_apply]
      calc 2 ^ (γ * j) * ‖(lowPassLp φ p₁ (j - N) c • littlewoodPaleyBlockLp φ p₂ j c' :
              Lp ℂ r (volume : Measure (UnitAddTorus d)))‖
          ≤ 2 ^ (γ * j) * (‖lowPassLp φ p₁ (j - N) c‖ * ‖littlewoodPaleyBlockLp φ p₂ j c'‖) := by
            gcongr
            exact Lp.norm_smul_le _ _
        _ = (2 ^ (α * j) * ‖lowPassLp φ p₁ (j - N) c‖) *
              (2 ^ (β * j) * ‖littlewoodPaleyBlockLp φ p₂ j c'‖) := by
            rw [← hγ, add_mul, Real.rpow_add two_pos]
            ring
        _ ≤ a j * b j := mul_le_mul (ha j) (hb j) (by positivity)
            ((by positivity : (0 : ℝ) ≤ _).trans (ha j))
  refine ⟨w, by simpa only [paraproductTerm_apply] using hw, hwn.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (lp.norm_mulL_apply_apply_le ℝ ℝ q a b) hC

/-- The paraproduct `T_f v` for `f ∈ L^{p₁}(𝕋ᵈ)`. -/
private theorem exists_paraproductLp (hN : φ.rOut < 2 ^ N * φ.rIn) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q)] (f : Lp ℂ p₁ (volume : Measure (UnitAddTorus d)))
      (v : BesovSpace φ β p₂ q), ∃ w : BesovSpace φ β r q,
        HasSum (fun j ↦ (paraproductTerm φ p₁ p₂ r N j).compl₁₂ (mFourierCoeffₗ p₁)
          (coeffₗ φ β p₂ q) f v) w.coeff ∧ ‖w‖ ≤ C * ‖f‖ * ‖v‖ := by
  obtain ⟨C, hC, h⟩ := exists_hasSum_paraproductTerm hN (zero_add β)
  set A : ℝ := ∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖
  have : 0 ≤ A := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨C * A, by positivity, fun {p₁ p₂ r q} _ _ _ _ _ f v ↦ ?_⟩
  -- The cut-offs `S_{j-N} f` are bounded by the constant sequence `A ‖f‖ ∈ ℓ^∞`.
  set a : lp (fun _ : ℕ ↦ ℝ) ∞ := ⟨fun _ ↦ A * ‖f‖, memℓp_infty ⟨_, by rintro _ ⟨_, rfl⟩; rfl⟩⟩
  have ha (j : ℕ) : a j = A * ‖f‖ := rfl
  obtain ⟨w, hw, hwn⟩ := h (p₁ := p₁) (r := r) (q := q) (mFourierCoeff f) v.coeff a
    (lp.toNorm v.weightedBlocks) (fun j ↦ by
      rw [ha, zero_mul, Real.rpow_zero, one_mul]
      exact norm_lowPassLp_mFourierCoeff_le _ f)
    fun j ↦ by rw [lp.coe_toNorm, norm_weightedBlocks_apply]
  refine ⟨w, by simpa [mFourierCoeffₗ_apply] using hw, hwn.trans ?_⟩
  have han : ‖a‖ ≤ A * ‖f‖ := lp.norm_le_of_forall_le (by positivity) fun j ↦ by
    rw [ha, Real.norm_of_nonneg (by positivity)]
  rw [lp.norm_toNorm, norm_weightedBlocks]
  calc C * (‖a‖ * ‖v‖) ≤ C * (A * ‖f‖ * ‖v‖) := by gcongr
    _ = _ := by ring

variable (r) in
/-- **Bony's paraproduct on the torus with a low-frequency factor in `L^{p₁}(𝕋ᵈ)`** (Bahouri,
Chemin and Danchin, Theorem 2.82). For `φ.rOut < 2^N φ.rIn` and any `β : ℝ`, the series
`T_f v = ∑ⱼ S_{j-N} f · Δⱼ v` defines a continuous bilinear map
`L^{p₁}(𝕋ᵈ) × B^β_{p₂,q}(𝕋ᵈ) → B^β_{r,q}(𝕋ᵈ)` for `1/r = 1/p₁ + 1/p₂`. -/
def paraproductLpCLM (hN : φ.rOut < 2 ^ N * φ.rIn) :
    Lp ℂ p₁ (volume : Measure (UnitAddTorus d)) →L[ℂ] BesovSpace φ β p₂ q →L[ℂ]
      BesovSpace φ β r q :=
  ofHasSum₂ _ (exists_paraproductLp hN β).choose_spec.2

/-- The Fourier coefficients of `paraproductLpCLM r hN f v` are those of the series
`∑ⱼ S_{j-N} f · Δⱼ v`. -/
theorem hasSum_paraproductLpCLM (hN : φ.rOut < 2 ^ N * φ.rIn)
    (f : Lp ℂ p₁ (volume : Measure (UnitAddTorus d))) (v : BesovSpace φ β p₂ q) :
    HasSum (fun j ↦ mFourierCoeff (lowPassLp φ p₁ (j - N) (mFourierCoeff f) •
      littlewoodPaleyBlockLp φ p₂ j v.coeff : Lp ℂ r (volume : Measure (UnitAddTorus d))))
      (paraproductLpCLM r hN f v).coeff := by
  rw [paraproductLpCLM]
  exact (hasSum_ofHasSum₂ _ _ f v).congr_fun fun j ↦ by
    simp [paraproductTerm_apply, mFourierCoeffₗ_apply]

/-- **The operator norm of `paraproductLpCLM`** is bounded by a constant depending only on `φ`, `N`
and `β`, independently of the exponents. -/
theorem exists_norm_paraproductLpCLM_le (hN : φ.rOut < 2 ^ N * φ.rIn) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q)],
      ‖paraproductLpCLM (β := β) (p₁ := p₁) (p₂ := p₂) (q := q) r hN‖ ≤ C :=
  ⟨_, (exists_paraproductLp hN β).choose_spec.1, fun {_ _ _ _} _ _ _ _ _ ↦ by
    rw [paraproductLpCLM]
    exact norm_ofHasSum₂_le _ _ (exists_paraproductLp hN β).choose_spec.1⟩

/-- The paraproduct `T_u v` for `u` of negative regularity. -/
private theorem exists_paraproductNeg (hN : φ.rOut < 2 ^ N * φ.rIn) (hα : α < 0) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q]
      (u : BesovSpace φ α p₁ q₁) (v : BesovSpace φ β p₂ q₂), ∃ w : BesovSpace φ (α + β) r q,
        HasSum (fun j ↦ (paraproductTerm φ p₁ p₂ r N j).compl₁₂ (coeffₗ φ α p₁ q₁)
          (coeffₗ φ β p₂ q₂) u v) w.coeff ∧ ‖w‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨C, hC, h⟩ := exists_hasSum_paraproductTerm (α := α) (β := β) hN rfl
  have hden : 0 ≤ ((2 : ℝ) ^ (-α) - 1)⁻¹ :=
    inv_nonneg.2 (sub_nonneg.2 (Real.one_lt_rpow one_lt_two (neg_pos.2 hα)).le)
  refine ⟨C * (2 ^ (-α) - 1)⁻¹, by positivity, fun {p₁ p₂ r q₁ q₂ q} _ _ _ _ _ _ _ _ u v ↦ ?_⟩
  obtain ⟨a, ha, han⟩ := exists_lp_lowPassLp_sub_le_of_neg hα N u
  obtain ⟨w, hw, hwn⟩ := h (r := r) (q := q) u.coeff v.coeff a (lp.toNorm v.weightedBlocks) ha
    fun j ↦ by rw [lp.coe_toNorm, norm_weightedBlocks_apply]
  refine ⟨w, by simpa using hw, hwn.trans ?_⟩
  rw [lp.norm_toNorm, norm_weightedBlocks]
  calc C * (‖a‖ * ‖v‖) ≤ C * ((2 ^ (-α) - 1)⁻¹ * ‖u‖ * ‖v‖) := by gcongr
    _ = _ := by ring

variable [q₁.HolderTriple q₂ q]

variable (r q) in
/-- **Bony's paraproduct on the torus at negative regularity** (Bahouri, Chemin and Danchin,
Theorem 2.82). For `φ.rOut < 2^N φ.rIn`, `α < 0` and any `β : ℝ`, the series
`T_u v = ∑ⱼ S_{j-N} u · Δⱼ v` defines a continuous bilinear map
`B^α_{p₁,q₁}(𝕋ᵈ) × B^β_{p₂,q₂}(𝕋ᵈ) → B^{α+β}_{r,q}(𝕋ᵈ)` for `1/r = 1/p₁ + 1/p₂` and
`1/q = 1/q₁ + 1/q₂`. -/
def paraproductNegCLM (hN : φ.rOut < 2 ^ N * φ.rIn) (hα : α < 0) :
    BesovSpace φ α p₁ q₁ →L[ℂ] BesovSpace φ β p₂ q₂ →L[ℂ] BesovSpace φ (α + β) r q :=
  ofHasSum₂ _ (exists_paraproductNeg hN hα β).choose_spec.2

/-- The Fourier coefficients of `paraproductNegCLM r q hN hα u v` are those of the series
`∑ⱼ S_{j-N} u · Δⱼ v`. -/
theorem hasSum_paraproductNegCLM (hN : φ.rOut < 2 ^ N * φ.rIn) (hα : α < 0)
    (u : BesovSpace φ α p₁ q₁) (v : BesovSpace φ β p₂ q₂) :
    HasSum (fun j ↦ mFourierCoeff (lowPassLp φ p₁ (j - N) u.coeff •
      littlewoodPaleyBlockLp φ p₂ j v.coeff : Lp ℂ r (volume : Measure (UnitAddTorus d))))
      (paraproductNegCLM r q hN hα u v).coeff := by
  rw [paraproductNegCLM]
  exact (hasSum_ofHasSum₂ _ _ u v).congr_fun fun j ↦ by simp [paraproductTerm_apply]

omit [q₁.HolderTriple q₂ q] in
/-- **The operator norm of `paraproductNegCLM`** is bounded by a constant depending only on `φ`,
`N`, `α` and `β`, independently of the exponents. -/
theorem exists_norm_paraproductNegCLM_le (hN : φ.rOut < 2 ^ N * φ.rIn) (hα : α < 0) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q],
      ‖paraproductNegCLM (β := β) (p₁ := p₁) (p₂ := p₂) (q₁ := q₁) (q₂ := q₂) r q hN hα‖ ≤ C :=
  ⟨_, (exists_paraproductNeg hN hα β).choose_spec.1, fun {_ _ _ _ _ _} _ _ _ _ _ _ _ _ ↦ by
    rw [paraproductNegCLM]
    exact norm_ofHasSum₂_le _ _ (exists_paraproductNeg hN hα β).choose_spec.1⟩

end Paraproduct

/-! ### The resonant term -/

section Resonant

variable {φ : ContDiffBump (0 : EuclideanSpace ℝ d)} {α β : ℝ} {p₁ p₂ r q₁ q₂ q : ℝ≥0∞}
  [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)] [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)]
  [Fact (1 ≤ q₂)] [Fact (1 ≤ q)]

variable (φ p₁ p₂ r) in
/-- The coefficients of the `j`-th term `Δⱼ c · ∑_{|k - j| ≤ N} Δₖ c'` of the resonant part, as a
bilinear map. -/
private def resonantTerm (N j : ℕ) :
    ((d → ℤ) → ℂ) →ₗ[ℂ] ((d → ℤ) → ℂ) →ₗ[ℂ] (d → ℤ) → ℂ :=
  ((Lp.lpSMulₗ ℂ (r := r)).compl₁₂ (littlewoodPaleyBlockLp φ p₁ j)
    (∑ k ∈ Finset.Icc (j - N) (j + N), littlewoodPaleyBlockLp φ p₂ k)).compr₂ (mFourierCoeffₗ r)

private theorem resonantTerm_apply (N j : ℕ) (c c' : (d → ℤ) → ℂ) :
    resonantTerm φ p₁ p₂ r N j c c' = mFourierCoeff (littlewoodPaleyBlockLp φ p₁ j c •
      ∑ k ∈ Finset.Icc (j - N) (j + N), littlewoodPaleyBlockLp φ p₂ k c' :
        Lp ℂ r (volume : Measure (UnitAddTorus d))) := by
  simp only [resonantTerm, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    Lp.lpSMulₗ_apply_apply, LinearMap.coe_sum, Finset.sum_apply, mFourierCoeffₗ_apply]

/-- Moving the weight `2^{jβ}` onto the indices `k` with `|k - j| ≤ N` costs a factor
`2^{|β| (N + 1)}`. -/
private theorem two_rpow_mul_mul_sum_Icc_le (α β : ℝ) (N j : ℕ) {x y : ℕ → ℝ}
    (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k) :
    2 ^ ((α + β) * j) * (x j * ∑ k ∈ Finset.Icc (j - N) (j + N), y k) ≤
      2 ^ (|β| * (N + 1 : ℕ)) * (2 ^ (α * j) * x j *
        ∑ k ∈ Finset.Ico (j - (N + 1)) (j + (N + 1)), 2 ^ (β * k) * y k) := by
  have hsub : Finset.Icc (j - N) (j + N) ⊆ Finset.Ico (j - (N + 1)) (j + (N + 1)) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_Ico]
    omega
  have h := two_rpow_mul_norm_sum_Ico_le β (C := 1)
    (g := fun k ↦ if k ∈ Finset.Icc (j - N) (j + N) then y k else 0) (x := y)
    (fun k ↦ by split_ifs <;> simp) j (N + 1)
  simp only [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub, Real.norm_of_nonneg (hy _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ hy k), max_eq_left zero_le_one, one_mul] at h
  calc _ = 2 ^ (α * j) * x j * (2 ^ (β * j) * ∑ k ∈ Finset.Icc (j - N) (j + N), y k) := by
        rw [add_mul, Real.rpow_add two_pos]
        ring
    _ ≤ 2 ^ (α * j) * x j * (2 ^ (|β| * (N + 1 : ℕ)) *
          ∑ k ∈ Finset.Ico (j - (N + 1)) (j + (N + 1)), 2 ^ (β * k) * y k) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg (by positivity) (hx j))
    _ = _ := by ring

omit [Fact (1 ≤ r)] in
/-- The product of a block with a sum of blocks of nearby index `k`, `|k - j| ≤ N`. -/
private theorem norm_block_smul_sum_le {N j : ℕ} {t : Finset ℕ}
    (ht : t ⊆ Finset.Icc (j - N) (j + N)) (c c' : (d → ℤ) → ℂ) :
    ‖(littlewoodPaleyBlockLp φ p₁ j c • ∑ k ∈ t, littlewoodPaleyBlockLp φ p₂ k c' :
        Lp ℂ r (volume : Measure (UnitAddTorus d)))‖ ≤
      ‖littlewoodPaleyBlockLp φ p₁ j c‖ *
        ∑ k ∈ Finset.Icc (j - N) (j + N), ‖littlewoodPaleyBlockLp φ p₂ k c'‖ := by
  refine (Lp.norm_smul_le _ _).trans ?_
  gcongr
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg ht fun _ _ _ ↦ norm_nonneg _)

/-- The resonant term, for `α + β > 0`. -/
private theorem exists_resonant (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) (N : ℕ)
    (hαβ : 0 < α + β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q]
      (u : BesovSpace φ α p₁ q₁) (v : BesovSpace φ β p₂ q₂), ∃ w : BesovSpace φ (α + β) r q,
        HasSum (fun j ↦ (resonantTerm φ p₁ p₂ r N j).compl₁₂ (coeffₗ φ α p₁ q₁)
          (coeffₗ φ β p₂ q₂) u v) w.coeff ∧ ‖w‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨C, hC, h⟩ := exists_hasSum_coeff_and_norm_le_of_ball φ hαβ ((1 + 2 ^ N) * φ.rOut)
  set K : ℝ := 2 ^ (|β| * (N + 1 : ℕ))
  have hK : 0 ≤ K := by positivity
  refine ⟨C * K * (2 * (N + 1 : ℕ)), by positivity,
    fun {p₁ p₂ r q₁ q₂ q} _ _ _ _ _ _ _ _ u v ↦ ?_⟩
  obtain ⟨b, hb, hbn⟩ :=
    lp.exists_eq_sum_Ico_sub_add_and_norm_le (lp.toNorm v.weightedBlocks) (N + 1)
  obtain ⟨w, hw, hwn⟩ := h
    (fun j ↦ (littlewoodPaleyBlockLp φ p₁ j u.coeff •
      ∑ k ∈ Finset.Icc (j - N) (j + N), littlewoodPaleyBlockLp φ p₂ k v.coeff :
        Lp ℂ r (volume : Measure (UnitAddTorus d))))
    (K • lp.mulL ℝ ℝ q (lp.toNorm u.weightedBlocks) b)
    (fun j n ↦ mFourierCoeff_littlewoodPaleyBlockLp_smul_sum_eq_zero
      (fun k hk ↦ (Finset.mem_Icc.1 hk).2) _ _) fun j ↦ by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.mulL_apply_apply, hb]
      simp only [lp.coe_toNorm, norm_weightedBlocks_apply]
      exact (mul_le_mul_of_nonneg_left (norm_block_smul_sum_le subset_rfl _ _)
        (by positivity)).trans (two_rpow_mul_mul_sum_Icc_le α β N j (fun _ ↦ norm_nonneg _)
          fun _ ↦ norm_nonneg _)
  refine ⟨w, by simpa [resonantTerm_apply] using hw, hwn.trans ?_⟩
  rw [lp.norm_toNorm, norm_weightedBlocks] at hbn
  rw [norm_smul, Real.norm_of_nonneg hK]
  calc C * (K * ‖lp.mulL ℝ ℝ q (lp.toNorm u.weightedBlocks) b‖)
      ≤ C * (K * (‖u‖ * (2 * (N + 1 : ℕ) * ‖v‖))) := by
        gcongr
        refine (lp.norm_mulL_apply_apply_le ℝ ℝ q _ b).trans ?_
        rw [lp.norm_toNorm, norm_weightedBlocks]
        gcongr
    _ = _ := by ring

section CLM

variable [q₁.HolderTriple q₂ q]

variable (r q) in
/-- **Bony's resonant term on the torus** (Bahouri, Chemin and Danchin, Theorem 2.85). For any gap
`N : ℕ` and `0 < α + β`, the series `R(u, v) = ∑ⱼ Δⱼ u · ∑_{|k - j| ≤ N} Δₖ v` defines a continuous
bilinear map `B^α_{p₁,q₁}(𝕋ᵈ) × B^β_{p₂,q₂}(𝕋ᵈ) → B^{α+β}_{r,q}(𝕋ᵈ)` for `1/r = 1/p₁ + 1/p₂` and
`1/q = 1/q₁ + 1/q₂`. -/
def resonantCLM (N : ℕ) (hαβ : 0 < α + β) :
    BesovSpace φ α p₁ q₁ →L[ℂ] BesovSpace φ β p₂ q₂ →L[ℂ] BesovSpace φ (α + β) r q :=
  ofHasSum₂ _ (exists_resonant φ N hαβ).choose_spec.2

/-- The Fourier coefficients of `resonantCLM r q N hαβ u v` are those of the resonant series
`∑ⱼ Δⱼ u · ∑_{|k - j| ≤ N} Δₖ v`. -/
theorem hasSum_resonantCLM (N : ℕ) (hαβ : 0 < α + β) (u : BesovSpace φ α p₁ q₁)
    (v : BesovSpace φ β p₂ q₂) :
    HasSum (fun j ↦ mFourierCoeff (littlewoodPaleyBlockLp φ p₁ j u.coeff •
      ∑ k ∈ Finset.Icc (j - N) (j + N), littlewoodPaleyBlockLp φ p₂ k v.coeff :
        Lp ℂ r (volume : Measure (UnitAddTorus d)))) (resonantCLM r q N hαβ u v).coeff := by
  rw [resonantCLM]
  exact (hasSum_ofHasSum₂ _ _ u v).congr_fun fun j ↦ by simp [resonantTerm_apply]

omit [q₁.HolderTriple q₂ q] in
variable (φ) in
/-- **The operator norm of `resonantCLM`** is bounded by a constant depending only on `φ`, `N`, `α`
and `β`, independently of the exponents. -/
theorem exists_norm_resonantCLM_le (N : ℕ) (hαβ : 0 < α + β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q],
      ‖resonantCLM (φ := φ) (p₁ := p₁) (p₂ := p₂) (q₁ := q₁) (q₂ := q₂) r q N hαβ‖ ≤ C :=
  ⟨_, (exists_resonant φ N hαβ).choose_spec.1, fun {_ _ _ _ _ _} _ _ _ _ _ _ _ _ ↦ by
    rw [resonantCLM]
    exact norm_ofHasSum₂_le _ _ (exists_resonant φ N hαβ).choose_spec.1⟩

end CLM

/-- The resonant series is absolutely summable in `Lʳ(𝕋ᵈ)`, uniformly over restrictions of the inner
sums. -/
private theorem summable_norm_mul_sum_norm (N : ℕ) (hαβ : 0 < α + β) (u : BesovSpace φ α p₁ q₁)
    (v : BesovSpace φ β p₂ q₂) :
    Summable fun j ↦ ‖littlewoodPaleyBlockLp φ p₁ j u.coeff‖ *
      ∑ k ∈ Finset.Icc (j - N) (j + N), ‖littlewoodPaleyBlockLp φ p₂ k v.coeff‖ := by
  have hρ : (2 : ℝ) ^ (-(α + β)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hαβ)
  have hle (j : ℕ) : ∑ k ∈ Finset.Ico (j - (N + 1)) (j + (N + 1)),
      2 ^ (β * k) * ‖littlewoodPaleyBlockLp φ p₂ k v.coeff‖ ≤ (2 * N + 2) • ‖v‖ :=
    (Finset.sum_le_card_nsmul _ _ _ fun k _ ↦ rpow_mul_norm_littlewoodPaleyBlockLp_le v k).trans
      (nsmul_le_nsmul_left (norm_nonneg v) (by rw [Nat.card_Ico]; omega))
  refine ((summable_geometric_of_lt_one (by positivity) hρ).mul_left
    (2 ^ (|β| * (N + 1 : ℕ)) * (‖u‖ * (2 * N + 2) • ‖v‖))).of_nonneg_of_le
    (fun j ↦ by positivity) fun j ↦ Real.le_mul_rpow_neg_pow_of_rpow_mul_le two_pos ?_
  refine (two_rpow_mul_mul_sum_Icc_le α β N j (fun _ ↦ norm_nonneg _) fun _ ↦
    norm_nonneg _).trans ?_
  gcongr
  exacts [rpow_mul_norm_littlewoodPaleyBlockLp_le u j, hle j]

/-- **Convergence of the truncated resonant sums.** For `0 < α + β`, the truncated resonant sums
`∑_{j < M} Δⱼ u · ∑_{k < M, |k - j| ≤ N} Δₖ v` of Bony's decomposition of `S_M u · S_M v`
(`TauCeti.UnitAddTorus.lowPassLp_smul_lowPassLp`) converge to `resonantCLM r q N hαβ u v`. -/
theorem tendsto_mFourierCoeff_sum_resonantCLM [q₁.HolderTriple q₂ q] (N : ℕ) (hαβ : 0 < α + β)
    (u : BesovSpace φ α p₁ q₁) (v : BesovSpace φ β p₂ q₂) (n : d → ℤ) :
    Tendsto (fun M ↦ mFourierCoeff (∑ j ∈ Finset.range M, littlewoodPaleyBlockLp φ p₁ j u.coeff •
        ∑ k ∈ (Finset.range M).filter (fun k ↦ k ≤ j + N ∧ j ≤ k + N),
          littlewoodPaleyBlockLp φ p₂ k v.coeff : Lp ℂ r (volume : Measure (UnitAddTorus d))) n)
      atTop (𝓝 ((resonantCLM r q N hαβ u v).coeff n)) := by
  have hsum := summable_norm_mul_sum_norm N hαβ u v
  set R : ℕ → Lp ℂ r (volume : Measure (UnitAddTorus d)) := fun j ↦
    littlewoodPaleyBlockLp φ p₁ j u.coeff •
      ∑ k ∈ Finset.Icc (j - N) (j + N), littlewoodPaleyBlockLp φ p₂ k v.coeff
  set w : ℕ → ℕ → Lp ℂ r (volume : Measure (UnitAddTorus d)) := fun M j ↦
    littlewoodPaleyBlockLp φ p₁ j u.coeff •
      ∑ k ∈ (Finset.range M).filter (fun k ↦ k ≤ j + N ∧ j ≤ k + N),
        littlewoodPaleyBlockLp φ p₂ k v.coeff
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
      · refine norm_block_smul_sum_le (fun k hk ↦ ?_) _ _
        simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
        omega
      · rw [norm_zero]
        positivity
  have hRs : HasSum R (∑' j, R j) :=
    (hsum.of_norm_bounded fun j ↦ norm_block_smul_sum_le subset_rfl _ _).hasSum
  have hcoeff : mFourierCoeffCLM r n (∑' j, R j) = (resonantCLM r q N hαβ u v).coeff n := by
    refine (hRs.mapL (mFourierCoeffCLM r n)).unique ?_
    simpa only [mFourierCoeffCLM_apply] using
      Pi.hasSum.1 (hasSum_resonantCLM (r := r) (q := q) N hαβ u v) n
  rw [← hcoeff]
  refine (((mFourierCoeffCLM r n).continuous.tendsto _).comp hlim).congr fun M ↦ ?_
  rw [Function.comp_apply, tsum_eq_sum fun j hj ↦ ite_eq_right hj,
    Finset.sum_congr rfl fun j hj ↦ ite_eq_left hj, mFourierCoeffCLM_apply]

end Resonant

/-! ### Factors carried by a single block -/

section SingleBlock

variable {φ : ContDiffBump (0 : EuclideanSpace ℝ d)} {N : ℕ} {α β : ℝ}
  {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)] [p₁.HolderTriple p₂ r]
  [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q] {j₀ : ℕ}
  {u : BesovSpace φ α p₁ q₁} {v : BesovSpace φ β p₂ q₂}

/-- **The paraproduct of two factors of the same frequency vanishes.** If every block of `u` and of
`v` other than the `j₀`-th vanishes, as for two exponentials `eₙ` with `‖n‖ = 2^{j₀}` when
`1 ≤ φ.rIn` and `φ.rOut ≤ 2`, then `T_u v = 0`. -/
theorem paraproductNegCLM_eq_zero_of_forall_ne (hN : φ.rOut < 2 ^ N * φ.rIn) (hα : α < 0)
    (hu : ∀ k ≠ j₀, littlewoodPaleyBlockLp φ p₁ k u.coeff = 0)
    (hv : ∀ k ≠ j₀, littlewoodPaleyBlockLp φ p₂ k v.coeff = 0) :
    paraproductNegCLM r q hN hα u v = 0 := by
  refine ext ((hasSum_paraproductNegCLM (r := r) (q := q) hN hα u v).unique
    (hasSum_zero.congr_fun fun j ↦ ?_))
  have h : (lowPassLp φ p₁ (j - N) u.coeff • littlewoodPaleyBlockLp φ p₂ j v.coeff :
      Lp ℂ r (volume : Measure (UnitAddTorus d))) = 0 := by
    rcases eq_or_ne j j₀ with rfl | hj
    · rw [lowPassLp_eq_sum, Finset.sum_eq_zero fun k hk ↦
        hu k (by rw [Finset.mem_range] at hk; omega), Lp.zero_smul]
    · rw [hv j hj, Lp.smul_zero]
  funext n
  rw [h, ← mFourierCoeffCLM_apply, map_zero, Pi.zero_apply]

/-- **The resonant term of two factors of the same frequency is their product.** If every block of
`u` and of `v` other than the `j₀`-th vanishes, then `R(u, v) = Δ_{j₀} u · Δ_{j₀} v`. -/
theorem coeff_resonantCLM_of_forall_ne (N : ℕ) (hαβ : 0 < α + β)
    (hu : ∀ k ≠ j₀, littlewoodPaleyBlockLp φ p₁ k u.coeff = 0)
    (hv : ∀ k ≠ j₀, littlewoodPaleyBlockLp φ p₂ k v.coeff = 0) :
    (resonantCLM r q N hαβ u v).coeff =
      mFourierCoeff (littlewoodPaleyBlockLp φ p₁ j₀ u.coeff •
        littlewoodPaleyBlockLp φ p₂ j₀ v.coeff : Lp ℂ r (volume : Measure (UnitAddTorus d))) := by
  refine (hasSum_resonantCLM (r := r) (q := q) N hαβ u v).unique ?_
  have hsum : ∑ k ∈ Finset.Icc (j₀ - N) (j₀ + N), littlewoodPaleyBlockLp φ p₂ k v.coeff =
      littlewoodPaleyBlockLp φ p₂ j₀ v.coeff :=
    Finset.sum_eq_single_of_mem j₀ (Finset.mem_Icc.2 (by omega)) fun k _ hk ↦ hv k hk
  rw [← hsum]
  refine hasSum_single j₀ fun j hj ↦ funext fun n ↦ ?_
  rw [hu j hj, Lp.zero_smul, ← mFourierCoeffCLM_apply, map_zero, Pi.zero_apply]

end SingleBlock

end BesovSpace

end TauCeti.UnitAddTorus
