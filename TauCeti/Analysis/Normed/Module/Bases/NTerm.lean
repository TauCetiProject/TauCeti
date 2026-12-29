/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.ApproximationScheme.NTerm
public import TauCeti.Analysis.Normed.Module.Bases.Temlyakov
public import TauCeti.Analysis.Normed.Module.Bases.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Module.Bases.Thresholding
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# `N`-term approximation from a basis

For a family `e` of vectors, `Σ_N` is the (nonlinear) set of the linear combinations of at most `N`
members of `e`, and `σ_N(f)` is the distance of `f` to `Σ_N`. For a basis with Temlyakov's property
of exponent `p` (`TauCeti.IsTemlyakov`), the `ℓ^τ` quasi-norms `‖f‖_{ℓ^τ}` of the coefficients,
`0 < τ < p`, govern the decay of `σ_N(f)`: with `α = 1/τ - 1/p` there are constants `C` such that

* `σ_N(f) ≤ C N^(-α) ‖f‖_{ℓ^τ}` for all `f` (Jackson's inequality);
* `‖g‖_{ℓ^τ} ≤ C N^α ‖g‖` for all `g ∈ Σ_N` (Bernstein's inequality).

Jackson's inequality holds for any expansion converging along a nontrivial summation filter
refining `atTop`, without completeness or uniqueness of coefficients. Bernstein's
inequality holds whenever the coordinate projections are uniformly bounded, in particular for
unconditional bases of Banach spaces.

## Main definitions

* `GeneralSchauderBasis.coeffNorm`: the `ℓ^τ` quasi-norm of the coefficients, in `ℝ≥0∞`.

## Main results

* `GeneralSchauderBasis.nTermError_le_coeffNorm`: Jackson's inequality.
* `UnconditionalSchauderBasis.exists_mul_card_rpow_le_norm`: if `#S` coefficients of `f` have norm
  at least `t`, then `t (#S)^(1/p) ≤ C ‖f‖`.
* `UnconditionalSchauderBasis.coeffNorm_le_of_mem_nTermSet`: Bernstein's inequality.

## References

* R. A. DeVore, *Nonlinear approximation*, Acta Numerica 7 (1998), 51–150, §7, (7.30)–(7.31),
  p. 115, Theorem 5, p. 116, and Theorem 6, p. 117.
* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its
  Applications 32, North-Holland, 2003, Theorem 4.3.2, (4.3.21)–(4.3.22), p. 258.
-/

public section

open Finset Filter
open scoped ENNReal NNReal Topology

open TauCeti

namespace TauCeti

variable {ι 𝕜 E : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
  {e : ι → E} {p τ : ℝ}

/-- Bound a finite coefficient power sum by the full sum when the quasi-norm is finite. -/
private theorem sum_norm_rpow_le_of_ne_top {a : ι → 𝕜} (hτ : 0 < τ)
    (hf : (∑' i, ‖a i‖ₑ ^ τ) ^ (1 / τ) ≠ ⊤) (A : Finset ι) :
    ∑ i ∈ A, ‖a i‖ ^ τ ≤ ((∑' i, ‖a i‖ₑ ^ τ) ^ (1 / τ)).toReal ^ τ := by
  rw [ENNReal.toReal_rpow, one_div, ENNReal.rpow_inv_rpow hτ.ne',
    ← ENNReal.ofReal_le_iff_le_toReal (by
      simpa only [one_div, ENNReal.rpow_inv_rpow hτ.ne'] using
        ENNReal.rpow_ne_top_of_nonneg hτ.le hf),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  simp only [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hτ.le, ofReal_norm]
  exact sum_le_tsum A

/-- If the sum of the powered coefficient norms is at most `N t^τ`, keeping at most `N` terms
leaves coefficients of norm at most `t`. A uniform bound `R` on the resulting finite sums
then bounds the remainder. -/
private theorem nTermError_le_of_sum_rpow_le {L : SummationFilter ι} [L.NeBot] [L.LeAtTop]
    {a : ι → 𝕜} {R t : ℝ} {N : ℕ} {f : E} (hsum : HasSum (fun i ↦ a i • e i) f L)
    (hτ : 0 ≤ τ) (ht : 0 < t) (hf : ∀ A : Finset ι, ∑ i ∈ A, ‖a i‖ ^ τ ≤ N * t ^ τ)
    (hR : ∀ A : Finset ι, (∀ i ∈ A, ‖a i‖ ≤ t) → ∑ i ∈ A, ‖a i‖ ^ τ ≤ N * t ^ τ →
      ‖∑ i ∈ A, a i • e i‖ ≤ R) :
    nTermError 𝕜 e N f ≤ R := by
  classical
  have htτ : 0 < t ^ τ := by positivity
  let ε := ENNReal.ofReal (t ^ τ)
  have hε : ε ≠ 0 := (ENNReal.ofReal_pos.2 htτ).ne'
  have hbound : ∑' i, ENNReal.ofReal (‖a i‖ ^ τ) ≤ N * ε := by
    refine CompleteLattice.summable.tsum_le_of_sum_le fun A ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast, ε] using
      ENNReal.ofReal_le_ofReal (hf A)
  obtain ⟨hfin, hcard⟩ := ENNReal.finset_card_const_le_le_of_tsum_le
    (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hbound hε
  rw [ENNReal.mul_div_cancel_right hε ENNReal.ofReal_ne_top] at hcard
  set Λ := hfin.toFinset
  have hΛ {i : ι} (hi : t < ‖a i‖) : i ∈ Λ :=
    hfin.mem_toFinset.2 (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht.le hi.le hτ))
  have hcard' : #Λ ≤ N := by exact_mod_cast hcard
  refine (nTermError_le_norm_sub (sum_smul_mem_nTermSet hcard' a)).trans ?_
  -- The remainder is the limit of finite sums whose coefficients are at most `t`.
  unfold HasSum at hsum
  refine le_of_tendsto (hsum.sub_const _).norm ?_
  filter_upwards [L.le_atTop (eventually_ge_atTop Λ)] with A hA
  rw [← sum_sdiff hA, add_sub_cancel_right]
  exact hR _ (fun i hi ↦ not_lt.1 (mt hΛ (mem_sdiff.1 hi).2)) (hf _)

/-- An expansion with vanishing coefficient quasi-norm has a limit of norm zero. -/
private theorem norm_le_zero_of_tsum_rpow_eq_zero {L : SummationFilter ι} [L.NeBot]
    {a : ι → 𝕜} {f : E} (hT : HasUpperTemlyakovBound 𝕜 e p) (hτ : 0 < τ)
    (hsum : HasSum (fun i ↦ a i • e i) f L) (hq : (∑' i, ‖a i‖ₑ ^ τ) ^ (1 / τ) = 0) :
    ‖f‖ ≤ 0 := by
  have ha : ∀ i, ‖a i‖ₑ = 0 := by
    simpa [hτ, hτ.not_gt, ENNReal.rpow_eq_zero_iff] using hq
  obtain ⟨C, _, hC⟩ := hasUpperTemlyakovBound_iff.1 hT
  unfold HasSum at hsum
  refine le_of_tendsto hsum.norm (Eventually.of_forall fun A ↦ ?_)
  simpa using hC A a 0 fun i _ ↦ by simpa using (congrArg ENNReal.toReal (ha i)).le

/-- **Jackson's inequality** for any convergent expansion in a family with the upper
Temlyakov bound. The constant is uniform in the coefficients and the summation filter,
and the expansion need not be unique. -/
theorem HasUpperTemlyakovBound.exists_nTermError_le_of_hasSum
    (hT : HasUpperTemlyakovBound 𝕜 e p) (hτ : 0 < τ) (hτp : τ < p) :
    ∃ C : ℝ≥0, ∀ {L : SummationFilter ι} [L.NeBot] [L.LeAtTop] {a : ι → 𝕜} {f : E},
      HasSum (fun i ↦ a i • e i) f L → ∀ N : ℕ, ENNReal.ofReal (nTermError 𝕜 e N f) ≤
        C * (N : ℝ≥0∞) ^ (-(1 / τ - 1 / p)) * (∑' i, ‖a i‖ₑ ^ τ) ^ (1 / τ) := by
  obtain ⟨K, hK₀, hK⟩ := hT.exists_norm_sum_le hτ.le hτp
  have hp : 0 < p := hτ.trans hτp
  have hα : 0 < 1 / τ - 1 / p := sub_pos.2 (one_div_lt_one_div_of_lt hτ hτp)
  lift K to ℝ≥0 using hK₀.le
  have hK₁ : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK₀.ne'
  refine ⟨K, fun {L} _ _ {a f} hsum N ↦ ?_⟩
  set q := (∑' i, ‖a i‖ₑ ^ τ) ^ (1 / τ)
  obtain hc₀ | hc₀ := eq_or_ne q 0
  · rw [hc₀, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
    refine (nTermError_le_norm_sub zero_mem_nTermSet).trans ?_
    rw [sub_zero]
    exact norm_le_zero_of_tsum_rpow_eq_zero hT hτ hsum hc₀
  obtain rfl | hN := eq_or_ne N 0
  · rw [Nat.cast_zero, ENNReal.zero_rpow_of_neg (neg_lt_zero.2 hα), ENNReal.mul_top hK₁,
      ENNReal.top_mul hc₀]
    exact le_top
  have hN₁ : (N : ℝ≥0∞) ^ (-(1 / τ - 1 / p)) ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, hN]
  obtain hf | hf := eq_or_ne q ⊤
  · rw [hf, ENNReal.mul_top (mul_ne_zero hK₁ hN₁)]
    exact le_top
  set s := q.toReal
  have hs : 0 < s := ENNReal.toReal_pos hc₀ hf
  have h : nTermError 𝕜 e N f ≤ K * (N : ℝ) ^ (-(1 / τ - 1 / p)) * s := by
    have hN' : (0 : ℝ) < N := by positivity
    -- The threshold `t = s N^(-1/τ)`.
    have ht : N * (s * (N : ℝ) ^ (-(1 / τ))) ^ τ = s ^ τ := by
      rw [Real.mul_rpow hs.le (by positivity), ← Real.rpow_mul hN'.le, neg_mul,
        one_div_mul_cancel hτ.ne', Real.rpow_neg_one]
      field_simp
    refine nTermError_le_of_sum_rpow_le hsum hτ.le (t := s * (N : ℝ) ^ (-(1 / τ)))
      (by positivity) (ht ▸ sum_norm_rpow_le_of_ne_top hτ hf) fun A ha hA ↦
        (hK A a _ ha).trans ?_
    have hexp : -(1 / τ) * (1 - τ / p) = -(1 / τ - 1 / p) := by field_simp
    have hs' : s ^ (1 - τ / p) * s ^ (τ / p) = s := by
      rw [← Real.rpow_add hs, sub_add_cancel, Real.rpow_one]
    calc K * (s * (N : ℝ) ^ (-(1 / τ))) ^ (1 - τ / p) * (∑ i ∈ A, ‖a i‖ ^ τ) ^ (1 / p)
        ≤ K * (s * (N : ℝ) ^ (-(1 / τ))) ^ (1 - τ / p) * (s ^ τ) ^ (1 / p) := by
          gcongr
          exact hA.trans_eq ht
      _ = K * (N : ℝ) ^ (-(1 / τ - 1 / p)) * s := by
          rw [Real.mul_rpow hs.le (by positivity), ← Real.rpow_mul hN'.le, hexp,
            ← Real.rpow_mul hs.le, mul_one_div]
          linear_combination K * (N : ℝ) ^ (-(1 / τ - 1 / p)) * hs'
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hf,
    ← ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_natCast]

end TauCeti

namespace GeneralSchauderBasis

variable {ι 𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {L : SummationFilter ι} (b : GeneralSchauderBasis ι 𝕜 E L) {p τ : ℝ}

/-- The `ℓ^τ` quasi-norm `(∑ i, ‖cᵢ(f)‖^τ)^(1/τ)` of the coefficients of `f` in a basis, as an
extended nonnegative real; intended for `0 < τ`. -/
noncomputable def coeffNorm (τ : ℝ) (f : E) : ℝ≥0∞ :=
  (∑' i, ‖b.coord i f‖ₑ ^ τ) ^ (1 / τ)

/-- The defining formula of the `ℓ^τ` quasi-norm of the coefficients. -/
theorem coeffNorm_def (τ : ℝ) (f : E) :
    b.coeffNorm τ f = (∑' i, ‖b.coord i f‖ₑ ^ τ) ^ (1 / τ) :=
  (rfl)

/-- The `τ`-th power of the `ℓ^τ` quasi-norm of the coefficients. -/
theorem coeffNorm_rpow (hτ : τ ≠ 0) (f : E) :
    b.coeffNorm τ f ^ τ = ∑' i, ‖b.coord i f‖ₑ ^ τ := by
  rw [coeffNorm_def, one_div, ENNReal.rpow_inv_rpow hτ]

/-- The `ℓ^τ` quasi-norm of the coefficients of a finite linear combination of basis vectors. -/
theorem coeffNorm_sum_smul (hτ : 0 ≤ τ) (Λ : Finset ι) (a : ι → 𝕜) :
    b.coeffNorm τ (∑ i ∈ Λ, a i • b i) = (∑ i ∈ Λ, ‖a i‖ₑ ^ τ) ^ (1 / τ) := by
  classical
  obtain rfl | hτ := hτ.eq_or_lt
  · simp [coeffNorm_def]
  rw [coeffNorm_def, tsum_eq_sum (s := Λ) fun i hi ↦ by
    simp [b.coord_sum_of_notMem a hi, hτ]]
  congr 1
  exact sum_congr rfl fun i hi ↦ by rw [b.coord_sum a hi]

/-- The `ℓ^τ` quasi-norm of the coefficients of zero is zero. -/
@[simp]
theorem coeffNorm_zero (hτ : 0 < τ) : b.coeffNorm τ 0 = 0 := by
  simp [coeffNorm_def, hτ]

/-- The `ℓ^τ` quasi-norm of the coefficients vanishes only at zero. -/
@[simp]
theorem coeffNorm_eq_zero_iff [L.NeBot] (hτ : 0 < τ) {f : E} : b.coeffNorm τ f = 0 ↔ f = 0 := by
  rw [← b.forall_coord_eq_zero_iff]
  simp [coeffNorm_def, hτ, hτ.not_gt, ENNReal.rpow_eq_zero_iff]

/-- Negating a vector preserves its coefficient quasi-norm. -/
@[simp]
theorem coeffNorm_neg (τ : ℝ) (f : E) : b.coeffNorm τ (-f) = b.coeffNorm τ f := by
  simp [coeffNorm_def]

/-- The coefficient quasi-norm is absolutely homogeneous. -/
@[simp]
theorem coeffNorm_smul (hτ : 0 < τ) (c : 𝕜) (f : E) :
    b.coeffNorm τ (c • f) = ‖c‖ₑ * b.coeffNorm τ f := by
  simp only [coeffNorm_def, map_smul, smul_eq_mul, eNorm_mul,
    ENNReal.mul_rpow_of_nonneg _ _ hτ.le, ENNReal.tsum_mul_left]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div, ENNReal.rpow_rpow_inv hτ.ne']

/-- For exponents in `(0, 1]`, the `τ`-th power of the coefficient quasi-norm is subadditive. -/
theorem coeffNorm_add_rpow_le (hτ : 0 < τ) (h₁ : τ ≤ 1) (f g : E) :
    b.coeffNorm τ (f + g) ^ τ ≤ b.coeffNorm τ f ^ τ + b.coeffNorm τ g ^ τ := by
  simp only [coeffNorm_rpow _ hτ.ne', ← tsum_add]
  refine tsum_le_tsum fun i ↦ ?_
  rw [map_add]
  exact (ENNReal.rpow_le_rpow (eNorm_add_le _ _) hτ.le).trans
    (ENNReal.rpow_add_le_add_rpow _ _ hτ.le h₁)

/-- The coefficient quasi-norm satisfies a quasi-triangle inequality, even for infinite values. -/
theorem coeffNorm_add_le (hτ : 0 < τ) (f g : E) :
    b.coeffNorm τ (f + g) ≤ ENNReal.LpAddConst (ENNReal.ofReal τ) *
      (b.coeffNorm τ f + b.coeffNorm τ g) := by
  rcases le_total 1 τ with h₁ | h₁
  · rw [ENNReal.LpAddConst_of_one_le (by simpa using ENNReal.ofReal_le_ofReal h₁), one_mul]
    refine le_trans ?_ (ENNReal.Lp_add_le_tsum (fun i ↦ ‖b.coord i f‖ₑ)
      (fun i ↦ ‖b.coord i g‖ₑ) h₁)
    refine ENNReal.rpow_le_rpow (tsum_le_tsum fun i ↦ ?_) (by positivity)
    rw [map_add]
    exact ENNReal.rpow_le_rpow (eNorm_add_le _ _) hτ.le
  have h := ENNReal.rpow_le_rpow (b.coeffNorm_add_rpow_le hτ h₁ f g) (inv_nonneg.mpr hτ.le)
  rw [ENNReal.rpow_rpow_inv hτ.ne'] at h
  refine h.trans ?_
  simpa only [ENNReal.toReal_ofReal hτ.le, ENNReal.rpow_rpow_inv hτ.ne'] using
    ENNReal.rpow_add_le_mul_rpow_add_rpow'' (p := ENNReal.ofReal τ)
      (b.coeffNorm τ f ^ τ) (b.coeffNorm τ g ^ τ)

/-- For exponents at least one the coefficient norm satisfies the triangle inequality. -/
theorem coeffNorm_add_le_of_one_le (hτ : 1 ≤ τ) (f g : E) :
    b.coeffNorm τ (f + g) ≤ b.coeffNorm τ f + b.coeffNorm τ g := by
  simpa only [ENNReal.LpAddConst_of_one_le (by simpa using ENNReal.ofReal_le_ofReal hτ :
    1 ≤ ENNReal.ofReal τ), one_mul] using b.coeffNorm_add_le (zero_lt_one.trans_le hτ) f g

/-- The extended coefficient quasi-norm bundled for use with approximation spaces. -/
noncomputable def coeffQuasiENorm (hτ : 0 < τ) : QuasiENorm 𝕜 E where
  toFun := b.coeffNorm τ
  map_smul' := b.coeffNorm_smul hτ
  exists_add_le' := by
    refine ⟨(ENNReal.LpAddConst (ENNReal.ofReal τ)).toNNReal, fun f g ↦ ?_⟩
    rw [ENNReal.coe_toNNReal (ENNReal.LpAddConst_lt_top _).ne]
    exact b.coeffNorm_add_le hτ f g

/-- Evaluation of the bundled coefficient quasi-norm. -/
@[simp]
theorem coeffQuasiENorm_apply (hτ : 0 < τ) (f : E) :
    b.coeffQuasiENorm hτ f = b.coeffNorm τ f := (rfl)

/-- The quasi-triangle constant of the coefficient quasi-norm is bounded by the ℓ^τ constant. -/
theorem K_coeffQuasiENorm_le (hτ : 0 < τ) :
    ((b.coeffQuasiENorm hτ).K : ℝ≥0∞) ≤ ENNReal.LpAddConst (ENNReal.ofReal τ) :=
  QuasiENorm.K_le _ (ENNReal.one_le_LpAddConst _) (b.coeffNorm_add_le hτ)

/-- The coefficient quasi-norm satisfies the power triangle inequality for `min 1 τ`. -/
theorem isRhoNorm_coeffQuasiENorm (hτ : 0 < τ) :
    (b.coeffQuasiENorm hτ).IsRhoNorm (min 1 τ) := by
  refine (QuasiENorm.isRhoNorm_iff _).2 fun f g ↦ ?_
  simp only [coeffQuasiENorm_apply]
  rcases le_total 1 τ with h | h
  · rw [min_eq_left h]
    simpa using b.coeffNorm_add_le_of_one_le h f g
  · rw [min_eq_right h]
    exact b.coeffNorm_add_rpow_le hτ h f g

/-- The coefficient quasi-norm is definite for a nontrivial summation filter. -/
theorem isDefinite_coeffQuasiENorm [L.NeBot] (hτ : 0 < τ) :
    (b.coeffQuasiENorm hτ).IsDefinite :=
  (QuasiENorm.isDefinite_iff _).2 fun _ ↦ (b.coeffNorm_eq_zero_iff hτ).mp

/-- A finite sum of `τ`-th powers of norms of coefficients is at most the `τ`-th power of their
`ℓ^τ` quasi-norm, if the latter is finite. -/
theorem sum_norm_coord_rpow_le (hτ : 0 < τ) {f : E} (hf : b.coeffNorm τ f ≠ ⊤) (A : Finset ι) :
    ∑ i ∈ A, ‖b.coord i f‖ ^ τ ≤ (b.coeffNorm τ f).toReal ^ τ := by
  rw [coeffNorm_def] at hf ⊢
  exact sum_norm_rpow_le_of_ne_top hτ hf A

/-- **Jackson's inequality** for `N`-term approximation with the upper Temlyakov bound of
exponent `p`: for `0 < τ < p` there is a constant `C` with
`σ_N(f) ≤ C N^(-(1/τ - 1/p)) ‖f‖_{ℓ^τ}` for all `f` and `N`. The right-hand side may be infinite,
and it is for `N = 0` and `f ≠ 0`. -/
theorem nTermError_le_coeffNorm_of_hasUpperTemlyakovBound
    [L.NeBot] (hT : HasUpperTemlyakovBound 𝕜 b p) (hτ : 0 < τ) (hτp : τ < p) :
    ∃ C : ℝ≥0, ∀ (f : E) (N : ℕ), ENNReal.ofReal (nTermError 𝕜 b N f) ≤
      C * (N : ℝ≥0∞) ^ (-(1 / τ - 1 / p)) * b.coeffNorm τ f := by
  have := b.leAtTop
  obtain ⟨C, hC⟩ := hT.exists_nTermError_le_of_hasSum hτ hτp
  refine ⟨C, fun f N ↦ ?_⟩
  rw [coeffNorm_def]
  exact hC (a := fun i ↦ b.coord i f) (b.expansion f) N

/-- **Jackson's inequality** for `N`-term approximation from a basis with Temlyakov's property of
exponent `p`: for `0 < τ < p` there is a constant `C` with
`σ_N(f) ≤ C N^(-(1/τ - 1/p)) ‖f‖_{ℓ^τ}` for all `f` and `N`. The right-hand side may be infinite,
and it is for `N = 0` and `f ≠ 0`. -/
theorem nTermError_le_coeffNorm [L.NeBot] (hT : IsTemlyakov 𝕜 b p) (hτ : 0 < τ) (hτp : τ < p) :
    ∃ C : ℝ≥0, ∀ (f : E) (N : ℕ), ENNReal.ofReal (nTermError 𝕜 b N f) ≤
      C * (N : ℝ≥0∞) ^ (-(1 / τ - 1 / p)) * b.coeffNorm τ f :=
  b.nTermError_le_coeffNorm_of_hasUpperTemlyakovBound hT.upper hτ hτp

/-- For a basis with uniformly bounded projections and the lower Temlyakov bound, if the
coefficients of `f` have norm at least `t` on a finite set `S`, then `t (#S)^(1/p)` is at most
a constant times `‖f‖`. For `0 < p` this is a weak `ℓ^p` bound on the coefficients of `f`. -/
theorem exists_mul_card_rpow_le_norm_of_bound {K : ℝ≥0} (hK : ∀ A, ‖b.proj A‖ ≤ K)
    (hT : HasLowerTemlyakovBound 𝕜 b p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E) (S : Finset ι) (t : ℝ), (∀ i ∈ S, t ≤ ‖b.coord i f‖) →
      t * (#S : ℝ) ^ (1 / p) ≤ C * ‖f‖ := by
  obtain ⟨C₁, hC₁, h⟩ := hasLowerTemlyakovBound_iff.1 hT
  refine ⟨(K : ℝ) / C₁, by positivity, fun f S t ht ↦ ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀' hC₁]
  simpa only [sum_empty, sub_zero, mul_left_comm] using
    b.mul_le_mul_norm_sub_of_card_add_le (φ := fun n ↦ C₁ * (n : ℝ) ^ (1 / p))
      (Λ' := ∅) (N := #S) hK (fun A a ha ↦ by
        simpa only [mul_assoc, mul_left_comm] using h A a t ha) (by simp) ht 0

/-- **Bernstein's inequality** for a basis with uniformly bounded coordinate projections and
the lower Temlyakov bound of exponent `p`: for `0 < τ < p` there is a constant `C` with
`‖g‖_{ℓ^τ} ≤ C N^(1/τ - 1/p) ‖g‖` for every combination `g` of at most `N` basis vectors. -/
theorem coeffNorm_le_of_mem_nTermSet_of_bound_of_hasLowerTemlyakovBound
    {K : ℝ≥0} (hK : ∀ A, ‖b.proj A‖ ≤ K) (hT : HasLowerTemlyakovBound 𝕜 b p)
    (hτ : 0 < τ) (hτp : τ < p) :
    ∃ C : ℝ≥0, ∀ (N : ℕ), ∀ g ∈ nTermSet 𝕜 b N,
      b.coeffNorm τ g ≤ C * (N : ℝ≥0∞) ^ (1 / τ - 1 / p) * ‖g‖ₑ := by
  obtain ⟨C, hC, h⟩ := b.exists_mul_card_rpow_le_norm_of_bound hK hT
  have hp : 0 < p := hτ.trans hτp
  have hα : 0 < 1 / τ - 1 / p := sub_pos.2 (one_div_lt_one_div_of_lt hτ hτp)
  have hθ : 0 < 1 - τ / p := sub_pos.2 ((div_lt_one hp).2 hτp)
  set D : ℝ := C * ((1 - τ / p)⁻¹) ^ (1 / τ)
  have hD : 0 ≤ D := by positivity
  refine ⟨D.toNNReal, fun N g hg ↦ ?_⟩
  obtain ⟨Λ, hΛ, a, rfl⟩ := mem_nTermSet_iff.1 hg
  set g := ∑ i ∈ Λ, a i • b i
  have hsum : ∑ i ∈ Λ, ‖a i‖ ^ τ ≤ (C * ‖g‖) ^ τ * ((#Λ : ℝ) ^ (1 - τ / p) / (1 - τ / p)) :=
    sum_rpow_le_of_forall_mul_card_rpow_le (fun _ _ ↦ norm_nonneg _) hτ.le hτp
      fun S hS t ht ↦ h g S t fun i hi ↦ by rw [b.coord_sum a (hS hi)]; exact ht i hi
  have hreal : (∑ i ∈ Λ, ‖a i‖ ^ τ) ^ (1 / τ) ≤ D * (N : ℝ) ^ (1 / τ - 1 / p) * ‖g‖ := by
    have hexp : (1 - τ / p) * (1 / τ) = 1 / τ - 1 / p := by field_simp
    calc (∑ i ∈ Λ, ‖a i‖ ^ τ) ^ (1 / τ)
        ≤ ((C * ‖g‖) ^ τ * ((N : ℝ) ^ (1 - τ / p) * (1 - τ / p)⁻¹)) ^ (1 / τ) := by
          refine Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ by positivity) (hsum.trans ?_)
            (by positivity)
          rw [div_eq_mul_inv]
          gcongr
      _ = D * (N : ℝ) ^ (1 / τ - 1 / p) * ‖g‖ := by
          have hCg : ((C * ‖g‖) ^ τ) ^ (1 / τ) = C * ‖g‖ := by
            rw [one_div, Real.rpow_rpow_inv (by positivity) hτ.ne']
          rw [Real.mul_rpow (by positivity) (by positivity), hCg,
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (Nat.cast_nonneg N),
            hexp]
          ring
  have hleft : b.coeffNorm τ g = ENNReal.ofReal ((∑ i ∈ Λ, ‖a i‖ ^ τ) ^ (1 / τ)) := by
    rw [b.coeffNorm_sum_smul hτ.le, ← ENNReal.ofReal_rpow_of_nonneg
      (sum_nonneg fun _ _ ↦ by positivity) (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    simp only [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hτ.le, ofReal_norm]
  rw [hleft]
  refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hD, ofReal_norm,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hα.le, ENNReal.ofReal_natCast,
    ENNReal.ofNNReal_toNNReal]

end GeneralSchauderBasis

namespace UnconditionalSchauderBasis

variable {ι 𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] (b : UnconditionalSchauderBasis ι 𝕜 E) {p τ : ℝ}

/-- For an unconditional basis with the lower Temlyakov bound, if the coefficients of
`f` have norm at least `t` on a finite set `S`, then `t (#S)^(1/p)` is at most a constant times
`‖f‖`. For `0 < p` this is a weak `ℓ^p` bound on the coefficients of `f`. -/
theorem exists_mul_card_rpow_le_norm (hT : HasLowerTemlyakovBound 𝕜 b p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E) (S : Finset ι) (t : ℝ), (∀ i ∈ S, t ≤ ‖b.coord i f‖) →
      t * (#S : ℝ) ^ (1 / p) ≤ C * ‖f‖ :=
  b.exists_mul_card_rpow_le_norm_of_bound b.norm_proj_le_nnNormProjBound hT

/-- **Bernstein's inequality** for `N`-term approximation from an unconditional basis with
the lower Temlyakov bound of exponent `p`: for `0 < τ < p` there is a constant `C` with
`‖g‖_{ℓ^τ} ≤ C N^(1/τ - 1/p) ‖g‖` for every combination `g` of at most `N` basis vectors. -/
theorem coeffNorm_le_of_mem_nTermSet_of_hasLowerTemlyakovBound
    (hT : HasLowerTemlyakovBound 𝕜 b p) (hτ : 0 < τ) (hτp : τ < p) :
    ∃ C : ℝ≥0, ∀ (N : ℕ), ∀ g ∈ nTermSet 𝕜 b N,
      b.coeffNorm τ g ≤ C * (N : ℝ≥0∞) ^ (1 / τ - 1 / p) * ‖g‖ₑ :=
  b.coeffNorm_le_of_mem_nTermSet_of_bound_of_hasLowerTemlyakovBound
    b.norm_proj_le_nnNormProjBound hT hτ hτp

/-- **Bernstein's inequality** for `N`-term approximation from an unconditional basis with
Temlyakov's property of exponent `p`: for `0 < τ < p` there is a constant `C` with
`‖g‖_{ℓ^τ} ≤ C N^(1/τ - 1/p) ‖g‖` for every combination `g` of at most `N` basis vectors. -/
theorem coeffNorm_le_of_mem_nTermSet (hT : IsTemlyakov 𝕜 b p) (hτ : 0 < τ) (hτp : τ < p) :
    ∃ C : ℝ≥0, ∀ (N : ℕ), ∀ g ∈ nTermSet 𝕜 b N,
      b.coeffNorm τ g ≤ C * (N : ℝ≥0∞) ^ (1 / τ - 1 / p) * ‖g‖ₑ :=
  b.coeffNorm_le_of_mem_nTermSet_of_hasLowerTemlyakovBound hT.lower hτ hτp

end UnconditionalSchauderBasis
