/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.RowMajor
public import TauCeti.Probability.Distributions.Gaussian.Width
import TauCeti.Analysis.Matrix.RowMajor.L2OpNorm
import TauCeti.MeasureTheory.Integral.FiniteExtrema
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.RandomMatrices.Ginibre.Gordon
import TauCeti.Probability.RandomMatrices.Ginibre.OperatorNorm

/-!
# Restricted singular values of a Gaussian matrix

Let `G` be an `m × n` matrix with independent standard Gaussian entries, realised as
`EuclideanSpace.toMatrix x` for `x` drawn from the standard Gaussian on `EuclideanSpace ℝ (m × n)`,
and let `K` be a set of unit vectors of `ℝⁿ` with Gaussian width `w(K)`. With `d = #m` rows, the
smallest and largest stretch of `G` on `K`, `inf_{u ∈ K} ‖G u‖` and `sup_{u ∈ K} ‖G u‖`, are
close to `√d` up to `w(K)`, and the normalized matrix `Γ = d^{-1/2} G` is nearly an isometry on
`K` when `w(K)` is small compared with `√d`.

## Main results

* `TauCeti.Probability.integral_iSup_le_integral_norm_add_gaussianWidth`: the upper comparison
  `E sup_{u ∈ K} ‖G u‖ ≤ E ‖h‖ + w(K)`, with `h` standard Gaussian in `ℝᵈ`. It complements
  Gordon's lower bound `TauCeti.Probability.integral_norm_sub_gaussianWidth_le_integral_iInf`.
* `TauCeti.Probability.gordon_tail_lower`: Gordon's lower tail
  `P(inf_{u ∈ K} ‖Γ u‖ ≤ 1 - (w(K) + 1)/√d - t) ≤ exp (-d t² / 2)` for nonempty `K` and `t ≥ 0`.
* `TauCeti.Probability.gordon_tail_upper`: the upper tail
  `P(sup_{u ∈ K} ‖Γ u‖ ≥ 1 + w(K)/√d + t) ≤ exp (-d t² / 2)` for `t ≥ 0`.

## Implementation notes

The upper comparison is the Sudakov–Fernique comparison of the bilinear process `⟪v, G u⟫`,
for `u ∈ K` and `v` in the unit sphere of `ℝᵈ`, with `⟪h, v⟫ + ⟪g, u⟫`
(`TauCeti.Probability.integral_sup'_inner_toEuclideanLin_toMatrix_le`), applied to the first
terms of a dense sequence in the product and passed to the supremum by dominated convergence
(`DenseRange.tendsto_integral_sup'_ciSup`). Neither `K` nor the supremum need be attained or
measurable.

The tails combine the two mean bounds with `E ‖h‖ ≤ √d` and `E ‖h‖ ≥ √d - 1`
(`TauCeti.Probability.integral_norm_stdGaussian_le`,
`TauCeti.Probability.sqrt_sub_one_le_integral_norm_stdGaussian`) and with one-sided Gaussian
concentration (`TauCeti.Probability.measureReal_sub_integral_ge_le_of_lipschitzWith_stdGaussian`
and its mirror image), since both restricted stretches are `1`-Lipschitz in the entries of `G`
for the Euclidean, that is Frobenius, norm
(`EuclideanSpace.lipschitzWith_iSup_norm_toEuclideanLin_toMatrix`,
`EuclideanSpace.lipschitzWith_iInf_norm_toEuclideanLin_toMatrix`).

## References

* P.-G. Martinsson and J. A. Tropp, Randomized numerical linear algebra: foundations and
  algorithms, *Acta Numerica* 29 (2020), 403–572, Theorem 8.4, p. 449.
* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Lemma 8.25, p. 228, and Theorem 9.21, p. 285.
* Y. Gordon, *On Milman's inequality and random subspaces which escape through a mesh in ℝⁿ*
  (1988).
-/

public section

open MeasureTheory ProbabilityTheory Filter Metric TopologicalSpace EuclideanSpace
open scoped Matrix.Norms.L2Operator RealInnerProductSpace NNReal

namespace TauCeti.Probability

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The supremum over `u ∈ K` and unit vectors `v` of `⟪v, A u⟫` is the supremum over `K` of
`‖A u‖`. -/
private theorem iSup_inner_toEuclideanLin_eq_iSup_norm [DecidableEq n] [Nonempty m]
    {K : Set (EuclideanSpace ℝ n)} [Nonempty K] (hK : K ⊆ sphere 0 1) (A : Matrix m n ℝ) :
    ⨆ p : K × sphere (0 : EuclideanSpace ℝ m) 1,
        ⟪(p.2 : EuclideanSpace ℝ m), A.toEuclideanLin (p.1 : EuclideanSpace ℝ n)⟫ =
      ⨆ u : K, ‖A.toEuclideanLin (u : EuclideanSpace ℝ n)‖ := by
  have hu (u : K) : ‖A.toEuclideanLin (u : EuclideanSpace ℝ n)‖ ≤ ‖A‖ :=
    (A.l2_opNorm_mulVec u).trans_eq (by rw [mem_sphere_zero_iff_norm.mp (hK u.property), mul_one])
  have hb : BddAbove (Set.range fun u : K ↦ ‖A.toEuclideanLin (u : EuclideanSpace ℝ n)‖) :=
    ⟨‖A‖, by rintro _ ⟨u, rfl⟩; exact hu u⟩
  have hb' : BddAbove (Set.range fun p : K × sphere (0 : EuclideanSpace ℝ m) 1 ↦
      ⟪(p.2 : EuclideanSpace ℝ m), A.toEuclideanLin (p.1 : EuclideanSpace ℝ n)⟫) := by
    refine ⟨‖A‖, ?_⟩
    rintro _ ⟨p, rfl⟩
    refine (real_inner_le_norm _ _).trans ?_
    rw [mem_sphere_zero_iff_norm.mp p.2.property, one_mul]
    exact hu p.1
  have hS : (sphere (0 : EuclideanSpace ℝ m) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  have := hS.to_subtype
  apply le_antisymm
  · refine ciSup_le fun p ↦ (real_inner_le_norm _ _).trans ?_
    rw [mem_sphere_zero_iff_norm.mp p.2.property, one_mul]
    exact le_ciSup hb p.1
  · refine ciSup_le fun u ↦ ?_
    set y := A.toEuclideanLin (u : EuclideanSpace ℝ n)
    -- The unit vector `y / ‖y‖`, or any unit vector if `y = 0`, has inner product `‖y‖` with `y`.
    obtain ⟨v, hv, hvy⟩ : ∃ v ∈ sphere (0 : EuclideanSpace ℝ m) 1, ⟪v, y⟫ = ‖y‖ := by
      rcases eq_or_ne y 0 with hy | hy
      · obtain ⟨v, hv⟩ := hS
        exact ⟨v, hv, by simp [hy]⟩
      · have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
        refine ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr ?_, ?_⟩
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy']
        · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hy']
    exact hvy ▸ le_ciSup hb' (u, ⟨v, hv⟩)

/-- **The upper Gaussian comparison for restricted singular values.** For a set `K` of unit
vectors and a standard Gaussian matrix `G`, the expected supremum of `‖G u‖` over `K` is at most
the expected norm of a standard Gaussian vector `h` in the target space plus the Gaussian width
of `K`: `E sup_{u ∈ K} ‖G u‖ ≤ E ‖h‖ + w(K)`. -/
theorem integral_iSup_le_integral_norm_add_gaussianWidth [DecidableEq n]
    {K : Set (EuclideanSpace ℝ n)} (hK : K ⊆ sphere 0 1) :
    ∫ x, ⨆ u : K, ‖(toMatrix x).toEuclideanLin (u : EuclideanSpace ℝ n)‖
        ∂stdGaussian (EuclideanSpace ℝ (m × n)) ≤
      (∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m)) + K.gaussianWidth := by
  have hKb : Bornology.IsBounded K := isBounded_sphere.subset hK
  have hw₀ := Set.gaussianWidth_nonneg hKb
  have hh₀ : 0 ≤ ∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m) :=
    integral_nonneg fun _ ↦ norm_nonneg _
  -- If `K` is empty or there are no rows, the integrand vanishes.
  rcases isEmpty_or_nonempty K with hK₀ | hK₀
  · simp only [Real.iSup_of_isEmpty, integral_zero]
    linarith
  rcases isEmpty_or_nonempty m with hm | hm
  · have hz (x : EuclideanSpace ℝ (m × n)) (u : K) :
        ‖(toMatrix x).toEuclideanLin (u : EuclideanSpace ℝ n)‖ = 0 :=
      norm_eq_zero.mpr (Subsingleton.elim _ _)
    simp only [hz, ciSup_const, integral_zero]
    linarith
  -- Sample the bilinear process `⟪v, G u⟫` along a dense sequence of `K × S`.
  let S := sphere (0 : EuclideanSpace ℝ m) 1
  have : Nonempty S := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  have hu (a : K) : ‖a.val‖ = 1 := mem_sphere_zero_iff_norm.mp (hK a.property)
  have hv (a : S) : ‖a.val‖ = 1 := mem_sphere_zero_iff_norm.mp a.property
  let w := denseSeq (K × S)
  have hw : DenseRange w := denseRange_denseSeq _
  have hG := hw.tendsto_integral_sup'_ciSup
    (f := fun x p ↦ ⟪(p.2 : EuclideanSpace ℝ m), (toMatrix x).toEuclideanLin p.1.val⟫)
    (fun p ↦ (continuous_const.inner
      (continuous_toEuclideanLin_toMatrix p.1.val)).aestronglyMeasurable)
    (.of_forall fun x ↦ by fun_prop) (integrable_l2_opNorm_toMatrix (m := m))
    (.of_forall fun x p ↦ by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hv, one_mul]
      exact ((toMatrix x).l2_opNorm_mulVec p.1.val).trans_eq (by rw [hu, mul_one]))
  rw [integral_congr_ae (.of_forall fun x ↦
    iSup_inner_toEuclideanLin_eq_iSup_norm hK (toMatrix x))] at hG
  -- The two coordinate sequences are dense, so they recover the two widths.
  have hU := (Prod.fst_surjective.denseRange.comp hw continuous_fst
    ).tendsto_integral_sup'_inner_gaussianWidth hKb
  have hV := (Prod.snd_surjective.denseRange.comp hw continuous_snd
    ).tendsto_integral_sup'_inner_gaussianWidth isBounded_sphere
  rw [Set.gaussianWidth_sphere] at hV
  exact le_of_tendsto_of_tendsto' hG (hV.add hU) fun k ↦
    (integral_sup'_inner_toEuclideanLin_toMatrix_le (fun i : Fin (k + 1) ↦ (w i).1.val)
      (fun i ↦ (w i).2.val) (fun _ ↦ hu _) (fun _ ↦ hv _)).trans_eq (add_comm _ _)

/-- Scaling a matrix by `c ≥ 0` scales its infimum stretch on `K` by `c`. -/
private theorem iInf_norm_toEuclideanLin_smul [DecidableEq n] {K : Set (EuclideanSpace ℝ n)}
    {c : ℝ} (hc : 0 ≤ c) (A : Matrix m n ℝ) :
    ⨅ u : K, ‖(c • A).toEuclideanLin (u : EuclideanSpace ℝ n)‖ =
      c * ⨅ u : K, ‖A.toEuclideanLin (u : EuclideanSpace ℝ n)‖ := by
  rw [Real.mul_iInf_of_nonneg hc]
  simp only [map_smul, LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg hc]

/-- Scaling a matrix by `c ≥ 0` scales its supremum stretch on `K` by `c`. -/
private theorem iSup_norm_toEuclideanLin_smul [DecidableEq n] {K : Set (EuclideanSpace ℝ n)}
    {c : ℝ} (hc : 0 ≤ c) (A : Matrix m n ℝ) :
    ⨆ u : K, ‖(c • A).toEuclideanLin (u : EuclideanSpace ℝ n)‖ =
      c * ⨆ u : K, ‖A.toEuclideanLin (u : EuclideanSpace ℝ n)‖ := by
  rw [Real.mul_iSup_of_nonneg hc]
  simp only [map_smul, LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg hc]

/-- The exponent `-(√d t)² / (2 · 1²)` of the concentration bound is `-d t² / 2`. -/
private theorem neg_sq_sqrt_mul_div (d t : ℝ) (hd : 0 ≤ d) :
    -(√d * t) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2) = -d * t ^ 2 / 2 := by
  rw [mul_pow, Real.sq_sqrt hd, NNReal.coe_one]
  ring

/-- **Gordon's lower tail for the smallest restricted singular value** (Martinsson–Tropp,
Theorem 8.4). Let `K` be a nonempty set of unit vectors and `Γ = d^{-1/2} G` for a standard
Gaussian matrix `G` with `d` rows. For `t ≥ 0`,
`P(inf_{u ∈ K} ‖Γ u‖ ≤ 1 - (w(K) + 1)/√d - t) ≤ exp (-d t² / 2)`, where `w(K)` is the Gaussian
width of `K`. -/
theorem gordon_tail_lower [DecidableEq n] {K : Set (EuclideanSpace ℝ n)} (hne : K.Nonempty)
    (hK : K ⊆ sphere 0 1) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ (m × n))).real
        {x | ⨅ u : K,
            ‖((√(Fintype.card m : ℝ))⁻¹ • toMatrix x).toEuclideanLin (u : EuclideanSpace ℝ n)‖ ≤
          1 - (K.gaussianWidth + 1) / √(Fintype.card m : ℝ) - t} ≤
      Real.exp (-(Fintype.card m : ℝ) * t ^ 2 / 2) := by
  set d : ℝ := (Fintype.card m : ℝ)
  rcases (show (0 : ℝ) ≤ d from Nat.cast_nonneg _).eq_or_lt with hd | hd
  · rw [← hd, neg_zero, zero_mul, zero_div, Real.exp_zero]
    exact measureReal_le_one
  have hc : 0 < √d := Real.sqrt_pos.mpr hd
  -- The mean of the infimum is at least `√d - 1 - w(K)`.
  have hmean : √d - 1 - K.gaussianWidth ≤ ∫ x, ⨅ u : K,
      ‖(toMatrix x).toEuclideanLin (u : EuclideanSpace ℝ n)‖
        ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
    have h₁ := sqrt_sub_one_le_integral_norm_stdGaussian (EuclideanSpace ℝ m)
    rw [finrank_euclideanSpace] at h₁
    linarith [integral_norm_sub_gaussianWidth_le_integral_iInf (m := m) hne hK]
  have hlip := lipschitzWith_iInf_norm_toEuclideanLin_toMatrix (m := m) (R := 1)
    fun u hu ↦ by rw [NNReal.coe_one, mem_sphere_zero_iff_norm.mp (hK hu)]
  refine (measureReal_mono fun x hx ↦ ?_).trans
    ((measureReal_integral_sub_ge_le_of_lipschitzWith_stdGaussian _ hlip
      (mul_nonneg hc.le ht)).trans_eq (by rw [neg_sq_sqrt_mul_div d t hd.le]))
  -- On the event, the infimum is at least `√d t` below its mean.
  simp only [Set.mem_ofPred_eq, iInf_norm_toEuclideanLin_smul (inv_nonneg.mpr hc.le),
    inv_mul_le_iff₀ hc, mul_sub, mul_one, mul_div_cancel₀ _ hc.ne'] at hx ⊢
  linarith

/-- **The upper tail for the largest restricted singular value** (Martinsson–Tropp,
Theorem 8.4). Let `K` be a set of unit vectors and `Γ = d^{-1/2} G` for a standard Gaussian
matrix `G` with `d` rows. For `t ≥ 0`,
`P(sup_{u ∈ K} ‖Γ u‖ ≥ 1 + w(K)/√d + t) ≤ exp (-d t² / 2)`, where `w(K)` is the Gaussian width
of `K`. -/
theorem gordon_tail_upper [DecidableEq n] {K : Set (EuclideanSpace ℝ n)}
    (hK : K ⊆ sphere 0 1) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ (m × n))).real
        {x | 1 + K.gaussianWidth / √(Fintype.card m : ℝ) + t ≤
          ⨆ u : K,
            ‖((√(Fintype.card m : ℝ))⁻¹ • toMatrix x).toEuclideanLin (u : EuclideanSpace ℝ n)‖} ≤
      Real.exp (-(Fintype.card m : ℝ) * t ^ 2 / 2) := by
  set d : ℝ := (Fintype.card m : ℝ)
  rcases (show (0 : ℝ) ≤ d from Nat.cast_nonneg _).eq_or_lt with hd | hd
  · rw [← hd, neg_zero, zero_mul, zero_div, Real.exp_zero]
    exact measureReal_le_one
  have hc : 0 < √d := Real.sqrt_pos.mpr hd
  -- The mean of the supremum is at most `√d + w(K)`.
  have hmean : ∫ x, ⨆ u : K, ‖(toMatrix x).toEuclideanLin (u : EuclideanSpace ℝ n)‖
      ∂stdGaussian (EuclideanSpace ℝ (m × n)) ≤ √d + K.gaussianWidth := by
    have h₁ := integral_norm_stdGaussian_le (EuclideanSpace ℝ m)
    rw [finrank_euclideanSpace] at h₁
    linarith [integral_iSup_le_integral_norm_add_gaussianWidth (m := m) hK]
  have hlip := lipschitzWith_iSup_norm_toEuclideanLin_toMatrix (m := m) (R := 1)
    fun u hu ↦ by rw [NNReal.coe_one, mem_sphere_zero_iff_norm.mp (hK hu)]
  refine (measureReal_mono fun x hx ↦ ?_).trans
    ((measureReal_sub_integral_ge_le_of_lipschitzWith_stdGaussian _ hlip
      (mul_nonneg hc.le ht)).trans_eq (by rw [neg_sq_sqrt_mul_div d t hd.le]))
  -- On the event, the supremum is at least `√d t` above its mean.
  simp only [Set.mem_ofPred_eq, iSup_norm_toEuclideanLin_smul (inv_nonneg.mpr hc.le),
    le_inv_mul_iff₀ hc, mul_add, mul_one, mul_div_cancel₀ _ hc.ne'] at hx ⊢
  linarith

end TauCeti.Probability
