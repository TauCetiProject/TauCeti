/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.RowMajor
public import TauCeti.Probability.Distributions.Gaussian.Width
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.InnerProductSpace.Continuous
import TauCeti.Analysis.Matrix.RowMajor.L2OpNorm
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
import TauCeti.Probability.Concentration.Poincare.Herbst
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.RandomMatrices.Ginibre.OperatorNorm

/-!
# The largest restricted singular value of a Gaussian matrix

Let `G` be an `m × n` matrix of independent standard real Gaussians and `K` a subset of the unit
ball of `ℝⁿ`. The number `sup_{u ∈ K} ‖G u‖` is the largest singular value of `G` restricted to
`K`; for the unit sphere it is the operator norm. This file bounds it in expectation
and in probability by the Gaussian width `w(K) = E sup_{u ∈ K} ⟪g, u⟫`.

For empty `K` the supremum and the width are `0`, and the bounds hold trivially.

## Main results

* `TauCeti.Probability.lipschitzWith_iSup_norm_toEuclideanLin_toMatrix`: for `K` in the ball of
  radius `R`, `sup_{u ∈ K} ‖G u‖` is an `R`-Lipschitz function of the entries of `G`, for the
  Euclidean norm.
* `TauCeti.Probability.integral_iSup_norm_toMatrix_le`: `E sup_{u ∈ K} ‖G u‖ ≤ E ‖h‖ + w(K)`, for a
  standard Gaussian vector `h` of `ℝᵐ`.
* `TauCeti.Probability.gordon_tail_upper`: for `Γ = G / √m` and `t ≥ 0`,
  `P(sup_{u ∈ K} ‖Γ u‖ ≥ 1 + w(K) / √m + t) ≤ exp (-m t² / 2)`.

## References

* P.-G. Martinsson and J. A. Tropp, Randomized numerical linear algebra: foundations and
  algorithms, *Acta Numerica* 29 (2020), 403–572, Theorem 8.4, p. 449.
* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Lemma 8.25, p. 228.
-/

public section

open EuclideanSpace Finset MeasureTheory Metric ProbabilityTheory
open scoped Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
  {K : Set (EuclideanSpace ℝ n)}

/-- On the ball of radius `r`, `‖A u‖` is at most `r ‖A‖`. -/
private theorem norm_toEuclideanLin_le (A : Matrix m n ℝ) {u : EuclideanSpace ℝ n} {r : ℝ}
    (hu : ‖u‖ ≤ r) : ‖A.toEuclideanLin u‖ ≤ r * ‖A‖ :=
  ((A.l2_opNorm_mulVec u).trans (by gcongr)).trans_eq (mul_comm _ _)

/-- The values `‖A u‖` for `u` in a subset of a ball are bounded. -/
private theorem bddAbove_range_norm_toEuclideanLin {R : ℝ} (hK : K ⊆ closedBall 0 R)
    (A : Matrix m n ℝ) : BddAbove (Set.range fun u : K ↦ ‖A.toEuclideanLin u‖) :=
  ⟨R * ‖A‖, Set.forall_mem_range.2 fun u ↦
    norm_toEuclideanLin_le A (mem_closedBall_zero_iff.1 (hK u.property))⟩

/-- For `K` in the ball of radius `R`, the supremum `sup_{u ∈ K} ‖G u‖` is an `R`-Lipschitz
function of the matrix `G`, for the Euclidean norm of its entries. -/
theorem lipschitzWith_iSup_norm_toEuclideanLin_toMatrix {R : ℝ≥0} (hK : K ⊆ closedBall 0 R) :
    LipschitzWith R fun x : EuclideanSpace ℝ (m × n) ↦
      ⨆ u : K, ‖(toMatrix x).toEuclideanLin u‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simpa using LipschitzWith.const' (0 : ℝ)
  have := hne.to_subtype
  refine LipschitzWith.of_le_add_mul R fun x y ↦ ciSup_le fun u ↦ ?_
  have hu := mem_closedBall_zero_iff.1 (hK u.property)
  have hsub : ‖toMatrix x - toMatrix y‖ ≤ dist x y := by
    simpa [dist_eq_norm] using (lipschitzWith_toMatrix_l2_opNorm (𝕜 := ℝ)).dist_le_mul x y
  calc ‖(toMatrix x).toEuclideanLin u‖
      = ‖(toMatrix y).toEuclideanLin u + (toMatrix x - toMatrix y).toEuclideanLin u‖ := by
        rw [map_sub, LinearMap.sub_apply, add_sub_cancel]
    _ ≤ ‖(toMatrix y).toEuclideanLin u‖ + ‖(toMatrix x - toMatrix y).toEuclideanLin u‖ :=
        norm_add_le _ _
    _ ≤ _ := add_le_add
        (le_ciSup (bddAbove_range_norm_toEuclideanLin hK (toMatrix y)) u)
        ((norm_toEuclideanLin_le _ hu).trans (by gcongr))

/-- If `N` is an `η`-net of `K` in the unit ball and `P` an `η`-net of the unit sphere, a bound `B`
for the bilinear form of `A` on `N × P` gives the bound `B + 2 η ‖A‖` for `‖A u‖`, `u ∈ K`. -/
private theorem norm_toEuclideanLin_le_add_of_isCover {η : ℝ≥0} (A : Matrix m n ℝ)
    {N : Set (EuclideanSpace ℝ n)} {P : Set (EuclideanSpace ℝ m)} (hN1 : N ⊆ closedBall 0 1)
    (hN : IsCover η K N) (hP : IsCover η (sphere 0 1) P) (hPne : P.Nonempty) {B : ℝ}
    (hB : ∀ u ∈ N, ∀ v ∈ P, ⟪v, A.toEuclideanLin u⟫ ≤ B) {u : EuclideanSpace ℝ n} (hu : u ∈ K) :
    ‖A.toEuclideanLin u‖ ≤ B + 2 * η * ‖A‖ := by
  obtain ⟨u', hu', hdu⟩ := Set.mem_iUnion₂.1 (isCover_iff_subset_iUnion_closedBall.1 hN hu)
  rw [mem_closedBall, dist_eq_norm] at hdu
  set w := A.toEuclideanLin u'
  have hw : ‖w‖ ≤ ‖A‖ :=
    (norm_toEuclideanLin_le A (mem_closedBall_zero_iff.1 (hN1 hu'))).trans_eq (one_mul _)
  -- Pass from `u` to `u'`, then from the direction of `w = A u'` to a point of the net `P`.
  have h1 : ‖A.toEuclideanLin u‖ ≤ ‖w‖ + η * ‖A‖ := by
    calc ‖A.toEuclideanLin u‖ = ‖w + A.toEuclideanLin (u - u')‖ := by
          rw [map_sub, add_sub_cancel]
      _ ≤ ‖w‖ + ‖A.toEuclideanLin (u - u')‖ := norm_add_le _ _
      _ ≤ ‖w‖ + η * ‖A‖ := by gcongr; exact norm_toEuclideanLin_le A hdu
  have h2 : ‖w‖ ≤ B + η * ‖A‖ := by
    rcases eq_or_ne w 0 with h0 | h0
    · obtain ⟨v, hv⟩ := hPne
      have hB0 : 0 ≤ B := by simpa only [w, h0, inner_zero_right] using hB u' hu' v hv
      rw [h0, norm_zero]
      positivity
    have hmem : ‖w‖⁻¹ • w ∈ sphere (0 : EuclideanSpace ℝ m) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    obtain ⟨v', hv', hdv⟩ := Set.mem_iUnion₂.1 (isCover_iff_subset_iUnion_closedBall.1 hP hmem)
    rw [mem_closedBall, dist_eq_norm] at hdv
    calc ‖w‖ = ⟪v', w⟫ + ⟪‖w‖⁻¹ • w - v', w⟫ := by
          rw [inner_sub_left, add_sub_cancel, real_inner_smul_left,
            real_inner_self_eq_norm_mul_norm, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 h0)]
      _ ≤ _ := add_le_add (hB u' hu' v' hv') ((real_inner_le_norm _ _).trans (by gcongr))
  linarith

/-- The expected maximum of the bilinear form of `G` over a finite family of pairs of points of `K`
and unit vectors is at most `E ‖h‖ + w(K)`. -/
private theorem integral_sup'_inner_toMatrix_le_add_gaussianWidth {ι : Type*} [Fintype ι]
    [Nonempty ι] (hK : K ⊆ closedBall 0 1) {u : ι → EuclideanSpace ℝ n}
    {v : ι → EuclideanSpace ℝ m} (hu : ∀ p, u p ∈ K) (hv : ∀ p, ‖v p‖ = 1) :
    ∫ x, univ.sup' univ_nonempty (fun p ↦ ⟪v p, (toMatrix x).toEuclideanLin (u p)⟫)
        ∂stdGaussian (EuclideanSpace ℝ (m × n)) ≤
      (∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m)) + K.gaussianWidth := by
  have hbdd : Bornology.IsBounded K := isBounded_closedBall.subset hK
  refine (integral_sup'_inner_toEuclideanLin_toMatrix_le u v
    (fun p ↦ mem_closedBall_zero_iff.1 (hK (hu p))) hv).trans ?_
  rw [add_comm, Set.gaussianWidth_eq_integral_realSupportFunction]
  refine add_le_add (integral_finset_sup'_inner_le_integral_norm (f := id)
    IsGaussian.integrable_id univ_nonempty fun p _ ↦ (hv p).le) (integral_mono ?_
      (Set.integrable_realSupportFunction_stdGaussian hbdd) fun g ↦ sup'_le _ _ fun p _ ↦
        Set.le_realSupportFunction (hu p) (hbdd.image_inner g).bddAbove)
  exact integrable_finset_sup' univ_nonempty fun p _ ↦ IsGaussian.integrable_id.const_inner (u p)

/-- The bound for `E sup_{u ∈ K} ‖G u‖` from `η`-nets, with the error `2 η E ‖G‖`. -/
private theorem integral_iSup_norm_toMatrix_le_add [Nonempty m] (hK : K ⊆ closedBall 0 1)
    (hne : K.Nonempty) {η : ℝ≥0} (hη : η ≠ 0) :
    ∫ x, ⨆ u : K, ‖(toMatrix x).toEuclideanLin u‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)) ≤
      (∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m)) + K.gaussianWidth +
        2 * η * ∫ x, ‖toMatrix x‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
  classical
  have := hne.to_subtype
  obtain ⟨N, hNK, hNfin, hN⟩ := exists_finite_isCover_of_isCompact_closure hη
    (isBounded_closedBall.subset hK).isCompact_closure
  obtain ⟨P, hPs, hP, -⟩ := exists_finset_isCover_sphere (E := EuclideanSpace ℝ m) hη
  have hPne : (P : Set (EuclideanSpace ℝ m)).Nonempty :=
    hP.nonempty ⟨EuclideanSpace.single (Classical.arbitrary m) 1, by simp⟩
  have := hNfin.fintype
  have := (hN.nonempty hne).to_subtype
  have := hPne.to_subtype
  let u : N × (P : Set (EuclideanSpace ℝ m)) → EuclideanSpace ℝ n := fun p ↦ p.1
  let v : N × (P : Set (EuclideanSpace ℝ m)) → EuclideanSpace ℝ m := fun p ↦ p.2
  set Φ : EuclideanSpace ℝ (m × n) → ℝ := fun x ↦
    univ.sup' univ_nonempty fun p ↦ ⟪v p, (toMatrix x).toEuclideanLin (u p)⟫
  have hΦ : Integrable Φ (stdGaussian (EuclideanSpace ℝ (m × n))) :=
    integrable_sup'_inner_toEuclideanLin_toMatrix u v
  have hΦle := integral_sup'_inner_toMatrix_le_add_gaussianWidth (u := u) (v := v) hK
    (fun p ↦ hNK p.1.property) fun p ↦ mem_sphere_zero_iff_norm.1 (hPs p.2.property)
  have hG : Integrable (fun x ↦ 2 * (η : ℝ) * ‖toMatrix x‖)
      (stdGaussian (EuclideanSpace ℝ (m × n))) :=
    (IsGaussian.integrable_of_lipschitzWith lipschitzWith_toMatrix_l2_opNorm.norm).const_mul _
  have hle (x : EuclideanSpace ℝ (m × n)) (p : N × (P : Set (EuclideanSpace ℝ m))) :
      ⟪v p, (toMatrix x).toEuclideanLin (u p)⟫ ≤ Φ x :=
    le_sup' (fun p ↦ ⟪v p, (toMatrix x).toEuclideanLin (u p)⟫) (mem_univ p)
  have hpt (x : EuclideanSpace ℝ (m × n)) :
      ⨆ u : K, ‖(toMatrix x).toEuclideanLin u‖ ≤ Φ x + 2 * η * ‖toMatrix x‖ := by
    have hB (a) (ha : a ∈ N) (b) (hb : b ∈ (P : Set (EuclideanSpace ℝ m))) :
        ⟪b, (toMatrix x).toEuclideanLin a⟫ ≤ Φ x := hle x (⟨a, ha⟩, ⟨b, hb⟩)
    exact ciSup_le fun w ↦ norm_toEuclideanLin_le_add_of_isCover (toMatrix x) (hNK.trans hK)
      hN hP hPne hB w.property
  calc _ ≤ ∫ x, (Φ x + 2 * η * ‖toMatrix x‖) ∂stdGaussian (EuclideanSpace ℝ (m × n)) :=
        integral_mono
          (IsGaussian.integrable_of_lipschitzWith
            (lipschitzWith_iSup_norm_toEuclideanLin_toMatrix (R := 1) (by simpa using hK)))
          (hΦ.add hG) hpt
    _ = (∫ x, Φ x ∂stdGaussian (EuclideanSpace ℝ (m × n))) +
          2 * η * ∫ x, ‖toMatrix x‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
        rw [integral_add hΦ hG, integral_const_mul]
    _ ≤ _ := by gcongr

/-- **The expected largest restricted singular value.** For `K` in the unit ball of `ℝⁿ` and an
`m × n` matrix `G` of independent standard Gaussians, `E sup_{u ∈ K} ‖G u‖ ≤ E ‖h‖ + w(K)`, where
`h` is a standard Gaussian vector of `ℝᵐ` and `w(K)` is the Gaussian width. For empty `K` the
left side and `w(K)` are `0`. -/
theorem integral_iSup_norm_toMatrix_le (hK : K ⊆ closedBall 0 1) :
    ∫ x, ⨆ u : K, ‖(toMatrix x).toEuclideanLin u‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)) ≤
      (∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m)) + K.gaussianWidth := by
  have hrhs : 0 ≤ (∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m)) + K.gaussianWidth :=
    add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
      (Set.gaussianWidth_nonneg (isBounded_closedBall.subset hK))
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simpa using hrhs
  rcases isEmpty_or_nonempty m with hm | hm
  · simpa [Subsingleton.elim _ (0 : EuclideanSpace ℝ m)] using hrhs
  -- Let `η → 0` in the bound with the error `2 η E ‖G‖`.
  have hlim : Filter.Tendsto (fun η : ℝ≥0 ↦ (∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m)) +
      K.gaussianWidth + 2 * η * ∫ x, ‖toMatrix x‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)))
      (nhdsWithin 0 {0}ᶜ) (nhds ((∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m)) +
        K.gaussianWidth)) := by
    refine (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun η hη ↦
    integral_iSup_norm_toMatrix_le_add hK hne hη)

/-- **Gordon's upper tail bound.** Let `K` be a subset of the unit ball of `ℝⁿ` and `Γ = G / √m` for
an `m × n` matrix `G` of independent standard Gaussians. For `t ≥ 0`, the largest restricted
singular value `sup_{u ∈ K} ‖Γ u‖` is at least `1 + w(K) / √m + t` with probability at most
`exp (-m t² / 2)`. At `m = 0` the matrix `Γ` and `w(K) / √m` are `0`, and the bound is `1`. -/
theorem gordon_tail_upper (hK : K ⊆ closedBall 0 1) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ (m × n))).real
        {x | 1 + K.gaussianWidth / √(Fintype.card m : ℝ) + t ≤
          ⨆ u : K, ‖((√(Fintype.card m : ℝ))⁻¹ • toMatrix x).toEuclideanLin u‖} ≤
      Real.exp (-(Fintype.card m : ℝ) * t ^ 2 / 2) := by
  rcases (Fintype.card m).eq_zero_or_pos with hm | hm
  · simp [hm]
  have hroot : 0 < √(Fintype.card m : ℝ) := by positivity
  have hmgf := (logSobolevInequality_stdGaussian
    (EuclideanSpace ℝ (m × n))).hasSubgaussianMGF_of_lipschitzWith
      (lipschitzWith_iSup_norm_toEuclideanLin_toMatrix (R := 1) (by simpa using hK))
  refine (measureReal_mono ?_).trans ((hmgf.measure_ge_le (mul_nonneg hroot.le ht)).trans_eq ?_)
  · -- The unscaled threshold `√m + w(K) + √m t` is at least `√m t` above the mean.
    refine Set.ofPred_subset_ofPred.mpr fun x hx ↦ ?_
    simp only [map_smul, LinearMap.smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg hroot.le,
      ← Real.mul_iSup_of_nonneg (inv_nonneg.2 hroot.le)] at hx
    rw [le_inv_mul_iff₀ hroot, mul_add, mul_add, mul_one, mul_div_cancel₀ _ hroot.ne'] at hx
    have hmean := integral_iSup_norm_toMatrix_le (m := m) hK
    have hnorm := integral_norm_stdGaussian_le (EuclideanSpace ℝ m)
    rw [finrank_euclideanSpace] at hnorm
    rw [le_sub_iff_add_le']
    linarith
  · simp [mul_pow, Real.sq_sqrt, neg_mul]

end TauCeti.Probability
