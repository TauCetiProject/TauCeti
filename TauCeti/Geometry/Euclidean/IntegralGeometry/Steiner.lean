/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Taylor
public import TauCeti.Geometry.Euclidean.IntegralGeometry.IntrinsicVolume
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.MixedVolume.Minkowski

/-!
# Steiner's formula

Let `E` be a real inner product space of finite dimension `d`, let `ω_k` be the volume of the unit
ball of `ℝ ^ k`, and let `V_j = TauCeti.intrinsicVolume j` be the intrinsic volumes.
**Steiner's formula** says that the volume of the outer parallel set of a convex set `K` at
distance `ε ≥ 0` is a polynomial in `ε`,

  `vol (K + closedBall 0 ε) = ∑_{j ≤ d} ε ^ (d - j) ω_(d - j) V_j(K)`.

The polynomial is `TauCeti.steinerPolynomial K`, defined in
`TauCeti.Geometry.Euclidean.IntegralGeometry.IntrinsicVolume` as the interpolation polynomial of
the parallel volume at `ε = 0, 1, …, d`; the formula says that the interpolation is exact. For
bounded `K` it is the case of two sets, `K` and the unit ball, of Minkowski's theorem on mixed
volumes (`Convex.exists_polynomial_volume_add_smul`). For unbounded convex `K` it holds because
volumes are read through `volume.real`, for which every parallel set then has volume `0`.

Two properties of the intrinsic volumes follow: `V_0` is `1` on nonempty bounded convex sets, and
`V_j` is homogeneous of degree `j` on bounded convex sets. Since the parallel set of a parallel set
is a parallel set, `(K + closedBall 0 r) + closedBall 0 ε = K + closedBall 0 (r + ε)`, the Steiner
polynomial of `K + closedBall 0 r` is that of `K` shifted by `r`, and comparing coefficients gives
the **generalized Steiner formula** for the intrinsic volumes of a parallel set: for `k ≤ d`,

  `V_k(K + closedBall 0 r) = ∑_{j ≤ k} C(d-j, d-k) (ω_(d-j) / ω_(d-k)) V_j(K) r ^ (k-j)`,

with `C(n, m)` the binomial coefficient.

## Main results

* `Convex.volume_real_add_closedBall_eq_eval_steinerPolynomial`: the parallel volume of a convex
  set is the value of its Steiner polynomial.
* `Convex.steiner_formula`: Steiner's formula, in terms of the intrinsic volumes.
* `Convex.intrinsicVolume_zero`: `V_0(K) = 1` for nonempty bounded convex `K`.
* `Convex.steinerPolynomial_smul`: the Steiner polynomial of a dilate.
* `Convex.intrinsicVolume_smul`, `Convex.intrinsicVolume_smul_of_nonneg`:
  `V_j(t • K) = |t| ^ j V_j(K)` for bounded convex `K`, and `t ^ j V_j(K)` for `t ≥ 0`.
* `Convex.steinerPolynomial_add_closedBall`: the Steiner polynomial of a parallel set is the
  Taylor shift `Polynomial.taylor r` of the Steiner polynomial.
* `Convex.intrinsicVolume_add_closedBall`: the generalized Steiner formula.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, (14.5)–(14.6),
  p. 600, for Steiner's formula, and p. 601 for the properties of the intrinsic volumes.
* M. Kiderlen, *Introduction into integral geometry and stereology*, in E. Spodarev (ed.),
  *Stochastic Geometry, Spatial Statistics and Random Fields*, Lecture Notes in Mathematics 2068,
  Springer, 2013, (2.2), p. 23.
* S. N. Chiu, D. Stoyan, W. S. Kendall and J. Mecke, *Stochastic Geometry and its Applications*,
  3rd ed., Wiley, 2013, (1.45), p. 16, for the generalized Steiner formula.
-/

public section

noncomputable section

open Bornology MeasureTheory Metric Module Polynomial Set
open scoped Pointwise

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K : Set E}

/-- For a nonempty bounded convex set the parallel volume is given by the Steiner polynomial, and
the coefficient of `ε ^ d` in it is the volume of the unit ball. -/
private theorem coeff_steinerPolynomial_and_volume_real_eq (hK : Convex ℝ K) (hKne : K.Nonempty)
    (hKb : IsBounded K) :
    (steinerPolynomial K).coeff (finrank ℝ E) = (unitBallVolume (finrank ℝ E)).toReal ∧
      ∀ ε : ℝ, 0 ≤ ε →
        volume.real (K + closedBall (0 : E) ε) = (steinerPolynomial K).eval ε := by
  -- Read `E` in the coordinates of an orthonormal basis, which preserve volume.
  let e : E ≃L[ℝ] (Fin (finrank ℝ E) → ℝ) :=
    (stdOrthonormalBasis ℝ E).repr.toContinuousLinearEquiv.trans (EuclideanSpace.equiv _ ℝ)
  have he : MeasurePreserving e :=
    (PiLp.volume_preserving_ofLp _).comp (stdOrthonormalBasis ℝ E).measurePreserving_repr
  have hvol (S : Set E) : volume.real (e '' S) = volume.real S := by
    rw [measureReal_def, measureReal_def,
      ← he.measure_preimage_emb e.toHomeomorph.measurableEmbedding, preimage_image_eq _ e.injective]
  have hconv {S : Set E} (hS : Convex ℝ S) : Convex ℝ (e '' S) := hS.linear_image e.toLinearMap
  have hbdd {S : Set E} (hS : IsBounded S) : IsBounded (e '' S) :=
    e.toContinuousLinearMap.lipschitzWith.isBounded_image hS
  -- Minkowski's theorem for `K` and the unit ball gives a polynomial, which is the Steiner one.
  obtain ⟨p, hdeg, hcoeff, hp⟩ := (hconv hK).exists_polynomial_volume_add_smul (hKne.image e)
    (hbdd hKb) (hconv (convex_closedBall (0 : E) 1)) (hbdd isBounded_closedBall)
  have heval (ε : ℝ) (hε : 0 ≤ ε) : volume.real (K + closedBall (0 : E) ε) = p.eval ε := by
    rw [← hp ε hε, ← hvol, image_add, ← smul_unitClosedBall_of_nonneg hε, image_smul_set]
  rw [steinerPolynomial_eq_of_eval_eq (natDegree_le_iff_degree_le.1 hdeg)
    fun i _ ↦ (heval i i.cast_nonneg).symm]
  refine ⟨?_, heval⟩
  rw [hcoeff, hvol, measureReal_def, volume_closedBall_eq_unitBallVolume_mul _ zero_le_one]
  simp

/-- **Steiner's formula**, polynomial form: for a convex set `K` and `ε ≥ 0`, the volume of the
outer parallel set `K + closedBall 0 ε` is the value at `ε` of the Steiner polynomial of `K`. For
unbounded `K` both sides are `0`, as `volume.real` sends infinite volumes to `0`. -/
theorem _root_.Convex.volume_real_add_closedBall_eq_eval_steinerPolynomial (hK : Convex ℝ K)
    {ε : ℝ} (hε : 0 ≤ ε) :
    volume.real (K + closedBall (0 : E) ε) = (steinerPolynomial K).eval ε := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  by_cases hKb : IsBounded K
  · exact (coeff_steinerPolynomial_and_volume_real_eq hK hKne hKb).2 ε hε
  · -- The parallel sets of `K` are unbounded and convex, so each has volume `0` or `∞`.
    have hzero (r : ℝ) (hr : 0 ≤ r) : volume.real (K + closedBall (0 : E) r) = 0 :=
      (hK.add (convex_closedBall (0 : E) r)).addHaar_real_eq_zero_of_not_isBounded volume fun h ↦
        hKb (h.subset (subset_add_left K (mem_closedBall_self hr)))
    rw [hzero ε hε, steinerPolynomial_eq_of_eval_eq (p := 0) (by simp) fun i _ ↦ by
      rw [hzero i i.cast_nonneg, eval_zero], eval_zero]

/-- **Steiner's formula.** For a convex set `K` in a real inner product space of dimension `d` and
`ε ≥ 0`, `vol (K + closedBall 0 ε) = ∑_{j ≤ d} ε ^ (d - j) ω_(d - j) V_j(K)`. For unbounded `K`
both sides are `0`, as `volume.real` sends infinite volumes to `0`. -/
theorem _root_.Convex.steiner_formula (hK : Convex ℝ K) {ε : ℝ} (hε : 0 ≤ ε) :
    volume.real (K + closedBall (0 : E) ε) = ∑ j ∈ Finset.range (finrank ℝ E + 1),
      ε ^ (finrank ℝ E - j) * (unitBallVolume (finrank ℝ E - j)).toReal *
        intrinsicVolume j K := by
  rw [hK.volume_real_add_closedBall_eq_eval_steinerPolynomial hε, eval_steinerPolynomial]

/-- The intrinsic volume `V_0` of a nonempty bounded convex set is `1`. -/
theorem _root_.Convex.intrinsicVolume_zero (hK : Convex ℝ K) (hKne : K.Nonempty)
    (hKb : IsBounded K) :
    intrinsicVolume 0 K = 1 := by
  rw [intrinsicVolume_def, ite_eq_left (Nat.zero_le _), Nat.sub_zero,
    (coeff_steinerPolynomial_and_volume_real_eq hK hKne hKb).1, div_self]
  exact ENNReal.toReal_ne_zero.2 ⟨unitBallVolume_ne_zero _, unitBallVolume_ne_top _⟩

/-- The Steiner polynomial of the dilate `t • K` of a convex set by `t ≠ 0` is
`|t| ^ d P_K(|t|⁻¹ ε)`, where `P_K` is the Steiner polynomial of `K` and `d` is the dimension. -/
theorem _root_.Convex.steinerPolynomial_smul (hK : Convex ℝ K) {t : ℝ} (ht : t ≠ 0) :
    steinerPolynomial (t • K) =
      C (|t| ^ finrank ℝ E) * (steinerPolynomial K).comp (C |t|⁻¹ * X) := by
  refine steinerPolynomial_eq_of_eval_eq (natDegree_le_iff_degree_le.1 ?_) fun i _ ↦ ?_
  · exact (natDegree_C_mul_le _ _).trans
      ((natDegree_comp_C_mul_X_le _ _).trans (natDegree_steinerPolynomial_le K))
  · have hball : closedBall (0 : E) i = t • closedBall (0 : E) (|t|⁻¹ * i) := by
      rw [smul_closedBall' ht, smul_zero, Real.norm_eq_abs,
        mul_inv_cancel_left₀ (abs_ne_zero.2 ht)]
    have hvol (S : Set E) : volume.real (t • S) = |t| ^ finrank ℝ E * volume.real S := by
      simp only [measureReal_def, Measure.addHaar_smul, abs_pow, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ |t| ^ finrank ℝ E)]
    rw [hball, ← smul_add, hvol, hK.volume_real_add_closedBall_eq_eval_steinerPolynomial
      (by positivity)]
    simp

/-- **Homogeneity of the intrinsic volumes.** For a bounded convex set `K` and a real number `t`,
`V_j(t • K) = |t| ^ j V_j(K)`. -/
theorem _root_.Convex.intrinsicVolume_smul (hK : Convex ℝ K) (hKb : IsBounded K) (j : ℕ) (t : ℝ) :
    intrinsicVolume j (t • K) = |t| ^ j * intrinsicVolume j K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  rcases eq_or_ne t 0 with rfl | ht
  · rw [zero_smul_set hKne, ← singleton_zero, intrinsicVolume_singleton, abs_zero]
    split_ifs with hj
    · rw [hj, pow_zero, one_mul, hK.intrinsicVolume_zero hKne hKb]
    · rw [zero_pow hj, zero_mul]
  rcases le_or_gt j (finrank ℝ E) with hj | hj
  · have hpow : |t| ^ finrank ℝ E * |t|⁻¹ ^ (finrank ℝ E - j) = |t| ^ j := by
      rw [inv_pow, ← pow_sub₀ _ (abs_ne_zero.2 ht) (Nat.sub_le _ _), Nat.sub_sub_self hj]
    simp only [intrinsicVolume_def, ite_eq_left hj, hK.steinerPolynomial_smul ht, coeff_C_mul,
      comp_C_mul_X_coeff]
    rw [← hpow]
    ring
  · rw [intrinsicVolume_eq_zero_of_finrank_lt hj, intrinsicVolume_eq_zero_of_finrank_lt hj,
      mul_zero]

/-- For a bounded convex set `K` and `t ≥ 0`, `V_j(t • K) = t ^ j V_j(K)`. -/
theorem _root_.Convex.intrinsicVolume_smul_of_nonneg (hK : Convex ℝ K) (hKb : IsBounded K)
    (j : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : intrinsicVolume j (t • K) = t ^ j * intrinsicVolume j K := by
  rw [hK.intrinsicVolume_smul hKb, abs_of_nonneg ht]

/-- The Steiner polynomial of the outer parallel set `K + closedBall 0 r` of a convex set `K` at
distance `r ≥ 0` is the Steiner polynomial of `K` shifted by `r`: its value at `ε` is the value of
the Steiner polynomial of `K` at `ε + r`. -/
theorem _root_.Convex.steinerPolynomial_add_closedBall (hK : Convex ℝ K) {r : ℝ} (hr : 0 ≤ r) :
    steinerPolynomial (K + closedBall (0 : E) r) = taylor r (steinerPolynomial K) := by
  refine steinerPolynomial_eq_of_eval_eq ((degree_taylor _ r).trans_le
    (degree_steinerPolynomial_le K)) fun i _ ↦ ?_
  rw [taylor_eval, add_assoc, closedBall_add_closedBall hr i.cast_nonneg, add_zero, add_comm r,
    hK.volume_real_add_closedBall_eq_eval_steinerPolynomial (by positivity)]

/-- **Generalized Steiner formula.** For a convex set `K` in a real inner product space of
dimension `d`, `r ≥ 0` and `k ≤ d`, the intrinsic volumes of the outer parallel set are
`V_k(K + closedBall 0 r) = ∑_{j ≤ k} C(d-j, d-k) (ω_(d-j) / ω_(d-k)) V_j(K) r ^ (k-j)`,
where `C(n, m)` is the binomial coefficient and `ω_m` is the volume of the unit ball of
`ℝ ^ m`. For `k = d` this is Steiner's formula `Convex.steiner_formula`. -/
theorem _root_.Convex.intrinsicVolume_add_closedBall (hK : Convex ℝ K) {r : ℝ} (hr : 0 ≤ r)
    {k : ℕ} (hk : k ≤ finrank ℝ E) :
    intrinsicVolume k (K + closedBall (0 : E) r) = ∑ j ∈ Finset.range (k + 1),
      ((finrank ℝ E - j).choose (finrank ℝ E - k) : ℝ) *
        ((unitBallVolume (finrank ℝ E - j)).toReal / (unitBallVolume (finrank ℝ E - k)).toReal) *
        intrinsicVolume j K * r ^ (k - j) := by
  rw [intrinsicVolume_def, ite_eq_left hk, hK.steinerPolynomial_add_closedBall hr,
    steinerPolynomial_eq_sum, map_sum, finsetSum_coeff, Finset.sum_div]
  -- The term of index `j` is the coefficient of `X ^ (d - k)` in `c_j (X + r) ^ (d - j)`.
  simp only [taylor_mul, taylor_C, taylor_X_pow, coeff_C_mul, coeff_X_add_C_pow]
  -- The terms with `k < j ≤ d` vanish, since then `d - j < d - k`.
  refine (Finset.sum_subset (Finset.range_subset_range.2 (Nat.succ_le_succ hk))
    fun j hjd hjk ↦ ?_).symm.trans (Finset.sum_congr rfl fun j hj ↦ ?_)
  · simp only [Finset.mem_range] at hjd hjk
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, mul_zero, zero_div]
  · have hexp : finrank ℝ E - j - (finrank ℝ E - k) = k - j := by
      have := Finset.mem_range.1 hj
      omega
    rw [hexp]
    ring

end TauCeti
