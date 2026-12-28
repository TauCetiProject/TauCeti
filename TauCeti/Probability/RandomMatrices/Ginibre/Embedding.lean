/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SubspaceEmbedding
public import TauCeti.Probability.RandomMatrices.Ginibre.RestrictedSingularValues
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Sym.Card
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Gaussian subspace embeddings and the Johnson–Lindenstrauss embedding

Let `G` be an `m × n` matrix with independent standard Gaussian entries, realised as
`EuclideanSpace.toMatrix x` for `x` drawn from the standard Gaussian on `EuclideanSpace ℝ (m × n)`,
and let `Γ = d^{-1/2} G` with `d = #m` rows. Gordon's tail bounds
(`TauCeti.Probability.gordon_tail_lower`, `TauCeti.Probability.gordon_tail_upper`) say that `Γ`
stretches every vector of a set `K` of unit vectors by a factor close to `1`, up to the Gaussian
width `w(K)` of `K` divided by `√d`; together (`TauCeti.Probability.gordon_tail`) they fail
with probability at most `2 exp (-d t² / 2)`. This file specializes them to the two sets of unit
vectors that matter for sketching:

* the unit sphere of a subspace `V` of dimension `k`, of width at most `√k`, which makes `Γ` a
  subspace embedding of `V` in the sense of `Matrix.IsSubspaceEmbedding`, as needed by
  sketch-and-solve regression (`Matrix.IsSubspaceEmbedding.sketch_and_solve`);
* the normalized differences of `N` points, at most `M = N (N - 1) / 2` unit vectors, of width at
  most `√(2 log M)`, which makes `Γ` a Johnson–Lindenstrauss embedding of the points.

## Main results

* `TauCeti.Probability.measureReal_not_isSubspaceEmbedding_le`: for a subspace `V` of dimension
  `k`, `t ≥ 0` and `a = 1 - (1 + √k)/√d - t`, the matrix `Γ` fails to be an `ε`-subspace
  embedding of `V`, with `ε = max ((1 + √k/√d + t)² - 1) (1 - a²)`, with probability at most
  `2 exp (-d t² / 2)`.
* `TauCeti.Probability.measureReal_not_sketch_and_solve_le`: for `V` the span of the columns of
  `A` and of `b`, and `ε < 1` at least the `ε` above, with the same probability every `x₀`
  minimising the sketched least-squares residual `‖Γ(Ax - b)‖²` over a set `C` satisfies
  `‖Ax₀ - b‖² ≤ ((1 + ε) / (1 - ε)) ‖Ax - b‖²` for all `x ∈ C`.
* `TauCeti.Probability.measureReal_exists_norm_toEuclideanLin_sub_notMem_Icc_le`: for points
  `a : ι → ℝⁿ` with `N = #ι`, `t ≥ 0` and `(1 + √(2 log (N (N - 1) / 2)))/√d + t ≤ ε`, the
  probability that `Γ` multiplies some distance `‖aᵢ - aⱼ‖` by a factor outside `[1 - ε, 1 + ε]`
  is at most `2 exp (-d t² / 2)`.

## Implementation notes

When `a = 1 - (1 + √k)/√d - t` is negative, the lower inequality of the subspace embedding is
vacuous: then `k ≥ 1` (or `V = ⊥`, where there is nothing to prove) and `√k/√d + t` exceeds both
`1/√d` and `1 - 1/√d`, hence `1/2`, so `ε ≥ (3/2)² - 1 > 1`.

The normalized differences of the points are indexed by the unordered pairs of distinct indices,
`Sym2 ι` off the diagonal, of which there are `N.choose 2 = N (N - 1) / 2`
(`Sym2.card_image_offDiag`); each unordered pair contributes the normalized difference of the
ordered pair `Quot.out` picks, and the opposite order gives its negative, which `Γ` stretches by
the same factor.

## References

* P.-G. Martinsson and J. A. Tropp, Randomized numerical linear algebra: foundations and
  algorithms, *Acta Numerica* 29 (2020), 403–572: §8.6, pp. 450–451 (the Johnson–Lindenstrauss
  embedding of a finite set) and §8.7, (8.5), pp. 452–453 (Gaussian subspace embeddings).
* W. B. Johnson and J. Lindenstrauss, Extensions of Lipschitz mappings into a Hilbert space,
  *Contemporary Mathematics* 26 (1984), 189–206.
-/

public section

open MeasureTheory ProbabilityTheory Metric EuclideanSpace Module
open scoped Matrix

namespace TauCeti.Probability

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The scalar step of a subspace embedding: if `r a < s < r b` with `r ≥ 0` and `s ≥ 0`, then
`(1 - ε) r² ≤ s² ≤ (1 + ε) r²` as soon as `b² - 1 ≤ ε`, `1 - a² ≤ ε`, and `1 ≤ ε` when `a < 0`. -/
private theorem one_sub_mul_sq_le_sq_and_sq_le_one_add_mul_sq {r s a b ε : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hlo : r * a < s) (hhi : s < r * b) (hb : b ^ 2 - 1 ≤ ε) (ha : 1 - a ^ 2 ≤ ε)
    (hneg : a < 0 → 1 ≤ ε) :
    (1 - ε) * r ^ 2 ≤ s ^ 2 ∧ s ^ 2 ≤ (1 + ε) * r ^ 2 := by
  have hupper : s ^ 2 ≤ (r * b) ^ 2 := pow_le_pow_left₀ hs hhi.le 2
  refine ⟨?_, by nlinarith⟩
  rcases le_or_gt 0 a with ha₀ | ha₀
  · have hlower : (r * a) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (mul_nonneg hr ha₀) hlo.le 2
    nlinarith
  · nlinarith [hneg ha₀, sq_nonneg s]

/-- **Gaussian subspace embeddings** (Martinsson–Tropp, §8.7). Let `V` be a subspace of `ℝⁿ` of
dimension `k` and `Γ = d^{-1/2} G` for a standard Gaussian matrix `G` with `d` rows. For `t ≥ 0`
and `a = 1 - (1 + √k)/√d - t`, the probability that `Γ` is not an `ε`-subspace embedding of `V`,
for `ε = max ((1 + √k/√d + t)² - 1) (1 - a²)`, is at most `2 exp (-d t² / 2)`. -/
theorem measureReal_not_isSubspaceEmbedding_le (V : Submodule ℝ (n → ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ (m × n))).real
        {x | ¬ ((√(Fintype.card m : ℝ))⁻¹ • toMatrix x).IsSubspaceEmbedding V
          (max ((1 + √(finrank ℝ V : ℝ) / √(Fintype.card m : ℝ) + t) ^ 2 - 1)
            (1 - (1 - (1 + √(finrank ℝ V : ℝ)) / √(Fintype.card m : ℝ) - t) ^ 2))} ≤
      2 * Real.exp (-(Fintype.card m : ℝ) * t ^ 2 / 2) := by
  classical
  set d : ℝ := (Fintype.card m : ℝ) with hd_def
  set k : ℝ := (finrank ℝ V : ℝ)
  have hc : 0 ≤ √d := Real.sqrt_nonneg d
  -- The unit sphere `K` of `V`, seen in `EuclideanSpace ℝ n`, has width at most `√k`.
  set L : Submodule ℝ (EuclideanSpace ℝ n) :=
    V.comap (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap
  set K : Set (EuclideanSpace ℝ n) := (L : Set (EuclideanSpace ℝ n)) ∩ sphere 0 1
  have hw : K.gaussianWidth ≤ √k :=
    L.gaussianWidth_inter_sphere_le_sqrt_finrank.trans_eq
      (by rw [((WithLp.linearEquiv 2 ℝ (n → ℝ)).ofSubmodule' V).finrank_eq])
  refine (measureReal_mono fun x hx ↦ ?_).trans (gordon_tail (K := K) Set.inter_subset_right ht)
  by_contra hgood
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at hgood hx
  refine hx (Matrix.isSubspaceEmbedding_iff.mpr fun y hy ↦ ?_)
  set Γ := (√d)⁻¹ • toMatrix x
  rcases eq_or_ne y 0 with rfl | hy₀
  · simp
  -- Write `y = r u` with `r = ‖y‖` and `u` a unit vector of `V`.
  set v : EuclideanSpace ℝ n := WithLp.toLp 2 y
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr hy₀)
  have hu : ‖v‖⁻¹ • v ∈ K :=
    ⟨L.smul_mem _ (Submodule.mem_comap.mpr hy),
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (norm_pos_iff.mp hr))⟩
  obtain ⟨hlo, hhi⟩ := hgood _ hu
  rw [← hd_def, map_smul, norm_smul, norm_inv, norm_norm,
    show Γ.toEuclideanLin v = WithLp.toLp 2 (Γ *ᵥ y) from Matrix.toLpLin_toLp _ _ _ _] at hlo hhi
  -- Squared Euclidean norms are dot products.
  have hsq : ‖v‖ ^ 2 = y ⬝ᵥ y := (EuclideanSpace.dotProduct_ofLp_self v).symm
  have hsq' : ‖(WithLp.toLp 2 (Γ *ᵥ y) : EuclideanSpace ℝ m)‖ ^ 2 = (Γ *ᵥ y) ⬝ᵥ (Γ *ᵥ y) :=
    (EuclideanSpace.dotProduct_ofLp_self _).symm
  rw [← hsq, ← hsq']
  -- The stretch `‖Γ y‖ / ‖y‖` lies between `a` and `b = 1 + √k/√d + t`.
  refine one_sub_mul_sq_le_sq_and_sq_le_one_add_mul_sq hr.le (norm_nonneg _)
    ((lt_inv_mul_iff₀ hr).mp (lt_of_le_of_lt ?_ hlo)) ((inv_mul_lt_iff₀ hr).mp (hhi.trans_le ?_))
    (le_max_left _ _) (le_max_right _ _) fun ha ↦ ((le_max_left _ _).trans' ?_)
  · have := div_le_div_of_nonneg_right (by linarith : K.gaussianWidth + 1 ≤ 1 + √k) hc
    linarith
  · have := div_le_div_of_nonneg_right hw hc
    linarith
  -- If `a < 0`, then `k ≥ 1` and `√k/√d + t ≥ 1/2`, so `ε ≥ (3/2)² - 1 ≥ 1`.
  have hk : 1 ≤ √k := Real.one_le_sqrt.mpr (by
    have : V ≠ ⊥ := fun h ↦ hy₀ (by simpa [h] using hy)
    simpa [k, Nat.one_le_iff_ne_zero, Submodule.finrank_eq_zero] using this)
  have hpq : 1 / √d ≤ √k / √d := by gcongr
  rw [add_div] at ha
  nlinarith

/-- **Gaussian sketch-and-solve.** Let `A` be an `n × p` real matrix, `b ∈ ℝⁿ`, `k` the dimension
of the span `V` of the columns of `A` and of `b`, and `Γ = d^{-1/2} G` for a standard Gaussian
matrix `G` with `d` rows. For `t ≥ 0` and `ε < 1` at least the `ε` of
`TauCeti.Probability.measureReal_not_isSubspaceEmbedding_le` for `V`, the probability that some
minimiser `x₀` of the sketched squared residual `‖Γ(Ax - b)‖²` over a set `C` fails
`‖Ax₀ - b‖² ≤ ((1 + ε) / (1 - ε)) ‖Ax - b‖²` for some `x ∈ C` is at most `2 exp (-d t² / 2)`. -/
theorem measureReal_not_sketch_and_solve_le {p : Type*} [Fintype p] (A : Matrix n p ℝ)
    (b : n → ℝ) {t ε : ℝ} (ht : 0 ≤ t)
    (hεV : max ((1 + √(finrank ℝ ↥(LinearMap.range A.mulVecLin ⊔ Submodule.span ℝ {b}) : ℝ) /
        √(Fintype.card m : ℝ) + t) ^ 2 - 1)
      (1 - (1 - (1 + √(finrank ℝ ↥(LinearMap.range A.mulVecLin ⊔ Submodule.span ℝ {b}) : ℝ)) /
        √(Fintype.card m : ℝ) - t) ^ 2) ≤ ε) (hε : ε < 1) :
    (stdGaussian (EuclideanSpace ℝ (m × n))).real
        {x | ¬ ∀ (C : Set (p → ℝ)) (x₀ : p → ℝ),
          IsMinOn (fun y ↦ ((√(Fintype.card m : ℝ))⁻¹ • toMatrix x) *ᵥ (A *ᵥ y - b) ⬝ᵥ
            ((√(Fintype.card m : ℝ))⁻¹ • toMatrix x) *ᵥ (A *ᵥ y - b)) C x₀ →
          ∀ y ∈ C, (A *ᵥ x₀ - b) ⬝ᵥ (A *ᵥ x₀ - b) ≤
            (1 + ε) / (1 - ε) * ((A *ᵥ y - b) ⬝ᵥ (A *ᵥ y - b))} ≤
      2 * Real.exp (-(Fintype.card m : ℝ) * t ^ 2 / 2) := by
  refine (measureReal_mono fun x hx ↦ ?_).trans
    (measureReal_not_isSubspaceEmbedding_le (LinearMap.range A.mulVecLin ⊔ Submodule.span ℝ {b}) ht)
  exact fun hS ↦ hx fun _ _ hmin ↦ (hS.mono le_rfl hεV).sketch_and_solve hε hmin

/-- The normalized differences of the points `a i`: a set of at most `N (N - 1) / 2` unit vectors,
`N = #ι`, containing for every pair of distinct points their normalized difference in one of the
two orders. -/
private theorem exists_finset_normalized_sub {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] (a : ι → E) :
    ∃ K : Finset E, (∀ u ∈ K, ‖u‖ = 1) ∧ K.card ≤ (Fintype.card ι).choose 2 ∧
      ∀ i j, a i ≠ a j → ∃ u ∈ K,
        u = ‖a i - a j‖⁻¹ • (a i - a j) ∨ u = ‖a j - a i‖⁻¹ • (a j - a i) := by
  classical
  -- One normalized difference for each unordered pair of distinct indices.
  let f : ι × ι → E := fun p ↦ ‖a p.1 - a p.2‖⁻¹ • (a p.1 - a p.2)
  refine ⟨((Finset.univ.offDiag.image Sym2.mk.uncurry).image fun z ↦ f z.out).filter (‖·‖ = 1),
    fun u hu ↦ (Finset.mem_filter.mp hu).2, ?_, fun i j hij ↦ ?_⟩
  · rw [← Finset.card_univ, ← Sym2.card_image_offDiag]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  -- The pair `s(i, j)` contributes the normalized difference of `(i, j)` or of `(j, i)`.
  have hp : (Sym2.mk i j).out = (i, j) ∨ (Sym2.mk i j).out = (j, i) :=
    Sym2.mk_eq_mk_iff.mp (Sym2.mk_fst_out_snd_out _)
  have hmem : Sym2.mk i j ∈ Finset.univ.offDiag.image Sym2.mk.uncurry :=
    Finset.mem_image.mpr ⟨(i, j), Finset.mem_offDiag.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _, fun h ↦ hij (congrArg a h)⟩, rfl⟩
  refine ⟨f (Sym2.mk i j).out,
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨Sym2.mk i j, hmem, rfl⟩, ?_⟩, ?_⟩
  · rcases hp with hp | hp <;> simp only [f, hp] <;>
      exact norm_smul_inv_norm (sub_ne_zero.mpr (by first | exact hij | exact hij.symm))
  · rcases hp with hp | hp <;> simp [f, hp]

/-- **The Johnson–Lindenstrauss embedding of a finite set** (Martinsson–Tropp, §8.6). Let
`a : ι → ℝⁿ` be `N` points, `M = N (N - 1) / 2`, and `Γ = d^{-1/2} G` for a standard Gaussian
matrix `G` with `d` rows. For `t ≥ 0` and `(1 + √(2 log M))/√d + t ≤ ε`, the probability that
`Γ` multiplies some distance `‖aᵢ - aⱼ‖` by a factor outside `[1 - ε, 1 + ε]` is at most
`2 exp (-d t² / 2)`. -/
theorem measureReal_exists_norm_toEuclideanLin_sub_notMem_Icc_le [DecidableEq n]
    {ι : Type*} [Fintype ι] (a : ι → EuclideanSpace ℝ n) {ε t : ℝ} (ht : 0 ≤ t)
    (hε : (1 + √(2 * Real.log ((Fintype.card ι : ℝ) * (Fintype.card ι - 1) / 2))) /
      √(Fintype.card m : ℝ) + t ≤ ε) :
    (stdGaussian (EuclideanSpace ℝ (m × n))).real
        {x | ∃ i j, ‖((√(Fintype.card m : ℝ))⁻¹ • toMatrix x).toEuclideanLin (a i - a j)‖ ∉
          Set.Icc ((1 - ε) * ‖a i - a j‖) ((1 + ε) * ‖a i - a j‖)} ≤
      2 * Real.exp (-(Fintype.card m : ℝ) * t ^ 2 / 2) := by
  classical
  set d : ℝ := (Fintype.card m : ℝ) with hd_def
  rw [← Nat.cast_choose_two] at hε
  obtain ⟨K, hK₁, hcard, hmem⟩ := exists_finset_normalized_sub a
  have hK : (K : Set (EuclideanSpace ℝ n)) ⊆ sphere 0 1 := fun u hu ↦
    mem_sphere_zero_iff_norm.mpr (hK₁ u hu)
  have hw : (K : Set (EuclideanSpace ℝ n)).gaussianWidth ≤
      √(2 * Real.log ((Fintype.card ι).choose 2 : ℕ)) := by
    refine (K.gaussianWidth_le_sqrt_two_log_card fun u hu ↦ (hK₁ u hu).le).trans
      (Real.sqrt_le_sqrt ?_)
    rcases Nat.eq_zero_or_pos K.card with h | h
    · rw [h, Nat.cast_zero, Real.log_zero, mul_zero]
      exact mul_nonneg zero_le_two (Real.log_natCast_nonneg _)
    · gcongr
  refine (measureReal_mono fun x hx ↦ ?_).trans (gordon_tail hK ht)
  by_contra hgood
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at hgood hx
  obtain ⟨i, j, hx⟩ := hx
  apply hx
  set Γ := ((√d)⁻¹ • toMatrix x).toEuclideanLin
  rcases eq_or_ne (a i) (a j) with hij | hij
  · simp [hij]
  have hr : 0 < ‖a i - a j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hij)
  -- A unit vector `u = ±(aᵢ - aⱼ)/‖aᵢ - aⱼ‖` of `K`, which `Γ` stretches by `‖Γ(aᵢ - aⱼ)‖/r`.
  obtain ⟨u, hu, hu'⟩ := hmem i j hij
  have hΓu : ‖Γ u‖ = ‖a i - a j‖⁻¹ * ‖Γ (a i - a j)‖ := by
    rcases hu' with rfl | rfl <;> simp only [map_smul, norm_smul, norm_inv, norm_norm]
    rw [← neg_sub, norm_neg, map_neg, norm_neg]
  obtain ⟨hlo, hhi⟩ := hgood u hu
  rw [← hd_def, hΓu] at hlo hhi
  have hsd : 0 ≤ √d := Real.sqrt_nonneg d
  have hw' : (K : Set (EuclideanSpace ℝ n)).gaussianWidth / √d ≤
      (1 + √(2 * Real.log ((Fintype.card ι).choose 2 : ℕ))) / √d :=
    div_le_div_of_nonneg_right (by linarith) hsd
  have hw'' : ((K : Set (EuclideanSpace ℝ n)).gaussianWidth + 1) / √d ≤
      (1 + √(2 * Real.log ((Fintype.card ι).choose 2 : ℕ))) / √d :=
    div_le_div_of_nonneg_right (by linarith) hsd
  rw [lt_inv_mul_iff₀ hr] at hlo
  rw [inv_mul_lt_iff₀ hr] at hhi
  constructor
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (by linarith) hr.le).trans hlo.le
  · rw [mul_comm]
    exact hhi.le.trans (mul_le_mul_of_nonneg_left (by linarith) hr.le)

end TauCeti.Probability
