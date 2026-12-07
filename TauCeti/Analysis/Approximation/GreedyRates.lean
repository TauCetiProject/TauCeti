/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.Approximation.KolmogorovWidth

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Unitriangular
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Volume
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Module.InfDist

/-!
# The product inequality for the weak greedy algorithm

In a real inner product space, the errors `σ_n = TauCeti.greedyError K g n` of a weak greedy
sequence `g` for a bounded set `K` with constant `γ > 0` are controlled by the Kolmogorov widths
`d_m = TauCeti.kolmogorovWidth K m` through the product inequality of DeVore, Petrova and
Wojtaszczyk: for `N ≥ 0` and `m ≤ k`,

`∏_{i=1}^k σ_(N+i)² ≤ γ^(-2k) (k/m)^m (k/(k-m))^(k-m) σ_(N+1)^(2m) d_m^(2(k-m))`.

It is the comparison between greedy errors and widths behind the greedy rates of Cohen and
DeVore: taking `N = 0` and using that the greedy errors are nonincreasing turns it into bounds of
`σ_n` by powers of `d_0` and `d_m`, through which polynomial and exponential decay of the widths
transfers to the greedy errors.

The proof projects the `k` greedy elements `g_(N+1), …, g_(N+k)` onto the orthogonal complement
of the greedy space `V_(N+1)`. The Gram–Schmidt vectors of the projected family are at least as
long as the distances `dist(g_(N+i), V_(N+i)) ≥ γ σ_(N+i)`, the projected vectors have norm at most
`σ_(N+1)`, and they lie within distance `d_m + ε` of the projection of a subspace of rank at most
`m`. The volume bound `InnerProductSpace.prod_norm_gramSchmidt_sq_le` then gives the inequality
with `d_m + ε`, and `ε → 0` gives it with `d_m`.

## Main results

* `TauCeti.prod_greedyError_sq_le`: the product inequality.
* `TauCeti.greedyError_two_mul_le`: `σ_(2n) ≤ γ⁻¹ √(2 d_0 d_n)` for bounded `K` and `γ > 0`.

## References

* R. DeVore, G. Petrova and P. Wojtaszczyk, *Greedy algorithms for reduced bases in Banach
  spaces*, Constructive Approximation 37 (2013), 455–466.
* A. Cohen and R. DeVore, *Approximation of high-dimensional parametric PDEs*, Acta Numerica 24
  (2015), Theorem 8.3, (8.21), p. 138.
-/

public section

open Filter Metric Set Submodule InnerProductSpace
open scoped Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Project the terms `g (n₀ + i)` of a sequence onto the orthogonal complement of the greedy space
`V_(n₀)`. The distance from `g (n₀ + i)` to the greedy space `V_(n₀ + i)` is at most the norm of
the `i`-th Gram–Schmidt vector of the projected family: that vector differs from `g (n₀ + i)` by
the projection of `g (n₀ + i)` to `V_(n₀)` plus a combination of the earlier projected terms, all of
which lie in `V_(n₀ + i)`. -/
private theorem infDist_greedySpace_le_norm_gramSchmidt (g : ℕ → V) (n₀ : ℕ) {k : ℕ}
    (i : Fin k) :
    infDist (g (n₀ + i)) (greedySpace g (n₀ + i) : Set V) ≤
      ‖gramSchmidt ℝ (fun j : Fin k ↦ (greedySpace g n₀)ᗮ.starProjection (g (n₀ + j))) i‖ := by
  set U := greedySpace g n₀
  set h : Fin k → V := fun j ↦ Uᗮ.starProjection (g (n₀ + j))
  have hU : U ≤ greedySpace g (n₀ + i) := monotone_greedySpace g (Nat.le_add_right _ _)
  -- The Gram–Schmidt step subtracts from `h i` a vector `y` in the span of the earlier `h j`.
  set y := h i - gramSchmidt ℝ h i
  have hy : y ∈ span ℝ (h '' Iio i) := sub_gramSchmidt_mem_span_Iio h i
  have hspan : span ℝ (h '' Iio i) ≤ greedySpace g (n₀ + i) := by
    rw [span_le]
    rintro _ ⟨j, hj, rfl⟩
    simp only [h, starProjection_orthogonal_val]
    exact sub_mem (mem_greedySpace_of_lt (by simpa using hj))
      (hU (starProjection_apply_mem U _))
  have hmem : U.starProjection (g (n₀ + i)) + y ∈ greedySpace g (n₀ + i) :=
    add_mem (hU (starProjection_apply_mem U _)) (hspan hy)
  refine (infDist_le_dist_of_mem hmem).trans_eq ?_
  rw [dist_eq_norm]
  congr 1
  simp only [y, h, starProjection_orthogonal_val]
  abel

/-- The product inequality with `d_m` replaced by any `c` such that some subspace `H` of rank at
most `m` is within distance less than `c` of every point of `K`. -/
private theorem prod_greedyError_sq_le_of_forall_infDist_lt {K : Set V}
    (hK : Bornology.IsBounded K) {γ : ℝ} (hγ : 0 < γ) {g : ℕ → V} (hg : IsWeakGreedy K γ g)
    (N : ℕ) {k m : ℕ} (hmk : m ≤ k) {H : Submodule ℝ V} (hH : Module.rank ℝ H ≤ m) {c : ℝ}
    (hHK : ∀ v ∈ K, infDist v (H : Set V) < c) :
    ∏ i : Fin k, greedyError K g (N + 1 + i) ^ 2 ≤
      γ⁻¹ ^ (2 * k) * (((k : ℝ) / m) ^ m * ((k : ℝ) / (k - m)) ^ (k - m)) *
        greedyError K g (N + 1) ^ (2 * m) * c ^ (2 * (k - m)) := by
  have hg' := isWeakGreedy_iff.1 hg
  set U := greedySpace g (N + 1)
  -- Project `g (N + 1 + i)` onto the orthogonal complement of `V_(N+1)`.
  set h : Fin k → V := fun j ↦ Uᗮ.starProjection (g (N + 1 + j))
  set P := (Uᗮ.starProjection : V →ₗ[ℝ] V)
  -- The Gram–Schmidt vectors of `h` are at least `γ σ_(N+1+i)` long.
  have hlow : γ ^ (2 * k) * ∏ i : Fin k, greedyError K g (N + 1 + i) ^ 2 ≤
      ∏ i, ‖gramSchmidt ℝ h i‖ ^ 2 := by
    have hprod : γ ^ (2 * k) * ∏ i : Fin k, greedyError K g (N + 1 + i) ^ 2 =
        ∏ i : Fin k, (γ * greedyError K g (N + 1 + i)) ^ 2 := by
      simp [mul_pow, Finset.prod_mul_distrib, pow_mul]
    rw [hprod]
    gcongr with i
    · exact mul_nonneg hγ.le (greedyError_nonneg _ _ _)
    · exact ((hg' _).2).trans (infDist_greedySpace_le_norm_gramSchmidt g (N + 1) i)
  -- The projected vectors have norm at most `σ_(N+1)`.
  have ha (i : Fin k) : ‖h i‖ ≤ greedyError K g (N + 1) := by
    simp only [h, starProjection_orthogonal_val, ← dist_eq_norm, dist_starProjection_eq_infDist]
    exact infDist_le_greedyError hK (hg' _).1 g (N + 1)
  -- They lie within distance `c` of the projection of `H`, of rank at most `m`.
  have hb (i : Fin k) : infDist (h i) (H.map P : Set V) ≤ c := by
    obtain ⟨w, hw, hdist⟩ := (infDist_lt_iff ⟨0, H.zero_mem⟩).1 (hHK _ (hg' (N + 1 + i)).1)
    refine (infDist_le_dist_of_mem (mem_map_of_mem hw)).trans (le_of_lt ?_)
    refine lt_of_le_of_lt ?_ hdist
    rw [dist_eq_norm, dist_eq_norm,
      show h i - P w = Uᗮ.starProjection (g (N + 1 + i) - w) by simp [h, P, map_sub]]
    exact norm_starProjection_apply_le _ _
  have hvol := prod_norm_gramSchmidt_sq_le hmk h ((rank_map_le P H).trans hH) ha hb
  have hγk : 0 < γ ^ (2 * k) := pow_pos hγ _
  rw [← le_div_iff₀' hγk] at hlow
  refine (hlow.trans (div_le_div_of_nonneg_right hvol hγk.le)).trans_eq ?_
  simp only [inv_pow]
  ring

/-- **The product inequality** of DeVore, Petrova and Wojtaszczyk. In a real inner product space,
for a weak greedy sequence with constant `γ > 0` for a bounded set `K`, every `N` and every
`m ≤ k`,
`∏_{i=1}^k σ_(N+i)² ≤ γ^(-2k) (k/m)^m (k/(k-m))^(k-m) σ_(N+1)^(2m) d_m^(2(k-m))`. -/
theorem prod_greedyError_sq_le {K : Set V} (hK : Bornology.IsBounded K) {γ : ℝ} (hγ : 0 < γ)
    {g : ℕ → V} (hg : IsWeakGreedy K γ g) (N : ℕ) {k m : ℕ} (hmk : m ≤ k) :
    ∏ i ∈ Finset.Icc 1 k, greedyError K g (N + i) ^ 2 ≤
      γ⁻¹ ^ (2 * k) * (((k : ℝ) / m) ^ m * ((k : ℝ) / (k - m)) ^ (k - m)) *
        greedyError K g (N + 1) ^ (2 * m) * kolmogorovWidth K m ^ (2 * (k - m)) := by
  have hLHS : ∏ i ∈ Finset.Icc 1 k, greedyError K g (N + i) ^ 2 =
      ∏ i : Fin k, greedyError K g (N + 1 + i) ^ 2 := by
    rw [Fin.prod_univ_eq_prod_range (fun i ↦ greedyError K g (N + 1 + i) ^ 2),
      ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
    simp [add_assoc]
  -- The inequality holds with any `c > d_m` in place of `d_m`; let `c` decrease to `d_m`.
  let f : ℝ → ℝ := fun c ↦ γ⁻¹ ^ (2 * k) * (((k : ℝ) / m) ^ m * ((k : ℝ) / (k - m)) ^ (k - m)) *
    greedyError K g (N + 1) ^ (2 * m) * c ^ (2 * (k - m))
  have hf : Continuous f := by fun_prop
  -- This only folds the local definition `f` into the goal, at `c = d_m`.
  change _ ≤ f (kolmogorovWidth K m)
  rw [hLHS]
  refine ge_of_tendsto ((hf.tendsto _).mono_left (nhdsWithin_le_nhds (s := Ioi _)))
    (eventually_nhdsWithin_of_forall fun c (hc : kolmogorovWidth K m < c) ↦ ?_)
  obtain ⟨H, hH, hHK⟩ := exists_forall_infDist_lt_of_kolmogorovWidth_lt hK hc
  exact prod_greedyError_sq_le_of_forall_infDist_lt hK hγ hg N hmk hH hHK

/-! ### Widths control the weak greedy errors -/

noncomputable section TwoMul

open Finset Module
open scoped InnerProductSpace

/-- If `n` real numbers have squares summing to at most `2 n A ^ 2`, their product is at most
`(√2 A) ^ n`. -/
private theorem prod_le_sqrt_two_mul_pow {n : ℕ} {σ : Fin n → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∑ k, σ k ^ 2 ≤ 2 * n * A ^ 2) : ∏ k, σ k ≤ (√2 * A) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  refine ((le_abs_self _).trans_eq (abs_prod _ _)).trans ?_
  refine (Real.prod_le_sqrt_sum_sq_div_sqrt_card_pow univ (fun k ↦ |σ k|)
    fun k _ ↦ abs_nonneg _).trans ?_
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  simp only [sq_abs, card_univ, Fintype.card_fin]
  gcongr
  rw [div_le_iff₀ (Real.sqrt_pos.2 hn')]
  calc √(∑ k, σ k ^ 2) ≤ √(2 * n * A ^ 2) := Real.sqrt_le_sqrt h
    _ = √2 * A * √n := by
      rw [show 2 * (n : ℝ) * A ^ 2 = (√2 * A * √n) ^ 2 by
        rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hn'.le]; ring]
      exact Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hA) (Real.sqrt_nonneg _))

/-- Hadamard's inequality along a basis split into two blocks of `n` vectors: if, for each `j`,
the squared coordinates of `v j` along the first block sum to at most `A ^ 2` and those along the
second block to at most `B ^ 2`, then the coordinate determinant of `v` is at most `(2 A B) ^ n`
in absolute value. -/
private theorem abs_det_le_two_mul_pow {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι] {n : ℕ}
    (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) (e : Fin n ⊕ Fin n ≃ ι) (v : ι → E) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h₁ : ∀ j, ∑ k, ⟪b (.inl k), v j⟫_ℝ ^ 2 ≤ A ^ 2)
    (h₂ : ∀ j, ∑ k, ⟪b (.inr k), v j⟫_ℝ ^ 2 ≤ B ^ 2) :
    |(b.reindex e).toBasis.det v| ≤ (2 * A * B) ^ n := by
  set σ : Fin n ⊕ Fin n → ℝ :=
    fun s ↦ ‖WithLp.toLp 2 ((b.reindex e).toBasis.toMatrix v (e s))‖ with hσdef
  have hσ (s : Fin n ⊕ Fin n) : σ s ^ 2 = ∑ j, ⟪b s, v j⟫_ℝ ^ 2 := by
    simp [hσdef, EuclideanSpace.norm_sq_eq, Module.Basis.toMatrix_apply,
      OrthonormalBasis.repr_apply_apply]
  have hcard : (Fintype.card ι : ℝ) = 2 * n := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have key (c : Fin n → Fin n ⊕ Fin n) {C : ℝ} (hC : 0 ≤ C)
      (h : ∀ j, ∑ k, ⟪b (c k), v j⟫_ℝ ^ 2 ≤ C ^ 2) : ∏ k, σ (c k) ≤ (√2 * C) ^ n := by
    refine prod_le_sqrt_two_mul_pow (σ := fun k ↦ σ (c k)) hC ?_
    calc ∑ k, σ (c k) ^ 2 = ∑ k, ∑ j, ⟪b (c k), v j⟫_ℝ ^ 2 := sum_congr rfl fun k _ ↦ hσ (c k)
      _ = ∑ j, ∑ k, ⟪b (c k), v j⟫_ℝ ^ 2 := Finset.sum_comm
      _ ≤ ∑ _j : ι, C ^ 2 := sum_le_sum fun j _ ↦ h j
      _ = 2 * n * C ^ 2 := by simp [hcard]
  rw [Module.Basis.det_apply]
  calc _ ≤ ∏ i, ‖WithLp.toLp 2 ((b.reindex e).toBasis.toMatrix v i)‖ :=
        Matrix.abs_det_le_prod_norm_toLp _
    _ = ∏ s, σ s := (e.prod_comp _).symm
    _ = (∏ k, σ (.inl k)) * ∏ k, σ (.inr k) := Fintype.prod_sum_type σ
    _ ≤ (√2 * A) ^ n * (√2 * B) ^ n :=
        mul_le_mul (key _ hA h₁) (key _ hB h₂) (prod_nonneg fun _ _ ↦ norm_nonneg _)
          (pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) hA) _)
    _ = (2 * A * B) ^ n := by
      rw [← mul_pow]
      congr 1
      linear_combination A * B * Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2)

/-- In a subspace `F` of dimension `n + m`, some orthonormal basis ends with `m` vectors
orthogonal to a given subspace `W` of dimension at most `n`. -/
private theorem exists_orthonormalBasis_mem_orthogonal {F W : Submodule ℝ V}
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ W] {m n : ℕ} (hF : finrank ℝ F = n + m)
    (hW : finrank ℝ W ≤ n) :
    ∃ b : OrthonormalBasis (Fin n ⊕ Fin m) ℝ F, ∀ k, (b (.inr k) : V) ∈ Wᗮ := by
  let φ : F →ₗ[ℝ] W := W.orthogonalProjectionOnto.toLinearMap ∘ₗ F.subtype
  have hT : m ≤ finrank ℝ (LinearMap.ker φ) := by
    have := LinearMap.finrank_range_add_finrank_ker φ
    have := (Submodule.finrank_le (LinearMap.range φ)).trans hW
    omega
  let e := stdOrthonormalBasis ℝ (LinearMap.ker φ)
  let w : Fin m → F := fun k ↦ e (Fin.castLE hT k)
  have hw : Orthonormal ℝ w :=
    (e.orthonormal.comp _ (Fin.castLE_injective hT)).comp_linearIsometry
      (LinearMap.ker φ).subtypeₗᵢ
  have hwW (k : Fin m) : (w k : V) ∈ Wᗮ := by
    exact Submodule.orthogonalProjectionOnto_eq_zero_iff.1
      (LinearMap.mem_ker.1 (e (Fin.castLE hT k)).prop)
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (v := Sum.elim (fun _ : Fin n ↦ 0) w) (s := Set.range Sum.inr) (by simp [hF]) (by
      rw [orthonormal_iff_ite]
      rintro ⟨_, k, rfl⟩ ⟨_, l, rfl⟩
      change ⟪w k, w l⟫_ℝ = _
      rw [orthonormal_iff_ite.mp hw k l]
      split_ifs with h₁ h₂ h₂
      · rfl
      · exact absurd (by rw [h₁]) h₂
      · exact absurd (Sum.inr_injective (congrArg Subtype.val h₂)) h₁
      · rfl)
  exact ⟨b, fun k ↦ by rw [hb _ (Set.mem_range_self k)]; exact hwW k⟩

/-! ### Residuals of the greedy spaces -/

/-- The residual `g i - P_(V_i) (g i)` of `g i` against the greedy space `V_i`. -/
private def residual (g : ℕ → V) (i : ℕ) : V :=
  g i - (greedySpace g i).starProjection (g i)

private theorem norm_residual (g : ℕ → V) (i : ℕ) :
    ‖residual g i‖ = infDist (g i) (greedySpace g i : Set V) := by
  rw [residual, ← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]

private theorem residual_mem_orthogonal (g : ℕ → V) (i : ℕ) :
    residual g i ∈ (greedySpace g i)ᗮ :=
  Submodule.sub_starProjection_mem_orthogonal _

private theorem residual_mem {g : ℕ → V} {i j : ℕ} (h : i < j) :
    residual g i ∈ greedySpace g j :=
  Submodule.sub_mem _ (mem_greedySpace_of_lt h)
    (monotone_greedySpace g h.le (Submodule.starProjection_apply_mem _ _))

private theorem inner_residual_self (g : ℕ → V) (i : ℕ) :
    ⟪residual g i, g i⟫_ℝ = ‖residual g i‖ ^ 2 := by
  have h : ⟪residual g i, (greedySpace g i).starProjection (g i)⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _)
      (residual_mem_orthogonal g i)
  rw [← real_inner_self_eq_norm_sq, ← sub_eq_zero, ← inner_sub_right]
  simp [residual] at h ⊢

/-- For a weak greedy sequence with `γ σ_N > 0`, the greedy space `V_N` has an orthonormal basis,
the normalized residuals, in which the coordinate determinant of `g 0, …, g (N - 1)` is at least
`(γ σ_N) ^ N`. -/
private theorem exists_orthonormalBasis_pow_le_det {K : Set V} (hK : Bornology.IsBounded K)
    {γ : ℝ} (hγ : 0 ≤ γ) {g : ℕ → V} (hg : IsWeakGreedy K γ g) {N : ℕ}
    (hσ : 0 < γ * greedyError K g N) :
    ∃ b : OrthonormalBasis (Fin N) ℝ (greedySpace g N),
      (γ * greedyError K g N) ^ N ≤ b.toBasis.det fun j ↦ ⟨g j, mem_greedySpace_of_lt j.isLt⟩ := by
  have hr (i : Fin N) : γ * greedyError K g N ≤ ‖residual g i‖ := by
    rw [norm_residual]
    exact (mul_le_mul_of_nonneg_left (antitone_greedyError hK g i.isLt.le) hγ).trans
      (isWeakGreedy_iff.1 hg i).2
  have hr0 (i : Fin N) : residual g i ≠ 0 := norm_pos_iff.1 (hσ.trans_le (hr i))
  let u : Fin N → V := fun i ↦ ‖residual g i‖⁻¹ • residual g i
  have huo (i : Fin N) : u i ∈ (greedySpace g i)ᗮ :=
    Submodule.smul_mem _ _ (residual_mem_orthogonal g i)
  have hum {i : Fin N} {j : ℕ} (h : (i : ℕ) < j) : u i ∈ greedySpace g j :=
    Submodule.smul_mem _ _ (residual_mem h)
  let u' : Fin N → greedySpace g N := fun i ↦ ⟨u i, hum i.isLt⟩
  have hu : Orthonormal ℝ u' := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪u i, u j⟫_ℝ = _
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h.ne, ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal (hum h) (huo j)
    · simp only [↓reduceIte]
      rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hr0 i)), one_pow]
    · simp only [h.ne', ↓reduceIte]
      exact Submodule.inner_left_of_mem_orthogonal (hum h) (huo i)
  have hN : finrank ℝ (greedySpace g N) = Fintype.card (Fin N) :=
    le_antisymm ((finrank_le_of_rank_le (rank_greedySpace_le g N)).trans (Fintype.card_fin N).ge)
      hu.linearIndependent.fintype_card_le_finrank
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (v := u')
    (s := Set.univ) hN (hu.comp _ Subtype.val_injective)
  refine ⟨b, ?_⟩
  have hM (i j : Fin N) : b.toBasis.toMatrix (fun j : Fin N ↦ (⟨g j, mem_greedySpace_of_lt j.isLt⟩ :
      greedySpace g N)) i j = ⟪u i, g j⟫_ℝ := by
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, hb i (Set.mem_univ i)]
    rfl
  have htri : (b.toBasis.toMatrix fun j : Fin N ↦ (⟨g j, mem_greedySpace_of_lt j.isLt⟩ :
      greedySpace g N)).IsUpperTriangular := fun i j h ↦ by
    rw [hM]
    exact Submodule.inner_left_of_mem_orthogonal (mem_greedySpace_of_lt h) (huo i)
  rw [Module.Basis.det_apply, Matrix.det_of_isUpperTriangular htri]
  calc (γ * greedyError K g N) ^ N = ∏ _i : Fin N, γ * greedyError K g N := by simp
    _ ≤ ∏ i : Fin N, ‖residual g i‖ := prod_le_prod₀ (fun _ _ ↦ hσ.le) fun i _ ↦ hr i
    _ = _ := by
      refine prod_congr rfl fun i _ ↦ ?_
      rw [hM, real_inner_smul_left, inner_residual_self]
      field_simp [norm_ne_zero_iff.2 (hr0 i)]

/-- `(γ σ_(2n)) ^ 2 ≤ 2 d_0 δ` for `n ≠ 0` and every `δ > d_n`. -/
private theorem sq_mul_greedyError_two_mul_le {K : Set V} (hK : Bornology.IsBounded K) {γ : ℝ}
    (hγ : 0 ≤ γ) {g : ℕ → V} (hg : IsWeakGreedy K γ g) {n : ℕ} (hn : n ≠ 0) {δ : ℝ}
    (hδ : kolmogorovWidth K n < δ) :
    (γ * greedyError K g (2 * n)) ^ 2 ≤ 2 * kolmogorovWidth K 0 * δ := by
  have hd0 := kolmogorovWidth_nonneg K 0
  have hδ0 : 0 ≤ δ := (kolmogorovWidth_nonneg K n).trans hδ.le
  rcases (mul_nonneg hγ (greedyError_nonneg K g (2 * n))).eq_or_lt with h0 | hσ
  · rw [← h0, sq, zero_mul]
    exact mul_nonneg (mul_nonneg zero_le_two hd0) hδ0
  obtain ⟨W, hW, hWδ⟩ := exists_lt_of_kolmogorovWidth_lt hδ
  have : FiniteDimensional ℝ W :=
    Module.rank_lt_aleph0_iff.1 (hW.trans_lt (Cardinal.natCast_lt_aleph0))
  obtain ⟨b₁, hb₁⟩ := exists_orthonormalBasis_pow_le_det hK hγ hg hσ
  obtain ⟨b₂, hb₂⟩ := exists_orthonormalBasis_mem_orthogonal (m := n)
    (by rw [finrank_eq_card_basis b₁.toBasis, Fintype.card_fin, two_mul])
    (finrank_le_of_rank_le hW)
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) := finSumFinEquiv.trans (finCongr (two_mul n).symm)
  have hdet := abs_det_le_two_mul_pow b₂ e
    (fun j : Fin (2 * n) ↦ (⟨g j, mem_greedySpace_of_lt j.isLt⟩ : greedySpace g (2 * n))) hd0 hδ0
    (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [← Real.norm_eq_abs, OrthonormalBasis.norm_det_eq _ b₁, Real.norm_eq_abs] at hdet
    have h := (hb₁.trans (le_abs_self _)).trans hdet
    rw [pow_mul] at h
    exact (pow_le_pow_iff_left₀ (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hd0) hδ0)
      hn).1 h
  · -- Bessel's inequality along the first block, and `‖g j‖ ≤ d_0`.
    have hB := (b₂.orthonormal.comp _ Sum.inl_injective).sum_inner_products_le
      (x := (⟨g j, mem_greedySpace_of_lt j.isLt⟩ : greedySpace g (2 * n))) (s := univ)
    simp only [Function.comp_apply, Real.norm_eq_abs, sq_abs] at hB
    refine hB.trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    have := infDist_le_greedyError hK (isWeakGreedy_iff.1 hg j).1 g 0
    simpa [Submodule.bot_coe] using this
  · -- Bessel's inequality along the second block, against `g j - y` with `y ∈ W` close to `g j`.
    obtain ⟨y, hy, hdist⟩ := (infDist_lt_iff ⟨0, W.zero_mem⟩).1
      ((hK.infDist_le_iSup_infDist (isWeakGreedy_iff.1 hg j).1 W).trans_lt hWδ)
    have hB := ((b₂.orthonormal.comp _ Sum.inr_injective).comp_linearIsometry
      (greedySpace g (2 * n)).subtypeₗᵢ).sum_inner_products_le (x := g j - y) (s := univ)
    have heq (k : Fin n) : ⟪b₂ (.inr k), (⟨g j, mem_greedySpace_of_lt j.isLt⟩ :
        greedySpace g (2 * n))⟫_ℝ = ⟪(b₂ (.inr k) : V), g j - y⟫_ℝ := by
      rw [inner_sub_right, Submodule.inner_left_of_mem_orthogonal hy (hb₂ k), sub_zero]
      rfl
    simp only [heq]
    simp only [Function.comp_apply, Real.norm_eq_abs, sq_abs, Submodule.coe_subtypeₗᵢ] at hB
    exact hB.trans (pow_le_pow_left₀ (norm_nonneg _) (by rw [← dist_eq_norm]; exact hdist.le) 2)

/-- **Widths control the weak greedy errors** (Cohen–DeVore, Corollary 8.4 (i), second form): for
a bounded set `K` in a real inner product space and a weak greedy sequence `g` with constant
`γ > 0`, `σ_(2n) ≤ γ⁻¹ √(2 d_0 d_n)` for every `n`. -/
theorem greedyError_two_mul_le {K : Set V} (hK : Bornology.IsBounded K) {γ : ℝ} (hγ : 0 < γ)
    {g : ℕ → V} (hg : IsWeakGreedy K γ g) (n : ℕ) :
    greedyError K g (2 * n) ≤ γ⁻¹ * √(2 * kolmogorovWidth K 0 * kolmogorovWidth K n) := by
  rw [← div_eq_inv_mul, le_div_iff₀' hγ]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  have hd0 := kolmogorovWidth_nonneg K 0
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `γ σ_0 ≤ ‖g 0‖ ≤ d_0`.
    have h1 : γ * greedyError K g 0 ≤ kolmogorovWidth K 0 :=
      (isWeakGreedy_iff.1 hg 0).2.trans ((infDist_le_greedyError hK (isWeakGreedy_iff.1 hg 0).1 g
        0).trans (greedyError_zero K g).le)
    have h0 : 0 ≤ γ * greedyError K g 0 := mul_nonneg hγ.le (greedyError_nonneg K g 0)
    rw [mul_zero]
    nlinarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hc : 0 < 2 * kolmogorovWidth K 0 + 1 := by linarith
  refine (sq_mul_greedyError_two_mul_le hK hγ.le hg hn.ne'
    (lt_add_of_pos_right _ (div_pos hε hc))).trans ?_
  rw [mul_add, add_le_add_iff_left]
  calc 2 * kolmogorovWidth K 0 * (ε / (2 * kolmogorovWidth K 0 + 1))
      ≤ (2 * kolmogorovWidth K 0 + 1) * (ε / (2 * kolmogorovWidth K 0 + 1)) := by
        gcongr
        linarith
    _ = ε := mul_div_cancel₀ _ hc.ne'

end TwoMul

end TauCeti
