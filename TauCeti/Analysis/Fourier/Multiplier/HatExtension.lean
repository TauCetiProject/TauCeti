/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Interpolation.Line
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Interpolation.MixedDeriv
public import TauCeti.Analysis.Normed.Module.SteinhausSum.Basic
public import TauCeti.Algebra.Group.BackwardDiff
public import TauCeti.Algebra.Group.InwardDifference

import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import TauCeti.Algebra.BigOperators.Finset.Superset

/-!
# Rademacher bounds for lattice hat extensions

Multilinear interpolation preserves the Rademacher bound of the lattice values in any
dimension. On the line, the frequency-weighted derivative of the hat extension has the
Rademacher bound of the weighted inward differences of the lattice symbol. Indeed,
each open cell has an endpoint farther from zero; its inward difference gives the
slope, up to sign, and its distance from zero dominates every frequency in the cell.

Thus the circle symbol's order-zero and order-one difference bounds control the two
families needed for its piecewise affine Euclidean extension, including the value at
zero.

In dimension `n`, off the coordinate hyperplanes through the lattice, a mixed partial
derivative `∂ᴬ` of the hat extension in distinct coordinates is a combination of the mixed
inward differences `Δᴮa(k)` at the corner `k` of the cell of `ξ` farthest from the coordinate
hyperplanes `kᵢ = 0`. Only the sets `B ⊇ A` occur, and every coefficient has modulus at most
one (`exists_coordinateDeriv_interp_eq_sum_smul_inwardDifference`). Since `|ξ| ≤ |k|`, the
weighted derivatives `|ξ|^|A| ∂ᴬ` have Rademacher bound at most the sum over `B ⊇ A` of the
bounds of the weighted differences `|k|^|B| Δᴮa(k)`. Summing over `A` counts the bound of
each `B` once for each of its `2^|B| ≤ 2ⁿ` subsets, which gives the bound `M ≤ 2ⁿD` for the
Mihlin constant of the hat extension in terms of its discrete counterpart
(`exists_radBound_weighted_coordinateDeriv_interp`). Here `|·|` is the Euclidean norm on both
sides; it dominates the maximum norm.

The interpolator is `SymmetricHyperbolic.LatticeGrid.interp`; its continuity,
nodal values, and hat-function representation are supplied by the existing interpolation
API. The Rademacher bounds here use independent unit-circle phases, as in `RadBound`.
Their preservation uses `radBound_of_closedAbsConvexHull_image`. On the line the inward
difference is the existing backward difference `bwdDiff (Int.sign k) a k`; in any dimension
the mixed inward differences are `inwardDifference`. The mixed derivatives are
`coordinateDeriv`, computed on each open cell by `coordinateDeriv_interp`, and their
regrouping into mixed differences is
`Fintype.sum_prod_ite_smul_eq_sum_prod_ite_smul_sum_powerset`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 5.7.11 and Theorem 5.7.9.
-/

public noncomputable section

open Set
open scoped ComplexOrder NNReal Pointwise symmDiff

namespace TauCeti

open SymmetricHyperbolic.LatticeGrid

section WeightedDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Each frequency-weighted slope of the hat extension is a contraction of one weighted
inward difference. This includes both cells adjacent to zero. -/
theorem exists_abs_le_one_weighted_deriv_interp_one_eq_smul_bwdDiff (a : ℤ → E) {t : ℝ}
    (ht : t ∉ range (Int.cast : ℤ → ℝ)) :
    ∃ (k : ℤ) (c : ℝ), |c| ≤ 1 ∧
      |t| • deriv (fun s : ℝ ↦ interp 1 (fun j : Fin 1 → ℤ ↦ a (j 0))
        (WithLp.toLp 2 fun _ : Fin 1 ↦ s)) t =
          c • (|(k : ℝ)| • bwdDiff (Int.sign k) a k) := by
  let n := ⌊t⌋
  have hn : (n : ℝ) < t := Int.floor_lt_self_iff.mpr ht
  have hn' : t < (n : ℝ) + 1 := Int.lt_floor_add_one t
  rw [(hasDerivAt_interp_one (fun j : Fin 1 → ℤ ↦ a (j 0)) n ⟨hn, hn'⟩).deriv]
  by_cases hn0 : 0 ≤ n
  · have hk : (0 : ℝ) < (n + 1 : ℤ) := by exact_mod_cast (show (0 : ℤ) < n + 1 by omega)
    have ht0 : 0 < t := (show (0 : ℝ) ≤ n by exact_mod_cast hn0).trans_lt hn
    refine ⟨n + 1, |t| / |((n + 1 : ℤ) : ℝ)|, ?_, ?_⟩
    · rw [abs_div, abs_abs, abs_abs, abs_of_pos ht0, abs_of_pos hk]
      apply (div_le_one hk).mpr
      push_cast
      exact hn'.le
    · rw [bwdDiff_apply, Int.sign_eq_one_of_pos (by omega : 0 < n + 1)]
      simp only [add_sub_cancel_right]
      have hc : |t| / |((n + 1 : ℤ) : ℝ)| * |((n + 1 : ℤ) : ℝ)| = |t| := by
        field_simp
      rw [smul_smul, hc]
  · have hk : (n : ℝ) < 0 := Int.cast_lt_zero.mpr (lt_of_not_ge hn0)
    have ht0 : t < 0 := by
      have h : n + 1 ≤ 0 := by omega
      have : (n : ℝ) + 1 ≤ 0 := by exact_mod_cast h
      exact hn'.trans_le this
    refine ⟨n, -(|t| / |(n : ℝ)|), ?_, ?_⟩
    · rw [abs_neg, abs_div, abs_abs, abs_abs, abs_of_neg ht0, abs_of_neg hk]
      exact (div_le_one (neg_pos.mpr hk)).mpr (by linarith)
    · rw [bwdDiff_apply, Int.sign_eq_neg_one_of_neg (lt_of_not_ge hn0), sub_neg_eq_add]
      have hc : |t| / |(n : ℝ)| * |(n : ℝ)| = |t| := by
        field_simp [(abs_pos.mpr hk.ne).ne']
      rw [neg_smul, smul_smul, hc]
      module

end WeightedDerivative

section MixedDerivative

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The corner of the unit cell of `t` farthest from zero dominates `t` in absolute value. -/
private theorem abs_le_abs_floor_add_ite (t : ℝ) :
    |t| ≤ |((⌊t⌋ + if 0 ≤ ⌊t⌋ then 1 else 0 : ℤ) : ℝ)| := by
  have h1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
  have h2 : t < ⌊t⌋ + 1 := Int.lt_floor_add_one t
  split_ifs with h
  · have h0 : (0 : ℝ) ≤ ⌊t⌋ := by exact_mod_cast h
    push_cast
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · have h0 : (⌊t⌋ : ℝ) + 1 ≤ 0 := by exact_mod_cast (show ⌊t⌋ + 1 ≤ 0 by omega)
    rw [add_zero, abs_of_neg (by linarith), abs_of_neg (by linarith)]
    linarith

/-- The corners `m + 1_s` of the unit cell with lower corner `m`, indexed by the set
`J = P ∆ s` of coordinates in which they differ from the corner farthest from zero,
`m + 1_P` with `P = {i | 0 ≤ mᵢ}`, are the points of that corner moved toward zero in `J`. -/
private theorem add_latticeIndicator_symmDiff (m : Fin n → ℤ) (J : Finset (Fin n)) :
    m + latticeIndicator (({i | 0 ≤ m i} : Finset (Fin n)) ∆ J) =
      inwardPoint (m + latticeIndicator {i | 0 ≤ m i}) J := by
  funext i
  by_cases hi : 0 ≤ m i
  · have hs : (m i + 1).sign = 1 := Int.sign_eq_one_of_pos (by omega)
    by_cases hiJ : i ∈ J <;> simp [hi, hiJ, Finset.mem_symmDiff, hs]
  · have hs : (m i).sign = -1 := Int.sign_eq_neg_one_of_neg (by omega)
    by_cases hiJ : i ∈ J <;> simp [hi, hiJ, Finset.mem_symmDiff, hs]

/-- Off the coordinate hyperplanes through the lattice, a mixed derivative of the hat
extension in distinct coordinates is a combination of the mixed inward differences at a
lattice point `k` with `|ξᵢ| ≤ |kᵢ|` in every coordinate (the corner of the cell of `ξ`
farthest from zero). Only the coordinate sets containing the differentiated ones occur, and
every coefficient has modulus at most one. -/
theorem exists_coordinateDeriv_interp_eq_sum_smul_inwardDifference (a : (Fin n → ℤ) → E)
    {α : List (Fin n)} (hα : α.Nodup) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ∀ i, ξ i ∉ range (Int.cast : ℤ → ℝ)) :
    ∃ (k : Fin n → ℤ) (c : Finset (Fin n) → ℝ), (∀ i, |ξ i| ≤ |(k i : ℝ)|) ∧
      (∀ B, |c B| ≤ 1) ∧ (∀ B, ¬α.toFinset ⊆ B → c B = 0) ∧
      coordinateDeriv α (interp 1 a) ξ = ∑ B, c B • inwardDifference a B k := by
  classical
  set m : Fin n → ℤ := fun i ↦ ⌊ξ i⌋
  set P : Finset (Fin n) := {i | 0 ≤ m i} with hP
  -- The weights of the upper and lower corners of the cell in each coordinate, after
  -- differentiating in the coordinates of `α`, and then those of the outer and inner corners.
  set x : Fin n → ℝ := fun i ↦ if i ∈ α.toFinset then 1 else ξ i - m i with hx
  set y : Fin n → ℝ := fun i ↦ if i ∈ α.toFinset then -1 else 1 - (ξ i - m i) with hy
  set u : Fin n → ℝ := fun i ↦ if i ∈ P then x i else y i with hu
  set v : Fin n → ℝ := fun i ↦ if i ∈ P then y i else x i with hv
  have hcell : ∀ i, ξ i / 1 ∈ Ioo (m i : ℝ) (m i + 1) := fun i ↦ by
    rw [div_one]
    exact ⟨Int.floor_lt_self_iff.mpr (hξ i), Int.lt_floor_add_one _⟩
  refine ⟨m + latticeIndicator P, fun B ↦ ∏ i, if i ∈ B then -v i else u i + v i,
    fun i ↦ by simpa [hP] using abs_le_abs_floor_add_ite (ξ i), fun B ↦ ?_, fun B hB ↦ ?_, ?_⟩
  · rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
    have h1 : (m i : ℝ) ≤ ξ i := Int.floor_le (ξ i)
    have h2 : ξ i < m i + 1 := Int.lt_floor_add_one (ξ i)
    by_cases hiB : i ∈ B <;> by_cases hiα : i ∈ α <;> by_cases hiP : i ∈ P <;>
      simp only [hiB, hiα, hiP, hu, hv, hx, hy, List.mem_toFinset, ite_true, ite_false] <;>
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨i, hiα, hiB⟩ := Finset.not_subset.mp hB
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hiα' : i ∈ α := List.mem_toFinset.mp hiα
    by_cases hiP : i ∈ P <;> simp [hiB, hiα', hiP, hu, hv, hx, hy]
  -- Index the corners by the coordinates in which they differ from the outer corner, then
  -- expand the product-weighted combination in mixed differences.
  rw [coordinateDeriv_interp 1 a m α hα hcell]
  simp_rw [inwardDifference_def]
  rw [← Fintype.sum_prod_ite_smul_eq_sum_prod_ite_smul_sum_powerset u v
    (fun J ↦ a (inwardPoint (m + latticeIndicator P) J))]
  symm
  refine Fintype.sum_bijective (symmDiff P)
    (Function.Involutive.bijective (symmDiff_symmDiff_cancel_left P)) _ _ fun J ↦ ?_
  simp only [div_one, inv_one]
  rw [add_latticeIndicator_symmDiff]
  congr 1
  rw [← Finset.prod_mul_prod_compl α.toFinset (fun i ↦ if i ∈ J then v i else u i)]
  congr 1
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hiα : i ∈ α := List.mem_toFinset.mp hi
    by_cases hiP : i ∈ P <;> by_cases hiJ : i ∈ J <;>
      simp [hu, hv, hx, hy, hiα, hiP, hiJ, Finset.mem_symmDiff]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hiα : i ∉ α := fun h ↦ Finset.mem_compl.mp hi (List.mem_toFinset.mpr h)
    by_cases hiP : i ∈ P <;> by_cases hiJ : i ∈ J <;>
      simp [hu, hv, hx, hy, hiα, hiP, hiJ, Finset.mem_symmDiff]

end MixedDerivative

section Rademacher

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {p : ℝ} {C : ℝ≥0}

/-- Multilinear hat extension preserves the Rademacher bound of the lattice values.
The mesh and the dimension are arbitrary, and no completeness is required. -/
theorem RadBound.range_interp {n : ℕ} (hp : 1 ≤ p)
    {a : (Fin n → ℤ) → X →L[ℂ] Y} (ha : RadBound p (range a) C) (h : ℝ) :
    RadBound p (range (interp h a)) C := by
  apply radBound_of_closedAbsConvexHull_image hp ha
  rintro _ ⟨ξ, rfl⟩ x
  rw [interp_def]
  simp only [sum_apply, smul_apply]
  have hc := (absConvex_convexClosedHull (𝕜 := ℂ)
    (s := (fun A : X →L[ℂ] Y ↦ A x) '' range a)).2.lift ℝ
  have hmem := hc.sum_mem (t := Finset.univ)
    (w := fun s ↦ interpWeight (interpFrac h ξ) s)
    (z := fun s ↦ a (interpIndex h ξ + latticeIndicator s) x)
    (fun s _ ↦ interpWeight_interpFrac_nonneg h ξ s)
    (sum_interpWeight (interpFrac h ξ))
    (fun s _ ↦ subset_closedAbsConvexHull ⟨_, ⟨_, rfl⟩, rfl⟩)
  simpa using hmem

/-- The weighted inward differences of a circle symbol control the Rademacher bound
of all frequency-weighted derivatives of its hat extension off the integer lattice.
The constant is unchanged. -/
theorem RadBound.weighted_deriv_interp_one (hp : 1 ≤ p) {a : ℤ → X →L[ℂ] Y}
    (ha : RadBound p (range (fun k : ℤ ↦ |(k : ℝ)| • bwdDiff (Int.sign k) a k)) C) :
    RadBound p {A | ∃ t : ℝ, t ∉ range (Int.cast : ℤ → ℝ) ∧
      A = |t| • deriv (fun s : ℝ ↦ interp 1 (fun j : Fin 1 → ℤ ↦ a (j 0))
        (WithLp.toLp 2 fun _ : Fin 1 ↦ s)) t} C := by
  apply radBound_of_closedAbsConvexHull_image hp ha
  rintro _ ⟨t, ht, rfl⟩ x
  obtain ⟨k, c, hc, heq⟩ := exists_abs_le_one_weighted_deriv_interp_one_eq_smul_bwdDiff a ht
  rw [heq]
  simp only [smul_apply]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact (absConvex_convexClosedHull (𝕜 := ℂ)).1.smul_mem
    (by simpa using hc) (subset_closedAbsConvexHull ⟨_, ⟨k, rfl⟩, rfl⟩)

/-- The mixed inward differences of a lattice symbol, weighted by `|k|^|B|`, control the
Rademacher bound of the weighted mixed derivatives `|ξ|^|A| ∂ᴬ` of its hat extension off the
coordinate hyperplanes through the lattice: the bound for the coordinates `A` of `α` is the
sum of the bounds for the sets `B ⊇ A`. -/
theorem RadBound.weighted_coordinateDeriv_interp (hp : 1 ≤ p) {n : ℕ}
    {a : (Fin n → ℤ) → X →L[ℂ] Y} {C : Finset (Fin n) → ℝ≥0}
    (ha : ∀ B, RadBound p (range fun k : Fin n → ℤ ↦
      ‖(WithLp.toLp 2 fun i ↦ (k i : ℝ) : EuclideanSpace ℝ (Fin n))‖ ^ B.card •
        inwardDifference a B k) (C B))
    {α : List (Fin n)} (hα : α.Nodup) :
    RadBound p {T | ∃ ξ : EuclideanSpace ℝ (Fin n), (∀ i, ξ i ∉ range (Int.cast : ℤ → ℝ)) ∧
      T = ‖ξ‖ ^ α.length • coordinateDeriv α (interp 1 a) ξ}
      (∑ B with α.toFinset ⊆ B, C B) := by
  refine (RadBound.finsetSum hp _ fun B _ ↦ (ha B).closedBall_smul hp).mono ?_ le_rfl
  rintro _ ⟨ξ, hξ, rfl⟩
  obtain ⟨k, c, hk, hc, hc0, heq⟩ :=
    exists_coordinateDeriv_interp_eq_sum_smul_inwardDifference a hα hξ
  set K : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (k i : ℝ) with hK
  have hξK : ‖ξ‖ ≤ ‖K‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    simpa [hK, Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hk i) 2
  -- Every coordinate of `ξ` is nonzero, hence so is every coordinate of `k`.
  have hK1 (i : Fin n) : 1 ≤ ‖K‖ := by
    have hki : k i ≠ 0 := fun h ↦ hξ i ⟨0, by simpa [h, eq_comm] using hk i⟩
    calc (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hki
      _ = ‖K i‖ := by simp [hK]
      _ ≤ ‖K‖ := PiLp.norm_apply_le K i
  have hKne (B : Finset (Fin n)) : ‖K‖ ^ B.card ≠ 0 := by
    rcases B.eq_empty_or_nonempty with rfl | ⟨i, -⟩
    · simp
    · exact pow_ne_zero _ (by linarith [hK1 i])
  refine (Set.mem_finsetSum _ _ _).mpr ⟨fun B ↦
    ((‖ξ‖ ^ α.length * c B / ‖K‖ ^ B.card : ℝ) : ℂ) • (‖K‖ ^ B.card • inwardDifference a B k),
    fun {B} hB ↦ Set.smul_mem_smul ?_ ⟨k, rfl⟩, ?_⟩
  · have hB : α.toFinset ⊆ B := (Finset.mem_filter.mp hB).2
    have hpos : 0 < ‖K‖ ^ B.card := lt_of_le_of_ne (by positivity) (hKne B).symm
    have hweight : ‖ξ‖ ^ α.length ≤ ‖K‖ ^ B.card := by
      rw [← List.toFinset_card_of_nodup hα]
      rcases B.eq_empty_or_nonempty with rfl | ⟨i, -⟩
      · simp [Finset.subset_empty.mp hB]
      · exact (pow_le_pow_left₀ (norm_nonneg _) hξK _).trans
          (pow_le_pow_right₀ (hK1 i) (Finset.card_le_card hB))
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖ξ‖ ^ α.length), abs_of_pos hpos,
      div_le_one hpos]
    calc ‖ξ‖ ^ α.length * |c B| ≤ ‖ξ‖ ^ α.length * 1 :=
          mul_le_mul_of_nonneg_left (hc B) (by positivity)
      _ ≤ ‖K‖ ^ B.card := by rwa [mul_one]
  · rw [heq, Finset.smul_sum, Finset.sum_filter_of_ne]
    · refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [Complex.coe_smul, smul_smul, smul_smul, div_mul_cancel₀ _ (hKne B)]
    · intro B _ hB
      by_contra h
      simp [hc0 B h] at hB

/-- **Mihlin bound of a hat extension.** If the weighted mixed inward differences
`|k|^|B| Δᴮa(k)` of a lattice symbol have Rademacher bounds `C B`, then the weighted mixed
derivatives `|ξ|^|A| ∂ᴬ` of its hat extension, in the coordinates `A` of any list of distinct
coordinates, have Rademacher bounds `C' A` with `∑ A, C' A ≤ 2ⁿ ∑ B, C B`. -/
theorem exists_radBound_weighted_coordinateDeriv_interp (hp : 1 ≤ p) {n : ℕ}
    {a : (Fin n → ℤ) → X →L[ℂ] Y} {C : Finset (Fin n) → ℝ≥0}
    (ha : ∀ B, RadBound p (range fun k : Fin n → ℤ ↦
      ‖(WithLp.toLp 2 fun i ↦ (k i : ℝ) : EuclideanSpace ℝ (Fin n))‖ ^ B.card •
        inwardDifference a B k) (C B)) :
    ∃ C' : Finset (Fin n) → ℝ≥0, ∑ A, C' A ≤ 2 ^ n * ∑ B, C B ∧
      ∀ α : List (Fin n), α.Nodup →
        RadBound p {T | ∃ ξ : EuclideanSpace ℝ (Fin n),
          (∀ i, ξ i ∉ range (Int.cast : ℤ → ℝ)) ∧
          T = ‖ξ‖ ^ α.length • coordinateDeriv α (interp 1 a) ξ} (C' α.toFinset) := by
  refine ⟨fun A ↦ ∑ B with A ⊆ B, C B, ?_,
    fun α hα ↦ RadBound.weighted_coordinateDeriv_interp hp ha hα⟩
  rw [Fintype.sum_sum_superset, Finset.mul_sum]
  refine Finset.sum_le_sum fun B _ ↦ ?_
  rw [nsmul_eq_mul]
  gcongr
  push_cast
  exact pow_le_pow_right₀ one_le_two (by simpa using B.card_le_univ)

end Rademacher

end TauCeti
