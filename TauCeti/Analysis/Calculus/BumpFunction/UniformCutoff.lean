/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Cutoffs whose derivatives are bounded uniformly in the set

For a set `A` in a finite-dimensional real normed space and `ε > 0` there is a smooth function with
values in `[0, 1]` that is `1` near `A` and is supported in the `ε`-neighbourhood of `A`. This file
records that its derivatives of order `j` can be bounded by `ε⁻¹ ^ j` times a constant that depends
only on the space and on the order, and neither on `A` nor on `ε`.

The cutoff is a sum of integer translates of one bump function, in coordinates rescaled by a factor
of order `ε⁻¹`: those translates that do not vanish near `A`. Boundedly many of them are nonzero
near a given point, whatever `A` is, and all the translates together sum to `1`.

## Main statements

* `TauCeti.exists_forall_contDiff_cutoff_scale`: the cutoffs at scale `ε`.
* `Bornology.IsBounded.exists_forall_contDiff_cutoff_thickening`: the uniform cutoff at a fixed
  scale.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 1.4.1.
-/

public section

open Set Metric
open scoped ContDiff Topology

namespace TauCeti

/-- Cutoffs at scale `1` in Euclidean space. For every order `k` there is a bound `S k` such that
every set `A` has a smooth cutoff with values in `[0, 1]` which is `1` on the `1`-neighbourhood of
`A`, vanishes at distance more than `2 √n + 1` from `A`, and has derivatives of order `k` bounded by
`S k`. It is the locally finite sum of the integer translates of the lattice bump which do not
vanish identically on the `1`-neighbourhood of `A`. -/
private theorem exists_forall_contDiff_cutoff_euclideanSpace (n : ℕ) :
    ∃ S : ℕ → ℝ, ∀ A : Set (EuclideanSpace ℝ (Fin n)),
      ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ θ ∧ (∀ y, θ y ∈ Icc (0 : ℝ) 1) ∧
        (∀ y ∈ thickening 1 A, θ y = 1) ∧ (∀ y, θ y ≠ 0 → ∃ a ∈ A, dist y a ≤ 2 * √n + 1) ∧
        ∀ k y, ‖iteratedFDeriv ℝ k θ y‖ ≤ S k := by
  classical
  choose B hB using fun k ↦ exists_norm_iteratedFDeriv_latticeBump_le (n := n) k
  refine ⟨fun k ↦ B k * (1 + (n : ℝ)) ^ n * (8 ^ n * ∑' d : Fin n → ℤ, latticeWeight d),
    fun A ↦ ?_⟩
  let J : Set (Fin n → ℤ) := {j | ∃ y ∈ thickening 1 A, latticeBump n (y - latticePoint j) ≠ 0}
  let θ (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
    ∑' j, J.indicator (fun j ↦ latticeBump n (y - latticePoint j)) j
  -- Near each point `θ` is a finite sum of translates of the lattice bump.
  have hloc (y₀ : EuclideanSpace ℝ (Fin n)) : ∃ F : Finset (Fin n → ℤ),
      θ =ᶠ[𝓝 y₀] fun y ↦ ∑ j ∈ F, latticeBump n (y - latticePoint j) := by
    obtain ⟨s, hs⟩ := exists_finset_forall_latticeBump_sub_eq_zero
      (isBounded_ball (x := y₀) (r := 1))
    refine ⟨s.filter (· ∈ J), Filter.mem_of_superset (ball_mem_nhds y₀ one_pos) fun y hy ↦ ?_⟩
    simp only [θ, mem_ofPred_eq]
    rw [Finset.sum_filter, tsum_eq_sum (s := s) fun j hj ↦ by simp [indicator, hs y hy j hj]]
    simp [indicator]
  refine ⟨θ, contDiff_iff_contDiffAt.2 fun y ↦ ?_, fun y ↦ ⟨?_, ?_⟩, fun y hy ↦ ?_, fun y hy ↦ ?_,
    fun k y ↦ ?_⟩
  · obtain ⟨F, hF⟩ := hloc y
    exact (ContDiff.sum fun j _ ↦ contDiff_latticeBump_sub j).contDiffAt.congr_of_eventuallyEq hF
  · exact tsum_nonneg fun j ↦ indicator_nonneg (fun _ _ ↦ latticeBump_nonneg _) j
  · obtain ⟨F, hF⟩ := hloc y
    rw [hF.eq_of_nhds]
    exact sum_le_hasSum F (fun j _ ↦ latticeBump_nonneg _) (hasSum_latticeBump_sub y)
  · refine (tsum_congr fun j ↦ indicator_apply_eq_self.2 fun hj ↦ ?_).trans
      (hasSum_latticeBump_sub y).tsum_eq
    exact by_contra fun hne ↦ hj ⟨y, hy, hne⟩
  · obtain ⟨j, hj⟩ : ∃ j, J.indicator (fun j ↦ latticeBump n (y - latticePoint j)) j ≠ 0 := by
      by_contra! h
      exact hy (by simp [θ, h])
    obtain ⟨⟨z, hz, hzj⟩, hne⟩ := indicator_apply_ne_zero.1 hj
    obtain ⟨a, ha, hza⟩ := mem_thickening_iff.1 hz
    have h₁ := mem_closedBall.1 (mem_closedBall_of_latticeBump_sub_ne_zero hne)
    have h₂ := mem_closedBall'.1 (mem_closedBall_of_latticeBump_sub_ne_zero hzj)
    exact ⟨a, ha, by linarith [dist_triangle4 y (latticePoint j) z a]⟩
  · obtain ⟨F, hF⟩ := hloc y
    rw [(hF.iteratedFDeriv ℝ k).eq_of_nhds]
    exact norm_iteratedFDeriv_sum_latticeBump_sub_le (hB k) F y

/-- Coordinates in which lengths of order `ε` become lengths of order `r`: the space `E` has linear
isomorphisms `g` to Euclidean space with `dist x y ≤ ε / r * dist (g x) (g y)` and
`‖g‖ = O(ε⁻¹)`. -/
private theorem exists_forall_continuousLinearEquiv_dist_le (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      ∃ g : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        (∀ x y, dist x y ≤ ε / r * dist (g x) (g y)) ∧
          ‖(g : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))‖ ≤ ε⁻¹ * C := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  let c : ℝ := (‖e.symm.toContinuousLinearMap‖ + 1) * r
  refine ⟨c * ‖e.toContinuousLinearMap‖, by positivity, fun ε hε ↦ ?_⟩
  let g := e.trans (.smulLeft (Units.mk0 (c / ε) (by positivity)))
  have hg (x : E) : g x = (c / ε) • e x := by
    rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.smulLeft_apply_apply,
      Units.smul_mk0]
  refine ⟨g, fun x y ↦ ?_, ?_⟩
  · rw [hg, hg]
    have h := e.symm.toContinuousLinearMap.le_opNorm (e (x - y))
    rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply, ← dist_eq_norm] at h
    rw [dist_smul₀, Real.norm_of_nonneg (by positivity), dist_eq_norm (e x), ← map_sub]
    calc _ ≤ (‖e.symm.toContinuousLinearMap‖ + 1) * ‖e (x - y)‖ := h.trans (by gcongr; linarith)
      _ = _ := by simp only [c]; field_simp
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    rw [ContinuousLinearEquiv.coe_coe, hg, norm_smul, Real.norm_of_nonneg (by positivity),
      div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_left (e.toContinuousLinearMap.le_opNorm y)
      (by positivity)).trans_eq (by ring)

/-- **Cutoffs at scale `ε`.** Let `E` be a finite-dimensional real normed space and `N : ℕ`. There
is a constant `D` such that every set `A` and every `ε > 0` have a smooth cutoff `χ` with values in
`[0, 1]`, equal to `1` near `A` and supported in the `ε`-neighbourhood of `A`, whose derivatives of
order `j ≤ N` are bounded by `ε⁻¹ ^ j * D`. -/
theorem exists_forall_contDiff_cutoff_scale (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (A : Set E) (ε : ℝ), 0 < ε →
      ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ x in 𝓝ˢ A, χ x = 1) ∧
        tsupport χ ⊆ thickening ε A ∧ ∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ ε⁻¹ ^ j * D := by
  let n := Module.finrank ℝ E
  obtain ⟨S, hS⟩ := exists_forall_contDiff_cutoff_euclideanSpace n
  obtain ⟨C, hC0, hC⟩ := exists_forall_continuousLinearEquiv_dist_le E
    (r := 2 * √n + 2) (by positivity)
  let b (k : ℕ) : ℝ := C ^ k * |S k|
  refine ⟨∑ k ∈ Finset.range (N + 1), b k, Finset.sum_nonneg fun k _ ↦ by positivity,
    fun A ε hε ↦ ?_⟩
  -- The cutoff is one of scale `1` in coordinates in which distance `2 √n + 1` is distance less
  -- than `ε` in `E`.
  obtain ⟨g, hdist, hgn⟩ := hC ε hε
  obtain ⟨θ, hθ, hθ01, hθ1, hθs, hθS⟩ := hS (g '' A)
  refine ⟨θ ∘ g, hθ.comp g.contDiff, fun x ↦ hθ01 _, ?_, ?_, fun j hj x ↦ ?_⟩
  · exact (g.continuous.tendsto_nhdsSet (mapsTo_image g A)).eventually
      (Filter.mem_of_superset (thickening_mem_nhdsSet _ one_pos) hθ1)
  · have hsupp : Function.support (θ ∘ g) ⊆
        cthickening (ε / (2 * √n + 2) * (2 * √n + 1)) A := fun x hx ↦ by
      obtain ⟨_, ⟨a, ha, rfl⟩, hxa⟩ := hθs _ hx
      exact mem_cthickening_of_dist_le x a _ A ha ((hdist x a).trans (by gcongr))
    refine (closure_minimal hsupp isClosed_cthickening).trans
      (cthickening_subset_thickening' hε ?_ A)
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    gcongr
    norm_num
  · calc ‖iteratedFDeriv ℝ j (θ ∘ g) x‖
        ≤ (ε⁻¹ * C) ^ j * |S j| :=
          (g.norm_iteratedFDeriv_comp_right_le θ x j).trans <| by
            gcongr
            exact (hθS j (g x)).trans (le_abs_self _)
      _ = ε⁻¹ ^ j * b j := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by
          gcongr
          exact Finset.single_le_sum (f := b) (fun k _ ↦ by positivity)
            (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

end TauCeti

/-- **Uniform cutoffs.** Let `K` be a bounded set in a finite-dimensional real normed space, let
`δ > 0` and `N : ℕ`. There is a constant `D` such that every subset `A` of `K` has a nonnegative
smooth compactly supported cutoff `χ` which is at least `1` on `A`, has topological support in the
open `δ`-neighbourhood of `A`, and has all its derivatives of order at most `N` bounded by `D`. -/
theorem Bornology.IsBounded.exists_forall_contDiff_cutoff_thickening {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E}
    (hK : Bornology.IsBounded K) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ A ⊆ K, ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x) ∧ (∀ x ∈ A, 1 ≤ χ x) ∧ tsupport χ ⊆ thickening δ A ∧
      ∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ D := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨D, hD0, hD⟩ := TauCeti.exists_forall_contDiff_cutoff_scale E N
  refine ⟨∑ k ∈ Finset.range (N + 1), δ⁻¹ ^ k * D, Finset.sum_nonneg fun k _ ↦ by positivity,
    fun A hAK ↦ ?_⟩
  obtain ⟨χ, hχ, hχ01, hχA, hχs, hχD⟩ := hD A δ hδ
  refine ⟨χ, hχ, ?_, fun x ↦ (hχ01 x).1, fun x hx ↦ (hχA.self_of_nhdsSet x hx).ge, hχs,
    fun j hj x ↦ (hχD j hj x).trans ?_⟩
  · exact isCompact_of_isClosed_isBounded (isClosed_tsupport χ)
      ((hK.subset hAK).thickening.subset hχs)
  · exact Finset.single_le_sum (f := fun k ↦ δ⁻¹ ^ k * D) (fun k _ ↦ by positivity)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
