/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Interpolation.Line
public import TauCeti.Analysis.Normed.Module.SteinhausSum.Basic
public import TauCeti.Algebra.Group.BackwardDiff

/-!
# Rademacher bounds for lattice hat extensions

Multilinear interpolation preserves the Rademacher bound of the lattice values in any
dimension. On the line, the frequency-weighted derivative of the hat extension has the
Rademacher bound of the weighted inward differences of the lattice symbol. Indeed,
each open cell has an endpoint farther from zero; its inward difference gives the
slope, up to sign, and its distance from zero dominates every frequency in the cell.

Thus the circle symbol's order-zero and order-one difference bounds control the two
families needed for its piecewise affine Euclidean extension, including the value at
zero. The interpolator is `SymmetricHyperbolic.LatticeGrid.interp`; its continuity,
nodal values, and hat-function representation are supplied by the existing interpolation
API. The Rademacher bounds here use independent unit-circle phases, as in `RadBound`.
Their preservation uses `radBound_of_closedAbsConvexHull_image`. The inward difference
is the existing backward difference `bwdDiff (Int.sign k) a k`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 5.7.11 and Theorem 5.7.9.
-/

public noncomputable section

open Set
open scoped ComplexOrder NNReal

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

end Rademacher

end TauCeti
