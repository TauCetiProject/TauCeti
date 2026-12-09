/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.NumberTheory.GeometryOfNumbers.PlanarTransference
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Algebra.Module.ZLattice.ShortVectorSpan
import TauCeti.NumberTheory.GeometryOfNumbers.Gaussian.Deviation
import TauCeti.NumberTheory.GeometryOfNumbers.Gaussian.Mass

/-!
# Transference for the last Euclidean successive minimum

In dimension at least three, the last minimum of a full lattice times the first minimum
of its dual is at most the dimension. Gaussian tails at radius `√(dim / 2)` on both
lattices give a covering bound of `dim / (2 * λ₁(Lᵛ))`. Testing coverage along a normal to the
span of the short primal vectors then gives the endpoint bound. In the plane the bound of
`PlanarTransference.lean` is stronger, so the endpoint bound holds in every dimension at least
two. Conversely, every point lies within `dim · λ_dim(L)` of `L`: round its coordinates in a
basis attaining the successive minima.

The reciprocal-coset Gaussian comparison follows Oded Regev, *Transference Theorems*,
Lecture 11, proof of Theorem 4, with scale `2` and a smaller radius in dimension at least three.
-/

open Module Real Submodule MeasureTheory
open scoped Pointwise RealInnerProductSpace

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Gaussian tail at radius `√(dim / 2)` costs at most `8 / 27` of the centered mass. -/
private theorem tsum_gaussian_outside_sqrt_half_finrank_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (hn : 3 ≤ finrank ℝ E) (u : E) :
    (∑' x : {x : L // √((finrank ℝ E : ℝ) / 2) ≤ ‖u + (x : E)‖},
      exp (-π * ‖u + (x.val : E)‖ ^ 2)) ≤ (8 / 27) * gaussianSum L 1 0 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have h_exp : (3 : ℝ) < exp (9 / 8) := by
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hbase : 2 * exp (-3 * π / 8) ≤ (2 / 3 : ℝ) := by
    have h := h_exp.trans (exp_lt_exp.mpr (by linarith [pi_gt_three] : 9 / 8 < 3 * π / 8))
    have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 3) h.le
    rw [neg_mul, neg_div, exp_neg]
    linarith
  have hpow : (2 * exp (-3 * π / 8)) ^ finrank ℝ E ≤ (8 / 27 : ℝ) := calc
    _ ≤ (2 / 3 : ℝ) ^ finrank ℝ E := pow_le_pow_left₀ (by positivity) hbase _
    _ ≤ (2 / 3 : ℝ) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    _ = _ := by norm_num
  refine (tsum_gaussian_outside_le L one_le_two (sqrt_nonneg _) u).trans ?_
  calc
    _ = (2 * exp (-3 * π / 8)) ^ finrank ℝ E * gaussianSum L 1 0 := by
      rw [sq_sqrt (by positivity), mul_pow, ← exp_natCast_mul]
      have hscale : -(π - π / (2 : ℝ) ^ 2) * ((finrank ℝ E : ℝ) / 2) =
          (finrank ℝ E : ℝ) * (-3 * π / 8) := by ring
      rw [hscale]
      ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (gaussianSum_nonneg L 1 0)

/-- If all nonzero reciprocal vectors lie outside the open half-dimension ball,
every translate of the primal lattice meets that ball. -/
private theorem exists_norm_sub_lt_sqrt_half_finrank (L : Submodule ℤ E)
    [DiscreteTopology L] (hn : 3 ≤ finrank ℝ E)
    (hshort : ∀ x ∈ dual L, x ≠ 0 → √((finrank ℝ E : ℝ) / 2) ≤ ‖x‖) (u : E) :
    ∃ x ∈ L, ‖u - x‖ < √((finrank ℝ E : ℝ) / 2) := by
  classical
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  borelize E
  let r := √((finrank ℝ E : ℝ) / 2)
  have hr : 0 < r := sqrt_pos.2 (by positivity)
  have : IsZLattice ℝ L := ⟨span_eq_top_of_forall_mem_dual_le_norm hr hshort⟩
  let f (x : dual L) := exp (-(π * ‖(x : E)‖ ^ 2))
  let R := ∑' x : {x : dual L // x ≠ 0}, f x.val
  have hmass : gaussianSum (dual L) 1 0 = 1 + R := by
    simpa only [R, f, one_pow, div_one, neg_mul] using
      gaussianSum_zero_eq_one_add_tsum_ne_zero (dual L) one_ne_zero
  have hR : R ≤ (8 / 27) * (1 + R) := by
    rw [← hmass]
    have hindex (x : dual L) : r ≤ ‖(0 : E) + (x : E)‖ ↔ x ≠ 0 := by
      simp only [zero_add]
      refine ⟨?_, fun hx ↦ hshort x x.property (Subtype.coe_ne_coe.mpr hx)⟩
      rintro hx rfl
      exact hr.not_ge (by simpa only [Submodule.coe_zero, norm_zero] using hx)
    calc
      R = ∑' x : {x : dual L // r ≤ ‖(0 : E) + (x : E)‖}, exp (-π * ‖0 + (x.val : E)‖ ^ 2) := by
        refine ((Equiv.subtypeEquivRight hindex).tsum_eq (fun x ↦ f x.val)).symm.trans ?_
        refine tsum_congr fun x ↦ ?_
        rw [Equiv.subtypeEquivRight_apply, Subtype.coe_mk]
        dsimp only [f]
        rw [zero_add, neg_mul]
      _ ≤ _ := tsum_gaussian_outside_sqrt_half_finrank_le (dual L) hn (0 : E)
  have hvol : 0 < covolume (dual L) := covolume_pos (dual L)
  have hdev := abs_tsum_gaussian_dual_sub_covolume_le (dual L) u
  rw [dual_dual] at hdev
  have hdev' : |gaussianSum L 1 u - covolume (dual L)| ≤ covolume (dual L) * R := by
    rw [gaussianSum_def]
    simpa only [one_pow, div_one, neg_mul, R, f] using hdev
  have hcenter := gaussianSum_zero_eq L (s := 1) zero_lt_one
  simp only [inv_one, one_pow, mul_one, ← covolume_dual, hmass] at hcenter
  by_contra! havoid
  have hevery (x : L) : r ≤ ‖u + (x : E)‖ := by
    simpa only [sub_neg_eq_add] using havoid (-(x : E)) (L.neg_mem x.property)
  have hu : gaussianSum L 1 u ≤ (8 / 27) * gaussianSum L 1 0 := by
    rw [gaussianSum_def, ← (Equiv.subtypeUnivEquiv hevery).tsum_eq]
    simpa only [Equiv.subtypeUnivEquiv_apply, one_pow, div_one] using
      tsum_gaussian_outside_sqrt_half_finrank_le L hn u
  rw [hcenter] at hu
  -- The centered dual mass bounds the nonzero mass by `8 / 19`, leaving a strict gap.
  have hlow := (abs_le.mp hdev').1
  nlinarith only [hlow, hu, mul_le_mul_of_nonneg_left hR hvol.le, hvol]

public section

variable [FiniteDimensional ℝ E]

/-- In dimension at least three, every point lies within `dim / (2 * λ₁(Lᵛ))` of a
vector of the full lattice `L`, where `λ₁(Lᵛ)` is the first Euclidean minimum of its dual. -/
theorem _root_.Submodule.exists_mem_norm_sub_le_finrank_div_two_mul_successiveMin_dual
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hn : 3 ≤ finrank ℝ E) (u : E) :
    ∃ x ∈ L, ‖u - x‖ ≤ (finrank ℝ E : ℝ) /
      (2 * successiveMin (dual L) (ConvexBody.closedUnitBall E) ⟨0, by omega⟩) := by
  let K := ConvexBody.closedUnitBall E
  let d := successiveMin (dual L) K ⟨0, by omega⟩
  let r := √((finrank ℝ E : ℝ) / 2)
  have hr : 0 < r := sqrt_pos.2 (by positivity : 0 < (finrank ℝ E : ℝ) / 2)
  have hd : 0 < d := successiveMin_pos (dual L)
    (ConvexBody.zero_mem_interior_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall) _
  let c := d / r
  have hc : 0 < c := div_pos hd hr
  let : NeZero c := ⟨hc.ne'⟩
  have hshort (x : E) (hx : x ∈ dual (c • L)) (hx0 : x ≠ 0) : r ≤ ‖x‖ := by
    rw [dual_smul L hc.ne'] at hx
    obtain ⟨y, hy, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hx
    have hy0 : y ≠ 0 := fun hy0 ↦ hx0 (by rw [hy0, smul_zero])
    have hdy : d ≤ ‖y‖ := firstMinimum_le_norm (dual L) (by omega) hy hy0
    rw [norm_smul, norm_of_nonneg (inv_nonneg.mpr hc.le)]
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    have hrc : r * c = d := by dsimp only [c]; field_simp
    rwa [hrc]
  obtain ⟨x, hx, hux⟩ := exists_norm_sub_lt_sqrt_half_finrank (c • L) hn hshort (c • u)
  obtain ⟨y, hy, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [← smul_sub, norm_smul, norm_of_nonneg hc.le] at hux
  refine ⟨y, hy, ?_⟩
  calc
    ‖u - y‖ ≤ r / c := (le_div_iff₀ hc).2 (by linarith [hux.le])
    _ = (finrank ℝ E : ℝ) / (2 * d) := by
      have hrsq : r ^ 2 = (finrank ℝ E : ℝ) / 2 := sq_sqrt (by positivity)
      dsimp only [c]
      field_simp [hd.ne', hr.ne']
      nlinarith only [hrsq]

/-- Every point lies within `dim` times the last Euclidean successive minimum of a full lattice
`L` of some vector of `L`. -/
theorem _root_.Submodule.exists_mem_norm_sub_le_finrank_mul_successiveMin_last
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (hn : 0 < finrank ℝ E) (u : E) :
    ∃ x ∈ L, ‖u - x‖ ≤ finrank ℝ E *
      successiveMin L (ConvexBody.closedUnitBall E) ⟨finrank ℝ E - 1, by omega⟩ := by
  have hK : 0 ∈ interior (ConvexBody.closedUnitBall E : Set E) :=
    ConvexBody.zero_mem_interior_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall
  obtain ⟨b, hbL, hbg, -, -⟩ := exists_basis_gauge_eq_successiveMin L hK
  -- Subtracting the integer part of `u` in a basis attaining the minima leaves its fractional
  -- part, of length at most the sum of the basis lengths.
  refine ⟨ZSpan.floor b u, span_le.2 (Set.range_subset_iff.2 hbL) (ZSpan.floor b u).property, ?_⟩
  rw [← ZSpan.fract_apply]
  refine (ZSpan.norm_fract_le b u).trans ?_
  calc ∑ i, ‖b i‖
    _ ≤ ∑ _i : Fin (finrank ℝ E),
        successiveMin L (ConvexBody.closedUnitBall E) ⟨finrank ℝ E - 1, by omega⟩ :=
      Finset.sum_le_sum fun i _ ↦ by
        have h := hbg i
        rw [ConvexBody.coe_closedUnitBall, gauge_closedBall zero_le_one, div_one] at h
        exact h ▸ monotone_successiveMin L hK (Fin.le_def.mpr (by simp only; omega))
    _ = _ := by simp

/-- The last Euclidean successive minimum of a full lattice times the first Euclidean
successive minimum of its inner-product dual is at most the dimension, in dimension at
least two. -/
theorem successiveMin_last_mul_successiveMin_dual_zero_le_finrank (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hn : 2 ≤ finrank ℝ E) :
    successiveMin L (ConvexBody.closedUnitBall E) ⟨finrank ℝ E - 1, by omega⟩ *
      successiveMin (dual L) (ConvexBody.closedUnitBall E) ⟨0, by omega⟩ ≤ finrank ℝ E := by
  rcases hn.eq_or_lt with h2 | hn
  · -- In the plane the product is at most `2 / √3`.
    have hrev : (⟨finrank ℝ E - 1, by omega⟩ : Fin (finrank ℝ E)).rev = ⟨0, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    have h := successiveMin_mul_successiveMin_dual_rev_le_of_finrank_eq_two L h2.symm
      ⟨finrank ℝ E - 1, by omega⟩
    rw [hrev] at h
    refine h.trans ?_
    rw [← h2, Nat.cast_ofNat]
    exact div_le_self zero_le_two (one_le_sqrt.mpr (by norm_num))
  let d := successiveMin (dual L) (ConvexBody.closedUnitBall E) ⟨0, by omega⟩
  have hd : 0 < d := successiveMin_pos (dual L)
    (ConvexBody.zero_mem_interior_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall) _
  have hmax := successiveMin_last_le_two_mul_of_cover (by omega)
    (L.exists_mem_norm_sub_le_finrank_div_two_mul_successiveMin_dual hn)
  calc
    _ ≤ 2 * ((finrank ℝ E : ℝ) / (2 * d)) * d := mul_le_mul_of_nonneg_right hmax hd.le
    _ = _ := by field_simp [hd.ne']

end

end ZLattice
