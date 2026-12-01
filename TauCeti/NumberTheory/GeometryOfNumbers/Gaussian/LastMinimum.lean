/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Algebra.Module.ZLattice.CoveringMinima
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.NumberTheory.GeometryOfNumbers.Gaussian.Deviation
import TauCeti.NumberTheory.GeometryOfNumbers.Gaussian.Mass

/-!
# Transference for the last Euclidean successive minimum

In dimension at least three, the last minimum of a full lattice times the first minimum
of its dual is at most the dimension. The endpoint bound follows from a covering argument:
use Gaussian tails at radius `√(dim / 2)` on both lattices, and test coverage along a normal
to the span of the short primal vectors.

The reciprocal-coset Gaussian comparison follows Oded Regev, *Transference Theorems*,
Lecture 11, proof of Theorem 4, with scale `2` and a smaller radius in dimension at least three.
-/

open Module Real Submodule MeasureTheory
open scoped Pointwise RealInnerProductSpace

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Gaussian tail at radius `√(dim / 2)` costs at most `8 / 27` of the centered mass. -/
private theorem tsum_gaussian_outside_sqrt_half_finrank_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (hn : 3 ≤ finrank ℝ E) (u : E) :
    (∑' x : {x : L // √((finrank ℝ E : ℝ) / 2) ≤ ‖u + (x : E)‖},
      exp (-π * ‖u + (x.val : E)‖ ^ 2)) ≤ (8 / 27) * gaussianSum L 1 0 := by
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
  have htail := tsum_gaussian_outside_le L (σ := 2) one_le_two
    (sqrt_nonneg ((finrank ℝ E : ℝ) / 2)) u
  have hscale : -(π - π / (2 : ℝ) ^ 2) * ((finrank ℝ E : ℝ) / 2) =
      (finrank ℝ E : ℝ) * (-3 * π / 8) := by ring
  rw [sq_sqrt (by positivity), hscale, ← mul_assoc, mul_comm (exp _) (2 ^ _),
    exp_natCast_mul, ← mul_pow] at htail
  exact htail.trans (mul_le_mul_of_nonneg_right hpow (gaussianSum_nonneg L 1 0))

/-- If all nonzero reciprocal vectors lie outside the open half-dimension ball,
every translate of the primal lattice meets that ball. -/
private theorem exists_norm_sub_lt_sqrt_half_finrank (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hn : 3 ≤ finrank ℝ E)
    (hshort : ∀ x ∈ dual L, x ≠ 0 → √((finrank ℝ E : ℝ) / 2) ≤ ‖x‖) (u : E) :
    ∃ x ∈ L, ‖u - x‖ < √((finrank ℝ E : ℝ) / 2) := by
  classical
  borelize E
  let r := √((finrank ℝ E : ℝ) / 2)
  let f (x : dual L) := exp (-(π * ‖(x : E)‖ ^ 2))
  let R := ∑' x : {x : dual L // x ≠ 0}, f x.val
  have hf : Summable f := by
    simpa [f] using (hasSum_gaussianSum (dual L) one_ne_zero 0).summable
  have hmass : gaussianSum (dual L) 1 0 = 1 + R := by
    let e := Equiv.subtypeEquivRight (fun x : dual L ↦
      Finset.mem_singleton.not : ∀ x : dual L, (x ∉ ({0} : Finset (dual L))) ↔ x ≠ 0)
    dsimp only [R]
    rw [← e.tsum_eq (fun x ↦ f x.val)]
    simpa [gaussianSum_def, f, e] using (hf.sum_add_tsum_subtype_compl {0}).symm
  have hR : R ≤ (8 / 27) * (1 + R) := by
    rw [← hmass]
    have hr : 0 < r := sqrt_pos.2 (by positivity)
    let e : {x : dual L // r ≤ ‖(0 : E) + (x : E)‖} ≃ {x : dual L // x ≠ 0} :=
      Equiv.subtypeEquivRight fun x ↦ by
        simp only [zero_add]
        refine ⟨?_, fun hx ↦ hshort x x.property (Subtype.coe_ne_coe.mpr hx)⟩
        rintro hx rfl
        exact hr.not_ge (by simpa using hx)
    have ht := tsum_gaussian_outside_sqrt_half_finrank_le (dual L) hn (0 : E)
    dsimp only [R]
    rw [← e.tsum_eq (fun x ↦ f x.val)]
    simpa [f, e, neg_mul] using ht
  have hvol : 0 < covolume (dual L) := covolume_pos (dual L)
  have hdev := abs_tsum_gaussian_dual_sub_covolume_le (dual L) u
  rw [dual_dual] at hdev
  have hdev' : |gaussianSum L 1 u - covolume (dual L)| ≤ covolume (dual L) * R := by
    simpa [gaussianSum_def, R, f] using hdev
  have hcenter := gaussianSum_zero_eq L (s := 1) zero_lt_one
  simp only [inv_one, one_pow, mul_one, ← covolume_dual, hmass] at hcenter
  by_contra! havoid
  have hevery (x : L) : r ≤ ‖u + (x : E)‖ := by
    simpa only [sub_neg_eq_add] using havoid (-(x : E)) (L.neg_mem x.property)
  have htail := tsum_gaussian_outside_sqrt_half_finrank_le L hn u
  have hu : gaussianSum L 1 u ≤ (8 / 27) * gaussianSum L 1 0 := by
    rw [gaussianSum_def, ← (Equiv.subtypeUnivEquiv hevery).tsum_eq]
    simpa [neg_mul] using htail
  rw [hcenter] at hu
  -- The centered dual mass bounds the nonzero mass by `8 / 19`, leaving a strict gap.
  have hlow := (abs_le.mp hdev').1
  nlinarith only [hlow, hu, mul_le_mul_of_nonneg_left hR hvol.le, hvol]

public section

/-- The last Euclidean successive minimum of a full lattice times the first Euclidean
successive minimum of its inner-product dual is at most the dimension, in dimension at
least three. -/
theorem successiveMin_last_mul_successiveMin_dual_zero_le_finrank (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hn : 3 ≤ finrank ℝ E) :
    successiveMin L (ConvexBody.closedUnitBall E) ⟨finrank ℝ E - 1, by omega⟩ *
      successiveMin (dual L) (ConvexBody.closedUnitBall E) ⟨0, by omega⟩ ≤ finrank ℝ E := by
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
  have hcover (u : E) : ∃ x ∈ L, ‖u - x‖ ≤ r / c := by
    obtain ⟨x, hx, hux⟩ := exists_norm_sub_lt_sqrt_half_finrank (c • L) hn hshort (c • u)
    obtain ⟨y, hy, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hx
    rw [← smul_sub, norm_smul, norm_of_nonneg hc.le] at hux
    exact ⟨y, hy, (le_div_iff₀ hc).2 (by linarith [hux.le])⟩
  have hmax := successiveMin_last_le_two_mul_of_cover (by omega) hcover
  have hbudget : 2 * (r / c) * d = (finrank ℝ E : ℝ) := by
    dsimp only [c]
    rw [div_div_eq_mul_div]
    have hrsq : r ^ 2 = (finrank ℝ E : ℝ) / 2 := sq_sqrt (by positivity)
    rw [mul_assoc, div_mul_cancel₀ _ hd.ne', ← sq, hrsq]
    ring
  exact (mul_le_mul_of_nonneg_right hmax hd.le).trans_eq hbudget

end

end ZLattice
