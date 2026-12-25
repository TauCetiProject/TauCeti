/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Dual
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Algebra.Module.ZLattice.Primitive
import TauCeti.MeasureTheory.Measure.Haar.Cube
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# A short dual vector when a subgroup has no short vector

Let `L` be an additive subgroup of a real inner product space `E` of dimension `n ≥ 1`, and
`h > 0`. If every nonzero vector of `L` has norm at least `2 n / h`, then the dual of `L` has a
nonzero vector of norm at most `h`. If `L` also spans `E`, it is a lattice, and some dual vector of
norm at most `h` is primitive, so it pairs to one with a vector of `L`. This is the lattice case of
transference by induction on dimension.

The proof uses Minkowski's first theorem twice, for `L` and for its dual. A ball of radius one
contains a cube of side `2 / √n`, so its volume `V` is at least `(2 / √n) ^ n`. For `L`, whose first
minimum is at least `2 n / h`, the theorem bounds the covolume from below by `(n / h) ^ n * V`. The
covolume of the dual is the inverse of the covolume of `L`, and `n ^ n * V ^ 2 ≥ 4 ^ n`, so the
theorem for the dual gives a nonzero dual vector of norm at most `h`. Dividing by the largest
possible natural number makes it primitive without increasing its norm.

## Main results

* `ZLattice.exists_ne_zero_mem_dual_norm_le_of_forall_le_norm`: a nonzero dual vector of norm at
  most `h`.
* `ZLattice.exists_mem_dual_norm_le_inner_eq_one_of_forall_le_norm`: a dual vector of norm at most
  `h` pairing to one with a vector of `L`.
-/

public section

open MeasureTheory Metric Module Submodule
open scoped RealInnerProductSpace

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {L : Submodule ℤ E} {h : ℝ}

/-- A subgroup whose nonzero vectors have norm at least `2 n / h` for some `h > 0` is discrete. -/
private theorem discreteTopology_of_forall_le_norm (hh : 0 < h)
    (hL : ∀ v ∈ L, v ≠ 0 → 2 * finrank ℝ E ≤ h * ‖v‖) : DiscreteTopology L := by
  have hn : 0 < finrank ℝ E := finrank_pos
  refine DiscreteTopology.of_forall_le_norm (r := 2 * finrank ℝ E / h) (by positivity)
    fun v hv ↦ ?_
  rw [div_le_iff₀' hh]
  exact hL v v.property (by simpa using hv)

/-- If every nonzero vector of a subgroup `L` of a real inner product space of dimension `n ≥ 1`
has norm at least `2 n / h`, then the dual of `L` has a nonzero vector of norm at most `h`. When
`L` does not span, such a vector is orthogonal to `L`. -/
theorem exists_ne_zero_mem_dual_norm_le_of_forall_le_norm (hh : 0 < h)
    (hL : ∀ v ∈ L, v ≠ 0 → 2 * finrank ℝ E ≤ h * ‖v‖) :
    ∃ y ∈ dual L, y ≠ 0 ∧ ‖y‖ ≤ h := by
  by_cases hspan : span ℝ (L : Set E) = ⊤
  swap
  · -- A vector of norm `h` orthogonal to `L` lies in the dual.
    have : Nontrivial (span ℝ (L : Set E))ᗮ :=
      Submodule.nontrivial_iff_ne_bot.mpr (orthogonal_eq_bot_iff.not.mpr hspan)
    obtain ⟨u, hu⟩ := exists_norm_eq (span ℝ (L : Set E))ᗮ hh.le
    exact ⟨u, mem_dual_of_mem_orthogonal_span u.property,
      norm_pos_iff.mp (by rwa [norm_coe, hu]), by rw [norm_coe, hu]⟩
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set n := finrank ℝ E
  have hn : (0 : ℝ) < n := by exact_mod_cast finrank_pos (R := ℝ) (M := E)
  have := discreteTopology_of_forall_le_norm hh hL
  have : IsZLattice ℝ L := ⟨hspan⟩
  set V := volume.real (closedBall (0 : E) 1)
  -- The first minimum of `L` is at least `2 n / h`, which bounds the covolume from below.
  have hmin : 2 * n / h ≤ successiveMin L (ConvexBody.closedUnitBall E) ⟨0, finrank_pos⟩ :=
    le_firstMinimum_of_forall_le_norm L finrank_pos fun v hv hv0 ↦
      (div_le_iff₀' hh).mpr (hL v hv hv0)
  have hcov : (2 * n / h) ^ n * V ≤ 2 ^ n * covolume L := by
    have hmink := successiveMin_pow_mul_measureReal_le_two_pow_mul_covolume L volume
      (K := ConvexBody.closedUnitBall E) (fun x hx ↦ by
        simpa only [← SetLike.mem_coe, ConvexBody.coe_closedUnitBall, mem_closedBall_zero_iff,
          norm_neg] using hx) finrank_pos
    rw [ConvexBody.coe_closedUnitBall] at hmink
    refine le_trans ?_ hmink
    gcongr
  have hV : (2 * 1 / √n) ^ n ≤ V :=
    (ENNReal.ofReal_le_iff_le_toReal measure_closedBall_lt_top.ne).mp
      (TauCeti.ofReal_two_mul_div_sqrt_finrank_pow_le_volume_closedBall 0 zero_le_one)
  -- So the dual has covolume small enough for Minkowski's theorem at radius `h`.
  have hdual : 2 ^ n * covolume (dual L) ≤ h ^ n * V := by
    rw [covolume_dual, ← div_eq_mul_inv, div_le_iff₀ (covolume_pos L volume)]
    have key : (2 : ℝ) ^ n * 2 ^ n ≤ 2 ^ n * (h ^ n * V * covolume L) :=
      calc (2 : ℝ) ^ n * 2 ^ n ≤ (2 * n) ^ n * ((2 * 1 / √n) ^ n * (2 * 1 / √n) ^ n) := by
            rw [← mul_pow, ← mul_pow, ← mul_pow]
            refine pow_le_pow_left₀ (by norm_num) ?_ n
            rw [div_mul_div_comm, Real.mul_self_sqrt hn.le]
            field_simp
            norm_num
        _ ≤ (2 * n) ^ n * (V * V) := by gcongr
        _ = h ^ n * V * ((2 * n / h) ^ n * V) := by
            rw [div_pow]
            field_simp
        _ ≤ h ^ n * V * (2 ^ n * covolume L) := by gcongr
        _ = 2 ^ n * (h ^ n * V * covolume L) := by ring
    exact le_of_mul_le_mul_left key (by positivity)
  exact exists_ne_zero_mem_norm_le (dual L) volume finrank_pos hh.le hdual

/-- If a subgroup `L` spans a real inner product space of dimension `n ≥ 1` and every nonzero
vector of `L` has norm at least `2 n / h`, then some vector of norm at most `h` in the dual of `L`
pairs to one with a vector of `L`. The hypotheses force `h > 0`. -/
theorem exists_mem_dual_norm_le_inner_eq_one_of_forall_le_norm
    (hspan : span ℝ (L : Set E) = ⊤) (hL : ∀ v ∈ L, v ≠ 0 → 2 * finrank ℝ E ≤ h * ‖v‖) :
    ∃ w ∈ dual L, ‖w‖ ≤ h ∧ ∃ z ∈ L, ⟪w, z⟫ = 1 := by
  -- A spanning subgroup of a nonzero space has a nonzero vector, which forces `h > 0`.
  have hh : 0 < h := by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun (hbot : L = ⊥) ↦ by
      rw [hbot, Submodule.bot_coe, span_zero_singleton] at hspan
      exact bot_ne_top hspan
    have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos (R := ℝ) (M := E)
    by_contra! hh
    nlinarith [hL v hv hv0, mul_nonpos_of_nonpos_of_nonneg hh (norm_nonneg v)]
  obtain ⟨y, hy, hy0, hyh⟩ := exists_ne_zero_mem_dual_norm_le_of_forall_le_norm hh hL
  have := discreteTopology_of_forall_le_norm hh hL
  have : IsZLattice ℝ L := ⟨hspan⟩
  obtain ⟨d, w, hd, hw, hyw⟩ :=
    TauCeti.exists_eq_nsmul_isPrimitive (v := (⟨y, hy⟩ : dual L)) (by simpa using hy0)
  obtain ⟨z, hz, hwz⟩ := (isPrimitive_iff_exists_mem_inner_eq_one w).mp hw
  refine ⟨w, w.property, ?_, z, hz, hwz⟩
  have hyw' : y = d • (w : E) := congrArg Subtype.val hyw
  rw [hyw', RCLike.norm_nsmul ℝ, nsmul_eq_mul] at hyh
  exact (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hd)).trans hyh

end ZLattice
