/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Dual
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Algebra.Module.ZLattice.Primitive
import TauCeti.MeasureTheory.Group.GeometryOfNumbers
import TauCeti.MeasureTheory.Measure.Haar.Cube
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# A short dual vector when a subgroup has no short vector

Let `L` be an additive subgroup of a real inner product space `E` of dimension `n ≥ 1`, and
`h > 0`. If every nonzero vector of `L` has norm at least `2 n / h`, then the dual of `L` has a
nonzero vector of norm at most `h`. If `L` also spans `E`, it is a lattice, and some dual vector of
norm at most `h` is primitive, so it pairs to one with a vector of `L`. This is the lattice case of
transference by induction on dimension.

The balls of radius `n / h` about the points of `L` are disjoint, so by Blichfeldt's principle the
covolume of `L` is at least the volume of such a ball. Since a ball of radius `r` contains a cube
of side `2 r / √n`, this volume is at least `(2 √n / h) ^ n`. The covolume of the dual is the
inverse of the covolume of `L`, so the closed ball of radius `h`, of volume at least
`(2 h / √n) ^ n`, has at least `2 ^ n` times the covolume of the dual. Minkowski's theorem then
gives a nonzero dual vector in this ball, and dividing by the largest possible natural number
makes it primitive without increasing its norm.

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
    obtain ⟨u, hu, hu0⟩ :=
      (Submodule.ne_bot_iff _).mp ((orthogonal_eq_bot_iff (K := span ℝ (L : Set E))).not.mpr hspan)
    have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    refine ⟨(h / ‖u‖) • u, mem_dual_of_mem_orthogonal_span (smul_mem _ _ hu),
      smul_ne_zero (div_pos hh hu').ne' hu0, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (div_pos hh hu').le, div_mul_cancel₀ _ hu'.ne']
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set n := finrank ℝ E
  have hn : (0 : ℝ) < n := by exact_mod_cast finrank_pos (R := ℝ) (M := E)
  have := discreteTopology_of_forall_le_norm hh hL
  have : IsZLattice ℝ L := ⟨hspan⟩
  set ρ := n / h
  have hρ : 0 < ρ := by positivity
  -- Disjoint balls of radius `ρ` about the points of `L` bound its covolume from below.
  have hA : (2 * ρ / √n) ^ n ≤ covolume L :=
    two_mul_div_sqrt_finrank_pow_le_covolume L hρ.le fun v hv hv0 ↦ by
      rw [← mul_div_assoc, div_le_iff₀' hh]
      exact hL v hv hv0
  have hcov := covolume_pos L volume
  -- The dual has covolume at most `(h / (2 √n)) ^ n`, so Minkowski's theorem applies to it.
  have hB : (2 * 1 / √n) ^ n ≤ volume.real (closedBall (0 : E) 1) :=
    (ENNReal.ofReal_le_iff_le_toReal measure_closedBall_lt_top.ne).mp
      (TauCeti.ofReal_two_mul_div_sqrt_finrank_pow_le_volume_closedBall 0 zero_le_one)
  refine exists_ne_zero_mem_norm_le (dual L) volume finrank_pos hh.le ?_
  have h4 : (2 * ρ / √n) ^ n * (h ^ n * (2 * 1 / √n) ^ n) = 4 ^ n := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    simp only [ρ]
    field_simp
    rw [Real.sq_sqrt hn.le]
    ring
  rw [covolume_dual, ← div_eq_mul_inv, div_le_iff₀ hcov]
  have h24 : (2 : ℝ) ^ n ≤ (2 * ρ / √n) ^ n * (h ^ n * (2 * 1 / √n) ^ n) :=
    h4 ▸ pow_le_pow_left₀ zero_le_two (by norm_num) n
  have hle : (2 * ρ / √n) ^ n * (h ^ n * (2 * 1 / √n) ^ n) ≤
      covolume L * (h ^ n * volume.real (closedBall (0 : E) 1)) := by
    gcongr
  linarith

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
