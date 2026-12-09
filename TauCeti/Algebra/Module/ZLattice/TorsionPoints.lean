/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import TauCeti.Algebra.Module.Torsion.Int

/-!
# Density of torsion points modulo a full lattice

Let `L` be a full lattice in a finite-dimensional real normed space `V`. Any continuous function
into a `T1` space with zero vanishing on the torsion points modulo `L` (`Submodule.torsionPoints`),
i.e. the vectors with a positive natural multiple in `L`, is identically zero
(`Continuous.eq_zero_of_vanishes_on_torsionPoints`).

## Main results

* `Continuous.eq_zero_of_vanishes_on_lattices_of_small_mesh`: a continuous function vanishing on
  lattices of arbitrarily small mesh is zero.
* `Continuous.eq_zero_of_vanishes_on_torsionPoints`: a continuous function vanishing on all torsion
  points modulo a full lattice is zero.

## Provenance

Adapted from `New.ThetaTori.eq_zero_of_small_mesh` and `New.ThetaTori.eq_zero_of_torsionPoints`
(file `src/Lib/Shimura/GoodReduction/TorsionSizes.lean`) in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC). `Continuous.eq_zero_of_vanishes_on_torsionPoints` is stated for continuous
functions.
-/

public section

noncomputable section

open Filter Function Module Set

namespace Continuous

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
  {M : Type*} [TopologicalSpace M] [T1Space M] [Zero M]

/-- A continuous function on `V` that vanishes on lattices of arbitrarily small mesh is zero: if
for continuous `ℝ`-linear maps `d` arbitrarily close to `0` there is a left inverse `c` of `d`
such that `f` vanishes on `c ⁻¹' L`, then `f = 0`. -/
theorem eq_zero_of_vanishes_on_lattices_of_small_mesh {f : V → M} (hf : Continuous f)
    (h_small : ∃ᶠ d : V →L[ℝ] V in nhds 0, ∃ c : V →L[ℝ] V,
      (∀ y : V, c (d y) = y) ∧ ∀ y : V, c y ∈ L → f y = 0) :
    f = 0 := by
  let b := (Module.finBasis ℤ L).ofZLatticeBasis ℝ
  let K : Set V := Metric.closedBall 0 (∑ i, ‖b i‖)
  have hK : IsCompact K := isCompact_closedBall _ _
  have h_cover (x : V) : ∃ l ∈ L, x + l ∈ K := by
    refine ⟨-ZSpan.floor b x, ((Module.finBasis ℤ L).ofZLatticeBasis_span ℝ).le
      (-ZSpan.floor b x).property, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← sub_eq_add_neg]
    simpa only [ZSpan.fract_apply] using ZSpan.norm_fract_le b x
  funext z
  by_contra hz
  have h_open : IsOpen {p : (V →L[ℝ] V) × V | f (z - p.1 p.2) ≠ 0} := by
    have hcont : Continuous fun p : (V →L[ℝ] V) × V ↦ f (z - p.1 p.2) :=
      hf.comp (continuous_const.sub (isBoundedBilinearMap_apply.continuous))
    exact isOpen_compl_singleton.preimage hcont
  obtain ⟨U, W, hU, _, h0U, hKW, hUW⟩ :=
    generalized_tube_lemma (s := {(0 : V →L[ℝ] V)}) (t := K) isCompact_singleton hK h_open
      (by
        rintro ⟨d, u⟩ ⟨hd, _⟩
        simp only [Set.mem_singleton_iff] at hd
        subst hd
        simpa using hz)
  have h_ne : ∀ᶠ d : V →L[ℝ] V in nhds 0, ∀ u ∈ K, f (z - d u) ≠ 0 :=
    Filter.mem_of_superset (hU.mem_nhds (h0U rfl)) fun d hd u hu ↦
      hUW (Set.mk_mem_prod hd (hKW hu))
  refine h_small (h_ne.mono fun d hd ⟨c, hcd, h_zero⟩ ↦ ?_)
  obtain ⟨l, hl, hu⟩ := h_cover (c z)
  have hcz : c (z - d (c z + l)) ∈ L := by
    rw [map_sub, hcd, sub_add_cancel_left]
    exact neg_mem hl
  exact hd _ hu (h_zero _ hcz)

/-- A continuous function on `V` that vanishes at all torsion points of `V ⧸ L` is zero. -/
theorem eq_zero_of_vanishes_on_torsionPoints {f : V → M} (hf : Continuous f)
    (h_zero : ∀ x : L.torsionPoints, f x = 0) : f = 0 := by
  have h_mesh : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (1 : V →L[ℝ] V)) atTop (nhds 0) :=
    tendsto_inv_atTop_nhds_zero_nat.zero_smul_const 1
  have h_small : ∃ᶠ d : V →L[ℝ] V in nhds 0, ∃ c : V →L[ℝ] V,
      (∀ y : V, c (d y) = y) ∧ ∀ y : V, c y ∈ L → f y = 0 := by
    refine h_mesh.frequently ((eventually_ne_atTop 0).frequently.mono fun n hn ↦ ?_)
    refine ⟨n • (1 : V →L[ℝ] V), fun y ↦ ?_, fun y hy ↦
      h_zero ⟨y, Submodule.mem_torsionPoints_iff.mpr ⟨n, hn, hy⟩⟩⟩
    simp only [_root_.smul_apply, one_apply_eq_self, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hn), one_smul]
  exact hf.eq_zero_of_vanishes_on_lattices_of_small_mesh (L := L) h_small

end Continuous

end
