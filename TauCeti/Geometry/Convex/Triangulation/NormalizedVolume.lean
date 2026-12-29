/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import TauCeti.Geometry.Convex.LatticeIndex
public import TauCeti.Geometry.Convex.Triangulation.Lattice
import TauCeti.Algebra.Module.Lattice
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Analysis.Convex.SimplicialComplex.Measure
import TauCeti.Geometry.Convex.NormalizedVolume

/-!
# The normalized volume of a triangulated lattice polytope

Let `K` be a lattice triangulation of a set `P` in a real space of dimension `d`. The indices of the
simplices of `K` with `d + 1` vertices add up to the normalized volume of `P`: `d!` times its
volume, for the measure that gives a fundamental domain of the lattice `L` volume `1`. So `K` has
at most as many of these simplices as the normalized volume, and it has exactly that many when all
of them have index `1`. In particular all unimodular triangulations of `P` have the same number of
simplices of dimension `d`.

The statements are multiplied by the covolume of `L`, and hold for every additive Haar measure.

## Main statements

* `Submodule.IsLatticeTriangulation.sum_latticeIndex_mul_covolume`: the sum of the indices.
* `Submodule.IsLatticeTriangulation.card_mul_covolume_le`: the bound for the number of simplices.
* `Submodule.IsLatticeTriangulation.card_mul_covolume_eq_iff`: equality holds exactly when the
  simplices with `d + 1` vertices have index `1`.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3.
-/

public section

open Geometry MeasureTheory Module
open scoped Nat

namespace Submodule.IsLatticeTriangulation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
  {K : SimplicialComplex ℝ E} {P : Set E}

/-- **The indices add up to the normalized volume.** Let `K` be a lattice triangulation of a set `P`
in a real space of dimension `d`. The sum of the indices of the simplices of `K` with `d + 1`
vertices, times the covolume of `L`, is `d!` times the measure of `P`. -/
theorem sum_latticeIndex_mul_covolume (hK : L.IsLatticeTriangulation K P) (μ : Measure E)
    [μ.IsAddHaarMeasure] :
    (∑ s ∈ hK.finite_faces.toFinset with s.card = finrank ℝ E + 1, L.latticeIndex s : ℕ) *
      ZLattice.covolume L μ = (finrank ℝ E)! * μ.real P := by
  obtain rfl := hK.space_eq
  have hfin (s : Finset E) : μ (convexHull ℝ (s : Set E)) ≠ ⊤ :=
    (s.finite_toSet.isCompact_convexHull ℝ).measure_ne_top
  rw [measureReal_def, SimplicialComplex.addHaar_space hK.finite_faces,
    ENNReal.toReal_sum fun s _ ↦ hfin s, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain ⟨hs, hcard⟩ := Finset.mem_filter.1 hs
  have hs := hK.finite_faces.mem_toFinset.1 hs
  have hsL (x : E) (hx : x ∈ s) : x ∈ L :=
    hK.vertices_subset (SimplicialComplex.mem_vertices_of_mem_faces hs hx)
  exact L.latticeIndex_mul_covolume (fun x hx y hy ↦ sub_mem (hsL x hx) (hsL y hy)) (K.indep hs)
    hcard μ

omit [MeasurableSpace E] [BorelSpace E] in
/-- A simplex of a lattice triangulation has nonzero index. -/
private theorem one_le_latticeIndex (hK : L.IsLatticeTriangulation K P) {s : Finset E}
    (hs : s ∈ K.faces) : 1 ≤ L.latticeIndex s := by
  have : L.IsLattice ℝ := by
    rw [← (Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ]
    infer_instance
  exact Nat.one_le_iff_ne_zero.2 <| L.latticeIndex_ne_zero s fun _ hx ↦
    hK.vertices_subset (SimplicialComplex.mem_vertices_of_mem_faces hs hx)

/-- **The number of simplices of a lattice triangulation.** Let `K` be a lattice triangulation of a
set `P` in a real space of dimension `d`. The number of simplices of `K` with `d + 1` vertices,
times the covolume of `L`, is at most `d!` times the measure of `P`. -/
theorem card_mul_covolume_le (hK : L.IsLatticeTriangulation K P) (μ : Measure E)
    [μ.IsAddHaarMeasure] :
    {s ∈ hK.finite_faces.toFinset | s.card = finrank ℝ E + 1}.card * ZLattice.covolume L μ ≤
      (finrank ℝ E)! * μ.real P := by
  rw [← hK.sum_latticeIndex_mul_covolume μ, Finset.card_eq_sum_ones]
  gcongr with s hs
  · exact (ZLattice.covolume_pos L μ).le
  · exact hK.one_le_latticeIndex (hK.finite_faces.mem_toFinset.1 (Finset.mem_filter.1 hs).1)

/-- **Unimodular triangulations and the normalized volume.** Let `K` be a lattice triangulation of a
set `P` in a real space of dimension `d`. The number of simplices of `K` with `d + 1` vertices,
times the covolume of `L`, is `d!` times the measure of `P` exactly when all these simplices have
index `1`. -/
theorem card_mul_covolume_eq_iff (hK : L.IsLatticeTriangulation K P) (μ : Measure E)
    [μ.IsAddHaarMeasure] :
    {s ∈ hK.finite_faces.toFinset | s.card = finrank ℝ E + 1}.card * ZLattice.covolume L μ =
      (finrank ℝ E)! * μ.real P ↔
    ∀ s ∈ K.faces, s.card = finrank ℝ E + 1 → L.latticeIndex s = 1 := by
  rw [← hK.sum_latticeIndex_mul_covolume μ, Finset.card_eq_sum_ones,
    mul_left_inj' (ZLattice.covolume_ne_zero L μ), Nat.cast_inj, Finset.sum_eq_sum_iff_of_le
      fun s hs ↦
        hK.one_le_latticeIndex (hK.finite_faces.mem_toFinset.1 (Finset.mem_filter.1 hs).1)]
  simp [eq_comm]

end Submodule.IsLatticeTriangulation
