/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Geometry.Convex.LatticeIndex
import TauCeti.Algebra.Module.Lattice
import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.MeasureTheory.Measure.Lebesgue.SimplexVolume.ConvexHull

/-!
# The index of a lattice simplex is its normalized volume

Let `L` be a lattice in a real vector space `E` of dimension `d`, and let `s` be a simplex with
`d + 1` vertices whose differences lie in `L`, for instance a simplex with vertices in `L`. The
index of `s` is the absolute value of the determinant, in a basis of `L`, of the edge vectors of `s`
at one of its vertices. It is also the normalized volume of `s`: `d!` times its volume, for the
measure that gives a fundamental domain of `L` volume `1`. The literature on lattice polytopes uses
the two descriptions for the index interchangeably. The determinant makes the index of an explicit
simplex computable, and the volume makes it additive over triangulations.

## Main statements

* `Module.Basis.latticeIndex_insert_image_span_eq_abs_det`: for the lattice spanned by a real basis,
  the index is the absolute value of a determinant in that basis.
* `Module.Basis.latticeIndex_insert_image_eq_natAbs_det`: for a full lattice, the index is the
  absolute value of a determinant in an integral basis of the lattice.
* `Submodule.latticeIndex_mul_covolume`: the index times the covolume of `L` is `d!` times the
  measure of the simplex, for every additive Haar measure.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3.
-/

public section

open Module Set
open scoped Nat

namespace Module.Basis

open Submodule

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq E] [AddCommGroup E] [Module ℝ E]

/-- **The index as a determinant.** For the lattice spanned by a basis `b` of a real vector space,
the index of the simplex with vertices `p` and `v i` is the absolute value of the determinant, in
the basis `b`, of the edge vectors `v i - p`. These have to be lattice vectors, but the vertices
need not be lattice points. -/
theorem latticeIndex_insert_image_span_eq_abs_det (b : Basis ι ℝ E) {p : E} {v : ι → E}
    (hv : ∀ i, v i - p ∈ span ℤ (range b)) (hind : LinearIndependent ℝ fun i ↦ v i - p) :
    ((span ℤ (range b)).latticeIndex (insert p (Finset.univ.image v)) : ℝ) =
      |b.det fun i ↦ v i - p| := by
  have := b.finiteDimensional_of_finite
  have htop := hind.span_eq_top_of_card_eq_finrank' (finrank_eq_card_basis b).symm
  let c := Basis.mk hind htop.ge
  have hc : ⇑c = fun i ↦ v i - p := Basis.coe_mk _ _
  have hdir : (span ℤ (range b)).directionLattice (insert p (Finset.univ.image v)) =
      (span ℤ (range b)).toAddSubgroup := by
    have hspan : vectorSpan ℝ (↑(insert p (Finset.univ.image v)) : Set E) = ⊤ := by
      refine eq_top_iff.2 (htop.ge.trans (span_le.2 ?_))
      rintro _ ⟨i, rfl⟩
      exact vsub_mem_vectorSpan ℝ (by simp) (by simp)
    rw [directionLattice_def, hspan, top_toAddSubgroup, inf_top_eq]
  have h := b.relIndex_span_int_range_eq_abs_det c (by
    rw [hc, span_le]
    rintro _ ⟨i, rfl⟩
    exact hv i)
  rwa [hc, ← edgeLattice_insert_image _ hv, ← hdir, ← latticeIndex_def] at h

/-- **The index as an integral determinant.** For a full lattice `L`, the index of the simplex with
vertices `p` and `v i` is the absolute value of the determinant of the edge vectors `v i - p` in an
integral basis of `L`. -/
theorem latticeIndex_insert_image_eq_natAbs_det {L : Submodule ℤ E} [L.IsFullLattice ℝ]
    (b : Basis ι ℤ L) {p : E} {v : ι → E} (hv : ∀ i, v i - p ∈ L)
    (hind : LinearIndependent ℝ fun i ↦ v i - p) :
    L.latticeIndex (insert p (Finset.univ.image v)) =
      (b.det fun i ↦ (⟨v i - p, hv i⟩ : L)).natAbs := by
  set c := b.extendOfIsFullLattice ℝ
  have hspan : span ℤ (range c) = L := b.span_range_extendOfIsFullLattice
  have h := c.latticeIndex_insert_image_span_eq_abs_det (by simpa only [hspan] using hv) hind
  rw [hspan] at h
  have hdet : c.det (fun i ↦ v i - p) = b.det fun i ↦ (⟨v i - p, hv i⟩ : L) := by
    rw [c.det_apply, b.det_apply, Int.cast_det]
    congr 1
    ext i j
    rw [Matrix.map_apply, Basis.toMatrix_apply, Basis.toMatrix_apply]
    exact b.extendOfIsFullLattice_repr_coe ℝ ⟨v j - p, hv j⟩ i
  rw [hdet, ← Int.cast_abs, ← Nat.cast_natAbs] at h
  exact_mod_cast h

end Module.Basis

namespace Submodule

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The index is the normalized volume.** Let `L` be a lattice in a real space of dimension `d`,
and `s` a simplex with `d + 1` vertices whose differences lie in `L`, such as a translate of a
simplex with vertices in `L`. The index of `s` times the covolume of `L` is `d!` times the measure
of the convex hull of `s`. -/
theorem latticeIndex_mul_covolume (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    [FiniteDimensional ℝ E] {s : Finset E} (hsL : ∀ x ∈ s, ∀ y ∈ s, x - y ∈ L)
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hcard : s.card = finrank ℝ E + 1) (μ : Measure E)
    [μ.IsAddHaarMeasure] :
    L.latticeIndex s * ZLattice.covolume L μ =
      (finrank ℝ E)! * μ.real (convexHull ℝ (s : Set E)) := by
  classical
  obtain ⟨p, hp⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
  -- Index a basis of the lattice by the vertices other than `p`.
  have hι : Fintype.card (s.erase p) = finrank ℝ E := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hp, hcard, Nat.add_sub_cancel]
  let b := (finBasisOfFinrankEq ℤ L ((ZLattice.rank ℝ L).trans hι.symm)).reindex
    (Fintype.equivFin _).symm
  set c := b.ofZLatticeBasis ℝ L
  have hc : span ℤ (range c) = L := b.ofZLatticeBasis_span ℝ
  let v : s.erase p → E := (↑)
  have hsv : insert p (Finset.univ.image v) = s := by
    simp [v, Finset.insert_erase hp]
  have hind : LinearIndependent ℝ fun i ↦ v i - p := by
    have h := (affineIndepOn_iff_linearIndepOn_vsub (k := ℝ) (p := id) (Finset.mem_coe.2 hp)).1 hs
    rwa [← Finset.coe_erase] at h
  have hindex := c.latticeIndex_insert_image_span_eq_abs_det (p := p) (v := v) (fun i ↦ by
    rw [hc]
    exact hsL i (Finset.mem_of_mem_erase i.property) p hp) hind
  have hvol := congrArg ENNReal.toReal (μ.addHaar_convexHull_insert_range c p v)
  have hcovol : ZLattice.covolume L μ = μ.real (parallelepiped ℝ c) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain b μ),
      measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped c μ)]
  have hcoe : (s : Set E) = insert p (range v) :=
    (congrArg _ hsv).symm.trans (by simp)
  rw [hc, hsv] at hindex
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_natCast, ← measureReal_def] at hvol
  rw [hcoe, hvol, ← hindex, ← hcovol, hι]
  field_simp

end Submodule
