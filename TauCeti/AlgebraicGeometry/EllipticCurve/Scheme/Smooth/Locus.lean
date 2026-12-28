/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Smooth.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.TautologicalPoint

import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRing.Singular
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Chart.Affine
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Chart.Pderiv
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ZeroSection
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Fiber

/-!
# The smooth locus and flatness of the projective Weierstrass model

Let `W` be a Weierstrass curve over a commutative ring `R`, with no condition on its discriminant.
The structure morphism `projModel W ⟶ Spec R` is of finite presentation and flat, and it is smooth
at every point where one of the partial derivatives of the Weierstrass polynomial does not vanish.

At a point outside the affine chart `D₊(Z)` the coordinates `Z` and `X` vanish and the derivative
with respect to `Z` is `Y² = 1`, so the model is smooth there. A point of `D₊(Z)` where the model is
not smooth is a point of `Spec R[W]` where both partial derivatives of the affine Weierstrass
polynomial vanish, so it lies over a point of `Spec R` where the discriminant vanishes. Flatness
follows: `R[W]` is free over `R`, and the model is smooth outside `D₊(Z)`.

## Main results

* `WeierstrassCurve.locallyOfFinitePresentation_projModelOver` and
  `WeierstrassCurve.flat_projModelOver`: the structure morphism of the projective model is locally
  of finite presentation and flat, over every commutative ring.
* `WeierstrassCurve.chartι_mem_smoothLocus`: the model is smooth at a point of the chart `D₊(Xᵢ)`
  where one of the partial derivatives `∂W/∂Xⱼ` does not vanish.
* `WeierstrassCurve.mem_smoothLocus_of_notMem_range_tautologicalPoint`: the model is smooth outside
  the affine chart `D₊(Z)`.
* `WeierstrassCurve.exists_tautologicalPoint_eq_of_notMem_smoothLocus`: a point where the model is
  not smooth is a point of the affine chart where both partial derivatives vanish.
* `WeierstrassCurve.mem_smoothLocus_of_Δ_notMem` and
  `WeierstrassCurve.smooth_fiberToSpecResidueField_projModelOver`: the model is smooth at every
  point over a prime ideal not containing the discriminant, and so is its fibre there.

## References

* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, II.1.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, 9.4.4.
-/

public section

open CategoryTheory AlgebraicGeometry MvPolynomial

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

/-- The projective Weierstrass model is locally of finite presentation over the base. -/
instance locallyOfFinitePresentation_projModelOver :
    LocallyOfFinitePresentation W.projModelOver := by
  refine (W.projModelOver_iff_forall_chart (P := @LocallyOfFinitePresentation)).mpr fun i ↦ ?_
  rw [RingHom.finitePresentation_algebraMap]
  exact .quotient (Submodule.fg_span (Set.finite_range _))

/-- **The Jacobian criterion on a chart.** The projective model is smooth over the base at a point
of the chart `D₊(Xᵢ)` where one of the three partial derivatives `∂W/∂Xⱼ` does not vanish. -/
theorem chartι_mem_smoothLocus {i j : Fin 3}
    {p : Spec (.of (W.toProjective.ChartRing i))}
    (hp : Ideal.Quotient.mk (Ideal.span (Set.range (W.toProjective.chartRelation i)))
      (pderiv j W.toProjective.polynomial) ∉ p.asIdeal) :
    W.chartι i p ∈ W.projModelOver.smoothLocus := by
  obtain ⟨j, hji, hp⟩ : ∃ j ≠ i, Ideal.Quotient.mk (Ideal.span
      (Set.range (W.toProjective.chartRelation i))) (pderiv j W.toProjective.polynomial) ∉
        p.asIdeal := by
    by_contra! h
    exact hp (W.toProjective.mk_pderiv_mem_of_forall_ne h j)
  let d := Ideal.Quotient.mk (Ideal.span (Set.range (W.toProjective.chartRelation i)))
    (pderiv j W.toProjective.polynomial)
  -- the open subscheme `Spec (ChartRing i)[1/d]` of the chart is smooth over `Spec R`
  let g : Spec (.of (Localization.Away d)) ⟶ Spec (.of (W.toProjective.ChartRing i)) :=
    Spec.map (CommRingCat.ofHom (algebraMap _ _))
  have : Smooth ((g ≫ W.chartι i) ≫ W.projModelOver) := by
    have := W.toProjective.isStandardSmoothOfRelativeDimension_localizationAway_pderiv hji
    have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1 (R := R)
      (S := Localization.Away d)
    rw [Category.assoc, chartι_projModelOver, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq, HasRingHomProperty.Spec_iff (P := @Smooth),
      CommRingCat.hom_ofHom, RingHom.smooth_algebraMap]
    infer_instance
  obtain ⟨q, rfl⟩ : p ∈ Set.range g :=
    (PrimeSpectrum.localization_away_comap_range (Localization.Away d) d).ge hp
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.mem_preimage, Scheme.Hom.preimage_smoothLocus_eq,
    Scheme.Hom.smoothLocus_eq_top]
  exact TopologicalSpace.Opens.mem_top q

/-- **The projective model is smooth at infinity**: it is smooth over the base at every point
outside the affine chart `D₊(Z)`. -/
theorem mem_smoothLocus_of_notMem_range_tautologicalPoint {x : W.projModel}
    (hx : x ∉ Set.range W.tautologicalPoint) : x ∈ W.projModelOver.smoothLocus := by
  rw [← Scheme.Hom.coe_opensRange, opensRange_tautologicalPoint, ← opensRange_chartι] at hx
  obtain ⟨i, p, rfl⟩ := W.exists_mem_range_chartι_succ x
  fin_cases i
  · refine W.chartι_mem_smoothLocus (i := 1) (j := 2)
      (W.toProjective.mk_pderiv_two_notMem_of_chartPoint_two_mem p.isPrime.ne_top ?_)
    -- the index `1` of the chart is `Fin.succ 0`, by evaluation
    have h : W.chartι 1 p ∉ (W.chartι 2).opensRange := hx
    rw [opensRange_chartι, chartι_eq_projModelPoint, projModelPoint_mem_basicOpen_iff] at h
    exact not_not.mp h
  · exact (hx ⟨p, rfl⟩).elim

/-- **The points where the projective model is not smooth.** Such a point lies in the affine chart
`D₊(Z)`, and both partial derivatives of the affine Weierstrass polynomial vanish there. -/
theorem exists_tautologicalPoint_eq_of_notMem_smoothLocus {x : W.projModel}
    (hx : x ∉ W.projModelOver.smoothLocus) :
    ∃ P : Spec (.of W.toAffine.CoordinateRing), W.tautologicalPoint P = x ∧
      Affine.CoordinateRing.mk W.toAffine W.toAffine.polynomialX ∈ P.asIdeal ∧
      Affine.CoordinateRing.mk W.toAffine W.toAffine.polynomialY ∈ P.asIdeal := by
  obtain ⟨P, rfl⟩ := not_imp_comm.mp W.mem_smoothLocus_of_notMem_range_tautologicalPoint hx
  refine ⟨P, rfl, ?_⟩
  rw [tautologicalPoint_eq_SpecMap_chartι, Scheme.Hom.comp_apply] at hx
  have key (j : Fin 3) : W.toProjective.chartRingTwoEquivCoordinateRing
      (Ideal.Quotient.mk _ (pderiv j W.toProjective.polynomial)) ∈ P.asIdeal := by
    -- membership in the contraction of `P` to the chart ring is membership of the image in `P`
    by_contra h
    exact hx (W.chartι_mem_smoothLocus h)
  exact ⟨W.toProjective.chartRingTwoEquivCoordinateRing_mk_pderiv_zero ▸ key 0,
    W.toProjective.chartRingTwoEquivCoordinateRing_mk_pderiv_one ▸ key 1⟩

/-- **The projective model is smooth where the discriminant does not vanish**: it is smooth over the
base at every point over a prime ideal not containing the discriminant. -/
theorem mem_smoothLocus_of_Δ_notMem {x : W.projModel}
    (hx : W.Δ ∉ (W.projModelOver x).asIdeal) : x ∈ W.projModelOver.smoothLocus := by
  by_contra h
  obtain ⟨P, rfl, hX, hY⟩ := W.exists_tautologicalPoint_eq_of_notMem_smoothLocus h
  rw [asIdeal_projModelOver_tautologicalPoint] at hx
  exact hx (Affine.CoordinateRing.Δ_mem_under hX hY)

/-- The fibre of the projective model over a prime ideal not containing the discriminant is smooth
over the residue field. -/
theorem smooth_fiberToSpecResidueField_projModelOver {s : Spec (.of R)} (hs : W.Δ ∉ s.asIdeal) :
    Smooth (W.projModelOver.fiberToSpecResidueField s) :=
  W.projModelOver.smooth_fiberToSpecResidueField_of_preimage_subset_smoothLocus
    fun x (hx : W.projModelOver x = s) ↦ W.mem_smoothLocus_of_Δ_notMem (hx ▸ hs)

/-- **The projective Weierstrass model is flat over the base**, for every Weierstrass curve over
every commutative ring. -/
instance flat_projModelOver : Flat W.projModelOver := by
  refine .of_stalkMap _ fun x ↦ ?_
  -- `x` lies in an open subscheme which is flat over the base
  by_cases hx : x ∈ W.projModelOver.smoothLocus
  · let g := W.projModelOver.smoothLocus.ι
    exact g.flat_stalkMap_of_comp W.projModelOver ⟨x, hx⟩ (Flat.stalkMap g _)
      (Flat.stalkMap (g ≫ W.projModelOver) _)
  · obtain ⟨P, rfl, -⟩ := W.exists_tautologicalPoint_eq_of_notMem_smoothLocus hx
    have : Flat (W.tautologicalPoint ≫ W.projModelOver) := by
      rw [tautologicalPoint_projModelOver, Flat.SpecMap_iff, CommRingCat.hom_ofHom,
        RingHom.flat_algebraMap_iff]
      infer_instance
    exact W.tautologicalPoint.flat_stalkMap_of_comp W.projModelOver P (Flat.stalkMap _ P)
      (Flat.stalkMap (W.tautologicalPoint ≫ W.projModelOver) P)

end WeierstrassCurve
