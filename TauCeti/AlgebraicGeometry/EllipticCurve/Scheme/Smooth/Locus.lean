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

import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRing.Regular
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Chart.Affine
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ZeroSection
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

namespace WeierstrassCurve.Projective

variable {R : Type u} [CommRing R] (W' : Projective R)

/-- On the chart `D₊(Y)`, the partial derivative `∂W/∂Z` does not vanish at a point where `Z`
vanishes: the equation gives `X³ = 0` there, and `∂W/∂Z` is `Y² = 1` up to a multiple of `X`. -/
theorem mk_pderiv_two_notMem_of_chartPoint_two_mem {P : Ideal (W'.ChartRing 1)} (hP : P ≠ ⊤)
    (hz : W'.chartPoint 1 2 ∈ P) :
    Ideal.Quotient.mk (Ideal.span (Set.range (W'.chartRelation 1))) (pderiv 2 W'.polynomial) ∉
      P := by
  let φ := algebraMap R (W'.ChartRing 1)
  let x := W'.chartPoint 1 0
  let z := W'.chartPoint 1 2
  have hy : W'.chartPoint 1 1 = 1 := W'.chartPoint_self 1
  have h := W'.equation_chartPoint 1
  rw [equation_iff, hy] at h
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at h
  have hx : x ^ 3 ∈ P := by
    have hx3 : x ^ 3 = (1 + φ W'.a₁ * x + φ W'.a₃ * z - φ W'.a₂ * x ^ 2 - φ W'.a₄ * x * z -
        φ W'.a₆ * z ^ 2) * z := by
      linear_combination -h
    exact hx3 ▸ P.mul_mem_left _ hz
  have hd : Ideal.Quotient.mk (Ideal.span (Set.range (W'.chartRelation 1)))
      (pderiv 2 W'.polynomial) = 1 + ((φ W'.a₁ - φ W'.a₂ * x) * x +
        (φ (2 * W'.a₃) - φ (2 * W'.a₄) * x - φ (3 * W'.a₆) * z) * z) := by
    have h2 := W'.polynomialZ_eq
    rw [polynomialZ] at h2
    -- the structure map of the chart ring is the quotient map applied to constants, by definition
    have hC (r : R) : Ideal.Quotient.mk (Ideal.span (Set.range (W'.chartRelation 1))) (C r) = φ r :=
      rfl
    rw [h2]
    simp only [map_add, map_sub, map_mul, map_pow, ← chartPoint_apply, hy, hC]
    ring
  rw [hd]
  -- modulo `P` this is `1 + u x` with `x ^ 3 = 0`, and `1 + (u x) ^ 3` is a multiple of `1 + u x`
  intro hmem
  let u := φ W'.a₁ - φ W'.a₂ * x
  let v := φ (2 * W'.a₃) - φ (2 * W'.a₄) * x - φ (3 * W'.a₆) * z
  refine hP (P.eq_top_iff_one.mpr ?_)
  rw [show (1 : W'.ChartRing 1) = (1 - u * x + (u * x) ^ 2) * (1 + (u * x + v * z)) -
    (1 - u * x + (u * x) ^ 2) * v * z - u ^ 3 * x ^ 3 by ring]
  exact sub_mem (sub_mem (P.mul_mem_left _ hmem) (P.mul_mem_left _ hz)) (P.mul_mem_left _ hx)

/-- **Euler's relation on a chart.** On the chart `D₊(Xᵢ)`, an ideal containing the partial
derivatives `∂W/∂Xⱼ` with `j ≠ i` contains `∂W/∂Xᵢ` as well. -/
theorem mk_pderiv_mem_of_forall_ne {i : Fin 3} {P : Ideal (W'.ChartRing i)}
    (h : ∀ j ≠ i, Ideal.Quotient.mk (Ideal.span (Set.range (W'.chartRelation i)))
      (pderiv j W'.polynomial) ∈ P) (j : Fin 3) :
    Ideal.Quotient.mk (Ideal.span (Set.range (W'.chartRelation i))) (pderiv j W'.polynomial) ∈
      P := by
  obtain rfl | hj := eq_or_ne j i
  swap
  · exact h j hj
  let π := Ideal.Quotient.mk (Ideal.span (Set.range (W'.chartRelation j)))
  have hW : π W'.polynomial = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, W'.chartRelation_zero j⟩)
  have hX : π (X j) = 1 := (W'.chartPoint_apply j j).symm.trans (W'.chartPoint_self j)
  have := congrArg π W'.isHomogeneous_polynomial.sum_X_mul_pderiv
  rw [map_sum, map_nsmul, hW, smul_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), map_mul,
    hX, one_mul, add_eq_zero_iff_eq_neg] at this
  rw [this]
  exact neg_mem (sum_mem fun k hk ↦ map_mul π _ _ ▸
    P.mul_mem_left _ (h k (Finset.ne_of_mem_erase hk)))

end WeierstrassCurve.Projective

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
  have hq : q ∈ (g ≫ W.chartι i) ⁻¹ᵁ W.projModelOver.smoothLocus := by
    rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
    trivial
  exact hq

/-- **The projective model is smooth at infinity**: it is smooth over the base at every point
outside the affine chart `D₊(Z)`. -/
theorem mem_smoothLocus_of_notMem_range_tautologicalPoint {x : W.projModel}
    (hx : x ∉ Set.range W.tautologicalPoint) : x ∈ W.projModelOver.smoothLocus := by
  rw [← Scheme.Hom.coe_opensRange, opensRange_tautologicalPoint, ← opensRange_chartι] at hx
  obtain ⟨i, p, rfl⟩ := W.exists_mem_range_chartι_succ x
  fin_cases i
  · refine W.chartι_mem_smoothLocus (i := 1) (j := 2)
      (W.toProjective.mk_pderiv_two_notMem_of_chartPoint_two_mem p.isPrime.ne_top ?_)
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

/-- The structure morphism sends the point of the affine chart given by a prime ideal `P` of the
coordinate ring to `P ∩ R`. -/
theorem asIdeal_projModelOver_tautologicalPoint (P : Spec (.of W.toAffine.CoordinateRing)) :
    (W.projModelOver (W.tautologicalPoint P)).asIdeal = P.asIdeal.under R := by
  rw [← Scheme.Hom.comp_apply, tautologicalPoint_projModelOver]
  -- `Spec` of a ring homomorphism is the contraction of prime ideals, by definition
  rfl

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
  -- it suffices that `x` lies in an open subscheme which is flat over the base
  have key {U : Scheme.{u}} (g : U ⟶ W.projModel) [IsOpenImmersion g]
      [Flat (g ≫ W.projModelOver)] (y : U) : (W.projModelOver.stalkMap (g y)).hom.Flat := by
    refine (RingHom.Flat.respectsIso.cancel_right_isIso _ (g.stalkMap y)).mp ?_
    rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]
    exact Flat.stalkMap (g ≫ W.projModelOver) y
  by_cases hx : x ∈ W.projModelOver.smoothLocus
  · exact key W.projModelOver.smoothLocus.ι ⟨x, hx⟩
  · obtain ⟨P, rfl, -⟩ := W.exists_tautologicalPoint_eq_of_notMem_smoothLocus hx
    have : Flat (W.tautologicalPoint ≫ W.projModelOver) := by
      rw [tautologicalPoint_projModelOver, Flat.SpecMap_iff, CommRingCat.hom_ofHom,
        RingHom.flat_algebraMap_iff]
      infer_instance
    exact key W.tautologicalPoint P

end WeierstrassCurve
