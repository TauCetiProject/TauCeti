/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.AddCircle
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Cross
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Homological
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.Orientation.Prod

import TauCeti.Topology.Algebra.Module.Equiv.Prod

/-!
# Homological orientations of products of smooth oriented manifolds

Let `o` be a smooth orientation of an `(m + 1)`-manifold `M` and `o'` one of an `(n + 1)`-manifold
`N`. The product manifold `M × N` carries two homological orientations: that of the smooth product
orientation `o.prod o'` (`TauCeti.Manifold.Orientation.prod`, which lists the tangent directions of
`M` before those of `N`), and the product
(`TauCeti.HomologicalOrientation.prod`) of the homological orientations of `o` and `o'`, whose local
orientations are local cross products. They differ by the Koszul sign: at every point the second
is `(-1) ^ ((m + 1) (n + 1))` times the first
(`TauCeti.Manifold.Orientation.coe_prod_toHomologicalOrientation_apply`), so they agree when
`(m + 1) (n + 1)` is even and are opposite when it is odd
(`TauCeti.Manifold.Orientation.toHomologicalOrientation_prod_of_even`,
`TauCeti.Manifold.Orientation.toHomologicalOrientation_prod_of_odd`). At a point both are read in
the preferred charts, where this is the chart comparison
`TauCeti.localHomologyCross_localOrientationOfOrientedChart`.

For compact `M` and `N` the fundamental class of `o.prod o'` is therefore
`(-1) ^ ((m + 1) (n + 1)) [M] × [N]`
(`TauCeti.Manifold.Orientation.intFundamentalClass_toHomologicalOrientation_prod`), by the product
formula `TauCeti.HomologicalOrientation.intFundamentalClass_prod` for homological orientations.

**The product of a circle with a manifold.** Orient `ℝ / pℤ` by its positive orientation, on which
the time form `dt_p` is positive and whose fundamental class is minus the circuit class
(`AddCircle.intFundamentalClass_toHomologicalOrientation_orientation`). Then `ℝ / pℤ × Y`,
oriented by the circle direction followed by an orientation of a compact `(n + 1)`-manifold `Y`,
has fundamental class `(-1) ^ n [ℝ / pℤ] × [Y]`
(`AddCircle.intFundamentalClass_toHomologicalOrientation_orientation_prod`). For a three-manifold
`Y` the two signs cancel: the four-manifold `ℝ / pℤ × Y`, oriented by `ds` followed by `Y`, has
fundamental class `[ℝ / pℤ] × [Y]`
(`AddCircle.intFundamentalClass_toHomologicalOrientation_orientation_prod_of_finrank_eq_three`).
This is the orientation of the product four-manifolds
`S¹ × Y` on which Seiberg–Witten invariants are compared with counts of closed orbits, so cup
products and Poincaré pairings evaluated on the cross product `[ℝ / pℤ] × [Y]` are those of the
smooth orientation. For `Y` the circle `ℝ / qℤ`, `n = 0` and `[Y] = -[ℝ / qℤ]`, so the torus
`ℝ / pℤ × ℝ / qℤ`, oriented by the product of the positive orientations of its circles, has
fundamental class `-([ℝ / pℤ] × [ℝ / qℤ])`
(`AddCircle.intFundamentalClass_toHomologicalOrientation_orientation_prod_orientation`).

## Main results

* `TauCeti.Manifold.Orientation.coe_prod_toHomologicalOrientation_apply`: the product of the
  homological orientations is the Koszul sign times the homological orientation of the product.
* `TauCeti.Manifold.Orientation.toHomologicalOrientation_prod_of_even`,
  `TauCeti.Manifold.Orientation.toHomologicalOrientation_prod_of_odd`: the two orientations agree
  or are opposite according to the parity of `(m + 1) (n + 1)`.
* `TauCeti.Manifold.Orientation.intFundamentalClass_toHomologicalOrientation_prod`: the
  fundamental class of a product orientation.
* `AddCircle.intFundamentalClass_toHomologicalOrientation_orientation_prod`: the fundamental class
  of `ℝ / pℤ × Y`, and
  `AddCircle.intFundamentalClass_toHomologicalOrientation_orientation_prod_of_finrank_eq_three`
  for a three-manifold `Y`.
* `AddCircle.intFundamentalClass_toHomologicalOrientation_orientation_prod_orientation`: the
  fundamental class of the torus `ℝ / pℤ × ℝ / qℤ`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (orientations and fundamental classes) and Section 3.B (the cross product).
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 15 (product
  orientations).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module Set TopPair

namespace TauCeti

section Manifold

variable {M N E E' H H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  [I.Boundaryless] [I'.Boundaryless] [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I 1 M] [ChartedSpace E M] [TopologicalSpace N] [T2Space N] [ChartedSpace H' N]
  [IsManifold I' 1 N] [ChartedSpace E' N] [ChartedSpace (E × E') (M × N)] {m n : ℕ}

namespace Manifold.Orientation

/-- **The homological product of smooth orientations.** For smooth orientations `o` of an
`(m + 1)`-manifold `M` and `o'` of an `(n + 1)`-manifold `N`, the product of their homological
orientations (`TauCeti.HomologicalOrientation.prod`), built from local cross products, is
`(-1) ^ ((m + 1) (n + 1))` times the homological orientation of the product orientation
`o.prod o'`, which lists the tangent directions of `M` before those of `N`. -/
theorem coe_prod_toHomologicalOrientation_apply (hE : finrank ℝ E = m + 1)
    (hE' : finrank ℝ E' = n + 1) (o : Manifold.Orientation I M (Fin (m + 1)))
    (o' : Manifold.Orientation I' N (Fin (n + 1))) (p : M × N) :
    ((o.toHomologicalOrientation hE).prod hE (o'.toHomologicalOrientation hE') p).val =
      (-1 : ℤ) ^ ((m + 1) * (n + 1)) •
        ((o.prod o').toHomologicalOrientation
          (by rw [finrank_prod, hE, hE']; omega : finrank ℝ (E × E') = m + 1 + n + 1) p).val := by
  obtain ⟨x, y⟩ := p
  -- Read every chart in Euclidean spaces.
  have hX := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1)
  have hY := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1)
  have hZ := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1 + n + 1)
  let L₁ : E ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (hE.trans hX.symm)
  let L₂ : E' ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (hE'.trans hY.symm)
  let L : (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1 + n + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_prod, hX, hY, hZ]; omega)
  set φ := (chartAt H x).transHomeomorph (I.toHomeomorph.trans L₁.toHomeomorph)
  set ψ := (chartAt H' y).transHomeomorph (I'.toHomeomorph.trans L₂.toHomeomorph)
  have hx : x ∈ φ.source := by simp [φ]
  have hy : y ∈ ψ.source := by simp [ψ]
  have h₁ :=
    localOrientationOfManifoldOrientation_eq_localOrientationOfOrientedChart_transHomeomorph
    o hE x rfl L₁ hX
  have h₂ :=
    localOrientationOfManifoldOrientation_eq_localOrientationOfOrientedChart_transHomeomorph
    o' hE' y rfl L₂ hY
  have h₃ :=
    localOrientationOfManifoldOrientation_eq_localOrientationOfOrientedChart_transHomeomorph
    (n := m + 1 + n) (o.prod o') (by rw [finrank_prod, hE, hE']; omega) (x, y)
    (Manifold.Orientation.orientationAt_prod o o' (x, y)) ((L₁.prodCongr L₂).trans L) hZ
  rw [HomologicalOrientation.coe_prod_apply, Manifold.Orientation.toHomologicalOrientation_apply,
    Manifold.Orientation.toHomologicalOrientation_apply,
    Manifold.Orientation.toHomologicalOrientation_apply, h₁, h₂, h₃]
  -- `erw`: the local cross product is taken along `{(x, y).1} × {(x, y).2}`, which is
  -- `{x} × {y}` only after reducing the projections.
  erw [localHomologyCross_localOrientationOfOrientedChart φ ψ hx hy _ _ hX hY L hZ]
  -- The transported product orientation is the product of the transported orientations.
  have hω (ωx : _root_.Orientation ℝ E (Fin (m + 1)))
      (ωy : _root_.Orientation ℝ E' (Fin (n + 1))) :
      (ωx.prod ωy hE hE').map _ ((L₁.prodCongr L₂).trans L).toLinearEquiv =
        ((ωx.map _ L₁.toLinearEquiv).prod (ωy.map _ L₂.toLinearEquiv) hX hY).map _
          L.toLinearEquiv := by
    rw [ContinuousLinearEquiv.trans_toLinearEquiv, _root_.Orientation.map_trans,
      ContinuousLinearEquiv.prodCongr_toLinearEquiv, _root_.Orientation.map_prod]
  -- The preferred chart of `M × N` is the product of the preferred charts, so the two oriented
  -- charts agree by `rfl` and only the orientations remain to be compared.
  congr 3
  exact (hω _ _).symm


/-- If `(m + 1) (n + 1)` is even, the homological orientation of the product orientation is the
product of the homological orientations. -/
theorem toHomologicalOrientation_prod_of_even (hE : finrank ℝ E = m + 1)
    (hE' : finrank ℝ E' = n + 1) (hEE' : finrank ℝ (E × E') = m + 1 + n + 1)
    (o : Manifold.Orientation I M (Fin (m + 1))) (o' : Manifold.Orientation I' N (Fin (n + 1)))
    (h : Even ((m + 1) * (n + 1))) :
    (o.prod o').toHomologicalOrientation hEE' =
      (o.toHomologicalOrientation hE).prod hE (o'.toHomologicalOrientation hE') :=
  HomologicalOrientation.ext fun p ↦ Subtype.ext <| by
    rw [coe_prod_toHomologicalOrientation_apply hE hE' o o' p, h.neg_one_pow, one_smul]

/-- If `(m + 1) (n + 1)` is odd, for instance for a circle and a three-manifold, the homological
orientation of the product orientation is the reversal of the product of the homological
orientations. -/
theorem toHomologicalOrientation_prod_of_odd (hE : finrank ℝ E = m + 1)
    (hE' : finrank ℝ E' = n + 1) (hEE' : finrank ℝ (E × E') = m + 1 + n + 1)
    (o : Manifold.Orientation I M (Fin (m + 1))) (o' : Manifold.Orientation I' N (Fin (n + 1)))
    (h : Odd ((m + 1) * (n + 1))) :
    (o.prod o').toHomologicalOrientation hEE' =
      -(o.toHomologicalOrientation hE).prod hE (o'.toHomologicalOrientation hE') :=
  HomologicalOrientation.ext fun p ↦ Subtype.ext <| by
    rw [HomologicalOrientation.neg_apply, LocalOrientation.coe_neg,
      coe_prod_toHomologicalOrientation_apply hE hE' o o' p, h.neg_one_pow, neg_one_zsmul,
      neg_neg]

/-- **The fundamental class of a product orientation.** For smooth orientations `o` of a compact
`(m + 1)`-manifold `M` and `o'` of a compact `(n + 1)`-manifold `N`, the integral fundamental
class of the product orientation `o.prod o'` is `(-1) ^ ((m + 1) (n + 1))` times the cross product
`[M] × [N]` of the fundamental classes. -/
theorem intFundamentalClass_toHomologicalOrientation_prod [CompactSpace M] [CompactSpace N]
    (hE : finrank ℝ E = m + 1) (hE' : finrank ℝ E' = n + 1)
    (hEE' : finrank ℝ (E × E') = m + 1 + n + 1) (o : Manifold.Orientation I M (Fin (m + 1)))
    (o' : Manifold.Orientation I' N (Fin (n + 1))) :
    ((o.prod o').toHomologicalOrientation hEE').intFundamentalClass hEE' =
      (-1 : ℤ) ^ ((m + 1) * (n + 1)) •
        TopCat.singularHomologyCrossBilinear ℤ (TopCat.of M) (TopCat.of N) (m + 1) (n + 1)
          (m + 1 + (n + 1)) rfl ((o.toHomologicalOrientation hE).intFundamentalClass hE)
          ((o'.toHomologicalOrientation hE').intFundamentalClass hE') := by
  rw [← HomologicalOrientation.intFundamentalClass_prod hE hE']
  rcases Nat.even_or_odd ((m + 1) * (n + 1)) with h | h
  · rw [toHomologicalOrientation_prod_of_even hE hE' hEE' o o' h, h.neg_one_pow]
    exact (one_smul ℤ _).symm
  · rw [toHomologicalOrientation_prod_of_odd hE hE' hEE' o o' h, h.neg_one_pow,
      HomologicalOrientation.intFundamentalClass_neg]
    exact (neg_one_zsmul _).symm

end Manifold.Orientation

end Manifold

end TauCeti

namespace AddCircle

open TauCeti

variable (p : ℝ) [Fact (0 < p)] {Y E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace Y]
  [T2Space Y] [CompactSpace Y] [ChartedSpace H' Y] [IsManifold I' 1 Y] [ChartedSpace E' Y]
  [ChartedSpace (ℝ × E') (AddCircle p × Y)] {n : ℕ}

/-- **The fundamental class of `S¹ × Y`.** For a compact `(n + 1)`-manifold `Y` oriented by `o'`,
the product `ℝ / pℤ × Y`, oriented by the positive orientation of the circle (on which `dt_p` is
positive) followed by `o'`, has integral fundamental class `(-1) ^ n` times the cross product
`[ℝ / pℤ] × [Y]` of the circuit class with the fundamental class of `Y`. For a three-manifold `Y`
it is `[ℝ / pℤ] × [Y]`. -/
theorem intFundamentalClass_toHomologicalOrientation_orientation_prod (hE' : finrank ℝ E' = n + 1)
    (o' : Manifold.Orientation I' Y (Fin (n + 1)))
    (h : finrank ℝ (ℝ × E') = 0 + 1 + n + 1) :
    (((AddCircle.orientation p).prod o').toHomologicalOrientation h).intFundamentalClass h =
      (-1 : ℤ) ^ n •
        TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle p)) (TopCat.of Y) (0 + 1)
          (n + 1) (0 + 1 + (n + 1)) rfl (fundamentalClass p)
          ((o'.toHomologicalOrientation hE').intFundamentalClass hE') := by
  rw [Manifold.Orientation.intFundamentalClass_toHomologicalOrientation_prod (by simp) hE' h,
    intFundamentalClass_toHomologicalOrientation_orientation, map_neg]
  -- The cross product is bilinear: `(-a) × b = -(a × b)`. `erw`: the fundamental class of `Y` has
  -- type `((singularHomologyFunctor _ (n + 1)).obj _).obj Y`, which is the homology of the
  -- singular chains of `Y` taken by the cross product only after unfolding.
  erw [LinearMap.neg_apply]
  have hk : (-1 : ℤ) ^ ((0 + 1) * (n + 1)) = -(-1) ^ n := by
    rw [zero_add, one_mul, pow_succ, mul_neg_one]
  rw [hk, neg_zsmul, zsmul_neg, neg_neg]

/-- **The fundamental class of `S¹ × Y` for a three-manifold `Y`** is `[ℝ / pℤ] × [Y]`, for the
product orientation of `AddCircle.intFundamentalClass_toHomologicalOrientation_orientation_prod`.
The cross product is written as `TopCat.singularHomologyCross`, the form in which the cup pairings
on `(ℝ / pℤ) × Y` are computed. -/
theorem intFundamentalClass_toHomologicalOrientation_orientation_prod_of_finrank_eq_three
    (hE' : finrank ℝ E' = 3) (o' : Manifold.Orientation I' Y (Fin 3))
    (h : finrank ℝ (ℝ × E') = 4) :
    (((AddCircle.orientation p).prod o').toHomologicalOrientation h).intFundamentalClass h =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map
          (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
        (TopCat.of (AddCircle p) ⊗ TopCat.of Y)
        (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) (TopCat.of Y)
          (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl
          (fundamentalClass p ⊗ₜ (o'.toHomologicalOrientation hE').intFundamentalClass hE')) := by
  have hX := intFundamentalClass_toHomologicalOrientation_orientation_prod p (n := 2) hE' o' h
  rw [even_two.neg_one_pow, one_zsmul] at hX
  -- `hX` is stated in the degrees `0 + 1`, `2 + 1` and `0 + 1 + (2 + 1)` of the product lemma,
  -- which are `1`, `3` and `4` by evaluation, and on the space `TopCat.of (AddCircle p × Y)`, which
  -- is by definition `TopCat.of (AddCircle p) ⊗ TopCat.of Y`.
  exact hX.trans (TopCat.singularHomologyCrossBilinear_apply ℤ _ _ 1 3 4 rfl _ _)

/-- **The fundamental class of the parameter torus.** For positive periods `p` and `q`, the torus
`ℝ / pℤ × ℝ / qℤ`, oriented by the product of the positive orientations of its circles, has
integral fundamental class `-([ℝ / pℤ] × [ℝ / qℤ])`, minus the ordered cross product
`TauCeti.addCircleProdFundamentalClass` of the circuit classes. -/
theorem intFundamentalClass_toHomologicalOrientation_orientation_prod_orientation (q : ℝ)
    [Fact (0 < q)] [ChartedSpace (ℝ × ℝ) (AddCircle p × AddCircle q)]
    (h : finrank ℝ (ℝ × ℝ) = 1 + 1) :
    (((AddCircle.orientation p).prod (AddCircle.orientation q)).toHomologicalOrientation
        h).intFundamentalClass h =
      -addCircleProdFundamentalClass p q := by
  -- `[ℝ / pℤ × ℝ / qℤ] = [ℝ / pℤ] × (-[ℝ / qℤ]) = -([ℝ / pℤ] × [ℝ / qℤ])`.
  have h' := intFundamentalClass_toHomologicalOrientation_orientation_prod p (n := 0) (by simp)
    (AddCircle.orientation q) h
  rw [intFundamentalClass_toHomologicalOrientation_orientation, pow_zero, one_smul, map_neg]
    at h'
  rw [addCircleProdFundamentalClass_def]
  -- `h'` is stated in the degrees `0 + 1` and `0 + 1 + (0 + 1)` of the product lemma, which are
  -- `1` and `2` by evaluation.
  exact h'

end AddCircle
