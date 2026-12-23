/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Differentials
public import TauCeti.AlgebraicGeometry.PicardFunctor.Period

/-!
# The canonical class of a curve as a rational divisor class

Let `X` be a smooth proper geometrically connected curve of genus `g` over a field `k`, possibly
without a rational point. Its sheaf of differentials `Ω_{X/k}` is a line bundle on `X` itself,
hence defined over `k`, and it has degree `2g - 2`
(`eulerDegree_relativeDifferentials_of_smooth`). So its class in `Pic_{X/k}(k)` is a
`k`-rational divisor class of degree `2g - 2`: a section over `Spec k` of the degree-`(2g - 2)`
component `Pic^{2g-2}_{X/k}` of the relative Picard fppf sheaf. Two consequences:

* the period of `X` divides `2g - 2` (`curvePeriod_dvd_two_mul_genus_sub_two`);
* when `Pic^{2g-2}_{X/k}` is representable, `Ω_{X/k}` gives a canonical `k`-point of the
  representing scheme `picardComponent (X ↘ Spec k) (2g - 2)`
  (`picardComponentCanonicalPoint`), the point representing the class of `Ω_{X/k}`.

## Main declarations

* `TauCeti.AlgebraicGeometry.picardSheafPoints.ofLineBundleClass_relativeDifferentials_mem_`
  `relativePicardDegreeFppfSubfunctor`: the class of `Ω_{X/k}` lies in `Pic^{2g-2}_{X/k}(k)`;
* `TauCeti.AlgebraicGeometry.curvePeriod_dvd_two_mul_genus_sub_two`: the period divides `2g - 2`;
* `TauCeti.AlgebraicGeometry.picardComponentCanonicalPoint`: the canonical `k`-point of the
  representing scheme of `Pic^{2g-2}_{X/k}`.

## References

* The Stacks Project, [Tag 0C1A](https://stacks.math.columbia.edu/tag/0C1A), for the degree of
  the canonical sheaf.
* B. Poonen, M. Stoll, *The Cassels–Tate pairing on polarized abelian varieties*, Ann. of Math.
  150 (1999), Sections 2 and 8, for the components `Picᵈ_{X/k}` and the period.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

namespace picardSheafPoints

/-- **The canonical class is a rational divisor class of degree `2g - 2`.** For a smooth proper
geometrically connected curve `X` of genus `g` over `k`, the class of the sheaf of differentials
`Ω_{X/k}` in `Pic_{X/k}(k)` lies in the degree-`(2g - 2)` component `Pic^{2g-2}_{X/k}(k)`. -/
theorem ofLineBundleClass_relativeDifferentials_mem_relativePicardDegreeFppfSubfunctor :
    picardSheafPoints.ofLineBundleClass (X ↘ Spec (.of k))
        (Additive.ofMul (LineBundleClass.mk (InvertibleSheaf.relativeDifferentials k X))) ∈
      (relativePicardDegreeFppfSubfunctor (X ↘ Spec (.of k)) (2 * X.genus k - 2)).obj
        (op (Over.mk (𝟙 _))) :=
  (ofLineBundleClass_mem_relativePicardDegreeFppfSubfunctor_iff _).2
    (by rw [LineBundleClass.eulerDegree_mk, eulerDegree_relativeDifferentials_of_smooth])

end picardSheafPoints

/-- **The period divides `2g - 2`**: a smooth proper geometrically connected curve of genus `g`
over `k` has the `k`-rational canonical class, of degree `2g - 2`. -/
theorem curvePeriod_dvd_two_mul_genus_sub_two :
    (curvePeriod (X ↘ Spec (.of k)) : ℤ) ∣ 2 * X.genus k - 2 := by
  simpa only [LineBundleClass.eulerDegree_mk, eulerDegree_relativeDifferentials_of_smooth] using
    curvePeriod_dvd_eulerDegree (k := k)
      (LineBundleClass.mk (InvertibleSheaf.relativeDifferentials k X))

variable [HasPicardComponent (X ↘ Spec (.of k)) (2 * X.genus k - 2)]

/-- **The canonical point of `Pic^{2g-2}_{X/k}`.** For a smooth proper geometrically connected
curve `X` of genus `g` over `k` whose degree-`(2g - 2)` Picard component is representable, the
`k`-point of `picardComponent (X ↘ Spec k) (2g - 2)` representing the class of the sheaf of
differentials `Ω_{X/k}`. It exists without a rational point on `X`. -/
def picardComponentCanonicalPoint :
    Over.mk (𝟙 (Spec (.of k))) ⟶ picardComponent (X ↘ Spec (.of k)) (2 * X.genus k - 2) :=
  (picardComponentRepresentableBy _ _).homEquiv.symm ⟨_,
    picardSheafPoints.ofLineBundleClass_relativeDifferentials_mem_relativePicardDegreeFppfSubfunctor
      X⟩

-- Not `@[simp]`, like the other `(picardComponentRepresentableBy f d).homEquiv` lemmas in
-- `ComponentTorsor/Basic.lean`: `simp` rewrites the type of the sections of `Picᵈ_{X/S}` by
-- `Subfunctor.toFunctor_obj` and `Functor.comp_obj`, after which the left-hand side no longer
-- matches.
/-- The canonical point of `Pic^{2g-2}_{X/k}` represents the class of `Ω_{X/k}` in
`Pic_{X/k}(k)`. -/
theorem picardComponentRepresentableBy_homEquiv_picardComponentCanonicalPoint_val :
    ((picardComponentRepresentableBy _ _).homEquiv (picardComponentCanonicalPoint X)).val =
      picardSheafPoints.ofLineBundleClass (X ↘ Spec (.of k))
        (Additive.ofMul (LineBundleClass.mk (InvertibleSheaf.relativeDifferentials k X))) := by
  rw [picardComponentCanonicalPoint, Equiv.apply_symm_apply]

end

end TauCeti.AlgebraicGeometry
