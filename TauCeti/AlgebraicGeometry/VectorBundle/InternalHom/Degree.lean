/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.EulerPairing
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Degree
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Rank
public import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-!
# The degree and Euler characteristic of the internal Hom of two vector bundles on a curve

Let `X` be a proper integral curve over a field `k`, possibly singular, and let `E` and `F` be
vector bundles on `X` of constant ranks `r` and `s`. Then `𝓗om(E, F)` is a vector bundle of
constant rank `r s` (`FiniteLocallyFreeSheaf.FixedRank.ihom`). The isomorphism
`E^∨ ⊗ F ≅ 𝓗om(E, F)` and the degree formulas for duals and tensor products give

  `deg 𝓗om(E, F) = r deg F - s deg E`,
  `χ(X, 𝓗om(E, F)) = r s χ(X, 𝒪_X) + r deg F - s deg E`.

When `X` is geometrically integral of genus `g`, this is the Euler pairing
`TauCeti.AlgebraicGeometry.eulerPairing` of the rank–degree classes of `E` and `F`. For `F = E` the
degrees cancel, and

  `dim H¹(X, 𝓗om(E, E)) - dim H⁰(X, 𝓗om(E, E)) = r² (g - 1)`,

while `Hⁿ(X, 𝓗om(E, F)) = 0` for `n ≥ 2` by
`FiniteLocallyFreeSheaf.FixedRank.subsingleton_cohomology_of_two_le_of_isCurveOver`, applied to
`E.ihom F`. In the deformation theory of the bundle `E`, the groups `Hⁿ(X, 𝓗om(E, E))` for
`n = 0, 1, 2` classify infinitesimal automorphisms, first-order deformations and obstructions, so
these are the numbers behind the dimension `r² (g - 1)` of the stack of vector bundles of rank `r`
on `X`. Neither that classification nor the stack appears in this file.

## Main results

* `FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_ihom`: the degree of `𝓗om(E, F)`.
* `FiniteLocallyFreeSheaf.FixedRank.eulerCharBelow_ihom`: the Euler characteristic of `𝓗om(E, F)`.
* `FiniteLocallyFreeSheaf.FixedRank.eulerCharBelow_ihom_eq_eulerPairing`: its form through the
  Euler pairing.
* `FiniteLocallyFreeSheaf.FixedRank.finrank_cohomology_one_ihom_self_sub_finrank_cohomology_zero`:
  the dimension count for `𝓗om(E, E)`.

## References

* J. Heinloth, *Uniformization of G-bundles*, Math. Ann. 347 (2010), proof of
  Proposition 1.
* O. Schiffmann, *Indecomposable vector bundles and stable Higgs bundles over smooth projective
  curves*, §2.1 (the Euler form).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open Scheme.Modules

variable {X : Scheme.{u}}

namespace FixedRank

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] {r s : ℕ}

/-- **The degree of `𝓗om(E, F)`.** For vector bundles `E` and `F` of constant ranks `r` and `s` on
a proper integral curve, possibly singular, `deg 𝓗om(E, F) = r deg F - s deg E`. -/
theorem vectorBundleDegree_ihom [X.IsCurveOver k] (E : FixedRank X r) (F : FixedRank X s) :
    vectorBundleDegree k (E.ihom F) =
      r * vectorBundleDegree k F - s * vectorBundleDegree k E := by
  have e : (E.dual.tensor F).obj.obj ≅ (E.ihom F).obj.obj :=
    eqToIso (by simp [ihom_obj_unit_eq_dual]) ≪≫
      (ObjectProperty.ι _).mapIso (asIso ((dualTensorIhom E.obj).app F.obj)) ≪≫
      eqToIso (by simp)
  rw [← vectorBundleDegree_congr k e, vectorBundleDegree_tensor k
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le, vectorBundleDegree_dual]
  ring

/-- **The Euler characteristic of `𝓗om(E, F)`.** For vector bundles `E` and `F` of constant ranks
`r` and `s` on a proper integral curve, possibly singular,
`χ(X, 𝓗om(E, F)) = r s χ(X, 𝒪_X) + r deg F - s deg E`. -/
theorem eulerCharBelow_ihom [X.IsCurveOver k] (E : FixedRank X r) (F : FixedRank X s) :
    eulerCharBelow k X (E.ihom F).obj.obj 2 =
      r * s * eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 +
        r * vectorBundleDegree k F - s * vectorBundleDegree k E := by
  have h := vectorBundleDegree_ihom k E F
  rw [vectorBundleDegree_def k (E.ihom F)] at h
  push_cast at h
  linear_combination h

/-- For a vector bundle `E` of constant rank `r` on a proper integral curve,
`χ(X, 𝓗om(E, E)) = r² χ(X, 𝒪_X)`: the degree of `E` does not enter. -/
theorem eulerCharBelow_ihom_self [X.IsCurveOver k] (E : FixedRank X r) :
    eulerCharBelow k X (E.ihom E).obj.obj 2 =
      r ^ 2 * eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 := by
  rw [eulerCharBelow_ihom]
  ring

/-- On a geometrically integral proper curve of genus `g`, the Euler characteristic of `𝓗om(E, F)`
is the Euler pairing at `g` of the rank–degree classes of `E` and `F`. -/
theorem eulerCharBelow_ihom_eq_eulerPairing [X.IsCurveOver k]
    [GeometricallyIntegral (X ↘ Spec (.of k))] (E : FixedRank X r) (F : FixedRank X s) :
    eulerCharBelow k X (E.ihom F).obj.obj 2 =
      eulerPairing (X.genus k) (r, vectorBundleDegree k E) (s, vectorBundleDegree k F) := by
  rw [eulerCharBelow_ihom, eulerCharBelow_trivial_eq_one_sub_genus_of_geometricallyIntegral,
    eulerPairing_apply]
  ring

/-- **The dimension count for the deformations of a vector bundle.** For a vector bundle `E` of
constant rank `r` on a geometrically integral proper curve of genus `g`,
`dim H¹(X, 𝓗om(E, E)) - dim H⁰(X, 𝓗om(E, E)) = r² (g - 1)`. -/
theorem finrank_cohomology_one_ihom_self_sub_finrank_cohomology_zero [X.IsCurveOver k]
    [GeometricallyIntegral (X ↘ Spec (.of k))] (E : FixedRank X r) :
    (Module.finrank k (Cohomology (E.ihom E).obj.obj 1) : ℤ) -
      Module.finrank k (Cohomology (E.ihom E).obj.obj 0) =
        r ^ 2 * ((X.genus k : ℤ) - 1) := by
  have h := eulerCharBelow_ihom_self k E
  rw [eulerCharBelow_two,
    eulerCharBelow_trivial_eq_one_sub_genus_of_geometricallyIntegral] at h
  linear_combination -h

end FixedRank

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
