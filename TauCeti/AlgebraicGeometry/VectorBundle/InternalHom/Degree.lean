/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.EulerPairing
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Degree
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Curves.Cohomology.VectorBundle

/-!
# The Euler characteristic of the internal Hom of two vector bundles on a curve

Let `X` be a proper integral curve over a field `k`, possibly singular, and let `E` and `F` be
vector bundles on `X` of constant ranks `r` and `s`. The isomorphism `E^∨ ⊗ F ≅ 𝓗om(E, F)` and the
degree formulas for duals and tensor products give

  `χ(X, 𝓗om(E, F)) = r s χ(X, 𝒪_X) + r deg F - s deg E`.

When `X` is geometrically integral of genus `g`, this is the Euler pairing
`TauCeti.AlgebraicGeometry.eulerPairing` of the rank–degree classes of `E` and `F`. For `F = E` the
degrees cancel, and

  `dim H¹(X, 𝓗om(E, E)) - dim H⁰(X, 𝓗om(E, E)) = r² (g - 1)`,

while `Hⁿ(X, 𝓗om(E, F)) = 0` for `n ≥ 2`. In the deformation theory of the bundle `E`, the groups
`Hⁿ(X, 𝓗om(E, E))` for `n = 0, 1, 2` classify infinitesimal automorphisms, first-order deformations
and obstructions, so these are the numbers behind the dimension `r² (g - 1)` of the stack of vector
bundles of rank `r` on `X`. Neither that classification nor the stack appears in this file.

## Main results

* `FiniteLocallyFreeSheaf.rank_ihom_apply`: the rank of `𝓗om(E, F)` at a point is the product of
  the ranks of `E` and `F`, on any scheme.
* `FiniteLocallyFreeSheaf.FixedRank.eulerCharBelow_ihom`: the Euler characteristic of `𝓗om(E, F)`.
* `FiniteLocallyFreeSheaf.FixedRank.eulerCharBelow_ihom_eq_eulerPairing`: its form through the
  Euler pairing.
* `FiniteLocallyFreeSheaf.FixedRank.finrank_cohomology_one_ihom_self_sub_finrank_cohomology_zero`:
  the dimension count for `𝓗om(E, E)`.
* `FiniteLocallyFreeSheaf.FixedRank.subsingleton_cohomology_ihom_of_two_le`: the vanishing of the
  cohomology of `𝓗om(E, F)` above degree one.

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

/-- The rank of the internal Hom `𝓗om(E, F)` of finite locally free sheaves is, at each point, the
product of the ranks of `E` and `F`. -/
@[simp]
theorem rank_ihom_apply (E F : FiniteLocallyFreeSheaf X) (x : X) :
    ((ihom E).obj F).rank x = E.rank x * F.rank x := by
  rw [← rank_eq_of_iso ((ObjectProperty.ι _).mapIso (asIso ((dualTensorIhom E).app F))),
    ihom_obj_unit_eq_dual]
  simp

namespace FixedRank

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] {r s : ℕ}

/-- **The Euler characteristic of `𝓗om(E, F)`.** For vector bundles `E` and `F` of constant ranks
`r` and `s` on a proper integral curve, possibly singular,
`χ(X, 𝓗om(E, F)) = r s χ(X, 𝒪_X) + r deg F - s deg E`. -/
theorem eulerCharBelow_ihom [X.IsCurveOver k] (E : FixedRank X r) (F : FixedRank X s) :
    eulerCharBelow k X ((ihom E.obj).obj F.obj).obj 2 =
      r * s * eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 +
        r * vectorBundleDegree k F - s * vectorBundleDegree k E := by
  have h := vectorBundleDegree_tensor k (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
    E.dual F
  have e : (E.dual.tensor F).obj.obj ≅ ((ihom E.obj).obj F.obj).obj :=
    eqToIso (by simp [ihom_obj_unit_eq_dual]) ≪≫
      (ObjectProperty.ι _).mapIso (asIso ((dualTensorIhom E.obj).app F.obj))
  rw [vectorBundleDegree_dual, vectorBundleDegree_def, eulerCharBelow_congr k e] at h
  push_cast at h
  linear_combination h

/-- For a vector bundle `E` of constant rank `r` on a proper integral curve,
`χ(X, 𝓗om(E, E)) = r² χ(X, 𝒪_X)`: the degree of `E` does not enter. -/
theorem eulerCharBelow_ihom_self [X.IsCurveOver k] (E : FixedRank X r) :
    eulerCharBelow k X ((ihom E.obj).obj E.obj).obj 2 =
      r ^ 2 * eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 := by
  rw [eulerCharBelow_ihom]
  ring

/-- On a geometrically integral proper curve of genus `g`, the Euler characteristic of `𝓗om(E, F)`
is the Euler pairing at `g` of the rank–degree classes of `E` and `F`. -/
theorem eulerCharBelow_ihom_eq_eulerPairing [X.IsCurveOver k]
    [GeometricallyIntegral (X ↘ Spec (.of k))] (E : FixedRank X r) (F : FixedRank X s) :
    eulerCharBelow k X ((ihom E.obj).obj F.obj).obj 2 =
      eulerPairing (X.genus k) (r, vectorBundleDegree k E) (s, vectorBundleDegree k F) := by
  rw [eulerCharBelow_ihom, eulerCharBelow_trivial_eq_one_sub_genus_of_geometricallyIntegral,
    eulerPairing_apply]
  ring

/-- **The dimension count for the deformations of a vector bundle.** For a vector bundle `E` of
constant rank `r` on a geometrically integral proper curve of genus `g`,
`dim H¹(X, 𝓗om(E, E)) - dim H⁰(X, 𝓗om(E, E)) = r² (g - 1)`. -/
theorem finrank_cohomology_one_ihom_self_sub_finrank_cohomology_zero [X.IsCurveOver k]
    [GeometricallyIntegral (X ↘ Spec (.of k))] (E : FixedRank X r) :
    (Module.finrank k (Cohomology ((ihom E.obj).obj E.obj).obj 1) : ℤ) -
      Module.finrank k (Cohomology ((ihom E.obj).obj E.obj).obj 0) =
        r ^ 2 * ((X.genus k : ℤ) - 1) := by
  have h := eulerCharBelow_ihom_self k E
  rw [eulerCharBelow_two,
    eulerCharBelow_trivial_eq_one_sub_genus_of_geometricallyIntegral] at h
  linear_combination -h

/-- On a proper integral curve, `Hⁿ(X, 𝓗om(E, F)) = 0` for all `n ≥ 2` and all vector bundles `E`
and `F` of constant rank. For `n = 2` and `F = E` this is the group containing the obstructions to
deforming `E`. -/
theorem subsingleton_cohomology_ihom_of_two_le [X.IsCurveOver k] (E : FixedRank X r)
    (F : FixedRank X s) (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton (Cohomology ((ihom E.obj).obj F.obj).obj n) :=
  subsingleton_cohomology_of_two_le_of_isCurveOver k
    (⟨(ihom E.obj).obj F.obj, (isConstantRank_iff _ (r * s)).mpr fun x ↦ by simp⟩ :
      FixedRank X (r * s)) n hn

end FixedRank

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
