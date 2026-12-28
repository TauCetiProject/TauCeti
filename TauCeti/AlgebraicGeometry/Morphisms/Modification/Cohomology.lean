/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Leray
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme

import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Contraction
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Dimension
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Cohomology along modifications: injectivity on `H¹(𝒪)` and vanishing above the dimension

Let `X` be a normal integral scheme and `g : Y ⟶ X` a modification from a reduced scheme. Then
`𝒪_X ≅ g_* 𝒪_Y` (`TauCeti.AlgebraicGeometry.IsModification.isContraction`), so pullback
`H¹(X, 𝒪_X) ⟶ H¹(Y, g^* 𝒪_X) ≅ H¹(Y, 𝒪_Y)` is injective
(`TauCeti.AlgebraicGeometry.IsModification.cohomologyPullback_unit_one_injective`), by
`AlgebraicGeometry.Scheme.Hom.cohomologyPullback_unit_one_injective`. This is the monotonicity on
which Lipman's resolution of two-dimensional schemes rests: the first cohomology of the structure
sheaf can only grow along modifications with reduced source of a normal surface.

For a modification `p : X ⟶ Spec A` of a Noetherian local domain `A` of dimension two, the closed
fibre has dimension at most one, so when `X` is projective over `A`, or more generally has an
affine morphism to a projective spectrum, quasi-coherent cohomology on `X` vanishes in degrees at
least two
(`IsModification.subsingleton_cohomology_of_ringKrullDim_le_of_isAffineHom_to_proj`).
The edge map `H¹(X', 𝒪_{X'}) ⟶ H⁰(X, R¹ g_* 𝒪_{X'})` of the five-term exact sequence of the
Leray spectral sequence of a morphism `g : X' ⟶ X` is surjective once `H²(X, g_* 𝒪_{X'}) = 0`.
When `X` is as above (with an affine morphism to a projective spectrum), normal and integral, and
`g` is a modification from a reduced scheme, `g_* 𝒪_{X'} ≅ 𝒪_X`
(`TauCeti.AlgebraicGeometry.IsModification.isContraction`), so this is the vanishing of
`H²(X, 𝒪_X)` above, as in the short exact sequence of Stacks, Lemma 54.8.1 (0AXF).

## Main results

* `TauCeti.AlgebraicGeometry.IsModification.cohomologyPullback_unit_one_injective`: pullback is
  injective on the first cohomology of the structure sheaf along a modification with reduced
  source of a normal integral scheme.
* `IsModification.subsingleton_cohomology_of_ringKrullDim_le_of_isAffineHom_to_proj`: on a
  modification of a Noetherian local domain `A` with an affine morphism to a projective spectrum,
  quasi-coherent cohomology vanishes in every positive degree at least `dim A`.

## References

* [The Stacks Project, Lemma 54.8.1 (0AXF)](https://stacks.math.columbia.edu/tag/0AXF).
* J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of Math. (2) 107 (1978),
  151–207.
-/

public section

universe u

namespace TauCeti.AlgebraicGeometry.IsModification

open _root_.AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- **The first cohomology of the structure sheaf grows along modifications of a normal integral
scheme.** If `X` is a normal integral scheme and `g : Y ⟶ X` is a modification from a reduced
scheme, then `𝒪_X ≅ g_* 𝒪_Y` (`TauCeti.AlgebraicGeometry.IsModification.isContraction`), so
pullback `H¹(X, 𝒪_X) ⟶ H¹(Y, g^* 𝒪_X) ≅ H¹(Y, 𝒪_Y)` is injective. -/
theorem cohomologyPullback_unit_one_injective [IsReduced Y] [IsIntegral X] [IsNormalScheme X]
    (g : Y ⟶ X) [IsModification g] :
    Function.Injective (g.cohomologyPullback (SheafOfModules.unit X.ringCatSheaf) 1) :=
  have := isContraction g
  g.cohomologyPullback_unit_one_injective fun _ ↦ inferInstance

open TauCeti.AlgebraicGeometry.Scheme.Modules in
/-- **Cohomology of a projective modification of a local scheme vanishes from its dimension
on.**
Let `A` be a Noetherian local domain and `p : X ⟶ Spec A` a modification from a reduced scheme
with an affine morphism to a projective spectrum, as for a scheme projective over `A`. Then every
quasi-coherent sheaf on `X` has vanishing cohomology in each degree `q ≠ 0` with `dim A ≤ q`. For
`dim A = 2` these are the degrees `q ≥ 2`. -/
theorem subsingleton_cohomology_of_ringKrullDim_le_of_isAffineHom_to_proj {A : Type u}
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A] [IsReduced X]
    (p : X ⟶ Spec (.of A)) [IsModification p]
    {B : Type u} {σ : Type*} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : ℕ → σ}
    [GradedRing 𝒜]
    (f : X ⟶ Proj 𝒜) [IsAffineHom f] (F : X.Modules) [F.IsQuasicoherent] {q : ℕ}
    (hq : ringKrullDim A ≤ q) (hq₀ : q ≠ 0) : Subsingleton (Cohomology F q) := by
  apply p.subsingleton_cohomology_of_topologicalKrullDim_fiber_closedPoint_lt_of_isAffineHom_to_proj
    f F
  -- The closed fibre has dimension below `q`.
  rcases lt_or_ge 0 (ringKrullDim A) with hA | hA
  · exact (topologicalKrullDim_fiber_closedPoint_lt p hA).trans_le hq
  -- Over a field the closed fibre is all of `X`, of dimension at most `dim A = 0 < q`.
  have hX : topologicalKrullDim X ≤ 0 :=
    ((topologicalKrullDim_le p).trans_eq (topologicalKrullDim_Spec (.of A))).trans hA
  refine ((((p.fiberHomeo _).isHomeomorph.topologicalKrullDim_eq).trans_le
    (topologicalKrullDim_subspace_le X _)).trans hX).trans_lt ?_
  exact_mod_cast Nat.pos_of_ne_zero hq₀

end TauCeti.AlgebraicGeometry.IsModification
