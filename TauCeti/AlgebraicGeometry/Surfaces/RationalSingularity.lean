/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Blowup.Tower.Domination
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Cohomology
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Dimension
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Rational singularities

A two-dimensional normal Noetherian local domain `A` *defines a rational singularity* if
`H¹(X, 𝒪_X) = 0` for every modification `X ⟶ Spec A` with `X` normal (Stacks, Definition 54.8.3
(0B4N)). Lipman's resolution of two-dimensional schemes first reaches rational singularities by
normalized blowups, using that the first cohomology of the structure sheaf can only grow along
normal modifications
(`TauCeti.AlgebraicGeometry.IsModification.cohomologyPullback_unit_one_injective`), and then
resolves the rational singularities.

Regular points are rational singularities (Stacks, Lemma 54.8.7 (0B4Q)). Globally, let `X` be a
regular Noetherian integral scheme of dimension at most two and `p : W ⟶ X` a modification from a
normal scheme. A tower `T : Z ⟶ X` of blowups in regular closed points maps to `W` over `X`
(`AlgebraicGeometry.Scheme.Hom.exists_isRegularPointTower_comp_eq_toBase`, Zariski), and `W` is
a surface because modifications do not raise dimension
(`TauCeti.AlgebraicGeometry.IsModification.topologicalKrullDim_le`). Pullback
`H¹(W, 𝒪_W) ⟶ H¹(Z, 𝒪_Z)` is injective because `W` is normal, and `H¹(Z, 𝒪_Z) ≅ H¹(X, 𝒪_X)`
because each blowup in a regular closed point has trivial higher direct images of the structure
sheaf. So `H¹(W, 𝒪_W)` embeds into `H¹(X, 𝒪_X)`
(`TauCeti.AlgebraicGeometry.IsModification.exists_injective_cohomology_unit_one`), which vanishes
when `X` is affine.

## Main definitions

* `TauCeti.AlgebraicGeometry.IsRationalSingularity A`: every modification of `Spec A` by a normal
  scheme has vanishing first cohomology of the structure sheaf.

## Main results

* `TauCeti.AlgebraicGeometry.IsModification.exists_injective_cohomology_unit_one`: the first
  cohomology of the structure sheaf of a normal modification of a regular surface embeds into that
  of the surface.
* `TauCeti.AlgebraicGeometry.IsModification.subsingleton_cohomology_unit_one`: in particular it
  vanishes over an affine regular surface.
* `TauCeti.AlgebraicGeometry.isRationalSingularity_of_isRegularRing`: a regular domain of
  dimension at most two, for instance a two-dimensional regular local ring, defines a rational
  singularity.

## References

* [Stacks Project, Definition 54.8.3](https://stacks.math.columbia.edu/tag/0B4N) and
  [Lemma 54.8.7](https://stacks.math.columbia.edu/tag/0B4Q).
* J. Lipman, *Rational singularities with applications to algebraic surfaces and unique
  factorization*, Publ. Math. IHÉS 36 (1969), 195–279.
* J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of Math. (2) 107 (1978),
  151–207.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

namespace IsModification

variable {X W : Scheme.{u}}

/-- **The first cohomology of a normal modification of a regular surface embeds into that of the
surface** (Stacks, Lemma 54.8.7 (0B4Q), globally). Let `X` be a regular Noetherian integral scheme
of dimension at most two and `p : W ⟶ X` a modification from a normal scheme. Then there is an
injective additive map `H¹(W, 𝒪_W) ⟶ H¹(X, 𝒪_X)`: pullback to a tower of blowups of `X` in regular
closed points dominating `W`, whose first cohomology is that of `X`. -/
theorem exists_injective_cohomology_unit_one [IsIntegral X] [IsNoetherian X] [IsRegular X]
    (hX : topologicalKrullDim X ≤ 2) [IsNormalScheme W] (p : W ⟶ X) [IsModification p] :
    ∃ φ : Cohomology (SheafOfModules.unit W.ringCatSheaf) 1 →+
      Cohomology (SheafOfModules.unit X.ringCatSheaf) 1, Function.Injective φ := by
  have := Scheme.Birational.irreducibleSpace (birational p)
  have : IsIntegral W := isIntegral_of_irreducibleSpace_of_isReduced W
  -- `W` is a surface, so a regular point tower `T : Z ⟶ X` dominates it through `g : Z ⟶ W`.
  obtain ⟨n, Z, T, g, hT, hg⟩ := p.exists_isRegularPointTower_comp_eq_toBase hX
    ((topologicalKrullDim_le p).trans hX)
  have := hT.isRegular
  have := hT.isModification_toBase
  have : IsModification (g ≫ p) := hg ▸ inferInstance
  have := of_comp g p
  -- Pullback along `g` is injective on `H¹(𝒪)`, as `W` is normal.
  have hinj := cohomologyPullback_unit_one_injective g
  -- The tower does not change `H¹(𝒪)`, over the global functions of `X`.
  let : X.Over (Spec Γ(X, ⊤)) := ⟨X.toSpecΓ⟩
  let : Z.Over (Spec Γ(X, ⊤)) := ⟨T.toBase ≫ X.toSpecΓ⟩
  have : T.toBase.IsOver (Spec Γ(X, ⊤)) := ⟨rfl⟩
  obtain ⟨e⟩ := hT.nonempty_cohomologyLinearEquiv_trivial Γ(X, ⊤) 1
  let e' : Cohomology (InvertibleSheaf.trivial Z).obj 1 ≃+
      Cohomology (InvertibleSheaf.trivial X).obj 1 :=
    { e.symm.toEquiv with map_add' := e.symm.map_add }
  let eZ := (cohomologyAddEquivOfIso (Scheme.Modules.pullbackObjUnitIso g) 1).trans
    ((cohomologyAddEquivOfIso (InvertibleSheaf.trivialObjIsoUnit Z) 1).symm.trans
      (e'.trans (cohomologyAddEquivOfIso (InvertibleSheaf.trivialObjIsoUnit X) 1)))
  exact ⟨eZ.toAddMonoidHom.comp (g.cohomologyPullback _ 1), eZ.injective.comp hinj⟩

/-- **Normal modifications of an affine regular surface have no first cohomology.** Let `X` be an
affine regular Noetherian integral scheme of dimension at most two, for instance the spectrum of a
two-dimensional regular local ring, and `p : W ⟶ X` a modification from a normal scheme. Then
`H¹(W, 𝒪_W) = 0`. -/
theorem subsingleton_cohomology_unit_one [IsIntegral X] [IsNoetherian X] [IsRegular X] [IsAffine X]
    (hX : topologicalKrullDim X ≤ 2) [IsNormalScheme W] (p : W ⟶ X) [IsModification p] :
    Subsingleton (Cohomology (SheafOfModules.unit W.ringCatSheaf) 1) := by
  obtain ⟨φ, hφ⟩ := exists_injective_cohomology_unit_one hX p
  have := subsingleton_cohomology_succ_of_isAffine (SheafOfModules.unit X.ringCatSheaf) 0
  exact hφ.subsingleton

end IsModification

/-- A ring `A` **defines a rational singularity** if `H¹(X, 𝒪_X) = 0` for every modification
`X ⟶ Spec A` from a normal scheme (Stacks, Definition 54.8.3 (0B4N), where `A` is a normal Nagata
local domain of dimension two). -/
@[stacks 0B4N "(1)"]
def IsRationalSingularity (A : Type u) [CommRing A] : Prop :=
  ∀ (X : Scheme.{u}) [IsNormalScheme X] (f : X ⟶ Spec (.of A)) [IsModification f],
    Subsingleton (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1)

/-- **Regular points are rational singularities** (Stacks, Lemma 54.8.7 (0B4Q), for a regular
local ring of dimension two): a regular domain of dimension at most two defines a rational
singularity. A regular local ring is a domain (`TauCeti.IsRegularLocalRing.isDomain`) and a regular
ring (`TauCeti.isRegularRing_of_isRegularLocalRing`). -/
@[stacks 0B4Q]
theorem isRationalSingularity_of_isRegularRing (A : Type u) [CommRing A] [IsDomain A]
    [IsRegularRing A] (hA : ringKrullDim A ≤ 2) : IsRationalSingularity A := by
  intro X _ f _
  exact IsModification.subsingleton_cohomology_unit_one
    ((topologicalKrullDim_Spec (.of A)).trans_le hA) f

end TauCeti.AlgebraicGeometry
