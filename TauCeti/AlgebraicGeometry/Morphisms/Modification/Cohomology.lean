/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Leray
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Blowup.Tower.Domination
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Contraction

/-!
# First cohomology of the structure sheaf along modifications

Let `X` be a normal integral scheme and `g : Y ⟶ X` a modification from a reduced scheme. Then
`𝒪_X ≅ g_* 𝒪_Y` (`TauCeti.AlgebraicGeometry.IsModification.isContraction`), so pullback
`H¹(X, 𝒪_X) ⟶ H¹(Y, g^* 𝒪_X) ≅ H¹(Y, 𝒪_Y)` is injective
(`TauCeti.AlgebraicGeometry.IsModification.cohomologyPullback_unit_one_injective`), by
`AlgebraicGeometry.Scheme.Hom.cohomologyPullback_unit_one_injective`. This is the monotonicity on
which Lipman's resolution of two-dimensional schemes rests: the first cohomology of the structure
sheaf can only grow along modifications with reduced source of a normal surface.

Over a regular surface it cannot grow at all. Let `X` be a regular Noetherian integral scheme of
dimension at most two and `p : W ⟶ X` a modification from a normal scheme. Then `W` is dominated
by a tower of blowups of `X` in regular closed points
(`AlgebraicGeometry.Scheme.Hom.exists_isRegularPointTower_comp_eq_toBase`), which does not change
`H¹(𝒪)`, and pullback to the top of the tower is injective on `H¹(W, 𝒪_W)` by the above. Hence
`H¹(W, 𝒪_W)` embeds into `H¹(X, 𝒪_X)`
(`TauCeti.AlgebraicGeometry.IsModification.exists_injective_cohomology_one_of_isRegular`). This
is how regular local rings of dimension two are shown to define rational singularities.

## Main results

* `TauCeti.AlgebraicGeometry.IsModification.cohomologyPullback_unit_one_injective`: pullback is
  injective on the first cohomology of the structure sheaf along a modification with reduced
  source of a normal integral scheme.
* `TauCeti.AlgebraicGeometry.IsModification.exists_injective_cohomology_one_of_isRegular`: the
  first cohomology of the structure sheaf of a normal modification of a regular surface embeds into
  that of the surface.
* `TauCeti.AlgebraicGeometry.IsModification.subsingleton_cohomology_one_of_isRegular`: in
  particular it vanishes when that of the surface does.

## References

* J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of Math. (2) 107 (1978),
  151–207.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.IsModification

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X Y W : Scheme.{u}}

/-- **The first cohomology of the structure sheaf grows along modifications of a normal integral
scheme.** If `X` is a normal integral scheme and `g : Y ⟶ X` is a modification from a reduced
scheme, then `𝒪_X ≅ g_* 𝒪_Y` (`TauCeti.AlgebraicGeometry.IsModification.isContraction`), so
pullback `H¹(X, 𝒪_X) ⟶ H¹(Y, g^* 𝒪_X) ≅ H¹(Y, 𝒪_Y)` is injective. -/
theorem cohomologyPullback_unit_one_injective [IsReduced Y] [IsIntegral X] [IsNormalScheme X]
    (g : Y ⟶ X) [IsModification g] :
    Function.Injective (g.cohomologyPullback (SheafOfModules.unit X.ringCatSheaf) 1) :=
  have := isContraction g
  g.cohomologyPullback_unit_one_injective fun _ ↦ inferInstance

/-- **The first cohomology of the structure sheaf of a normal modification of a regular surface
embeds into that of the surface.** Let `X` be a regular Noetherian integral scheme of dimension at
most two and `p : W ⟶ X` a modification from a normal scheme. Then there is an injective
homomorphism `H¹(W, 𝒪_W) →+ H¹(X, 𝒪_X)`. -/
theorem exists_injective_cohomology_one_of_isRegular [IsIntegral X] [IsNoetherian X]
    [IsRegular X] (hX : topologicalKrullDim X ≤ 2) [IsNormalScheme W] (p : W ⟶ X)
    [IsModification p] :
    ∃ φ : Cohomology (InvertibleSheaf.trivial W).obj 1 →+
      Cohomology (InvertibleSheaf.trivial X).obj 1, Function.Injective φ := by
  have := Scheme.Birational.irreducibleSpace (birational p)
  have : IsIntegral W := isIntegral_of_irreducibleSpace_of_isReduced W
  -- A tower of point blowups of `X` dominates `W`.
  obtain ⟨n, Z, T, g, hT, hg⟩ := p.exists_isRegularPointTower_comp_eq_toBase hX
  have := hT.isRegular
  have := hT.isModification_toBase
  have : IsModification (g ≫ p) := by rw [hg]; infer_instance
  have : IsModification g := of_comp g p
  -- The tower does not change `H¹(𝒪)`.
  let _ : X.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from X⟩
  let _ : Z.Over (Spec (.of (ULift.{u} ℤ))) := ⟨T.toBase ≫ specULiftZIsTerminal.from X⟩
  have : T.toBase.IsOver (Spec (.of (ULift.{u} ℤ))) := ⟨rfl⟩
  have he := hT.nonempty_cohomologyLinearEquiv_trivial (ULift.{u} ℤ) 1
  -- Only the additive structure of the linear equivalence is used.
  let e : Cohomology (InvertibleSheaf.trivial X).obj 1 ≃+
      Cohomology (InvertibleSheaf.trivial Z).obj 1 := he.some
  -- Pull back along `g`, which is injective on `H¹(𝒪_W)`.
  refine ⟨e.symm.toAddMonoidHom.comp
    ((AlgebraicGeometry.Scheme.Modules.cohomologyAddEquivOfIso
      (AlgebraicGeometry.Scheme.Modules.pullbackObjUnitIso g ≪≫
        (InvertibleSheaf.trivialObjIsoUnit Z).symm) 1).toAddMonoidHom.comp
    ((g.cohomologyPullback (SheafOfModules.unit W.ringCatSheaf) 1).comp
      (AlgebraicGeometry.Scheme.Modules.cohomologyAddEquivOfIso
        (InvertibleSheaf.trivialObjIsoUnit W) 1).toAddMonoidHom)), ?_⟩
  exact e.symm.injective.comp ((AddEquiv.injective _).comp
    ((cohomologyPullback_unit_one_injective g).comp (AddEquiv.injective _)))

/-- **A normal modification of a regular surface without `H¹(𝒪)` has no `H¹(𝒪)`.** Let `X` be a
regular Noetherian integral scheme of dimension at most two with `H¹(X, 𝒪_X) = 0`, for instance an
affine one, and `p : W ⟶ X` a modification from a normal scheme. Then `H¹(W, 𝒪_W) = 0`. -/
theorem subsingleton_cohomology_one_of_isRegular [IsIntegral X] [IsNoetherian X] [IsRegular X]
    (hX : topologicalKrullDim X ≤ 2) [Subsingleton (Cohomology (InvertibleSheaf.trivial X).obj 1)]
    [IsNormalScheme W] (p : W ⟶ X) [IsModification p] :
    Subsingleton (Cohomology (InvertibleSheaf.trivial W).obj 1) :=
  have ⟨_, hφ⟩ := exists_injective_cohomology_one_of_isRegular hX p
  hφ.subsingleton

end TauCeti.AlgebraicGeometry.IsModification
