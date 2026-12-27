/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Blowup.Tower.Domination
import TauCeti.AlgebraicGeometry.Blowup.Tower.RegularPoint
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Cohomology
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Rational singularities

A Noetherian local normal domain `A` of dimension two *defines a rational singularity* if every
normal modification `X ⟶ Spec A` has `H¹(X, 𝒪_X) = 0` (Stacks, Definition 54.8.3 (0B4N)). In
Lipman's resolution of two-dimensional schemes by normalized blowups, the singularities are first
made rational, then Gorenstein, hence rational double points, which are then resolved by
blowups; the starting point of the rational stage is that regular points are rational.

This file proves that: a regular local ring of dimension two defines a rational singularity
(`TauCeti.IsRegularLocalRing.isRationalSingularity`, Stacks, Lemma 54.8.7 (0B4Q)). It follows
from a global statement about regular surfaces. Let `X` be a regular Noetherian integral scheme
of dimension at most two and `p : W ⟶ X` a modification from a normal scheme. Then `H¹(W, 𝒪_W)`
embeds into `H¹(X, 𝒪_X)`
(`TauCeti.AlgebraicGeometry.IsModification.exists_injective_cohomology_one_of_isRegular`). Indeed:

* `W` is again of dimension at most two
  (`TauCeti.AlgebraicGeometry.IsModification.topologicalKrullDim_le`), so by Zariski it is
  dominated, `g ≫ p = T.toBase`, by a tower `T` of blowups of `X` in regular closed points
  (`AlgebraicGeometry.Scheme.Hom.exists_isRegularPointTower_comp_eq_toBase`);
* `g` is a modification of the normal integral scheme `W` from the regular scheme at the top of
  the tower, so pullback along `g` is injective on `H¹(𝒪)`
  (`TauCeti.AlgebraicGeometry.IsModification.cohomologyPullback_unit_one_injective`);
* each blowup in a regular closed point of a surface has `𝒪 ≅ π_* 𝒪` and no higher direct images
  of `𝒪`, so the tower does not change `H¹(𝒪)`
  (`BlowupTower.IsRegularPointTower.nonempty_cohomologyLinearEquiv_trivial`).

For `X = Spec A` affine, `H¹(X, 𝒪_X) = 0` by Serre's vanishing theorem.

## Main definitions

* `TauCeti.IsRationalSingularity A`: the Noetherian local normal domain `A` of dimension two
  defines a rational singularity.

## Main results

* `TauCeti.AlgebraicGeometry.IsModification.exists_injective_cohomology_one_of_isRegular`: the
  first cohomology of the structure sheaf of a normal modification of a regular surface embeds into
  that of the surface.
* `TauCeti.AlgebraicGeometry.IsModification.subsingleton_cohomology_one_of_isRegular`: in
  particular it vanishes when that of the surface does.
* `TauCeti.IsRegularLocalRing.isRationalSingularity`: a regular local ring of dimension two defines
  a rational singularity.
* `TauCeti.IsRationalSingularity.of_ringEquiv`: defining a rational singularity is invariant under
  ring isomorphism.

## References

* [The Stacks Project, Section 54.8](https://stacks.math.columbia.edu/tag/0AXE), Definition 54.8.3
  (0B4N) and Lemma 54.8.7 (0B4Q).
* J. Lipman, *Rational singularities, with applications to algebraic surfaces and unique
  factorization*, Publ. Math. IHÉS 36 (1969), 195–279.
* J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of Math. (2) 107 (1978),
  151–207.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.IsModification

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X W : Scheme.{u}}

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
  -- Only the additive structure is used, so the base-ring linear structure is forgotten by hand:
  -- `LinearEquiv.toAddEquiv` would also find the `ULift ℤ`-action through `ℤ`.
  let e : Cohomology (InvertibleSheaf.trivial X).obj 1 ≃+
      Cohomology (InvertibleSheaf.trivial Z).obj 1 :=
    { toEquiv := he.some.toEquiv, map_add' := he.some.map_add' }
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

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti

/-- A Noetherian local normal domain `A` of dimension two **defines a rational singularity** if
every modification `X ⟶ Spec A` from a normal scheme has `H¹(X, 𝒪_X) = 0` (Stacks, Definition
54.8.3 (0B4N)). Stacks also assumes `A` Nagata; this is a hypothesis of the results about
rational singularities rather than part of the notion, and it is not imposed here. -/
@[stacks 0B4N "without the Nagata hypothesis"]
class IsRationalSingularity (A : Type u) [CommRing A] : Prop
    extends IsLocalRing A, IsNoetherianRing A, IsDomain A, IsIntegrallyClosed A where
  /-- The local ring has dimension two. -/
  ringKrullDim_eq_two : ringKrullDim A = 2
  /-- Every normal modification of `Spec A` has no first cohomology of the structure sheaf. -/
  subsingleton_cohomology_one (X : Scheme.{u}) [IsNormalScheme X] (f : X ⟶ Spec (.of A))
    [IsModification f] : Subsingleton (Cohomology (InvertibleSheaf.trivial X).obj 1)

/-- Defining a rational singularity is invariant under ring isomorphism. -/
theorem IsRationalSingularity.of_ringEquiv {A B : Type u} [CommRing A] [CommRing B]
    [IsRationalSingularity A] (e : A ≃+* B) : IsRationalSingularity B :=
  have := e.isLocalRing
  have := isNoetherianRing_of_ringEquiv A e
  have := e.symm.toMulEquiv.isDomain A
  have : IsIntegrallyClosed B := .of_equiv e
  { ringKrullDim_eq_two := (ringKrullDim_eq_of_ringEquiv e).symm.trans ringKrullDim_eq_two
    subsingleton_cohomology_one X _ f _ :=
      subsingleton_cohomology_one X (f ≫ Spec.map e.toCommRingCatIso.hom) }

namespace IsRegularLocalRing

variable (A : Type u) [CommRing A] [IsRegularLocalRing A]

/-- **A regular local ring of dimension two defines a rational singularity** (Stacks, Lemma
54.8.7 (0B4Q)). -/
@[stacks 0B4Q "without the Nagata hypothesis, which the proof does not use"]
theorem isRationalSingularity (h : ringKrullDim A = 2) : IsRationalSingularity A where
  ringKrullDim_eq_two := h
  subsingleton_cohomology_one _ _ f _ :=
    IsModification.subsingleton_cohomology_one_of_isRegular
      ((topologicalKrullDim_Spec (.of A)).trans h).le f

end IsRegularLocalRing

end TauCeti
