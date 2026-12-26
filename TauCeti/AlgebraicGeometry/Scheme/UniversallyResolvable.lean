/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.PAlteration
public import TauCeti.AlgebraicGeometry.Morphisms.Projective.Basic
public import TauCeti.AlgebraicGeometry.NormalCrossings.Support
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.Topology.Sober

/-!
# Universal resolvability

Let `P` be a set of prime numbers and `W` a class of morphisms of schemes. A scheme `X` is
*universally `P`-resolvable by `W`-morphisms* if every noetherian alteration `Y ⟶ X`
(`AlgebraicGeometry.Scheme.Hom.IsNoetherianAlteration`) can be resolved, with any prescribed
closed nowhere dense `Z ⊆ Y` as boundary, by a `P`-alteration in `W`: there is a `P`-alteration
`f : Y' ⟶ Y` (`AlgebraicGeometry.Scheme.Hom.IsPAlteration`) satisfying `W` whose source `Y'` is
regular and under which `f ⁻¹ Z` is a strict normal crossings support
(`AlgebraicGeometry.Scheme.IsSNCSupport`).

This is the hypothesis on the base in Temkin's and Gabber's desingularization theorems by
prime-to-`ℓ` alterations: one first resolves the base, and then the morphism. The class `W`
records the kind of resolving alterations allowed.

* `W = @TauCeti.AlgebraicGeometry.IsProjective` gives universal `P`-resolvability in the
  projective sense of Illusie–Laszlo–Orgogozo.
* `W = ⊤` gives universal `P`-resolvability in the proper sense of Temkin, since a `P`-alteration
  is already proper.
* Intersecting either with the separable alterations
  (`AlgebraicGeometry.Scheme.separableAlterations`) gives universal separable `P`-resolvability:
  `W = @TauCeti.AlgebraicGeometry.IsProjective ⊓ AlgebraicGeometry.Scheme.separableAlterations`
  in the projective sense, and `W = AlgebraicGeometry.Scheme.separableAlterations` in the proper
  sense.

For `P = ∅` every resolving alteration has generic degree one, and the scheme is called
*universally resolvable*. The notion is monotone in `W` and in `P`
(`AlgebraicGeometry.Scheme.IsUniversallyPResolvable.mono`), so for instance the projective sense
implies the proper one and universal resolvability implies universal `P`-resolvability for every
`P`. Since noetherian alterations compose, it passes to every noetherian alteration of `X`.

A scheme with discrete underlying space, such as the spectrum of a field or of an Artinian ring,
or the empty scheme, is universally `P`-resolvable by every class `W` containing the thickenings.
A noetherian alteration `Y` of it is again discrete, so its only nowhere dense closed subset is
empty, and the reduction `Y_red ⟶ Y` is a resolution: a reduced discrete scheme is regular.

## Main definitions

* `AlgebraicGeometry.Scheme.IsUniversallyPResolvable W P X`: every noetherian alteration of `X`
  with a closed nowhere dense boundary has a resolution by a `P`-alteration in `W` from a regular
  scheme under which the boundary becomes a strict normal crossings support.

## Main results

* `AlgebraicGeometry.Scheme.IsUniversallyPResolvable.mono`: enlarging `W` or `P` preserves
  universal `P`-resolvability.
* `AlgebraicGeometry.Scheme.IsUniversallyPResolvable.of_isNoetherianAlteration`: a noetherian
  alteration of a universally `P`-resolvable scheme is universally `P`-resolvable.
* `AlgebraicGeometry.Scheme.isUniversallyPResolvable_of_discreteTopology`: a scheme with discrete
  underlying space is universally `P`-resolvable by every class of morphisms containing the
  thickenings.
* `AlgebraicGeometry.Scheme.isUniversallyPResolvable_projective_separable_of_discreteTopology`:
  in particular such a scheme, for instance the spectrum of a field, is universally resolvable by
  projective separable alterations.

## References

* M. Temkin, *Tame distillation and desingularization by p-alterations*, Ann. of Math. 186
  (2017), §4.1.4.
* L. Illusie, Y. Laszlo, F. Orgogozo (eds.), *Travaux de Gabber sur l'uniformisation locale et la
  cohomologie étale des schémas quasi-excellents*, Astérisque 363–364 (2014), Exposé X, §3.3.3
  and Remark 3.3.4.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable {W W' : MorphismProperty Scheme.{u}} {P P' : Set ℕ} {X X' : Scheme.{u}}

/-- A scheme `X` is *universally `P`-resolvable by `W`-morphisms*, for a set `P` of prime numbers
and a class `W` of morphisms of schemes, if for every noetherian alteration `g : Y ⟶ X` and every
closed nowhere dense subset `Z ⊆ Y` there is a `P`-alteration `f : Y' ⟶ Y` in `W` with `Y'`
regular and `f ⁻¹ Z` a strict normal crossings support.

For `W` the projective morphisms this is universal `P`-resolvability in the sense of
Illusie–Laszlo–Orgogozo (Exposé X, §3.3.3); for `W = ⊤` it is the proper sense of Temkin
(§4.1.4). -/
def IsUniversallyPResolvable (W : MorphismProperty Scheme.{u}) (P : Set ℕ) (X : Scheme.{u}) :
    Prop :=
  ∀ ⦃Y : Scheme.{u}⦄ (g : Y ⟶ X), g.IsNoetherianAlteration → ∀ Z : Set Y, IsClosed Z →
    IsNowhereDense Z → ∃ (Y' : Scheme.{u}) (f : Y' ⟶ Y), W f ∧ f.IsPAlteration P ∧
      IsRegular Y' ∧ Y'.IsSNCSupport (f ⁻¹' Z)

/-- A scheme is universally `P`-resolvable by `W`-morphisms when every noetherian alteration of
it, with any closed nowhere dense boundary, has a `P`-alteration in `W` from a regular scheme
under which the boundary becomes a strict normal crossings support. -/
theorem isUniversallyPResolvable_iff :
    X.IsUniversallyPResolvable W P ↔
      ∀ ⦃Y : Scheme.{u}⦄ (g : Y ⟶ X), g.IsNoetherianAlteration → ∀ Z : Set Y, IsClosed Z →
        IsNowhereDense Z → ∃ (Y' : Scheme.{u}) (f : Y' ⟶ Y), W f ∧ f.IsPAlteration P ∧
          IsRegular Y' ∧ Y'.IsSNCSupport (f ⁻¹' Z) :=
  Iff.rfl

namespace IsUniversallyPResolvable

/-- **Monotonicity.** Allowing more resolving morphisms or more primes in their generic degrees
preserves universal resolvability. In particular the projective sense implies the proper sense
(`W ≤ ⊤`), and universal resolvability (`P = ∅`) implies universal `P`-resolvability for every
`P`. -/
theorem mono (hW : W ≤ W') (hP : P ⊆ P') (h : X.IsUniversallyPResolvable W P) :
    X.IsUniversallyPResolvable W' P' := by
  intro Y g hg Z hZ hZ'
  obtain ⟨Y', f, hWf, hf, hY', hfZ⟩ := h g hg Z hZ hZ'
  exact ⟨Y', f, hW _ hWf, hf.mono hP, hY', hfZ⟩

/-- **Stability under alteration.** A noetherian alteration of a universally `P`-resolvable scheme
is universally `P`-resolvable: its own noetherian alterations are noetherian alterations of the
original scheme. -/
theorem of_isNoetherianAlteration (h : X.IsUniversallyPResolvable W P) (f : X' ⟶ X)
    (hf : f.IsNoetherianAlteration) : X'.IsUniversallyPResolvable W P :=
  fun _ g hg ↦ h (g ≫ f) (hf.comp hg)

end IsUniversallyPResolvable

/-- **Discrete schemes are universally resolvable.** A scheme whose underlying space is discrete,
such as a locally Artinian scheme (for instance the spectrum of a field or the empty scheme), is
universally `P`-resolvable by every class `W` of morphisms containing the thickenings, for every
`P`.

A noetherian alteration `Y` of it has finite fibres, so it is again discrete: its only closed
nowhere dense subset is empty, and the reduction `Y_red ⟶ Y` is a resolution, since a reduced
discrete scheme is locally Artinian and hence regular. -/
theorem isUniversallyPResolvable_of_discreteTopology [DiscreteTopology X]
    (hW : ∀ ⦃Y' Y : Scheme.{u}⦄ (f : Y' ⟶ Y) [IsThickening f], W f) (P : Set ℕ) :
    X.IsUniversallyPResolvable W P := by
  intro Y g hg Z _ hZ
  have := hg.isProper
  -- Every point of the discrete space `X` is the generic point of a component, so the fibres of
  -- `g` are finite and discrete, and `Y` is discrete.
  have hfin := g.isFiniteOverGenericPoints_iff_forall_finite_preimage_singleton.mp
    hg.isFiniteOverGenericPoints
  have : LocallyQuasiFinite g := .of_finite_preimage_singleton g fun x ↦
    hfin x <| TauCeti.mem_genericPoints_iff.mpr fun _ hy ↦ hy.eq
  have : DiscreteTopology Y :=
    isDiscrete_univ_iff.mp (g.isDiscrete_preimage (isDiscrete_univ_iff.mpr inferInstance))
  obtain rfl : Z = ∅ := by
    rwa [IsNowhereDense, closure_discrete, interior_eq_iff_isOpen.mpr (isOpen_discrete Z)] at hZ
  have : DiscreteTopology Y.nilradical.subscheme :=
    Y.nilradical.subschemeι.isEmbedding.discreteTopology
  exact ⟨_, Y.nilradical.subschemeι, hW _, Hom.isPAlteration_of_isThickening _ P,
    inferInstance, by simp⟩

/-- A scheme with discrete underlying space, such as the spectrum of a field, is universally
resolvable in the strongest sense: by projective separable alterations of generic degree one. -/
theorem isUniversallyPResolvable_projective_separable_of_discreteTopology [DiscreteTopology X] :
    X.IsUniversallyPResolvable
      ((@IsProjective.{u} : MorphismProperty Scheme.{u}) ⊓ separableAlterations) ∅ :=
  isUniversallyPResolvable_of_discreteTopology (fun _ _ f _ ↦
    ⟨inferInstance, (separableAlterations_iff f).mpr <|
      Hom.isSeparableAlteration_of_isPAlteration_empty (Hom.isPAlteration_of_isThickening f ∅)⟩) ∅

end AlgebraicGeometry.Scheme
