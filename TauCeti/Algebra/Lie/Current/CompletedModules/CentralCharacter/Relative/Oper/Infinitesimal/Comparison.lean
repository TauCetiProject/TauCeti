/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.Action
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.Oper.Infinitesimal.Lift
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.Oper.Lift

/-!
# First-order comparison data for lifts of the critical categories of opers

Let `K` be a field of characteristic zero, and let `C_R(q)` be the critical category for `SL₂` of a
`PGL₂`-oper `q` over a local Artinian `K`-algebra `R` with residue field `K`. A relative lift
(`TauCeti.CurrentAlgebra.ArtinianOperLift`) consists of coherent equivariant functors
`C_R(q) ⥤ C_R(q')` for all gauge transformations between opers over `R`. Over the dual numbers
`R = K[ε]`, there is an explicit coherent system of this kind for the *infinitesimal* gauge
transformations, those which are the identity modulo `ε`: restriction of scalars along `1 + ε D_f`,
for derivations `D_f` of the completed enveloping algebra `Û`
(`TauCeti.CurrentAlgebra.infinitesimalOperLift`).

The definition of a relative lift does not relate the two. This file defines the data which do: a
*first-order comparison* for a relative lift `L` is an isomorphism of coherent equivariant systems
between the restriction of `L` to the infinitesimal arrows over `K[ε]` and the explicit system. It
identifies the transport of `L` along each infinitesimal arrow `f` with restriction of scalars along
`1 + ε D_f`, equivariantly for the loops of `SL₂` with coefficients in `K[ε]` and compatibly with
composition.

These are data on a given lift. It is not claimed that a lift exists, nor that a given lift has a
comparison. A comparison is also not required here to be compatible with reduction modulo `ε`, and
nothing is said about commutators over `K[ε, η]/(ε², η²)`.

## Main definitions

* `TauCeti.CurrentAlgebra.ArtinianLift.infinitesimalRestriction`: the restriction of a lift to the
  infinitesimal arrows over `K[ε]`.
* `TauCeti.CurrentAlgebra.ArtinianLift.InfinitesimalComparison`: the first-order comparisons.
* `TauCeti.CurrentAlgebra.ArtinianLift.InfinitesimalComparison.transportIso`: the resulting
  equivariant isomorphisms of transport functors.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006, §7.4, for the action of the Lie algebroid of the isomonodromy groupoid of opers
  by outer derivations.
* Edward Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103, Cambridge University Press, 2007, §10.1 and §10.3, for the conjectural
  equivalences between the categories attached to gauge equivalent opers.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TrivSqZeroExt
open TauCeti.Deformation TauCeti.ProjectiveGeneralLinear TauCeti.SpecialLinear
open scoped DualNumber LaurentSeries TensorProduct ModuleCat.Algebra

-- The coefficientwise algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

universe u

/-- **The inclusion of the infinitesimal arrows** into the groupoid of all gauge transformations
between `PGL₂`-opers over the dual numbers. -/
-- Exposed so that pulling back a family of categories along it computes its values.
@[expose] def infinitesimalOperInclusion (K : Type u) [Field K] : InfinitesimalOperGroupoid K K ⥤
    (artinianOperGroupoid K).obj (ArtinLocalAlg.dualNumbers K K) :=
  -- The groupoid over the coefficient object `dualNumbers K K` is that of `K[ε]`, by definition.
  wideSubcategoryInclusion (infinitesimalGauge K K)

/-- The inclusion sends an oper over the dual numbers to itself. -/
@[simp]
theorem infinitesimalOperInclusion_obj {K : Type u} [Field K] (p : InfinitesimalOperGroupoid K K) :
    (infinitesimalOperInclusion K).obj p = p.obj :=
  rfl

/-- The inclusion sends an infinitesimal arrow to its gauge transformation. -/
@[simp]
theorem infinitesimalOperInclusion_map {K : Type u} [Field K] {p q : InfinitesimalOperGroupoid K K}
    (f : p ⟶ q) : (infinitesimalOperInclusion K).map f = f.hom :=
  rfl

variable {K : Type u} [Field K] [CharZero K] {Φ : LinearMap.BilinForm K
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}
  {hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}
  {hΦs : Φ.IsSymm} {a : K}
  {h : (2 * a) • Φ =
    killingForm K (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}

attribute [local instance] infinitesimalOperLoopAction leftLinearInfinitesimalOperCocycleTransport

namespace ArtinianLift

/-- **The restriction of a relative lift to the infinitesimal arrows over `K[ε]`**, as an
equivariant lift of the critical categories `C(p)` with the twists by loops of `SL₂` with
coefficients in `K[ε]`. -/
def infinitesimalRestriction (L : ArtinianOperLift hΦ hΦs h) :
    EquivariantGroupoidLift (InfinitesimalOperGroupoid K K) fun p ↦
      MonoidalLeftAction.pseudofunctor (Derivation.adjointFormStabilizer K[ε]⸨X⸩ Φ)
        (relativeDiscreteCentralCharacterModules.{u}
          (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory :=
  letI M := L.val.twistLift (ArtinLocalAlg.dualNumbers K K)
  M.pullback (infinitesimalOperInclusion K)

/-- The transport functors of the restriction are those of the relative lift over the dual
numbers. -/
def infinitesimalRestrictionTransportIso (L : ArtinianOperLift hΦ hΦs h)
    {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q) :
    Iso (C := (relativeDiscreteCentralCharacterModules.{u}
          (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory ⥤
        (relativeDiscreteCentralCharacterModules.{u}
          (infinitesimalOperCharacter hΦ hΦs h q)).FullSubcategory)
      (L.infinitesimalRestriction.actionTransport f)
      ((L.val.lift (ArtinLocalAlg.dualNumbers K K)).transport
        ((infinitesimalOperInclusion K).map f)) :=
  L.val.twistLiftTransportIso (ArtinLocalAlg.dualNumbers K K) ((infinitesimalOperInclusion K).map f)

variable [Invertible (2 : K)]

/-- **First-order comparison data for a relative lift `L`**: an isomorphism of equivariant lifts
from the restriction of `L` to the infinitesimal arrows over `K[ε]` to the coherent system
`TauCeti.CurrentAlgebra.infinitesimalOperLift` of the restrictions of scalars along `1 + ε D_f`.
Every morphism of equivariant lifts is an equivalence, so there is no further condition. -/
abbrev InfinitesimalComparison (L : ArtinianOperLift hΦ hΦs h) : Type _ :=
  L.infinitesimalRestriction.Hom (infinitesimalOperLift.{u} hΦ hΦs h)

namespace InfinitesimalComparison

variable {L : ArtinianOperLift hΦ hΦs h} (φ : InfinitesimalComparison L)
  {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q)

/-- **A first-order comparison identifies the transport of the lift along an infinitesimal arrow `f`
with restriction of scalars along `1 + ε D_f`.** -/
def transportIso : L.infinitesimalRestriction.actionTransport f ≅
    ((infinitesimalOperCocycle hΦ hΦs h).transport.{u} f).functor :=
  φ.actionTransportIso f ≪≫ infinitesimalOperLiftTransportIso hΦ hΦs h f

/-- The identification of the transport functors is equivariant for the loops of `SL₂` with
coefficients in `K[ε]`. -/
instance isLeftLinear_transportIso_hom : NatTrans.IsLeftLinear (transportIso φ f).hom
    (Discrete (Derivation.adjointFormStabilizer K[ε]⸨X⸩ Φ)) :=
  .comp (φ.actionTransportIso f).hom (infinitesimalOperLiftTransportIso hΦ hΦs h f).hom

end InfinitesimalComparison

end ArtinianLift

end TauCeti.CurrentAlgebra
