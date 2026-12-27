/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Action
public import TauCeti.Algebra.Lie.Current.AdjointLift.Enveloping
public import TauCeti.Algebra.Subalgebra.Center.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Linear
public import TauCeti.CategoryTheory.Monoidal.Action.Pseudofunctor.Basic

/-!
# Linear equivariant lifts of the affine character fibers

Let `G` be an affine group over a commutative ring `k`, with finite projective cotangent space and
Lie algebra `𝔤`, let `Û` be the completed enveloping algebra of the residue central extension of
`𝔤((t))` for an invariant symmetric form `Φ` and a central value `a`, and let `Z` be its center. Let
`χ₀ : Z → k` be a character which the loops preserving `Φ` leave invariant, for instance any
character if these loops fix `Z` (`Subalgebra.comp_centerCongr_symm_of_forall_apply_eq`). Then the
loops act by twists on the category `C(χ₀)` of discrete `Û`-modules with central character `χ₀`.

Let `Γ₀` be a category with invariant characters `χ₀ p : Z → k`, for `p` in `Γ₀`. This file defines
the type of coherent systems of `k`-linear functors `C(χ₀ p) ⥤ C(χ₀ q)`, equivariant for the loops,
for the arrows `p ⟶ q` of `Γ₀`. In the local geometric Langlands correspondence `Γ₀` is the groupoid
of opers on the punctured disc whose arrows are the isomorphisms of the underlying local systems,
and it is conjectured that such a system exists at the critical level. None is constructed here, and
none is asserted to exist.

## Main definitions

* `TauCeti.CurrentAlgebra.loopCharacterAction`: the action of the loops on the discrete `Û`-modules
  with a given central character.
* `TauCeti.CurrentAlgebra.PointLift`: the type of linear equivariant lifts of the character fibers.

## References

* Edward Frenkel, *Langlands Correspondence for Loop Groups* (2007), §10.1, Conjecture 10.1.2, and
  §10.3, Conjecture 10.3.10, for the conjectural equivalences between the categories attached to
  isomorphic local systems.
-/

public section

noncomputable section

open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction
open TauCeti.UniversalEnvelopingAlgebra
open scoped LaurentSeries ModuleCat.Algebra

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

universe w v u v₁ u₁

variable {k : Type w} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]
  [Module.Projective k (Bialgebra.CotangentSpace k H)]
  {Φ : LinearMap.BilinForm k (Module.Dual k (Bialgebra.CotangentSpace k H))}
  (hΦ : Φ.lieInvariant (Module.Dual k (Bialgebra.CotangentSpace k H)))
  (hΦs : Φ.IsSymm) (a : k)

/-- **The loop action on a character fiber.** The action by twists of the loops over `k` which
preserve `Φ` on the discrete modules over the completed enveloping algebra with central character
`χ₀`, as a pseudofunctor. The hypothesis `hχ₀` says that the loops preserve `χ₀`. -/
abbrev loopCharacterAction
    (χ₀ : Subalgebra.center k (CompletedEnveloping Φ hΦ hΦs a) →ₐ[k] k)
    (hχ₀ : ∀ g : Derivation.adjointFormStabilizer k⸨X⸩ Φ, χ₀.comp (Subalgebra.centerCongr
      ((loopMaurerCartanAction k H Φ).completedEnvelopingAut hΦ hΦs a g).symm).toAlgHom = χ₀) :
    LocallyDiscrete (SingleObj (Derivation.adjointFormStabilizer k⸨X⸩ Φ)) ⥤ᵖ
      Cat.{u, max (u + 1) v w} :=
  letI := ((loopMaurerCartanAction k H Φ).completedEnvelopingAut hΦ hΦs
    a).discreteCentralCharacterMonoidalLeftAction.{u} χ₀
      ((loopMaurerCartanAction k H Φ).continuous_completedEnvelopingAut_symm hΦ hΦs a) hχ₀
  pseudofunctor _ (discreteCentralCharacterModules.{u} χ₀).FullSubcategory

variable {Γ₀ : Type u₁} [Category.{v₁} Γ₀]
  (χ₀ : Γ₀ → (Subalgebra.center k (CompletedEnveloping Φ hΦ hΦs a) →ₐ[k] k))
  (hχ₀ : ∀ p (g : Derivation.adjointFormStabilizer k⸨X⸩ Φ), (χ₀ p).comp (Subalgebra.centerCongr
    ((loopMaurerCartanAction k H Φ).completedEnvelopingAut hΦ hΦs a g).symm).toAlgHom = χ₀ p)

/-- The categories of the loop action on the character fibers are preadditive, as full subcategories
of modules. -/
instance preadditiveFiberLoopCharacterAction (p : Γ₀) :
    Preadditive (EquivariantGroupoidLift.fiber
      (fun p ↦ loopCharacterAction hΦ hΦs a (χ₀ p) (hχ₀ p)) p) :=
  inferInstanceAs (Preadditive (discreteCentralCharacterModules.{u} (χ₀ p)).FullSubcategory)

/-- The categories of the loop action on the character fibers are `k`-linear, as full subcategories
of modules. -/
instance linearFiberLoopCharacterAction (p : Γ₀) :
    CategoryTheory.Linear k (EquivariantGroupoidLift.fiber
      (fun p ↦ loopCharacterAction hΦ hΦs a (χ₀ p) (hχ₀ p)) p) :=
  inferInstanceAs
    (CategoryTheory.Linear k (discreteCentralCharacterModules.{u} (χ₀ p)).FullSubcategory)

/-- **Linear lifts of the character fibers.** For a category `Γ₀` with characters `χ₀ p : Z → k` of
the center which the loops preserve, the coherent systems of `k`-linear functors, equivariant for
the loops, between the categories of discrete modules with central characters `χ₀ p` and `χ₀ q`, for
the arrows `p ⟶ q` of `Γ₀`. -/
abbrev PointLift : Type _ :=
  {L : EquivariantGroupoidLift Γ₀ fun p ↦ loopCharacterAction hΦ hΦs a (χ₀ p) (hχ₀ p) //
    L.IsLinear k}

end TauCeti.CurrentAlgebra
