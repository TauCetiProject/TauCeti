/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.StrictSegal
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Cartesian.HomotopyCategory

/-!
# Gluing cartesian diagrams with ordinary targets

For an ordinary category with pullbacks and two admissible classes of arrows
giving factorizations, restriction along the diagonal comparison of the cartesian
nerve gives an isomorphism of function complexes into a strict Segal simplicial set.
This includes the nerve of every ordinary target category in the given universe.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Corollary 0.2, for ordinary targets.
-/

open CategoryTheory MonoidalClosed SSet

universe u v

namespace TauCeti

variable (C : Type u) [Category.{v} C] [Limits.HasPullbacks C] (E₁ E₂ : MorphismProperty C)
  [E₁.ContainsIdentities] [E₂.ContainsIdentities]
  [E₁.IsStableUnderBaseChange] [E₂.IsStableUnderBaseChange]
  (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
  (h₂ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₂ p → (E₂ (q ≫ p) ↔ E₂ q))
  (hfac : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    ∃ (Z : C) (q : X ⟶ Z) (p : Z ⟶ Y), E₂ q ∧ E₁ p ∧ q ≫ p = f)
  (Q : SSet.{max u v}) [Q.IsStrictSegal]

include h₁ h₂ hfac

/-- The comparison induces an isomorphism on function complexes into every strict
Segal simplicial set. -/
public theorem cartesianNerveToNerve_isIso_pre_app_of_isStrictSegal :
    IsIso ((pre (cartesianNerveToNerve C E₁ E₂)).app Q) := by
  have := cartesianNerveToNerve_isIso_hoFunctor_map C E₁ E₂ h₁ h₂ hfac
  exact isIso_pre_app_of_isIso_hoFunctor_map _ _

/-- The gluing equivalence on homotopy categories of diagrams for ordinary targets. -/
public theorem cartesianNerveToNerve_isEquivalence_hoFunctor_of_isStrictSegal :
    (hoFunctor.map ((pre (cartesianNerveToNerve C E₁ E₂)).app Q)).toFunctor.IsEquivalence := by
  have := cartesianNerveToNerve_isIso_pre_app_of_isStrictSegal C E₁ E₂ h₁ h₂ hfac Q
  exact (Cat.equivOfIso (asIso (hoFunctor.map
    ((pre (cartesianNerveToNerve C E₁ E₂)).app Q)))).isEquivalence_functor

end TauCeti
