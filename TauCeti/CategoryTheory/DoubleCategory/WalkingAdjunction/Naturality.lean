/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Represented
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.TwoCategory.Represented

/-!
# Naturality of the represented walking-adjunction correspondence

The correspondence between specified adjunctions in a represented generator bicategory
and generator-preserving strict functors from the walking adjunction is natural in
representation-preserving implicit 2-functors. Extending a mapped adjunction equals
postcomposing its universal extension, as an equality of complete implicit 2-functors.
The inverse correspondence commutes with postcomposition as well, retaining the
specified unit and counit rather than only the two adjoints.

Only horizontal representations are used. In particular, these results apply to
implicit 2-categories with empty vertical generating quiver, without requiring a
vertical representation or strictness of either generator bicategory.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Proposition 2.7.

Use `representedAdjunctionEquiv_comp` to rewrite the extension of an adjunction
followed by postcomposition as the extension of the mapped adjunction. This rule
simplifies before its arguments, so it also applies to composite represented functors.
Use `representedAdjunctionEquiv_symm_comp` explicitly to recover an adjunction after
postcomposition; leaving this direction out of simp preserves equivalence cancellation.
-/

public section

universe s₁ s₂ u₁ u₂ h₁ h₂

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory StrictDoubleCategory

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {D₁ : ImplicitTwoCategory.{s₁} O₁ H₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {D₂ : ImplicitTwoCategory.{s₂} O₂ H₂}
  {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}

/-- Extending a specified generator adjunction commutes with postcomposition by a
representation-preserving implicit 2-functor. This is equality on the full functors,
including the images of the generating unit and counit. -/
@[simp↓]
theorem representedAdjunctionEquiv_comp (F : RepresentedImplicitTwoFunctor R₁ R₂)
    (d : Σ a b : R₁.GeneratorBicategory, Adj.Hom a b) :
    (representedAdjunctionEquiv R₁ d).comp F.toImplicitTwoFunctor =
      representedAdjunctionEquiv R₂
        ⟨F.generatorPseudofunctor.obj d.1, F.generatorPseudofunctor.obj d.2.1,
          Adj.Hom.mk (F.generatorPseudofunctor.mapAdjunction d.2.2.adj)⟩ := by
  simp only [representedAdjunctionEquiv, Equiv.trans_apply, implicitAdjunctionEquiv_comp]
  apply congrArg (implicitAdjunctionEquiv D₂)
  refine HorizontalSingletonAdjunction.ext ?_ ?_ ?_ ?_ ?_
  · simp only [ImplicitTwoFunctor.mapSingletonAdjunction_src,
      HorizontalRepresentation.singletonAdjunctionBundleEquiv_apply_src,
      F.preserves.generatorPseudofunctor_obj]
  · simp only [ImplicitTwoFunctor.mapSingletonAdjunction_dst,
      HorizontalRepresentation.singletonAdjunctionBundleEquiv_apply_dst,
      F.preserves.generatorPseudofunctor_obj]
  · simp only [ImplicitTwoFunctor.mapSingletonAdjunction_left,
      HorizontalRepresentation.singletonAdjunctionBundleEquiv_apply_left,
      F.preserves.generatorPseudofunctor_map]
    rfl
  · simp only [ImplicitTwoFunctor.mapSingletonAdjunction_right,
      HorizontalRepresentation.singletonAdjunctionBundleEquiv_apply_right,
      F.preserves.generatorPseudofunctor_map]
    rfl
  · exact (F.toImplicitTwoFunctor.mapSingletonAdjunction_adj_heq
      (R₁.singletonAdjunctionBundleEquiv d)).trans
        (F.mapAdjunction_singletonAdjunctionEquiv_symm_heq d.2.2.adj)

/-- Recovering the specified generator adjunction from a walking-adjunction functor
commutes with postcomposition. Equality includes the unit and counit data. -/
theorem representedAdjunctionEquiv_symm_comp (F : RepresentedImplicitTwoFunctor R₁ R₂)
    (K : ImplicitTwoFunctor implicitTwoCategory D₁) :
    (representedAdjunctionEquiv R₂).symm (K.comp F.toImplicitTwoFunctor) =
      ⟨F.generatorPseudofunctor.obj ((representedAdjunctionEquiv R₁).symm K).1,
        F.generatorPseudofunctor.obj ((representedAdjunctionEquiv R₁).symm K).2.1,
        Adj.Hom.mk (F.generatorPseudofunctor.mapAdjunction
          ((representedAdjunctionEquiv R₁).symm K).2.2.adj)⟩ := by
  apply (representedAdjunctionEquiv R₂).injective
  rw [Equiv.apply_symm_apply, ← representedAdjunctionEquiv_comp, Equiv.apply_symm_apply]

end TauCeti.WalkingAdjunction
