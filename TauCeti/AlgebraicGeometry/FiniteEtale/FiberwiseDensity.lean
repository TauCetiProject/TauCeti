/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Fibers.Density
public import TauCeti.AlgebraicGeometry.FiniteEtale.MorphismProperty

/-!
# Uniqueness of extension across a fibrewise nowhere dense subset

For a family of schemes, restriction away from a closed subset nowhere dense in each fibre
determines morphisms of finite étale covers, even after an arbitrary change of base. This gives
the faithfulness part of the restriction result in SGA 2, Exposé XIV, Corollaries 1.19 and 1.4.
Only fibrewise density is needed for uniqueness. Existence of extensions is a separate question.

The density criterion in `AlgebraicGeometry.Scheme.Hom.isNowhereDense_fiberι_preimage_iff`
allows us to apply `TauCeti.FiniteEtaleScheme.faithful_pullback` on the new total space.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace CategoryTheory.IsPullback

/-- If the complement of `U` is nowhere dense in each fibre it meets, restriction to the
inverse image of `U` is faithful on finite étale schemes after any base change. Take
`IsPullback.of_id_fst` for restriction on the original scheme. -/
theorem faithful_finiteEtalePullback_ι_of_isNowhereDense_fiberι_preimage
    {X S P T : Scheme.{u}} {p : P ⟶ X} {q : P ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    (H : IsPullback p q f g) (U : X.Opens)
    (h : ∀ s ∈ f '' (U : Set X)ᶜ, IsNowhereDense (f.fiberι s ⁻¹' (U : Set X)ᶜ)) :
    (TauCeti.FiniteEtaleScheme.pullback (p ⁻¹ᵁ U).ι).Faithful := by
  have hd := (f.isNowhereDense_fiberι_preimage_iff U.isOpen.isClosed_compl).mp h H
  rw [compl_compl] at hd
  have : IsDominant (p ⁻¹ᵁ U).ι := Opens.isDominant_ι (U := p ⁻¹ᵁ U) hd
  infer_instance

end CategoryTheory.IsPullback
