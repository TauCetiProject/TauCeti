/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj

/-!
# Local essential surjectivity under 2-base change

For strong transformations `α : F ⟶ H` and `β : G ⟶ H`,
`twoFiberProduct.localImageSieve_le_fst` compares the local-image sieves of `β` and the
first projection. When `β` is locally essentially surjective for `J`, the projection is
also locally essentially surjective for `J` (`twoFiberProduct.isLocallyEssSurj_fst`).

## References

* Peter Scholze, *Étale cohomology of diamonds*, §10, Proposition 10.11.
-/

open CategoryTheory Bicategory Limits CategoricalPullback Opposite
open scoped Pseudofunctor.StrongTrans

public section

namespace TauCeti.Stack.twoFiberProduct

universe u v u' v'

variable {C : Type u} [Category.{v} C]
  {F G H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}} (α : F ⟶ H) (β : G ⟶ H)

/-- Every arrow along which the image of `x` under `α` lifts up to isomorphism along `β`
also admits a lift of `x` up to isomorphism along the first projection. -/
theorem localImageSieve_le_fst {U : C} (x : F.obj (.mk (op U))) :
    β.localImageSieve ((α.app (.mk (op U))).toFunctor.obj x) ≤ (fst α β).localImageSieve x := by
  intro V f hf
  obtain ⟨y, ⟨e⟩⟩ := (β.mem_localImageSieve_iff _ f).mp hf
  apply ((fst α β).mem_localImageSieve_iff x f).mpr
  rw [fst_app_toFunctor]
  exact ⟨⟨_, y, α.naturalityObjIso f.op.toLoc x ≪≫ e.symm⟩, ⟨Iso.refl _⟩⟩

/-- If `β` is locally essentially surjective for `J`, so is the first projection of the
2-fiber product of `α` and `β`. -/
instance isLocallyEssSurj_fst {J : GrothendieckTopology C} [β.IsLocallyEssSurj J] :
    (fst α β).IsLocallyEssSurj J :=
  (fst α β).isLocallyEssSurj_iff_localImageSieve_mem.mpr fun x ↦
    J.superset_covering (localImageSieve_le_fst α β x) (β.localImageSieve_mem J _)

end TauCeti.Stack.twoFiberProduct
