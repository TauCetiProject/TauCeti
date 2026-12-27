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
`twoFiberProduct.localImageSieve_fst` compares the local-image sieves of `β` and the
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

/-- The first projection and `β` have the same local-image sieve at `x` and `α x`,
respectively. -/
theorem localImageSieve_fst {U : C} (x : F.obj (.mk (op U))) :
    (fst α β).localImageSieve x = β.localImageSieve ((α.app (.mk (op U))).toFunctor.obj x) := by
  ext V f
  rw [(fst α β).mem_localImageSieve_iff, β.mem_localImageSieve_iff]
  let e := α.naturalityObjIso f.op.toLoc x
  constructor
  · intro hf
    exact Functor.essImage.ofIso e ((essImage_fst_app_iff).mp hf)
  · intro hf
    exact (essImage_fst_app_iff).mpr (Functor.essImage.ofIso e.symm hf)

/-- If `β` is locally essentially surjective for `J`, so is the first projection of the
2-fiber product of `α` and `β`. -/
instance isLocallyEssSurj_fst {J : GrothendieckTopology C} [β.IsLocallyEssSurj J] :
    (fst α β).IsLocallyEssSurj J :=
  (fst α β).isLocallyEssSurj_iff_localImageSieve_mem.mpr fun x ↦ by
    rw [localImageSieve_fst]
    exact β.localImageSieve_mem J _

end TauCeti.Stack.twoFiberProduct
