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

For strong transformations `α : F ⟶ H` and `β : G ⟶ H`, the local-image sieve of the
first projection at `x` equals that of `β` at `α x` (`twoFiberProduct.localImageSieve_fst`).
The second projection at `y` has the same local-image sieve as `α` at `β y`
(`twoFiberProduct.localImageSieve_snd`).

If `β` is locally essentially surjective for `J`, every object of `F` lifts locally to the
2-fiber product (`twoFiberProduct.isLocallyEssSurj_fst`). This gives covers on which to
check properties of `α` after base change along `β`. The same argument applies to the
second projection when `α` is locally essentially surjective
(`twoFiberProduct.isLocallyEssSurj_snd`).

## References

* Peter Scholze, *Étale cohomology of diamonds*, §10, Proposition 10.11, uses base change
  along a surjection to check properties of maps of v-stacks. Here we prove the stability
  of local essential surjectivity under 2-base change.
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
@[simp]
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

/-- The second projection and `α` have the same local-image sieve at `y` and `β y`,
respectively. -/
@[simp]
theorem localImageSieve_snd {U : C} (y : G.obj (.mk (op U))) :
    (snd α β).localImageSieve y = α.localImageSieve ((β.app (.mk (op U))).toFunctor.obj y) := by
  ext V f
  rw [(snd α β).mem_localImageSieve_iff, α.mem_localImageSieve_iff]
  let e := β.naturalityObjIso f.op.toLoc y
  constructor
  · intro hf
    exact Functor.essImage.ofIso e ((essImage_snd_app_iff).mp hf)
  · intro hf
    exact (essImage_snd_app_iff).mpr (Functor.essImage.ofIso e.symm hf)

/-- If `α` is locally essentially surjective for `J`, so is the second projection of the
2-fiber product of `α` and `β`. -/
instance isLocallyEssSurj_snd {J : GrothendieckTopology C} [α.IsLocallyEssSurj J] :
    (snd α β).IsLocallyEssSurj J :=
  (snd α β).isLocallyEssSurj_iff_localImageSieve_mem.mpr fun y ↦ by
    rw [localImageSieve_snd]
    exact α.localImageSieve_mem J _

end TauCeti.Stack.twoFiberProduct
