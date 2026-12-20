/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.FreeGroup

/-!
# Twisted word maps in generator coordinates

For a homomorphism `v : FreeGroup J →* FreeGroup I`, evaluate the images of the generators
under the crossed cocycle specified by `x : I → H`. This gives a map from `I → H` to `J → H`.
The source action on coefficients is the pullback of the target action along `v`.

## Main results

* `TauCeti.CrossedCocycle.wordMap_comp` proves contravariant functoriality.
* `TauCeti.CrossedCocycle.wordMap_comp_left` proves compatibility with equivariant coefficient maps.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  §VIII.3.2, p. 287.
-/

public section

namespace TauCeti.CrossedCocycle

variable {H : Type*} [Group H] {I : Type*} {α : FreeGroup I →* MulAut H}

section Word

variable {J L : Type*}

/-- Evaluate the images of the generators under `v` using the crossed cocycle with values `x`
on the target generators. The action on the source is `α.comp v`. -/
def wordMap (α : FreeGroup I →* MulAut H) (v : FreeGroup J →* FreeGroup I) (x : I → H) :
    J → H :=
  freeGroupEquiv ((ofFreeGroup (α := α) x).comap v)

/-- The coordinate indexed by `j` evaluates the corresponding word. -/
@[simp]
theorem wordMap_apply (v : FreeGroup J →* FreeGroup I) (x : I → H) (j : J) :
    wordMap α v x j = ofFreeGroup (α := α) x (v (FreeGroup.of j)) := by
  rw [wordMap, freeGroupEquiv_apply, comap_apply]

/-- Extension after substitution is pullback of the original crossed cocycle. -/
@[simp]
theorem ofFreeGroup_wordMap (v : FreeGroup J →* FreeGroup I) (x : I → H) :
    ofFreeGroup (α := α.comp v) (wordMap α v x) = (ofFreeGroup x).comap v :=
  ofFreeGroup_freeGroupEquiv _

@[simp]
theorem wordMap_id (x : I → H) : wordMap α (MonoidHom.id _) x = x := by
  funext i
  rw [wordMap_apply, MonoidHom.id_apply, ofFreeGroup_of]

/-- Word substitution composes contravariantly on generator values. -/
theorem wordMap_comp (v : FreeGroup J →* FreeGroup I) (w : FreeGroup L →* FreeGroup J)
    (x : I → H) : wordMap α (v.comp w) x = wordMap (α.comp v) w (wordMap α v x) := by
  funext l
  rw [wordMap_apply, wordMap_apply, ofFreeGroup_wordMap, comap_apply, MonoidHom.comp_apply]

/-- Merge two successive substitutions into a single word map. -/
@[simp]
theorem wordMap_wordMap (v : FreeGroup J →* FreeGroup I) (w : FreeGroup L →* FreeGroup J)
    (x : I → H) : wordMap (α.comp v) w (wordMap α v x) = wordMap α (v.comp w) x :=
  (wordMap_comp (α := α) v w x).symm

/-- Word substitution on generator values is pullback of crossed cocycles. -/
@[simp]
theorem wordMap_freeGroupEquiv (v : FreeGroup J →* FreeGroup I) (c : CrossedCocycle α) :
    wordMap α v (freeGroupEquiv c) = freeGroupEquiv (c.comap v) := by
  rw [wordMap, ofFreeGroup_freeGroupEquiv]

/-- An equivariant change of coefficient group commutes with every word substitution.
The coefficient law `ofFreeGroup_comp` comes from `TauCeti.GroupTheory.CrossedCocycle.FreeGroup`.
The remaining step is naturality of pullback (`comap_map`). -/
theorem wordMap_comp_left {K : Type*} [Group K] {β : FreeGroup I →* MulAut K}
    (v : FreeGroup J →* FreeGroup I) (f : H →* K) (hf : ∀ g h, f (α g h) = β g (f h))
    (x : I → H) : wordMap β v (f ∘ x) = f ∘ wordMap α v x := by
  rw [wordMap, ofFreeGroup_comp f hf, comap_map]
  funext j
  rw [freeGroupEquiv_apply, map_apply, comap_apply, Function.comp_apply, wordMap_apply]

end Word

end TauCeti.CrossedCocycle
