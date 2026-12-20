/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Inverting an additive embedding up to its index

Scaling a target element by the index puts it in the range of the embedding.
This gives an additive inverse up to scaling, without finite generation assumptions.

Adapted from [Mei](https://github.com/yuma-mizuno-lean/Mei),
`Mei/LinearAlgebra/Dual/FiniteIndex.lean` at commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.
-/

public noncomputable section

namespace AddMonoidHom

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- For an injective additive map `f` whose image has index `c`, the additive map
`y ↦ f⁻¹(c • y)`. It inverts `f` up to the factor `c` on both sides; for an image of infinite
index, `c = 0` and the map is zero. -/
def indexInverse (f : M →+ N) (hf : Function.Injective f) : N →+ M :=
  (ofInjective hf).symm.toAddMonoidHom.comp
    ((nsmulAddMonoidHom f.range.index).codRestrict f.range (fun y ↦ f.range.nsmul_index_mem y))

/-- `f` sends `f⁻¹(c • y)` back to `c • y`. -/
@[simp]
theorem map_indexInverse (f : M →+ N) (hf : Function.Injective f) (y : N) :
    f (f.indexInverse hf y) = f.range.index • y :=
  apply_ofInjective_symm hf _

/-- On the image of `f`, the index inverse is multiplication by the index. -/
@[simp]
theorem indexInverse_map (f : M →+ N) (hf : Function.Injective f) (x : M) :
    f.indexInverse hf (f x) = f.range.index • x :=
  hf (by rw [map_indexInverse, map_nsmul])

/-- Composing a character with the index inverse multiplies its values on the image by the index.
For integral characters this is the integral index multiple of the inverse dual. -/
theorem comp_indexInverse_apply_map {A : Type*} [AddCommMonoid A] (f : M →+ N)
    (hf : Function.Injective f) (m : M →+ A) (x : M) :
    m.comp (f.indexInverse hf) (f x) = f.range.index • m x := by
  rw [comp_apply, indexInverse_map, map_nsmul]

end AddMonoidHom
