/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Algebra.Group.Hom.Lift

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

variable {M N : Type*} [AddGroup M] [AddCommGroup N]

/-- For an injective additive map `f` whose image has index `c`, the additive map
`y ↦ f⁻¹(c • y)`. It inverts `f` up to the factor `c` on both sides; for an image of infinite
index, `c = 0` and the map is zero. -/
def indexInverse (f : M →+ N) (hf : Function.Injective f) : N →+ M :=
  (nsmulAddMonoidHom f.range.index).codLift f hf f.range.nsmul_index_mem

/-- `f` sends `f⁻¹(c • y)` back to `c • y`. -/
@[simp]
theorem apply_indexInverse (f : M →+ N) (hf : Function.Injective f) (y : N) :
    f (f.indexInverse hf y) = f.range.index • y :=
  comp_codLift_apply (nsmulAddMonoidHom f.range.index) f hf f.range.nsmul_index_mem y

/-- On the image of `f`, the index inverse is multiplication by the index. -/
@[simp]
theorem indexInverse_apply_apply (f : M →+ N) (hf : Function.Injective f) (x : M) :
    f.indexInverse hf (f x) = f.range.index • x :=
  hf (by rw [apply_indexInverse, map_nsmul])

end AddMonoidHom
