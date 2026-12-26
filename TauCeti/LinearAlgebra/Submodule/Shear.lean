/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Moving a submodule along another one

For a submodule `P` of `M` and a linear map `f : P → M`, the submodule
`{v + f v : v ∈ P} = range (P.subtype + f)` is `P` moved along the range of `f`. If the values of
`f` lie in a submodule `L`, then `P` and the moved submodule have the same sum with `L`, and
submodules containing `L` that are disjoint from `P`, or complementary to `P`, remain so for the
moved submodule. Thus the summands of a direct sum decomposition `M = P ⊕ L ⊕ Q` can be moved along
`L`, each by its own map, and still give a direct sum decomposition.

## Main results

* `Submodule.range_subtype_add_sup`: the sum with `L` does not change.
* `Submodule.disjoint_range_subtype_add`: disjointness from a submodule containing the values of
  `f` is preserved.
* `Submodule.isCompl_range_subtype_add`: complementarity to a submodule containing the values of
  `f` is preserved.
-/

public section

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {P L : Submodule R M} {f : P →ₗ[R] M}

/-- Moving `P` along `L` does not change the sum `P ⊔ L`. -/
theorem range_subtype_add_sup (hf : LinearMap.range f ≤ L) :
    LinearMap.range (P.subtype + f) ⊔ L = P ⊔ L := by
  have hfL (v : P) : f v ∈ L := hf (LinearMap.mem_range_self f v)
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le (fun v hv ↦ ?_) le_sup_right)
  · rintro _ ⟨v, rfl⟩
    exact add_mem_sup v.property (hfL v)
  · rw [← add_sub_cancel_right v (f ⟨v, hv⟩)]
    exact sub_mem (mem_sup_left ⟨⟨v, hv⟩, rfl⟩) (mem_sup_right (hfL _))

/-- If `P` is disjoint from `L`, so is `P` moved along `L`. -/
theorem disjoint_range_subtype_add (hf : LinearMap.range f ≤ L) (h : Disjoint L P) :
    Disjoint L (LinearMap.range (P.subtype + f)) := by
  refine disjoint_def.2 ?_
  rintro _ hw ⟨v, rfl⟩
  have hv : v = 0 := Subtype.ext <| disjoint_def.1 h v
    ((add_mem_cancel_right (hf (LinearMap.mem_range_self f v))).1 hw) v.property
  rw [hv, map_zero]

/-- If `P` is a complement of `L`, so is `P` moved along `L`. -/
theorem isCompl_range_subtype_add (hf : LinearMap.range f ≤ L) (h : IsCompl L P) :
    IsCompl L (LinearMap.range (P.subtype + f)) :=
  ⟨disjoint_range_subtype_add hf h.disjoint, codisjoint_iff.2 <| by
    rw [sup_comm, range_subtype_add_sup hf, sup_comm, h.sup_eq_top]⟩

end Submodule
