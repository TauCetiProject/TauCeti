/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection

/-!
# Product equivalences for submodules

Mathlib's `Submodule.prodEquivOfIsCompl` identifies `p × q` with `E` when `q` is a complement of
`p`. This file records that it carries the horizontal subspace of `p × q`, the kernel of the second
projection, onto `p`. Disjoint submodules also admit a product equivalence onto their supremum.

## Main results

* `Submodule.prodEquivSupOfDisjoint`: addition identifies the product with the supremum.

* `Submodule.map_ker_snd_prodEquivOfIsCompl`: the splitting carries the kernel of the second
  projection onto `p`.
-/

public section

namespace Submodule

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- The splitting of `E` along a complement of `p` carries the kernel of the second projection of
`p × q` onto `p`. -/
theorem map_ker_snd_prodEquivOfIsCompl (p q : Submodule R E) (h : IsCompl p q) :
    (LinearMap.ker (LinearMap.snd R p q)).map (prodEquivOfIsCompl p q h).toLinearMap = p := by
  ext v
  simp

/-- Addition identifies the product of disjoint submodules with their supremum. -/
noncomputable def prodEquivSupOfDisjoint (p q : Submodule R E) (h : Disjoint p q) :
    (p × q) ≃ₗ[R] ↥(p ⊔ q) :=
  (LinearEquiv.ofInjective (p.subtype.coprod q.subtype)
    (by rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range] <;> simp [h])).trans
      (LinearEquiv.ofEq _ _ (sup_eq_range p q).symm)

/-- The product-to-supremum equivalence acts by addition in the ambient module. -/
@[simp]
theorem coe_prodEquivSupOfDisjoint_apply (p q : Submodule R E) (h : Disjoint p q)
    (x : p × q) : (p.prodEquivSupOfDisjoint q h x : E) = (x.1 : E) + (x.2 : E) := by
  rfl

/-- The inverse of the product-to-supremum equivalence recovers the two summands of a sum. -/
theorem prodEquivSupOfDisjoint_symm_apply_eq_iff (p q : Submodule R E) (h : Disjoint p q)
    {z : ↥(p ⊔ q)} {u : p} {v : q} :
    (p.prodEquivSupOfDisjoint q h).symm z = (u, v) ↔ (z : E) = (u : E) + (v : E) := by
  rw [LinearEquiv.symm_apply_eq, Subtype.ext_iff, coe_prodEquivSupOfDisjoint_apply]

/-- An element included from the left summand decomposes as that element and zero. -/
@[simp]
theorem prodEquivSupOfDisjoint_symm_apply_inclusion_left (p q : Submodule R E) (h : Disjoint p q)
    (x : p) :
    (p.prodEquivSupOfDisjoint q h).symm (inclusion le_sup_left x) = (x, 0) := by
  rw [prodEquivSupOfDisjoint_symm_apply_eq_iff]
  simp

/-- An element included from the right summand decomposes as zero and that element. -/
@[simp]
theorem prodEquivSupOfDisjoint_symm_apply_inclusion_right (p q : Submodule R E) (h : Disjoint p q)
    (y : q) :
    (p.prodEquivSupOfDisjoint q h).symm (inclusion le_sup_right y) = (0, y) := by
  rw [prodEquivSupOfDisjoint_symm_apply_eq_iff]
  simp

end Submodule
