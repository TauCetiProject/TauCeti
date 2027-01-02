/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

/-!
# Linear maps which are bijective modulo a submodule

Let `M = A ⊕ V` be a decomposition of a module into complementary submodules. A linear map
`f : W → M` which is injective and surjective modulo `A` agrees modulo `A` with a linear
bijection of `W` onto `V`: its composite with the projection onto `V` along `A`. Further facts about
these projections are in `TauCeti.LinearAlgebra.Projection`.

## Main statements

* `Submodule.exists_bijective_sub_mem_of_isCompl`: the bijection onto the complement.
-/

public section

namespace Submodule

variable {R M W : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]

/-- Let `f : W → M` be a linear map and `M = A ⊕ V`. If `f` is injective and surjective modulo `A`,
then `f` agrees modulo `A` with a linear bijection of `W` onto `V`. -/
theorem exists_bijective_sub_mem_of_isCompl {A V : Submodule R M} (hV : IsCompl A V)
    (f : W →ₗ[R] M) (hinj : ∀ v, f v ∈ A → v = 0) (hsurj : ∀ w, ∃ u ∈ A, ∃ v, u + f v = w) :
    ∃ L : W →ₗ[R] V, Function.Bijective L ∧ ∀ v, f v - L v ∈ A := by
  let L : W →ₗ[R] V := projectionOnto V A hV.symm ∘ₗ f
  have hL (v) : f v - L v ∈ A := sub_projection_mem hV.symm (f v)
  refine ⟨L, ⟨(injective_iff_map_eq_zero L).2 fun v hv ↦ hinj v ?_, fun w ↦ ?_⟩, hL⟩
  · have := hL v
    rwa [hv, coe_zero, sub_zero] at this
  · obtain ⟨u, hu, v, huv⟩ := hsurj w
    refine ⟨v, Subtype.ext (sub_eq_zero.1 (disjoint_def.1 hV.disjoint _ ?_
      (sub_mem (L v).property w.property)))⟩
    have := neg_mem (add_mem (hL v) hu)
    rwa [← huv, show ((L v : M) - (u + f v)) = -(f v - L v + u) by abel]

end Submodule
