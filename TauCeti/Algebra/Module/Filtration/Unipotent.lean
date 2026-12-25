/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Module.Submodule.Map
import TauCeti.Algebra.Module.Filtration.Jump

/-!
# Endomorphisms acting as the identity on the graded pieces of a filtration

Let `F : ℤ → Submodule R M` be a decreasing filtration that is exhaustive (`⨆ i, F i = ⊤`), and let
`f` be an endomorphism of `M` that moves each element of `F a` by an element of `F (a + 1)`, for
every `a`. In other words, `f` preserves the filtration and acts as the identity on its graded
pieces. The filtration need not be separated or finite.

## Main results

* `Module.End.comap_eq_of_sub_mem_filtration`: the preimage of every step under `f` is that step.
* `Module.End.map_eq_of_sub_mem_filtration`: if `f` is surjective, it maps every step onto itself.
-/

public section

open TauCeti

namespace Module.End

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {F : ℤ → Submodule R M}
  {f : Module.End R M}

/-- Let `F` be an exhaustive decreasing filtration. If `f` moves each element of every step by an
element of the next step, then the preimage of every step under `f` is that step. -/
theorem comap_eq_of_sub_mem_filtration (hF : Antitone F) (hex : ⨆ i, F i = ⊤)
    (hf : ∀ a, ∀ x ∈ F a, f x - x ∈ F (a + 1)) (a : ℤ) : (F a).comap f = F a := by
  ext x
  rw [Submodule.mem_comap]
  refine ⟨fun hfx ↦ ?_, fun hx ↦
    (Submodule.sub_mem_iff_left _ hx).mp (hF (Int.le_add_one le_rfl) (hf a x hx))⟩
  obtain ⟨b, hb⟩ : ∃ b, x ∈ F b := by
    rw [← Submodule.mem_iSup_of_directed F hF.directed_le, hex]
    exact Submodule.mem_top
  by_contra hx
  -- At the last step `c < a` containing `x`, both `f x - x` and `f x` lie in the next one.
  obtain ⟨c, -, hca, hc⟩ := exists_hasFiltrationJump_of_mem_of_notMem hF hb hx
  exact hc.notMem_add_one
    ((Submodule.sub_mem_iff_right _ (hF (Int.add_one_le_of_lt hca) hfx)).mp (hf c x hc.mem))

/-- Let `F` be an exhaustive decreasing filtration. If `f` is surjective and moves each element of
every step by an element of the next step, then `f` maps every step onto itself. -/
theorem map_eq_of_sub_mem_filtration (hF : Antitone F) (hex : ⨆ i, F i = ⊤)
    (hsurj : Function.Surjective f) (hf : ∀ a, ∀ x ∈ F a, f x - x ∈ F (a + 1)) (a : ℤ) :
    (F a).map f = F a := by
  simpa only [comap_eq_of_sub_mem_filtration hF hex hf a] using
    Submodule.map_comap_eq_of_surjective hsurj (F a)

end Module.End
