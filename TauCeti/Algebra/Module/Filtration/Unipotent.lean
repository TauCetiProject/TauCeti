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

This follows from a statement for scalars: if `f` acts on each graded piece `F i / F (i + 1)`,
`i < m`, by a scalar `c i` with `a - c i` a unit, then `f - a` cannot carry a vector outside `F m`
into `F m`. For `f` acting as the identity, take `c i = 1` and `a = 0`.

## Main results

* `Module.End.mem_of_apply_sub_smul_mem`: if `f x - a • x ∈ F m`, then `x ∈ F m`.
* `Module.End.comap_eq_of_sub_mem_filtration`: the preimage of every step under `f` is that step.
* `Module.End.map_eq_of_sub_mem_filtration`: if `f` is surjective, it maps every step onto itself.
-/

public section

open TauCeti

namespace Module.End

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {F : ℤ → Submodule R M}
  {f : Module.End R M}

/-- Let `F` be an exhaustive decreasing filtration on which `f` acts on each graded piece
`F i / F (i + 1)`, `i < m`, by a scalar `c i` with `a - c i` a unit. If `f x - a • x` lies in
`F m`, then so does `x`. -/
theorem mem_of_apply_sub_smul_mem (hF : Antitone F) (hex : ⨆ i, F i = ⊤) {c : ℤ → R} {a : R}
    {m : ℤ} (hc : ∀ i < m, ∀ x ∈ F i, f x - c i • x ∈ F (i + 1))
    (hu : ∀ i < m, IsUnit (a - c i)) {x : M} (hx : f x - a • x ∈ F m) : x ∈ F m := by
  obtain ⟨b, hb⟩ : ∃ b, x ∈ F b := by
    rw [← Submodule.mem_iSup_of_directed F hF.directed_le, hex]
    exact Submodule.mem_top
  by_contra hxm
  obtain ⟨d, -, hdm, hd⟩ := exists_hasFiltrationJump_of_mem_of_notMem hF hb hxm
  -- At the last step `d < m` containing `x`, both `f x - c d • x` and `f x - a • x` lie in the next
  -- step, hence so does their difference `(a - c d) • x`.
  have hsub : (a - c d) • x ∈ F (d + 1) := by
    have h := Submodule.sub_mem _ (hc d hdm x hd.mem) (hF (Int.add_one_le_of_lt hdm) hx)
    rwa [sub_sub_sub_cancel_left, ← sub_smul] at h
  exact hd.notMem_add_one ((Submodule.smul_mem_iff_of_isUnit _ (hu d hdm)).mp hsub)

/-- Let `F` be an exhaustive decreasing filtration. If `f` moves each element of every step by an
element of the next step, then the preimage of every step under `f` is that step. -/
theorem comap_eq_of_sub_mem_filtration (hF : Antitone F) (hex : ⨆ i, F i = ⊤)
    (hf : ∀ a, ∀ x ∈ F a, f x - x ∈ F (a + 1)) (a : ℤ) : (F a).comap f = F a := by
  ext x
  rw [Submodule.mem_comap]
  -- `f` acts by `1` on every graded piece, and `0 - 1` is a unit.
  refine ⟨fun hfx ↦ mem_of_apply_sub_smul_mem hF hex (c := fun _ ↦ 1) (a := 0)
      (fun i _ y hy ↦ by simpa using hf i y hy) (fun _ _ ↦ by simp) (by simpa using hfx),
    fun hx ↦ (Submodule.sub_mem_iff_left _ hx).mp (hF (Int.le_add_one le_rfl) (hf a x hx))⟩

/-- Let `F` be an exhaustive decreasing filtration. If `f` is surjective and moves each element of
every step by an element of the next step, then `f` maps every step onto itself. -/
theorem map_eq_of_sub_mem_filtration (hF : Antitone F) (hex : ⨆ i, F i = ⊤)
    (hsurj : Function.Surjective f) (hf : ∀ a, ∀ x ∈ F a, f x - x ∈ F (a + 1)) (a : ℤ) :
    (F a).map f = F a := by
  simpa only [comap_eq_of_sub_mem_filtration hF hex hf a] using
    Submodule.map_comap_eq_of_surjective hsurj (F a)

end Module.End
