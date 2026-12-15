/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Puncture

/-!
# Making a derivative vanish at finitely many points

On a nontrivial normed space every map can be changed at one point so that its derivative there
vanishes (`TauCeti.exists_fderiv_update_eq_zero`), and changing a map at one point does not change
its derivative at any other point (`TauCeti.fderiv_update_of_ne`). Changing the map at the points
one at a time, every map agrees on a set `s` with finite complement with a map whose derivative
vanishes at every point off `s` (`TauCeti.exists_eqOn_and_fderiv_eq_zero_of_finite_compl`).

A statement that reads the derivative of a map at every point of the plane, such as a bound on the
derivative of an approximate solution in a Newton iteration, can therefore be applied to a map
controlled only on a punctured domain with finitely many punctures.
-/

public section

namespace TauCeti

open Function Set

/-- **Changing a map at finitely many points can make its derivative vanish there.** On a
nontrivial normed space `E`, if the complement of `s` is finite, every map `f` agrees on `s` with a
map whose Fréchet derivative vanishes at every point off `s`. -/
theorem exists_eqOn_and_fderiv_eq_zero_of_finite_compl {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} (hs : sᶜ.Finite) (f : E → F) :
    ∃ f' : E → F, EqOn f' f s ∧ ∀ x ∉ s, fderiv 𝕜 f' x = 0 := by
  classical
  -- Change `f` at the points of a finite set one at a time; each change leaves the derivative at
  -- the other points unchanged.
  suffices h : ∀ t : Finset E,
      ∃ f' : E → F, (∀ x ∉ t, f' x = f x) ∧ ∀ x ∈ t, fderiv 𝕜 f' x = 0 by
    obtain ⟨f', hf, hf'⟩ := h hs.toFinset
    exact ⟨f', fun x hx ↦ hf x (by simpa using hx), fun x hx ↦ hf' x (by simpa using hx)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨f, fun _ _ ↦ rfl, by simp⟩
  | insert a t ha ih =>
    obtain ⟨g, hg, hg'⟩ := ih
    obtain ⟨b, hb⟩ := exists_fderiv_update_eq_zero (𝕜 := 𝕜) g a
    refine ⟨update g a b, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [Finset.mem_insert, not_or] at hx
      rw [update_of_ne hx.1, hg x hx.2]
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb
      · rw [fderiv_update_of_ne (ne_of_mem_of_not_mem hx ha) b]
        exact hg' x hx

end TauCeti
