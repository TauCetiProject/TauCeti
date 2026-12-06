/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Ideal.Maximal

/-!
# Submodule enlargements by a residue-field line

Adjoining one vector whose class is killed by a maximal ideal either changes nothing or adds a
simple quotient. This gives a cover test for a lattice enlarged by one residue-field direction.
-/

public section

namespace Submodule

/-- Adjoining a vector killed modulo `L` by a maximal ideal gives at most a cover of `L`. -/
theorem wcovBy_sup_span_singleton_of_isMaximal {R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] (L : Submodule R V) {I : Ideal R} (hI : I.IsMaximal)
    (v : V) (hv : ∀ r ∈ I, r • v ∈ L) : L ⩿ L ⊔ R ∙ v := by
  refine wcovBy_of_eq_or_eq le_sup_left fun N hLN hNL ↦ ?_
  by_cases h : N ≤ L
  · exact Or.inl (h.antisymm hLN)
  right
  obtain ⟨x, hxN, hxL⟩ := IsConcreteLE.not_le_iff_exists.mp h
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hNL hxN)
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hrN : r • v ∈ N := (N.add_mem_iff_right (hLN hy)).mp hxN
  have hr : r ∉ I := fun hr ↦ hxL (L.add_mem hy (hv r hr))
  let J : Ideal R := N.comap (LinearMap.toSpanSingleton R V v)
  have hIJ : I ≤ J := fun a ha ↦ by simpa [J] using hLN (hv a ha)
  have hrJ : r ∈ J := by simpa [J] using hrN
  have htop : J = ⊤ := by
    by_contra ht
    exact hr (hI.eq_of_le ht hIJ ▸ hrJ)
  have hvN : v ∈ N := by
    have h₁ : (1 : R) ∈ J := htop ▸ mem_top
    simpa [J] using h₁
  exact hNL.antisymm (sup_le hLN ((span_singleton_le_iff_mem v N).mpr hvN))

end Submodule
