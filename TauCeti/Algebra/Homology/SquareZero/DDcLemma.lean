/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The algebraic `ddᶜ`-lemma

For anticommuting square-zero linear maps `d` and `dᶜ`, the `ddᶜ`-lemma says that a
common cycle exact for either map is in the image of their composite. Every `d`-cycle
then has a common-cycle representative modulo `d`-boundaries. A common cycle which
is a `d`-boundary has a primitive killed by `dᶜ`. These are the surjectivity and
injectivity steps for the inclusion of `ker dᶜ` in the `d`-complex.

The argument uses only linear maps on an additive group over a semiring, without
a grading, multiplication, characteristic-zero or finite-dimensional hypothesis.
It supplies the cycle and primitive steps of RationalHomotopyModels §7.3, not the
DG algebra span or the geometric Kähler theorem.

## References

* P. Deligne, P. Griffiths, J. Morgan and D. Sullivan, *Real homotopy theory of
  Kähler manifolds*, §6, the `dᶜ`-diagram argument.
-/

public section

namespace TauCeti

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
  {d dc : M →ₗ[R] M}

/-- The `ddᶜ`-lemma: a common cycle exact for either differential is `ddᶜ`-exact.
Square-zero and anticommutation conditions are supplied to its consequences separately. -/
def HasDDcLemma (d dc : M →ₗ[R] M) : Prop :=
  ∀ z, d z = 0 → dc z = 0 →
    (z ∈ LinearMap.range d ∨ z ∈ LinearMap.range dc) → z ∈ LinearMap.range (d ∘ₗ dc)

namespace HasDDcLemma

/-- Public characterization of the `ddᶜ`-lemma in terms of primitives. -/
theorem iff_forall_exists : HasDDcLemma d dc ↔
    ∀ z, d z = 0 → dc z = 0 →
      (z ∈ LinearMap.range d ∨ z ∈ LinearMap.range dc) → ∃ e, d (dc e) = z := by
  simp only [HasDDcLemma, LinearMap.mem_range, LinearMap.comp_apply]

/-- A `d`-cycle admits a representative killed by both maps, modulo `d`-boundaries. -/
theorem exists_common_cycle (h : HasDDcLemma d dc)
    (hd : ∀ a, d (d a) = 0) (hdc : ∀ a, dc (dc a) = 0)
    (hanti : ∀ a, d (dc a) + dc (d a) = 0) {z : M} (hz : d z = 0) :
    ∃ w, d w = 0 ∧ dc w = 0 ∧ w - z ∈ LinearMap.range d := by
  have hdz : d (dc z) = 0 := by simpa only [hz, map_zero, add_zero] using hanti z
  obtain ⟨e, he⟩ := h (dc z) hdz (hdc z) (Or.inr ⟨z, rfl⟩)
  simp only [LinearMap.comp_apply] at he
  have hc : dc (d e) = -d (dc e) :=
    (eq_neg_iff_add_eq_zero).2 ((add_comm _ _).trans (hanti e))
  refine ⟨z + d e, ?_, ?_, e, ?_⟩
  · rw [map_add, hz, hd, add_zero]
  · rw [map_add, hc, he, add_neg_cancel]
  · exact (add_sub_cancel_left z (d e)).symm

/-- A common cycle which is a `d`-boundary has a primitive killed by `dᶜ`. -/
theorem exists_common_cycle_primitive (h : HasDDcLemma d dc)
    (hdc : ∀ a, dc (dc a) = 0)
    {z : M}
    (hz : d z = 0) (hcz : dc z = 0) (hex : z ∈ LinearMap.range d) :
    ∃ a, dc a = 0 ∧ d a = z := by
  obtain ⟨e, he⟩ := h z hz hcz (Or.inl hex)
  exact ⟨dc e, hdc e, he⟩

/-- On common cycles the notions of `d`-exact and `dᶜ`-exact agree. -/
theorem mem_range_iff (h : HasDDcLemma d dc)
    (hanti : ∀ a, d (dc a) + dc (d a) = 0) {z : M}
    (hz : d z = 0) (hcz : dc z = 0) :
    z ∈ LinearMap.range d ↔ z ∈ LinearMap.range dc := by
  constructor
  · intro hex
    obtain ⟨e, he⟩ := h z hz hcz (Or.inl hex)
    refine ⟨-d e, ?_⟩
    have hc : dc (d e) = -d (dc e) :=
      (eq_neg_iff_add_eq_zero).2 ((add_comm _ _).trans (hanti e))
    rw [map_neg, hc, neg_neg]
    exact he
  · intro hex
    obtain ⟨e, he⟩ := h z hz hcz (Or.inr hex)
    exact ⟨dc e, he⟩

/-- With `dᶜ = 0`, the `ddᶜ`-lemma forces a square-zero `d` to vanish. -/
theorem zero_right_iff (hd : ∀ a, d (d a) = 0) : HasDDcLemma d 0 ↔ d = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro a
    obtain ⟨e, he⟩ := h (d a) (hd a) rfl (Or.inl ⟨a, rfl⟩)
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero] using he.symm
  · rintro rfl z _ _ hex
    rcases hex with hex | hex
    all_goals
      obtain ⟨a, ha⟩ := hex
      exact ⟨0, by simpa only [LinearMap.zero_apply, LinearMap.comp_apply] using ha⟩

end HasDDcLemma

end TauCeti
