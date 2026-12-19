/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range

/-!
# The algebraic `ddᶜ`-lemma

For anticommuting square-zero linear maps `d` and `dᶜ`, the `ddᶜ`-lemma says that a
common cycle exact for either map is in the image of their composite. Every `d`-cycle
then has a common-cycle representative differing by a `d`-boundary. A common cycle
which is a `d`-boundary has a primitive killed by `dᶜ`. These are the cycle and
primitive steps for the inclusion of `ker dᶜ` in the `d`-complex.

The predicate, its submodule characterization, and the representative and primitive
constructions work for semimodules. Additive inverses give the subtraction form of
the representative. Under anticommutation, the ddᶜ condition is symmetric and
the two notions of exactness agree on common cycles, also over semimodules.

## References

* P. Deligne, P. Griffiths, J. Morgan and D. Sullivan, *Real homotopy theory of
  Kähler manifolds*, §6, the `dᶜ`-diagram argument.
-/

public section

section AddCommMonoid

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  {d dc : M →ₗ[R] M}

/-- The `ddᶜ`-lemma: a common cycle exact for either differential is `ddᶜ`-exact.
Square-zero and anticommutation conditions are supplied to its consequences separately. -/
def LinearMap.HasDDcLemma (d dc : M →ₗ[R] M) : Prop :=
  ∀ z, d z = 0 → dc z = 0 →
    (z ∈ LinearMap.range d ∨ z ∈ LinearMap.range dc) → z ∈ LinearMap.range (d ∘ₗ dc)

namespace LinearMap.HasDDcLemma

/-- Characterization of the `ddᶜ`-lemma in terms of primitives. -/
theorem iff_forall_exists : HasDDcLemma d dc ↔
    ∀ z, d z = 0 → dc z = 0 →
      (z ∈ LinearMap.range d ∨ z ∈ LinearMap.range dc) → ∃ e, d (dc e) = z := by
  simp only [HasDDcLemma, LinearMap.mem_range, LinearMap.comp_apply]

/-- The `ddᶜ`-lemma is the pair of inclusions of exact common cycles into the composite range. -/
theorem iff_submodule_le : HasDDcLemma d dc ↔
    ((LinearMap.ker d ⊓ LinearMap.ker dc) ⊓ LinearMap.range d ≤
      LinearMap.range (d ∘ₗ dc)) ∧
    ((LinearMap.ker d ⊓ LinearMap.ker dc) ⊓ LinearMap.range dc ≤
      LinearMap.range (d ∘ₗ dc)) := by
  simp only [HasDDcLemma, le_iff_mem_imp_mem, Submodule.mem_inf, LinearMap.mem_ker,
    and_imp, or_imp, forall_and]

end LinearMap.HasDDcLemma

namespace TauCeti

/-- A `d`-cycle admits a common-cycle representative from the range-`dᶜ` half of the
`ddᶜ` condition. -/
theorem exists_common_cycle_eq_add_of_range_le
    (h : (LinearMap.ker d ⊓ LinearMap.ker dc) ⊓ LinearMap.range dc ≤
      LinearMap.range (d ∘ₗ dc))
    (hd : ∀ a, d (d a) = 0) (hdc : ∀ a, dc (dc a) = 0)
    (hanti : ∀ a, d (dc a) + dc (d a) = 0) {z : M} (hz : d z = 0) :
    ∃ w, d w = 0 ∧ dc w = 0 ∧ ∃ e, w = z + d e := by
  have hdz : d (dc z) = 0 := by simpa only [hz, map_zero, add_zero] using hanti z
  obtain ⟨e, he⟩ := LinearMap.mem_range.mp (h
    ⟨⟨LinearMap.mem_ker.mpr hdz, LinearMap.mem_ker.mpr (hdc z)⟩, ⟨z, rfl⟩⟩)
  simp only [LinearMap.comp_apply] at he
  refine ⟨z + d e, ?_, ?_, e, rfl⟩
  · rw [map_add, hz, hd, add_zero]
  · rw [map_add, ← he]
    exact hanti e

/-- A common cycle which is a `d`-boundary has a `dᶜ`-closed primitive from the
range-`d` half of the `ddᶜ` condition. -/
theorem exists_dc_closed_primitive_of_range_le
    (h : (LinearMap.ker d ⊓ LinearMap.ker dc) ⊓ LinearMap.range d ≤
      LinearMap.range (d ∘ₗ dc))
    (hdc : ∀ a, dc (dc a) = 0) {z : M}
    (hz : d z = 0) (hcz : dc z = 0) (hex : z ∈ LinearMap.range d) :
    ∃ a, dc a = 0 ∧ d a = z := by
  obtain ⟨e, he⟩ := LinearMap.mem_range.mp (h
    ⟨⟨LinearMap.mem_ker.mpr hz, LinearMap.mem_ker.mpr hcz⟩, hex⟩)
  simp only [LinearMap.comp_apply] at he
  exact ⟨dc e, hdc e, he⟩

end TauCeti

namespace LinearMap.HasDDcLemma

/-- With `dᶜ = 0`, the `ddᶜ`-lemma forces a square-zero `d` to vanish. -/
@[simp]
theorem zero_right_iff (hd : ∀ a, d (d a) = 0) : HasDDcLemma d 0 ↔ d = 0 := by
  constructor
  · intro h
    apply (LinearMap.range_le_bot_iff d).1
    intro z hz
    have hsq : d ∘ₗ d = 0 := by
      apply LinearMap.ext
      intro a
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, hd]
    have hker : z ∈ LinearMap.ker d :=
      (LinearMap.range_le_ker_iff.mpr hsq) hz
    have hzero := (iff_submodule_le.mp h).1
      ⟨⟨hker, LinearMap.mem_ker.mpr rfl⟩, hz⟩
    simpa only [LinearMap.comp_zero, LinearMap.range_zero] using hzero
  · rintro rfl
    apply iff_forall_exists.mpr
    intro z _ _ hex
    have hz : z = 0 := by
      simpa only [LinearMap.range_zero, Submodule.mem_bot, or_self] using hex
    subst z
    exact ⟨0, by simp only [LinearMap.zero_apply]⟩

/-- Anticommuting differentials can be swapped in the ddᶜ condition, without additive inverses. -/
theorem swap (h : HasDDcLemma d dc)
    (hanti : ∀ a, d (dc a) + dc (d a) = 0) : HasDDcLemma dc d := by
  apply iff_forall_exists.mpr
  intro z hcz hz hex
  obtain ⟨e, he⟩ := iff_forall_exists.mp h z hz hcz (hex.elim Or.inr Or.inl)
  have hze : z + dc (d e) = 0 := by
    rw [← he]
    exact hanti e
  have hde : d (dc (d e)) = 0 := by
    simpa only [map_add, hz, zero_add, map_zero] using congrArg d hze
  have hdce : dc (dc (d e)) = 0 := by
    simpa only [map_add, hcz, zero_add, map_zero] using congrArg dc hze
  obtain ⟨f, hf⟩ := iff_forall_exists.mp h (dc (d e)) hde hdce (Or.inr ⟨d e, rfl⟩)
  have hef : dc (d e) + dc (d f) = 0 := by
    rw [← hf]
    exact hanti f
  exact ⟨f, (left_neg_eq_right_neg hze hef).symm⟩

/-- Under anticommutation the ddᶜ condition is symmetric in the differentials. -/
theorem iff_swap (hanti : ∀ a, d (dc a) + dc (d a) = 0) :
    HasDDcLemma d dc ↔ HasDDcLemma dc d :=
  ⟨fun h ↦ h.swap hanti, fun h ↦ h.swap fun a ↦ (add_comm _ _).trans (hanti a)⟩

/-- Under the ddᶜ condition and anticommutation, d-exactness and dᶜ-exactness
agree on common cycles, without additive inverses. -/
theorem mem_range_iff (h : HasDDcLemma d dc)
    (hanti : ∀ a, d (dc a) + dc (d a) = 0) {z : M}
    (hz : d z = 0) (hcz : dc z = 0) :
    z ∈ LinearMap.range d ↔ z ∈ LinearMap.range dc := by
  constructor
  · intro hex
    exact LinearMap.range_comp_le_range d dc ((h.swap hanti) z hcz hz (Or.inr hex))
  · intro hex
    exact LinearMap.range_comp_le_range dc d (h z hz hcz (Or.inr hex))

end LinearMap.HasDDcLemma

end AddCommMonoid

namespace TauCeti

section AddCommGroup

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
  {d dc : M →ₗ[R] M}

/-- A `d`-cycle has a common-cycle representative modulo `d`-boundaries from the
range-`dᶜ` half of the `ddᶜ` condition. -/
theorem exists_common_cycle_sub_mem_range_of_range_le
    (h : (LinearMap.ker d ⊓ LinearMap.ker dc) ⊓ LinearMap.range dc ≤
      LinearMap.range (d ∘ₗ dc))
    (hd : ∀ a, d (d a) = 0) (hdc : ∀ a, dc (dc a) = 0)
    (hanti : ∀ a, d (dc a) + dc (d a) = 0) {z : M} (hz : d z = 0) :
    ∃ w, d w = 0 ∧ dc w = 0 ∧ w - z ∈ LinearMap.range d := by
  obtain ⟨w, hw, hcw, e, rfl⟩ := exists_common_cycle_eq_add_of_range_le h hd hdc hanti hz
  exact ⟨z + d e, hw, hcw, e, by rw [add_sub_cancel_left]⟩

end AddCommGroup

end TauCeti
