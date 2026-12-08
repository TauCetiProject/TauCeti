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
the representative. Symmetry and equivalence of exactness follow on semimodules
by applying the ddᶜ condition twice.

## References

* P. Deligne, P. Griffiths, J. Morgan and D. Sullivan, *Real homotopy theory of
  Kähler manifolds*, §6, the `dᶜ`-diagram argument.
-/

public section

namespace TauCeti

section AddCommMonoid

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  {d dc : M →ₗ[R] M}

/-- The `ddᶜ`-lemma: a common cycle exact for either differential is `ddᶜ`-exact.
Square-zero and anticommutation conditions are supplied to its consequences separately. -/
def HasDDcLemma (d dc : M →ₗ[R] M) : Prop :=
  ∀ z, d z = 0 → dc z = 0 →
    (z ∈ LinearMap.range d ∨ z ∈ LinearMap.range dc) → z ∈ LinearMap.range (d ∘ₗ dc)

namespace HasDDcLemma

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
  constructor
  · intro h
    constructor
    · intro z hz
      obtain ⟨e, he⟩ := iff_forall_exists.mp h z
        (LinearMap.mem_ker.mp hz.1.1) (LinearMap.mem_ker.mp hz.1.2) (Or.inl hz.2)
      exact LinearMap.mem_range.mpr ⟨e, he⟩
    · intro z hz
      obtain ⟨e, he⟩ := iff_forall_exists.mp h z
        (LinearMap.mem_ker.mp hz.1.1) (LinearMap.mem_ker.mp hz.1.2) (Or.inr hz.2)
      exact LinearMap.mem_range.mpr ⟨e, he⟩
  · intro h
    apply iff_forall_exists.mpr
    intro z hz hcz hex
    have hmem : z ∈ LinearMap.range (d ∘ₗ dc) := by
      rcases hex with hex | hex
      · exact h.1 ⟨⟨LinearMap.mem_ker.mpr hz, LinearMap.mem_ker.mpr hcz⟩, hex⟩
      · exact h.2 ⟨⟨LinearMap.mem_ker.mpr hz, LinearMap.mem_ker.mpr hcz⟩, hex⟩
    obtain ⟨e, he⟩ := LinearMap.mem_range.mp hmem
    exact ⟨e, he⟩

/-- A `d`-cycle admits a common-cycle representative obtained by adding a `d`-boundary. -/
theorem exists_common_cycle_eq_add (h : HasDDcLemma d dc)
    (hd : ∀ a, d (d a) = 0) (hdc : ∀ a, dc (dc a) = 0)
    (hanti : ∀ a, d (dc a) + dc (d a) = 0) {z : M} (hz : d z = 0) :
    ∃ w, d w = 0 ∧ dc w = 0 ∧ ∃ e, w = z + d e := by
  have hdz : d (dc z) = 0 := by simpa only [hz, map_zero, add_zero] using hanti z
  obtain ⟨e, he⟩ := iff_forall_exists.mp h (dc z) hdz (hdc z) (Or.inr ⟨z, rfl⟩)
  refine ⟨z + d e, ?_, ?_, e, rfl⟩
  · rw [map_add, hz, hd, add_zero]
  · rw [map_add, ← he]
    exact hanti e

/-- A common cycle which is a `d`-boundary has a primitive killed by `dᶜ`. -/
theorem exists_dc_closed_primitive (h : HasDDcLemma d dc)
    (hdc : ∀ a, dc (dc a) = 0) {z : M}
    (hz : d z = 0) (hcz : dc z = 0) (hex : z ∈ LinearMap.range d) :
    ∃ a, dc a = 0 ∧ d a = z := by
  obtain ⟨e, he⟩ := iff_forall_exists.mp h z hz hcz (Or.inl hex)
  exact ⟨dc e, hdc e, he⟩

/-- With `dᶜ = 0`, the `ddᶜ`-lemma forces a square-zero `d` to vanish. -/
@[simp]
theorem zero_right_iff (hd : ∀ a, d (d a) = 0) : HasDDcLemma d 0 ↔ d = 0 := by
  constructor
  · intro h
    apply (LinearMap.range_le_bot_iff d).1
    intro z hz
    have hker : z ∈ LinearMap.ker d := by
      obtain ⟨a, rfl⟩ := hz
      exact LinearMap.mem_ker.mpr (hd a)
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
  refine ⟨f, ?_⟩
  calc
    dc (d f) = (z + dc (d e)) + dc (d f) := by rw [hze, zero_add]
    _ = z + (dc (d e) + dc (d f)) := add_assoc _ _ _
    _ = z := by rw [hef, add_zero]

/-- Under anticommutation the ddᶜ condition is symmetric in the differentials. -/
theorem iff_swap (hanti : ∀ a, d (dc a) + dc (d a) = 0) :
    HasDDcLemma d dc ↔ HasDDcLemma dc d :=
  ⟨fun h ↦ h.swap hanti, fun h ↦ h.swap fun a ↦ (add_comm _ _).trans (hanti a)⟩

/-- On common cycles the notions of d-exact and dᶜ-exact agree, without additive inverses. -/
theorem mem_range_iff (h : HasDDcLemma d dc)
    (hanti : ∀ a, d (dc a) + dc (d a) = 0) {z : M}
    (hz : d z = 0) (hcz : dc z = 0) :
    z ∈ LinearMap.range d ↔ z ∈ LinearMap.range dc := by
  constructor
  · intro hex
    obtain ⟨e, he⟩ := iff_forall_exists.mp (h.swap hanti) z hcz hz (Or.inr hex)
    exact LinearMap.range_comp_le_range d dc (LinearMap.mem_range.mpr ⟨e, he⟩)
  · intro hex
    obtain ⟨e, he⟩ := iff_forall_exists.mp h z hz hcz (Or.inr hex)
    exact LinearMap.range_comp_le_range dc d (LinearMap.mem_range.mpr ⟨e, he⟩)

end HasDDcLemma

end AddCommMonoid

section AddCommGroup

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
  {d dc : M →ₗ[R] M}

namespace HasDDcLemma

/-- A `d`-cycle admits a representative killed by both maps, modulo `d`-boundaries. -/
theorem exists_common_cycle_sub_mem_range (h : HasDDcLemma d dc)
    (hd : ∀ a, d (d a) = 0) (hdc : ∀ a, dc (dc a) = 0)
    (hanti : ∀ a, d (dc a) + dc (d a) = 0) {z : M} (hz : d z = 0) :
    ∃ w, d w = 0 ∧ dc w = 0 ∧ w - z ∈ LinearMap.range d := by
  obtain ⟨w, hw, hcw, e, rfl⟩ := h.exists_common_cycle_eq_add hd hdc hanti hz
  exact ⟨z + d e, hw, hcw, e, by rw [add_sub_cancel_left]⟩


end HasDDcLemma

end AddCommGroup

end TauCeti
