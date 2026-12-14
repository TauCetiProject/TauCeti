/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Ridge functions with prescribed directions

A *ridge function* on a real inner product space `E` is a function `x ↦ h ⟪a, x⟫` with a
direction `a ∈ E` and a continuous profile `h : ℝ → ℝ`: it is constant along the hyperplanes
orthogonal to `a`. For a set `Ω` of directions, `ridgeSpan Ω` is the linear span of the ridge
functions with direction in `Ω`. No finite dimension is needed to define it. With every direction
allowed it is the span of all ridge functions (`TauCeti.ridgeSpan_univ`), which is dense on compact
sets by `TauCeti.denseOnCompacts_span_ridge`.

## Main definitions

* `TauCeti.ridgeSpan Ω`: the span of the ridge functions `x ↦ h ⟪a, x⟫` with `a ∈ Ω` and `h`
  continuous.

## Main results

* `TauCeti.ridgeSpan_le_iff`: the universal property of `ridgeSpan Ω`.
* `TauCeti.ridgeSpan_union`, `TauCeti.ridgeSpan_univ_smul`: `ridgeSpan` turns unions into sums
  and depends only on the lines `{r • a : r ∈ ℝ}` through the directions `a ∈ Ω`.
* `TauCeti.const_mem_ridgeSpan_iff`, `TauCeti.ridgeSpan_eq_bot_iff`: `ridgeSpan Ω` contains the
  constants, and is nonzero, exactly when `Ω` is nonempty.
* `TauCeti.ridgeSpan_univ`: with every direction allowed, `ridgeSpan` is the span of all ridge
  functions.

## References

* Allan Pinkus, *Ridge Functions*, Cambridge Tracts in Mathematics 205, Cambridge University
  Press, 2015: p. 36 for the dependence on the lines through the directions.
-/

public section

open Set Submodule
open scoped Pointwise RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linear span of the ridge functions `x ↦ h ⟪a, x⟫` with direction `a ∈ Ω` and continuous
profile `h : ℝ → ℝ`. -/
def ridgeSpan (Ω : Set E) : Submodule ℝ (E → ℝ) :=
  span ℝ {f | ∃ a ∈ Ω, ∃ h : ℝ → ℝ, Continuous h ∧ (fun x => h ⟪a, x⟫) = f}

/-- A ridge function with direction in `Ω` lies in `ridgeSpan Ω`. -/
theorem compInner_mem_ridgeSpan {Ω : Set E} {a : E} (ha : a ∈ Ω) {h : ℝ → ℝ}
    (hh : Continuous h) : (fun x => h ⟪a, x⟫) ∈ ridgeSpan Ω :=
  subset_span ⟨a, ha, h, hh, rfl⟩

/-- A submodule contains `ridgeSpan Ω` exactly when it contains every ridge function with
direction in `Ω`. -/
theorem ridgeSpan_le_iff {Ω : Set E} {p : Submodule ℝ (E → ℝ)} :
    ridgeSpan Ω ≤ p ↔ ∀ a ∈ Ω, ∀ h : ℝ → ℝ, Continuous h → (fun x => h ⟪a, x⟫) ∈ p := by
  refine span_le.trans ⟨fun hp a ha h hh => hp ⟨a, ha, h, hh, rfl⟩, ?_⟩
  rintro hp _ ⟨a, ha, h, hh, rfl⟩
  exact hp a ha h hh

/-- `ridgeSpan` is monotone in the set of directions. -/
@[gcongr]
theorem ridgeSpan_mono {Ω Ω' : Set E} (h : Ω ⊆ Ω') : ridgeSpan Ω ≤ ridgeSpan Ω' :=
  ridgeSpan_le_iff.mpr fun _ ha _ hh => compInner_mem_ridgeSpan (h ha) hh

/-- With no directions, `ridgeSpan` is the zero submodule. -/
@[simp]
theorem ridgeSpan_empty : ridgeSpan (∅ : Set E) = ⊥ := by
  simp [ridgeSpan]

/-- The ridge functions with direction in a union span the sum of the two spans. -/
theorem ridgeSpan_union (Ω₁ Ω₂ : Set E) :
    ridgeSpan (Ω₁ ∪ Ω₂) = ridgeSpan Ω₁ ⊔ ridgeSpan Ω₂ :=
  le_antisymm
    (ridgeSpan_le_iff.mpr fun _ ha _ hh => ha.elim
      (fun ha => mem_sup_left (compInner_mem_ridgeSpan ha hh))
      (fun ha => mem_sup_right (compInner_mem_ridgeSpan ha hh)))
    (sup_le (ridgeSpan_mono subset_union_left) (ridgeSpan_mono subset_union_right))

/-- A ridge function with direction `r • a` is a ridge function with direction `a`, so
`ridgeSpan Ω'` lies in `ridgeSpan Ω` when every direction in `Ω'` is a real multiple of one
in `Ω`. -/
theorem ridgeSpan_le_of_subset_univ_smul {Ω Ω' : Set E} (h : Ω' ⊆ (univ : Set ℝ) • Ω) :
    ridgeSpan Ω' ≤ ridgeSpan Ω := by
  refine ridgeSpan_le_iff.mpr fun b hb k hk => ?_
  obtain ⟨r, -, a, ha, rfl⟩ := h hb
  simpa only [real_inner_smul_left] using
    compInner_mem_ridgeSpan ha (h := fun t => k (r * t)) (by fun_prop)

/-- `ridgeSpan Ω` depends only on the union of the lines through the points of `Ω`. -/
@[simp]
theorem ridgeSpan_univ_smul (Ω : Set E) : ridgeSpan ((univ : Set ℝ) • Ω) = ridgeSpan Ω :=
  le_antisymm (ridgeSpan_le_of_subset_univ_smul subset_rfl)
    (ridgeSpan_mono fun a ha => ⟨1, mem_univ 1, a, ha, one_smul ℝ a⟩)

/-- For a nonempty set of directions, `ridgeSpan Ω` contains the constant functions. -/
theorem const_mem_ridgeSpan {Ω : Set E} (hΩ : Ω.Nonempty) (c : ℝ) :
    Function.const E c ∈ ridgeSpan Ω :=
  compInner_mem_ridgeSpan hΩ.some_mem (h := fun _ => c) continuous_const

/-- `ridgeSpan Ω` is the zero submodule exactly when `Ω` is empty. -/
@[simp]
theorem ridgeSpan_eq_bot_iff {Ω : Set E} : ridgeSpan Ω = ⊥ ↔ Ω = ∅ := by
  refine ⟨fun h => not_nonempty_iff_eq_empty.mp fun hΩ => ?_, fun h => h ▸ ridgeSpan_empty⟩
  have h1 : Function.const E (1 : ℝ) ∈ ridgeSpan Ω := const_mem_ridgeSpan hΩ 1
  rw [h, mem_bot] at h1
  exact one_ne_zero (congrFun h1 0)

/-- A nonzero constant function lies in `ridgeSpan Ω` exactly when `Ω` is nonempty. -/
theorem const_mem_ridgeSpan_iff {Ω : Set E} {c : ℝ} (hc : c ≠ 0) :
    Function.const E c ∈ ridgeSpan Ω ↔ Ω.Nonempty := by
  refine ⟨fun h => ne_empty_iff_nonempty.mp fun hΩ => hc ?_, fun hΩ => const_mem_ridgeSpan hΩ c⟩
  rw [hΩ, ridgeSpan_empty, mem_bot] at h
  exact congrFun h 0

/-- With every direction allowed, `ridgeSpan` is the span of all ridge functions, the span that
`TauCeti.denseOnCompacts_span_ridge` shows to be dense on compact sets. -/
theorem ridgeSpan_univ :
    ridgeSpan (univ : Set E) =
      span ℝ {g : E → ℝ | ∃ (a : E) (h : ℝ → ℝ), Continuous h ∧ g = fun x => h ⟪a, x⟫} := by
  unfold ridgeSpan
  congr 1
  ext g
  exact ⟨fun ⟨a, _, h, hh, hg⟩ => ⟨a, h, hh, hg.symm⟩,
    fun ⟨a, h, hh, hg⟩ => ⟨a, mem_univ a, h, hh, hg.symm⟩⟩

end TauCeti
