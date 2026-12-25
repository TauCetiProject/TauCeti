/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Triangular shears of finite product measures

Let `ι` be a finite type with a well-founded relation `<`. A *triangular shear* of the product
`∀ i, α i` multiplies the coordinate `x i` on the right by an element `h i x` that depends only on
the coordinates `x j` with `j < i`. The functions `h i` need only be measurable. Such a map
preserves every product of σ-finite right-invariant measures: it is a composite of maps that
change one coordinate each, and each of these preserves the product measure by
`TauCeti.measurePreserving_update_mul_of_dependsOn`.

For copies of `ℝ` this says that a measurable map of unitriangular shape preserves Lebesgue
measure, with no differentiability assumption.

## Main results

* `TauCeti.measurePreserving_pi_mul_of_dependsOn`: a triangular shear preserves the product
  measure; its additive form is `TauCeti.measurePreserving_pi_add_of_dependsOn`.
-/

public section

open Function MeasureTheory

namespace TauCeti

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]

/-- **A triangular shear preserves product measures.** Let `<` be a well-founded relation on a
finite type `ι`, and let `h i x` be measurable in `x` and depend only on the coordinates `x j` with
`j < i`. Then `x ↦ (i ↦ x i * h i x)` preserves every product of σ-finite right-invariant
measures. -/
@[to_additive /-- **A triangular shear preserves product measures.** Let `<` be a well-founded
relation on a finite type `ι`, and let `h i x` be measurable in `x` and depend only on the
coordinates `x j` with `j < i`. Then `x ↦ (i ↦ x i + h i x)` preserves every product of σ-finite
right-invariant measures. -/]
theorem measurePreserving_pi_mul_of_dependsOn [LT ι] [WellFoundedLT ι]
    [∀ i, Mul (α i)] [∀ i, MeasurableMul₂ (α i)] [∀ i, (μ i).IsMulRightInvariant]
    {h : ∀ i, (∀ j, α j) → α i} (hm : ∀ i, Measurable (h i))
    (hd : ∀ i, DependsOn (h i) {j | j < i}) :
    MeasurePreserving (fun x i ↦ x i * h i x) (Measure.pi μ) (Measure.pi μ) := by
  classical
  -- Shear only the coordinates in `s`, by induction on `s`, adding a minimal coordinate last.
  suffices H : ∀ s : Finset ι, MeasurePreserving
      (fun x i ↦ if i ∈ s then x i * h i x else x i) (Measure.pi μ) (Measure.pi μ) by
    simpa using H Finset.univ
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using! MeasurePreserving.id (Measure.pi μ)
  obtain ⟨a, has, ha⟩ := wellFounded_lt.has_min (s : Set ι) hs
  have hda : DependsOn (h a) {a}ᶜ := (hd a).mono fun j hj hja ↦
    ha a has (by simpa [Set.mem_singleton_iff.1 hja] using hj)
  convert (measurePreserving_update_mul_of_dependsOn μ a (hm a) hda).comp
    (ih _ (Finset.erase_ssubset has)) using 1
  funext x i
  -- The coordinates below `a` are not in `s`, so `h a` still sees the values of `x`.
  have hx : h a (fun i ↦ if i ∈ s.erase a then x i * h i x else x i) = h a x :=
    hd a fun j hj ↦ ite_eq_right fun hjs ↦ ha j (Finset.mem_of_mem_erase hjs) hj
  by_cases hi : i = a
  · subst hi
    rw [comp_apply, update_self, hx]
    simp [Finset.mem_coe.1 has]
  · simp [hi]

end TauCeti
