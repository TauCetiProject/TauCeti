/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Permutations of restricted product measures

For a finite product with equal factors, permutations of the coordinates preserve
product measure restricted to sets invariant under the permutation.
-/

public section

open Function Set

namespace MeasureTheory

variable {ι A : Type*} [Fintype ι] [MeasurableSpace A]

/-- Permuting the coordinates preserves a product measure with equal factors
restricted to a set stable under the permutation and its inverse. -/
theorem measurePreserving_piCongrLeft_restrict (μ : Measure A) [SigmaFinite μ]
    (e : Equiv.Perm ι) (s : Set (ι → A)) (hs : ∀ x, x ∘ e.symm ∈ s ↔ x ∈ s) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ A) e)
      ((Measure.pi fun _ ↦ μ).restrict s) ((Measure.pi fun _ ↦ μ).restrict s) := by
  let f := MeasurableEquiv.piCongrLeft (fun _ ↦ A) e
  have hf : MeasurePreserving f (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ ↦ μ) e
  have hpre : f ⁻¹' s = s := by
    have happly (x : ι → A) : f x = x ∘ e.symm := by
      funext i
      simp only [f, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
        eq_rec_constant, Function.comp_apply]
    ext x
    rw [mem_preimage, happly, hs x]
  simpa only [hpre] using hf.restrict_preimage_emb f.measurableEmbedding s

end MeasureTheory
