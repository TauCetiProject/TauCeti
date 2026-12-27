/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# The Minkowski space of a totally complex field

When the number field `K` is totally complex, its mixed space `ℝ^{r₁} × ℂ^{r₂}` has no real
factor, so it is, measure-preservingly, the space `ℂ^f` of complex functions on the infinite places
of `K`, with `a ∈ K` going to `v ↦ φ_v(a)` for the embedding `φ_v = v.embedding` inducing `v`.
This is the analogue for `K` of
`NumberField.IsCMField.exists_measurePreserving_mixedSpace_maximalRealSubfield`, which treats the
maximal real subfield of a CM field.

## Main declarations

* `NumberField.IsTotallyComplex.exists_measurePreserving_mixedSpace`: the Minkowski space of a
  totally complex field `K` is `ℂ^f`, measure-preservingly.
-/

public section

open NumberField NumberField.InfinitePlace MeasureTheory

namespace NumberField.IsTotallyComplex

variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]

open scoped Classical in
/-- The mixed space of a totally complex field `K` is, measure preservingly, the space of complex
functions on the infinite places of `K`, with the image of `a ∈ K` going to
`v ↦ v.embedding a`. -/
theorem exists_measurePreserving_mixedSpace :
    ∃ e : mixedEmbedding.mixedSpace K ≃ₗ[ℝ] (InfinitePlace K → ℂ), MeasurePreserving e ∧
      ∀ a : K, e (mixedEmbedding K a) = fun v ↦ v.embedding a := by
  -- `K` has no real place, and its complex places are all its places
  have : IsEmpty {w : InfinitePlace K // w.IsReal} :=
    ⟨fun w ↦ not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w.val) w.property⟩
  let σ : InfinitePlace K ≃ {w : InfinitePlace K // w.IsComplex} :=
    (Equiv.subtypeUnivEquiv IsTotallyComplex.isComplex).symm
  refine ⟨.uniqueProd ≪≫ₗ .funCongrLeft ℝ ℂ σ, ?_, fun a ↦ funext fun v ↦ ?_⟩
  · have h_snd : MeasurePreserving (Prod.snd : mixedEmbedding.mixedSpace K →
        ({w : InfinitePlace K // w.IsComplex} → ℂ)) := by
      rw [Measure.volume_eq_prod,
        Measure.volume_pi_eq_dirac (ι := {w : InfinitePlace K // w.IsReal})]
      exact measurePreserving_snd
    exact ((volume_measurePreserving_piCongrLeft _ σ).symm _).comp h_snd
  · simp [σ, LinearEquiv.funCongrLeft_apply]

end NumberField.IsTotallyComplex
