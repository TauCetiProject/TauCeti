/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Map
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare

/-!
# De Rham cohomology of a normed space

A real normed space `E`, viewed as a manifold over its own model `𝓘(ℝ, E)`, is star-convex
about the origin. The Poincaré lemma (`StarConvex.exists_contDiffOn_forall_extDeriv_eq`) therefore
provides a smooth primitive for every closed smooth form of positive degree, so the de Rham
cohomology of `E` vanishes in every positive degree. Together with the degree-zero computation
`TauCeti.finrank_deRhamCohomology_zero`, this computes `H^•_dR(E)` completely.

No finite dimensionality or completeness of `E` is needed: the coefficients are real, and the
primitive is an integral of real-valued alternating maps.

## Main declarations

* `TauCeti.exactForms_succ_eq_closedForms_normedSpace`: every closed smooth form of positive
  degree on `E` is exact.
* `TauCeti.subsingleton_deRhamCohomology_normedSpace`: `H^(k+1)_dR(E) = 0`.
* `TauCeti.mpullback_sub_mpullback_mem_exactForms_of_mextDerivₗ_eq` and
  `TauCeti.mpullback_mem_exactForms_iff_of_mextDerivₗ_eq`: two smooth forms of positive degree on
  `E` with the same exterior derivative pull back along any smooth map to forms differing by an
  exact form. So whether a map pulls a primitive of a closed form back to an exact form does not
  depend on the primitive, as for the exactness of a Lagrangian submanifold of a symplectic vector
  space.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 17, the Poincaré lemma.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The Poincaré lemma on a normed space.** Every closed smooth real form of positive degree
on `E` is the exterior derivative of a smooth form. -/
theorem exactForms_succ_eq_closedForms_normedSpace (k : ℕ) :
    exactForms 𝓘(ℝ, E) E (k + 1) = closedForms 𝓘(ℝ, E) E (k + 1) := by
  refine le_antisymm (exactForms_le_closedForms _ _) fun φ hφ ↦ ?_
  have hsmooth : ContDiff ℝ ∞ φ.val := isSmoothForm_modelSpace_iff.mp φ.isSmoothForm
  have hclosed (y : E) (_ : y ∈ Set.univ) : extDeriv φ.val y = 0 := by
    rw [← mextDeriv_eq_extDeriv, (mem_closedForms _ φ).mp hφ]
    -- The two zeros differ only through the identification `TangentSpace 𝓘(ℝ, E) y = E`.
    rfl
  obtain ⟨α, hα, -, hdα⟩ := (starConvex_univ (0 : E)).exists_contDiffOn_forall_extDeriv_eq
    isOpen_univ le_top hsmooth.contDiffOn hclosed
  have hαs : IsSmoothForm 𝓘(ℝ, E) ∞ (α : RoughForm 𝓘(ℝ, E) E ℝ k) :=
    isSmoothForm_modelSpace_iff.mpr (contDiffOn_univ.mp hα)
  rw [exactForms_succ]
  refine ⟨⟨α, hαs.mem_smoothBundleForms⟩, Subtype.ext (funext fun x ↦ ?_)⟩
  rw [mextDerivₗ_apply, mextDeriv_eq_extDeriv]
  exact hdα x (Set.mem_univ x)

/-- **The de Rham cohomology of a normed space vanishes in positive degrees.** -/
theorem subsingleton_deRhamCohomology_normedSpace (k : ℕ) :
    Subsingleton (deRhamCohomology 𝓘(ℝ, E) E (k + 1)) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective _ _ c
  rw [deRhamCohomology.mk_eq_zero_iff, exactForms_succ_eq_closedForms_normedSpace]
  exact φ.property

variable {E} {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I 2 N]

/-- **Pullbacks of two primitives differ by an exact form.** If two smooth forms `α`, `α'` of
positive degree on a normed space have the same exterior derivative, then `α - α'` is closed,
hence exact by the Poincaré lemma, and so its pullback along any smooth map `f` is exact. -/
theorem mpullback_sub_mpullback_mem_exactForms_of_mextDerivₗ_eq {k : ℕ}
    {α α' : SmoothForm 𝓘(ℝ, E) E ℝ (k + 1)}
    (h : mextDerivₗ 𝓘(ℝ, E) (k + 1) α = mextDerivₗ 𝓘(ℝ, E) (k + 1) α') {f : N → E}
    (hf : ContMDiff I 𝓘(ℝ, E) ∞ f) :
    SmoothForm.mpullback f hf α - SmoothForm.mpullback f hf α' ∈ exactForms I N (k + 1) := by
  have hclosed : α - α' ∈ closedForms 𝓘(ℝ, E) E (k + 1) := by
    rw [mem_closedForms_iff_mextDerivₗ_eq_zero, map_sub, h, sub_self]
  have hexact : α - α' ∈ exactForms 𝓘(ℝ, E) E (k + 1) := by
    rwa [exactForms_succ_eq_closedForms_normedSpace]
  rw [← map_sub, ← closedForms.coe_mpullback f hf (k + 1) ⟨α - α', hclosed⟩]
  exact closedForms.mpullback_mem_exactForms f hf (k + 1) _ hexact

/-- **Exactness of a pullback does not depend on the primitive.** If two smooth forms `α`, `α'`
of positive degree on a normed space have the same exterior derivative, then a smooth map `f`
pulls `α` back to an exact form exactly when it pulls `α'` back to an exact form. -/
theorem mpullback_mem_exactForms_iff_of_mextDerivₗ_eq {k : ℕ}
    {α α' : SmoothForm 𝓘(ℝ, E) E ℝ (k + 1)}
    (h : mextDerivₗ 𝓘(ℝ, E) (k + 1) α = mextDerivₗ 𝓘(ℝ, E) (k + 1) α') {f : N → E}
    (hf : ContMDiff I 𝓘(ℝ, E) ∞ f) :
    SmoothForm.mpullback f hf α ∈ exactForms I N (k + 1) ↔
      SmoothForm.mpullback f hf α' ∈ exactForms I N (k + 1) := by
  have hd := mpullback_sub_mpullback_mem_exactForms_of_mextDerivₗ_eq h hf
  exact ⟨fun hα ↦ by simpa using (exactForms I N (k + 1)).sub_mem hα hd,
    fun hα' ↦ by simpa using (exactForms I N (k + 1)).add_mem hd hα'⟩

end TauCeti
