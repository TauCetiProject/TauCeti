/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame

/-!
# Cut-off frames indexed by pairs

Let `tᵢ` be finitely many trivializations of a complex vector bundle `F` in its atlas, `χᵢ` real
smooth functions supported in their base sets and `(bⱼ)` a basis of the model fibre. This file
indexes the cut-off frame sections `χᵢ tᵢ⁻¹ bⱼ` (`Bundle.Trivialization.cutoffFrameSection`) and
their coefficients `χᵢ bⱼ*(tᵢ ·)` (`Bundle.Trivialization.cutoffFrameCoeff`) by the pairs
`q = (i, j)`, as `TauCeti.cutoffFrame` and `TauCeti.cutoffFrameCoord`. When `∑ᵢ χᵢ² = 1`, every
smooth section is the sum of the cut-off frame sections times its coefficients
(`TauCeti.eq_sum_cutoffFrameCoord_smul_cutoffFrame`), a single sum over the pairs that restates
`ContMDiffSection.eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection`. At a single point it is enough
that `∑ᵢ χᵢ² = 1` there (`TauCeti.apply_eq_sum_cutoffFrameCoord_smul_cutoffFrame`); finitely many
`χᵢ` with `∑ᵢ χᵢ² = 1` on a given compact set exist by
`IsCompact.exists_sum_sq_eq_one_trivializationAt`.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F I]
  {ι κ : Type*} {t : ι → Trivialization W (π W F)} [∀ i, MemTrivializationAtlas (t i)]
  {χ : ι → C^∞⟮I, M; ℝ⟯}

variable (t) in
/-- The cut-off frame section `χᵢ tᵢ⁻¹ bⱼ` for the index `q = (i, j)`. -/
def cutoffFrame (hχ : ∀ i, tsupport (χ i) ⊆ (t i).baseSet) (b : Module.Basis κ ℂ W)
    (q : ι × κ) : Cₛ^∞⟮I; W, F⟯ :=
  (t q.1).cutoffFrameSection (χ q.1) (hχ q.1) (b q.2)

omit [∀ x, Module ℂ (F x)] [VectorBundle ℂ W F] in
/-- The cut-off frame section of index `q = (i, j)` is the cut-off frame section `χᵢ tᵢ⁻¹ bⱼ`. -/
theorem cutoffFrame_def (hχ : ∀ i, tsupport (χ i) ⊆ (t i).baseSet) (b : Module.Basis κ ℂ W)
    (q : ι × κ) : cutoffFrame t hχ b q = (t q.1).cutoffFrameSection (χ q.1) (hχ q.1) (b q.2) :=
  (rfl)

omit [∀ x, Module ℂ (F x)] [VectorBundle ℂ W F] in
@[simp]
theorem cutoffFrame_apply (hχ : ∀ i, tsupport (χ i) ⊆ (t i).baseSet) (b : Module.Basis κ ℂ W)
    (q : ι × κ) (x : M) :
    cutoffFrame t hχ b q x = (t q.1).cutoffFrameSection (χ q.1) (hχ q.1) (b q.2) x :=
  (rfl)

variable (t) in
/-- The cut-off frame coefficient `χᵢ bⱼ*(tᵢ ·)` for the index `q = (i, j)`. -/
def cutoffFrameCoord [FiniteDimensional ℂ W] (hχ : ∀ i, tsupport (χ i) ⊆ (t i).baseSet)
    (b : Module.Basis κ ℂ W) (q : ι × κ) : Cₛ^∞⟮I; W, F⟯ →ₗ[ℂ] C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  (t q.1).cutoffFrameCoeff (χ q.1) (hχ q.1) (b.coord q.2).toContinuousLinearMap

/-- The cut-off frame coefficient of index `q = (i, j)` is the cut-off frame coefficient
`χᵢ bⱼ*(tᵢ ·)`. -/
theorem cutoffFrameCoord_def [FiniteDimensional ℂ W] (hχ : ∀ i, tsupport (χ i) ⊆ (t i).baseSet)
    (b : Module.Basis κ ℂ W) (q : ι × κ) :
    cutoffFrameCoord t hχ b q =
      (t q.1).cutoffFrameCoeff (χ q.1) (hχ q.1) (b.coord q.2).toContinuousLinearMap :=
  (rfl)

@[simp]
theorem cutoffFrameCoord_apply [FiniteDimensional ℂ W] (hχ : ∀ i, tsupport (χ i) ⊆ (t i).baseSet)
    (b : Module.Basis κ ℂ W) (q : ι × κ) (h : Cₛ^∞⟮I; W, F⟯) :
    cutoffFrameCoord t hχ b q h =
      (t q.1).cutoffFrameCoeff (χ q.1) (hχ q.1) (b.coord q.2).toContinuousLinearMap h :=
  (rfl)

variable [Fintype ι] [Fintype κ] [FiniteDimensional ℂ W] (hχ : ∀ i, tsupport (χ i) ⊆ (t i).baseSet)
  (hχ1 : ∀ x, ∑ i, χ i x ^ 2 = 1) (b : Module.Basis κ ℂ W)

include hχ1 in
/-- A smooth section is the sum of the cut-off frame sections times its coefficients. -/
theorem eq_sum_cutoffFrameCoord_smul_cutoffFrame (h : Cₛ^∞⟮I; W, F⟯) :
    h = ∑ q, cutoffFrameCoord t hχ b q h • cutoffFrame t hχ b q := by
  simpa [cutoffFrameCoord_apply, cutoffFrame_def, Fintype.sum_prod_type] using
    h.eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection t χ hχ (fun x _ ↦ hχ1 x) b

omit hχ1 in
/-- At a point `x` with `∑ᵢ χᵢ(x)² = 1`, the value of a smooth section is the sum of the cut-off
frame vectors times its coefficients. -/
theorem apply_eq_sum_cutoffFrameCoord_smul_cutoffFrame (h : Cₛ^∞⟮I; W, F⟯) {x : M}
    (hx : ∑ i, χ i x ^ 2 = 1) :
    h x = ∑ q, cutoffFrameCoord t hχ b q h x • cutoffFrame t hχ b q x := by
  simpa [cutoffFrame_apply, Fintype.sum_prod_type,
    Bundle.Trivialization.cutoffFrameCoeff_apply] using
    Bundle.Trivialization.eq_sum_sum_smul_coord_smul_cutoffFrameSection_apply t χ hχ b (h x)
      fun _ ↦ hx

end TauCeti
