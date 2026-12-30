/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial

/-!
# Cut-off frames of a trivial bundle

The trivialization of a trivial bundle `M × F` is global, so every function is a cutoff for it
(`Bundle.Trivial.tsupport_subset_baseSet_trivialization`) and its frames need no cutoff. For the
constant cutoff `1`, the cut-off frame sections (`Bundle.Trivialization.cutoffFrameSection`) are the
constant sections (`Bundle.Trivialization.cutoffFrameSection_one`), and for the trivial line bundle
`M × ℂ` the cut-off frame coefficient (`Bundle.Trivialization.cutoffFrameCoeff`) of a section is the
section, read as a function (`Bundle.Trivialization.cutoffFrameCoeff_one_id`). A function `f`, read
as a section of the trivial line bundle, is `f` times the constant section `1`
(`ContMDiffSection.smul_trivialConst_one`).
-/

public section

open Bundle
open scoped ContDiff Manifold

/-- Every function on `M` is supported in the base set of the global trivialization of a trivial
bundle over `M`. -/
theorem Bundle.Trivial.tsupport_subset_baseSet_trivialization {M : Type*} [TopologicalSpace M]
    (F : Type*) [TopologicalSpace F] {α : Type*} [Zero α] (f : M → α) :
    tsupport f ⊆ (Bundle.Trivial.trivialization M F).baseSet :=
  Set.subset_univ _

namespace Bundle.Trivialization

/-- The cut-off frame sections of a trivial bundle for the constant cutoff `1` are the constant
sections. -/
@[simp]
theorem cutoffFrameSection_one {𝕜 : Type*} [NontriviallyNormedField 𝕜] {EM : Type*}
    [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
    {I : ModelWithCorners 𝕜 EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {n : ℕ∞ω}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (t : Trivialization F (π F (Bundle.Trivial M F))) [MemTrivializationAtlas t]
    (h : tsupport (1 : C^n⟮I, M; 𝕜⟯) ⊆ t.baseSet) (v : F) :
    t.cutoffFrameSection 1 h v = ContMDiffSection.trivialConst I M n v := by
  obtain rfl := Bundle.Trivial.eq_trivialization M F t
  ext x
  rw [cutoffFrameSection_apply]
  simp

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {n : ℕ∞ω}

/-- The value at `x` of a cut-off frame coefficient of a section `s` of a trivial complex bundle,
for the constant cutoff `1` and a functional `ℓ` on the fibre, is `ℓ (s x)`. -/
theorem cutoffFrameCoeff_one_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (t : Trivialization W (π W (Bundle.Trivial M W))) [MemTrivializationAtlas t]
    (h : tsupport (1 : C^n⟮I, M; ℝ⟯) ⊆ t.baseSet) (ℓ : W →L[ℂ] ℂ)
    (s : Cₛ^n⟮I; W, Bundle.Trivial M W⟯) (x : M) :
    t.cutoffFrameCoeff 1 h ℓ s x = ℓ (s x) := by
  obtain rfl := Bundle.Trivial.eq_trivialization M W t
  rw [cutoffFrameCoeff_apply]
  simp

/-- The cut-off frame coefficient of a section of the trivial line bundle, for the constant cutoff
`1` and the identity functional, is the section, read as a function. -/
@[simp]
theorem cutoffFrameCoeff_one_id
    (t : Trivialization ℂ (π ℂ (Bundle.Trivial M ℂ))) [MemTrivializationAtlas t]
    (h : tsupport (1 : C^n⟮I, M; ℝ⟯) ⊆ t.baseSet) (s : Cₛ^n⟮I; ℂ, Bundle.Trivial M ℂ⟯) :
    t.cutoffFrameCoeff 1 h (.id ℂ ℂ) s = ContMDiffSection.trivialEquiv s :=
  ContMDiffMap.ext fun x ↦ by
    rw [cutoffFrameCoeff_one_apply, ContMDiffSection.trivialEquiv_apply,
      ContinuousLinearMap.id_apply]

end Bundle.Trivialization

namespace ContMDiffSection

/-- A complex-valued function `f` on a real manifold, read as a section of the trivial line bundle,
is `f` times the constant section `1`. -/
@[simp]
theorem smul_trivialConst_one {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
    [ChartedSpace HM M] {n : ℕ∞ω} (f : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    f • trivialConst I M n (1 : ℂ) = trivialEquiv.symm f := by
  ext x
  rw [smul_apply_of_normedAlgebra]
  simp

end ContMDiffSection
