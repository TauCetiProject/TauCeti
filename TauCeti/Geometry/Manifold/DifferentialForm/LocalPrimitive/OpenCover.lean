/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Local primitives on an open cover

Having local primitives can be checked on open submanifolds: a one-form has a primitive near
every point if and only if its pullback to every member of an open cover does. This criterion
uses the existing predicate `TauCeti.IsPrimitiveOn`, with no regularity assumption on the form
and no completeness assumption on its coefficients.

Local primitives pull back along differentiable maps. Conversely, a local primitive of a
pullback descends near a point at which the map is a local diffeomorphism, by composing with a
local inverse (`IsLocalDiffeomorphAt.exists_isPrimitiveOn`). Applying this to open inclusions
gives `TauCeti.forall_exists_isPrimitiveOn_iff_openCover`.
-/

public section

open Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A differentiable pullback of a one-form with local primitives has local primitives. -/
theorem forall_exists_isPrimitiveOn_mpullback {φ : RoughForm I' M' F 1}
    (hφ : ∀ x, ∃ g : M' → F, ∃ U, x ∈ U ∧ IsPrimitiveOn φ g U)
    {f : M → M'} (hf : MDifferentiable I I' f) :
    ∀ x, ∃ g : M → F, ∃ U, x ∈ U ∧ IsPrimitiveOn (mpullback I I' f φ) g U := by
  intro x
  obtain ⟨g, U, hx, hg⟩ := hφ (f x)
  exact ⟨g ∘ f, f ⁻¹' U, hx, hg.mpullback hf⟩

/-- A local primitive of a pullback descends near the image of a point where the map is a
local diffeomorphism. -/
theorem _root_.IsLocalDiffeomorphAt.exists_isPrimitiveOn {n : ℕ∞ω}
    {φ : RoughForm I' M' F 1} {f : M → M'} {x : M}
    (hf : IsLocalDiffeomorphAt I I' n f x) (hn : n ≠ 0)
    (hφ : ∃ g : M → F, ∃ U, x ∈ U ∧ IsPrimitiveOn (mpullback I I' f φ) g U) :
    ∃ g : M' → F, ∃ U, f x ∈ U ∧ IsPrimitiveOn φ g U := by
  obtain ⟨g, U, hx, hg⟩ := hφ
  refine ⟨g ∘ hf.localInverse, hf.localInverse.source ∩ hf.localInverse ⁻¹' U,
    ⟨hf.localInverse_mem_source, ?_⟩,
    hf.isPrimitiveOn_comp_localInverse hn hg⟩
  simpa only [mem_preimage, hf.localInverse_left_inv hf.localInverse_mem_target] using hx

/-- A one-form has local primitives if and only if its pullback to each member of an open
cover has local primitives, read on that open submanifold. -/
theorem forall_exists_isPrimitiveOn_iff_openCover {φ : RoughForm I M F 1}
    {ι : Type*} (U : ι → TopologicalSpace.Opens M) (hU : ∀ x, ∃ i, x ∈ U i) :
    (∀ x, ∃ g : M → F, ∃ V, x ∈ V ∧ IsPrimitiveOn φ g V) ↔
      ∀ i, ∀ x : U i, ∃ g : U i → F, ∃ V, x ∈ V ∧
        IsPrimitiveOn (mpullback I I (Subtype.val : U i → M) φ) g V := by
  constructor
  · intro hφ i
    exact forall_exists_isPrimitiveOn_mpullback hφ
      (contMDiff_subtypeVal.mdifferentiable one_ne_zero)
  · intro hφ x
    obtain ⟨i, hx⟩ := hU x
    have hi := isLocalDiffeomorph_subtype_val (I := I) (n := 1) (⟨x, hx⟩ : U i)
    exact hi.exists_isPrimitiveOn one_ne_zero (hφ i ⟨x, hx⟩)

end TauCeti
