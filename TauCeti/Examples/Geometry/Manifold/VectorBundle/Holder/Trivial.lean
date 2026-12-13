/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holder.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The constant section of the trivial line in `C^{k,α}`

The Hölder norm of a section of a vector bundle (`TauCeti.HolderSection`) is the maximum over the
charts of a finite bundle atlas of the `C^{k,α}` norms of its readings, each the sum of the
supremum norms of the derivatives through order `k` and of the `α`-Hölder seminorm of the `k`-th
derivative. On the trivial line over a nonempty base, the constant section `1` reads as the
constant `1` in every chart. So its supremum norm is `1`, its derivatives of positive order and
its Hölder seminorm vanish, and its Hölder norm is `1`
(`TauCeti.Examples.HolderSectionTrivial.norm_ofSection_one`). The seminorm alone would give `0`
here: the supremum term is what makes the Hölder norm a norm.
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold NNReal ContDiff

namespace TauCeti.Examples.HolderSectionTrivial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (A : FiniteBundleAtlas E M ℝ (Trivial M ℝ)) (k : ℕ)
  {α : ℝ≥0} (hα : α ≤ 1)

include hα in
/-- The constant section `1` of the trivial line has `C^{k,α}` readings, for `α ≤ 1`. -/
theorem memHolderSection_one : A.MemHolderSection k α (fun _ ↦ (1 : ℝ) : ∀ x, Trivial M ℝ x) :=
  A.memHolderSection_of_contMDiff (n := ∞) (mod_cast le_top) hα (Trivial.contMDiff_mk_const 1)

/-- **The constant section `1` of the trivial line has Hölder norm `1`** over a nonempty base. -/
theorem norm_ofSection_one [Nonempty M] :
    ‖HolderSection.ofSection _ (memHolderSection_one A k hα)‖ = 1 := by
  set w := HolderSection.ofSection _ (memHolderSection_one A k hα)
  -- Every chart component of `w` is the constant `1`.
  have hw (i : Fin A.n) (y : A.image i) :
      (w : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) ℝ) i y = 1 := by
    rw [HolderSection.ofSection_apply, FiniteBundleAtlas.coord_def,
      Trivial.eq_trivialization M ℝ (A.triv i), Trivial.trivialization_apply]
  have hcomp (i : Fin A.n) [Nonempty (A.image i)] :
      ‖(w : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) ℝ) i‖ = 1 := by
    rw [CkHolderSpaceOn.norm_eq_norm_of_forall_apply_eq (hw i), norm_one]
  refine le_antisymm (w.norm_le_of_forall_norm_component_le zero_le_one fun i ↦ ?_) ?_
  · rcases isEmpty_or_nonempty (A.image i) with hi | hi
    · rw [show (w : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) ℝ) i = 0 from
        CkHolderSpaceOn.ext isEmptyElim, norm_zero]
      exact zero_le_one
    · exact (hcomp i).le
  · -- Some chart domain contains a point of `M`, so its image is nonempty.
    obtain ⟨x⟩ := ‹Nonempty M›
    obtain ⟨i, hi⟩ := mem_iUnion.1 (A.iUnion_dom ▸ mem_univ x : x ∈ ⋃ i, A.dom i)
    have : Nonempty (A.image i) := ⟨⟨A.chart i x, A.mem_image.2 ⟨x, hi, rfl⟩⟩⟩
    exact (hcomp i).symm.trans_le (w.norm_component_le i)

end TauCeti.Examples.HolderSectionTrivial
