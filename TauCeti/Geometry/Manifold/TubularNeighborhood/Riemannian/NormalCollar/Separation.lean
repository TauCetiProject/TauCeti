/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.NormalCollar.Sides
public import TauCeti.Geometry.Manifold.LocallyFlat.Separation
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Separation by a normal collar

An interval collar `c : M × ℝ → N` with source `M × (-ε, ε)` and zero slice `f` is
reparametrized by the real line to a bicollar of `f` whose points at depths `1` and `-1` lie on
the positive and negative sides of `c`. This file proves:

* `TauCeti.NormalCollar.exists_sideBicollar`: the reparametrized bicollar, with its points at
  depths `1` and `-1` on the positive and negative sides of `c`;
* `TauCeti.NormalCollar.exists_components_of_not_isPreconnected_compl`: if `f M` separates a
  preconnected space, its complement has two open connected components, containing the positive
  and the negative side of `c` respectively, and each closes up by adjoining `f M`.
-/

public section

open Set Function

namespace TauCeti.NormalCollar

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {c : OpenPartialHomeomorph (M × ℝ) N} {ε : ℝ} {f : M → N}

/-- Reparametrize an open interval collar by the real line to a bicollar sending depth `1` into
the positive side and depth `-1` into the negative side of the collar. -/
theorem exists_sideBicollar (hc : c.source = univ ×ˢ Ioo (-ε) ε)
    (hε : 0 < ε) (hc0 : ∀ x, c (x, 0) = f x) :
    ∃ b : M × ℝ → N, IsBicollar f b ∧
      ∀ x, b (x, 1) ∈ sidePos c ε ∧ b (x, -1) ∈ sideNeg c ε := by
  let e := OpenPartialHomeomorph.univBall (0 : ℝ) ε
  let E := (OpenPartialHomeomorph.refl M).prod e
  have he : e.target = Ioo (-ε) ε := by
    rw [OpenPartialHomeomorph.univBall_target 0 hε, Real.ball_eq_Ioo]
    simp
  have hE : E.target = c.source := by
    rw [OpenPartialHomeomorph.prod_target, OpenPartialHomeomorph.refl_target, he, hc]
  let b := E.trans' c hE
  have hb : b.source = univ := by
    rw [OpenPartialHomeomorph.trans'_source, OpenPartialHomeomorph.prod_source,
      OpenPartialHomeomorph.refl_source, OpenPartialHomeomorph.univBall_source, univ_prod_univ]
  have hb_apply (x : M) (t : ℝ) : b (x, t) = c (x, e t) := by
    rw [OpenPartialHomeomorph.trans'_apply, OpenPartialHomeomorph.prod_apply,
      OpenPartialHomeomorph.refl_apply]
    simp only [id_eq]
  have he_sign (t : ℝ) : e t = (ε / √(1 + ‖t‖ ^ 2)) * t := by
    rw [OpenPartialHomeomorph.univBall_apply hε]
    simp only [vadd_eq_add, add_zero, smul_eq_mul]
  refine ⟨b, ⟨b.isOpenEmbedding hb, fun x ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [hb_apply, OpenPartialHomeomorph.univBall_apply_zero, hc0]
  · have hmem (t : ℝ) : e t ∈ Ioo (-ε) ε :=
      he ▸ e.map_source (by simp [e])
    rw [hb_apply, hb_apply, sidePos_def, sideNeg_def]
    refine ⟨⟨(x, e 1), ⟨mem_univ _, ?_, (hmem 1).2⟩, rfl⟩,
      ⟨(x, e (-1)), ⟨mem_univ _, (hmem (-1)).1, ?_⟩, rfl⟩⟩
    · rw [he_sign]
      positivity
    · rw [he_sign]
      exact mul_neg_of_pos_of_neg (by positivity) (by norm_num)

/-- The two complementary components of a separating interval collar contain its
positive and negative sides, respectively. -/
theorem exists_components_of_not_isPreconnected_compl
    [ConnectedSpace M] [PreconnectedSpace N]
    (hc : c.source = univ ×ˢ Ioo (-ε) ε) (hε : 0 < ε)
    (hc0 : ∀ x, c (x, 0) = f x) (hclosed : IsClosed (range f))
    (hsep : ¬ IsPreconnected (range f)ᶜ) :
    ∃ A B : Set N, IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧
      A ∪ B = (range f)ᶜ ∧ sidePos c ε ⊆ A ∧ sideNeg c ε ⊆ B ∧
      closure A = A ∪ range f ∧ closure B = B ∪ range f := by
  obtain ⟨b, hb, hsign⟩ := exists_sideBicollar hc hε hc0
  let x := Classical.arbitrary M
  obtain ⟨hA, hB, ha, hb', hd, hu, -, -, hca, hcb⟩ :=
    hb.components_of_not_isPreconnected_compl hclosed x hsep
  exact ⟨_, _, hA, hB, ha, hb', hd, hu,
    (isPreconnected_sidePos hc).subset_connectedComponentIn (hsign x).1
      (disjoint_range_sidePos hc hc0).subset_compl_left,
    (isPreconnected_sideNeg hc).subset_connectedComponentIn (hsign x).2
      (disjoint_range_sideNeg hc hc0).subset_compl_left, hca, hcb⟩

end TauCeti.NormalCollar
