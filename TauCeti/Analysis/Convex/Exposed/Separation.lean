/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Separation

/-!
# Opposite exposing functionals at a common facet

A common facet of convex sets with the same affine span has opposite exposing
functionals if one set misses the relative interior of the other.
-/

public section

open Set

namespace IsExposed

open Module in
/-- Two convex sets with the same affine span admit opposite exposing functionals for a
common facet when the second set misses the relative interior of the first.

Adapted from `Mei/Analysis/Convex/Exposed/Separation.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex. -/
theorem exists_opposite_exposing {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {P Q F : Set V} (hF : IsExposed ℝ P F) (hG : IsExposed ℝ Q F)
    (hP : Convex ℝ P) (hQ : Convex ℝ Q) (hne : F.Nonempty)
    (hdim : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ P))
    (hspan : affineSpan ℝ P = affineSpan ℝ Q) (hdisj : Disjoint (intrinsicInterior ℝ P) Q) :
    ∃ l : V →L[ℝ] ℝ, F = l.toExposed P ∧ F = (-l).toExposed Q := by
  classical
  obtain ⟨q, hq⟩ := hne
  have hPne : P.Nonempty := ⟨q, hF.subset hq⟩
  have hQne : Q.Nonempty := ⟨q, hG.subset hq⟩
  obtain ⟨l, c, hcomp, hPsep, hQsep⟩ :=
    hP.exists_separating_of_disjoint_intrinsicInterior hQ hPne hQne
      (by rw [hspan]; exact subset_affineSpan ℝ Q) hdisj
  have hc : c = l q := le_antisymm (hQsep q (hG.subset hq)) (hPsep q (hF.subset hq))
  have hleP (x : V) (hx : x ∈ P) : l x ≤ l q := hc ▸ hPsep x hx
  have hleQ (x : V) (hx : x ∈ Q) : l q ≤ l x := hc ▸ hQsep x hx
  have he (x : V) (hx : x ∈ F) : l x = l q :=
    le_antisymm (hleP x (hF.subset hx)) (hleQ x (hG.subset hx))
  have hsubP : F ⊆ l.toExposed P := fun x hx =>
    ⟨hF.subset hx, fun y hy => (hleP y hy).trans_eq (he x hx).symm⟩
  have hsubQ : F ⊆ (-l).toExposed Q := fun x hx =>
    ⟨hG.subset hx, fun y hy => by simpa only [neg_apply, neg_le_neg_iff, he x hx] using hleQ y hy⟩
  have hproperP : l.toExposed P ≠ P := by
    intro hwhole
    apply hcomp
    ext v
    have hker := l.direction_affineSpan_le_ker_of_eq_toExposed hwhole.symm
    rw [direction_affineSpan] at hker
    exact LinearMap.mem_ker.mp (hker v.property)
  have hdir : vectorSpan ℝ P = vectorSpan ℝ Q := by
    simpa only [direction_affineSpan] using congrArg AffineSubspace.direction hspan
  have hproperQ : (-l).toExposed Q ≠ Q := by
    intro hwhole
    apply hcomp
    ext v
    have hker := (-l).direction_affineSpan_le_ker_of_eq_toExposed hwhole.symm
    rw [direction_affineSpan, ← hdir] at hker
    simpa only [ContinuousLinearMap.toLinearMap_neg, LinearMap.neg_apply, neg_eq_zero,
      LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.zero_apply]
      using LinearMap.mem_ker.mp (hker v.property)
  exact ⟨l, hF.eq_of_subset_of_finrank_add_one ⟨q, hq⟩ hdim
    ContinuousLinearMap.toExposed.isExposed hsubP hproperP,
    hG.eq_of_subset_of_finrank_add_one ⟨q, hq⟩ (by rw [← hdir]; exact hdim)
      ContinuousLinearMap.toExposed.isExposed hsubQ hproperQ⟩

end IsExposed
