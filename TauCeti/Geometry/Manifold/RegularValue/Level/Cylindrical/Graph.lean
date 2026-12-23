/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.RegularValue.Level.Graph
import TauCeti.Geometry.Manifold.SmoothEmbedding.PartialDiffeomorph

/-!
# Embedded graphs of transverse levels in cylindrical coordinates

If the height derivative is bounded away from zero in a cylindrical slab and the
central values are close to the target level, each vertical line meets the level
once. The resulting smooth graph parametrizes the part of the level in the open slab.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Theorem 46.1.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Function Manifold Set
open scoped ContDiff Manifold Topology

namespace PartialDiffeomorph

variable {E H P E' H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace P] [ChartedSpace H P]
  [TopologicalSpace M] [ChartedSpace H' M]
  {n : ℕ∞ω} [IsManifold I n P] [IsManifold J n M]

variable [CompleteSpace E]

/-- A transverse level close to the values at a reference height gives an embedded copy of the
cross-section. Its image is exactly the intersection of the level and the open coordinate slab.
The quantitative tolerance uses the distance from the reference height to the nearer endpoint. -/
theorem exists_isSmoothEmbedding_levelGraph
    (Φ : PartialDiffeomorph (I.prod 𝓘(ℝ)) J (P × ℝ) M n) {f : M → ℝ}
    {a b x₀ m c : ℝ} (hf : ContMDiffOn J 𝓘(ℝ) n f (Φ '' (univ ×ˢ Ioo a b)))
    (hn : 1 ≤ n) (hm : 0 < m) (hslab : (univ ×ˢ Ioo a b) ⊆ Φ.source)
    (hderiv : ∀ q t, t ∈ Ioo a b → m ≤ |deriv (fun s ↦ f (Φ (q, s))) t|)
    (hcenter : ∀ q, |f (Φ (q, x₀)) - c| < m * min (x₀ - a) (b - x₀)) :
    ∃ h : P → ℝ, ContMDiff I 𝓘(ℝ) n h ∧ (∀ q, h q ∈ Ioo a b) ∧
      Manifold.IsSmoothEmbedding I J n (fun q ↦ Φ (q, h q)) ∧
      range (fun q ↦ Φ (q, h q)) = Φ '' (univ ×ˢ Ioo a b) ∩ f ⁻¹' {c} := by
  let slab : Set (P × ℝ) := univ ×ˢ Ioo a b
  have hφ : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) n (f ∘ Φ) slab :=
    hf.comp (Φ.contMDiffOn_toFun.mono hslab) (fun z hz ↦ mem_image_of_mem Φ hz)
  obtain ⟨h, hh, hheight, hroot⟩ :=
    TauCeti.exists_contMDiff_levelGraph hφ hn hm hderiv hcenter
  have hmem (p : P) : (p, h p) ∈ Φ.source := hslab ⟨mem_univ _, hheight p⟩
  refine ⟨h, hh, hheight, Φ.isSmoothEmbedding_graph hh (zero_lt_one.trans_le hn).ne' hmem, ?_⟩
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨⟨(q, h q), ⟨mem_univ _, hheight q⟩, rfl⟩,
      Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr ((hroot q (h q) (hheight q)).2 rfl))⟩
  · rintro ⟨⟨⟨q, t⟩, hqt, rfl⟩, htc⟩
    have ht := (hroot q t hqt.2).1 (Set.mem_singleton_iff.mp (Set.mem_preimage.mp htc))
    subst t
    exact mem_range_self q

end PartialDiffeomorph
