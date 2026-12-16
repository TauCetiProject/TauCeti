/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.DiscConfiguration
public import TauCeti.Topology.Connected.DiscComplement

/-!
# Moving configurations while protecting closed discs

Finite ordered point configurations can be matched in a preconnected open region while keeping
finitely many protected closed discs fixed. Oriented disc configurations with collars can be
matched on a prescribed compact coordinate set. Within each moving family the full coordinate
images are pairwise disjoint and lie in the protected complement, and the coordinate maps
preserve the supplied orientations at the origins. The protected discs are pairwise disjoint
and contained in the region; their coordinate neighborhoods may overlap. Their
complement is proved preconnected, rather than supplied as a hypothesis. The motion has
compact support in this open complement, so it fixes a neighborhood of each protected disc
and every point outside the original region at every time.

The point motion uses `TauCeti.exists_diffeotopy_final_comp_eq_of_isPreconnected`; the disc
motion uses `TauCeti.SmoothEmbedding.exists_diffeotopy_eqOn_of_pairwise_disjoint`.
Protected discs need only topological coordinates; the moving discs preserve the supplied
orientations. The surrounding manifold is boundaryless and has real dimension greater
than one.

## References

* M. W. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 8, §8.3.
* J. W. Milnor, *Topology from the Differentiable Viewpoint* (1965), §4.
-/

public noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
  [Finite ι] [Finite κ]

/-- Match two finite ordered configurations of points by a diffeotopy with compact support
avoiding pairwise disjoint protected closed discs contained in the given preconnected open
region. The protected coordinate neighborhoods may overlap. -/
theorem exists_diffeotopy_final_comp_eq_avoiding_discs
    {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M] {m : ℕ∞}
    (hdim : 1 < Module.rank ℝ E) (hm : 1 ≤ m) (hmn : (m : ℕ∞ω) + 1 ≤ n)
    {U : Set M} (hU : IsOpen U) (hUc : IsPreconnected U)
    {e : κ → E → M} (he : ∀ j, IsOpenEmbedding (e j))
    (c : κ → E) (r : κ → ℝ)
    (hed : Pairwise fun i j ↦ Disjoint (e i '' closedBall (c i) (r i))
      (e j '' closedBall (c j) (r j)))
    (heU : ∀ j, e j '' closedBall (c j) (r j) ⊆ U)
    {a b : ι → M} (ha : Function.Injective a) (hb : Function.Injective b)
    (haU : ∀ i, a i ∈ U \ ⋃ j, e j '' closedBall (c j) (r j))
    (hbU : ∀ i, b i ∈ U \ ⋃ j, e j '' closedBall (c j) (r j)) :
    ∃ (Φ : Diffeotopy 𝓘(ℝ, E) m M) (K : Set M), IsCompact K ∧
      K ⊆ U \ ⋃ j, e j '' closedBall (c j) (r j) ∧
      (∀ t, EqOn (fun z ↦ Φ (t, z)) id Kᶜ) ∧ Φ.final ∘ a = b := by
  have hVo := hU.sdiff_iUnion_image_closedBall (fun j ↦ (he j).continuous) c r
  have hVc := hUc.sdiff_iUnion_image_closedBall hdim he c r hed
    (fun j ↦ by simpa only [hU.interior_eq] using heU j)
  exact exists_diffeotopy_final_comp_eq_of_isPreconnected hdim hm hmn hVo hVc ha hb haU hbU

namespace SmoothEmbedding

/-- Match two finite ordered configurations of oriented discs, on a prescribed compact
coordinate set, while keeping the protected closed discs fixed. The compact support avoids
the protected discs throughout the motion. -/
theorem exists_diffeotopy_eqOn_avoiding_discs [IsManifold 𝓘(ℝ, E) ∞ M]
    {ι' : Type*} [Fintype ι'] (hdim : 1 < Module.rank ℝ E)
    {U : Set M} (hU : IsOpen U) (hUc : IsPreconnected U)
    {e : κ → E → M} (he : ∀ j, IsOpenEmbedding (e j))
    (c : κ → E) (r : κ → ℝ)
    (hed : Pairwise fun i j ↦ Disjoint (e i '' closedBall (c i) (r i))
      (e j '' closedBall (c j) (r j)))
    (heU : ∀ j, e j '' closedBall (c j) (r j) ⊆ U)
    (f g : ι → SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ E M)
    (hfd : Pairwise fun i j ↦ Disjoint (range (f i)) (range (f j)))
    (hgd : Pairwise fun i j ↦ Disjoint (range (g i)) (range (g j)))
    (hfU : ∀ i, range (f i) ⊆ U \ ⋃ j, e j '' closedBall (c j) (r j))
    (hgU : ∀ i, range (g i) ⊆ U \ ⋃ j, e j '' closedBall (c j) (r j))
    (o : Manifold.Orientation 𝓘(ℝ, E) E ι') (oM : Manifold.Orientation 𝓘(ℝ, E) M ι')
    (hfo : ∀ i, o.IsOrientationPreservingAt oM (f i) 0)
    (hgo : ∀ i, o.IsOrientationPreservingAt oM (g i) 0) {A : Set E} (hA : IsCompact A) :
    ∃ (Φ : Diffeotopy 𝓘(ℝ, E) ∞ M) (K : Set M), IsCompact K ∧
      K ⊆ U \ ⋃ j, e j '' closedBall (c j) (r j) ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧ ∀ i, EqOn (Φ.final ∘ f i) (g i) A := by
  have hVo := hU.sdiff_iUnion_image_closedBall (fun j ↦ (he j).continuous) c r
  have hVc := hUc.sdiff_iUnion_image_closedBall hdim he c r hed
    (fun j ↦ by simpa only [hU.interior_eq] using heU j)
  exact exists_diffeotopy_eqOn_of_pairwise_disjoint hdim hVo hVc
    f g hfd hgd hfU hgU o oM hfo hgo hA

end SmoothEmbedding

end TauCeti
