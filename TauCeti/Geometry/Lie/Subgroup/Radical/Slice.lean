/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Radical.Centralizer
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Geometry.Lie.Subgroup.NormalizerProduct
import TauCeti.Topology.Algebra.Group.Units

/-!
# A local factor in the centralizer modulo the radical

Let `N` be a closed normal subgroup of a closed linear group `G`. Near the identity,
each coset of `N` has a representative in the centralizer modulo the radical.
We call this centralizer the radical slice. The representatives tend to the identity
as the original elements do. If a subgroup containing `N` is not open, the slice
has elements arbitrarily close to the identity outside that subgroup.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §§8 and 10.
-/

public section

open Filter Subgroup Topology

namespace Topology.IsClosedEmbedding

variable {G R : Type*} [Group G] [TopologicalSpace G]
  [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {ρ : G →* Rˣ} {N : Subgroup G} [N.Normal]
  (hρ : IsClosedEmbedding ρ) (hn : IsClosed (N : Set G))

include hρ hn

/-- If `N` is closed and normal, a correction by an element of `N` puts each element
near the identity into the radical slice. The corrected elements tend to the identity. -/
theorem exists_slice_factor :
    ∃ f : G → G, Tendsto f (𝓝 1) (𝓝 1) ∧
      (∀ g, ρ (f g) ∈ centralizerModRadical ρ.range (N.map ρ)) ∧
      ∀ᶠ g in 𝓝 1, f g * g⁻¹ ∈ N := by
  have hn' : ρ.range ≤ Subgroup.normalizer (N.map ρ : Set Rˣ) :=
    Subgroup.le_normalizer_of_normal_subgroupOf (Subgroup.map_le_range ρ N)
  obtain ⟨a, ha, ha1, hs, he⟩ := exists_local_factor_of_normalizer ρ.range hρ.isClosed_range
    (hρ.isClosedMap _ hn)
    ((centralizerModRadical_le _ _).trans hn')
    (linearLieSubalgebra_le_sup_centralizerModRadical
      (Subgroup.map_le_range ρ N) hn')
  choose f hf using fun g : G ↦ MonoidHom.mem_range.mp (centralizerModRadical_le _ _ (hs (ρ g)))
  have ht : Tendsto ρ (𝓝 1) (𝓝 1) := (map_one ρ) ▸ hρ.continuous.continuousAt
  refine ⟨f, ?_, fun g ↦ (hf g).symm ▸ hs (ρ g), ?_⟩
  · rw [hρ.isEmbedding.tendsto_nhds_iff, map_one]
    have ht' := ha.tendsto.comp ht
    rw [ha1] at ht'
    exact ht'.congr (fun g ↦ (hf _).symm)
  · filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp he)] with g hg
    rw [← Subgroup.mem_map_iff_mem hρ.injective, map_mul, map_inv, hf]
    simpa only [_root_.mul_inv_rev, inv_inv] using (N.map ρ).inv_mem (hg ⟨g, rfl⟩)

/-- If a subgroup `D` containing `N` is not open, there is a sequence in the
radical slice outside `D` that tends to the identity. -/
theorem exists_transverse_in_slice {D : Subgroup G}
    (hND : N ≤ D) (hd : ¬ IsOpen (D : Set G)) :
    ∃ a : ℕ → G, Tendsto a atTop (𝓝 1) ∧
      (∀ i, ρ (a i) ∈ centralizerModRadical ρ.range (N.map ρ)) ∧ ∀ i, a i ∉ D := by
  have := hρ.isInducing.isTopologicalGroup ρ
  have := hρ.isEmbedding.secondCountableTopology
  obtain ⟨f, hf, hs, hm⟩ := hρ.exists_slice_factor hn
  have he : ∃ᶠ g in 𝓝 (1 : G), g ∉ D := by
    apply not_eventually.mp
    intro h
    exact hd (D.isOpen_of_mem_nhds (g := 1) h)
  obtain ⟨g, ht, hg⟩ := exists_seq_forall_of_frequently (he.and_eventually hm)
  refine ⟨f ∘ g, hf.comp ht, fun i ↦ hs _, fun i h ↦ (hg i).1 ?_⟩
  exact D.inv_mem_iff.mp ((D.mul_mem_cancel_left h).mp (hND (hg i).2))

end Topology.IsClosedEmbedding
