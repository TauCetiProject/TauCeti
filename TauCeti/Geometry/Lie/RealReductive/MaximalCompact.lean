/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.TraceForm
import TauCeti.Analysis.Matrix.Cartan.Closed.MaximalCompact
import TauCeti.Geometry.Lie.RealReductive.Conjugation
import TauCeti.Topology.Algebra.Group.Subgroup.MaximalCompact

/-!
# Maximal compact subgroups of real reductive groups

Let `G` be a real reductive group. Every compact subgroup of `G` is conjugate into the fixed
subgroup `K = G^θ` of any given Cartan involution `θ`, so the maximal compact subgroups of `G` are
the conjugates of `K`. Since a conjugate of a Cartan involution is a Cartan involution, they are
also exactly the fixed subgroups of the Cartan involutions of `G`. So any maximal compact subgroup
of `G` can be the subgroup `K` of a Cartan involution, or of a reductive Cartan datum.

## Main results

* `TauCeti.Lie.CartanInvolution.exists_conj_smul_le_fixedSubgroup`: every compact subgroup is
  conjugate into `G^θ`.
* `TauCeti.Lie.CartanInvolution.maximal_isCompact_iff_exists_eq_conj_smul`: the maximal compact
  subgroups are the conjugates of `G^θ`.
* `TauCeti.Lie.IsRealReductive.maximal_isCompact_iff_exists_cartanInvolution`,
  `TauCeti.Lie.IsRealReductive.maximal_isCompact_iff_exists_reductiveCartanDatum`: the maximal
  compact subgroups are the fixed subgroups of the Cartan involutions, and of the reductive Cartan
  data.
* `TauCeti.Lie.IsRealReductive.exists_eq_conj_smul_of_maximal_isCompact`: any two maximal compact
  subgroups are conjugate.
* `TauCeti.Lie.IsRealReductive.exists_maximal_isCompact_ge`: every compact subgroup lies in a
  maximal one.

## References

* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Academic Press, 1978,
  Chapter VI, §2 (the semisimple case).
* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VII, Section 2 (reductive Lie groups).
-/

public section

open scoped ContDiff Manifold Pointwise

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

namespace CartanInvolution

variable (C : CartanInvolution I G)

/-- **Every compact subgroup of a real reductive group is conjugate into the fixed subgroup of a
given Cartan involution.** -/
theorem exists_conj_smul_le_fixedSubgroup {L : Subgroup G} (hL : IsCompact (L : Set G)) :
    ∃ g : G, MulAut.conj g • L ≤ C.fixedSubgroup := by
  rw [fixedSubgroup_eq_compactSubgroup]
  exact C.model.exists_conj_smul_le_compactSubgroup hL

/-- **The maximal compact subgroups of a real reductive group are the conjugates of the fixed
subgroup of a given Cartan involution.** -/
theorem maximal_isCompact_iff_exists_eq_conj_smul {K : Subgroup G} :
    Maximal (fun L : Subgroup G ↦ IsCompact (L : Set G)) K ↔
      ∃ g : G, K = MulAut.conj g • C.fixedSubgroup :=
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  Subgroup.maximal_isCompact_iff_exists_eq_conj_smul C.maximal_isCompact_fixedSubgroup
    fun _ ↦ C.exists_conj_smul_le_fixedSubgroup

end CartanInvolution

namespace IsRealReductive

variable (hG : IsRealReductive I G)
include hG

/-- **The maximal compact subgroups of a real reductive group are exactly the fixed subgroups of
its Cartan involutions.** -/
theorem maximal_isCompact_iff_exists_cartanInvolution {K : Subgroup G} :
    Maximal (fun L : Subgroup G ↦ IsCompact (L : Set G)) K ↔
      ∃ C : CartanInvolution I G, C.fixedSubgroup = K := by
  refine ⟨fun hK ↦ ?_, fun ⟨C, hC⟩ ↦ hC ▸ C.maximal_isCompact_fixedSubgroup⟩
  obtain ⟨C⟩ := isRealReductive_iff_nonempty_cartanInvolution.1 hG
  obtain ⟨g, rfl⟩ := C.maximal_isCompact_iff_exists_eq_conj_smul.1 hK
  exact ⟨C.conj g, C.conj_fixedSubgroup g⟩

/-- **The maximal compact subgroups of a real reductive group are exactly the fixed subgroups of
its reductive Cartan data.** -/
theorem maximal_isCompact_iff_exists_reductiveCartanDatum [FiniteDimensional ℝ E]
    {K : Subgroup G} :
    Maximal (fun L : Subgroup G ↦ IsCompact (L : Set G)) K ↔
      ∃ D : ReductiveCartanDatum I G, D.fixedSubgroup = K := by
  rw [hG.maximal_isCompact_iff_exists_cartanInvolution]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C.reductiveCartanDatum, by simpa using hC⟩,
    fun ⟨D, hD⟩ ↦ ⟨D.toCartanInvolution, hD⟩⟩

/-- **Any two maximal compact subgroups of a real reductive group are conjugate.** -/
theorem exists_eq_conj_smul_of_maximal_isCompact {K K' : Subgroup G}
    (hK : Maximal (fun L : Subgroup G ↦ IsCompact (L : Set G)) K)
    (hK' : Maximal (fun L : Subgroup G ↦ IsCompact (L : Set G)) K') :
    ∃ g : G, K' = MulAut.conj g • K := by
  obtain ⟨C, rfl⟩ := hG.maximal_isCompact_iff_exists_cartanInvolution.1 hK
  exact C.maximal_isCompact_iff_exists_eq_conj_smul.1 hK'

/-- **Every compact subgroup of a real reductive group lies in a maximal compact subgroup.** -/
theorem exists_maximal_isCompact_ge {L : Subgroup G} (hL : IsCompact (L : Set G)) :
    ∃ K : Subgroup G, Maximal (fun L : Subgroup G ↦ IsCompact (L : Set G)) K ∧ L ≤ K := by
  obtain ⟨C⟩ := isRealReductive_iff_nonempty_cartanInvolution.1 hG
  obtain ⟨g, hg⟩ := C.exists_conj_smul_le_fixedSubgroup hL
  refine ⟨MulAut.conj g⁻¹ • C.fixedSubgroup,
    C.maximal_isCompact_iff_exists_eq_conj_smul.2 ⟨_, rfl⟩, ?_⟩
  rwa [map_inv, ← Subgroup.pointwise_smul_subset_iff]

end IsRealReductive

end TauCeti.Lie
