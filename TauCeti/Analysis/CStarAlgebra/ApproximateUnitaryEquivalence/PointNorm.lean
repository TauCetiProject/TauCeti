/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.ApproximateUnitaryEquivalence.Sequential
public import TauCeti.Analysis.CStarAlgebra.PointNorm

/-!
# Unitary orbits in the point-norm topology

Approximate unitary equivalence, in the sense of Kirchberg–Phillips, *Embedding of exact
C*-algebras in the Cuntz algebra O₂*, Definition 0.5, is membership in the point-norm closure
of a unitary orbit. We use target unitaries and allow nonunital maps. The results apply
also to maps composed with the inclusion into a multiplier algebra or a unitization.

Finite tests can be restricted to generators, or enlarged to compact subsets of the source,
without changing the relation. When the unitary group is compact, a single unitary suffices
for exact conjugacy on the entire source.
-/

public section

open Filter Topology
open scoped TauCeti.PointwiseTopology

namespace TauCeti.ApproximatelyUnitarilyEquivalent

variable {A B : Type*} [NonUnitalCStarAlgebra A] [CStarAlgebra B] {φ ψ : A →⋆ₙₐ[ℂ] B}

/-- Approximate unitary equivalence is a closed relation in the point-norm topology. -/
theorem isClosed : IsClosed {p : (A →⋆ₙₐ[ℂ] B) × (A →⋆ₙₐ[ℂ] B) |
    ApproximatelyUnitarilyEquivalent p.1 p.2} := by
  refine isClosed_iff_forall_filter.mpr fun p l hl h hlim ↦ ?_
  have ht : Tendsto id l (𝓝 p) := tendsto_id'.mpr hlim
  exact of_tendsto_of_tendsto (Φ := Prod.fst) (Ψ := Prod.snd) (le_principal_iff.mp h)
    (fun a ↦ ht.fst_nhds.eval_const a) (fun a ↦ ht.snd_nhds.eval_const a)

/-- The point-norm closure of the unitary orbit of `φ` consists precisely of the maps
approximately unitarily equivalent to `φ`. -/
theorem iff_mem_closure_range :
    ApproximatelyUnitarilyEquivalent φ ψ ↔ ψ ∈ closure (Set.range fun u : unitary B ↦
      (Unitary.conjStarAlgAut ℂ B u).toNonUnitalStarAlgHom.comp φ) := by
  have hd : Dense (NonUnitalStarAlgebra.adjoin ℂ (Set.range (id : A → A)) : Set A) :=
    Dense.mono (NonUnitalStarAlgebra.subset_adjoin ℂ _) denseRange_id
  rw [approximatelyUnitarilyEquivalent_def,
    mem_closure_iff_nhds_basis (ψ.hasBasis_nhds_of_dense_adjoin hd)]
  simp only [Prod.forall, Set.exists_range_iff, Set.mem_ofPred_eq, id_eq,
    NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
    Unitary.conjStarAlgAut_apply]

/-- It suffices to approximate on finite subfamilies of any generating family. The same
unitary must work simultaneously for the chosen generators. -/
theorem iff_of_dense_adjoin {ι : Type*} {s : ι → A}
    (hs : Dense (NonUnitalStarAlgebra.adjoin ℂ (Set.range s) : Set A)) :
    ApproximatelyUnitarilyEquivalent φ ψ ↔
      ∀ (F : Finset ι) (ε : ℝ), 0 < ε →
        ∃ u : unitary B, ∀ i ∈ F, ‖(u : B) * φ (s i) * star (u : B) - ψ (s i)‖ < ε := by
  rw [iff_mem_closure_range, mem_closure_iff_nhds_basis (ψ.hasBasis_nhds_of_dense_adjoin hs)]
  simp only [Prod.forall, Set.exists_range_iff, Set.mem_ofPred_eq, NonUnitalStarAlgHom.comp_apply,
    StarAlgEquiv.toNonUnitalStarAlgHom_apply, Unitary.conjStarAlgAut_apply]

/-- Compact subsets can replace finite sets in the definition, without separability. -/
theorem iff_forall_isCompact :
    ApproximatelyUnitarilyEquivalent φ ψ ↔
      ∀ K : Set A, IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ u : unitary B, ∀ a ∈ K, ‖(u : B) * φ a * star (u : B) - ψ a‖ < ε := by
  constructor
  · intro h K hK ε hε
    let orbit (u : unitary B) := (Unitary.conjStarAlgAut ℂ B u).toNonUnitalStarAlgHom.comp φ
    have : (comap orbit (𝓝 ψ)).NeBot :=
      comap_neBot_iff_frequently.mpr (mem_closure_iff_frequently.mp (iff_mem_closure_range.mp h))
    have ht : Tendsto orbit (comap orbit (𝓝 ψ)) (𝓝 ψ) := tendsto_comap
    have hu := (NonUnitalStarAlgHom.tendsto_iff_tendstoLocallyUniformly.mp ht).tendstoUniformlyOn hK
    obtain ⟨u, h⟩ := (Metric.tendstoUniformlyOn_iff.mp hu ε hε).exists
    exact ⟨u, fun a ha ↦ by simpa [orbit, dist_comm (ψ a), dist_eq_norm] using h a ha⟩
  · intro h
    exact (approximatelyUnitarilyEquivalent_def _ _).mpr fun F ↦ h F F.finite_toSet.isCompact

/-- With compact unitary group, in particular for a finite-dimensional target, approximate
unitary equivalence is exact unitary conjugacy. The source may be infinite-dimensional. -/
theorem iff_exists_unitary_of_compactSpace [CompactSpace (unitary B)] :
    ApproximatelyUnitarilyEquivalent φ ψ ↔
      ∃ u : unitary B, ∀ a, (u : B) * φ a * star (u : B) = ψ a := by
  have hc : Continuous fun u : unitary B ↦
      (Unitary.conjStarAlgAut ℂ B u).toNonUnitalStarAlgHom.comp φ := by
    refine NonUnitalStarAlgHom.continuous_iff.mpr fun a ↦ ?_
    simp only [NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
      Unitary.conjStarAlgAut_apply]
    fun_prop
  rw [iff_mem_closure_range, (isCompact_range hc).isClosed.closure_eq]
  simp only [Set.mem_range, DFunLike.ext_iff, NonUnitalStarAlgHom.comp_apply,
    StarAlgEquiv.toNonUnitalStarAlgHom_apply, Unitary.conjStarAlgAut_apply]

end TauCeti.ApproximatelyUnitarilyEquivalent
