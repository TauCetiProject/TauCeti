/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unipotent.Maximal

/-!
# Connected unipotent subgroups of maximum Lie dimension

In the units of a finite-dimensional real normed algebra, the Lie dimension of
a subgroup is bounded by the dimension of the algebra. Among the closed connected
unipotent subgroups of any subgroup, one attains the largest dimension.
Strict inclusion increases the dimension, so this subgroup is maximal for inclusion.
`Subgroup.exists_maximumUnipotent_of_isClosedEmbedding` pulls a subgroup of
maximum Lie dimension back along a closed embedding. The dimension bound applies
to limits of conjugates in the argument for maximal unipotent symmetry.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10, for the
  choice of a unipotent subgroup of maximal dimension.
-/

public section

open Set Module Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {H V : Subgroup Aˣ}

/-- A closed connected unipotent subgroup of largest Lie dimension in `H`. -/
abbrev MaximumUnipotent (V H : Subgroup Aˣ) : Prop :=
  MaximalFor (fun W : Subgroup Aˣ ↦ W.IsClosedConnectedUnipotent (MonoidHom.id _) H)
    (fun W ↦ finrank ℝ W.linearLieSubalgebra.toSubmodule) V

/-- Every subgroup contains a closed connected unipotent subgroup of largest Lie dimension. -/
theorem exists_maximumUnipotent (H : Subgroup Aˣ) :
    ∃ V : Subgroup Aˣ, V.MaximumUnipotent H := by
  let S := {W : Subgroup Aˣ | W.IsClosedConnectedUnipotent (MonoidHom.id _) H}
  have hb : ⊥ ∈ S := ⟨bot_le, by simp, inferInstance, by simp⟩
  let d := fun W : Subgroup Aˣ ↦ finrank ℝ W.linearLieSubalgebra.toSubmodule
  have hfin : (d '' S).Finite := by
    refine (Set.finite_Iic (finrank ℝ A)).subset ?_
    rintro _ ⟨W, -, rfl⟩
    exact W.linearLieSubalgebra.toSubmodule.finrank_le
  exact Set.Finite.exists_maximalFor' d S hfin ⟨⊥, hb⟩

/-- A subgroup of maximum Lie dimension is maximal for inclusion. -/
theorem MaximumUnipotent.maximal (hv : V.MaximumUnipotent H) :
    V.MaximalUnipotent (MonoidHom.id _) H := by
  refine ⟨hv.1, ?_⟩
  intro W hw hle
  have he : V.linearLieSubalgebra.toSubmodule = W.linearLieSubalgebra.toSubmodule :=
    Submodule.eq_of_le_of_finrank_le (Subgroup.linearLieSubalgebra_mono hle)
      (hv.2 hw (Submodule.finrank_mono (Subgroup.linearLieSubalgebra_mono hle)))
  exact Subgroup.le_of_linearLieSubalgebra_le hw.closed
    (isConnected_iff_connectedSpace.mpr hw.connected).isPreconnected he.ge

variable {G : Type*} [Group G] [TopologicalSpace G] {ρ : G →* Aˣ}

/-- Given a closed embedding `ρ`, a maximal unipotent subgroup of `L` can be chosen
whose image has largest Lie dimension among closed connected unipotent subgroups of `L.map ρ`. -/
theorem exists_maximumUnipotent_of_isClosedEmbedding (L : Subgroup G)
    (hρ : IsClosedEmbedding ρ) :
    ∃ U : Subgroup G, U.MaximalUnipotent ρ L ∧ (U.map ρ).MaximumUnipotent (L.map ρ) := by
  obtain ⟨V, hv⟩ := exists_maximumUnipotent (L.map ρ)
  have hp := hv.1
  have he := Subgroup.map_comap_eq_self (hp.le.trans (Subgroup.map_le_range ρ L))
  refine ⟨V.comap ρ, ⟨hp.comap hρ, ?_⟩, he.symm ▸ hv⟩
  intro W hw hle
  exact Subgroup.map_le_iff_le_comap.mp
    (Maximal.le_of_ge hv.maximal (hw.map hρ) (he.ge.trans (Subgroup.map_mono hle)))

end Subgroup
