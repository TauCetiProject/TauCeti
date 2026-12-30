/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Contracting.Core

/-!
# The opposite subgroup of a subgroup of units

Let `s` be a unit of a finite-dimensional real normed algebra and `P` a
subgroup of units. The opposite subgroup is the intersection of the contraction
group for conjugation by `s` with the stabilizer of the invariant core of `P`.
This subgroup is closed. If `s` normalizes `P`, the subgroup is connected.

Suppose conjugation by `s` has a basis of eigenvectors with positive eigenvalues.
The weights are the logarithms of the eigenvalues. For closed connected `P`,
the Lie algebra of the opposite subgroup consists of the contracting vectors
in the core. If `s` also normalizes `P`, the exponential maps these vectors
onto the opposite subgroup.

We use `IsClosed.coe_eq_image_expUnit_of_le_contractingSubgroup` to pass
from the Lie algebra to the subgroup.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10.5.
-/

public section

open Module.End (PositiveEigenbasis)
open ContinuousMulEquiv (contractingSubgroup)
open TauCeti.ContinuousAut (mem_normalizer_contractingSubgroup isClosed_contractingSubgroup_conj)

open Set Filter TauCeti
open TauCeti.ContinuousAut (conj)
open scoped Topology Manifold

namespace Subgroup

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} {s : Eˣ} {P : Subgroup Eˣ}
  (C : PositiveEigenbasis (Units.conjLinear ℝ s) ι)

/-- The subgroup of elements that contract under conjugation by `s` and
preserve the invariant core of `P`. -/
noncomputable def negativeSubgroup (s : Eˣ) (P : Subgroup Eˣ) : Subgroup Eˣ :=
  contractingSubgroup (conj s) ⊓ Submodule.conjStabilizer (nonpositiveConjInvariantCore s P)

theorem negativeSubgroup_def (s : Eˣ) (P : Subgroup Eˣ) :
    negativeSubgroup s P = contractingSubgroup (conj s) ⊓
      Submodule.conjStabilizer (nonpositiveConjInvariantCore s P) :=
  (rfl)

@[simp] theorem mem_negativeSubgroup {g : Eˣ} :
    g ∈ negativeSubgroup s P ↔ g ∈ contractingSubgroup (conj s) ∧
      g ∈ Submodule.conjStabilizer (nonpositiveConjInvariantCore s P) := by
  rw [negativeSubgroup_def, Subgroup.mem_inf]

theorem negativeSubgroup_le (s : Eˣ) (P : Subgroup Eˣ) :
    negativeSubgroup s P ≤ contractingSubgroup (conj s) :=
  inf_le_left

/-- The opposite subgroup is closed for every unit `s` and subgroup `P`. -/
theorem isClosed_negativeSubgroup (s : Eˣ) (P : Subgroup Eˣ) :
    IsClosed (negativeSubgroup s P : Set Eˣ) := by
  rw [negativeSubgroup_def, Subgroup.coe_inf]
  exact (isClosed_contractingSubgroup_conj ℝ s).inter
    (Submodule.isClosed_conjStabilizer _
      (nonpositiveConjInvariantCore s P).isClosed_of_finiteDimensional)

/-- If `s` normalizes `P`, it also normalizes the opposite subgroup. -/
theorem mem_normalizer_negativeSubgroup (hn : s ∈ Subgroup.normalizer (P : Set Eˣ)) :
    s ∈ Subgroup.normalizer (negativeSubgroup s P : Set Eˣ) := by
  rw [negativeSubgroup_def]
  exact Subgroup.inf_normalizer_le_normalizer_inf
    ⟨mem_normalizer_contractingSubgroup s,
      Subgroup.le_normalizer (mem_conjStabilizer_nonpositiveConjInvariantCore hn)⟩

include C in
/-- If conjugation by `s` has a positive eigenbasis and `P` is closed and connected,
the Lie algebra of the opposite subgroup is the contracting part of the core. -/
theorem mem_linearLieSubalgebra_negativeSubgroup_iff [ConnectedSpace P]
    (hc : IsClosed (P : Set Eˣ)) {x : E} :
    x ∈ (negativeSubgroup s P).linearLieSubalgebra ↔ x ∈ nonpositiveConjInvariantCore s P ∧
      Tendsto (fun n ↦ (Units.conjLinear ℝ s)^[n] x) atTop (𝓝 0) := by
  have : Finite ι := Module.Finite.finite_basis C.b
  rw [negativeSubgroup_def, Subgroup.linearLieSubalgebra_inf,
    LieSubalgebra.mem_inf, mem_linearLieSubalgebra_contractingSubgroup_iff]
  constructor
  · rintro ⟨ht, hx⟩
    have hn := C.mem_nonpositiveWeightSpace_iff_exists_tendsto.mpr ⟨0, ht⟩
    exact ⟨mem_nonpositiveConjInvariantCore_of_mem_linearLieSubalgebra_conjStabilizer
      hc hx hn, ht⟩
  · exact fun h ↦
      ⟨h.2, nonpositiveConjInvariantCore_le_linearLieSubalgebra_conjStabilizer s P h.1⟩

attribute [local instance] finiteDimensionalCompleteSpaceLinearLieAlgebra

/-- If `s` normalizes `P`, the opposite subgroup is connected. -/
theorem connectedSpace_negativeSubgroup (hn : s ∈ Subgroup.normalizer (P : Set Eˣ)) :
    ConnectedSpace (negativeSubgroup s P) :=
  ModelWithCorners.connectedSpace_of_le_contractingSubgroup 𝓘(ℝ, E)
    (isClosed_negativeSubgroup s P) (mem_normalizer_negativeSubgroup hn) (negativeSubgroup_le s P)

include C in
/-- Suppose conjugation by `s` has a positive eigenbasis and `s` normalizes the
closed connected subgroup `P`. The exponential maps the contracting vectors of
the core onto the opposite subgroup. -/
theorem coe_negativeSubgroup_eq_image_expUnit [ConnectedSpace P] (hc : IsClosed (P : Set Eˣ))
    (hn : s ∈ Subgroup.normalizer (P : Set Eˣ)) :
    (negativeSubgroup s P : Set Eˣ) = TauCeti.expUnit ''
      {x ∈ nonpositiveConjInvariantCore s P |
        Tendsto (fun n ↦ (Units.conjLinear ℝ s)^[n] x) atTop (𝓝 0)} := by
  rw [(isClosed_negativeSubgroup s P).coe_eq_image_expUnit_of_le_contractingSubgroup
    (mem_normalizer_negativeSubgroup hn) (negativeSubgroup_le s P)]
  congr 1
  ext x
  exact mem_linearLieSubalgebra_negativeSubgroup_iff C hc

end Subgroup
