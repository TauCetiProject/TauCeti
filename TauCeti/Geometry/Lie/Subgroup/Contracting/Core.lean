/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Contracting.Tangent
public import TauCeti.Geometry.Lie.Subgroup.Conjugation

/-!
# The invariant core of the nonpositive weights and a Lie algebra

Let `s` be a unit of a finite-dimensional real normed algebra. The nonpositive
weight space is the sum of the eigenspaces of conjugation by `s` with eigenvalue
in `(0, 1]`.

Let `P` be a subgroup of units. Take the largest subspace of the sum
of the nonpositive weight space and the Lie algebra of `P` that is invariant under
conjugation by `P`. This core is closed under commutators. If conjugation by
`s⁻¹` contracts `P`, the vectors in the core that contract under conjugation
by `s⁻¹` form the Lie algebra of `P`.

The core contains the Lie algebra of `P` and lies in the Lie algebra of its
stabilizer under conjugation. For closed connected `P`, every vector of the
nonpositive weight space that lies in the Lie algebra of the stabilizer of
the core belongs to the core
(`Subgroup.mem_nonpositiveConjInvariantCore_of_mem_linearLieSubalgebra_conjStabilizer`).

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10.5.
-/

public section

open ContinuousMulEquiv (contractingSubgroup)

open Set Filter TauCeti
open TauCeti.ContinuousAut (conj)
open scoped Topology Pointwise

namespace Subgroup

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {s : Eˣ} {P : Subgroup Eˣ}

/-- The largest subspace of the sum of the nonpositive weight space for conjugation
by `s` and the Lie algebra of `P` that is invariant under conjugation by `P`. -/
noncomputable def nonpositiveConjInvariantCore (s : Eˣ) (P : Subgroup Eˣ) : Submodule ℝ E :=
  conjInvariantCore P ((Units.conjLinear ℝ s).nonpositiveWeightSpace ⊔
    P.linearLieSubalgebra.toSubmodule)

theorem nonpositiveConjInvariantCore_def (s : Eˣ) (P : Subgroup Eˣ) :
    nonpositiveConjInvariantCore s P = conjInvariantCore P
      ((Units.conjLinear ℝ s).nonpositiveWeightSpace ⊔ P.linearLieSubalgebra.toSubmodule) :=
  (rfl)

@[simp] theorem mem_nonpositiveConjInvariantCore {x : E} :
    x ∈ nonpositiveConjInvariantCore s P ↔ ∀ p ∈ P, Units.conjLinear ℝ p x ∈
      (Units.conjLinear ℝ s).nonpositiveWeightSpace ⊔ P.linearLieSubalgebra.toSubmodule :=
  mem_conjInvariantCore

theorem nonpositiveConjInvariantCore_le (s : Eˣ) (P : Subgroup Eˣ) :
    nonpositiveConjInvariantCore s P ≤
      (Units.conjLinear ℝ s).nonpositiveWeightSpace ⊔ P.linearLieSubalgebra.toSubmodule :=
  conjInvariantCore_le _ _

/-- Suppose conjugation by `P` preserves the subspace `D`. The core contains `D` if and
only if the sum of the nonpositive weight space for conjugation by `s` and the Lie algebra
of `P` contains `D`. -/
theorem le_nonpositiveConjInvariantCore_iff {D : Submodule ℝ E} (hD : P ≤ D.conjStabilizer) :
    D ≤ nonpositiveConjInvariantCore s P ↔
      D ≤ (Units.conjLinear ℝ s).nonpositiveWeightSpace ⊔ P.linearLieSubalgebra.toSubmodule :=
  le_conjInvariantCore_iff hD

/-- The normalizer of a subgroup preserves its Lie algebra under conjugation. -/
theorem normalizer_le_conjStabilizer_linearLieSubalgebra (P : Subgroup Eˣ) :
    normalizer (P : Set Eˣ) ≤ P.linearLieSubalgebra.toSubmodule.conjStabilizer := by
  have h (g : Eˣ) (hg : g ∈ normalizer (P : Set Eˣ)) (x : E) (hx : x ∈ P.linearLieSubalgebra) :
      Units.conjLinear ℝ g x ∈ P.linearLieSubalgebra := by
    rw [Units.conjLinear_apply]
    exact conj_mem_linearLieSubalgebra_of_mem_normalizer hg hx
  exact fun g hg ↦ Submodule.mem_conjStabilizer_iff.mpr ⟨h g hg, h _ (inv_mem hg)⟩

/-- The core contains the Lie algebra of `P`. -/
theorem linearLieSubalgebra_le_nonpositiveConjInvariantCore (s : Eˣ) (P : Subgroup Eˣ) :
    P.linearLieSubalgebra.toSubmodule ≤ nonpositiveConjInvariantCore s P :=
  (le_nonpositiveConjInvariantCore_iff
    (Subgroup.le_normalizer.trans (normalizer_le_conjStabilizer_linearLieSubalgebra P))).mpr
      le_sup_right

/-- Conjugation by `P` preserves the core. -/
theorem le_conjStabilizer_nonpositiveConjInvariantCore (s : Eˣ) (P : Subgroup Eˣ) :
    P ≤ Submodule.conjStabilizer (nonpositiveConjInvariantCore s P) :=
  le_conjStabilizer_conjInvariantCore P _

/-- If `s` normalizes `P`, conjugation by `s` preserves the core. -/
theorem mem_conjStabilizer_nonpositiveConjInvariantCore
    (hn : s ∈ Subgroup.normalizer (P : Set Eˣ)) :
    s ∈ Submodule.conjStabilizer (nonpositiveConjInvariantCore s P) := by
  apply Submodule.mem_conjStabilizer_conjInvariantCore hn
  have hh := Units.mem_conjStabilizer_nonpositiveWeightSpace ℝ s
  have hl := normalizer_le_conjStabilizer_linearLieSubalgebra P hn
  rw [Submodule.mem_conjStabilizer_iff_toConjAct, MulAction.mem_stabilizer_iff] at hh hl ⊢
  rw [Submodule.smul_sup', hh, hl]

/-- Suppose conjugation by `s⁻¹` contracts `P`. The Lie algebra of `P` consists of
the vectors in the core that conjugation by `s⁻¹` contracts. -/
theorem mem_linearLieSubalgebra_iff_mem_nonpositiveConjInvariantCore_and_tendsto
    (hp : P ≤ contractingSubgroup (conj s⁻¹)) {x : E} :
    x ∈ P.linearLieSubalgebra ↔ x ∈ nonpositiveConjInvariantCore s P ∧
      Tendsto (fun n ↦ (Units.conjLinear ℝ s⁻¹)^[n] x) atTop (𝓝 0) := by
  rw [← mem_linearLieSubalgebra_contractingSubgroup_iff]
  constructor
  · exact fun hx ↦
      ⟨linearLieSubalgebra_le_nonpositiveConjInvariantCore s P hx,
        Subgroup.linearLieSubalgebra_mono hp hx⟩
  · rintro ⟨hx, ht⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (nonpositiveConjInvariantCore_le s P hx)
    have hw : y ∈ (contractingSubgroup (conj s⁻¹)).linearLieSubalgebra := by
      simpa only [add_sub_cancel_right] using
        (contractingSubgroup (conj s⁻¹)).linearLieSubalgebra.sub_mem ht
          (Subgroup.linearLieSubalgebra_mono hp hz)
    have hi : Units.conjLinear ℝ s⁻¹ * Units.conjLinear ℝ s = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    rw [mem_linearLieSubalgebra_contractingSubgroup_iff,
      ← Module.End.mem_contractingSubmodule] at hw
    have he := Submodule.disjoint_def.mp
      (Module.End.disjoint_nonpositiveWeightSpace_contractingSubmodule_of_mul_eq_one hi) y hy hw
    rwa [he, zero_add]

private theorem commutator_mem_core_of_mem_lie {x y : E} (hx : x ∈ P.linearLieSubalgebra)
    (hy : y ∈ nonpositiveConjInvariantCore s P) :
    x * y - y * x ∈ nonpositiveConjInvariantCore s P :=
  Submodule.mem_linearLieSubalgebra_conjStabilizer_iff.mp
    (Subgroup.linearLieSubalgebra_mono (le_conjStabilizer_nonpositiveConjInvariantCore s P) hx) y hy

private theorem commutator_mem_sum {x y : E} (hx : x ∈ nonpositiveConjInvariantCore s P)
    (hy : y ∈ nonpositiveConjInvariantCore s P) :
    x * y - y * x ∈ (Units.conjLinear ℝ s).nonpositiveWeightSpace ⊔
      P.linearLieSubalgebra.toSubmodule := by
  obtain ⟨a, ha, u, hu, rfl⟩ := Submodule.mem_sup.mp (nonpositiveConjInvariantCore_le s P hx)
  obtain ⟨b, hb, v, hv, rfl⟩ := Submodule.mem_sup.mp (nonpositiveConjInvariantCore_le s P hy)
  have ha' : a ∈ nonpositiveConjInvariantCore s P := by
    simpa only [add_sub_cancel_right] using
      (nonpositiveConjInvariantCore s P).sub_mem hx
        (linearLieSubalgebra_le_nonpositiveConjInvariantCore s P hu)
  have h₁ := (Units.conjLinear ℝ s).nonpositiveWeightSpace.sub_mem
    (Units.mul_mem_nonpositiveWeightSpace ha hb)
    (Units.mul_mem_nonpositiveWeightSpace hb ha)
  have h₂ := (nonpositiveConjInvariantCore s P).sub_mem (commutator_mem_core_of_mem_lie hu hy)
    (commutator_mem_core_of_mem_lie hv ha')
  have he : (a + u) * (b + v) - (b + v) * (a + u) =
      (a * b - b * a) + ((u * (b + v) - (b + v) * u) - (v * a - a * v)) := by
    noncomm_ring
  rw [he]
  exact Submodule.add_mem _ (Submodule.mem_sup_left h₁) (nonpositiveConjInvariantCore_le s P h₂)

/-- The invariant core is closed under commutators. -/
theorem commutator_mem_nonpositiveConjInvariantCore {x y : E}
    (hx : x ∈ nonpositiveConjInvariantCore s P) (hy : y ∈ nonpositiveConjInvariantCore s P) :
    x * y - y * x ∈ nonpositiveConjInvariantCore s P := by
  refine mem_nonpositiveConjInvariantCore.mpr fun p hp ↦ ?_
  rw [map_sub]
  simp only [Units.conjLinear_eq_smul, smul_mul']
  have h := (Submodule.mem_conjStabilizer_iff.mp
    (le_conjStabilizer_nonpositiveConjInvariantCore s P hp)).1
  simpa only [Units.conjLinear_eq_smul] using commutator_mem_sum (h x hx) (h y hy)

/-- The core lies in the Lie algebra of its stabilizer under conjugation. -/
theorem nonpositiveConjInvariantCore_le_linearLieSubalgebra_conjStabilizer
    (s : Eˣ) (P : Subgroup Eˣ) :
    nonpositiveConjInvariantCore s P ≤
      (nonpositiveConjInvariantCore s P).conjStabilizer.linearLieSubalgebra.toSubmodule :=
  fun _ hx ↦ Submodule.mem_linearLieSubalgebra_conjStabilizer_iff.mpr fun _ hy ↦
    commutator_mem_nonpositiveConjInvariantCore hx hy

/-- For closed connected `P`, a vector of nonpositive weight in the Lie algebra
of the stabilizer of the core belongs to the core. -/
theorem mem_nonpositiveConjInvariantCore_of_mem_linearLieSubalgebra_conjStabilizer
    [ConnectedSpace P]
    (hc : IsClosed (P : Set Eˣ))
    {x : E}
    (hx : x ∈ (Submodule.conjStabilizer (nonpositiveConjInvariantCore s P)).linearLieSubalgebra)
    (hn : x ∈ (Units.conjLinear ℝ s).nonpositiveWeightSpace) :
    x ∈ nonpositiveConjInvariantCore s P := by
  refine mem_nonpositiveConjInvariantCore.mpr fun p hp ↦ ?_
  have ha := Subgroup.le_ambientConnectedComponentOfOne (le_refl P) hp
  have h : Units.conjLinear ℝ p x - x ∈ nonpositiveConjInvariantCore s P := by
    rw [Units.conjLinear_apply, Units.inv_eq_val_inv]
    refine Subgroup.conj_sub_mem_of_commutator_mem hc ha ?_ ?_
    · intro a ha y hy
      rw [← Units.inv_eq_val_inv, ← Units.conjLinear_apply ℝ]
      exact (Submodule.mem_conjStabilizer_iff.mp
        (le_conjStabilizer_nonpositiveConjInvariantCore s P ha)).1 _ hy
    · intro y hy
      rw [← neg_sub]
      exact (nonpositiveConjInvariantCore s P).neg_mem
        (Submodule.mem_linearLieSubalgebra_conjStabilizer_iff.mp hx _
          (linearLieSubalgebra_le_nonpositiveConjInvariantCore s P hy))
  have he := ((Units.conjLinear ℝ s).nonpositiveWeightSpace ⊔
      P.linearLieSubalgebra.toSubmodule).add_mem
    (nonpositiveConjInvariantCore_le s P h) (Submodule.mem_sup_left hn)
  rwa [sub_add_cancel] at he

end Subgroup
