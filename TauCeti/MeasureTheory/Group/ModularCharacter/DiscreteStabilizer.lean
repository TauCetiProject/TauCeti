/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitImage.ModularCharacter
import TauCeti.Dynamics.Ergodic.Action.Recurrence
import TauCeti.Topology.Algebra.GroupAction.Covering
import TauCeti.Topology.Algebra.GroupAction.Transitive
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Unimodularity from finite invariant volume

Let a σ-compact locally compact group `G` act continuously and transitively on a
first-countable locally compact Hausdorff space `X`. Give `X` a nonzero invariant
Borel measure and suppose one point has a discrete stabilizer.

If the measure is locally finite, the modular character of `G` is trivial on that
stabilizer. If the measure is finite, the character is trivial on all of `G`.
In the finite case every left Haar measure on the Borel sets of `G` is also right invariant.
The compactness proof in `MeasureTheory.Group.ThickPart` obtains such a stabilizer
from any point of the thick part.

## References

* R. Boutonnet, [*Lattices in semi-simple Lie groups*](
  https://www.math.u-bordeaux.fr/~rboutonnet/Lecture_notes_2019.pdf),
  Corollary 1.18, for unimodularity.
-/

public section

open MeasureTheory Set Filter MulAction
open scoped Topology ENNReal NNReal Pointwise

namespace MeasureTheory

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SigmaCompactSpace G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [FirstCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  [MulAction.IsPretransitive G X] (m : Measure G) [m.IsHaarMeasure]

variable (μ : Measure X) [NeZero μ] [SMulInvariantMeasure G X μ]

variable [IsLocallyFiniteMeasure μ] in
include μ in
omit [MeasurableSpace G] [BorelSpace G] in
/-- Let a σ-compact locally compact group act continuously and transitively on a
first-countable locally compact Hausdorff space with a locally finite nonzero
invariant Borel measure. The modular character is trivial on any discrete stabilizer. -/
theorem modularCharacter_eq_one_of_mem_stabilizer {x : X}
    [DiscreteTopology (MulAction.stabilizer G x)] {g : G} (hg : g ∈ MulAction.stabilizer G x) :
    Measure.modularCharacter g = 1 := by
  rw [MulAction.mem_stabilizer_iff] at hg
  obtain ⟨O, ho, h1, hiO⟩ := TauCeti.isLocallyInjective_smul_const (H := G) (y := x) 1
  have : SecondCountableTopology G := TauCeti.secondCountableTopology_of_injOn_smul G x ho h1 hiO
  have : SecondCountableTopology X :=
    Topology.IsOpenQuotientMap.secondCountableTopology
      (TauCeti.isOpenQuotientMap_smul_of_sigmaCompact G x)
  obtain ⟨K, hK, hK1, hKO⟩ := exists_compact_subset ho h1
  let U := interior K
  have hi : InjOn (fun a : G ↦ a • x) U := hiO.mono (interior_subset.trans hKO)
  have hinv : g⁻¹ • x = x := by rw [inv_smul_eq_iff, hg]
  have hj : InjOn (fun a : G ↦ a • x) ((· * g) ⁻¹' U) := by
    rw [← Set.image_mul_right']
    apply Set.InjOn.image_of_comp
    simpa only [Function.comp_def, mul_smul, hinv] using hi
  have him : (fun a : G ↦ a • x) '' ((· * g) ⁻¹' U) = (fun a : G ↦ a • x) '' U := by
    rw [← Set.image_mul_right', Set.image_image]
    simp only [mul_smul, hinv]
  have hpos : 0 < μ ((fun a : G ↦ a • x) '' U) :=
    measure_isOpen_pos_of_smulInvariant_of_ne_zero G (NeZero.ne μ)
      (isOpenMap_smul_of_sigmaCompact x _ isOpen_interior) ⟨_, mem_image_of_mem _ hK1⟩
  have hcomp : IsCompact ((fun a : G ↦ a • x) '' K) :=
    hK.image (continuous_id.smul continuous_const)
  have hfin : μ ((fun a : G ↦ a • x) '' U) ≠ ∞ :=
    measure_ne_top_of_subset (image_mono interior_subset) hcomp.measure_ne_top
  have h := measure_image_smul_preimage_mul_right_eq_modularCharacter_mul μ g
    (isOpenMap_smul_of_sigmaCompact x) isOpen_interior hi hj
  rw [him] at h
  exact ENNReal.coe_eq_one.mp ((ENNReal.mul_eq_right hpos.ne' hfin).mp h.symm)

variable [IsFiniteMeasure μ]

include μ in
omit [MeasurableSpace G] [BorelSpace G] in
/-- Let a σ-compact locally compact group act continuously and transitively on a
first-countable locally compact Hausdorff space with a finite nonzero invariant
Borel measure. If one stabilizer is discrete, the modular character is trivial
on the whole group. -/
theorem modularCharacter_eq_one_of_discreteTopology_stabilizer (x : X)
    [DiscreteTopology (MulAction.stabilizer G x)] :
    (Measure.modularCharacter : G →* ℝ≥0) = 1 := by
  apply MonoidHom.ext
  exact monoidHom_apply_eq_one_of_eq_one_on_stabilizer (G := G) μ Measure.modularCharacter
    TauCeti.continuous_modularCharacter x
    (fun _ hy ↦ modularCharacter_eq_one_of_mem_stabilizer μ hy)

include μ in
/-- Let a σ-compact locally compact group act continuously and transitively on a
first-countable locally compact Hausdorff space with a finite nonzero invariant
Borel measure. If one stabilizer is discrete, every left Haar measure on the Borel
sets of the group is right invariant. -/
theorem Measure.isMulRightInvariant_of_discreteTopology_stabilizer (x : X)
    [DiscreteTopology (MulAction.stabilizer G x)] : m.IsMulRightInvariant :=
  (Measure.modularCharacter_eq_one_iff_isMulRightInvariant m).mp
    (modularCharacter_eq_one_of_discreteTopology_stabilizer μ x)

end MeasureTheory
