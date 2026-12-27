/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.Probability.Process.SkorokhodSpace.Unit.Basic

import TauCeti.Probability.Process.SkorokhodSpace.Complete
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Probability.Process.SkorokhodSpace.Unit.Restriction
import TauCeti.Topology.Bases

/-!
# The Skorokhod space of the unit interval is Polish

For the J1 topology, the space `D([0,1]; E)` of càdlàg paths on the unit interval is separable when
`E` is separable, completely metrizable when `E` is, and Polish exactly when `E` is Polish. These
are properties of the topology. For separated `E`, Billingsley's J1 metric, which defines it, is
complete only when `E` has at most one point (`TauCeti.CadlagUnit.completeSpace_iff_subsingleton`).

Consequently the theorems on Polish spaces apply to laws on `D([0,1]; E)` for a Polish space `E`:
relatively compact sets of laws are tight, and convergence in law is realized by almost sure
convergence.

The statements are deduced from those on the half-line. Extending a path of the unit interval by its
final value is a continuous injection into `D([0, ∞); E)`, but it is not an embedding in general,
since a jump that approaches time `1` from the left converges on the half-line to a jump at `1`.
Instead, a path `f` is sent to the pair of the half-line path that follows `f` before time `1` and
stays at the left limit of `f` from then on, and of the value `f 1`. For separated `E` this is a
closed embedding into the product of `E` and of the half-line paths continuous at `1`, which form a
`Gδ` set.

## Main declarations

* `TauCeti.CadlagUnit.separableSpace`: separability, for a separable state space.
* `TauCeti.CadlagUnit.isCompletelyMetrizableSpace`: complete metrizability, for a completely
  metrizable state space.
* `TauCeti.CadlagUnit.polishSpace_iff`: `D([0,1]; E)` is Polish if and only if `E` is.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §12,
  Theorems 12.1 and 12.2, pp. 127–128. There, for real-valued paths, the topology is shown to be
  Polish by means of an equivalent complete metric, which is not used here.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  commit `3fe0ebb65a83f140bcdc288df6a00d659476cba3`, `BGW/Skorokhod/PolishTightness.lean`: an
  earlier version on `[0,T]`, `BGW.Skorokhod.polishSpace_D` (statement reference only).
-/

public section

open Function Topology TopologicalSpace TauCeti.Cadlag

namespace TauCeti.CadlagUnit

variable {E : Type*} [PseudoEMetricSpace E]

/-- The half-line path that follows `f` before time `1` and stays at the left limit of `f` at `1`
from then on. It is continuous at `1`. -/
private noncomputable def freeze (f : CadlagUnit E) : {x : Cadlag E // ContinuousAt x 1} :=
  ⟨concat 1 (extendUnit f) (.const (leftLim f 1)), by
    have h : leftLim (extendUnit f) 1 = leftLim f 1 := by simpa using leftLim_extendUnit f 1
    exact h ▸ continuousAt_coe_concat_const_leftLim 1 (extendUnit f)⟩

private theorem coe_freeze (f : CadlagUnit E) :
    (freeze f : Cadlag E) = concat 1 (extendUnit f) (.const (leftLim f 1)) := rfl

/-- The frozen path depends continuously on the path, even at paths that jump at `1`. -/
private theorem continuous_freeze : Continuous (freeze (E := E)) :=
  (continuous_concat_extendUnit.comp
    (continuous_id.prodMk (Cadlag.continuous_const.comp continuous_leftLim_one))).subtype_mk _

/-- A path is recovered from its frozen path and its final value. -/
private theorem restrictUnit_concat_freeze (f : CadlagUnit E) :
    restrictUnit 1 (concat 1 (freeze f) (.const (f 1))) = f := by
  rw [coe_freeze, concat_concat_self, concat_extendUnit_const, restrictUnit_one_extendUnit]

/-- The càdlàg paths on the unit interval form a separable space for the J1 topology if the state
space is separable. The state space need not be complete. -/
instance separableSpace [SeparableSpace E] : SeparableSpace (CadlagUnit E) :=
  (Surjective.denseRange fun f ↦
    ⟨(freeze f, .const (f 1)), restrictUnit_concat_freeze f⟩).separableSpace
      (continuous_restrictUnit_concat (E := E) 1)

/-- For a completely metrizable state space, the J1 topology on the càdlàg paths of the unit
interval is completely metrizable. Neither Billingsley's J1 metric nor the given extended distance
of the state space need be complete. -/
instance isCompletelyMetrizableSpace [IsCompletelyMetrizableSpace E] :
    IsCompletelyMetrizableSpace (CadlagUnit E) := by
  have : IsCompletelyMetrizableSpace {x : Cadlag E // ContinuousAt x 1} :=
    (isGδ_setOf_continuousAt 1).isCompletelyMetrizableSpace
  let r (p : {x : Cadlag E // ContinuousAt x 1} × E) : CadlagUnit E :=
    restrictUnit 1 (concat 1 p.1 (.const p.2))
  have hr : Continuous r :=
    (continuous_restrictUnit_concat 1).comp (continuous_id.prodMap Cadlag.continuous_const)
  have hinv : LeftInverse r fun f ↦ (freeze f, f 1) := restrictUnit_concat_freeze
  exact (hinv.isClosedEmbedding hr
    (continuous_freeze.prodMk continuous_eval_one)).IsCompletelyMetrizableSpace

/-- **The Skorokhod space of the unit interval is Polish** for the J1 topology if and only if the
state space is Polish. The given extended distance of the state space need not be complete.

Instance search finds `PolishSpace (CadlagUnit E)` from `PolishSpace E`. -/
theorem polishSpace_iff : PolishSpace (CadlagUnit E) ↔ PolishSpace E := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  have : T2Space E := .of_injective_continuous const_injective isometry_const.continuous
  exact isClosedEmbedding_const.polishSpace

end TauCeti.CadlagUnit
