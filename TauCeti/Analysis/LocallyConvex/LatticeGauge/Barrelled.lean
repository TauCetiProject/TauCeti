/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Barrelled
public import TauCeti.Analysis.LocallyConvex.LatticeGauge.Topology
public import TauCeti.Topology.Algebra.Module.LinearTopology.Equicontinuity
import TauCeti.Analysis.Normed.Field.Radii

/-!
# Barrelled spaces over a nonarchimedean field

A lattice is an absorbent submodule over the closed unit ball of the field. A space
is barrelled in the nonarchimedean sense if every closed lattice is open.
By `TauCeti.isNonarchimedeanBarrelled_iff`, this amounts to continuity of every lower
semicontinuous *nonarchimedean* seminorm. Mathlib's `BarrelledSpace` tests all seminorms
and therefore suffices.

The lattice condition alone gives the uniform boundedness principle for a target with
an open-lattice basis. In this formulation one tests pointwise boundedness by containment
in a scalar multiple of each open lattice, and equicontinuity by openness of the common
inverse image of each such lattice.

## References

* P. Schneider, *Nonarchimedean Functional Analysis*, §§4–5 (lattices and seminorms).
-/

public section

open Bornology Filter Set Topology
open scoped Pointwise

section Gauge

variable {K E : Type*} [NontriviallyNormedField K] [AddCommGroup E] [Module K E]
  [TopologicalSpace E] [ContinuousConstSMul K E] {s : Set E}

/-- A closed balanced absorbent set has lower semicontinuous scalar lattice gauge.
This holds for discrete and dense value groups alike. -/
theorem IsClosed.lowerSemicontinuous_latticeGauge (hc : IsClosed s) (hb : Balanced K s)
    (ha : Absorbent K s) : LowerSemicontinuous (TauCeti.latticeGauge K s) := by
  intro x r hr
  by_cases hr₀ : r < 0
  · exact Eventually.of_forall fun y ↦ hr₀.trans_le (TauCeti.latticeGauge_nonneg s y)
  obtain ⟨t, hrt, ht⟩ := exists_between hr
  have ht₀ := (not_lt.mp hr₀).trans_lt hrt
  obtain ⟨a, ha', haR, hdom⟩ := NormedField.exists_norm_lt_forall_norm_le K ht₀ ht
  have hx : x ∉ a • s := fun h ↦ (TauCeti.latticeGauge_le_norm ha' h).not_gt haR
  filter_upwards [(hc.smul_of_ne_zero ha').isOpen_compl.mem_nhds hx] with y hy
  refine hrt.trans_le (le_of_not_gt fun h ↦ ?_)
  obtain ⟨b, -, hby, hbt⟩ := (TauCeti.latticeGauge_lt_iff ha).mp h
  exact hy (hb.smul_mono (hdom b hbt) hby)

end Gauge

namespace TauCeti

variable {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [AddCommGroup E] [Module K E] [TopologicalSpace E]

variable (K E) in
/-- A space is barrelled in the nonarchimedean sense if each closed lattice is open. -/
def IsNonarchimedeanBarrelled : Prop :=
  ∀ L : Submodule (Subring.unitClosedBall K) E, IsClosed (L : Set E) →
    Absorbent K (L : Set E) → IsOpen (L : Set E)

theorem isNonarchimedeanBarrelled_def :
    IsNonarchimedeanBarrelled K E ↔
      ∀ L : Submodule (Subring.unitClosedBall K) E, IsClosed (L : Set E) →
        Absorbent K (L : Set E) → IsOpen (L : Set E) :=
  (Iff.rfl)

section Comparison

variable [IsTopologicalAddGroup E] [ContinuousConstSMul K E]

/-- The closed lattice condition is equivalent to continuity of all lower semicontinuous
nonarchimedean seminorms. -/
theorem isNonarchimedeanBarrelled_iff :
    IsNonarchimedeanBarrelled K E ↔ ∀ p : Seminorm K E, IsNonarchimedean p →
      LowerSemicontinuous p → Continuous p := by
  constructor
  · intro h p hp hsc
    have hc : IsClosed (p.closedBall 0 1) := by
      simpa only [Seminorm.closedBall_zero_eq, preimage, mem_Iic] using hsc.isClosed_preimage 1
    have ho := h (p.closedBallSubmodule hp zero_le_one)
    rw [Seminorm.coe_closedBallSubmodule] at ho
    exact Seminorm.continuous' ((ho hc (p.absorbent_closedBall_zero one_pos)).mem_nhds
      (p.mem_closedBall_self zero_le_one))
  · intro h L hc ha
    rw [L.isOpen_iff_continuous_latticeGauge ha]
    have hb := L.balanced_unitClosedBall
    have hadd : (L : Set E) + L ⊆ L := add_subset_iff.mpr fun _ hx _ hy ↦ L.add_mem hx hy
    have hcont := h (latticeGaugeSeminorm K hb hadd ha)
    rw [coe_latticeGaugeSeminorm] at hcont
    exact hcont (isNonarchimedean_latticeGauge hb hadd ha)
      (hc.lowerSemicontinuous_latticeGauge hb ha)

/-- Mathlib's barrelledness implies the closed lattice condition. In particular this
applies to Baire spaces by `BaireSpace.instBarrelledSpace`. -/
theorem isNonarchimedeanBarrelled_of_barrelledSpace [BarrelledSpace K E] :
    IsNonarchimedeanBarrelled K E :=
  isNonarchimedeanBarrelled_iff.mpr fun p _ ↦ p.continuous_of_lowerSemicontinuous

end Comparison

end TauCeti

namespace TauCeti.IsNonarchimedeanBarrelled

variable {K E F ι : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]

/-- **Lattice Banach–Steinhaus.** For a pointwise bounded family on a barrelled space,
the common inverse image of any open lattice is open. This local form only needs
pointwise absorption by the specified lattice. -/
theorem isOpen_iInter_preimage [TopologicalSpace E] [TopologicalSpace F]
    [SeparatelyContinuousAdd F]
    (hE : IsNonarchimedeanBarrelled K E) {f : ι → E →L[K] F}
    {L : Submodule (Subring.unitClosedBall K) F} (hL : IsOpen (L : Set F))
    (h : ∀ x, Absorbs K (L : Set F) (range fun i ↦ f i x)) :
    IsOpen (⋂ i, (f i) ⁻¹' (L : Set F)) := by
  let P := ⨅ i, L.comap ((f i).toLinearMap.restrictScalars (Subring.unitClosedBall K))
  have hP : (P : Set E) = ⋂ i, (f i) ⁻¹' (L : Set F) := by
    simp only [P, Submodule.coe_iInf, Submodule.comap_coe, LinearMap.coe_restrictScalars,
      ContinuousLinearMap.coe_coe]
  rw [← hP]
  apply hE
  · rw [hP]
    exact isClosed_iInter fun i ↦ (L.toAddSubgroup.isClosed_of_isOpen hL).preimage (f i).continuous
  · rw [absorbent_iff_inv_smul, hP]
    intro x
    filter_upwards [eventually_cobounded_mapsTo (h x)] with a ha
    simp only [mem_iInter, mem_preimage, map_smul]
    exact fun i ↦ ha (mem_range_self i)

/-- **Nonarchimedean Banach–Steinhaus.** Every pointwise bounded family of continuous
linear maps from a space satisfying the closed lattice condition to a nonarchimedean
locally convex space is uniformly equicontinuous. -/
theorem banach_steinhaus [UniformSpace E] [UniformSpace F] [IsUniformAddGroup E]
    [IsUniformAddGroup F] [IsLinearTopology (Subring.unitClosedBall K) F]
    (hE : IsNonarchimedeanBarrelled K E) {f : ι → E →L[K] F}
    (h : ∀ x, IsVonNBounded K (range fun i ↦ f i x)) :
    UniformEquicontinuous ((↑) ∘ f) := by
  rw [uniformEquicontinuous_iff_isOpen_iInter_preimage (Subring.unitClosedBall K)]
  exact fun L hL ↦ hE.isOpen_iInter_preimage hL fun x ↦ h x (hL.mem_nhds L.zero_mem)

end TauCeti.IsNonarchimedeanBarrelled
