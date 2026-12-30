/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Barrelled
public import TauCeti.Analysis.LocallyConvex.LatticeGauge.Topology
public import TauCeti.Topology.Algebra.Module.LinearTopology.Equicontinuity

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
    have hb := L.balanced
    have hadd := (coe_add_coe L).subset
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

variable {K₁ K₂ E F ι : Type*} [NontriviallyNormedField K₁] [NormedDivisionRing K₂]
  [IsUltrametricDist K₁] [IsUltrametricDist K₂] {σ : K₁ →+* K₂} [RingHomIsometric σ]
  [AddCommGroup E] [Module K₁ E] [AddCommGroup F] [Module K₂ F]

/-- **Lattice Banach–Steinhaus.** On a barrelled space, the common inverse image of
a closed submodule over the ring of integers is open whenever the submodule absorbs
each pointwise range. -/
theorem isOpen_iInter_preimage [TopologicalSpace E] [TopologicalSpace F]
    (hE : IsNonarchimedeanBarrelled K₁ E) {f : ι → E →SL[σ] F}
    {L : Submodule (Subring.unitClosedBall K₂) F} (hL : IsClosed (L : Set F))
    (h : ∀ x, Absorbs K₂ (L : Set F) (range fun i ↦ f i x)) :
    IsOpen (⋂ i, (f i) ⁻¹' (L : Set F)) := by
  let τ := σ.unitClosedBallMap (fun _ ↦ RingHomIsometric.norm_map.le)
  let g (i : ι) : E →ₛₗ[τ] F :=
    { (f i).toLinearMap.toAddMonoidHom with
      map_smul' := fun a x ↦ by
        rw [Subring.smul_def, Subring.smul_def, RingHom.coe_unitClosedBallMap]
        exact map_smulₛₗ (f i) (a : K₁) x }
  have hg (i : ι) : ⇑(g i) = ⇑(f i) := rfl
  have hP := hE (⨅ i, L.comap (g i))
  simp only [Submodule.coe_iInf, Submodule.comap_coe, hg] at hP
  refine hP (isClosed_iInter fun i ↦ hL.preimage (f i).continuous) ?_
  rw [absorbent_iff_inv_smul]
  intro x
  have hσ := σ.isometry.antilipschitzWith.tendsto_cobounded
  filter_upwards [hσ.eventually (eventually_cobounded_mapsTo (h x))] with a ha
  simp only [mem_iInter, mem_preimage, map_smulₛₗ, map_inv₀]
  exact fun i ↦ ha (mem_range_self i)

/-- **Nonarchimedean Banach–Steinhaus.** For an isometric ring homomorphism, every
pointwise bounded family of continuous semilinear maps from a space satisfying the closed
lattice condition to a space with an open-lattice basis is uniformly equicontinuous. -/
theorem banach_steinhaus [UniformSpace E] [UniformSpace F] [IsUniformAddGroup E]
    [IsUniformAddGroup F] [IsLinearTopology (Subring.unitClosedBall K₂) F]
    (hE : IsNonarchimedeanBarrelled K₁ E) {f : ι → E →SL[σ] F}
    (h : ∀ x, IsVonNBounded K₂ (range fun i ↦ f i x)) :
    UniformEquicontinuous ((↑) ∘ f) := by
  rw [uniformEquicontinuous_iff_isOpen_iInter_preimage (Subring.unitClosedBall K₂)]
  intro L hL
  exact hE.isOpen_iInter_preimage (L.toAddSubgroup.isClosed_of_isOpen hL) fun x ↦
    h x (hL.mem_nhds L.zero_mem)

end TauCeti.IsNonarchimedeanBarrelled
