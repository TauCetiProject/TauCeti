/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.MulAction
import TauCeti.Topology.MapClusterPt

/-!
# Lifts with dense orbit tails

A lift `g` changes the base point from `x` to `g • x`. We require that each
`g⁻¹ * u t * g` belong to a fixed subgroup `H` and that each tail of the
conjugated trajectory at `x` be dense in the orbit of `x` under `H`.
For closed `H`, a countable basis and a countably generated filter at infinity
give a measurable set of lifts.

Measurability permits null set estimates on lifts. The change of base point
transfers these estimates to translated trajectories in the reduction to a
single homogeneous orbit.

## References

* N. A. Shah, *Unipotent flows on homogeneous spaces*, Ph.D. thesis, Tata Institute
  of Fundamental Research (1994), Theorem 2.29 and proof, pp. 29–30.
  The lemmas here provide a measurability step for the reduction to a single orbit.
-/

public section

open Set Filter Topology MulAction

namespace TauCeti

variable {G X ι : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [Preorder ι]
  {u : ι → G} {H : Subgroup G} {x : X} {g : G}

/-- The elements `g` for which every `g⁻¹ * u t * g` belongs to `H` and every tail of
`t ↦ (g⁻¹ * u t * g) • x` is dense in the orbit of `x` under `H`. -/
def denseOrbitLifts (u : ι → G) (H : Subgroup G) (x : X) : Set G :=
  {g | (∀ t, g⁻¹ * u t * g ∈ H) ∧
    orbit H x ⊆ omegaLimit atTop (fun t z ↦ (g⁻¹ * u t * g) • z) {x}}

/-- Membership in the set of lifts with dense orbit tails. -/
@[simp] theorem mem_denseOrbitLifts_iff :
    g ∈ denseOrbitLifts u H x ↔ (∀ t, g⁻¹ * u t * g ∈ H) ∧
      orbit H x ⊆ omegaLimit atTop (fun t z ↦ (g⁻¹ * u t * g) • z) {x} :=
  (Iff.rfl)

/-- Suppose `u` takes values in `H` and each tail of `t ↦ u t • (g • x)` is dense
in the orbit of `g • x` under `H`. Then `g` is a lift with dense orbit tails
at `x` for the conjugate subgroup `g⁻¹ H g`. -/
theorem mem_denseOrbitLifts_map_conj [ContinuousConstSMul G X]
    (hu : ∀ t, u t ∈ H)
    (hd : orbit H (g • x) ⊆ omegaLimit atTop (fun t z ↦ u t • z) {g • x}) :
    g ∈ denseOrbitLifts u (H.map (MulAut.conj g⁻¹).toMonoidHom) x := by
  rw [mem_denseOrbitLifts_iff]
  constructor
  · intro t
    exact ⟨_, hu t, by simp⟩
  rintro _ ⟨b, rfl⟩
  obtain ⟨c, hc, he⟩ := b.property
  have hm := hd (mem_orbit (g • x) (⟨c, hc⟩ : H))
  rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hm ⊢
  have ht := hm.continuousAt_comp (continuous_const_smul g⁻¹).continuousAt
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at he
  simpa only [Subgroup.smul_def, ← he, mul_smul, Function.comp_def] using ht

variable [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X]
  [MeasurableSpace G] [OpensMeasurableSpace G] [SecondCountableTopology X]

/-- For a closed subgroup and a countably generated filter at infinity, the lifts
with dense forward tails form a measurable set. The family `u` need not be continuous. -/
theorem measurableSet_denseOrbitLifts [(atTop : Filter ι).IsCountablyGenerated]
    (u : ι → G) (hH : IsClosed (H : Set G)) (x : X) : MeasurableSet (denseOrbitLifts u H x) := by
  let C := {g : G | ∀ t, g⁻¹ * u t * g ∈ H}
  have hc : IsClosed C := by
    unfold C
    rw [ofPred_forall]
    exact isClosed_iInter fun t ↦ hH.preimage ((continuous_inv.mul continuous_const).mul
      continuous_id)
  let F (t : ι) (g : G) := (g⁻¹ * u t * g) • x
  have hF (t : ι) : Continuous (F t) := by unfold F; fun_prop
  have he : denseOrbitLifts u H x =
      C ∩ {g | ∀ y ∈ orbit H x, MapClusterPt y atTop (fun t ↦ F t g)} := by
    ext g
    simp only [mem_denseOrbitLifts_iff, mem_inter_iff, C, mem_ofPred_eq, subset_def,
      mem_omegaLimit_singleton_iff_mapClusterPt, F]
  rw [he]
  exact hc.measurableSet.inter
    (isGδ_setOf_forall_mapClusterPt (l := atTop) hF (orbit H x)).measurableSet

end TauCeti
