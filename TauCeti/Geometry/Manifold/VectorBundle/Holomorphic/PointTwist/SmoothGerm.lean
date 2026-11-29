/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth realizations of holomorphic germs for a point twist

A local holomorphic section near the twisting point can be multiplied by a real smooth cutoff
which is one near that point. The resulting section is real smooth on the whole curve and is
compactly supported in the prescribed open set. In particular one can prescribe the leading
coefficient at the twist, make the pole-chart reading constant near the point, and recover the
simple-pole reading on the punctured neighbourhood.
-/

public noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ) ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  {E : X → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
  [∀ z, TopologicalSpace (E z)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E] [ContMDiffVectorBundle ∞ F E 𝓘(ℂ)]

section Germ

variable [∀ z, Module ℝ (E z)] [∀ z, IsScalarTower ℝ ℂ (E z)]

/-- A holomorphic section on an open neighbourhood of `x` has a real-smooth global realization
with compact support in that neighbourhood and the same germ at `x`. -/
theorem exists_smoothSection_eq_near_of_holomorphicOn {x : X} {U : Set X}
    (hU : IsOpen U) (hx : x ∈ U) {σ : ∀ z, E z}
    (hσ : ContMDiffOn 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) ∞
      (fun z ↦ TotalSpace.mk' F z (σ z)) U) :
    ∃ s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, E⟯, IsCompact s.tsupport ∧ s.tsupport ⊆ U ∧
      (∀ᶠ z in 𝓝 x, s z = σ z) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := IsManifold.restrictScalars ℝ ‹IsManifold 𝓘(ℂ) ∞ X›
  let : VectorBundle ℝ F E := VectorBundle.restrictScalars ℝ ℂ F E
  have : ContMDiffVectorBundle ∞ F E 𝓘(ℝ, ℂ) :=
    ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
      (inferInstance : ContMDiffVectorBundle ∞ F E 𝓘(ℂ))
  have hσR : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞
      (fun z ↦ TotalSpace.mk' F z (σ z)) U := by
    simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars]
      using hσ.restrictScalars ℝ
  obtain ⟨χ, -, hχU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℂ)) x).mem_iff.1
    (hU.mem_nhds hx)
  let s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, E⟯ :=
    ⟨fun z ↦ χ z • σ z, χ.contMDiff.contMDiffOn.smul_section_of_tsupport hU hχU hσR⟩
  have hsub : s.tsupport ⊆ tsupport χ := by
    refine (ContMDiffSection.tsupport_subset_iff (isClosed_tsupport χ)).2 fun z hz ↦ ?_
    change χ z • σ z = 0
    rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  refine ⟨s, χ.hasCompactSupport.of_isClosed_subset s.isClosed_tsupport hsub, hsub.trans hχU, ?_⟩
  filter_upwards [χ.eventuallyEq_one] with z hz
  change χ z • σ z = σ z
  rw [hz, Pi.one_apply, one_smul]

/-- A holomorphic chart reading on a neighbourhood of `x` is the reading of a real-smooth
section near `x`. The section has compact support within the prescribed open set in the
bundle chart. For the constant reading `c`, its value at `x` is `t.symm x c`. -/
theorem exists_smoothSection_eq_near_of_holomorphicReading {x : X} {U : Set X}
    (t : Trivialization F (π F E)) [MemTrivializationAtlas t]
    (hU : IsOpen U) (hx : x ∈ U) (hUt : U ⊆ t.baseSet) {g : X → F}
    (hg : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, F) ∞ g U) :
    ∃ s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, E⟯, IsCompact s.tsupport ∧ s.tsupport ⊆ U ∧
      (∀ᶠ z in 𝓝 x, (t ⟨z, s z⟩).2 = g z) := by
  have hs : ContMDiffOn 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) ∞
      (fun z ↦ TotalSpace.mk' F z (t.symm z (g z))) U := by
    refine (t.contMDiffOn_section_iff hU hUt).2 (hg.congr fun z hz ↦ ?_)
    rw [t.apply_mk_symm (hUt hz)]
  obtain ⟨s, hc, hsub, h⟩ := exists_smoothSection_eq_near_of_holomorphicOn hU hx hs
  refine ⟨s, hc, hsub, ?_⟩
  filter_upwards [h, hU.mem_nhds hx] with z hz hzU
  rw [hz, t.apply_mk_symm (hUt hzU)]

end Germ

/-- In the actual positive point twist, every leading coefficient has a real-smooth representative
supported in any prescribed open neighbourhood of the twisting point. Its preferred pole-chart
reading is the constant preferred reading of that coefficient near the point. After division by
the canonical section, the reading is that same vector divided by the centred coordinate on a
punctured neighbourhood. -/
theorem exists_pointTwistSmoothSection_of_leadingCoeff {x : X} {U : Set X}
    (hU : IsOpen U) (hx : x ∈ U) (c : E x) :
    ∃ s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, (pointTwistCore F E x).Fiber⟯,
      IsCompact s.tsupport ∧ s.tsupport ⊆ U ∧ pointTwistPoleMul F E x x (s x) = c ∧
      (∀ᶠ z in 𝓝 x,
        (trivializationAt F (pointTwistCore F E x).Fiber x ⟨z, s z⟩).2 =
          (trivializationAt F E x ⟨x, c⟩).2) ∧
      (∀ᶠ z in 𝓝[≠] x, (trivializationAt F E x ⟨z, pointTwistDiv F E x z (s z)⟩).2 =
        (pointTwistCoord x z)⁻¹ • (trivializationAt F E x ⟨x, c⟩).2) := by
  let t := trivializationAt F (pointTwistCore F E x).Fiber x
  let v := (trivializationAt F E x ⟨x, c⟩).2
  have xt : x ∈ t.baseSet := mem_baseSet_trivializationAt _ _ _
  obtain ⟨s, hc, hsub, he⟩ := exists_smoothSection_eq_near_of_holomorphicReading t
    (hU.inter t.open_baseSet) ⟨hx, xt⟩ inter_subset_right
    (contMDiffOn_const (c := v))
  have ht : t = (pointTwistCore F E x).localTriv (x, true) :=
    signedPointTwistCore_trivializationAt_self F E x true
  have hbase : ∀ z ∈ t.baseSet, z ∈ (pointTwistCore F E x).baseSet (x, true) := by
    intro z hz
    rw [ht, signedPointTwistCore_localTriv_baseSet] at hz
    rwa [signedPointTwistCore_baseSet]
  have hread : ∀ᶠ z in 𝓝 x,
      (trivializationAt F E x ⟨z, pointTwistPoleMul F E x z (s z)⟩).2 = v := by
    filter_upwards [he, t.open_baseSet.mem_nhds xt] with z hz hzt
    rw [ht] at hz
    exact (trivializationAt_pointTwistPoleMul (hbase z hzt) (s z)).trans hz
  refine ⟨s, hc, hsub.trans inter_subset_left, ?_, he, ?_⟩
  · have hxE := mem_baseSet_trivializationAt F E x
    apply ((trivializationAt F E x).linearEquivAt ℂ x hxE).injective
    simpa only [Trivialization.linearEquivAt_apply] using hread.self_of_nhds
  · have hnear : ∀ᶠ z in 𝓝 x, z ∈ t.baseSet := t.open_baseSet.mem_nhds xt
    filter_upwards [hread.filter_mono nhdsWithin_le_nhds, hnear.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hzt hn
    change z ≠ x at hn
    have hzt' := mem_signedPointTwistCore_baseSet.1 (hbase z hzt)
    have hmul := (trivializationAt_pointTwistPoleMul_of_ne (y := x) hn hzt'.1 (s z)).symm.trans hz
    have hchart : z ∈ (chartAt ℂ x).source := by
      simpa only [pointTwistBaseSet_true] using hzt'.2
    exact (inv_smul_smul₀ (pointTwistCoord_ne_zero hchart hn) _).symm.trans
      (congrArg (fun q : F ↦ (pointTwistCoord x z)⁻¹ • q) hmul)

end TauCeti
