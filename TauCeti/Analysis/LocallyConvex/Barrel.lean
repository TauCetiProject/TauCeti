/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.RCLike
public import TauCeti.Analysis.Convex.Gauge.Basic
public import TauCeti.Analysis.LocallyConvex.Barrelled.Basic
public import TauCeti.Analysis.LocallyConvex.Bipolar

/-!
# Barrels and barrelled spaces

A *barrel* in a topological vector space `E` over `𝕜 = ℝ` or `ℂ` is a closed, absolutely convex,
absorbent set (`TauCeti.IsBarrel`). Bourbaki calls a locally convex space barrelled when every
barrel is a neighbourhood of zero, while Mathlib's `BarrelledSpace 𝕜 E` asks that every lower
semicontinuous seminorm be continuous. On any topological vector space, locally convex or not, the
barrel condition is equivalent to `BarrelledSpace 𝕜 E` (`TauCeti.barrelledSpace_iff_isBarrel`).
The two translations between barrels and seminorms are:

* the closed balls `p.closedBall 0 r`, `r > 0`, of a lower semicontinuous seminorm `p` are barrels
  (`Seminorm.isBarrel_closedBall`); for instance closed balls about zero in a seminormed space
  (`TauCeti.isBarrel_closedBall`);
* the gauge of a barrel `T` is a lower semicontinuous seminorm
  (`TauCeti.IsBarrel.lowerSemicontinuous_gauge`, a case of `IsClosed.lowerSemicontinuous_gauge`
  for closed absorbent sets star-shaped about zero), whose open unit ball lies in `T`; hence in a
  barrelled space every barrel is a neighbourhood of zero (`TauCeti.IsBarrel.mem_nhds_zero`).

Consequently linear maps from a barrelled space to a locally convex space, continuous or not, are
nearly continuous (`LinearMap.closure_preimage_mem_nhds_zero_of_barrelledSpace`).

In terms of the dual: on a barrelled space every bounded subset of the weak-star dual
`WeakDual 𝕜 E` is equicontinuous (`Bornology.IsVonNBounded.equicontinuous_weakDual`, the
Banach–Steinhaus theorem, over any nontrivially normed field), and a locally convex space with this
property is barrelled (`TauCeti.barrelledSpace_iff_equicontinuous_of_isVonNBounded`): the polar of
a barrel is weak-star bounded (`Absorbent.isVonNBounded_weakDual_polar`), and by the bipolar
theorem the barrel is the polar of its polar.

## References

* N. Bourbaki, *Topological Vector Spaces*, Chapter III, §4, no. 1 and no. 2.
* H. H. Schaefer, M. P. Wolff, *Topological Vector Spaces*, Chapter II, §7, and Chapter IV, §5.
-/

public section

open Bornology Filter Set Topology
open scoped ComplexOrder Pointwise

namespace TauCeti

/-- A *barrel* in a topological vector space is a closed, absolutely convex, absorbent set. -/
@[mk_iff]
structure IsBarrel (𝕜 : Type*) {E : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [TopologicalSpace E] (T : Set E) : Prop where
  /-- A barrel is closed. -/
  isClosed : IsClosed T
  /-- A barrel is absolutely convex. -/
  absConvex : AbsConvex 𝕜 T
  /-- A barrel is absorbent. -/
  absorbent : Absorbent 𝕜 T

namespace IsBarrel

section SeminormedRing

variable {𝕜 E : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
  [TopologicalSpace E] {T : Set E}

/-- A barrel is balanced. -/
theorem balanced (hT : IsBarrel 𝕜 T) : Balanced 𝕜 T :=
  hT.absConvex.1

end SeminormedRing

section NontriviallyNormedField

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [PartialOrder 𝕜] [AddCommMonoid E]
  [DistribMulAction 𝕜 E] [TopologicalSpace E] {T : Set E}

/-- A barrel contains zero. -/
theorem zero_mem (hT : IsBarrel 𝕜 T) : (0 : E) ∈ T :=
  hT.absorbent.zero_mem

/-- A barrel is nonempty. -/
theorem nonempty (hT : IsBarrel 𝕜 T) : T.Nonempty :=
  ⟨0, hT.zero_mem⟩

end NontriviallyNormedField

section RealModule

variable {𝕜 E : Type*} [RCLike 𝕜] [TopologicalSpace E] {T : Set E}

section AddCommMonoid

variable [AddCommMonoid E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- A barrel is convex over `ℝ`. -/
theorem convex (hT : IsBarrel 𝕜 T) : Convex ℝ T :=
  convex_RCLike_iff_convex_real.1 hT.absConvex.2

/-- A barrel is absorbent over `ℝ`. -/
theorem absorbent_real (hT : IsBarrel 𝕜 T) : Absorbent ℝ T := fun x ↦
  (hT.absorbent x).restrict_scalars <| by
    simpa [Algebra.smul_def] using RCLike.tendsto_ofReal_cobounded_cobounded 𝕜

end AddCommMonoid

variable [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- The gauge of a barrel is lower semicontinuous (`IsClosed.lowerSemicontinuous_gauge`). -/
theorem lowerSemicontinuous_gauge [ContinuousConstSMul 𝕜 E] (hT : IsBarrel 𝕜 T) :
    LowerSemicontinuous (gauge T) :=
  have := IsScalarTower.continuousConstSMul ℝ 𝕜 E
  hT.isClosed.lowerSemicontinuous_gauge (hT.convex.starConvex hT.zero_mem) hT.absorbent_real

end RealModule

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [ContinuousConstSMul 𝕜 E] {T : Set E}

/-- In a barrelled space every barrel is a neighbourhood of zero. -/
theorem mem_nhds_zero [BarrelledSpace 𝕜 E] (hT : IsBarrel 𝕜 T) : T ∈ 𝓝 (0 : E) := by
  -- The gauge is taken for the real structure obtained by restricting scalars.
  let : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  -- The gauge of `T` is a lower semicontinuous, hence continuous, seminorm.
  set p := gaugeSeminorm hT.balanced hT.convex hT.absorbent_real
  have hp : Continuous p := p.continuous_of_lowerSemicontinuous hT.lowerSemicontinuous_gauge
  -- Its open unit ball is a neighbourhood of zero contained in `T`.
  refine mem_of_superset ((isOpen_lt hp continuous_const).mem_nhds (show p 0 < 1 by simp)) ?_
  exact setOfPred_gauge_lt_one_subset_self hT.convex hT.zero_mem hT.absorbent_real

end RCLike

end IsBarrel

end TauCeti

/-- **Linear maps from a barrelled space are nearly continuous**: the closure of the preimage of a
neighbourhood of zero in a locally convex space is a neighbourhood of zero. -/
theorem LinearMap.closure_preimage_mem_nhds_zero_of_barrelledSpace {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [BarrelledSpace 𝕜 E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    [ContinuousSMul 𝕜 F] [LocallyConvexSpace 𝕜 F] (f : E →ₗ[𝕜] F) {U : Set F}
    (hU : U ∈ 𝓝 (0 : F)) : closure (f ⁻¹' U) ∈ 𝓝 (0 : E) := by
  obtain ⟨V, ⟨hV, hVc⟩, hVU⟩ := (nhds_hasBasis_absConvex 𝕜 F).mem_iff.1 hU
  refine mem_of_superset ?_ (closure_mono (preimage_mono hVU))
  rw [id_eq]
  refine TauCeti.IsBarrel.mem_nhds_zero (𝕜 := 𝕜) ⟨isClosed_closure, ?_, ?_⟩
  · refine AbsConvex.closure ⟨fun a ha ↦ ?_, hVc.2.linear_preimage f⟩
    rintro _ ⟨x, hx, rfl⟩
    simpa using hVc.1 a ha (smul_mem_smul_set hx)
  · refine Absorbent.mono (fun x ↦ ?_) subset_closure
    filter_upwards [absorbent_nhds_zero (𝕜 := 𝕜) hV (f x),
      Bornology.eventually_ne_cobounded (0 : 𝕜)] with a ha ha0
    rw [singleton_subset_iff, mem_smul_set_iff_inv_smul_mem₀ ha0] at ha ⊢
    simpa using ha

/-- A closed ball about zero of positive radius of a lower semicontinuous seminorm over `ℝ` or `ℂ`
is a barrel. -/
theorem Seminorm.isBarrel_closedBall {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (p : Seminorm 𝕜 E) (hp : LowerSemicontinuous p) {r : ℝ} (hr : 0 < r) :
    TauCeti.IsBarrel 𝕜 (p.closedBall 0 r) := by
  let : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  refine ⟨?_, ⟨p.balanced_closedBall_zero r, ?_⟩, p.absorbent_closedBall_zero hr⟩
  · rw [p.closedBall_zero_eq]
    exact hp.isClosed_preimage r
  · exact convex_RCLike_iff_convex_real.2 (p.convex_closedBall 0 r)

namespace TauCeti

/-- In a seminormed space over `ℝ` or `ℂ`, a closed ball about zero of positive radius is a
barrel. -/
theorem isBarrel_closedBall {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {r : ℝ} (hr : 0 < r) : IsBarrel 𝕜 (Metric.closedBall (0 : E) r) := by
  simpa using (normSeminorm 𝕜 E).isBarrel_closedBall continuous_norm.lowerSemicontinuous hr

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]

/-- **Barrels and barrelled spaces.** A topological vector space over `ℝ` or `ℂ` is barrelled, in
the sense that every lower semicontinuous seminorm is continuous, if and only if every barrel is a
neighbourhood of zero. -/
theorem barrelledSpace_iff_isBarrel :
    BarrelledSpace 𝕜 E ↔ ∀ T : Set E, IsBarrel 𝕜 T → T ∈ 𝓝 (0 : E) := by
  refine ⟨fun _ _ hT ↦ hT.mem_nhds_zero, fun h ↦ ⟨fun p hp ↦ ?_⟩⟩
  exact Seminorm.continuous' (r := 1) (h _ (p.isBarrel_closedBall hp one_pos))

end RCLike

end TauCeti

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [PolynormableSpace 𝕜 E]

/-- A locally convex space over `ℝ` or `ℂ` is barrelled if and only if every bounded subset of its
weak-star dual is equicontinuous. -/
theorem barrelledSpace_iff_equicontinuous_of_isVonNBounded :
    BarrelledSpace 𝕜 E ↔ ∀ s : Set (WeakDual 𝕜 E), IsVonNBounded 𝕜 s →
      Equicontinuous fun f : s ↦ ((f : WeakDual 𝕜 E) : E → 𝕜) := by
  have := PolynormableSpace.isTopologicalAddGroup (𝕜 := 𝕜) (E := E)
  refine ⟨fun _ _ hs ↦ hs.equicontinuous_weakDual, fun h ↦ ?_⟩
  refine barrelledSpace_iff_isBarrel.2 fun T hT ↦ ?_
  -- The polar of the barrel `T` is weak-star bounded, since `T` is absorbent; equicontinuity at
  -- zero makes the set where its elements are small a neighbourhood of zero.
  have hU : {x : E | ∀ f ∈ StrongDual.polar 𝕜 T, ‖f x‖ < 1} ∈ 𝓝 (0 : E) := by
    have := h _ hT.absorbent.isVonNBounded_weakDual_polar 0 _
      (Metric.dist_mem_uniformity one_pos)
    filter_upwards [this] with x hx f hf
    -- Pass from the strong-dual polar to the weak-star polar through `StrongDual.toWeakDual`.
    have hf' : StrongDual.toWeakDual f ∈ WeakDual.polar 𝕜 T := by
      rwa [WeakDual.polar, Set.mem_preimage, StrongDual.toStrongDual_toWeakDual]
    simpa [StrongDual.toWeakDual_apply] using hx ⟨_, hf'⟩
  -- By the bipolar theorem, that polar is the closed absolutely convex set `T` itself.
  let : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace
  refine mem_of_superset hU fun x hx ↦ ?_
  have hcl : x ∈ (topDualPairing 𝕜 E).polar (StrongDual.polar 𝕜 T) := by
    rw [LinearMap.polar_mem_iff]
    exact fun f hf ↦ (hx f hf).le
  rwa [hT.absConvex.bipolar_eq_closure hT.nonempty, hT.isClosed.closure_eq] at hcl

end TauCeti
