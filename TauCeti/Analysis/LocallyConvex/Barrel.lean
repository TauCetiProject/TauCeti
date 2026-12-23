/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.SpecificLimits.RCLike
public import TauCeti.Analysis.LocallyConvex.Bipolar
public import TauCeti.Analysis.LocallyConvex.IsWeak

/-!
# Barrels and barrelled spaces

A *barrel* in a topological vector space `E` over `𝕜 = ℝ` or `ℂ` is a closed, absolutely convex,
absorbent set (`TauCeti.IsBarrel`). Bourbaki calls `E` barrelled when every barrel is a
neighbourhood of zero, while Mathlib's `BarrelledSpace 𝕜 E` asks that every lower semicontinuous
seminorm be continuous. The two definitions agree (`TauCeti.barrelledSpace_iff_isBarrel`), and no
local convexity is needed for this. The two translations between barrels and seminorms are:

* the closed balls `p.closedBall 0 r`, `r > 0`, of a lower semicontinuous seminorm `p` are barrels
  (`Seminorm.isBarrel_closedBall`); for instance closed balls about zero in a seminormed space
  (`TauCeti.isBarrel_closedBall`);
* the gauge of a barrel `T` is a lower semicontinuous seminorm
  (`TauCeti.IsBarrel.lowerSemicontinuous_gauge`, a case of `IsClosed.lowerSemicontinuous_gauge` for
  closed absorbent sets star-shaped about zero), whose open unit ball lies in `T`; hence in a
  barrelled space every barrel is a neighbourhood of zero (`TauCeti.IsBarrel.mem_nhds_zero`).

In terms of the dual: on a barrelled space every bounded subset of the weak-star dual
`WeakDual 𝕜 E` is equicontinuous (`Bornology.IsVonNBounded.equicontinuous_weakDual`, the
Banach–Steinhaus theorem, over any nontrivially normed field), and a locally convex space with this
property is barrelled (`TauCeti.barrelledSpace_iff_equicontinuous_of_isVonNBounded`): the polar of
a barrel is weak-star bounded (`WeakDual.isVonNBounded_polar`), and by the bipolar theorem the
barrel is the polar of its polar.

## References

* N. Bourbaki, *Topological Vector Spaces*, Chapter III, §4, no. 1 and no. 2.
* H. H. Schaefer, M. P. Wolff, *Topological Vector Spaces*, Chapter II, §7, and Chapter IV, §5.
-/

public section

open Bornology Filter Set Topology
open scoped ComplexOrder Pointwise

/-- The gauge of a closed absorbent set `T` that is star-shaped about zero, in a real topological
vector space, is lower semicontinuous: for `r ≥ 0` the set `{x | gauge T x ≤ r}` is the
intersection of the closed sets `r' • T`, `r' > r`. -/
theorem IsClosed.lowerSemicontinuous_gauge {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousConstSMul ℝ E] {T : Set E} (hT : IsClosed T)
    (hc : StarConvex ℝ 0 T) (ha : Absorbent ℝ T) : LowerSemicontinuous (gauge T) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun r ↦ ?_
  rcases lt_or_ge r 0 with hr | hr
  · have : gauge T ⁻¹' Iic r = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hr.not_ge <| (gauge_nonneg x).trans hx
    rw [this]
    exact isClosed_empty
  · have : gauge T ⁻¹' Iic r = ⋂ (r' : ℝ) (_ : r < r'), r' • T := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_iInter]
      refine ⟨fun h r' hr' ↦ ?_, fun h ↦ le_of_forall_gt_imp_ge_of_dense fun r' hr' ↦
        gauge_le_of_mem (hr.trans hr'.le) (h r' hr')⟩
      by_contra hx
      exact (h.trans_lt hr').not_ge (le_gauge_of_notMem hc (ha x) hx)
    rw [this]
    exact isClosed_iInter fun r' ↦ isClosed_iInter fun hr' ↦
      hT.smul_of_ne_zero (hr.trans_lt hr').ne'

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

namespace Bornology.IsVonNBounded

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [BarrelledSpace 𝕜 E]

/-- **Banach–Steinhaus theorem for functionals.** On a barrelled space, every bounded subset of the
weak-star dual is equicontinuous. -/
theorem equicontinuous_weakDual {s : Set (WeakDual 𝕜 E)} (hs : IsVonNBounded 𝕜 s) :
    Equicontinuous fun f : s ↦ ((f : WeakDual 𝕜 E) : E → 𝕜) := by
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have H := (PolynormableSpace.banach_steinhaus
    (𝓕 := fun f : s ↦ WeakDual.toStrongDual (f : WeakDual 𝕜 E)) fun x ↦ ?_).equicontinuous
  · simpa only [Function.comp_def, WeakDual.coe_toStrongDual] using H
  -- Evaluation at `x` is continuous on the weak-star dual, so it maps `s` to a bounded set.
  simpa only [Set.image_eq_range, LinearMap.IsWeak.eval_apply_apply, WeakDual.pairing_apply_apply,
    WeakDual.toStrongDual_apply] using hs.image (LinearMap.IsWeak.eval (WeakDual.pairing 𝕜 E) x)

end Bornology.IsVonNBounded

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
    have := h _ (WeakDual.isVonNBounded_polar hT.absorbent) 0 _
      (Metric.dist_mem_uniformity one_pos)
    filter_upwards [this] with x hx f hf
    -- Pass from the strong-dual polar to the weak-star polar through `StrongDual.toWeakDual`.
    have hf' : StrongDual.toWeakDual f ∈ WeakDual.polar 𝕜 T := by
      rw [WeakDual.polar_def]
      intro y hy
      rw [StrongDual.toWeakDual_apply]
      exact (StrongDual.mem_polar_iff (𝕜 := 𝕜) T).1 hf y hy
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
