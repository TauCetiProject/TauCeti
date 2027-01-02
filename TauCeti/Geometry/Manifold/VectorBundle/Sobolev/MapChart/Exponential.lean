/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.GraphTube
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.MapChart.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.MapChart.Transition

/-!
# The exponential chart of the space of Sobolev maps near a smooth map

Let `M` be a closed manifold, `N` a Riemannian manifold without boundary and `u : M → N` a smooth
map. The exponential map of `N` identifies vector fields along `u` that are small in the sup norm,
which are sections of the bundle `u^* TN`, with maps from `M` to `N` that are uniformly close to
`u`: the section `ξ` corresponds to `x ↦ exp_{u x} (ξ x)`. This file constructs this identification
for the class `W^{1,p}`, when the elements of `W^{1,p}(u^* TN)` have continuous representatives, for
instance for `p` above the dimension of `M`, so for `p > 2` over closed surfaces
(`TauCeti.SobolevSection.HasContinuousRepresentatives.of_finrank_lt`). It is a bijection from an
open neighbourhood of `0` in the Banach space `W^{1,p}(u^* TN)` onto the Sobolev maps with graph in
an open neighbourhood of the graph of `u`.

The radius `r` of the tangent balls is uniform along the compact set `u(M)`: the exponential map
`exp_q` is a diffeomorphism from the ball of radius `r` onto its image for all `q` in a
neighbourhood of `u(M)`
(`IsCompact.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball`).

## Main definitions

* `TauCeti.SobolevSection.expChart`: the exponential chart of the space of Sobolev maps.

## Main results

* `TauCeti.SobolevSection.expChart_eq_mapChart`: it is the chart `TauCeti.SobolevSection.mapChart`
  defined by the fibrewise exponential map.
* `TauCeti.SobolevSection.expChart_apply`, `TauCeti.SobolevSection.expChart_source`,
  `TauCeti.SobolevSection.expChart_target`: its values, source and target, with simpler forms
  `TauCeti.SobolevSection.expChart_source_of_forall_mem` and
  `TauCeti.SobolevSection.expChart_target_of_forall_mem` when `u(M) ⊆ U`.
* `TauCeti.SobolevSection.toSection_expChart_symm`: its inverse sends `f` to the section
  `x ↦ log_{u x} (f x)`, for the Riemannian logarithm.
* `TauCeti.SobolevSection.expChart_zero`, `TauCeti.SobolevSection.expChart_symm_self`: it sends the
  zero section to `u`, and its inverse sends `u` to the zero section. These lie in its source and
  target (`TauCeti.SobolevSection.zero_mem_expChart_source`,
  `TauCeti.SobolevSection.mem_expChart_target_self`).
* `TauCeti.SobolevSection.isOpen_expChart_source`: its source is open.
* `TauCeti.SobolevSection.hasStrictFDerivAt_comp_expChart_apply`: the derivative at `ξ = 0` of
  `f (exp_u ξ (x))` is `ξ ↦ df (ξ x)`.
* `TauCeti.SobolevSection.contMDiffAt_expChart_apply`: the value `exp_u ξ (x)` is a smooth function
  of `ξ` wherever `ξ x` lies in the domain of the exponential map, in particular at `ξ = 0`.
* `TauCeti.SobolevSection.expChart_ofExponentLEL`,
  `TauCeti.SobolevSection.ofExponentLEL_mem_expChart_source_iff`: it commutes with lowering the
  exponent `p`.
* `TauCeti.SobolevSection.tendsto_nhds_of_eventually_coe_eq_expChart`: it is continuous at the zero
  section for the topology of uniform convergence on the maps `M → N`.
* `TauCeti.SobolevSection.contDiffOn_expChart_trans_symm`: the transition map between the
  exponential charts at two smooth maps is smooth, on an open domain
  (`TauCeti.SobolevSection.isOpen_expChart_trans_symm_source`).
* `TauCeti.SobolevSection.exists_bijOn_riemannianExp_toSection`: for some radius `r > 0`, the map
  `ξ ↦ (x ↦ exp_{u x} (ξ x))` is a bijection from the sections of pointwise norm less than `r` onto
  the Sobolev maps with graph in an open neighbourhood of the graph of `u`.
* `TauCeti.SobolevSection.exists_contMDiff_homotopic_mem_expChart_target`: the exponential charts at
  smooth maps cover all the `W^{1,p}` maps, for instance for `p` above the dimension of `M`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

universe u

namespace TauCeti

namespace SobolevSection

private theorem contMDiffVectorBundle_one_pullback {E M E' H' N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] {u : C(M, N)} (hu : ContMDiff 𝓘(ℝ, E) J ∞ u) :
    ContMDiffVectorBundle 1 E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) 𝓘(ℝ, E) :=
  Bundle.Pullback.contMDiffVectorBundle (hu.of_le (by simp))

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun y : N ↦ TangentSpace J y)]
  {u : C(M, N)} (hu : ContMDiff 𝓘(ℝ, E) J ∞ u)
  {A : FiniteBundleAtlas E M E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : HasContinuousRepresentatives A volume p 1)
  {U : Set N} {r : ℝ} (hU : IsOpen U)
  (hr : ∀ q ∈ U, Manifold.IsNormalDomain J N q (Metric.ball 0 r))

/-- **The exponential chart of the space of Sobolev maps near `u`.** The map
`ξ ↦ (x ↦ exp_{u x} (ξ x))` from elements of `W^{1,p}(u^* TN)` to Sobolev maps `M → N`, where the
elements of `W^{1,p}(u^* TN)` are assumed to have continuous representatives and the tangent balls
of radius `r` at the points of the open set `U` are normal domains. When `u(M) ⊆ U`,
its source consists of the elements of pointwise norm less than `r`
(`expChart_source_of_forall_mem`); otherwise its source is empty (`expChart_source`). -/
def expChart : PartialEquiv (SobolevSection A volume p 1) (M → N) :=
  have := contMDiffVectorBundle_one_pullback hu
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  mapChart (Manifold.riemannianExpGraphTube hu hU hr) h (by simp) fun _ _ ↦ by
    rw [Manifold.riemannianExpGraphTube_apply]

/-- The exponential chart is the chart of the space of Sobolev maps defined by the fibrewise
exponential map near the zero section of `u^* TN`. -/
theorem expChart_eq_mapChart :
    haveI : ContMDiffVectorBundle 1 E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) 𝓘(ℝ, E) :=
      Bundle.Pullback.contMDiffVectorBundle (hu.of_le (by simp))
    haveI : IsManifold J 1 N := .of_le (n := ∞) (by simp)
    expChart hu h hU hr = mapChart (Manifold.riemannianExpGraphTube hu hU hr) h (by simp)
      (fun _ _ ↦ by rw [Manifold.riemannianExpGraphTube_apply]) :=
  (rfl)

/-- The value of the exponential chart at `ξ` is the map `x ↦ exp_{u x} (ξ x)`. -/
@[simp]
theorem expChart_apply (ξ : SobolevSection A volume p 1) (x : M) :
    expChart hu h hU hr ξ x = Manifold.riemannianExp J N (u x) (toSection ξ x) := by
  have := contMDiffVectorBundle_one_pullback hu
  rw [expChart]
  exact (mapChart_apply h _ _ ξ x).trans
    (congrArg Prod.snd (Manifold.riemannianExpGraphTube_apply hr hu hU _))

/-- The source of the exponential chart consists of the elements of `W^{1,p}(u^* TN)` of pointwise
norm less than `r`, if `u x ∈ U` for all `x`; otherwise it is empty. -/
@[simp]
theorem expChart_source : (expChart hu h hU hr).source =
    {ξ | ∀ x, u x ∈ U ∧ ‖(toSection (A := A) ξ x : TangentSpace J (u x))‖ < r} := by
  have := contMDiffVectorBundle_one_pullback hu
  rw [expChart, mapChart_source]
  exact Set.ext fun ξ ↦ forall_congr' fun x ↦
    Manifold.mem_riemannianExpGraphTube_source hr hu hU

/-- **The exponential chart does not depend on the exponent.** For `p ≤ q`, the exponential chart on
`W^{1,p}(u^* TN)` takes at the image of `ξ ∈ W^{1,q}(u^* TN)` the value of the exponential chart on
`W^{1,q}(u^* TN)` at `ξ`. -/
@[simp]
theorem expChart_ofExponentLEL {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q)
    (ξ : SobolevSection A volume q 1) :
    expChart hu h hU hr (A.sectionChartData.ofExponentLEL volume 1 hpq ξ) =
      expChart hu (h.mono hpq le_rfl) hU hr ξ := by
  have := contMDiffVectorBundle_one_pullback hu
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  rw [expChart_eq_mapChart, expChart_eq_mapChart, mapChart_ofExponentLEL]

/-- For `p ≤ q`, an element of `W^{1,q}(u^* TN)` lies in the source of the exponential chart exactly
when its image in `W^{1,p}(u^* TN)` does. -/
theorem ofExponentLEL_mem_expChart_source_iff {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q)
    {ξ : SobolevSection A volume q 1} :
    A.sectionChartData.ofExponentLEL volume 1 hpq ξ ∈ (expChart hu h hU hr).source ↔
      ξ ∈ (expChart hu (h.mono hpq le_rfl) hU hr).source := by
  have := contMDiffVectorBundle_one_pullback hu
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  rw [expChart_eq_mapChart, expChart_eq_mapChart, ofExponentLEL_mem_mapChart_source_iff]

/-- If `u(M) ⊆ U`, then the source of the exponential chart consists of the elements of
`W^{1,p}(u^* TN)` of pointwise norm less than `r`. -/
theorem expChart_source_of_forall_mem (huU : ∀ x, u x ∈ U) : (expChart hu h hU hr).source =
    {ξ | ∀ x, ‖(toSection (A := A) ξ x : TangentSpace J (u x))‖ < r} := by
  simp only [expChart_source, huU, true_and]

/-- The target of the exponential chart consists of the Sobolev maps `f` such that `u x ∈ U` and
`f x` lies in the image of the ball of radius `r` under `exp_{u x}`, for all `x`. -/
@[simp]
theorem expChart_target : (expChart hu h hU hr).target =
    {f | IsSobolevMap 𝓘(ℝ, E) J p f ∧
      ∀ x, u x ∈ U ∧ f x ∈ Manifold.riemannianExp J N (u x) '' Metric.ball 0 r} := by
  have := contMDiffVectorBundle_one_pullback hu
  rw [expChart, mapChart_target]
  exact Set.ext fun f ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦
    Manifold.mem_riemannianExpGraphTube_target hr hu hU

/-- If `u(M) ⊆ U`, then the target of the exponential chart consists of the Sobolev maps `f` such
that `f x` lies in the image of the ball of radius `r` under `exp_{u x}`, for all `x`. -/
theorem expChart_target_of_forall_mem (huU : ∀ x, u x ∈ U) : (expChart hu h hU hr).target =
    {f | IsSobolevMap 𝓘(ℝ, E) J p f ∧
      ∀ x, f x ∈ Manifold.riemannianExp J N (u x) '' Metric.ball 0 r} := by
  simp only [expChart_target, huU, true_and]

/-- The inverse of the exponential chart sends a Sobolev map `f` in its target to the element of
`W^{1,p}(u^* TN)` with continuous representative `x ↦ log_{u x} (f x)`, for the Riemannian logarithm
relative to the ball of radius `r`. -/
theorem toSection_expChart_symm {f : M → N} (hf : f ∈ (expChart (A := A) hu h hU hr).target)
    (x : M) : toSection ((expChart (A := A) hu h hU hr).symm f) x =
      Manifold.riemannianLog J N (u x) (Metric.ball 0 r) (f x) := by
  have := contMDiffVectorBundle_one_pullback hu
  rw [expChart] at hf ⊢
  exact TotalSpace.mk_injective (F := E') x ((mk_toSection_mapChart_symm h _ _ hf x).trans
    (Manifold.riemannianExpGraphTube_symm_apply hr hu hU (x, f x)))

/-- The exponential chart sends the zero section to `u`. -/
@[simp]
theorem expChart_zero : expChart hu h hU hr 0 = u := by
  funext x
  rw [expChart_apply]
  exact (congrArg (Manifold.riemannianExp J N (u x)) (congrFun (toSection_zero h) x)).trans
    (Manifold.riemannianExp_zero _)

/-- The value at `exp_u ξ (x)` of a map `f` which is `C¹` at `u x` has a strict derivative at
`ξ = 0`, which is `ξ ↦ df (ξ x)`. -/
theorem hasStrictFDerivAt_comp_expChart_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : N → G} {x : M} (hf : ContMDiffAt J 𝓘(ℝ, G) 1 f (u x)) :
    letI L : TangentSpace J (u x) →L[ℝ] G := mvfderiv J f (u x)
    HasStrictFDerivAt (fun ξ : SobolevSection A volume p 1 ↦ f (expChart hu h hU hr ξ x))
      (L.comp (evalL h x)) 0 := by
  let F : TangentSpace J (u x) → G := f ∘ Manifold.riemannianExp J N (u x)
  have hF : ContDiffAt ℝ 1 F 0 := by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := J) (0 : TangentSpace J (u x))
      ?_ ((Manifold.contMDiffAt_riemannianExp (Manifold.zero_mem_expDomain _)).of_le (by simp)))
    rwa [Manifold.riemannianExp_zero]
  have hF' : HasStrictFDerivAt F (mvfderiv J f (u x)) 0 :=
    hF.hasStrictFDerivAt (Manifold.hasFDerivAt_comp_riemannianExp_zero
      (hf.mdifferentiableAt one_ne_zero)) one_ne_zero
  have h0 : evalL (A := A) h x (0 : SobolevSection A volume p 1) = 0 := map_zero _
  have h1 := HasStrictFDerivAt.comp (f := evalL (A := A) h x) (g := F)
    (0 : SobolevSection A volume p 1) (by rw [h0]; exact hF') (evalL h x).hasStrictFDerivAt
  have hfun : (fun ξ : SobolevSection A volume p 1 ↦ f (expChart hu h hU hr ξ x)) =
      fun ξ ↦ F (evalL h x ξ) := funext fun ξ ↦
    congrArg f ((expChart_apply hu h hU hr ξ x).trans
      (congrArg (Manifold.riemannianExp J N (u x)) (evalL_apply h x ξ).symm))
  rw [hfun]
  exact h1

/-- **The value of the exponential chart at a point is smooth in the section.** For every `x`, the
map `ξ ↦ exp_u ξ (x)` from `W^{1,p}(u^* TN)` to `N` is smooth at every `ξ₀` whose value at `x` lies
in the domain of the exponential map at `u x`, in particular at `ξ₀ = 0`. -/
theorem contMDiffAt_expChart_apply (x : M) {ξ₀ : SobolevSection A volume p 1}
    (hξ₀ : toSection ξ₀ x ∈ Manifold.expDomain J N (u x)) :
    ContMDiffAt 𝓘(ℝ, SobolevSection A volume p 1) J ∞
      (fun ξ : SobolevSection A volume p 1 ↦ expChart hu h hU hr ξ x) ξ₀ := by
  have he : ContMDiffAt 𝓘(ℝ, TangentSpace J (u x)) J ∞ (Manifold.riemannianExp J N (u x))
      (evalL (A := A) h x ξ₀) := by
    rw [evalL_apply]
    exact Manifold.contMDiffAt_riemannianExp hξ₀
  refine (he.comp ξ₀ (evalL (A := A) h x).contDiff.contMDiff.contMDiffAt).congr_of_eventuallyEq
    (.of_forall fun ξ ↦ ?_)
  exact (expChart_apply hu h hU hr ξ x).trans
    (congrArg (Manifold.riemannianExp J N (u x)) (evalL_apply h x ξ).symm)

/-- If `u(M) ⊆ U`, then the zero section lies in the source of the exponential chart. -/
theorem zero_mem_expChart_source (huU : ∀ x, u x ∈ U) :
    0 ∈ (expChart (A := A) hu h hU hr).source := by
  rw [expChart_source_of_forall_mem hu h hU hr huU]
  intro x
  exact ((congrArg (fun v : TangentSpace J (u x) ↦ ‖v‖) (congrFun (toSection_zero h) x)).trans
    norm_zero).trans_lt (Metric.pos_of_mem_ball (hr (u x) (huU x)).zero_mem)

/-- If `u(M) ⊆ U`, then the centre `u` lies in the target of the exponential chart. -/
theorem mem_expChart_target_self (huU : ∀ x, u x ∈ U) :
    ⇑u ∈ (expChart (A := A) hu h hU hr).target := by
  simpa only [expChart_zero] using
    (expChart hu h hU hr).map_source (zero_mem_expChart_source hu h hU hr huU)

/-- If `u(M) ⊆ U`, then the inverse of the exponential chart sends the centre `u` to the zero
section. -/
@[simp]
theorem expChart_symm_self (huU : ∀ x, u x ∈ U) :
    (expChart (A := A) hu h hU hr).symm u = 0 := by
  simpa only [expChart_zero] using
    (expChart hu h hU hr).left_inv (zero_mem_expChart_source hu h hU hr huU)

/-- The source of the exponential chart is open in the Banach space `W^{1,p}(u^* TN)`. -/
theorem isOpen_expChart_source : IsOpen (expChart hu h hU hr).source := by
  have := contMDiffVectorBundle_one_pullback hu
  rw [expChart]
  exact isOpen_mapChart_source ..

include hu h in
/-- **Sobolev maps near a smooth map are exponentials of small `W^{1,p}` sections.** Let `u : M → N`
be a smooth map from a closed manifold to a Riemannian manifold without boundary, and suppose that
the elements of `W^{1,p}(u^* TN)` have continuous representatives. There are a radius `r > 0` and an
open neighbourhood `W` of the graph of `u` in `M × N` such that `ξ ↦ (x ↦ exp_{u x} (ξ x))` is a
bijection from the elements of `W^{1,p}(u^* TN)` of pointwise norm less than `r` onto the Sobolev
maps with graph in `W`. By `ContinuousMap.isOpen_setOfPred_forall_prodMk_mem`, the last condition
defines a neighbourhood of `u` for the topology of uniform convergence. -/
theorem exists_bijOn_riemannianExp_toSection :
    ∃ r > 0, ∃ W : Set (M × N), IsOpen W ∧ (∀ x, (x, u x) ∈ W) ∧
      BijOn (fun (ξ : SobolevSection A volume p 1) x ↦
          Manifold.riemannianExp J N (u x) (toSection ξ x))
        {ξ | ∀ x, ‖(toSection (A := A) ξ x : TangentSpace J (u x))‖ < r}
        {f | IsSobolevMap 𝓘(ℝ, E) J p f ∧ ∀ x, (x, f x) ∈ W} := by
  have := A.compactSpace
  obtain ⟨r, hr₀, U, hU, hKU, hr⟩ := (isCompact_range
    u.continuous).exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := J)
  have huU (x : M) : u x ∈ U := hKU (mem_range_self x)
  refine ⟨r, hr₀, (Manifold.riemannianExpGraphTube hu hU hr).target,
    (Manifold.riemannianExpGraphTube hu hU hr).open_target,
    Manifold.prodMk_mem_riemannianExpGraphTube_target hr hu hU huU hr₀, ?_⟩
  have hb := (expChart hu h hU hr).bijOn
  simp only [expChart_source_of_forall_mem hu h hU hr huU,
    expChart_target_of_forall_mem hu h hU hr huU] at hb
  simp only [Manifold.mem_riemannianExpGraphTube_target_of_forall_mem hr hu hU huU]
  exact hb.congr fun ξ _ ↦ funext fun x ↦ expChart_apply hu h hU hr ξ x

/-- **The exponential chart is continuous at `0` for uniform convergence**: if `ξ i → 0` in
`W^{1,p}(u^* TN)`, then the maps `x ↦ exp_{u x} (ξ i x)` converge to `u` in the compact-open
topology. The case of the exponential chart at the zero section of
`TauCeti.SobolevSection.tendsto_nhds_of_eventually_coe_eq_mapChart`. -/
theorem tendsto_nhds_of_eventually_coe_eq_expChart [T2Space M] (huU : ∀ x, u x ∈ U)
    {ι : Type*} {l : Filter ι} {ξ : ι → SobolevSection A volume p 1}
    (hξ : Tendsto ξ l (𝓝 0)) {v : ι → C(M, N)}
    (hv : ∀ᶠ i in l, ⇑(v i) = expChart hu h hU hr (ξ i)) : Tendsto v l (𝓝 u) := by
  have := contMDiffVectorBundle_one_pullback hu
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  exact tendsto_nhds_of_eventually_coe_eq_mapChart h _ _ (zero_mem_expChart_source hu h hU hr huU)
    hξ (expChart_zero hu h hU hr).symm hv

/-- **The exponential charts cover.** Every continuous `W^{1,p}` map `f : M → N` from a closed
manifold is homotopic to a smooth map `u` such that `f` lies in the image of an exponential chart at
`u`, whenever the elements of `W^{1,p}(u^* TN)` have continuous representatives. For `p` above the
dimension of `M` they always do
(`TauCeti.SobolevSection.HasContinuousRepresentatives.of_finrank_lt`). -/
theorem exists_contMDiff_homotopic_mem_expChart_target [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] {f : C(M, N)} (hf : IsSobolevMap 𝓘(ℝ, E) J p f) :
    ∃ (u : C(M, N)) (hu : ContMDiff 𝓘(ℝ, E) J ∞ u) (U : Set N) (hU : IsOpen U) (r : ℝ)
      (hr : ∀ q ∈ U, Manifold.IsNormalDomain J N q (Metric.ball 0 r)),
      f.Homotopic u ∧ (∀ x, u x ∈ U) ∧
        ∀ (A : FiniteBundleAtlas E M E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _)))
          (h : HasContinuousRepresentatives A volume p 1), ⇑f ∈ (expChart hu h hU hr).target := by
  obtain ⟨u, hu, U, hU, r, hr, hfu, huU, h⟩ :=
    f.exists_contMDiff_homotopic_mem_riemannianExpGraphTube_target 𝓘(ℝ, E) J
  refine ⟨u, hu, U, hU, r, hr, hfu, huU, fun A _ ↦ ?_⟩
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) 𝓘(ℝ, E) :=
    Bundle.Pullback.contMDiffVectorBundle hu
  rw [expChart_eq_mapChart, mapChart_target]
  exact ⟨hf, h⟩

section Transition

variable {u' : C(M, N)} (hu' : ContMDiff 𝓘(ℝ, E) J ∞ u')
  {A' : FiniteBundleAtlas E M E' ((u' : M → N) *ᵖ (TangentSpace J : N → Type _))}
  (h' : HasContinuousRepresentatives A' volume p 1) {U' : Set N} {r' : ℝ} (hU' : IsOpen U')
  (hr' : ∀ q ∈ U', Manifold.IsNormalDomain J N q (Metric.ball 0 r'))

/-- The domain of the transition map between the exponential charts at two smooth maps is open. -/
theorem isOpen_expChart_trans_symm_source :
    IsOpen ((expChart hu h hU hr).trans (expChart hu' h' hU' hr').symm).source := by
  have := contMDiffVectorBundle_one_pullback hu
  have := contMDiffVectorBundle_one_pullback hu'
  rw [expChart, expChart]
  exact isOpen_mapChart_trans_symm_source ..

/-- **The transition maps between exponential charts are smooth.** For smooth maps `u` and `u'` from
a closed smooth manifold to a Riemannian manifold without boundary, suppose that the elements of
`W^{1,p}(u^* TN)` and `W^{1,p}(u'^* TN)` have continuous representatives. Then the transition map
between the exponential charts at `u` and `u'` is a smooth map from an open subset of the Banach
space `W^{1,p}(u^* TN)` to the Banach space `W^{1,p}(u'^* TN)`. -/
theorem contDiffOn_expChart_trans_symm [IsManifold 𝓘(ℝ, E) ∞ M] :
    ContDiffOn ℝ ∞ ((expChart hu h hU hr).trans (expChart hu' h' hU' hr').symm)
      ((expChart hu h hU hr).trans (expChart hu' h' hU' hr').symm).source := by
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) 𝓘(ℝ, E) :=
    Bundle.Pullback.contMDiffVectorBundle hu
  have : ContMDiffVectorBundle ∞ E' ((u' : M → N) *ᵖ (TangentSpace J : N → Type _)) 𝓘(ℝ, E) :=
    Bundle.Pullback.contMDiffVectorBundle hu'
  rw [expChart, expChart]
  exact contDiffOn_mapChart_trans_symm (m := ⊤) _ _ _ _ _ (by simp)

end Transition

end SobolevSection

end TauCeti
