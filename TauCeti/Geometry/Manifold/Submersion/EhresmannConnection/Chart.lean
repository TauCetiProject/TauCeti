/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Graph
import TauCeti.Geometry.Manifold.Distribution.Diffeomorph
import TauCeti.Geometry.Manifold.Distribution.Transverse
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Submersion.FibredChart

/-!
# Ehresmann connections in fibred coordinates

Let `D` be a `C^n` Ehresmann connection on a map `f : P → B`. Read in coordinates in which `f`
is a projection, `D` is a graph connection: this file proves the local form `dv = A (u, v) du` of
a connection on a fibred manifold, with `C^n` coefficients `A`.

A *fibred chart* of `f` is a pair of partial diffeomorphisms `Φ` of `P` onto an open subset of
a product `F × K` and `ψ` of `B` onto an open subset of the model space `F` of `B`, in which `f`
reads as the first projection: `ψ (f y) = (Φ y).1` on the source of `Φ`. Every point of a `C^m`
submersion between manifolds with boundaryless models lies in the source of such a chart
(`Manifold.IsSubmersionAtOfComplement.exists_partialDiffeomorph_fst`).

In a fibred chart the differential of `Φ` carries the vertical spaces of `f` onto the vertical
subspace `0 × K`, so it carries the horizontal spaces of `D` onto subspaces of `F × K` meeting
`0 × K` only in `0`. The model space `F` of the base is finite-dimensional, being isomorphic to the
horizontal spaces of `D` (`TauCeti.IsEhresmannConnection.horizontalLift`). For `F`
finite-dimensional, a subspace of `F × K` of dimension `dim F` with this property is the graph of
a unique linear map `F → K`, and a family of such subspaces with `C^n` local frames around every
point of a set `V` is on `V` the graph distribution of a family `A`, `C^n` on `V`
(`TauCeti.exists_contDiffOn_eq_graphDistribution`). Pulling the connection back through `Φ⁻¹`
gives such a family on the target of `Φ`, since pulling back along a `C^m` local diffeomorphism
with `n + 1 ≤ m` preserves `C^n` local frames
(`TauCeti.IsContMDiffDistribution.exists_isDistributionFrameOn_of_eventually_eq_comap`). So in such
a fibred chart the connection is the graph connection of a family `A`, `C^n` on the target of `Φ`
(`TauCeti.IsEhresmannConnection.exists_contDiffOn_graphDistribution`). Over a product `E × F → E`
itself, with `E` finite-dimensional, the Ehresmann connections on the first projection are exactly
the graph connections of `C^n` families (`TauCeti.isEhresmannConnection_fst_iff`).

Over `ℝ`, the horizontal lifts of the graph connection of `A` along `C¹` paths of `F` are the
solutions of the time-dependent equation `TauCeti.graphLiftField`, whose maximal solutions are
developed in `TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Graph`; that theory asks for
`A` locally Lipschitz, which holds when `A` is `C^1`, so for a `C^1` connection on a `C^2`
submersion. In a fibred chart, a curve in `P` with a velocity at a time has horizontal velocity
there exactly when its fibre coordinate solves that equation at that time along the base path read
in the chart (`PartialDiffeomorph.mem_iff_hasDerivAt_graphLiftField`).

## Main results

* `TauCeti.IsEhresmannConnection.exists_contDiffOn_graphDistribution`: in a `C^m` fibred chart
  with `n + 1 ≤ m`, a `C^n` Ehresmann connection is the graph connection of a family `C^n` on the
  target of the chart.
* `TauCeti.IsEhresmannConnection.exists_partialDiffeomorph_graphDistribution`: around every point
  of a `C^m` submersion with boundaryless models, `n + 1 ≤ m`, there is such a `C^m` chart.
* `PartialDiffeomorph.mem_iff_hasDerivAt_graphLiftField`: in such a chart, the velocity of a curve
  at a time at which it has one is horizontal exactly when the fibre coordinate solves the
  horizontal-lift equation at that time.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §9.3 (the local form `dy = A (x, y) dx` of a connection on a fibred manifold).
-/

public section

open Set Filter Function Module
open scoped Topology Manifold ContDiff

namespace TauCeti

section Chart

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I 1 P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace 𝕜 K] [CompleteSpace K]
  {m n : ℕ∞ω} {f : P → B} {D : Π x : P, Submodule 𝕜 (TangentSpace I x)}

omit [CompleteSpace 𝕜] [CompleteSpace K] in
/-- In a fibred chart `(Φ, ψ)` of the base map `f` of an Ehresmann connection `D`, the pullback of
`D` through `Φ⁻¹` meets the vertical subspace `0 × K` only in `0`: the differential of `Φ⁻¹`
carries a vertical vector to a vector killed by the differential of `f`. -/
private theorem disjoint_comap_mfderiv_symm_ker_fst (hD : IsEhresmannConnection I J n f D)
    (Φ : PartialDiffeomorph I 𝓘(𝕜, F × K) P (F × K) m) (hm : m ≠ 0)
    (ψ : PartialEquiv B F) (hf : MapsTo f Φ.source ψ.source)
    (hψf : ∀ y ∈ Φ.source, ψ (f y) = (Φ y).1) {p : F × K} (hp : p ∈ Φ.target) :
    Disjoint ((D (Φ.symm p)).comap (mfderiv 𝓘(𝕜, F × K) I Φ.symm p).toLinearMap)
      (LinearMap.ker (LinearMap.fst 𝕜 F K)) := by
  -- Near `p`, `f ∘ Φ⁻¹` is the first projection followed by `ψ⁻¹`.
  have hfΦp : f ∘ Φ.symm =ᶠ[𝓝 p] ψ.symm ∘ Prod.fst :=
    eventually_of_mem (Φ.open_target.mem_nhds hp) fun z hz ↦ by
      have hz' : Φ.symm z ∈ Φ.source := Φ.map_target hz
      have hΦz : Φ (Φ.symm z) = z := Φ.right_inv hz
      calc f (Φ.symm z) = ψ.symm (ψ (f (Φ.symm z))) := (ψ.left_inv (hf hz')).symm
        _ = ψ.symm z.1 := by rw [hψf _ hz', hΦz]
  -- So the differential of `f ∘ Φ⁻¹` at `p` factors through the first projection.
  have hfst := mfderiv_comp_fst (I := 𝓘(𝕜, F)) (J := 𝓘(𝕜, K)) (I'' := J) ψ.symm p
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hfst
  have hd := hfΦp.mfderiv_eq (I := 𝓘(𝕜, F × K)) (I' := J)
  rw [mfderiv_comp p (hD.mdifferentiable (Φ.symm p)) (Φ.symm.mdifferentiableAt hm hp),
    hfst] at hd
  refine Submodule.disjoint_def.2 fun w hwD hwK ↦ ?_
  have hw : mfderiv I J f (Φ.symm p) (mfderiv 𝓘(𝕜, F × K) I Φ.symm p w) = 0 := by
    have hw0 : ContinuousLinearMap.fst 𝕜 F K w = 0 := LinearMap.mem_ker.1 hwK
    have hψ0 : mfderiv 𝓘(𝕜, F) J ψ.symm p.1 (ContinuousLinearMap.fst 𝕜 F K w) = 0 := by
      rw [hw0]
      exact map_zero _
    -- `EventuallyEq.mfderiv_eq` inserts `tangentSpaceCast` between the tangent spaces at the
    -- equal points `f (Φ⁻¹ p)` and `ψ⁻¹ p.1`; its underlying function is the identity.
    exact (congrArg (· w) hd).trans hψ0
  have h0 : mfderiv 𝓘(𝕜, F × K) I Φ.symm p w = 0 :=
    Submodule.disjoint_def.1 (hD.isCompl_ker _).disjoint _ hwD hw
  rw [← Φ.mfderiv_apply_mfderiv_symm_apply hm hp w, h0]
  exact map_zero _

/-- **An Ehresmann connection in a fibred chart is a graph connection.** Let `D` be a `C^n`
Ehresmann connection on `f : P → B`. Let `Φ` be a `C^m` partial diffeomorphism of `P` onto an open
subset of `F × K`, with `n + 1 ≤ m`, where `F` is the model space of `B`, and `ψ` a partial
equivalence of `B` with `F`, in which `f` reads as the first projection: `f` maps the source of
`Φ` into the source of `ψ`, and `ψ (f y) = (Φ y).1` there. Then there is a family
`A : F × K → (F →L[𝕜] K)`, `C^n` on the target of `Φ`, such that at every point `y` of the source
of `Φ` the horizontal space `D y` is the preimage under the differential of `Φ` of the graph of
`A (Φ y)`: in these coordinates the connection is `dv = A (u, v) du`. No finite-dimensionality
assumption is needed: `F` is isomorphic to the horizontal spaces of `D`, which are
finite-dimensional. -/
theorem IsEhresmannConnection.exists_contDiffOn_graphDistribution
    (hD : IsEhresmannConnection I J n f D) (Φ : PartialDiffeomorph I 𝓘(𝕜, F × K) P (F × K) m)
    (hnm : n + 1 ≤ m) (ψ : PartialEquiv B F) (hf : MapsTo f Φ.source ψ.source)
    (hψf : ∀ y ∈ Φ.source, ψ (f y) = (Φ y).1) :
    ∃ A : F × K → F →L[𝕜] K, ContDiffOn 𝕜 n A Φ.target ∧ ∀ y ∈ Φ.source,
      D y = (graphDistribution A (Φ y)).comap (mfderiv I 𝓘(𝕜, F × K) Φ y).toLinearMap := by
  -- `F` is the tangent space of `B` at `f y` for any point `y` of `P`, isomorphic to `D y`.
  have := hD.finiteDimensional (Φ.symm 0)
  have : FiniteDimensional 𝕜 F := (hD.horizontalLift (Φ.symm 0)).symm.finiteDimensional
  have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  have hm : m ≠ 0 := ne_bot_of_le_ne_bot (by simp) hnm
  -- Read in the coordinates of `Φ`, the connection is `D' p = (dΦ⁻¹)⁻¹ (D (Φ⁻¹ p))`. It has `C^n`
  -- local frames, as `Φ⁻¹` is a `C^m` local diffeomorphism, and is transverse to `0 × K`.
  let D' : Π p : F × K, Submodule 𝕜 (TangentSpace 𝓘(𝕜, F × K) p) := fun p ↦
    (D (Φ.symm p)).comap (mfderiv 𝓘(𝕜, F × K) I Φ.symm p).toLinearMap
  obtain ⟨A, hA, hDA⟩ := exists_contDiffOn_eq_graphDistribution (V := Φ.target) (D := D')
    (fun p hp ↦ hD.isContMDiffDistribution.exists_isDistributionFrameOn_of_eventually_eq_comap
      (PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(𝕜, F × K) I m Φ.symm hp) hnm
      (.of_forall fun _ ↦ rfl))
    (fun p hp ↦ disjoint_comap_mfderiv_symm_ker_fst hD Φ hm ψ hf hψf hp)
  refine ⟨A, hA, fun y hy ↦ IsLocalDiffeomorphAt.eq_comap_mfderiv_of_map_mfderiv_eq
    (PartialDiffeomorph.isLocalDiffeomorphAt I 𝓘(𝕜, F × K) m Φ hy) hm ?_⟩
  rw [Φ.map_mfderiv_eq_comap_mfderivWithin_symm hm D hy,
    Φ.symm.mfderivWithin_source (Φ.map_source hy)]
  exact hDA _ (Φ.map_source hy)

/-- **Every point of a submersion lies in a fibred chart of a connection.** Let `D` be a `C^n`
Ehresmann connection on a `C^m` submersion `f : P → B` at `x`, with `n + 1 ≤ m`, complement `K` and
boundaryless models. Then there are `C^m` partial diffeomorphisms `Φ` of `P` onto an open subset of
`F × K` and `ψ` of `B` onto an open subset of the model space `F` of `B`, with `x` in the source of
`Φ`, in which `f` reads as the first projection, and a family `A : F × K → (F →L[𝕜] K)`, `C^n` on
the target of `Φ`, such that at every point `y` of the source of `Φ` the horizontal space `D y` is
the preimage under the differential of `Φ` of the graph of `A (Φ y)`. -/
theorem IsEhresmannConnection.exists_partialDiffeomorph_graphDistribution [I.Boundaryless]
    [J.Boundaryless] (hD : IsEhresmannConnection I J n f D) {x : P}
    (hf : Manifold.IsSubmersionAtOfComplement K I J m f x) (hnm : n + 1 ≤ m) :
    ∃ (Φ : PartialDiffeomorph I 𝓘(𝕜, F × K) P (F × K) m)
      (ψ : PartialDiffeomorph J 𝓘(𝕜, F) B F m) (A : F × K → F →L[𝕜] K),
      x ∈ Φ.source ∧ MapsTo f Φ.source ψ.source ∧ (∀ y ∈ Φ.source, ψ (f y) = (Φ y).1) ∧
      ContDiffOn 𝕜 n A Φ.target ∧ ∀ y ∈ Φ.source,
        D y = (graphDistribution A (Φ y)).comap (mfderiv I 𝓘(𝕜, F × K) Φ y).toLinearMap := by
  obtain ⟨Φ, ψ, hx, hmaps, hψf⟩ := hf.exists_partialDiffeomorph_fst
  obtain ⟨A, hA, hDA⟩ := hD.exists_contDiffOn_graphDistribution Φ hnm ψ.toPartialEquiv hmaps hψf
  exact ⟨Φ, ψ, A, hx, hmaps, hψf, hA, hDA⟩

end Chart

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  {B : Type*} {f : P → B} {D : Π x : P, Submodule ℝ (TangentSpace I x)}

/-- **Horizontal curves in a fibred chart.** Let `Φ` be a partial diffeomorphism of `P` onto an
open subset of `F × K`, and `ψ : B → F` a map in which `f : P → B` reads as the first projection
on the source of `Φ`, `ψ (f y) = (Φ y).1`. Let `c` be a curve in `P` with velocity `w` at a time
`t` at which `c t` lies in the source of `Φ`, where `D (c t)` is the preimage under the
differential of `Φ` of the graph of `A (Φ (c t))`. Then the velocity `w` of `c` at `t` is
horizontal exactly when the fibre coordinate `s ↦ (Φ (c s)).2` of `c` solves at `t` the
horizontal-lift equation `TauCeti.graphLiftField` of `A` along the base path `s ↦ ψ (f (c s))`.
The velocity hypothesis is needed: the fibre coordinate may solve the equation at a time at which
`c` has no velocity. -/
theorem _root_.PartialDiffeomorph.mem_iff_hasDerivAt_graphLiftField {n : ℕ∞ω}
    (Φ : PartialDiffeomorph I 𝓘(ℝ, F × K) P (F × K) n) (hn : n ≠ 0) {ψ : B → F}
    (hψf : ∀ y ∈ Φ.source, ψ (f y) = (Φ y).1) {A : F × K → F →L[ℝ] K} {c : ℝ → P} {t : ℝ}
    (ht : c t ∈ Φ.source)
    (hDA : D (c t) =
      (graphDistribution A (Φ (c t))).comap (mfderiv I 𝓘(ℝ, F × K) Φ (c t)).toLinearMap)
    {w : TangentSpace I (c t)} (hc : HasMFDerivAt 𝓘(ℝ, ℝ) I c t ((1 : ℝ →L[ℝ] ℝ).smulRight w)) :
    w ∈ D (c t) ↔ HasDerivAt (fun s ↦ (Φ (c s)).2)
      (graphLiftField A (fun s ↦ ψ (f (c s))) (t, (Φ (c t)).2)) t := by
  -- The velocity of `c` read in `Φ`, and its two components.
  have hz : HasDerivAt (fun s ↦ Φ (c s)) (mfderiv I 𝓘(ℝ, F × K) Φ (c t) w) t :=
    TauCeti.Manifold.hasDerivAt_comp_curve (Φ.mdifferentiableAt hn ht) hc
  have hfst : HasDerivAt (fun s ↦ (Φ (c s)).1) (mfderiv I 𝓘(ℝ, F × K) Φ (c t) w).1 t :=
    (hasFDerivAt_fst : HasFDerivAt (Prod.fst : F × K → F) _ _).comp_hasDerivAt t hz
  have hsnd : HasDerivAt (fun s ↦ (Φ (c s)).2) (mfderiv I 𝓘(ℝ, F × K) Φ (c t) w).2 t :=
    (hasFDerivAt_snd : HasFDerivAt (Prod.snd : F × K → K) _ _).comp_hasDerivAt t hz
  -- Near `t` the base path read in `ψ` is the first coordinate of `c` read in `Φ`.
  have hbase : (fun s ↦ ψ (f (c s))) =ᶠ[𝓝 t] fun s ↦ (Φ (c s)).1 :=
    eventually_of_mem (hc.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds ht))
      fun s hs ↦ hψf _ hs
  have hA : graphLiftField A (fun s ↦ ψ (f (c s))) (t, (Φ (c t)).2) =
      A (Φ (c t)) (mfderiv I 𝓘(ℝ, F × K) Φ (c t) w).1 := by
    rw [graphLiftField_apply, (hfst.congr_of_eventuallyEq hbase).deriv, hψf _ ht]
  rw [hA, hDA]
  exact ⟨fun h ↦ (mem_graphDistribution.1 h) ▸ hsnd,
    fun h ↦ mem_graphDistribution.2 (hsnd.unique h)⟩

end Curve

end TauCeti
