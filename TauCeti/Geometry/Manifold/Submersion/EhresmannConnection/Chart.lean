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
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.Submersion.FibredChart

/-!
# Ehresmann connections in fibred coordinates

Let `D` be a `C^n` Ehresmann connection on a map `f : P → B`. Read in coordinates in which `f`
is a projection, `D` is a graph connection: this file proves the local form `dv = A (u, v) du` of
a connection on a fibred manifold, with `C^n` coefficients `A`.

A *fibred chart* of `f` is a pair of partial diffeomorphisms `Φ` of `P` onto an open subset of
a product `F × K` and `ψ` of `B` onto an open subset of the model space `F` of `B`, in which `f`
reads as the first projection: `ψ (f y) = (Φ y).1` on the source of `Φ`. Every point of a `C^n`
submersion between manifolds with boundaryless models lies in the source of such a chart
(`Manifold.IsSubmersionAtOfComplement.exists_partialDiffeomorph_fst`).

In a fibred chart the differential of `Φ` carries the vertical spaces of `f` onto the vertical
subspace `0 × K`, so it carries the horizontal spaces of `D` onto subspaces of `F × K` meeting
`0 × K` only in `0`. A subspace of `F × K` of dimension `dim F` with this property is the graph of
a unique linear map `F → K`, and when these subspaces form a `C^n` distribution near a point the
linear maps are `C^n` there
(`TauCeti.IsContMDiffDistribution.exists_eventually_eq_graphDistribution`). Hence a family of such
subspaces with local frames around every point of a set `V` is on `V` the graph distribution of a
family `A`, `C^n` on `V` (`TauCeti.exists_contDiffOn_eq_graphDistribution`). Pulling the
connection back through `Φ⁻¹` gives such a family on the target of `Φ`, since pulling back along a
`C^(n+1)` local diffeomorphism preserves `C^n` local frames
(`TauCeti.IsContMDiffDistribution.exists_isDistributionFrameOn_of_eventually_eq_comap`). So in a
`C^(n+1)` fibred chart the connection is the graph connection of a family `A`, `C^n` on the target
of `Φ` (`TauCeti.IsEhresmannConnection.exists_contDiffOn_graphDistribution`). Over a product
`E × F → E` itself this says that the Ehresmann connections on the first projection are exactly the
graph connections of `C^n` families (`TauCeti.isEhresmannConnection_fst_iff`).

Over `ℝ`, the horizontal lifts of the graph connection of `A` along paths of `F` are the solutions
of the time-dependent equation `TauCeti.graphLiftField`, whose maximal solutions are developed in
`TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Graph`; that theory asks for `A` locally
Lipschitz, which holds when `A` is `C^1`, so for a `C^1` connection on a `C^2` submersion. In a
fibred chart, a curve in `P` has horizontal velocity at a time exactly when its fibre coordinate
solves that equation at that time along the base path read in the chart
(`TauCeti.mem_iff_hasDerivAt_graphLiftField`).

## Main results

* `TauCeti.exists_contDiffOn_eq_graphDistribution`: a family of subspaces of `E × F` with `C^n`
  local frames of `dim E` vectors around the points of a set `V`, transverse to `0 × F` on `V`, is
  on `V` the graph distribution of a family `C^n` on `V`.
* `TauCeti.isEhresmannConnection_fst_iff`: the `C^n` Ehresmann connections on the first projection
  `E × F → E` are the graph distributions of the `C^n` families `E × F → (E →L[𝕜] F)`.
* `TauCeti.IsEhresmannConnection.exists_contDiffOn_graphDistribution`: in a `C^(n+1)` fibred chart,
  a `C^n` Ehresmann connection is the graph connection of a family `C^n` on the target of the chart.
* `TauCeti.IsEhresmannConnection.exists_partialDiffeomorph_graphDistribution`: around every point
  of a `C^(n+1)` submersion with boundaryless models there is such a chart.
* `TauCeti.mem_iff_hasDerivAt_graphLiftField`: in such a chart, horizontal velocities of curves
  are the solutions of the horizontal-lift equation.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §9.3 (the local form `dy = A (x, y) dx` of a connection on a fibred manifold).
-/

public section

open Set Filter Function Module
open scoped Topology Manifold ContDiff

namespace TauCeti

section Coordinates

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Transverse distributions with local frames are graph distributions.** Let `D` be a family of
subspaces of `E × F` which, around every point of a set `V`, has a `C^n` local frame of
`finrank 𝕜 E` vector fields, and which at every point of `V` meets the vertical subspace `0 × F`,
the kernel of the first projection, only in `0`. Then on `V` it is the graph distribution of a
family `A : E × F → (E →L[𝕜] F)` that is `C^n` on `V`. -/
theorem exists_contDiffOn_eq_graphDistribution {n : ℕ∞ω} {D : E × F → Submodule 𝕜 (E × F)}
    {V : Set (E × F)}
    (hD : ∀ p ∈ V, ∃ U ∈ 𝓝 p, ∃ X : Fin (finrank 𝕜 E) → Π q : E × F,
      TangentSpace 𝓘(𝕜, E × F) q, IsDistributionFrameOn 𝓘(𝕜, E × F) n D X U)
    (hDV : ∀ p ∈ V, Disjoint (D p) (LinearMap.ker (LinearMap.fst 𝕜 E F))) :
    ∃ A : E × F → E →L[𝕜] F, ContDiffOn 𝕜 n A V ∧ ∀ p ∈ V, D p = graphDistribution A p := by
  classical
  -- `A q` is the linear map whose graph is `D q`, when there is one; it is unique.
  let A : E × F → E →L[𝕜] F := fun q ↦
    if h : ∃ g : E →L[𝕜] F, D q = (g : E →ₗ[𝕜] F).graph then h.choose else 0
  have hA {q : E × F} {g : E →L[𝕜] F} (hg : D q = (g : E →ₗ[𝕜] F).graph) : A q = g := by
    have h : ∃ g : E →L[𝕜] F, D q = (g : E →ₗ[𝕜] F).graph := ⟨g, hg⟩
    have hc : (h.choose : E →ₗ[𝕜] F).graph = (g : E →ₗ[𝕜] F).graph := h.choose_spec.symm.trans hg
    simp only [A, h, ↓reduceDIte]
    ext v
    have hmem : (v, h.choose v) ∈ (g : E →ₗ[𝕜] F).graph :=
      hc ▸ (LinearMap.mem_graph_iff _ _).2 rfl
    simpa using hmem
  -- Near each point of `V`, `D` is the graph distribution of a family `C^n` there, which agrees
  -- with `A` by uniqueness.
  have hloc (p : E × F) (hp : p ∈ V) :
      ContDiffAt 𝕜 n A p ∧ D p = graphDistribution A p := by
    obtain ⟨U, hU, X, hX⟩ := hD p hp
    obtain ⟨g, hg⟩ := (hX.mono interior_subset).exists_eventually_eq_graphDistribution
      isOpen_interior (mem_interior_iff_mem_nhds.2 hU) (hDV p hp)
    have hAg : A =ᶠ[𝓝 p] g := hg.mono fun q hq ↦ hA (hq.2.trans (graphDistribution_def g q))
    refine ⟨hg.self_of_nhds.1.congr_of_eventuallyEq hAg, ?_⟩
    rw [hg.self_of_nhds.2, graphDistribution_def, graphDistribution_def, hAg.self_of_nhds]
  exact ⟨A, fun p hp ↦ (hloc p hp).1.contDiffWithinAt, fun p hp ↦ (hloc p hp).2⟩

/-- **Ehresmann connections on a product are graph connections.** A distribution `D` on `E × F` is
a `C^n` Ehresmann connection on the first projection `E × F → E` exactly when it is the graph
distribution `p ↦ {(v, A p v) | v : E}` of a `C^n` family `A : E × F → (E →L[𝕜] F)`. -/
theorem isEhresmannConnection_fst_iff {n : ℕ∞ω} {D : E × F → Submodule 𝕜 (E × F)} :
    IsEhresmannConnection 𝓘(𝕜, E × F) 𝓘(𝕜, E) n Prod.fst D ↔
      ∃ A : E × F → E →L[𝕜] F, ContDiff 𝕜 n A ∧ D = graphDistribution A := by
  refine ⟨fun hD ↦ ?_, fun ⟨A, hA, hDA⟩ ↦ hDA ▸ isEhresmannConnection_graphDistribution hA⟩
  obtain ⟨A, hA, hDA⟩ := exists_contDiffOn_eq_graphDistribution (V := univ)
    (fun p _ ↦ by
      obtain ⟨U, hU, hpU, X, hX⟩ := isContMDiffDistribution_iff.1 hD.isContMDiffDistribution p
      exact ⟨U, hU.mem_nhds hpU, X, hX⟩)
    (fun p _ ↦ (ContinuousLinearMap.fst 𝕜 E F).mfderiv_eq ▸ (hD.isCompl_ker p).disjoint)
  exact ⟨A, contDiffOn_univ.1 hA, funext fun p ↦ hDA p (mem_univ p)⟩

end Coordinates

section Chart

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I 1 P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace 𝕜 K] [CompleteSpace K]
  {n : ℕ∞ω} {f : P → B} {D : Π x : P, Submodule 𝕜 (TangentSpace I x)}

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [CompleteSpace K] in
/-- In a fibred chart `(Φ, ψ)` of the base map `f` of an Ehresmann connection `D`, the pullback of
`D` through `Φ⁻¹` meets the vertical subspace `0 × K` only in `0`: the differential of `Φ⁻¹`
carries a vertical vector to a vector killed by the differential of `f`. -/
private theorem disjoint_comap_mfderiv_symm_ker_fst (hD : IsEhresmannConnection I J n f D)
    {m : ℕ∞ω} (Φ : PartialDiffeomorph I 𝓘(𝕜, F × K) P (F × K) m) (hm : m ≠ 0)
    (ψ : PartialEquiv B F) (hf : MapsTo f Φ.source ψ.source)
    (hψf : ∀ y ∈ Φ.source, ψ (f y) = (Φ y).1) {p : F × K} (hp : p ∈ Φ.target) :
    Disjoint ((D (Φ.symm p)).comap (mfderiv 𝓘(𝕜, F × K) I Φ.symm p).toLinearMap)
      (LinearMap.ker (LinearMap.fst 𝕜 F K)) := by
  -- Near `p`, `f ∘ Φ⁻¹` is the first projection followed by `ψ⁻¹`.
  have hfΦ {z : F × K} (hz : z ∈ Φ.target) : f (Φ.symm z) = ψ.symm z.1 := by
    have hz' : Φ.symm z ∈ Φ.source := Φ.map_target hz
    have hΦz : Φ (Φ.symm z) = z := Φ.right_inv hz
    calc f (Φ.symm z) = ψ.symm (ψ (f (Φ.symm z))) := (ψ.left_inv (hf hz')).symm
      _ = ψ.symm z.1 := by rw [hψf _ hz', hΦz]
  have hfΦp : f ∘ Φ.symm =ᶠ[𝓝 p] ψ.symm ∘ ContinuousLinearMap.fst 𝕜 F K :=
    eventually_of_mem (Φ.open_target.mem_nhds hp) fun z hz ↦ hfΦ hz
  -- Hence `ψ⁻¹`, which is `u ↦ f (Φ⁻¹ (u, p.2))` near `p.1`, is differentiable at `p.1`.
  have hψ : MDifferentiableAt 𝓘(𝕜, F) J ψ.symm (ContinuousLinearMap.fst 𝕜 F K p) := by
    have hcurve : MDifferentiableAt 𝓘(𝕜, F) 𝓘(𝕜, F × K) (fun u : F ↦ (u, p.2)) p.1 :=
      (differentiableAt_id.prodMk (differentiableAt_const p.2)).mdifferentiableAt
    have hline : ∀ᶠ u in 𝓝 p.1, (u, p.2) ∈ Φ.target :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (Φ.open_target.mem_nhds hp)
    refine (((hD.mdifferentiable _).comp p.1 ((Φ.symm.mdifferentiableAt hm hp).comp p.1
      hcurve)).congr_of_eventuallyEq ?_)
    filter_upwards [hline] with u hu
    exact (hfΦ hu).symm
  have hd := hfΦp.mfderiv_eq (I := 𝓘(𝕜, F × K)) (I' := J)
  rw [mfderiv_comp p (hD.mdifferentiable (Φ.symm p)) (Φ.symm.mdifferentiableAt hm hp),
    mfderiv_comp p hψ (ContinuousLinearMap.fst 𝕜 F K).mdifferentiableAt,
    (ContinuousLinearMap.fst 𝕜 F K).mfderiv_eq] at hd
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
Ehresmann connection on `f : P → B`. Let `Φ` be a `C^(n+1)` partial diffeomorphism of `P` onto an
open subset of `F × K`, where `F` is the model space of `B`, and `ψ` a partial equivalence of `B`
with `F`, in which `f` reads as the first projection: `f` maps the source of `Φ` into the source
of `ψ`, and `ψ (f y) = (Φ y).1` there. Then there is a family `A : F × K → (F →L[𝕜] K)`, `C^n` on
the target of `Φ`, such that at every point `y` of the source of `Φ` the horizontal space `D y` is
the preimage under the differential of `Φ` of the graph of `A (Φ y)`: in these coordinates the
connection is `dv = A (u, v) du`. -/
theorem IsEhresmannConnection.exists_contDiffOn_graphDistribution
    (hD : IsEhresmannConnection I J n f D) (Φ : PartialDiffeomorph I 𝓘(𝕜, F × K) P (F × K) (n + 1))
    (ψ : PartialEquiv B F) (hf : MapsTo f Φ.source ψ.source)
    (hψf : ∀ y ∈ Φ.source, ψ (f y) = (Φ y).1) :
    ∃ A : F × K → F →L[𝕜] K, ContDiffOn 𝕜 n A Φ.target ∧ ∀ y ∈ Φ.source,
      D y = (graphDistribution A (Φ y)).comap (mfderiv I 𝓘(𝕜, F × K) Φ y).toLinearMap := by
  have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  have hn : n + 1 ≠ 0 := by simp
  -- Read in the coordinates of `Φ`, the connection is `D' p = (dΦ⁻¹)⁻¹ (D (Φ⁻¹ p))`. It has `C^n`
  -- local frames, as `Φ⁻¹` is a `C^(n+1)` local diffeomorphism, and is transverse to `0 × K`.
  let D' : Π p : F × K, Submodule 𝕜 (TangentSpace 𝓘(𝕜, F × K) p) := fun p ↦
    (D (Φ.symm p)).comap (mfderiv 𝓘(𝕜, F × K) I Φ.symm p).toLinearMap
  obtain ⟨A, hA, hDA⟩ := exists_contDiffOn_eq_graphDistribution (V := Φ.target) (D := D')
    (fun p hp ↦ hD.isContMDiffDistribution.exists_isDistributionFrameOn_of_eventually_eq_comap
      (PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(𝕜, F × K) I (n + 1) Φ.symm hp) le_rfl
      (.of_forall fun _ ↦ rfl))
    (fun p hp ↦ disjoint_comap_mfderiv_symm_ker_fst hD Φ hn ψ hf hψf hp)
  refine ⟨A, hA, fun y hy ↦ ?_⟩
  have hΦy : Φ.symm (Φ y) = y := Φ.left_inv hy
  rw [← hDA _ (Φ.map_source hy)]
  ext v
  rw [Submodule.mem_comap, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe, Φ.mfderiv_symm_apply_mfderiv_apply hn hy v, hΦy]

/-- **Every point of a submersion lies in a fibred chart of a connection.** Let `D` be a `C^n`
Ehresmann connection on a `C^(n+1)` submersion `f : P → B` at `x`, with complement `K` and
boundaryless models. Then there are `C^(n+1)` partial diffeomorphisms `Φ` of `P` onto an open
subset of `F × K` and `ψ` of `B` onto an open subset of the model space `F` of `B`, with `x` in
the source of `Φ`, in which `f` reads as the first projection, and a family
`A : F × K → (F →L[𝕜] K)`, `C^n` on the target of `Φ`, such that at every point `y` of the source
of `Φ` the horizontal space `D y` is the preimage under the differential of `Φ` of the graph of
`A (Φ y)`. -/
theorem IsEhresmannConnection.exists_partialDiffeomorph_graphDistribution [I.Boundaryless]
    [J.Boundaryless] (hD : IsEhresmannConnection I J n f D) {x : P}
    (hf : Manifold.IsSubmersionAtOfComplement K I J (n + 1) f x) :
    ∃ (Φ : PartialDiffeomorph I 𝓘(𝕜, F × K) P (F × K) (n + 1))
      (ψ : PartialDiffeomorph J 𝓘(𝕜, F) B F (n + 1)) (A : F × K → F →L[𝕜] K),
      x ∈ Φ.source ∧ MapsTo f Φ.source ψ.source ∧ (∀ y ∈ Φ.source, ψ (f y) = (Φ y).1) ∧
      ContDiffOn 𝕜 n A Φ.target ∧ ∀ y ∈ Φ.source,
        D y = (graphDistribution A (Φ y)).comap (mfderiv I 𝓘(𝕜, F × K) Φ y).toLinearMap := by
  obtain ⟨Φ, ψ, hx, hmaps, hψf⟩ := hf.exists_partialDiffeomorph_fst
  obtain ⟨A, hA, hDA⟩ := hD.exists_contDiffOn_graphDistribution Φ ψ.toPartialEquiv hmaps hψf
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
differential of `Φ` of the graph of `A (Φ (c t))`. Then the velocity of `c` at `t` is horizontal
exactly when the fibre coordinate `s ↦ (Φ (c s)).2` of `c` solves at `t` the horizontal-lift
equation `TauCeti.graphLiftField` of `A` along the base path `s ↦ ψ (f (c s))`. -/
theorem mem_iff_hasDerivAt_graphLiftField {n : ℕ∞ω}
    (Φ : PartialDiffeomorph I 𝓘(ℝ, F × K) P (F × K) n) (hn : n ≠ 0) {ψ : B → F}
    (hψf : ∀ y ∈ Φ.source, ψ (f y) = (Φ y).1) {A : F × K → F →L[ℝ] K} {c : ℝ → P} {t : ℝ}
    (ht : c t ∈ Φ.source)
    (hDA : D (c t) =
      (graphDistribution A (Φ (c t))).comap (mfderiv I 𝓘(ℝ, F × K) Φ (c t)).toLinearMap)
    {w : TangentSpace I (c t)} (hc : HasMFDerivAt 𝓘(ℝ, ℝ) I c t ((1 : ℝ →L[ℝ] ℝ).smulRight w)) :
    w ∈ D (c t) ↔ HasDerivAt (fun s ↦ (Φ (c s)).2)
      (graphLiftField A (fun s ↦ ψ (f (c s))) (t, (Φ (c t)).2)) t := by
  -- The velocity of `c` read in `Φ`, and its two components.
  have hz : HasDerivAt (fun s ↦ Φ (c s)) (mfderiv I 𝓘(ℝ, F × K) Φ (c t) w) t := by
    have hcomp := (Φ.mdifferentiableAt hn ht).hasMFDerivAt.comp t hc
    refine hasDerivAt_iff_hasFDerivAt.2 ((hasMFDerivAt_iff_hasFDerivAt.1 hcomp).congr_fderiv ?_)
    refine ContinuousLinearMap.ext_ring ?_
    -- Both sides are `dΦ (1 • w) = 1 • dΦ w`, read through the tangent spaces of `ℝ` and `F × K`.
    exact (congrArg (mfderiv I 𝓘(ℝ, F × K) Φ (c t)) (one_smul ℝ _)).trans (one_smul ℝ _).symm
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
