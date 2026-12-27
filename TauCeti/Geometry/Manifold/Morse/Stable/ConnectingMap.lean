/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Flow.Parametric
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.Morse.Stable.Diffeomorph
import TauCeti.Geometry.Manifold.TangentCone.Diffeomorph

/-!
# Connecting maps between Morse charts and the Morse–Smale condition

Let `X` be a pseudo-gradient adapted to a Morse function `f` on a compact boundaryless manifold,
and let `φ` and `ψ` be Morse charts at critical points `a` and `b` in which `X` is linear. Near `a`,
the unstable manifold `W^u(a)` is the disc of the points `φ⁻¹(c)` whose coordinates of positive
weight vanish, parametrized by their coordinates `c` of negative weight. Near `b`, the stable
manifold `W^s(b)` is the zero set of the coordinates of negative weight of `ψ`. Transversality of
`W^u(a)` and `W^s(b)` along the trajectories that run from the first disc to the second in time `t`
is therefore a condition on one map between vector spaces, the **connecting map**

`c ↦ (coordinates of negative weight in ψ of the flow of X for time t from φ⁻¹(c))`

(`TauCeti.MorseChart.connectingMap`): at its zeros `c` for which the flow ends near `b`, its
derivative must be surjective. For closed discs of radii `ρ` and `σ` this condition is
`TauCeti.MorseChart.IsTransverseConnectingMap`.

The definition uses only the charts and the flow of an arbitrary vector field. This file proves two
facts about it.

* **It is open.** The parameters `s` at which it holds for a jointly `C¹` family `v s` of vector
  fields form an open set (`TauCeti.MorseChart.isOpen_setOf_isTransverseConnectingMap`): the flow
  and its first derivatives depend continuously on the parameter, surjectivity is an open
  condition, and the closed discs are compact.
* **At all integer times it is the Morse–Smale condition.** `W^u(a)` and `W^s(b)` are transverse at
  all their common points if and only if the condition holds at every time `n : ℕ`, for discs
  small compared with the charts
  (`TauCeti.IsAdaptedPseudoGradient.forall_isTransverseConnectingMap_iff`). Indeed every orbit from
  `a` to `b` leaves the first disc and enters the second in some integer time, and transversality
  is preserved along orbits. The bound on the radii depends only on the charts, so it is the same
  for all fields that are linear in them.

Together they present the Morse–Smale condition, among fields which are linear in fixed charts at
the critical points, as countably many open conditions.

## Main definitions

* `TauCeti.MorseChart.connectingMap`: the connecting map of two Morse charts, a vector field and a
  time.
* `TauCeti.MorseChart.IsTransverseConnectingMap`: the derivative of the connecting map is
  surjective at its zeros in the closed disc of radius `ρ` whose trajectories end in the closed
  coordinate cube of radius `σ`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.mem_unstableSet_iff_of_norm_coord_lt`: near a critical point, the
  unstable manifold is the coordinate subspace of the negative weights.
* `TauCeti.IsAdaptedPseudoGradient.span_mtangentConeAt_stableSet_of_norm_coord_lt`,
  `TauCeti.IsAdaptedPseudoGradient.span_mtangentConeAt_unstableSet_toChart_symm_negativeExtend`: the
  tangent spaces of the two discs.
* `span_mtangentConeAt_flow_sup_eq_top_iff_surjective_fderiv_connectingMap` (in the namespace
  `TauCeti.IsAdaptedPseudoGradient`): at a zero of the connecting map, the unstable and stable
  manifolds are transverse exactly when its derivative is surjective.
* `TauCeti.MorseChart.isOpen_setOf_isTransverseConnectingMap`,
  `TauCeti.IsAdaptedPseudoGradient.forall_isTransverseConnectingMap_iff`: the two facts above.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Section 2.2 (the Smale condition).
* J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*, Springer, 1982, Chapter 3, §3,
  for transversality of compact pieces of invariant manifolds as an open condition on the field.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f f₀ f₁ : M → ℝ} {a b x : M}

namespace MorseChart

/-! ### The disc of the coordinates of negative weight -/

section Disc

variable (φ : MorseChart E f a)

/-- A point of the disc of radius `ρ` belongs to the chart, if the coordinate cube of radius `ρ`
does. -/
theorem negativeExtend_mem_target {ρ : ℝ}
    (hρ : ∀ z, ‖z‖ ≤ ρ → φ.coord.symm z ∈ φ.toChart.target) {c : {i // φ.weight i < 0} → ℝ}
    (hc : ‖c‖ ≤ ρ) : φ.negativeExtend c ∈ φ.toChart.target := by
  simpa using hρ (φ.coord (φ.negativeExtend c)) ((φ.norm_coord_negativeExtend c).trans_le hc)

/-- A point of the disc belongs to the chart, if its coordinates satisfy the smallness condition
under which the local stable and unstable sets are coordinate subspaces. -/
private theorem negativeExtend_mem_target_of_norm_lt_div {r : ℝ}
    (hrT : ∀ z, ‖z‖ < r → φ.coord.symm z ∈ φ.toChart.target) {c : {i // φ.weight i < 0} → ℝ}
    (hc : ‖c‖ < r / (4 * (Module.finrank ℝ E + 1))) : φ.negativeExtend c ∈ φ.toChart.target := by
  have hr : 0 < r := (div_pos_iff_of_pos_right (by positivity)).1 ((norm_nonneg c).trans_lt hc)
  have hle : r / (4 * (Module.finrank ℝ E + 1)) ≤ r := div_le_self hr.le <| by
    linarith [(Nat.cast_nonneg (Module.finrank ℝ E) : (0 : ℝ) ≤ _)]
  exact φ.negativeExtend_mem_target (fun z hz ↦ hrT z (hz.trans_lt (hc.trans_le hle))) le_rfl

/-- The parametrization of the disc of the coordinates of negative weight is smooth. -/
theorem contMDiffAt_toChart_symm_negativeExtend {c : {i // φ.weight i < 0} → ℝ}
    (hc : φ.negativeExtend c ∈ φ.toChart.target) :
    ContMDiffAt 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E) ∞
      (fun c ↦ φ.toChart.symm (φ.negativeExtend c)) c := by
  have := φ.finiteDimensional
  exact ((contMDiffOn_symm_of_mem_maximalAtlas φ.mem_maximalAtlas).contMDiffAt
    (φ.toChart.open_target.mem_nhds hc)).comp c
      φ.negativeExtend.toContinuousLinearMap.contMDiff.contMDiffAt

/-- Read in the chart, the derivative of the parametrization of the disc is `negativeExtend`. -/
theorem mfderiv_toChart_mfderiv_toChart_symm_negativeExtend {c : {i // φ.weight i < 0} → ℝ}
    (hc : φ.negativeExtend c ∈ φ.toChart.target) (d : {i // φ.weight i < 0} → ℝ) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.toChart.symm (φ.negativeExtend c))
      (mfderiv 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E)
        (fun c ↦ φ.toChart.symm (φ.negativeExtend c)) c d) = φ.negativeExtend d := by
  have := φ.finiteDimensional
  let A : E →L[ℝ] E :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.toChart.symm (φ.negativeExtend c))
  let B : ({i // φ.weight i < 0} → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E)
    (fun c ↦ φ.toChart.symm (φ.negativeExtend c)) c
  have hcomp : HasMFDerivAt 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E) φ.negativeExtend c
      (A.comp B) := by
    refine ((φ.mdifferentiableAt_toChart (φ.toChart.map_target hc)).hasMFDerivAt.comp c
      ((φ.contMDiffAt_toChart_symm_negativeExtend hc).mdifferentiableAt
        (by simp)).hasMFDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [φ.negativeExtend.continuous_of_finiteDimensional.continuousAt.eventually_mem
      (φ.toChart.open_target.mem_nhds hc)] with d hd
    exact (φ.toChart.right_inv hd).symm
  have hcomp' : HasFDerivAt φ.negativeExtend (A.comp B) c := hasMFDerivAt_iff_hasFDerivAt.1 hcomp
  exact congrArg (fun L : ({i // φ.weight i < 0} → ℝ) →L[ℝ] E ↦ L d)
    (hcomp'.unique φ.negativeExtend.toContinuousLinearMap.hasFDerivAt)

end Disc

/-! ### The connecting map -/

/-- The **connecting map** of two Morse charts `φ` and `ψ` for the vector field `Y` and the time
`t`. It sends `c` to the coordinates of negative weight in `ψ` of the point reached at time `t` by
the flow of `Y` from the point whose coordinates in `φ` are `c` in the directions of negative weight
and `0` in the others. -/
noncomputable def connectingMap (φ : MorseChart E f₀ a) (ψ : MorseChart E f₁ b)
    (Y : (x : M) → TangentSpace 𝓘(ℝ, E) x) (t : ℝ) (c : {i // φ.weight i < 0} → ℝ) :
    {i // ψ.weight i < 0} → ℝ :=
  ψ.negativeCoord (ψ.toChart (flowOf Y t (φ.toChart.symm (φ.negativeExtend c))))

/-- The value of the connecting map. -/
theorem connectingMap_apply (φ : MorseChart E f₀ a) (ψ : MorseChart E f₁ b)
    (Y : (x : M) → TangentSpace 𝓘(ℝ, E) x) (t : ℝ) (c : {i // φ.weight i < 0} → ℝ) :
    φ.connectingMap ψ Y t c =
      ψ.negativeCoord (ψ.toChart (flowOf Y t (φ.toChart.symm (φ.negativeExtend c)))) :=
  (rfl)

/-- The **transversality condition on the connecting map** at time `t`, for the closed disc of
radius `ρ` in `φ` and the closed coordinate cube of radius `σ` in `ψ`: the derivative of the
connecting map is surjective at each of its zeros in the disc whose trajectory is in the cube at
time `t`. -/
def IsTransverseConnectingMap (φ : MorseChart E f₀ a) (ψ : MorseChart E f₁ b)
    (Y : (x : M) → TangentSpace 𝓘(ℝ, E) x) (t ρ σ : ℝ) : Prop :=
  ∀ c, ‖c‖ ≤ ρ → flowOf Y t (φ.toChart.symm (φ.negativeExtend c)) ∈ ψ.toChart.source →
    ‖ψ.coord (ψ.toChart (flowOf Y t (φ.toChart.symm (φ.negativeExtend c))))‖ ≤ σ →
    φ.connectingMap ψ Y t c = 0 → Surjective (fderiv ℝ (φ.connectingMap ψ Y t) c)

/-- The transversality condition on the connecting map, unfolded. -/
theorem isTransverseConnectingMap_iff (φ : MorseChart E f₀ a) (ψ : MorseChart E f₁ b)
    (Y : (x : M) → TangentSpace 𝓘(ℝ, E) x) (t ρ σ : ℝ) :
    φ.IsTransverseConnectingMap ψ Y t ρ σ ↔
      ∀ c, ‖c‖ ≤ ρ → flowOf Y t (φ.toChart.symm (φ.negativeExtend c)) ∈ ψ.toChart.source →
        ‖ψ.coord (ψ.toChart (flowOf Y t (φ.toChart.symm (φ.negativeExtend c))))‖ ≤ σ →
        φ.connectingMap ψ Y t c = 0 → Surjective (fderiv ℝ (φ.connectingMap ψ Y t) c) :=
  Iff.rfl

/-- The transversality condition on the connecting map passes to smaller discs and cubes. -/
theorem IsTransverseConnectingMap.mono {φ : MorseChart E f₀ a} {ψ : MorseChart E f₁ b}
    {Y : (x : M) → TangentSpace 𝓘(ℝ, E) x} {t ρ ρ' σ σ' : ℝ}
    (h : φ.IsTransverseConnectingMap ψ Y t ρ σ) (hρ : ρ' ≤ ρ) (hσ : σ' ≤ σ) :
    φ.IsTransverseConnectingMap ψ Y t ρ' σ' :=
  fun c hc hq hqσ ↦ h c (hc.trans hρ) hq (hqσ.trans hσ)

section Open

variable [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  (φ : MorseChart E f₀ a) (ψ : MorseChart E f₁ b)
  {v : P → (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- For a jointly `C¹` family of vector fields, the point reached at time `t` from the disc is `C¹`
in the parameter and in the point of the disc. -/
private theorem contMDiffAt_flowOf_toChart_symm_negativeExtend [CompleteSpace E]
    (hv : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent 1
      (fun z : P × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle 𝓘(ℝ, E) M))) (t : ℝ) (s₀ : P)
    {c : {i // φ.weight i < 0} → ℝ} (hc : φ.negativeExtend c ∈ φ.toChart.target) :
    ContMDiffAt 𝓘(ℝ, P × ({i // φ.weight i < 0} → ℝ)) 𝓘(ℝ, E) 1
      (fun z : P × ({i // φ.weight i < 0} → ℝ) ↦
        flowOf (v z.1) t (φ.toChart.symm (φ.negativeExtend z.2))) (s₀, c) := by
  have : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  have hdom : (t, φ.toChart.symm (φ.negativeExtend c)) ∈ flowDomain (v s₀) :=
    (isCompleteVectorField_of_compactSpace (hv.apply_param s₀)).mem_flowDomain _ _
  exact (contMDiffAt_flowOf_param (n := 1) le_rfl hv hdom).comp (s₀, c)
    (contMDiffAt_fst.prodMk (contMDiffAt_const.prodMk
      (((φ.contMDiffAt_toChart_symm_negativeExtend hc).of_le (by simp)).comp (s₀, c)
        contMDiffAt_snd)))

/-- **Transversality of the connecting map is an open condition on the vector field.** For a jointly
`C¹` family `v` of vector fields on a compact manifold, the parameters `s` for which the connecting
map of `v s` at time `t` satisfies the transversality condition form an open set. -/
theorem isOpen_setOf_isTransverseConnectingMap
    (hv : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent 1
      (fun z : P × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle 𝓘(ℝ, E) M))) (t : ℝ) {ρ σ : ℝ}
    (hρ : ∀ z, ‖z‖ ≤ ρ → φ.coord.symm z ∈ φ.toChart.target)
    (hσ : ∀ z, ‖z‖ ≤ σ → ψ.coord.symm z ∈ ψ.toChart.target) :
    IsOpen {s | φ.IsTransverseConnectingMap ψ (v s) t ρ σ} := by
  have := φ.finiteDimensional
  have hB := (ψ.isCompact_setOf_norm_coord_le hσ).isClosed
  refine isOpen_iff_mem_nhds.2 fun s₀ hs₀ ↦ ?_
  -- The disc is compact, so it is enough to argue near each of its points `c`.
  suffices key : ∀ᶠ s in 𝓝 s₀, ∀ c ∈ Metric.closedBall (0 : {i // φ.weight i < 0} → ℝ) ρ,
      flowOf (v s) t (φ.toChart.symm (φ.negativeExtend c)) ∈
        {y | y ∈ ψ.toChart.source ∧ ‖ψ.coord (ψ.toChart y)‖ ≤ σ} →
      φ.connectingMap ψ (v s) t c = 0 → Surjective (fderiv ℝ (φ.connectingMap ψ (v s) t) c) by
    filter_upwards [key] with s hs c hc hq hqσ using hs c (by simpa using hc) ⟨hq, hqσ⟩
  refine (isCompact_closedBall _ ρ).eventually_forall_of_forall_eventually fun c hc ↦ ?_
  have hc : ‖c‖ ≤ ρ := by simpa using hc
  have hflow := φ.contMDiffAt_flowOf_toChart_symm_negativeExtend hv t s₀
    (φ.negativeExtend_mem_target hρ hc)
  -- If the trajectory of `c` ends outside the closed cube, so do the nearby ones.
  by_cases hcB : flowOf (v s₀) t (φ.toChart.symm (φ.negativeExtend c)) ∈
      {y | y ∈ ψ.toChart.source ∧ ‖ψ.coord (ψ.toChart y)‖ ≤ σ}
  swap
  · filter_upwards [hflow.continuousAt.eventually_mem (hB.isOpen_compl.mem_nhds hcB)]
      with z hz h using absurd h hz
  have hF : ContDiffAt ℝ 1 (uncurry fun s ↦ φ.connectingMap ψ (v s) t) (s₀, c) := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (ψ.negativeCoord.toContinuousLinearMap.contMDiff.contMDiffAt).comp (s₀, c)
      ((contMDiffAt_of_mem_maximalAtlas ψ.mem_maximalAtlas_one hcB.1).comp (s₀, c) hflow)
  -- If `c` is not a zero, neither are the nearby points.
  by_cases h0 : φ.connectingMap ψ (v s₀) t c = 0
  swap
  · filter_upwards [hF.continuousAt.eventually_ne h0] with z hz _ h using absurd h hz
  -- At a zero, the derivative is surjective, and it depends continuously on `(s, c)`.
  have hd : ContinuousAt (fun z : P × ({i // φ.weight i < 0} → ℝ) ↦
      fderiv ℝ (φ.connectingMap ψ (v z.1) t) z.2) (s₀, c) :=
    (ContDiffAt.fderiv (m := 0) (n := 1) (x₀ := (s₀, c))
      (f := fun z : P × ({i // φ.weight i < 0} → ℝ) ↦ φ.connectingMap ψ (v z.1) t)
      (g := Prod.snd) (ContDiffAt.comp (g := uncurry fun s ↦ φ.connectingMap ψ (v s) t)
        ((s₀, c), c) hF (contDiffAt_fst.fst.prodMk contDiffAt_snd))
      contDiffAt_snd (by simp)).continuousAt
  filter_upwards [hd.eventually_mem (isOpen_setOf_surjective.mem_nhds
    (hs₀ c hc hcB.1 hcB.2 h0))] with z hz _ _ using hz

end Open

end MorseChart

namespace IsAdaptedPseudoGradient

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-! ### The local stable and unstable discs and their tangent spaces -/

section LocalDiscs

variable (hX : IsAdaptedPseudoGradient f X) (φ : MorseChart E f x)
  (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
    fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
  {r : ℝ} (hrT : ∀ z, ‖z‖ < r → φ.coord.symm z ∈ φ.toChart.target)

include hφ hrT

/-- **The tangent spaces of the local stable manifold.** Let `X` be linear in the Morse chart `φ` at
`x`. At a point of `W^s(x)` with small coordinates, the tangent space of `W^s(x)` is the stable
subspace of `φ`, read through the derivative of the chart. -/
theorem span_mtangentConeAt_stableSet_of_norm_coord_lt {y : M} (hy : y ∈ φ.toChart.source)
    (hyr : ‖φ.coord (φ.toChart y)‖ < r / (4 * (Module.finrank ℝ E + 1)))
    (hys : y ∈ hX.flow.stableSet x) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet x) y) =
      φ.stableSubspace.comap (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y).toLinearMap := by
  set D := φ.toChart.source ∩
    φ.toChart ⁻¹' {v : E | ‖φ.coord v‖ < r / (4 * (Module.finrank ℝ E + 1))}
  have hD : IsOpen D := φ.toChart.continuousOn.isOpen_inter_preimage φ.toChart.open_source
    (isOpen_lt (continuous_norm.comp φ.continuous_coord) continuous_const)
  have hs : IsSliceChart (φ.toChart.restr D) (φ.stableSubspace : Set E)
      (hX.flow.stableSet x) := isSliceChart_iff.2 fun z hz ↦ by
    rw [φ.toChart.restr_source' D hD] at hz
    exact (hX.mem_stableSet_iff_of_norm_coord_lt φ hφ hrT hz.1 hz.2.2).trans
      φ.mem_stableSubspace.symm
  have h := hs.span_mtangentConeAt_eq_comap (n := ∞) (by simp)
    (restr_mem_maximalAtlas _ φ.mem_maximalAtlas hD) φ.stableSubspace.isClosed_of_finiteDimensional
    (by rw [φ.toChart.restr_source' D hD]; exact ⟨hy, hy, hyr⟩) hys
  rwa [OpenPartialHomeomorph.restr_apply] at h

variable (hf : IsMorse 𝓘(ℝ, E) f)

include hf

/-- **The local unstable set in a Morse chart, on an explicit cube.** Let `X` be linear in the
Morse chart `φ` at `x`. A point with small coordinates lies in the unstable set `W^u(x)` exactly
when its coordinates of positive weight vanish. -/
theorem mem_unstableSet_iff_of_norm_coord_lt {y : M} (hy : y ∈ φ.toChart.source)
    (hyr : ‖φ.coord (φ.toChart y)‖ < r / (4 * (Module.finrank ℝ E + 1))) :
    y ∈ hX.flow.unstableSet x ↔ ∀ i, ¬φ.weight i < 0 → φ.coord (φ.toChart y) i = 0 := by
  have hnd := hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    (mem_criticalPoints_iff_mfderiv_eq_zero.2 φ.mfderiv_self)
  rw [hX.unstableSet_eq_stableSet_neg hf, (hX.neg hf).mem_stableSet_iff_of_norm_coord_lt
    (φ.neg hnd) (φ.coord_mfderiv_neg hφ hnd) (r := r) (by simpa using hrT) (by simpa using hy)
    (by simpa using hyr), ← φ.mem_neg_stableSubspace_iff hnd, MorseBottChart.mem_stableSubspace,
    φ.neg_toChart]

variable {c : {i // φ.weight i < 0} → ℝ} (hc : ‖c‖ < r / (4 * (Module.finrank ℝ E + 1)))

include hc

/-- The points with small coordinates of negative weight and vanishing coordinates of positive
weight lie in the unstable set. -/
theorem toChart_symm_negativeExtend_mem_unstableSet :
    φ.toChart.symm (φ.negativeExtend c) ∈ hX.flow.unstableSet x := by
  have hcT := φ.negativeExtend_mem_target_of_norm_lt_div hrT hc
  refine (hX.mem_unstableSet_iff_of_norm_coord_lt φ hφ hrT hf (φ.toChart.map_target hcT) ?_).2
    fun i hi ↦ ?_
  · rwa [φ.toChart.right_inv hcT, φ.norm_coord_negativeExtend]
  · rw [φ.toChart.right_inv hcT, φ.coord_negativeExtend_of_not_weight_neg c hi]

/-- **The tangent spaces of the local unstable manifold.** Let `X` be linear in the Morse chart `φ`
at `x`. At a point of `W^u(x)` with small coordinates `c` of negative weight, the tangent space of
`W^u(x)` is the range of the derivative of the parametrization
`c ↦ φ.toChart.symm (φ.negativeExtend c)`. -/
theorem span_mtangentConeAt_unstableSet_toChart_symm_negativeExtend :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet x)
        (φ.toChart.symm (φ.negativeExtend c))) =
      LinearMap.range (mfderiv 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E)
        (fun c ↦ φ.toChart.symm (φ.negativeExtend c)) c).toLinearMap := by
  have hnd := hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    (mem_criticalPoints_iff_mfderiv_eq_zero.2 φ.mfderiv_self)
  have hcT := φ.negativeExtend_mem_target_of_norm_lt_div hrT hc
  have hyu := hX.toChart_symm_negativeExtend_mem_unstableSet φ hφ hrT hf hc
  have hlin := φ.mfderiv_toChart_mfderiv_toChart_symm_negativeExtend hcT
  set y := φ.toChart.symm (φ.negativeExtend c)
  have hy : y ∈ φ.toChart.source := φ.toChart.map_target hcT
  have hyr : ‖φ.coord (φ.toChart y)‖ < r / (4 * (Module.finrank ℝ E + 1)) := by
    rwa [φ.toChart.right_inv hcT, φ.norm_coord_negativeExtend]
  -- `W^u(x)` is the stable set of `-X`, which is linear in the negated chart.
  have hspan : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet x) y) =
      (φ.neg hnd).stableSubspace.comap (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y).toLinearMap := by
    rw [hX.unstableSet_eq_stableSet_neg hf] at hyu ⊢
    have h := (hX.neg hf).span_mtangentConeAt_stableSet_of_norm_coord_lt
      (φ.neg hnd) (φ.coord_mfderiv_neg hφ hnd) (r := r) (by simpa using hrT) (by simpa using hy)
      (by simpa using hyr) hyu
    rwa [φ.neg_toChart hnd] at h
  have hinj := (isInvertible_mfderiv_chart φ.mem_maximalAtlas_one hy).injective
  rw [hspan]
  ext w
  refine Iff.trans (φ.mem_neg_stableSubspace_iff hnd
    (v := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y w)) ⟨fun hw ↦ ?_, ?_⟩
  · exact ⟨φ.negativeCoord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y w),
      hinj ((hlin _).trans (φ.negativeExtend_negativeCoord hw))⟩
  · rintro ⟨d, rfl⟩ i hi
    exact (congrArg (fun v ↦ φ.coord v i) (hlin d)).trans
      (φ.coord_negativeExtend_of_not_weight_neg d hi)

end LocalDiscs

/-! ### Transversality read on the connecting map -/

section Connecting

variable (hX : IsAdaptedPseudoGradient f X)

variable (φ : MorseChart E f a) (ψ : MorseChart E f b)
  (hψ : ∀ y ∈ ψ.toChart.source, ψ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.toChart y (X y)) =
    fun i ↦ -(ψ.weight i * ψ.coord (ψ.toChart y) i))
  {r s : ℝ} (hsT : ∀ z, ‖z‖ < s → ψ.coord.symm z ∈ ψ.toChart.target)
  {c : {i // φ.weight i < 0} → ℝ} {t : ℝ}

include hψ hsT in
/-- The connecting map vanishes at `c` exactly when the trajectory of the point with coordinates
`c`, which is near `b` at time `t`, converges to `b`. -/
theorem connectingMap_eq_zero_iff_mem_stableSet
    (hq : hX.flow t (φ.toChart.symm (φ.negativeExtend c)) ∈ ψ.toChart.source)
    (hqs : ‖ψ.coord (ψ.toChart (hX.flow t (φ.toChart.symm (φ.negativeExtend c))))‖ <
      s / (4 * (Module.finrank ℝ E + 1))) :
    φ.connectingMap ψ X t c = 0 ↔
      hX.flow t (φ.toChart.symm (φ.negativeExtend c)) ∈ hX.flow.stableSet b := by
  rw [MorseChart.connectingMap_apply, hX.flowOf_eq_flow,
    ← ψ.mem_stableSubspace_iff_negativeCoord_eq_zero, ψ.mem_stableSubspace,
    hX.mem_stableSet_iff_of_norm_coord_lt ψ hψ hsT hq hqs]

/-- The derivative of the connecting map, by the chain rule. -/
private theorem hasFDerivAt_connectingMap (hcT : φ.negativeExtend c ∈ φ.toChart.target)
    (hq : hX.flow t (φ.toChart.symm (φ.negativeExtend c)) ∈ ψ.toChart.source)
    {A D : E →L[ℝ] E} {B : ({i // φ.weight i < 0} → ℝ) →L[ℝ] E}
    (hA : A = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.toChart
      (hX.flow t (φ.toChart.symm (φ.negativeExtend c))))
    (hD : D = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.flowDiffeomorph t)
      (φ.toChart.symm (φ.negativeExtend c)))
    (hB : B = mfderiv 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E)
      (fun c ↦ φ.toChart.symm (φ.negativeExtend c)) c) :
    HasFDerivAt (φ.connectingMap ψ X t)
      (ψ.negativeCoord.toContinuousLinearMap.comp (A.comp (D.comp B))) c := by
  set γ : ({i // φ.weight i < 0} → ℝ) → M := fun c ↦ φ.toChart.symm (φ.negativeExtend c)
  have hA' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.toChart (hX.flowDiffeomorph t (γ c)) A := by
    rw [flowDiffeomorph_apply, hA]
    exact (ψ.mdifferentiableAt_toChart hq).hasMFDerivAt
  have hD' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.flowDiffeomorph t) (γ c) D :=
    hD ▸ ((hX.flowDiffeomorph t).mdifferentiable (by simp) (γ c)).hasMFDerivAt
  have hB' : HasMFDerivAt 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E) γ c B :=
    hB ▸ ((φ.contMDiffAt_toChart_symm_negativeExtend hcT).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have h : HasFDerivAt (ψ.toChart ∘ hX.flowDiffeomorph t ∘ γ) (A.comp (D.comp B)) c :=
    hasMFDerivAt_iff_hasFDerivAt.1 (hA'.comp c (hD'.comp c hB'))
  refine (ψ.negativeCoord.toContinuousLinearMap.hasFDerivAt.comp c h).congr_of_eventuallyEq
    (.of_forall fun d ↦ ?_)
  simp [MorseChart.connectingMap_apply, hX.flow_apply, γ]

variable (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
    fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
  (hrT : ∀ z, ‖z‖ < r → φ.coord.symm z ∈ φ.toChart.target) (hf : IsMorse 𝓘(ℝ, E) f)

include hψ hsT hφ hrT hf

/-- **Transversality is surjectivity of the derivative of the connecting map.** Let `X` be linear
in the Morse charts `φ` at `a` and `ψ` at `b`. Let `c` be a small zero of the connecting map at time
`t` whose trajectory is near `b` at that time. At the point reached at time `t`, the tangent spaces
of `W^u(a)` and `W^s(b)` span the tangent space of `M` exactly when the derivative of the connecting
map at `c` is surjective. -/
theorem span_mtangentConeAt_flow_sup_eq_top_iff_surjective_fderiv_connectingMap
    (hc : ‖c‖ < r / (4 * (Module.finrank ℝ E + 1)))
    (hq : hX.flow t (φ.toChart.symm (φ.negativeExtend c)) ∈ ψ.toChart.source)
    (hqs : ‖ψ.coord (ψ.toChart (hX.flow t (φ.toChart.symm (φ.negativeExtend c))))‖ <
      s / (4 * (Module.finrank ℝ E + 1)))
    (h0 : φ.connectingMap ψ X t c = 0) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a)
        (hX.flow t (φ.toChart.symm (φ.negativeExtend c)))) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet b)
        (hX.flow t (φ.toChart.symm (φ.negativeExtend c)))) = ⊤ ↔
      Surjective (fderiv ℝ (φ.connectingMap ψ X t) c) := by
  let A : E →L[ℝ] E :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.toChart (hX.flow t (φ.toChart.symm (φ.negativeExtend c)))
  let D : E →L[ℝ] E :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.flowDiffeomorph t) (φ.toChart.symm (φ.negativeExtend c))
  let B : ({i // φ.weight i < 0} → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E)
    (fun c ↦ φ.toChart.symm (φ.negativeExtend c)) c
  -- `W^s(b)` has the tangent space `ker (negativeCoord ∘ dψ)`.
  have hs : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet b)
      (hX.flow t (φ.toChart.symm (φ.negativeExtend c)))) =
      LinearMap.ker (ψ.negativeCoord ∘ₗ A.toLinearMap) :=
    (hX.span_mtangentConeAt_stableSet_of_norm_coord_lt ψ hψ hsT hq hqs
      ((hX.connectingMap_eq_zero_iff_mem_stableSet φ ψ hψ hsT hq hqs).1 h0)).trans <| by
        ext w
        exact ψ.mem_stableSubspace_iff_negativeCoord_eq_zero
  -- `W^u(a)` has the image under the flow of the tangent space of the disc.
  have hu : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a)
      (hX.flow t (φ.toChart.symm (φ.negativeExtend c)))) =
      LinearMap.range (D.toLinearMap ∘ₗ B.toLinearMap) := by
    have h := (hX.flowDiffeomorph t).map_span_mtangentConeAt_preimage (by simp)
      (hX.flow.unstableSet a) (φ.toChart.symm (φ.negativeExtend c))
    rw [preimage_flowDiffeomorph_unstableSet, flowDiffeomorph_apply,
      hX.span_mtangentConeAt_unstableSet_toChart_symm_negativeExtend φ hφ hrT hf hc] at h
    exact h.symm.trans (LinearMap.range_comp _ _).symm
  rw [(hX.hasFDerivAt_connectingMap φ ψ (φ.negativeExtend_mem_target_of_norm_lt_div hrT hc) hq
    (A := A) (D := D) (B := B) rfl rfl rfl).fderiv]
  have hW : LinearMap.range (ψ.negativeCoord ∘ₗ A.toLinearMap) = ⊤ :=
    LinearMap.range_eq_top.2 (ψ.surjective_negativeCoord.comp
      (isInvertible_mfderiv_chart ψ.mem_maximalAtlas_one hq).surjective)
  refine (iff_of_eq (congrArg₂ (fun S T : Submodule ℝ E ↦ S ⊔ T = ⊤) hu hs)).trans ?_
  rw [← LinearMap.map_eq_top_iff hW, ← LinearMap.range_comp]
  exact LinearMap.range_eq_top

omit hψ hsT in
/-- Every orbit from `a` to `b` passes, in some integer time, from the disc of radius `ρ` in
`W^u(a)` to the coordinate cube of radius `σ` around `b`. -/
private theorem exists_natCast_flow_toChart_symm_negativeExtend_eq {ρ σ : ℝ} (hρ : 0 < ρ)
    (hρr : ρ ≤ r / (4 * (Module.finrank ℝ E + 1))) (hσ : 0 < σ) {y : M}
    (hyu : y ∈ hX.flow.unstableSet a) (hys : y ∈ hX.flow.stableSet b) :
    ∃ (n m : ℕ) (c : {i // φ.weight i < 0} → ℝ), ‖c‖ < ρ ∧
      hX.flow n (φ.toChart.symm (φ.negativeExtend c)) = hX.flow m y ∧
      hX.flow m y ∈ ψ.toChart.source ∧ ‖ψ.coord (ψ.toChart (hX.flow m y))‖ < σ := by
  obtain ⟨m, hmu, hms⟩ := (((((Flow.mem_unstableSet.1 hyu).comp
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).eventually
      (φ.eventually_mem_source_norm_coord_lt hρ)).and
    (((Flow.mem_stableSet.1 hys).comp tendsto_natCast_atTop_atTop).eventually
      (ψ.eventually_mem_source_norm_coord_lt hσ)))).exists
  simp only [comp_apply] at hmu hms
  -- The point `flow (-m) y` lies in the disc.
  have hext := φ.negativeExtend_negativeCoord <|
    (hX.mem_unstableSet_iff_of_norm_coord_lt φ hφ hrT hf hmu.1 (hmu.2.trans_le hρr)).1
      ((Flow.apply_mem_unstableSet_iff _ _).2 hyu)
  refine ⟨2 * m, m, φ.negativeCoord (φ.toChart (hX.flow (-(m : ℝ)) y)), ?_, ?_, hms⟩
  · rw [← φ.norm_coord_negativeExtend, hext]
    exact hmu.2
  · rw [hext, φ.toChart.left_inv hmu.1, ← Flow.map_add]
    congr 1
    push_cast
    ring

/-- **The Morse–Smale condition for a pair of critical points as countably many conditions on
connecting maps.** Let `X` be linear in the Morse charts `φ` at `a` and `ψ` at `b`, and let `ρ` and
`σ` be small compared with the charts. Then `W^u(a)` and `W^s(b)` are transverse at all their common
points if and only if the connecting map satisfies the transversality condition at every time
`n : ℕ`. -/
theorem forall_isTransverseConnectingMap_iff {ρ σ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < r / (4 * (Module.finrank ℝ E + 1)))
    (hσ : 0 < σ) (hσs : σ < s / (4 * (Module.finrank ℝ E + 1))) :
    (∀ n : ℕ, φ.IsTransverseConnectingMap ψ X n ρ σ) ↔
      ∀ y ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b,
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a) y) ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet b) y) = ⊤ := by
  constructor
  · rintro h y ⟨hyu, hys⟩
    obtain ⟨n, m, c, hc, hcy, hq, hqσ⟩ :=
      hX.exists_natCast_flow_toChart_symm_negativeExtend_eq φ ψ hφ hrT hf hρ hρr.le hσ hyu hys
    refine (hX.span_mtangentConeAt_flow_sup_eq_top_iff m a b y).1 ?_
    have hsb := (Flow.apply_mem_stableSet_iff hX.flow m).2 hys
    rw [← hcy] at hq hqσ hsb ⊢
    have h0 := (hX.connectingMap_eq_zero_iff_mem_stableSet φ ψ hψ hsT hq (hqσ.trans hσs)).2 hsb
    refine (hX.span_mtangentConeAt_flow_sup_eq_top_iff_surjective_fderiv_connectingMap φ ψ hψ hsT
      hφ hrT hf (hc.trans hρr) hq (hqσ.trans hσs) h0).2 ?_
    rw [← hX.flowOf_eq_flow] at hq hqσ
    exact h n c hc.le hq hqσ.le h0
  · intro h n c hc hq hqσ h0
    rw [hX.flowOf_eq_flow] at hq hqσ
    refine (hX.span_mtangentConeAt_flow_sup_eq_top_iff_surjective_fderiv_connectingMap φ ψ hψ hsT
      hφ hrT hf (hc.trans_lt hρr) hq (hqσ.trans_lt hσs) h0).1 (h _ ⟨?_, ?_⟩)
    · exact (Flow.apply_mem_unstableSet_iff _ _).2
        (hX.toChart_symm_negativeExtend_mem_unstableSet φ hφ hrT hf (hc.trans_lt hρr))
    · exact (hX.connectingMap_eq_zero_iff_mem_stableSet φ ψ hψ hsT hq (hqσ.trans_lt hσs)).1 h0

end Connecting

end IsAdaptedPseudoGradient

end TauCeti
