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
import TauCeti.Geometry.Manifold.Morse.Stable.Frame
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
the critical points, as countably many open conditions. The tangent spaces of the two discs are
read off the unstable frame and the normal coordinates of
`TauCeti.Geometry.Manifold.Morse.Stable.Frame`.

## Main definitions

* `TauCeti.MorseChart.connectingMap`: the connecting map of two Morse charts, a vector field and a
  time.
* `TauCeti.MorseChart.IsTransverseConnectingMap`: the derivative of the connecting map is
  surjective at its zeros in the closed disc of radius `ρ` whose trajectories end in the closed
  coordinate cube of radius `σ`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.hasFDerivAt_connectingMap`: the derivative of the connecting map,
  by the chain rule.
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

/-! ### Transversality read on the connecting map

The derivative `mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g y` of a map `g` between manifolds modelled on `E` is a
linear map between tangent spaces `TangentSpace 𝓘(ℝ, E) y`, which are definitionally `E`. The
statements and proofs below compose such derivatives with linear maps of the model spaces, such as
`ψ.negativeCoord`, and compare them with `fderiv`, by retyping them as maps `E →L[ℝ] E`. `rw` and
`simp` do not see through this retyping, so the proofs name the retyped maps with a type ascription
(`let A : E →L[ℝ] E := ...`) and move equalities across it with `congrArg` or `Eq.trans`. -/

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

/-- **The derivative of the connecting map**, by the chain rule. At a point `c` of the disc whose
trajectory is in the chart `ψ` at time `t`, it is the derivative `B` of the parametrization
`c ↦ φ⁻¹ (φ.negativeExtend c)` of the disc, followed by the derivatives `D` of the time-`t` map of
the flow and `A` of the chart `ψ`, and by the coordinates of negative weight.

The three derivatives are maps between tangent spaces, which are definitionally the model spaces.
They are passed as maps of the model spaces `A`, `D` and `B`, together with the equations `hA`,
`hD` and `hB` (proved by `rfl`), because a statement composing the derivatives themselves would
give `HasFDerivAt` the topology and addition of the tangent spaces instead of those of the model
spaces, under which `HasFDerivAt.fderiv` cannot find the instance `ContinuousAdd`. -/
theorem hasFDerivAt_connectingMap (hcT : φ.negativeExtend c ∈ φ.toChart.target)
    (hq : hX.flow t (φ.toChart.symm (φ.negativeExtend c)) ∈ ψ.toChart.source)
    {A D : E →L[ℝ] E} {B : ({i // φ.weight i < 0} → ℝ) →L[ℝ] E}
    (hA : A = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.toChart
      (hX.flow t (φ.toChart.symm (φ.negativeExtend c))))
    (hD : D = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.flow t) (φ.toChart.symm (φ.negativeExtend c)))
    (hB : B = mfderiv 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E)
      (fun c ↦ φ.toChart.symm (φ.negativeExtend c)) c) :
    HasFDerivAt (φ.connectingMap ψ X t)
      (ψ.negativeCoord.toContinuousLinearMap.comp (A.comp (D.comp B))) c := by
  set γ : ({i // φ.weight i < 0} → ℝ) → M := fun c ↦ φ.toChart.symm (φ.negativeExtend c)
  have hA' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.toChart (hX.flow t (γ c)) A :=
    hA ▸ (ψ.mdifferentiableAt_toChart hq).hasMFDerivAt
  have hD' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.flow t) (γ c) D :=
    hD ▸ ((hX.contMDiff_flow_apply t).mdifferentiable (by simp) (γ c)).hasMFDerivAt
  have hB' : HasMFDerivAt 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E) γ c B :=
    hB ▸ ((φ.contMDiffAt_toChart_symm_negativeExtend hcT).mdifferentiableAt
      (by simp)).hasMFDerivAt
  -- The composite is a map between model spaces, for which `HasMFDerivAt` is `HasFDerivAt`.
  have h : HasFDerivAt (ψ.toChart ∘ hX.flow t ∘ γ) (A.comp (D.comp B)) c :=
    hasMFDerivAt_iff_hasFDerivAt.1 (hA'.comp c (hD'.comp c hB'))
  exact (ψ.negativeCoord.toContinuousLinearMap.hasFDerivAt.comp c h).congr_of_eventuallyEq
    (.of_forall fun d ↦ by simp [MorseChart.connectingMap_apply, hX.flow_apply, γ])

variable (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
    fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
  (hrT : ∀ z, ‖z‖ < r → φ.coord.symm z ∈ φ.toChart.target) (hf : IsMorse 𝓘(ℝ, E) f)

include hψ hsT hφ hrT hf

/-- **Transversality is surjectivity of the derivative of the connecting map.** Let `X` be linear
in the Morse charts `φ` at `a` and `ψ` at `b`. Let `c` be a zero of the connecting map at time `t`
in the disc of radius `r` in `φ`, whose trajectory is near `b` at that time. At the point reached at
time `t`, the tangent spaces of `W^u(a)` and `W^s(b)` span the tangent space of `M` exactly when the
derivative of the connecting map at `c` is surjective. -/
theorem span_mtangentConeAt_flow_sup_eq_top_iff_surjective_fderiv_connectingMap (hc : ‖c‖ < r)
    (hq : hX.flow t (φ.toChart.symm (φ.negativeExtend c)) ∈ ψ.toChart.source)
    (hqs : ‖ψ.coord (ψ.toChart (hX.flow t (φ.toChart.symm (φ.negativeExtend c))))‖ <
      s / (4 * (Module.finrank ℝ E + 1)))
    (h0 : φ.connectingMap ψ X t c = 0) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a)
        (hX.flow t (φ.toChart.symm (φ.negativeExtend c)))) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet b)
        (hX.flow t (φ.toChart.symm (φ.negativeExtend c)))) = ⊤ ↔
      Surjective (fderiv ℝ (φ.connectingMap ψ X t) c) := by
  have hmem (τ : ℝ) (hτ : τ ≤ 0) :=
    φ.coord_symm_linearFlow_coord_negativeExtend_mem_target hrT hc hτ
  have hcT : φ.negativeExtend c ∈ φ.toChart.target := by simpa using hmem 0 le_rfl
  have hys := (hX.connectingMap_eq_zero_iff_mem_stableSet φ ψ hψ hsT hq hqs).1 h0
  let A : E →L[ℝ] E :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.toChart (hX.flow t (φ.toChart.symm (φ.negativeExtend c)))
  let D : E →L[ℝ] E :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.flow t) (φ.toChart.symm (φ.negativeExtend c))
  let B : ({i // φ.weight i < 0} → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E)
    (fun c ↦ φ.toChart.symm (φ.negativeExtend c)) c
  -- `W^s(b)` has the tangent space `ker (negativeCoord ∘ dψ)`: the kernel of the normal coordinates
  -- of `W^s(b)`, read at the time `0` of linear forward flow.
  have hs : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet b)
      (hX.flow t (φ.toChart.symm (φ.negativeExtend c)))) =
      LinearMap.ker (ψ.negativeCoord ∘ₗ A.toLinearMap) := by
    have h0T := hX.zero_mem_linearForwardTimes_of_norm_coord_lt hψ hsT hq hqs hys
    ext w
    exact (hX.stableNormal_eq_zero_iff hψ hys w).symm.trans
      (by rw [hX.stableNormal_apply_of_zero_mem hψ h0T w]; rfl)
  -- `W^u(a)` has the image under the flow of the tangent space of the disc, which is the range of
  -- the unstable frame, the derivative of the parametrization of the disc.
  have hu : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a)
      (hX.flow t (φ.toChart.symm (φ.negativeExtend c)))) =
      LinearMap.range (D.toLinearMap ∘ₗ B.toLinearMap) := by
    have hB : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a)
        (φ.toChart.symm (φ.negativeExtend c))) = LinearMap.range B.toLinearMap := by
      refine SetLike.coe_injective ((hX.range_unstableFrame hφ hf
        (hX.toChart_symm_negativeExtend_mem_unstableSet hφ hmem)).symm.trans ?_)
      rw [hX.unstableFrame_toChart_symm_negativeExtend_eq_mfderiv hφ hmem]
      exact (LinearMap.coe_range _).symm
    have h := (hX.flowDiffeomorph t).map_span_mtangentConeAt_preimage (by simp)
      (hX.flow.unstableSet a) (φ.toChart.symm (φ.negativeExtend c))
    rw [preimage_flowDiffeomorph_unstableSet, show ⇑(hX.flowDiffeomorph t) = hX.flow t from
      funext (hX.flowDiffeomorph_apply t), hB] at h
    exact h.symm.trans (LinearMap.range_comp _ _).symm
  rw [(hX.hasFDerivAt_connectingMap φ ψ hcT hq (A := A) (D := D) (B := B) rfl rfl rfl).fderiv]
  have hW : LinearMap.range (ψ.negativeCoord ∘ₗ A.toLinearMap) = ⊤ :=
    LinearMap.range_eq_top.2 (ψ.surjective_negativeCoord.comp
      (isInvertible_mfderiv_chart ψ.mem_maximalAtlas_one hq).surjective)
  -- Substitute `hu` and `hs` as submodules of `E`; `rw` would have to see through the retyping.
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
  have hr : 0 < r := (div_pos_iff_of_pos_right (by positivity)).1 (hρ.trans hρr)
  have hρr' : ρ < r := hρr.trans_le (div_le_self hr.le (by
    linarith [(Nat.cast_nonneg (Module.finrank ℝ E) : (0 : ℝ) ≤ _)]))
  constructor
  · rintro h y ⟨hyu, hys⟩
    obtain ⟨n, m, c, hc, hcy, hq, hqσ⟩ :=
      hX.exists_natCast_flow_toChart_symm_negativeExtend_eq φ ψ hφ hrT hf hρ hρr.le hσ hyu hys
    refine (Flow.span_mtangentConeAt_apply_sup_eq_top_iff
      (fun t ↦ (hX.contMDiff_flow_apply t).of_le (by simp)) (Flow.isInvariant_unstableSet _ a)
      (Flow.isInvariant_stableSet _ b) m y).1 ?_
    have hsb := (Flow.apply_mem_stableSet_iff hX.flow m).2 hys
    rw [← hcy] at hq hqσ hsb ⊢
    have h0 := (hX.connectingMap_eq_zero_iff_mem_stableSet φ ψ hψ hsT hq (hqσ.trans hσs)).2 hsb
    refine (hX.span_mtangentConeAt_flow_sup_eq_top_iff_surjective_fderiv_connectingMap φ ψ hψ hsT
      hφ hrT hf (hc.trans hρr') hq (hqσ.trans hσs) h0).2 ?_
    rw [← hX.flowOf_eq_flow] at hq hqσ
    exact h n c hc.le hq hqσ.le h0
  · intro h n c hc hq hqσ h0
    rw [hX.flowOf_eq_flow] at hq hqσ
    refine (hX.span_mtangentConeAt_flow_sup_eq_top_iff_surjective_fderiv_connectingMap φ ψ hψ hsT
      hφ hrT hf (hc.trans_lt hρr') hq (hqσ.trans_lt hσs) h0).1 (h _ ⟨?_, ?_⟩)
    · exact (Flow.apply_mem_unstableSet_iff _ _).2
        (hX.toChart_symm_negativeExtend_mem_unstableSet hφ fun τ hτ ↦
          φ.coord_symm_linearFlow_coord_negativeExtend_mem_target hrT (hc.trans_lt hρr') hτ)
    · exact (hX.connectingMap_eq_zero_iff_mem_stableSet φ ψ hψ hsT hq (hqσ.trans_lt hσs)).1 h0

end Connecting

end IsAdaptedPseudoGradient

end TauCeti
