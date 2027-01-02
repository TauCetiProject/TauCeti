/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.Configuration.GaugeOrbit
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Linearization
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.Basic
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.GaugeFixedLinearization.Slice
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.SmoothData
import TauCeti.Analysis.PDE.SeibergWitten.GaugeLaplacian.IsolatedOrbit

/-!
# Isolated solutions of the Seiberg–Witten equations modulo gauge

Let `X` be a closed connected Riemannian four-manifold with a smooth `Spinᶜ` structure. Let
`c₀ = (A₀, ψ₀)` be a smooth configuration at which the gauge-fixed linearization

`ℒ (θ, φ) = ((2 div θ♯ + Re⟪i ψ₀, φ⟫, d⁺θ - q'(ψ₀, φ)), D_{A₀}⁺ φ + (i / 2) c(θ♯) ψ₀)`

of the Seiberg–Witten equations for the Levi-Civita connection is injective on smooth sections. This
file proves that every smooth solution `(A, ψ)` which is close to `c₀` in the `H^r` topology,
`r > 2`, is gauge equivalent to `c₀`. So the gauge orbit of a solution `c₀` with injective `ℒ` is
isolated among the orbits of solutions, and if `ℒ` is injective at every solution, the solutions
modulo gauge form a discrete set.

**Proof.** In `H^r`, a configuration near `c₀` is moved by a gauge transformation `e^{i f}` into the
slice `2 div θ♯ + Re⟪i ψ₀, φ⟫ = 0` at `c₀`. The Seiberg–Witten map on `H^r` is differentiable, and
its derivative at `c₀` is bounded below on the slice, since `ℒ` is elliptic and injective
(`TauCeti.SpinCStructure.exists_antilipschitzWith_sobolevGaugeAdjoint_sobolevMonopoleMapDeriv`). So
every zero of the Seiberg–Witten map in the slice near `c₀` is `c₀` itself. Since both connections
are smooth, `f` is smooth. This is
`TauCeti.SeibergWitten.eventually_exists_sobolevCircleTransform_circleExp_eq_of_equiv`.

Only the injectivity of `ℒ` is used, and the spinor `ψ₀` may vanish. If `ψ₀ = 0`, the first
component `2 div θ♯` of `ℒ` has integral zero, so `ℒ` is not surjective; it can then be injective
only if its index, the expected dimension, is negative. If `ψ₀` is not identically zero and the
expected dimension is zero, then `ℒ` has index zero, so it is injective exactly when it is
bijective, that is, when the equations are cut out transversally at `c₀` modulo gauge.

## Main results

* `TauCeti.SpinCStructure.eventually_exists_smul_eq_of_injective`: the solutions near `c₀` are gauge
  equivalent to `c₀`.
* `TauCeti.SpinCStructure.eventually_eq_gaugeOrbit_of_injective`: the same for gauge orbits.
* `TauCeti.SpinCStructure.isDiscrete_solutionOrbits`: the solutions modulo gauge are discrete if `ℒ`
  is injective at every solution.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapters 4 and 6.
* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with b₊ = 1, and the
  universal wall crossing formula*, arXiv:alg-geom/9603003, p. 7.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.SpinCStructure

open TwoFormModel Orientation.HalfSpinModel MonopoleConfiguration

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)
local notation "Λ⁺" => selfDual o hQ b

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.tangentOneOfInfty

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The topology on the dual of the negative half-spinor bundle. It is found here, but not when the
type of a partition is elaborated. -/
local instance instTopologicalSpaceTotalSpaceNegativeSpinorDualIsolated :
    TopologicalSpace (TotalSpace (o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
      fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle I₀ X x) :=
  inferInstance

/-- The real inner product on the model of the positive half-spinors is the real part of the complex
one. -/
local instance instInnerProductSpaceRealHalfSpinModelIsolated :
    InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ 1) :=
  InnerProductSpace.complexToReal

variable {hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber)}
  {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  {r : ℝ} {η : SmoothForm 𝓘(ℝ, CoordinateSpace n) X ℝ 2}

/-- The proof that the Levi-Civita connection is compatible with the metric. -/
local notation "hLC" => isMetricCompatible_leviCivitaConnection (M := X) I₀

namespace MonopoleConfiguration

omit [IsContMDiffRiemannianBundle I₀ ∞ (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))] in
/-- **From Sobolev coordinates to gauge orbits.** Let `S` be a gauge-invariant condition on
configurations which implies the condition `Z` on their coordinates relative to the connection of
`c₀`. Suppose that the pairs near the coordinates of `c₀`, all of whose gauge transforms satisfy
`Z`, are gauge equivalent to the coordinates of `c₀`. Then the configurations near `c₀` which
satisfy `S` are gauge equivalent to `c₀`. -/
private theorem eventually_exists_smul_eq_of_sobolevCoordinates {κ : Type*} [Fintype κ]
    (B : SquareChartPartition κ I₀ ((CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
      fun x : X ↦ (TangentSpace I₀ x →L[ℝ] Trivial X ℝ x) →L[ℝ] DensityBundle I₀ X x)
    (c₀ : s.MonopoleConfiguration o hQ b ρ hρ I₀)
    {S : s.MonopoleConfiguration o hQ b ρ hρ I₀ → Prop}
    (hS : ∀ (u : C^∞⟮I₀, X; 𝓡 1, Circle⟯) c, S c → S (u • c))
    {Z : P₁.sobolevSpace r × P₂.sobolevSpace r → Prop}
    (hZ : ∀ c, S c → Z (sobolevCoordinates P₁ P₂ r c₀.connection c))
    (h : ∀ᶠ p in 𝓝 (0, P₂.ofContMDiffSection r c₀.spinor),
      p.1 ∈ Set.range (B.ofContMDiffSection r) →
      (∀ g : C^∞⟮I₀, X; ℝ⟯,
        Z ((P₁.sobolevOneFormEquiv B r).symm
          (SeibergWitten.sobolevCircleTransform B P₂ r g.circleExp p).1,
            (SeibergWitten.sobolevCircleTransform B P₂ r g.circleExp p).2)) →
      ∃ g : C^∞⟮I₀, X; ℝ⟯, SeibergWitten.sobolevCircleTransform B P₂ r g.circleExp p =
        (0, P₂.ofContMDiffSection r c₀.spinor)) :
    ∀ᶠ c in 𝓝 (withSobolevTopologyEquiv P₁ P₂ r c₀),
      S ((withSobolevTopologyEquiv P₁ P₂ r).symm c) →
        ∃ u : C^∞⟮I₀, X; 𝓡 1, Circle⟯, u • (withSobolevTopologyEquiv P₁ P₂ r).symm c = c₀ := by
  have h₀ : sobolevCoordinates P₁ P₂ r c₀.connection c₀ =
      (0, P₂.ofContMDiffSection r c₀.spinor) := Prod.ext (by simp) (by simp)
  let T := (P₁.sobolevOneFormEquiv B r).prodCongr (.refl ℝ (P₂.sobolevSpace r))
  have ht : Tendsto (fun c ↦ T (sobolevCoordinates P₁ P₂ r c₀.connection
      ((withSobolevTopologyEquiv P₁ P₂ r).symm c))) (𝓝 (withSobolevTopologyEquiv P₁ P₂ r c₀))
      (𝓝 (0, P₂.ofContMDiffSection r c₀.spinor)) := by
    have := (T.continuous.comp
      (isInducing_sobolevCoordinates P₁ P₂ r c₀.connection).continuous).tendsto
      (withSobolevTopologyEquiv P₁ P₂ r c₀)
    have hT₀ : T (0, P₂.ofContMDiffSection r c₀.spinor) =
        (0, P₂.ofContMDiffSection r c₀.spinor) :=
      Prod.ext ((P₁.sobolevOneFormEquiv B r).map_zero) rfl
    rwa [Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply, h₀, hT₀] at this
  have hT (g : C^∞⟮I₀, X; ℝ⟯) (c) :=
    sobolevCircleTransform_sobolevCoordinates P₁ P₂ B r c₀.connection g.circleExp c
  have hmem (c) : P₁.sobolevOneFormEquiv B r (sobolevCoordinates P₁ P₂ r c₀.connection c).1 ∈
      Set.range (B.ofContMDiffSection r) := by
    rw [sobolevCoordinates_fst, SquareChartPartition.sobolevOneFormEquiv_ofContMDiffSection]
    exact Set.mem_range_self _
  filter_upwards [ht.eventually h] with c hc hsol
  obtain ⟨g, hg⟩ := hc (hmem _) fun g ↦ by
    have h₁ := hZ _ (hS g.circleExp _ hsol)
    refine (congrArg Z (Prod.ext ?_ ?_)).mp h₁
    · exact ((ContinuousLinearEquiv.symm_apply_eq _).2 (congrArg Prod.fst (hT g _))).symm
    · exact (congrArg Prod.snd (hT g _)).symm
  have hT₁ := (hT g _).symm.trans hg
  refine ⟨g.circleExp, sobolevCoordinates_injective P₁ P₂ r c₀.connection (.trans ?_ h₀.symm)⟩
  rw [Prod.mk.injEq] at hT₁
  exact Prod.ext ((ContinuousLinearEquiv.map_eq_zero_iff _).1 hT₁.1) hT₁.2

end MonopoleConfiguration

variable [PreconnectedSpace X]

/-- **Isolation in Sobolev coordinates.** Near the coordinates `(0, ψ)` of a smooth configuration
`(A₀, ψ)` with injective linearization, a pair with smooth one-form, all of whose smooth gauge
transforms are zeros of the Seiberg–Witten map, is gauge equivalent to `(0, ψ)`. The one-forms are
sections of the cotangent bundle. -/
private theorem eventually_exists_sobolevCircleTransform_eq_of_injective
    {κ₀ κ : Type*} [Fintype κ₀] [Fintype κ]
    (P₀ : SquareChartPartition κ₀ I₀ (ℝ →L[ℝ] ℝ)
      fun x : X ↦ Trivial X ℝ x →L[ℝ] DensityBundle I₀ X x)
    (B : SquareChartPartition κ I₀ ((CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
      fun x : X ↦ (TangentSpace I₀ x →L[ℝ] Trivial X ℝ x) →L[ℝ] DensityBundle I₀ X x)
    {κ₃ κ₄ : Type*} [Fintype κ₃] [Fintype κ₄]
    (P₃ : SquareChartPartition κ₃ I₀ (Λ⁺ →L[ℝ] ℝ)
      fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle I₀ X x)
    (P₄ : SquareChartPartition κ₄ I₀ (o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
      fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle I₀ X x)
    (hr : finrank ℝ (CoordinateSpace n) < 2 * r) (h' : r - 1 + 1 ≤ r) (A₀ : s.DetConnection I₀)
    (ψ : Cₛ^∞⟮I₀; o.HalfSpinModel hQ b ρ hρ 1, s.halfSpinorBundle o hQ b ρ hρ 1⟯)
    (e : P₃.sobolevSpace (r - 1))
    (hinj : Function.Injective (s.gaugeFixedLinearizationSection hs A₀.isConnectionForm ψ)) :
    ∀ᶠ p in 𝓝 (0, P₂.ofContMDiffSection r ψ), p.1 ∈ Set.range (B.ofContMDiffSection r) →
      (∀ g : C^∞⟮I₀, X; ℝ⟯, sobolevMonopoleMap hs P₁ P₃ hr h' (leviCivitaConnection I₀ X) hLC
        A₀.isConnectionForm rfl P₂ P₄ (((P₁.sobolevOneFormEquiv B r).symm
          (SeibergWitten.sobolevCircleTransform B P₂ r g.circleExp p).1,
            (SeibergWitten.sobolevCircleTransform B P₂ r g.circleExp p).2), e) = 0) →
      ∃ g : C^∞⟮I₀, X; ℝ⟯, SeibergWitten.sobolevCircleTransform B P₂ r g.circleExp p =
        (0, P₂.ofContMDiffSection r ψ) := by
  have hF := (contDiff_sobolevMonopoleMap hs P₁ P₃ hr h' (leviCivitaConnection I₀ X) hLC
    A₀.isConnectionForm rfl P₂ P₄ (n := 0)).continuous
  have hD := (hasStrictFDerivAt_sobolevMonopoleMap hs P₁ P₃ hr h' (leviCivitaConnection I₀ X) hLC
    A₀.isConnectionForm rfl P₂ P₄ ((0, P₂.ofContMDiffSection r ψ), e)).hasFDerivAt
  have hK := s.exists_antilipschitzWith_sobolevGaugeAdjoint_sobolevMonopoleMapDeriv hs P₁ P₂ P₀ B
    P₃ P₄ A₀.isConnectionForm hr h' ψ hinj
  have h := SeibergWitten.eventually_exists_sobolevCircleTransform_circleExp_eq_of_equiv P₀ B P₂ hr
    (P₁.sobolevOneFormEquiv B r) hF hD hK ⟨0, by rw [map_zero, map_zero]⟩
  rwa [map_zero] at h

/-- **Solutions with injective linearization are isolated modulo gauge.** If the gauge-fixed
linearization `ℒ` is injective at the smooth configuration `c₀`, then every solution close to `c₀`
in the `H^r` topology, `r > 2`, is gauge equivalent to `c₀`. -/
theorem eventually_exists_smul_eq_of_injective (hr : 2 < r)
    (c₀ : s.MonopoleConfiguration o hQ b ρ hρ I₀)
    (hinj : Function.Injective
      (s.gaugeFixedLinearizationSection hs c₀.connection.isConnectionForm c₀.spinor)) :
    ∀ᶠ c in 𝓝 (withSobolevTopologyEquiv P₁ P₂ r c₀),
      ((withSobolevTopologyEquiv P₁ P₂ r).symm c).IsSolution hs hLC η →
        ∃ u : C^∞⟮I₀, X; 𝓡 1, Circle⟯, u • (withSobolevTopologyEquiv P₁ P₂ r).symm c = c₀ := by
  have hE : finrank ℝ (CoordinateSpace n) = 4 :=
    (Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)).symm.trans
      finrank_euclideanSpace_fin
  have hr' : finrank ℝ (CoordinateSpace n) < 2 * r := by rw [hE]; push_cast; linarith
  have h' : r - 1 + 1 ≤ r := by linarith
  obtain ⟨_, ⟨P₀⟩⟩ := exists_squareChartPartition (I := I₀) (F := ℝ →L[ℝ] ℝ)
    (V := fun x : X ↦ Trivial X ℝ x →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨_, ⟨B⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := (CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
    (V := fun x : X ↦ (TangentSpace I₀ x →L[ℝ] Trivial X ℝ x) →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨_, ⟨P₃⟩⟩ := exists_squareChartPartition (I := I₀) (F := Λ⁺ →L[ℝ] ℝ)
    (V := fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨_, ⟨P₄⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    (V := fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle I₀ X x)
  exact eventually_exists_smul_eq_of_sobolevCoordinates P₁ P₂ B c₀
    (Z := fun p ↦ sobolevMonopoleMap hs P₁ P₃ hr' h' (leviCivitaConnection I₀ X) hLC
      c₀.connection.isConnectionForm rfl P₂ P₄ (p, P₃.ofContMDiffSection (r - 1)
        (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection η))) = 0)
    (fun u _ h ↦ (isSolution_smul_iff u).2 h)
    (fun c h ↦ (sobolevMonopoleMap_sobolevCoordinates_eq_zero_iff hs P₁ P₃ hr' h' _ hLC rfl P₂ P₄
      c₀.connection c).2 h)
    (eventually_exists_sobolevCircleTransform_eq_of_injective P₁ P₂ P₀ B P₃ P₄ hr' h' _ c₀.spinor _
      hinj)

/-- The gauge orbit of a solution with injective linearization `ℒ` is isolated among the gauge
orbits of solutions, in the `H^r` topology for `r > 2`. -/
theorem eventually_eq_gaugeOrbit_of_injective (hr : 2 < r)
    (c₀ : s.MonopoleConfiguration o hQ b ρ hρ I₀)
    (hinj : Function.Injective
      (s.gaugeFixedLinearizationSection hs c₀.connection.isConnectionForm c₀.spinor)) :
    ∀ᶠ β in 𝓝 (gaugeOrbit P₁ P₂ r c₀),
      β ∈ solutionOrbits P₁ P₂ r hs hLC η → β = gaugeOrbit P₁ P₂ r c₀ := by
  have hq := isOpenQuotientMap_gaugeOrbit (s := s) (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ)
    P₁ P₂ r
  have h := hq.isOpenMap.image_mem_nhds
    (eventually_exists_smul_eq_of_injective (hs := hs) (η := η) P₁ P₂ hr c₀ hinj)
  rw [Function.comp_apply, Equiv.symm_apply_apply] at h
  filter_upwards [h]
  rintro _ ⟨c, hc, rfl⟩ hβ
  obtain ⟨u, hu⟩ := hc ((gaugeOrbit_mem_solutionOrbits P₁ P₂ r).1 hβ)
  exact (gaugeOrbit_smul P₁ P₂ r u _).symm.trans (congrArg _ hu)

/-- **The solutions modulo gauge are discrete** in the `H^r` topology, `r > 2`, if the gauge-fixed
linearization `ℒ` is injective at every solution. -/
theorem isDiscrete_solutionOrbits (hr : 2 < r)
    (hinj : ∀ c : s.MonopoleConfiguration o hQ b ρ hρ I₀, c.IsSolution hs hLC η →
      Function.Injective
        (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor)) :
    IsDiscrete (solutionOrbits P₁ P₂ r hs hLC η) := by
  refine isDiscrete_iff_forall_mem_exists_isOpen.2 fun β hβ ↦ ?_
  obtain ⟨c, rfl⟩ := gaugeOrbit_surjective P₁ P₂ r β
  obtain ⟨U, hU, hUo, hcU⟩ := eventually_nhds_iff.1 (eventually_eq_gaugeOrbit_of_injective P₁ P₂
    hr c (hinj c ((gaugeOrbit_mem_solutionOrbits P₁ P₂ r).1 hβ)))
  exact ⟨U, hUo, Set.Subset.antisymm (fun β' h ↦ hU β' h.1 h.2)
    (Set.singleton_subset_iff.2 ⟨hcU, hβ⟩)⟩

end TauCeti.SpinCStructure
