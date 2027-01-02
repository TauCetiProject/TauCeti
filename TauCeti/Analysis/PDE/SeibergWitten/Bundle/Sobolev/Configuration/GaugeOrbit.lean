/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Reducible.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.Configuration.Topology
public import TauCeti.Analysis.PDE.SeibergWitten.GaugeAction.Circle
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.OneForm
public import Mathlib.Topology.Maps.OpenQuotient
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
import TauCeti.Analysis.PDE.SeibergWitten.GaugeAction.Quotient
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Embedding

/-!
# The space of gauge orbits of smooth Seiberg–Witten configurations

Let `s` be a smooth `Spinᶜ` structure of rank four over a compact manifold `X`. This file studies
the quotient of the smooth configurations `(A, ψ)`, with the `H^r` topology
(`TauCeti.SpinCStructure.MonopoleConfiguration.WithSobolevTopology`), by the smooth gauge group
`C^∞(X, U(1))`. Three gauge-invariant conditions on configurations are considered as subsets of the
quotient:

* `ψ = 0`, the reducible configurations. They form a closed set, so the irreducible ones form an
  open set;
* `ψ (x i) ∈ K i` for given points `x i` of `X` and complex subspaces `K i` of the fibres of `W⁺`.
  By the Sobolev embedding this is a closed condition for `dim X < 2 r`;
* the Seiberg–Witten equations with perturbation `η`. The resulting set is the solution quotient
  `TauCeti.SpinCStructure.MonopoleModuli`.

If `X` is connected and `dim X < 2 r`, the space of gauge orbits is Hausdorff. It maps to the
quotient of the configurations of class `H^r` by the gauge group of class `H^(r + 1)`, which is
Hausdorff since this group acts properly. By elliptic regularity a gauge transformation of class
`H^(r + 1)` between smooth configurations is smooth, so the map is injective.

## Main definitions

* `TauCeti.SpinCStructure.GaugeOrbitSpace`: the smooth configurations modulo gauge, with the
  quotient of the `H^r` topology. It is second countable.
* `TauCeti.SpinCStructure.reducibleOrbits`, `TauCeti.SpinCStructure.spinorValueOrbits` and
  `TauCeti.SpinCStructure.solutionOrbits`: the three subsets above.
* `TauCeti.SpinCStructure.monopoleModuliEquivSolutionOrbits`: the solution quotient is the set of
  gauge orbits of solutions.

## Main results

* `TauCeti.SpinCStructure.MonopoleConfiguration.sobolevCircleTransform_sobolevCoordinates`: the
  action of a gauge transformation on the `H^r` coordinates of a configuration.
* `TauCeti.SpinCStructure.MonopoleConfiguration.exists_smul_eq_of_sobolevGaugeTransform_eq`: smooth
  configurations which are equivalent under a gauge transformation of class `H^(r + 1)` are
  equivalent under a smooth one.
* `TauCeti.SpinCStructure.t2Space_gaugeOrbitSpace`: the space of gauge orbits is Hausdorff.
* `TauCeti.SpinCStructure.isOpenQuotientMap_gaugeOrbit`: the orbit map is an open quotient map for
  the `H^r` topology.
* `TauCeti.SpinCStructure.tendsto_gaugeOrbit`: a criterion for the convergence of gauge orbits.
* `TauCeti.SpinCStructure.isOpen_image_gaugeOrbit`: the orbits of an open set of configurations
  form an open set.
* `TauCeti.SpinCStructure.isClosed_reducibleOrbits`,
  `TauCeti.SpinCStructure.isClosed_spinorValueOrbits`: the first two subsets are closed.
* `TauCeti.SpinCStructure.disjoint_solutionOrbits_reducibleOrbits`: off the wall there are no
  reducible solutions.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapters 4 and 5.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.SpinCStructure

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
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-! ### The gauge action in Sobolev coordinates -/

section Coordinates

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [CompactSpace X]
  {F : Type*} {N : X → Type*} [TopologicalSpace (TotalSpace F N)]
  [∀ x, NormedAddCommGroup (N x)] [∀ x, InnerProductSpace ℝ (N x)]
  {s : SpinCStructure F N 4} [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- The real inner product on the model of the positive half-spinors is the real part of the complex
one. -/
local instance instInnerProductSpaceRealHalfSpinModelGaugeOrbit :
    InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ 1) :=
  InnerProductSpace.complexToReal

/-- A gauge transformation acts on the `H^r` coordinates, with one-forms as sections of the
cotangent bundle, by the formula `(a, ψ) ↦ (a - 2 λ_u, u ψ)`. -/
theorem MonopoleConfiguration.sobolevCircleTransform_sobolevCoordinates
    {κ₁ κ₂ κ : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype κ]
    (P₁ : SquareChartPartition κ₁ I₀ ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
      fun x : X ↦ (TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ] DensityBundle I₀ X x)
    (P₂ : SquareChartPartition κ₂ I₀ (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
      fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle I₀ X x)
    (B : SquareChartPartition κ I₀ ((CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
      fun x : X ↦ (TangentSpace I₀ x →L[ℝ] Trivial X ℝ x) →L[ℝ] DensityBundle I₀ X x)
    (r : ℝ) (A₀ : s.DetConnection I₀) (u : C^∞⟮I₀, X; 𝓡 1, Circle⟯)
    (c : s.MonopoleConfiguration o hQ b ρ hρ I₀) :
    SeibergWitten.sobolevCircleTransform (F := o.HalfSpinModel hQ b ρ hρ 1)
        (W := fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x) B P₂ r u
        (P₁.sobolevOneFormEquiv B r (sobolevCoordinates P₁ P₂ r A₀ c).1,
          (sobolevCoordinates P₁ P₂ r A₀ c).2) =
      ((P₁.sobolevOneFormEquiv B r (sobolevCoordinates P₁ P₂ r A₀ (u • c)).1,
        (sobolevCoordinates P₁ P₂ r A₀ (u • c)).2) : B.sobolevSpace r × P₂.sobolevSpace r) := by
  have hψ : (u • c).spinor = u.circleSMulSectionEquiv c.spinor := ContMDiffSection.ext fun x ↦ by
    rw [spinor_smul_apply, ContMDiffMap.circleSMulSectionEquiv_apply]
  rw [SeibergWitten.sobolevCircleTransform_apply]
  refine Prod.ext ?_ ?_
  · have h : SmoothForm.degreeOneEquiv ((-2 : ℝ) • u.circleLogDeriv) =
        (-2 : ℝ) • SmoothForm.degreeOneEquiv u.circleLogDeriv :=
      ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by simp
    simp only [sobolevCoordinates_fst, SquareChartPartition.sobolevOneFormEquiv_ofContMDiffSection,
      relativeOneForm_connection_smul, SeibergWitten.sobolevCircleLogDeriv_def, map_add, h]
    rw [_root_.map_smul, neg_smul, sub_eq_add_neg]
  · simp only [sobolevCoordinates_snd, hψ,
      SquareChartPartition.sobolevSpaceMapEquiv_ofContMDiffSection]

/-- **Sobolev gauge equivalence of smooth configurations is smooth.** If a gauge transformation
`e^{i f}` of class `H^(r + 1)` carries the `H^r` coordinates of a smooth configuration `c` to those
of a smooth configuration `c'`, then `c` and `c'` are related by a smooth gauge transformation.
One-forms are sections of the cotangent bundle. -/
theorem MonopoleConfiguration.exists_smul_eq_of_sobolevGaugeTransform_eq
    {κ₁ κ₂ κ₀ κ : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype κ₀] [Fintype κ]
    (P₁ : SquareChartPartition κ₁ I₀ ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
      fun x : X ↦ (TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ] DensityBundle I₀ X x)
    (P₂ : SquareChartPartition κ₂ I₀ (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
      fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle I₀ X x)
    (A : SquareChartPartition κ₀ I₀ (ℝ →L[ℝ] ℝ)
      fun x : X ↦ Trivial X ℝ x →L[ℝ] DensityBundle I₀ X x)
    (B : SquareChartPartition κ I₀ ((CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
      fun x : X ↦ (TangentSpace I₀ x →L[ℝ] Trivial X ℝ x) →L[ℝ] DensityBundle I₀ X x)
    {r : ℝ} (hr : finrank ℝ (CoordinateSpace n) < 2 * r) (A₀ : s.DetConnection I₀)
    {c c' : s.MonopoleConfiguration o hQ b ρ hρ I₀} {f : A.sobolevSpace (r + 1)}
    (h : SeibergWitten.sobolevGaugeTransform (F := o.HalfSpinModel hQ b ρ hρ 1)
        (W := fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x) A B P₂ hr f
        (P₁.sobolevOneFormEquiv B r (sobolevCoordinates P₁ P₂ r A₀ c).1,
          (sobolevCoordinates P₁ P₂ r A₀ c).2) =
      (P₁.sobolevOneFormEquiv B r (sobolevCoordinates P₁ P₂ r A₀ c').1,
        (sobolevCoordinates P₁ P₂ r A₀ c').2)) :
    ∃ u : C^∞⟮I₀, X; 𝓡 1, Circle⟯, u • c = c' := by
  have hmem (c : s.MonopoleConfiguration o hQ b ρ hρ I₀) :
      P₁.sobolevOneFormEquiv B r (sobolevCoordinates P₁ P₂ r A₀ c).1 ∈
        Set.range (B.ofContMDiffSection r) := by
    rw [sobolevCoordinates_fst, SquareChartPartition.sobolevOneFormEquiv_ofContMDiffSection]
    exact Set.mem_range_self _
  obtain ⟨k, rfl⟩ := SeibergWitten.exists_smoothToSobolev_eq_of_sobolevGaugeTransform_eq A B P₂
    hr h (hmem _) (hmem _)
  rw [← SeibergWitten.sobolevCircleTransform_circleExp,
    sobolevCircleTransform_sobolevCoordinates, Prod.mk.injEq] at h
  exact ⟨k.circleExp, sobolevCoordinates_injective P₁ P₂ r A₀
    (Prod.ext ((P₁.sobolevOneFormEquiv B r).injective h.1) h.2)⟩

end Coordinates

/-! ### The space of gauge orbits -/

section Orbits

variable {F : Type*} {N : X → Type*} [TopologicalSpace (TotalSpace F N)]
  [∀ x, NormedAddCommGroup (N x)] [∀ x, InnerProductSpace ℝ (N x)]
  {s : SpinCStructure F N 4} [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, E) IC]

local notation "𝒢" => C^∞⟮𝓘(ℝ, E), X; 𝓡 1, Circle⟯

open MonopoleConfiguration

private theorem smul_mem_setOf_spinor_mem {J : Type*} (x : J → X)
    (K : ∀ i, Submodule ℂ (s.halfSpinorBundle o hQ b ρ hρ 1 (x i))) (u : 𝒢)
    (c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)) (hc : ∀ i, c.spinor (x i) ∈ K i) (i : J) :
    (u • c).spinor (x i) ∈ K i := by
  rw [spinor_smul_apply]
  exact (K i).smul_mem _ (hc i)

variable [FiniteDimensional ℝ E]
  {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, E) ((E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) X x)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, E) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle 𝓘(ℝ, E) X x)
  (r : ℝ)

/-- **The space of gauge orbits** of smooth configurations `(A, ψ)` under the smooth gauge group
`C^∞(X, U(1))`, with the quotient of the `H^r` topology. -/
abbrev GaugeOrbitSpace : Type _ :=
  MulAction.orbitRel.Quotient 𝒢 (WithSobolevTopology P₁ P₂ r)

/-- The gauge orbit of a configuration. -/
def gaugeOrbit (c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)) : GaugeOrbitSpace P₁ P₂ r :=
  Quotient.mk _ (withSobolevTopologyEquiv P₁ P₂ r c)

theorem gaugeOrbit_surjective : Function.Surjective (gaugeOrbit P₁ P₂ r) := by
  rintro ⟨c⟩
  exact ⟨(withSobolevTopologyEquiv P₁ P₂ r).symm c, congrArg _ (Equiv.apply_symm_apply _ c)⟩

/-- Two configurations have the same gauge orbit exactly when they are gauge equivalent. -/
theorem gaugeOrbit_eq_gaugeOrbit_iff {c c' : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)} :
    gaugeOrbit P₁ P₂ r c = gaugeOrbit P₁ P₂ r c' ↔ ∃ u : 𝒢, u • c' = c := by
  refine Quotient.eq.trans (MulAction.orbitRel_apply.trans (exists_congr fun u ↦ ?_))
  rw [← (withSobolevTopologyEquiv P₁ P₂ r).apply_eq_iff_eq, withSobolevTopologyEquiv_smul]

@[simp]
theorem gaugeOrbit_smul (u : 𝒢) (c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)) :
    gaugeOrbit P₁ P₂ r (u • c) = gaugeOrbit P₁ P₂ r c :=
  (gaugeOrbit_eq_gaugeOrbit_iff P₁ P₂ r).2 ⟨u, rfl⟩

/-- The descent of a gauge-invariant function to the gauge orbits takes the orbit of `c` to the
value at `c`. -/
@[simp]
theorem orbitRelQuotientLift_gaugeOrbit {α : Type*} {f : WithSobolevTopology P₁ P₂ r → α}
    {hf : ∀ (u : 𝒢) c, f (u • c) = f c} (c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)) :
    MulAction.orbitRelQuotientLift f hf (gaugeOrbit P₁ P₂ r c) =
      f (withSobolevTopologyEquiv P₁ P₂ r c) :=
  MulAction.orbitRelQuotientLift_mk _

/-- The orbit of `c` lies in the set of orbits of a gauge-invariant set `S` exactly when `c ∈ S`. -/
theorem gaugeOrbit_mem_image_iff {S : Set (s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E))}
    (hS : ∀ (u : 𝒢), ∀ c ∈ S, u • c ∈ S) {c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)} :
    gaugeOrbit P₁ P₂ r c ∈ gaugeOrbit P₁ P₂ r '' S ↔ c ∈ S := by
  refine ⟨?_, Set.mem_image_of_mem _⟩
  rintro ⟨c', hc', h⟩
  obtain ⟨u, rfl⟩ := (gaugeOrbit_eq_gaugeOrbit_iff P₁ P₂ r).1 h.symm
  exact hS u c' hc'

/-- **The reducible orbits**, those of the configurations with zero spinor. -/
def reducibleOrbits : Set (GaugeOrbitSpace P₁ P₂ r) :=
  gaugeOrbit P₁ P₂ r '' {c | c.spinor = 0}

@[simp]
theorem gaugeOrbit_mem_reducibleOrbits {c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)} :
    gaugeOrbit P₁ P₂ r c ∈ reducibleOrbits P₁ P₂ r ↔ c.spinor = 0 :=
  gaugeOrbit_mem_image_iff P₁ P₂ r fun u _ hc ↦ (spinor_smul_eq_zero_iff u _).2 hc

/-- **The orbits with constrained spinor values**: those of the configurations `(A, ψ)` with
`ψ (x i) ∈ K i` for all `i`, for points `x i` and complex subspaces `K i` of the fibres of `W⁺`. For
the kernel `K i` of a complex-linear map this prescribes zeros of a component of the spinor. -/
def spinorValueOrbits {J : Type*} (x : J → X)
    (K : ∀ i, Submodule ℂ (s.halfSpinorBundle o hQ b ρ hρ 1 (x i))) :
    Set (GaugeOrbitSpace P₁ P₂ r) :=
  gaugeOrbit P₁ P₂ r '' {c | ∀ i, c.spinor (x i) ∈ K i}

@[simp]
theorem gaugeOrbit_mem_spinorValueOrbits {J : Type*} {x : J → X}
    {K : ∀ i, Submodule ℂ (s.halfSpinorBundle o hQ b ρ hρ 1 (x i))}
    {c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)} :
    gaugeOrbit P₁ P₂ r c ∈ spinorValueOrbits P₁ P₂ r x K ↔ ∀ i, c.spinor (x i) ∈ K i :=
  gaugeOrbit_mem_image_iff P₁ P₂ r (smul_mem_setOf_spinor_mem x K)

variable [MeasurableSpace E] [BorelSpace E] [T2Space X] [CompactSpace X]

instance : SecondCountableTopology (GaugeOrbitSpace P₁ P₂ r) :=
  ContinuousConstSMul.secondCountableTopology

/-- **The orbit map is an open quotient map** from the configurations with the `H^r` topology. So a
gauge-invariant function is continuous on the gauge orbits exactly when it is continuous on the
configurations, and the orbits of the configurations in an open set form an open set. -/
theorem isOpenQuotientMap_gaugeOrbit :
    IsOpenQuotientMap (gaugeOrbit P₁ P₂ r ∘ (withSobolevTopologyEquiv P₁ P₂ r).symm) := by
  have h : gaugeOrbit P₁ P₂ r ∘ (withSobolevTopologyEquiv P₁ P₂ r).symm = Quotient.mk _ :=
    funext fun c ↦ by rw [Function.comp_apply, gaugeOrbit, Equiv.apply_symm_apply]
  exact h ▸ MulAction.isOpenQuotientMap_quotientMk

/-- **Convergence of gauge orbits.** The orbits of configurations `c j` converge to the orbit of
`c₀` as soon as the `c j` have connections `A₀ + π^* (i θ j)`, `A₀` the connection of `c₀`, with
`θ j → 0` in `H^r`, and spinors converging in `H^r` to that of `c₀`. -/
theorem tendsto_gaugeOrbit {J : Type*} {l : Filter J}
    {c : J → s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)}
    {c₀ : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)}
    (hθ : Tendsto (fun j ↦ P₁.ofContMDiffSection r
      (SmoothBundleForm.toContMDiffSection
        (relativeOneForm c₀.connection (c j).connection))) l (𝓝 0))
    (hψ : Tendsto (fun j ↦ P₂.ofContMDiffSection r (c j).spinor) l
      (𝓝 (P₂.ofContMDiffSection r c₀.spinor))) :
    Tendsto (fun j ↦ gaugeOrbit P₁ P₂ r (c j)) l (𝓝 (gaugeOrbit P₁ P₂ r c₀)) := by
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using
    ((isOpenQuotientMap_gaugeOrbit P₁ P₂ r).continuous.tendsto _).comp
      ((tendsto_withSobolevTopologyEquiv_iff P₁ P₂ r).2 ⟨hθ, hψ⟩)

/-- The orbits of a gauge-invariant set of configurations which is closed in the `H^r` topology form
a closed set. -/
theorem isClosed_image_gaugeOrbit {S : Set (s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E))}
    (hS : ∀ (u : 𝒢), ∀ c ∈ S, u • c ∈ S)
    (hcl : IsClosed ((withSobolevTopologyEquiv P₁ P₂ r).symm ⁻¹' S)) :
    IsClosed (gaugeOrbit P₁ P₂ r '' S) := by
  refine (isOpenQuotientMap_gaugeOrbit P₁ P₂ r).isQuotientMap.isClosed_preimage.1 ?_
  convert hcl using 1
  ext c
  exact gaugeOrbit_mem_image_iff P₁ P₂ r hS

/-- The orbits of a set of configurations which is open in the `H^r` topology form an open set. The
set need not be gauge invariant. -/
theorem isOpen_image_gaugeOrbit {S : Set (s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E))}
    (hS : IsOpen ((withSobolevTopologyEquiv P₁ P₂ r).symm ⁻¹' S)) :
    IsOpen (gaugeOrbit P₁ P₂ r '' S) := by
  have h := (isOpenQuotientMap_gaugeOrbit P₁ P₂ r).isOpenMap _ hS
  rwa [Set.image_comp, Equiv.image_preimage] at h

/-- The reducible orbits form a closed set, so the irreducible ones form an open set. -/
theorem isClosed_reducibleOrbits : IsClosed (reducibleOrbits P₁ P₂ r) := by
  refine isClosed_image_gaugeOrbit P₁ P₂ r (fun u _ hc ↦ (spinor_smul_eq_zero_iff u _).2 hc) ?_
  convert (isClosed_singleton (x := 0)).preimage
    (continuous_ofContMDiffSection_spinor P₁ P₂ r) using 1
  ext c
  exact ((P₂.ofContMDiffSection_injective r).eq_iff' (map_zero _)).symm

/-- Constraints on the values of the spinor at points are closed conditions on the gauge orbit in
the `H^r` topology, for `dim X < 2 r`: then `H^r` sections are continuous. -/
theorem isClosed_spinorValueOrbits (hr : finrank ℝ E < 2 * r) {J : Type*} (x : J → X)
    (K : ∀ i, Submodule ℂ (s.halfSpinorBundle o hQ b ρ hρ 1 (x i))) :
    IsClosed (spinorValueOrbits P₁ P₂ r x K) := by
  refine isClosed_image_gaugeOrbit P₁ P₂ r (smul_mem_setOf_spinor_mem x K) ?_
  simp only [Set.ofPred_forall, Set.preimage_iInter]
  refine isClosed_iInter fun i ↦ (K i).isClosed_of_finiteDimensional.preimage ?_
  have h := (P₂.continuous_totalSpace_continuousSection hr).comp
    ((continuous_ofContMDiffSection_spinor P₁ P₂ r).prodMk (continuous_const (y := x i)))
  refine (FiberBundle.totalSpaceMk_isInducing (o.HalfSpinModel hQ b ρ hρ 1) _
    (x i)).continuous_iff.2 (h.congr fun c ↦ ?_)
  simp only [Function.comp_apply, SquareChartPartition.continuousSection_ofContMDiffSection]

end Orbits

/-! ### Orbits of solutions -/

section Solutions

variable [FiniteDimensional ℝ E] [T2Space X] [SigmaCompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X ↦ TangentSpace 𝓘(ℝ, E) x)]
  [ContinuousFiberNorm E (fun x : X ↦ TangentSpace 𝓘(ℝ, E) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ E)]
  {s : SpinCStructure E (fun x : X ↦ TangentSpace 𝓘(ℝ, E) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, E) IC]
  {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, E) ((E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) X x)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, E) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle 𝓘(ℝ, E) X x)
  (r : ℝ)
  (hs : ContMDiff (𝓘(ℝ, E).prod IC) (𝓘(ℝ, E).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {cov : CovariantDerivative 𝓘(ℝ, E) E (fun x : X ↦ TangentSpace 𝓘(ℝ, E) x)}
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  -- Elaborating `cov` last keeps the norm of the model `E` from being chosen for the fibres.
  (hcov : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ, E)) (F := E)
    (V := fun x : X ↦ TangentSpace 𝓘(ℝ, E) x) (by exact cov))
  (η : SmoothForm 𝓘(ℝ, E) X ℝ 2)

/-- **The gauge orbits of solutions** of the Seiberg–Witten equations with perturbation `η`, as a
subset of the space of gauge orbits of smooth configurations with the `H^r` topology. As a set it is
the solution quotient `TauCeti.SpinCStructure.MonopoleModuli`
(`TauCeti.SpinCStructure.monopoleModuliEquivSolutionOrbits`). -/
def solutionOrbits : Set (GaugeOrbitSpace P₁ P₂ r) :=
  gaugeOrbit P₁ P₂ r '' {c | c.IsSolution hs hcov η}

variable {hs hcov η}

@[simp]
theorem gaugeOrbit_mem_solutionOrbits {c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)} :
    gaugeOrbit P₁ P₂ r c ∈ solutionOrbits P₁ P₂ r hs hcov η ↔ c.IsSolution hs hcov η :=
  gaugeOrbit_mem_image_iff P₁ P₂ r fun u _ hc ↦
    (MonopoleConfiguration.isSolution_smul_iff u).2 hc

/-- Off the wall there are no reducible solutions. -/
theorem disjoint_solutionOrbits_reducibleOrbits
    {om : Manifold.Orientation 𝓘(ℝ, E) X (Fin (2 + 2))}
    (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
    (h : η ∉ s.reducibleWall om) :
    Disjoint (solutionOrbits P₁ P₂ r hs hcov η) (reducibleOrbits P₁ P₂ r) := by
  refine Set.disjoint_left.2 fun β hβ hβ' ↦ ?_
  obtain ⟨c, rfl⟩ := gaugeOrbit_surjective P₁ P₂ r β
  exact ((gaugeOrbit_mem_solutionOrbits P₁ P₂ r).1 hβ).spinor_ne_zero hom h
    ((gaugeOrbit_mem_reducibleOrbits P₁ P₂ r).1 hβ')

variable (hs hcov η) in
/-- The inclusion of the solutions into the configurations with the `H^r` topology, as a
gauge-equivariant map. -/
private def solutionsInclusion :
    monopoleSolutions o hQ b ρ hρ hs hcov η →[C^∞⟮𝓘(ℝ, E), X; 𝓡 1, Circle⟯]
      MonopoleConfiguration.WithSobolevTopology P₁ P₂ r where
  toFun c := MonopoleConfiguration.withSobolevTopologyEquiv P₁ P₂ r c.val
  map_smul' u c := MonopoleConfiguration.withSobolevTopologyEquiv_smul P₁ P₂ r u c.val

private theorem range_orbitRelQuotientMap_solutionsInclusion :
    Set.range (solutionsInclusion P₁ P₂ r hs hcov η).orbitRelQuotientMap =
      solutionOrbits P₁ P₂ r hs hcov η := by
  rw [MulActionHom.range_orbitRelQuotientMap, ← Set.range_comp]
  ext β
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c.val, mem_monopoleSolutions.1 c.property, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, mem_monopoleSolutions.2 hc⟩, rfl⟩

variable (hcov η) in
/-- The solution quotient is the set of gauge orbits of solutions. -/
def monopoleModuliEquivSolutionOrbits :
    MonopoleModuli o hQ b ρ hρ hs hcov η ≃ solutionOrbits P₁ P₂ r hs hcov η :=
  (Equiv.ofInjective _ ((solutionsInclusion P₁ P₂ r hs hcov η).orbitRelQuotientMap_injective
    ((MonopoleConfiguration.withSobolevTopologyEquiv P₁ P₂ r).injective.comp
      Subtype.val_injective) Function.surjective_id)).trans
    (Set.equivOfEq (range_orbitRelQuotientMap_solutionsInclusion P₁ P₂ r))

@[simp]
theorem coe_monopoleModuliEquivSolutionOrbits_mk
    (c : monopoleSolutions o hQ b ρ hρ hs hcov η) :
    (monopoleModuliEquivSolutionOrbits P₁ P₂ r hcov η (Quotient.mk _ c) :
      GaugeOrbitSpace P₁ P₂ r) = gaugeOrbit P₁ P₂ r c.val := by
  rw [monopoleModuliEquivSolutionOrbits, Equiv.trans_apply, Set.equivOfEq_apply,
    Equiv.ofInjective_apply]
  exact MulActionHom.orbitRelQuotientMap_mk (solutionsInclusion P₁ P₂ r hs hcov η) c

end Solutions

/-! ### The space of gauge orbits is Hausdorff -/

section Hausdorff

open MonopoleConfiguration

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  {F : Type*} {N : X → Type*} [TopologicalSpace (TotalSpace F N)]
  [∀ x, NormedAddCommGroup (N x)] [∀ x, InnerProductSpace ℝ (N x)]
  {s : SpinCStructure F N 4} [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- The real inner product on the model of the positive half-spinors is the real part of the complex
one. -/
local instance instInnerProductSpaceRealHalfSpinModelHausdorff :
    InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ 1) :=
  InnerProductSpace.complexToReal

variable {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  {r : ℝ}

/-- **The space of gauge orbits is Hausdorff** in the `H^r` topology, for `dim X < 2 r` and `X`
connected: the gauge group of class `H^(r + 1)` acts properly on the configurations of class `H^r`,
and smooth configurations in one of its orbits are related by a smooth gauge transformation. -/
theorem t2Space_gaugeOrbitSpace (hr : finrank ℝ (CoordinateSpace n) < 2 * r) :
    T2Space (GaugeOrbitSpace P₁ P₂ r) := by
  rcases isEmpty_or_nonempty (s.MonopoleConfiguration o hQ b ρ hρ I₀) with hE | ⟨⟨c₀⟩⟩
  · have : IsEmpty (GaugeOrbitSpace P₁ P₂ r) := ⟨fun β ↦
      hE.elim (gaugeOrbit_surjective P₁ P₂ r β).choose⟩
    infer_instance
  have : Fact (finrank ℝ (CoordinateSpace n) < 2 * r) := ⟨hr⟩
  obtain ⟨_, ⟨A⟩⟩ := exists_squareChartPartition (I := I₀) (F := ℝ →L[ℝ] ℝ)
    (V := fun x : X ↦ Trivial X ℝ x →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨_, ⟨B⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := (CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
    (V := fun x : X ↦ (TangentSpace I₀ x →L[ℝ] Trivial X ℝ x) →L[ℝ] DensityBundle I₀ X x)
  let T (c : s.MonopoleConfiguration o hQ b ρ hρ I₀) : B.sobolevSpace r × P₂.sobolevSpace r :=
    (P₁.sobolevOneFormEquiv B r (sobolevCoordinates P₁ P₂ r c₀.connection c).1,
      (sobolevCoordinates P₁ P₂ r c₀.connection c).2)
  let proj : B.sobolevSpace r × P₂.sobolevSpace r →
      MulAction.orbitRel.Quotient (SeibergWitten.SobolevGaugeGroup A r) _ := Quotient.mk _
  have hT : Continuous fun c ↦ proj (T ((withSobolevTopologyEquiv P₁ P₂ r).symm c)) :=
    continuous_quotient_mk'.comp <|
      ((P₁.sobolevOneFormEquiv B r).prodCongr (.refl ℝ (P₂.sobolevSpace r))).continuous.comp
        (isInducing_sobolevCoordinates P₁ P₂ r c₀.connection).continuous
  have hq (u : C^∞⟮I₀, X; 𝓡 1, Circle⟯) (c) : proj (T (u • c)) = proj (T c) :=
    Quotient.sound (MulAction.orbitRel_apply.2 ⟨SeibergWitten.SobolevGaugeGroup.ofSmooth A r u, by
      dsimp only
      rw [SeibergWitten.SobolevGaugeGroup.ofSmooth_smul]
      exact sobolevCircleTransform_sobolevCoordinates P₁ P₂ B r _ u c⟩)
  let φ := MulAction.orbitRelQuotientLift
    (fun c ↦ proj (T ((withSobolevTopologyEquiv P₁ P₂ r).symm c))) fun u c ↦ by
      rw [withSobolevTopologyEquiv_symm_smul, hq]
  have hφ (c) : φ (gaugeOrbit P₁ P₂ r c) = proj (T c) := by
    simp only [φ, orbitRelQuotientLift_gaugeOrbit, Equiv.symm_apply_apply]
  refine T2Space.of_injective_continuous (f := φ) (fun β β' h ↦ ?_) ?_
  · obtain ⟨c, rfl⟩ := gaugeOrbit_surjective P₁ P₂ r β
    obtain ⟨c', rfl⟩ := gaugeOrbit_surjective P₁ P₂ r β'
    rw [hφ, hφ] at h
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact h)
    obtain ⟨v, f, rfl⟩ := g.exists_eq_ofSmooth_mul_exp
    -- The transformation `e^{i f}` carries `c'` to the smooth configuration `v⁻¹ • c`.
    have hf : SeibergWitten.sobolevGaugeTransform A B P₂ hr f (T c') = T (v⁻¹ • c) := by
      refine .trans ?_ (sobolevCircleTransform_sobolevCoordinates P₁ P₂ B r _ v⁻¹ c)
      rw [← SeibergWitten.SobolevGaugeGroup.ofSmooth_smul (A := A),
        ← SeibergWitten.SobolevGaugeGroup.exp_smul, map_inv, eq_inv_smul_iff, ← mul_smul]
      exact hg
    obtain ⟨u, hu⟩ := exists_smul_eq_of_sobolevGaugeTransform_eq P₁ P₂ A B hr _ hf
    rw [← gaugeOrbit_smul P₁ P₂ r v⁻¹ c, ← hu, gaugeOrbit_smul]
  · refine (isOpenQuotientMap_gaugeOrbit P₁ P₂ r).continuous_comp_iff.1 (hT.congr fun c ↦ ?_)
    exact (hφ _).symm

end Hausdorff

end TauCeti.SpinCStructure
