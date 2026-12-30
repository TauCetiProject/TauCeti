/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Circle
import TauCeti.Geometry.Manifold.VectorBundle.Section.ComplexModule
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Separable
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Basic

/-!
# The Sobolev topology on smooth Seiberg–Witten configurations

Let `s` be a smooth `Spinᶜ` structure of rank four over a compact manifold `X`. A smooth
configuration `(A, ψ)` consists of a connection form `A` on the determinant circle bundle and a
smooth positive spinor `ψ`. After a choice of a reference connection `A₀` there is a unique real
one-form `θ` with `A = A₀ + π^* (i θ)`. This file gives the set of smooth configurations the
topology induced by the classes of `θ` and `ψ` in the Sobolev spaces `H^r`. A different reference
connection translates `θ`, so the topology does not depend on `A₀`.

The gauge group `C^∞(X, U(1))` acts by `u • (A, ψ) = (A - 2 u⁻¹ du, u ψ)`. In the `H^r`
coordinates this is multiplication of the spinor by `u`, a differential operator of order zero, and
a translation of `θ`. So each gauge transformation is continuous in the `H^r` topology.

The Sobolev spaces are those of two square chart partitions `P₁` and `P₂`, for one-forms and for
positive spinors. The space is not complete: it consists of smooth configurations only.

## Main definitions

* `TauCeti.SpinCStructure.MonopoleConfiguration.relativeOneForm`: the one-form `θ` of a
  configuration relative to a reference connection.
* `TauCeti.SpinCStructure.MonopoleConfiguration.WithSobolevTopology`: the smooth configurations with
  the `H^r` topology. It is second countable and the gauge group acts on it by homeomorphisms.

## Main results

* `TauCeti.SpinCStructure.MonopoleConfiguration.isInducing_sobolevCoordinates`: the topology is
  induced by the `H^r` classes of `θ` and `ψ`, for every reference connection.
* `TauCeti.SpinCStructure.MonopoleConfiguration.tendsto_withSobolevTopologyEquiv_iff`: convergence
  in the `H^r` topology.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type*} {N : X → Type*} [TopologicalSpace (TotalSpace F N)]
  [∀ x, NormedAddCommGroup (N x)] [∀ x, InnerProductSpace ℝ (N x)]
  {s : SpinCStructure F N 4} [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, E) IC]

local notation "𝒢" => C^∞⟮𝓘(ℝ, E), X; 𝓡 1, Circle⟯

/-- The basic one-form `π^* (i θ)` on the determinant circle bundle. -/
local notation "lift" => fun θ : SmoothForm 𝓘(ℝ, E) X ℝ 1 ↦
  SmoothForm.mpullback _
    (ManifoldTotalSpace.contMDiff_proj ∞ Circle (spinCDetCircleBundle 4 hpos s.P) 𝓘(ℝ, E) (𝓡 1))
    (SmoothForm.mapCoeff realToCircleLieAlgebra θ)

namespace MonopoleConfiguration

/-! ### The connection as a one-form -/

/-- The real one-form `θ` with `A = A₀ + π^* (i θ)`, for a configuration `(A, ψ)` and a reference
connection `A₀` on the determinant circle bundle. -/
def relativeOneForm (A₀ : s.DetConnection 𝓘(ℝ, E))
    (c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)) : SmoothForm 𝓘(ℝ, E) X ℝ 1 :=
  (A₀.isConnectionForm.existsUnique_eq_add_mpullback_proj_mapCoeff
    c.connection.isConnectionForm).choose

/-- The one-form of `A` relative to `A₀` is characterized by `A = A₀ + π^* (i θ)`. -/
theorem relativeOneForm_eq_iff {A₀ : s.DetConnection 𝓘(ℝ, E)}
    {c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)} {θ : SmoothForm 𝓘(ℝ, E) X ℝ 1} :
    c.relativeOneForm A₀ = θ ↔ c.connection.val = A₀.val + lift θ := by
  have h := A₀.isConnectionForm.existsUnique_eq_add_mpullback_proj_mapCoeff
    c.connection.isConnectionForm
  exact ⟨fun hθ ↦ hθ ▸ h.choose_spec.1, fun hθ ↦ (h.choose_spec.2 θ hθ).symm⟩

/-- The connection of `c` is `A₀ + π^* (i θ)` for `θ` its one-form relative to `A₀`. -/
theorem coe_connection_eq_add (A₀ : s.DetConnection 𝓘(ℝ, E))
    (c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)) :
    c.connection.val = A₀.val + lift (c.relativeOneForm A₀) :=
  relativeOneForm_eq_iff.1 rfl

/-- If the connections of `c` and `c'` differ by `π^* (i θ)`, their one-forms relative to any
reference connection differ by `θ`. -/
theorem relativeOneForm_eq_add {A₀ : s.DetConnection 𝓘(ℝ, E)}
    {c c' : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)} {θ : SmoothForm 𝓘(ℝ, E) X ℝ 1}
    (h : c'.connection.val = c.connection.val + lift θ) :
    c'.relativeOneForm A₀ = c.relativeOneForm A₀ + θ := by
  rw [relativeOneForm_eq_iff, h, coe_connection_eq_add A₀ c]
  simp only [map_add, add_assoc]

/-- Changing the reference connection translates the one-form of a configuration. -/
theorem relativeOneForm_eq_add_relativeOneForm (A₀ : s.DetConnection 𝓘(ℝ, E))
    (c c' : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)) :
    c'.relativeOneForm A₀ = c.relativeOneForm A₀ + c'.relativeOneForm c.connection :=
  relativeOneForm_eq_add (coe_connection_eq_add c.connection c')

/-- A gauge transformation `u` changes the one-form of a configuration by `-2 λ_u`, where
`u⁻¹ du = i λ_u`. -/
@[simp]
theorem relativeOneForm_smul (A₀ : s.DetConnection 𝓘(ℝ, E)) (u : 𝒢)
    (c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)) :
    (u • c).relativeOneForm A₀ = c.relativeOneForm A₀ + (-2 : ℝ) • u.circleLogDeriv :=
  relativeOneForm_eq_add (coe_connection_smul u c)

/-! ### The Sobolev topology -/

variable [FiniteDimensional ℝ E]
  {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, E) ((E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) X x)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, E) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle 𝓘(ℝ, E) X x)
  (r : ℝ)

/-- The smooth configurations `(A, ψ)`, with the **`H^r` topology** given by the square chart
partitions `P₁` and `P₂` for one-forms and positive spinors. It is induced by the classes in `H^r`
of `A - A₀` and `ψ`, for any reference connection `A₀`
(`TauCeti.SpinCStructure.MonopoleConfiguration.isInducing_sobolevCoordinates`). The configurations
are smooth: this is not the space of configurations of class `H^r`. -/
structure WithSobolevTopology (_ : SquareChartPartition κ₁ 𝓘(ℝ, E) ((E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
      fun x : X ↦ (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
        DensityBundle 𝓘(ℝ, E) X x)
    (_ : SquareChartPartition κ₂ 𝓘(ℝ, E) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
      fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle 𝓘(ℝ, E) X x)
    (_ : ℝ) where
  /-- The configuration `c`, with the `H^r` topology. -/
  toWithSobolevTopology ::
  /-- The underlying configuration. -/
  ofWithSobolevTopology : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)

/-- The bijection from configurations to configurations with the `H^r` topology. -/
def withSobolevTopologyEquiv :
    s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E) ≃ WithSobolevTopology P₁ P₂ r where
  toFun := .toWithSobolevTopology
  invFun := WithSobolevTopology.ofWithSobolevTopology
  left_inv _ := rfl
  right_inv _ := rfl

/-- The gauge action on configurations with the `H^r` topology. -/
instance : MulAction 𝒢 (WithSobolevTopology P₁ P₂ r) :=
  (withSobolevTopologyEquiv P₁ P₂ r).symm.mulAction 𝒢

@[simp]
theorem withSobolevTopologyEquiv_smul (u : 𝒢) (c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)) :
    withSobolevTopologyEquiv P₁ P₂ r (u • c) = u • withSobolevTopologyEquiv P₁ P₂ r c :=
  (rfl)

@[simp]
theorem withSobolevTopologyEquiv_symm_smul (u : 𝒢) (c : WithSobolevTopology P₁ P₂ r) :
    (withSobolevTopologyEquiv P₁ P₂ r).symm (u • c) =
      u • (withSobolevTopologyEquiv P₁ P₂ r).symm c :=
  (rfl)

variable [MeasurableSpace E] [BorelSpace E] [T2Space X] [CompactSpace X]

/-- The classes in `H^r` of the one-form of `A` relative to `A₀` and of the spinor `ψ`, for a
configuration `(A, ψ)`. -/
def sobolevCoordinates (A₀ : s.DetConnection 𝓘(ℝ, E))
    (c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)) : P₁.sobolevSpace r × P₂.sobolevSpace r :=
  (P₁.ofContMDiffSection r (SmoothBundleForm.toContMDiffSection (c.relativeOneForm A₀)),
    P₂.ofContMDiffSection r c.spinor)

/-- Changing the reference connection translates the `H^r` coordinates. -/
theorem sobolevCoordinates_eq_add (A₀ : s.DetConnection 𝓘(ℝ, E))
    (c c' : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)) :
    sobolevCoordinates P₁ P₂ r A₀ c' = sobolevCoordinates P₁ P₂ r c.connection c' +
      (P₁.ofContMDiffSection r
        (SmoothBundleForm.toContMDiffSection (c.relativeOneForm A₀)), 0) := by
  refine Prod.ext ?_ (add_zero _).symm
  simp only [sobolevCoordinates, Prod.fst_add]
  rw [relativeOneForm_eq_add_relativeOneForm A₀ c c', add_comm (c.relativeOneForm A₀),
    SmoothBundleForm.add_toContMDiffSection, map_add]

/-- A gauge transformation acts on the `H^r` coordinates by a continuous affine map. -/
private theorem exists_continuous_comp_sobolevCoordinates (A₀ : s.DetConnection 𝓘(ℝ, E)) (u : 𝒢) :
    ∃ T : P₁.sobolevSpace r × P₂.sobolevSpace r → P₁.sobolevSpace r × P₂.sobolevSpace r,
      Continuous T ∧ ∀ c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E),
        sobolevCoordinates P₁ P₂ r A₀ (u • c) = T (sobolevCoordinates P₁ P₂ r A₀ c) := by
  -- Multiplication of spinors by `u`, a differential operator of order zero.
  let v : C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ, ℂ), ℂ⟯ := ⟨fun x ↦ u x, u.contMDiff_coe_circle⟩
  let D : Cₛ^∞⟮𝓘(ℝ, E); o.HalfSpinModel hQ b ρ hρ 1, s.halfSpinorBundle o hQ b ρ hρ 1⟯ →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, E); o.HalfSpinModel hQ b ρ hρ 1, s.halfSpinorBundle o hQ b ρ hρ 1⟯ :=
    { toFun := fun σ ↦ v • σ
      map_add' := smul_add v
      map_smul' := fun a σ ↦ ContMDiffSection.ext fun x ↦ smul_comm (v x) a (σ x) }
  have hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), X; ℝ⟯ _ _ 0 :=
    mem_differentialOperators_zero_iff.2 fun f σ ↦
      ContMDiffSection.ext fun x ↦ by
        change v x • (f • σ) x = (f • v • σ) x
        rw [ContMDiffSection.coe_smul_contMDiffMap, ContMDiffSection.coe_smul_contMDiffMap]
        exact smul_comm (v x) (f x) (σ x)
  refine ⟨fun w ↦ (w.1 + P₁.ofContMDiffSection r
      (SmoothBundleForm.toContMDiffSection ((-2 : ℝ) • u.circleLogDeriv)),
    P₂.sobolevDifferentialOperatorCLM P₂ hD (by simp) w.2), by fun_prop, fun c ↦ Prod.ext ?_ ?_⟩
  · simp only [sobolevCoordinates, relativeOneForm_smul, SmoothBundleForm.add_toContMDiffSection,
      map_add]
  · simp only [sobolevCoordinates,
      SquareChartPartition.sobolevDifferentialOperatorCLM_ofContMDiffSection]
    exact congrArg _ (ContMDiffSection.ext fun x ↦ spinor_smul_apply u c x)

instance : TopologicalSpace (WithSobolevTopology P₁ P₂ r) :=
  ⨅ A₀ : s.DetConnection 𝓘(ℝ, E),
    .induced (sobolevCoordinates P₁ P₂ r A₀ ∘ (withSobolevTopologyEquiv P₁ P₂ r).symm) inferInstance

/-- The `H^r` topology is induced by the `H^r` classes of `A - A₀` and `ψ`, for every reference
connection `A₀`. -/
theorem isInducing_sobolevCoordinates (A₀ : s.DetConnection 𝓘(ℝ, E)) :
    Topology.IsInducing
      (sobolevCoordinates P₁ P₂ r A₀ ∘ (withSobolevTopologyEquiv P₁ P₂ r).symm) := by
  refine ⟨le_antisymm (iInf_le _ A₀) (le_iInf fun A₁ ↦ ?_)⟩
  -- The coordinates for `A₀` are a translate of those for `A₁`.
  let c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E) := ⟨A₁, 0⟩
  have h := funext (sobolevCoordinates_eq_add P₁ P₂ r A₀ c)
  have h' : sobolevCoordinates P₁ P₂ r A₀ ∘ (withSobolevTopologyEquiv P₁ P₂ r).symm =
      Homeomorph.addRight _ ∘
        sobolevCoordinates P₁ P₂ r A₁ ∘ (withSobolevTopologyEquiv P₁ P₂ r).symm :=
    funext fun c' ↦ congrFun h _
  rw [h', ← induced_compose, (Homeomorph.addRight _).isInducing.eq_induced.symm]

/-- Convergence in the `H^r` topology is convergence of the coordinates in `H^r`. -/
theorem tendsto_withSobolevTopologyEquiv_iff {J : Type*} {l : Filter J}
    {c : J → s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)}
    {c₀ : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)} :
    Tendsto (fun j ↦ withSobolevTopologyEquiv P₁ P₂ r (c j)) l
        (𝓝 (withSobolevTopologyEquiv P₁ P₂ r c₀)) ↔
      Tendsto (fun j ↦ P₁.ofContMDiffSection r
        (SmoothBundleForm.toContMDiffSection ((c j).relativeOneForm c₀.connection))) l (𝓝 0) ∧
      Tendsto (fun j ↦ P₂.ofContMDiffSection r (c j).spinor) l
        (𝓝 (P₂.ofContMDiffSection r c₀.spinor)) := by
  have h₀ : c₀.relativeOneForm c₀.connection = 0 := relativeOneForm_eq_iff.2 (by simp)
  have h₀' : P₁.ofContMDiffSection r
      (SmoothBundleForm.toContMDiffSection (c₀.relativeOneForm c₀.connection)) = 0 := by
    rw [h₀, SmoothBundleForm.zero_toContMDiffSection, map_zero]
  rw [(isInducing_sobolevCoordinates P₁ P₂ r c₀.connection).tendsto_nhds_iff, Prod.tendsto_iff]
  simp only [Function.comp_def, Equiv.symm_apply_apply, sobolevCoordinates, h₀']

/-- The spinor depends continuously, in `H^r`, on the configuration. -/
theorem continuous_ofContMDiffSection_spinor :
    Continuous fun c : WithSobolevTopology P₁ P₂ r ↦
      P₂.ofContMDiffSection r ((withSobolevTopologyEquiv P₁ P₂ r).symm c).spinor :=
  continuous_iff_continuousAt.2 fun c ↦ (continuous_snd.comp (isInducing_sobolevCoordinates P₁ P₂ r
    ((withSobolevTopologyEquiv P₁ P₂ r).symm c).connection).continuous).continuousAt

/-- Gauge transformations are continuous in the `H^r` topology. -/
instance : ContinuousConstSMul 𝒢 (WithSobolevTopology P₁ P₂ r) where
  continuous_const_smul u := continuous_iff_continuousAt.2 fun c ↦ by
    let A₀ := ((withSobolevTopologyEquiv P₁ P₂ r).symm c).connection
    have h := isInducing_sobolevCoordinates P₁ P₂ r A₀
    obtain ⟨T, hT, hTu⟩ := exists_continuous_comp_sobolevCoordinates P₁ P₂ r A₀ u
    refine (h.continuous_iff.2 ?_).continuousAt
    exact (hT.comp h.continuous).congr fun c ↦ (hTu _).symm

instance : SecondCountableTopology (WithSobolevTopology P₁ P₂ r) := by
  rcases isEmpty_or_nonempty (WithSobolevTopology P₁ P₂ r) with h | ⟨⟨c⟩⟩
  · infer_instance
  · exact (isInducing_sobolevCoordinates P₁ P₂ r
      ((withSobolevTopologyEquiv P₁ P₂ r).symm c).connection).secondCountableTopology

end MonopoleConfiguration

end TauCeti.SpinCStructure
