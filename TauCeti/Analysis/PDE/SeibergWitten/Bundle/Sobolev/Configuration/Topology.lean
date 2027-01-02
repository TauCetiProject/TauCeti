/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.ComplexModule
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BesselPotential.Separable
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Basic

/-!
# The Sobolev topology on smooth Seiberg–Witten configurations

Let `s` be a smooth `Spinᶜ` structure of rank four over a compact manifold `X`. A smooth
configuration `(A, ψ)` consists of a connection form `A` on the determinant circle bundle and a
smooth positive spinor `ψ`. After a choice of a reference connection `A₀` there is a unique real
one-form `θ` with `A = A₀ + π^* (i θ)` (`TauCeti.PrincipalBundle.relativeOneForm`). This file gives
the set of smooth configurations the topology induced by the classes of `θ` and `ψ` in the Sobolev
spaces `H^r`. A different reference connection translates `θ`, so the topology does not depend on
`A₀`.

The gauge group `C^∞(X, U(1))` acts by `u • (A, ψ) = (A - 2 u⁻¹ du, u ψ)`. In the `H^r`
coordinates this is multiplication of the spinor by `u`, a differential operator of order zero, and
a translation of `θ`. So each gauge transformation is continuous in the `H^r` topology.

The Sobolev spaces are those of two square chart partitions `P₁` and `P₂`, for one-forms and for
positive spinors. The space is not complete: it consists of smooth configurations only.

## Main definitions

* `TauCeti.SpinCStructure.MonopoleConfiguration.WithSobolevTopology`: the smooth configurations with
  the `H^r` topology. It is second countable and the gauge group acts on it by homeomorphisms.
* `TauCeti.SpinCStructure.MonopoleConfiguration.sobolevCoordinates`: the `H^r` classes of `θ`
  and `ψ`.

## Main results

* `TauCeti.SpinCStructure.MonopoleConfiguration.exists_sobolevCoordinates_eq`: every pair of a
  smooth one-form and a smooth spinor gives the coordinates of a configuration.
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

namespace MonopoleConfiguration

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

/-- The constructor of `WithSobolevTopology` is the bijection `withSobolevTopologyEquiv`. This is
not a simp lemma: it would rewrite the left-hand sides of the lemmas generated for the constructor.
-/
theorem toWithSobolevTopology_eq (c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)) :
    (.toWithSobolevTopology c : WithSobolevTopology P₁ P₂ r) = withSobolevTopologyEquiv P₁ P₂ r c :=
  (rfl)

variable {P₁ P₂ r} in
/-- The projection of `WithSobolevTopology` is the inverse of `withSobolevTopologyEquiv`. -/
@[simp]
theorem ofWithSobolevTopology_eq (c : WithSobolevTopology P₁ P₂ r) :
    c.ofWithSobolevTopology = (withSobolevTopologyEquiv P₁ P₂ r).symm c :=
  (rfl)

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
  (P₁.ofContMDiffSection r
      (SmoothBundleForm.toContMDiffSection (relativeOneForm A₀ c.connection)),
    P₂.ofContMDiffSection r c.spinor)

@[simp]
theorem sobolevCoordinates_fst (A₀ : s.DetConnection 𝓘(ℝ, E))
    (c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)) :
    (sobolevCoordinates P₁ P₂ r A₀ c).1 = P₁.ofContMDiffSection r
      (SmoothBundleForm.toContMDiffSection (relativeOneForm A₀ c.connection)) :=
  (rfl)

@[simp]
theorem sobolevCoordinates_snd (A₀ : s.DetConnection 𝓘(ℝ, E))
    (c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)) :
    (sobolevCoordinates P₁ P₂ r A₀ c).2 = P₂.ofContMDiffSection r c.spinor :=
  (rfl)

/-- A smooth configuration is determined by its `H^r` coordinates. -/
theorem sobolevCoordinates_injective (A₀ : s.DetConnection 𝓘(ℝ, E)) :
    Function.Injective (sobolevCoordinates P₁ P₂ r A₀ :
      s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E) → _) := fun c c' h ↦ by
  rw [Prod.ext_iff, sobolevCoordinates_fst, sobolevCoordinates_fst, sobolevCoordinates_snd,
    sobolevCoordinates_snd] at h
  have h₁ := SmoothBundleForm.toContMDiffSection_injective
    (P₁.ofContMDiffSection_injective r h.1)
  refine MonopoleConfiguration.ext (Subtype.ext ?_) (P₂.ofContMDiffSection_injective r h.2)
  rw [coe_eq_add_mpullback_relativeOneForm (A₀ := A₀) (A := c.connection), h₁,
    ← coe_eq_add_mpullback_relativeOneForm]

/-- Every pair of a smooth one-form and a smooth spinor is the pair of coordinates of a smooth
configuration. -/
theorem exists_sobolevCoordinates_eq (A₀ : s.DetConnection 𝓘(ℝ, E))
    (θ : Cₛ^∞⟮𝓘(ℝ, E); E [⋀^Fin 1]→L[ℝ] ℝ,
      fun x : X ↦ TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x⟯)
    (ψ : Cₛ^∞⟮𝓘(ℝ, E); o.HalfSpinModel hQ b ρ hρ 1, s.halfSpinorBundle o hQ b ρ hρ 1⟯) :
    ∃ c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E),
      sobolevCoordinates P₁ P₂ r A₀ c =
        (P₁.ofContMDiffSection r θ, P₂.ofContMDiffSection r ψ) := by
  obtain ⟨θ, rfl⟩ :=
    (SmoothBundleForm.toContMDiffSectionEquiv 𝓘(ℝ, E) ℝ (Trivial X ℝ) 1).surjective θ
  refine ⟨⟨⟨_, mem_connectionForms_iff.2 (A₀.isConnectionForm.add_mpullback_proj
    (SmoothForm.mapCoeff realToCircleLieAlgebra θ))⟩, ψ⟩, Prod.ext ?_ (sobolevCoordinates_snd ..)⟩
  rw [sobolevCoordinates_fst, relativeOneForm_eq_iff.2 rfl,
    SmoothBundleForm.toContMDiffSectionEquiv_apply]

/-- Changing the reference connection translates the `H^r` coordinates. -/
theorem sobolevCoordinates_eq_add (A₀ A₁ : s.DetConnection 𝓘(ℝ, E))
    (c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)) :
    sobolevCoordinates P₁ P₂ r A₀ c = sobolevCoordinates P₁ P₂ r A₁ c +
      (P₁.ofContMDiffSection r
        (SmoothBundleForm.toContMDiffSection (relativeOneForm A₀ A₁)), 0) := by
  refine Prod.ext ?_ (by simp)
  rw [Prod.fst_add, sobolevCoordinates_fst, sobolevCoordinates_fst,
    ← relativeOneForm_add_relativeOneForm A₀ A₁ c.connection,
    add_comm (relativeOneForm A₀ A₁), SmoothBundleForm.add_toContMDiffSection, map_add]

/-- A gauge transformation acts on the `H^r` coordinates by a continuous affine map. -/
private theorem exists_continuous_comp_sobolevCoordinates (A₀ : s.DetConnection 𝓘(ℝ, E)) (u : 𝒢) :
    ∃ T : P₁.sobolevSpace r × P₂.sobolevSpace r → P₁.sobolevSpace r × P₂.sobolevSpace r,
      Continuous T ∧ ∀ c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E),
        sobolevCoordinates P₁ P₂ r A₀ (u • c) = T (sobolevCoordinates P₁ P₂ r A₀ c) := by
  -- Multiplication of spinors by `u`, a differential operator of order zero.
  let v : C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ, ℂ), ℂ⟯ := ⟨fun x ↦ u x, u.contMDiff_coe_circle⟩
  have hD := restrictScalars_mem_differentialOperators_of_complex
    (Algebra.lsmul_mem_differentialOperators_zero (R := ℂ)
      (M := Cₛ^∞⟮𝓘(ℝ, E); o.HalfSpinModel hQ b ρ hρ 1, s.halfSpinorBundle o hQ b ρ hρ 1⟯) v)
  have hD_apply (c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)) :
      (u • c).spinor = (Algebra.lsmul ℂ ℂ _ v).restrictScalars ℝ c.spinor :=
    ContMDiffSection.ext fun x ↦ by
      rw [spinor_smul_apply, LinearMap.restrictScalars_apply, Algebra.lsmul_coe,
        ContMDiffSection.smul_apply_of_normedAlgebra, ContMDiffMap.coeFn_mk]
  refine ⟨fun w ↦ (w.1 + P₁.ofContMDiffSection r
      (SmoothBundleForm.toContMDiffSection ((-2 : ℝ) • u.circleLogDeriv)),
    P₂.sobolevDifferentialOperatorCLM P₂ hD (by simp) w.2), by fun_prop, fun c ↦ Prod.ext ?_ ?_⟩
  · simp only [sobolevCoordinates_fst, relativeOneForm_connection_smul,
      SmoothBundleForm.add_toContMDiffSection, map_add]
  · simp only [sobolevCoordinates_snd, hD_apply,
      SquareChartPartition.sobolevDifferentialOperatorCLM_ofContMDiffSection]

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
  have h : sobolevCoordinates P₁ P₂ r A₀ ∘ (withSobolevTopologyEquiv P₁ P₂ r).symm =
      Homeomorph.addRight _ ∘
        sobolevCoordinates P₁ P₂ r A₁ ∘ (withSobolevTopologyEquiv P₁ P₂ r).symm :=
    funext fun c ↦ sobolevCoordinates_eq_add P₁ P₂ r A₀ A₁ _
  rw [h, ← induced_compose, (Homeomorph.addRight _).isInducing.eq_induced.symm]

/-- Convergence in the `H^r` topology is convergence of the coordinates in `H^r`. -/
theorem tendsto_withSobolevTopologyEquiv_iff {J : Type*} {l : Filter J}
    {c : J → s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)}
    {c₀ : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, E)} :
    Tendsto (fun j ↦ withSobolevTopologyEquiv P₁ P₂ r (c j)) l
        (𝓝 (withSobolevTopologyEquiv P₁ P₂ r c₀)) ↔
      Tendsto (fun j ↦ P₁.ofContMDiffSection r
        (SmoothBundleForm.toContMDiffSection
          (relativeOneForm c₀.connection (c j).connection))) l (𝓝 0) ∧
      Tendsto (fun j ↦ P₂.ofContMDiffSection r (c j).spinor) l
        (𝓝 (P₂.ofContMDiffSection r c₀.spinor)) := by
  rw [(isInducing_sobolevCoordinates P₁ P₂ r c₀.connection).tendsto_nhds_iff, Prod.tendsto_iff]
  simp only [Function.comp_def, Equiv.symm_apply_apply, sobolevCoordinates_fst,
    sobolevCoordinates_snd, relativeOneForm_self, SmoothBundleForm.zero_toContMDiffSection,
    map_zero]

/-- The spinor depends continuously, in `H^r`, on the configuration. -/
theorem continuous_ofContMDiffSection_spinor :
    Continuous fun c : WithSobolevTopology P₁ P₂ r ↦
      P₂.ofContMDiffSection r ((withSobolevTopologyEquiv P₁ P₂ r).symm c).spinor :=
  continuous_iff_continuousAt.2 fun c ↦ ((continuous_snd.comp (isInducing_sobolevCoordinates P₁ P₂ r
    ((withSobolevTopologyEquiv P₁ P₂ r).symm c).connection).continuous).congr fun _ ↦
      sobolevCoordinates_snd P₁ P₂ r _ _).continuousAt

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
