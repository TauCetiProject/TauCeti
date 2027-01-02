/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Elliptic
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.Properness
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Linearization
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.GaugeFixedLinearization.Continuity

/-!
# The regular perturbations of the Seiberg–Witten equations form an open set

Let `X` be a closed connected oriented Riemannian four-manifold with a smooth `Spinᶜ` structure `s`
whose positive half-spinors have complex dimension two. A smooth two-form `η` is called _regular_ if
at every smooth solution `(A, ψ)` of the equations `F_A⁺ = q(ψ) + η⁺`, `D_A ψ = 0` for the
Levi-Civita connection the gauge-fixed linearization

`ℒ (θ, φ) = (2 div θ♯ + Re⟪i ψ, φ⟫, d⁺θ - q'(ψ, φ), D_A⁺ φ + (i / 2) c(θ♯) ψ)`

is surjective on smooth sections. This file proves that the regular perturbations form an open set.
The topology is that of `H^t` on the self-dual part `η⁺`, for any `t > 2`; the statements are also
given for families `η l` which are continuous in the parameter `l` for this topology.

Regularity already excludes the wall of reducible solutions
(`TauCeti.SpinCStructure.reducibleWall`): at a reducible solution `ψ = 0` the first component
`2 div θ♯` of `ℒ` integrates to zero, so `ℒ` is never surjective there, and on a connected `X` every
perturbation on the wall has a reducible solution. This fact is not proved here. The statements
about the regular perturbations off the wall restate the openness results with the wall removed
explicitly, as the wall-free regular parameters are usually written; they are not stronger.

The proof combines two facts. Surjectivity of `ℒ` is a gauge-invariant condition on the
configuration, which is open in the `H^t` topology: surjectivity is open among operators between
Banach spaces, and `ℒ` depends continuously on the configuration for the operator norm
(`TauCeti.SpinCStructure.isOpen_setOf_surjective_gaugeFixedLinearizationSection`). By compactness, a
gauge-invariant open condition holds at all solutions for an open set of parameters
(`TauCeti.SpinCStructure.isOpen_setOf_forall_isSolution_mem`).

The same argument applies to bijectivity of `ℒ`, the nondegeneracy condition under which the
solutions are counted in expected dimension zero. The metric is fixed, and it is not proved here
that regular perturbations exist.

## Main definitions

* `TauCeti.SpinCStructure.regularPerturbations`: the set of regular perturbations.

## Main results

* `TauCeti.SpinCStructure.isOpen_setOf_mem_regularPerturbations`: for a continuous family of
  perturbations the regular parameters form an open set.
* `TauCeti.SpinCStructure.isOpen_setOf_mem_regularPerturbations_sdiff_reducibleWall`: the same with
  the wall removed explicitly.
* `TauCeti.SpinCStructure.exists_isOpen_preimage_eq_regularPerturbations_sdiff_reducibleWall`: the
  regular perturbations, with the wall removed explicitly, are given by an open condition on `η⁺` in
  `H^t`.
* `TauCeti.SpinCStructure.isOpen_setOf_forall_isSolution_bijective_gaugeFixedLinearizationSection`:
  the parameters with only nondegenerate solutions form an open set.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open scoped Manifold ContDiff

namespace TauCeti.SpinCStructure

open TwoFormModel Orientation.HalfSpinModel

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
  {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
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

variable {hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber)}

/-- The proof that the Levi-Civita connection is compatible with the metric. -/
local notation "hLC" => isMetricCompatible_leviCivitaConnection (M := X) I₀

variable (o hQ b ρ hρ hs) in
/-- **The regular perturbations**: the smooth two-forms `η` such that the gauge-fixed linearization
`ℒ` is surjective at every smooth solution of the Seiberg–Witten equations with perturbation `η`,
for the Levi-Civita connection.

The condition is imposed at all solutions, reducible ones included. Since `ℒ` is never surjective at
a reducible solution, whose first component `2 div θ♯` integrates to zero, on a connected `X` the
regular perturbations lie off `TauCeti.SpinCStructure.reducibleWall`; this is not proved here. -/
def regularPerturbations : Set (SmoothForm I₀ X ℝ 2) :=
  {η | ∀ c : s.MonopoleConfiguration o hQ b ρ hρ I₀, c.IsSolution hs hLC η →
    Function.Surjective
      (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor)}

/-- A perturbation is regular when `ℒ` is surjective at all of its solutions. -/
theorem mem_regularPerturbations {η : SmoothForm I₀ X ℝ 2} :
    η ∈ s.regularPerturbations o hQ b ρ hρ hs ↔
      ∀ c : s.MonopoleConfiguration o hQ b ρ hρ I₀, c.IsSolution hs hLC η →
        Function.Surjective
          (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor) :=
  Iff.rfl

/-! ### Openness -/

section Openness

variable [PathConnectedSpace X] {om : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}
  (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
  {κ₃ : Type*} [Fintype κ₃]
  (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, CoordinateSpace n) (selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  {Λ : Type*} [TopologicalSpace Λ] {t : ℝ}

include hom in
/-- A gauge-invariant condition on configurations which is open in the `H^t` topology, for all
square chart partitions and `dim X < 2 t`, holds at all solutions for an open set of parameters. -/
private theorem isOpen_setOf_forall_isSolution_of_forall
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (ht : 2 < t)
    {η : Λ → SmoothForm I₀ X ℝ 2} (hη : Continuous fun l ↦ P₃.ofContMDiffSection t
      (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection (η l))))
    {p : s.MonopoleConfiguration o hQ b ρ hρ I₀ → Prop}
    (hp : ∀ (u : C^∞⟮I₀, X; 𝓡 1, Circle⟯) (c), p c → p (u • c))
    (hpo : finrank ℝ (CoordinateSpace n) < 2 * t → ∀ {m₁ m₂ : ℕ}
      (P₁ : SquareChartPartition (Fin m₁) I₀ ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
        fun x : X ↦ (TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ] DensityBundle I₀ X x)
      (P₂ : SquareChartPartition (Fin m₂) I₀ (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
        fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle I₀ X x),
      IsOpen ((MonopoleConfiguration.withSobolevTopologyEquiv P₁ P₂ t).symm ⁻¹' {c | p c})) :
    IsOpen {l | ∀ c : s.MonopoleConfiguration o hQ b ρ hρ I₀, c.IsSolution hs hLC (η l) → p c} := by
  obtain ⟨_, ⟨P₁⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (V := fun x : X ↦ (TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨_, ⟨P₂⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    (V := fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle I₀ X x)
  have hdim : finrank ℝ (CoordinateSpace n) < 2 * t := by
    rw [← Fact.out (p := finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)),
      finrank_euclideanSpace_fin]
    push_cast
    linarith
  exact isOpen_setOf_forall_isSolution_mem (S := {c | p c}) hom P₁ P₂ P₃ h₂ ht (lt_add_one t) hη hp
    (hpo hdim P₁ P₂)

include hom in
/-- **The regular perturbations form an open set.** Let `X` be a closed connected four-manifold, and
let the self-dual parts of the smooth two-forms `η l` depend continuously on `l` in `H^t`, for
`2 < t`. Then the parameters `l` for which `η l` is regular form an open set. -/
theorem isOpen_setOf_mem_regularPerturbations
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (ht : 2 < t)
    {η : Λ → SmoothForm I₀ X ℝ 2} (hη : Continuous fun l ↦ P₃.ofContMDiffSection t
      (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection (η l)))) :
    IsOpen {l | η l ∈ s.regularPerturbations o hQ b ρ hρ hs} :=
  isOpen_setOf_forall_isSolution_of_forall hom P₃ h₂ ht hη
    (fun u c ↦ (surjective_gaugeFixedLinearizationSection_smul_iff hs u c).2)
    fun h _ _ P₁ P₂ ↦ isOpen_setOf_surjective_gaugeFixedLinearizationSection hs P₁ P₂ h

include hom in
/-- **The regular wall-free parameters form an open set**: in the situation of
`TauCeti.SpinCStructure.isOpen_setOf_mem_regularPerturbations`, the parameters `l` for which `η l`
is regular and off the wall of reducible solutions form an open set. Since regular perturbations
already lie off the wall, this restates that theorem with the wall removed explicitly. -/
theorem isOpen_setOf_mem_regularPerturbations_sdiff_reducibleWall
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (ht : 2 < t)
    {η : Λ → SmoothForm I₀ X ℝ 2} (hη : Continuous fun l ↦ P₃.ofContMDiffSection t
      (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection (η l)))) :
    IsOpen {l | η l ∈ s.regularPerturbations o hQ b ρ hρ hs \ s.reducibleWall om} := by
  -- A perturbation is off the wall when all its solutions have nonzero spinor.
  have h := isOpen_setOf_forall_isSolution_of_forall
    (p := fun c : s.MonopoleConfiguration o hQ b ρ hρ I₀ ↦ c.spinor ≠ 0) hom P₃ h₂ ht hη
    (fun u c hc ↦ (MonopoleConfiguration.spinor_smul_eq_zero_iff u c).not.2 hc)
    fun _ _ _ P₁ P₂ ↦ by
      convert (isClosed_singleton (x := 0)).isOpen_compl.preimage
        (MonopoleConfiguration.continuous_ofContMDiffSection_spinor P₁ P₂ t) using 1
      ext c
      exact ((P₂.ofContMDiffSection_injective t).ne_iff' (map_zero _)).symm
  have hw (l : Λ) : (∃ c : s.MonopoleConfiguration o hQ b ρ hρ I₀,
      c.IsSolution hs hLC (η l) ∧ c.spinor = 0) ↔ η l ∈ s.reducibleWall om :=
    exists_isSolution_and_spinor_eq_zero_iff hom
  have hset : {l | η l ∈ s.regularPerturbations o hQ b ρ hρ hs \ s.reducibleWall om} =
      {l | η l ∈ s.regularPerturbations o hQ b ρ hρ hs} ∩
        {l | ∀ c : s.MonopoleConfiguration o hQ b ρ hρ I₀,
          c.IsSolution hs hLC (η l) → c.spinor ≠ 0} :=
    Set.ext fun l ↦ and_congr_right fun _ ↦ (hw l).not.symm.trans (by simp)
  rw [hset]
  exact (isOpen_setOf_mem_regularPerturbations hom P₃ h₂ ht hη).inter h

include hom in
/-- **The regular wall-free perturbations are open in `H^t`**, for `2 < t`: they are the smooth
two-forms `η` whose self-dual part `η⁺` lies in an open subset of `H^t`. The wall is removed
explicitly, although regular perturbations already lie off it. -/
theorem exists_isOpen_preimage_eq_regularPerturbations_sdiff_reducibleWall
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (ht : 2 < t) :
    ∃ U : Set (P₃.sobolevSpace t), IsOpen U ∧
      (fun η : SmoothForm I₀ X ℝ 2 ↦ P₃.ofContMDiffSection t
        (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection η))) ⁻¹' U =
        s.regularPerturbations o hQ b ρ hρ hs \ s.reducibleWall om := by
  let f (η : SmoothForm I₀ X ℝ 2) : P₃.sobolevSpace t := P₃.ofContMDiffSection t
    (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection η))
  -- The topology of `H^t` on the self-dual parts, in which the identity is a continuous family.
  let _ : TopologicalSpace (SmoothForm I₀ X ℝ 2) := .induced f inferInstance
  have hf : Continuous f := continuous_induced_dom
  exact isOpen_induced_iff.1
    (isOpen_setOf_mem_regularPerturbations_sdiff_reducibleWall (η := id) hom P₃ h₂ ht hf)

include hom in
/-- **Nondegeneracy of all solutions is an open condition**: in the situation of
`TauCeti.SpinCStructure.isOpen_setOf_mem_regularPerturbations`, the parameters `l` for which `ℒ` is
bijective at every solution with perturbation `η l` form an open set. This is the regularity
condition when the expected dimension is zero. -/
theorem isOpen_setOf_forall_isSolution_bijective_gaugeFixedLinearizationSection
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (ht : 2 < t)
    {η : Λ → SmoothForm I₀ X ℝ 2} (hη : Continuous fun l ↦ P₃.ofContMDiffSection t
      (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection (η l)))) :
    IsOpen {l | ∀ c : s.MonopoleConfiguration o hQ b ρ hρ I₀, c.IsSolution hs hLC (η l) →
      Function.Bijective
        (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor)} :=
  isOpen_setOf_forall_isSolution_of_forall
    (p := fun c : s.MonopoleConfiguration o hQ b ρ hρ I₀ ↦ Function.Bijective
      (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor)) hom P₃ h₂ ht hη
    (fun u c ↦ (bijective_gaugeFixedLinearizationSection_smul_iff hs u c).2)
    fun h _ _ P₁ P₂ ↦ isOpen_setOf_bijective_gaugeFixedLinearizationSection hs P₁ P₂ h

end Openness

end TauCeti.SpinCStructure
