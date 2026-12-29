/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.CoulombGauge
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.Bootstrap
import TauCeti.Geometry.Manifold.Riemannian.L2Form.Sobolev
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Embedding.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich.BesselPotential

/-!
# Compactness of Seiberg–Witten solutions in Coulomb gauge

Let `X` be a closed connected oriented Riemannian four-manifold with a smooth `Spinᶜ` structure
`s` whose positive half-spinors have complex dimension two, and fix a connection `A₀` on its
determinant line. Every solution `(A, ψ)` of the Seiberg–Witten equations `(F_A - η)⁺ = q(ψ)`,
`D_A ψ = 0` has a gauge transform in global Coulomb gauge: its connection is `A₀ + i θ` with
`d*θ = 0` and harmonic periods of `θ` in `[0, 4π)`
(`TauCeti.SpinCStructure.MonopoleConfiguration.`
`exists_smul_connection_eq_add_and_codifferential_eq_zero_and_harmonicPeriods_mem_Ico`).

This file proves that these Coulomb representatives are bounded in `H^(t + 1)`, uniformly over all
solutions whose perturbations have self-dual parts bounded in `H^t`, for `t > 2`
(`TauCeti.SpinCStructure.MonopoleConfiguration.`
`exists_forall_isSolution_exists_smul_connection_eq_add_and_norm_ofContMDiffSection_le`).
Indeed `θ` is bounded in `L²` in this gauge
(`TauCeti.SpinCStructure.MonopoleConfiguration.`
`exists_forall_isSolution_exists_smul_codifferential_eq_zero_and_norm_toL2Form_le`), hence in `H⁰`
(`TauCeti.SquareChartPartition.exists_norm_ofContMDiffSection_zero_le_norm_toL2Form`), and the
elliptic bootstrap
(`TauCeti.SpinCStructure.`
`exists_forall_norm_ofContMDiffSection_le_of_monopoleMap_leviCivita_eq_zero`)
raises this bound to `H^(t + 1)`. The pointwise bound on the perturbations that the `L²` estimate
needs comes from the Sobolev embedding `H^t ⊂ C⁰`.

By the Rellich theorem (`TauCeti.SquareChartPartition.isCompactOperator_inclusion`), every
sequence of solutions with such perturbations therefore has Coulomb representatives of which a
subsequence converges in `H^t`, connection forms and spinors together
(`TauCeti.SpinCStructure.MonopoleConfiguration.`
`exists_strictMono_tendsto_ofContMDiffSection_of_isSolution`). This is the analytic core of the
compactness of the space of solutions modulo gauge. That the limit solves the equations, and its
regularity, are not proved here.

## Main results

* `TauCeti.SpinCStructure.MonopoleConfiguration.`
  `exists_forall_isSolution_exists_smul_connection_eq_add_and_norm_ofContMDiffSection_le`:
  uniform `H^(t + 1)` bounds for the Coulomb representatives of solutions.
* `TauCeti.SpinCStructure.MonopoleConfiguration.`
  `exists_strictMono_tendsto_ofContMDiffSection_of_isSolution`: a subsequence of Coulomb
  representatives converges in `H^t`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.3.
* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with b⁺ = 1, and the
  universal wall crossing formula*, arXiv:alg-geom/9603003, Proposition 4 i).
-/

public section

noncomputable section

open Bundle Filter Module Set Topology CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open TauCeti.compactlySupportedForms (toL2Form ofCompactSpace)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open scoped ContDiff Manifold Real

namespace TauCeti.SpinCStructure.MonopoleConfiguration

open TwoFormModel Orientation.HalfSpinModel

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [T2Space X] [CompactSpace X]
  [PathConnectedSpace X]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]
  (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {om : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}
  (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (A₀ : s.DetConnection 𝓘(ℝ, CoordinateSpace n))
  {κ₁ κ₂ κ₃ : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, CoordinateSpace n) (selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- The Riemannian volume, the `L²` metric and the Levi-Civita connection need only a continuous
metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceMonopoleCompactness :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)
    (F := CoordinateSpace n) (V := fun x : X ↦ TangentSpace I₀ x)

/-- The Levi-Civita connection is compatible with a metric of class `C¹`. -/
local instance instIsContMDiffRiemannianBundleOneTangentSpaceMonopoleCompactness :
    IsContMDiffRiemannianBundle I₀ 1 (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  .of_le (n := ∞) (by norm_num)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [PathConnectedSpace X] in
include hs in
/-- If the self-dual parts of a family of smooth two-forms are bounded in `H^t` with `t > 2`, then
they are bounded pointwise, by the Sobolev embedding `H^t ⊂ C⁰`. -/
private theorem exists_forall_norm_selfDualPartForm_le {J : Type*}
    {η : J → SmoothForm I₀ X ℝ 2} {t : ℝ} (ht : 2 < t)
    (hη : ∃ C, ∀ j, ‖P₃.ofContMDiffSection t
      (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection (η j)))‖ ≤ C) :
    ∃ N, ∀ j x, ‖s.selfDualPartForm o hQ b x ((η j).val x)‖ ≤ N := by
  obtain ⟨C, hC⟩ := hη
  have h : finrank ℝ (CoordinateSpace n) = 4 :=
    (Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = _).symm.trans finrank_euclideanSpace_fin
  obtain ⟨K, hK, hKη⟩ := P₃.exists_isCompact_forall_mem_of_norm_ofContMDiffSection_le (s := t)
    (by rw [h]; push_cast; linarith) C
  obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn (ContinuousFiberNorm.continuous_norm
    (F := selfDual o hQ b) (E := s.selfDualTwoFormBundle o hQ b)).continuousOn
  refine ⟨N, fun j x ↦ (le_abs_self _).trans ?_⟩
  have hx := hN _ (hKη _ (hC j) x)
  rwa [selfDualPartSection_apply, SmoothBundleForm.toContMDiffSection_apply] at hx

include hs hom h₂ in
/-- **Uniform `H^(t + 1)` bounds for Seiberg–Witten solutions in Coulomb gauge.** Let `A₀` be a
connection on the determinant line of a smooth `Spinᶜ` structure on a closed connected Riemannian
four-manifold, oriented compatibly with it, whose positive half-spinors have complex dimension two.
Let `(c j)` be solutions of the Seiberg–Witten equations for the Levi-Civita connection and
perturbations `η j` whose self-dual parts are bounded in `H^t`, with `t > 2`. Then there is a
constant `C` such that every `c j` has a gauge transform `u • c j` whose connection is `A₀ + i θ`,
with `d*θ = 0` and harmonic periods of `θ` in `[0, 4π)`, and such that `θ` and the spinor of
`u • c j` are bounded by `C` in `H^(t + 1)`. -/
theorem exists_forall_isSolution_exists_smul_connection_eq_add_and_norm_ofContMDiffSection_le
    {J : Type*} {η : J → SmoothForm I₀ X ℝ 2}
    {c : J → s.MonopoleConfiguration o hQ b ρ hρ I₀}
    (hc : ∀ j, (c j).IsSolution hs (isMetricCompatible_leviCivitaConnection I₀) (η j))
    {t : ℝ} (ht : 2 < t)
    (hη : ∃ C, ∀ j, ‖P₃.ofContMDiffSection t
      (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection (η j)))‖ ≤ C) :
    ∃ C, ∀ j, ∃ (u : C^∞⟮I₀, X; 𝓡 1, Circle⟯) (θ : SmoothForm I₀ X ℝ 1),
      (u • c j).connection.val = A₀.val + SmoothForm.mpullback _
          (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I₀ (𝓡 1))
          (SmoothForm.mapCoeff realToCircleLieAlgebra θ) ∧
        SmoothForm.codifferential om (show 0 + 1 + 3 = 2 + 2 from rfl) θ = 0 ∧
        (∀ i, harmonicPeriods om (show 0 + 1 + 1 + 2 = 2 + 2 from rfl)
          (show 0 + 1 + (2 + 1) = 2 + 2 from rfl) θ i ∈ Ico 0 (4 * π)) ∧
        ‖P₁.ofContMDiffSection (t + 1) (SmoothBundleForm.toContMDiffSection θ)‖ ≤ C ∧
        ‖P₂.ofContMDiffSection (t + 1) (u • c j).spinor‖ ≤ C := by
  -- The Coulomb representatives, bounded in `L²`.
  obtain ⟨N, hN⟩ := exists_forall_norm_selfDualPartForm_le hs P₃ ht hη
  obtain ⟨R, hR⟩ := exists_forall_isSolution_exists_smul_codifferential_eq_zero_and_norm_toL2Form_le
    (hρ := hρ) hs om hom h₂ A₀ N
  choose u θ hθ hδ hper hθR using fun j ↦ hR (η j) (hN j) (c j) (hc j)
  -- They are bounded in `H⁰`.
  obtain ⟨C₀, hC₀⟩ := P₁.exists_norm_ofContMDiffSection_zero_le_norm_toL2Form
  have hθ₀ : ∃ C, ∀ j,
      ‖P₁.ofContMDiffSection 0 (SmoothBundleForm.toContMDiffSection (θ j))‖ ≤ C :=
    ⟨|C₀| * R, fun j ↦ (hC₀ (θ j)).trans <| (mul_le_mul_of_nonneg_right (le_abs_self C₀)
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left (hθR j) (abs_nonneg C₀))⟩
  -- The bootstrap raises the bound to `H^(t + 1)`.
  have hA (j) := hθ j ▸ (u j • c j).connection.isConnectionForm
  have hsol (j) : s.monopoleMap o hQ b ρ hρ hs (leviCivitaConnection I₀ X) rfl
      (isMetricCompatible_leviCivitaConnection I₀) (hA j) (u j • c j).spinor
      (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection (η j))) = 0 := by
    convert isSolution_def.1 ((isSolution_smul_iff (u j)).2 (hc j)) using 2
    exact (hθ j).symm
  obtain ⟨C, hC⟩ := exists_forall_norm_ofContMDiffSection_le_of_monopoleMap_leviCivita_eq_zero
    hs hom A₀.isConnectionForm P₁ P₂ P₃ h₂ hA hsol hδ hθ₀ ht hη
  exact ⟨C, fun j ↦ ⟨u j, θ j, hθ j, hδ j, hper j, hC j⟩⟩

include hs hom h₂ in
/-- **Seiberg–Witten solutions in Coulomb gauge subconverge in `H^t`.** Under the hypotheses of
`TauCeti.SpinCStructure.MonopoleConfiguration.`
`exists_forall_isSolution_exists_smul_connection_eq_add_and_norm_ofContMDiffSection_le`, every
sequence `(c j)` of solutions has gauge transforms `u j • c j` with connections `A₀ + i θ j` in
Coulomb gauge, with harmonic periods in `[0, 4π)`, such that along a subsequence both the `θ j`
and the spinors of the `u j • c j` converge in `H^t`. -/
theorem exists_strictMono_tendsto_ofContMDiffSection_of_isSolution
    {η : ℕ → SmoothForm I₀ X ℝ 2} {c : ℕ → s.MonopoleConfiguration o hQ b ρ hρ I₀}
    (hc : ∀ j, (c j).IsSolution hs (isMetricCompatible_leviCivitaConnection I₀) (η j))
    {t : ℝ} (ht : 2 < t)
    (hη : ∃ C, ∀ j, ‖P₃.ofContMDiffSection t
      (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection (η j)))‖ ≤ C) :
    ∃ (u : ℕ → C^∞⟮I₀, X; 𝓡 1, Circle⟯) (θ : ℕ → SmoothForm I₀ X ℝ 1),
      (∀ j, (u j • c j).connection.val = A₀.val + SmoothForm.mpullback _
          (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I₀ (𝓡 1))
          (SmoothForm.mapCoeff realToCircleLieAlgebra (θ j)) ∧
        SmoothForm.codifferential om (show 0 + 1 + 3 = 2 + 2 from rfl) (θ j) = 0 ∧
        ∀ i, harmonicPeriods om (show 0 + 1 + 1 + 2 = 2 + 2 from rfl)
          (show 0 + 1 + (2 + 1) = 2 + 2 from rfl) (θ j) i ∈ Ico 0 (4 * π)) ∧
      ∃ (φ : ℕ → ℕ) (θ' : P₁.sobolevSpace t) (ψ' : P₂.sobolevSpace t), StrictMono φ ∧
        Tendsto (fun j ↦ P₁.ofContMDiffSection t
          (SmoothBundleForm.toContMDiffSection (θ (φ j)))) atTop (𝓝 θ') ∧
        Tendsto (fun j ↦ P₂.ofContMDiffSection t (u (φ j) • c (φ j)).spinor) atTop (𝓝 ψ') := by
  obtain ⟨C, hC⟩ :=
    exists_forall_isSolution_exists_smul_connection_eq_add_and_norm_ofContMDiffSection_le hs hom h₂
      A₀ P₁ P₂ P₃ hc ht hη
  choose u θ hθ hδ hper hθC hψC using hC
  refine ⟨u, θ, fun j ↦ ⟨hθ j, hδ j, hper j⟩, ?_⟩
  -- The `H^(t + 1)` bounds and the compactness of `H^(t + 1) ⊆ H^t` give a convergent subsequence.
  have ht' : t < t + 1 := lt_add_one t
  obtain ⟨K₁, hK₁, hK₁C⟩ := (P₁.isCompactOperator_inclusion ht').image_closedBall_subset_compact C
  obtain ⟨K₂, hK₂, hK₂C⟩ := (P₂.isCompactOperator_inclusion ht').image_closedBall_subset_compact C
  have hmem (j : ℕ) : (P₁.ofContMDiffSection t (SmoothBundleForm.toContMDiffSection (θ j)),
      P₂.ofContMDiffSection t (u j • c j).spinor) ∈ K₁ ×ˢ K₂ := by
    rw [← P₁.inclusion_ofContMDiffSection ht'.le, ← P₂.inclusion_ofContMDiffSection ht'.le]
    exact ⟨hK₁C ⟨_, mem_closedBall_zero_iff.2 (hθC j), rfl⟩,
      hK₂C ⟨_, mem_closedBall_zero_iff.2 (hψC j), rfl⟩⟩
  obtain ⟨⟨θ', ψ'⟩, -, φ, hφ, hlim⟩ := (hK₁.prod hK₂).tendsto_subseq hmem
  exact ⟨φ, θ', ψ', hφ, (continuous_fst.tendsto _).comp hlim, (continuous_snd.tendsto _).comp hlim⟩

end TauCeti.SpinCStructure.MonopoleConfiguration
