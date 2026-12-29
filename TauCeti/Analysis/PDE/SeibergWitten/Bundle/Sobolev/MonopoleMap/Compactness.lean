/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.Bootstrap
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.CoulombGauge
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.CoulombGauge
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich.BesselPotential

/-!
# Compactness of the solutions of the Seiberg–Witten equations modulo gauge

Let `X` be a closed connected oriented Riemannian four-manifold with a smooth `Spinᶜ` structure `s`,
whose positive half-spinors have complex dimension two. This file proves that the solutions
`(A, ψ)` of the perturbed Seiberg–Witten equations `F_A⁺ = q(ψ) + η⁺`, `D_A ψ = 0` for the
Levi-Civita connection are compact modulo gauge, uniformly in the perturbation: if `(A j, ψ j)`
solve the equations with perturbations `η j`, and `η j⁺ → η₀⁺` in `H^t` with `t > 2`, then after
gauge transformations a subsequence converges in `H^r`, for any `r < t + 1`, to a smooth solution
with perturbation `η₀`. The configurations and the perturbations, including the limit `η₀`, are
smooth: the space of perturbations is the space of smooth two-forms with the topology of `H^t` on
the self-dual parts, not its Sobolev completion.

The proof fixes the connection `A'` of one solution and writes `A j = A' + i θ j`.

* A gauge transformation `u` replaces `θ j` by `θ j - 2 (-i dlog u)`. The homotopy class of `u` and
  a factor `exp (i f)` can be chosen so that `θ j` is coclosed and its harmonic periods lie in
  `[0, 4π)` (`TauCeti.SpinCStructure.MonopoleConfiguration.`
  `exists_smul_connection_eq_add_and_codifferential_eq_zero_and_harmonicPeriods_mem_Ico`). This
  bounds the `L²` pairings of `θ j` with the harmonic one-forms
  (`TauCeti.exists_forall_abs_integral_alternatingFormInner_le`).
* Witten's bound and the elliptic bootstrap then bound `(θ j, ψ j)` in `H^(t + 1)`
  (`SpinCStructure.exists_forall_norm_ofContMDiffSection_le_of_monopoleMap_leviCivita_eq_zero`).
* By Rellich's theorem a subsequence converges, and its limit solves the equations and is smooth
  (`TauCeti.SpinCStructure.exists_subseq_tendsto_of_monopoleMap_eq_zero`).

Consequently the set of smooth perturbations for which the equations have a solution is closed in
this topology, so if the moduli space is empty for a smooth `η₀`, it is empty for all smooth
perturbations close to `η₀`.

If the `η j⁺` are only bounded in `H^t`, the bounds in `H^(t + 1)` still hold, and by Rellich's
theorem (`TauCeti.SquareChartPartition.isCompactOperator_inclusion`) a subsequence of the Coulomb
representatives converges in `H^t`, connection forms and spinors together. In this case the limit
is an element of `H^t`; that it solves the equations, and its regularity, are not proved here.

## Main results

* `TauCeti.SpinCStructure.exists_smul_forall_norm_ofContMDiffSection_le_of_isSolution`: bounds in
  `H^(t + 1)` for Coulomb representatives of all solutions, with harmonic periods in `[0, 4π)`.
* `TauCeti.SpinCStructure.MonopoleConfiguration.`
  `exists_smul_connection_eq_add_and_exists_strictMono_tendsto_ofContMDiffSection_of_isSolution`:
  a subsequence of Coulomb representatives converges in `H^t` if the `η j⁺` are bounded in `H^t`.
* `TauCeti.SpinCStructure.exists_smul_subseq_tendsto_of_isSolution`: compactness modulo gauge, for
  smooth perturbations converging to a smooth perturbation.
* `TauCeti.SpinCStructure.exists_pos_forall_isEmpty_monopoleModuli`: emptiness of the moduli space
  is an open condition on the smooth perturbation.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 5.
* E. Witten, *Monopoles and four-manifolds*, Math. Res. Lett. 1 (1994), 769–796, §3.
* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with b₊ = 1, and the
  universal wall crossing formula*, arXiv:alg-geom/9603003, Proposition 4 i).
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open Filter
open scoped Manifold ContDiff Topology Real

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
  [PathConnectedSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)
local notation "S⁺" => o.HalfSpinModel hQ b ρ hρ 1
local notation "Λ⁺" => selfDual o hQ b

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.tangentOneOfInfty

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {om : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}
  {hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber)}
  (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
  {κ₁ κ₂ κ₃ : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, CoordinateSpace n) (selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)

omit [PathConnectedSpace X] in
/-- A solution whose connection form is `A` solves the equations at `A`. -/
private theorem monopoleMap_eq_zero_of_isSolution {c : s.MonopoleConfiguration o hQ b ρ hρ I₀}
    {η : SmoothForm I₀ X ℝ 2}
    (hc : c.IsSolution hs (isMetricCompatible_leviCivitaConnection I₀) η)
    {A : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1))
      (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) (h : c.connection.val = A) :
    s.monopoleMap o hQ b ρ hρ hs (leviCivitaConnection I₀ X) rfl
      (isMetricCompatible_leviCivitaConnection I₀) hA c.spinor
      (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection η)) = 0 := by
  subst h
  exact MonopoleConfiguration.isSolution_def.1 hc

open MonopoleConfiguration in
include hom in
/-- **A priori bounds for the Seiberg–Witten solutions modulo gauge.** On a closed connected
oriented Riemannian four-manifold with a smooth `Spinᶜ` structure whose positive half-spinors have
complex dimension two, let `c j` be a family of solutions of the Seiberg–Witten equations for the
Levi-Civita connection with perturbations `η j`, where the `η j⁺` are bounded in `H^t` with `t > 2`,
and let `A'` be a connection form on the determinant circle bundle. Then there are gauge
transformations `u j` such that `u j • c j` has connection `A' + i θ j` with `d* (θ j) = 0` and
harmonic periods of `θ j` in `[0, 4π)`, and the `θ j` and the spinors of `u j • c j` are bounded in
`H^(t + 1)`. -/
theorem exists_smul_forall_norm_ofContMDiffSection_le_of_isSolution
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) {J : Type*}
    {c : J → s.MonopoleConfiguration o hQ b ρ hρ I₀} {η : J → SmoothForm I₀ X ℝ 2}
    (hc : ∀ j, (c j).IsSolution hs (isMetricCompatible_leviCivitaConnection I₀) (η j))
    {t : ℝ} (ht : 2 < t)
    (hη : ∃ C, ∀ j, ‖P₃.ofContMDiffSection t
      (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection (η j)))‖ ≤ C)
    {A' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1))
      (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA' : IsConnectionForm A') :
    ∃ (u : J → C^∞⟮I₀, X; 𝓡 1, Circle⟯) (θ : J → SmoothForm I₀ X ℝ 1),
      (∀ j, (u j • c j).connection.val = A' +
        SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I₀ (𝓡 1))
          (SmoothForm.mapCoeff realToCircleLieAlgebra (θ j))) ∧
      (∀ j, SmoothForm.codifferential om (show 0 + 1 + 3 = 2 + 2 from rfl) (θ j) = 0) ∧
      (∀ j i, harmonicPeriods om (show 0 + 1 + 1 + 2 = 2 + 2 from rfl)
        (show 0 + 1 + (2 + 1) = 2 + 2 from rfl) (θ j) i ∈ Set.Ico 0 (4 * π)) ∧
      ∃ R, ∀ j,
        ‖P₁.ofContMDiffSection (t + 1) (SmoothBundleForm.toContMDiffSection (θ j))‖ ≤ R ∧
          ‖P₂.ofContMDiffSection (t + 1) (u j • c j).spinor‖ ≤ R := by
  have hkl : 0 + 1 + 1 + 2 = 2 + 2 := rfl
  have hkl' : 0 + 1 + (2 + 1) = 2 + 2 := rfl
  choose u θ hu hθ hper using fun j ↦
    exists_smul_connection_eq_add_and_codifferential_eq_zero_and_harmonicPeriods_mem_Ico om
      hkl hkl' ⟨A', mem_connectionForms_iff.2 hA'⟩ (c j)
  -- The harmonic periods of the `θ j` lie in `[0, 4π)`, so their harmonic parts are bounded.
  have hper' (j) : ‖harmonicPeriods om hkl hkl' (θ j)‖ ≤ 4 * π :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by
      rw [Real.norm_of_nonneg (hper j i).1]
      exact (hper j i).2.le
  refine ⟨u, θ, hu, hθ, hper,
    exists_forall_norm_ofContMDiffSection_le_of_monopoleMap_leviCivita_eq_zero hs hom hA' P₁ P₂ P₃
    h₂ (fun j ↦ monopoleMap_eq_zero_of_isSolution
      ((MonopoleConfiguration.isSolution_smul_iff (u j)).2 (hc j)) _ (hu j))
    hθ (fun α hα ↦ ?_) ht hη⟩
  obtain ⟨C, hC⟩ := exists_forall_abs_integral_alternatingFormInner_le om hkl hkl' ⟨α, hα⟩
  exact ⟨|C| * (4 * π), fun j ↦ (hC (θ j)).trans
    (mul_le_mul (le_abs_self C) (hper' j) (norm_nonneg _) (abs_nonneg C))⟩

namespace MonopoleConfiguration

include hom in
/-- **Seiberg–Witten solutions in Coulomb gauge subconverge in `H^t`.** On a closed connected
oriented Riemannian four-manifold with a smooth `Spinᶜ` structure whose positive half-spinors have
complex dimension two, let `c j` be solutions of the Seiberg–Witten equations for the Levi-Civita
connection with perturbations `η j`, where the `η j⁺` are bounded in `H^t` with `t > 2`, and let
`A₀` be a connection on the determinant line. Then there are gauge transformations `u j` such that
`u j • c j` has connection `A₀ + i θ j` with `d* (θ j) = 0` and harmonic periods of `θ j` in
`[0, 4π)`, and such that along a subsequence both the `θ j` and the spinors of the `u j • c j`
converge in `H^t`. The `η j⁺` need not converge; if they converge to the self-dual part of a smooth
form, `TauCeti.SpinCStructure.exists_smul_subseq_tendsto_of_isSolution` gives a smooth limit which
solves the equations. -/
theorem exists_smul_connection_eq_add_and_exists_strictMono_tendsto_ofContMDiffSection_of_isSolution
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (A₀ : s.DetConnection I₀)
    {c : ℕ → s.MonopoleConfiguration o hQ b ρ hρ I₀} {η : ℕ → SmoothForm I₀ X ℝ 2}
    (hc : ∀ j, (c j).IsSolution hs (isMetricCompatible_leviCivitaConnection I₀) (η j))
    {t : ℝ} (ht : 2 < t)
    (hη : ∃ C, ∀ j, ‖P₃.ofContMDiffSection t
      (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection (η j)))‖ ≤ C) :
    ∃ (u : ℕ → C^∞⟮I₀, X; 𝓡 1, Circle⟯) (θ : ℕ → SmoothForm I₀ X ℝ 1),
      (∀ j, (u j • c j).connection.val = A₀.val +
        SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I₀ (𝓡 1))
          (SmoothForm.mapCoeff realToCircleLieAlgebra (θ j))) ∧
      (∀ j, SmoothForm.codifferential om (show 0 + 1 + 3 = 2 + 2 from rfl) (θ j) = 0) ∧
      (∀ j i, harmonicPeriods om (show 0 + 1 + 1 + 2 = 2 + 2 from rfl)
        (show 0 + 1 + (2 + 1) = 2 + 2 from rfl) (θ j) i ∈ Set.Ico 0 (4 * π)) ∧
      ∃ (φ : ℕ → ℕ) (θ' : P₁.sobolevSpace t) (ψ' : P₂.sobolevSpace t), StrictMono φ ∧
        Tendsto (fun j ↦ P₁.ofContMDiffSection t
          (SmoothBundleForm.toContMDiffSection (θ (φ j)))) atTop (𝓝 θ') ∧
        Tendsto (fun j ↦ P₂.ofContMDiffSection t (u (φ j) • c (φ j)).spinor) atTop (𝓝 ψ') := by
  obtain ⟨u, θ, hu, hθ, hper, R, hR⟩ :=
    exists_smul_forall_norm_ofContMDiffSection_le_of_isSolution hom P₁ P₂ P₃ h₂ hc ht hη
      A₀.isConnectionForm
  refine ⟨u, θ, hu, hθ, hper, ?_⟩
  -- The `H^(t + 1)` bounds and the compactness of `H^(t + 1) ⊆ H^t` give a convergent subsequence.
  have ht' : t < t + 1 := lt_add_one t
  obtain ⟨θ', φ₁, hφ₁, hθ'⟩ :=
    (P₁.isCompactOperator_inclusion ht').exists_subseq_tendsto fun j ↦ (hR j).1
  obtain ⟨ψ', φ₂, hφ₂, hψ'⟩ :=
    (P₂.isCompactOperator_inclusion ht').exists_subseq_tendsto fun j ↦ (hR (φ₁ j)).2
  simp only [ContinuousLinearMap.coe_coe, SquareChartPartition.inclusion_ofContMDiffSection]
    at hθ' hψ'
  exact ⟨φ₁ ∘ φ₂, θ', ψ', hφ₁.comp hφ₂, hθ'.comp hφ₂.tendsto_atTop, hψ'⟩

end MonopoleConfiguration

include hom in
/-- **Compactness of the Seiberg–Witten solutions modulo gauge.** On a closed connected oriented
Riemannian four-manifold with a smooth `Spinᶜ` structure whose positive half-spinors have complex
dimension two, let `c j` be solutions of the Seiberg–Witten equations for the Levi-Civita
connection with smooth perturbations `η j`, and let `η j⁺ → η₀⁺` in `H^t` with `t > 2`, where `η₀`
is smooth. Then there are gauge transformations `u j`, a subsequence `φ` and a smooth solution `c₀`
with perturbation `η₀` such that `u j • c (φ j) → c₀` in `H^r`, where `r < t + 1`: the connections
differ by `i θ j` with `θ j → 0`, and the spinors converge. -/
theorem exists_smul_subseq_tendsto_of_isSolution
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    {c : ℕ → s.MonopoleConfiguration o hQ b ρ hρ I₀} {η : ℕ → SmoothForm I₀ X ℝ 2}
    (hc : ∀ j, (c j).IsSolution hs (isMetricCompatible_leviCivitaConnection I₀) (η j))
    {t r : ℝ} (ht : 2 < t) (hr : r < t + 1) {η₀ : SmoothForm I₀ X ℝ 2}
    (hη : Tendsto (fun j ↦ P₃.ofContMDiffSection t
      (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection (η j)))) atTop
      (𝓝 (P₃.ofContMDiffSection t
        (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection η₀))))) :
    ∃ (c₀ : s.MonopoleConfiguration o hQ b ρ hρ I₀) (φ : ℕ → ℕ)
      (u : ℕ → C^∞⟮I₀, X; 𝓡 1, Circle⟯) (θ : ℕ → SmoothForm I₀ X ℝ 1), StrictMono φ ∧
      c₀.IsSolution hs (isMetricCompatible_leviCivitaConnection I₀) η₀ ∧
      (∀ j, (u j • c (φ j)).connection.val = c₀.connection.val +
        SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I₀ (𝓡 1))
          (SmoothForm.mapCoeff realToCircleLieAlgebra (θ j))) ∧
      Tendsto (fun j ↦ P₁.ofContMDiffSection r (SmoothBundleForm.toContMDiffSection (θ j))) atTop
        (𝓝 0) ∧
      Tendsto (fun j ↦ P₂.ofContMDiffSection r (u j • c (φ j)).spinor) atTop
        (𝓝 (P₂.ofContMDiffSection r c₀.spinor)) := by
  borelize X
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) X
  -- Coulomb representatives relative to the connection of `c 0`, bounded in `H^(t + 1)`.
  have hA' := (c 0).connection.isConnectionForm
  obtain ⟨Cη, hCη⟩ := (Metric.isBounded_range_of_tendsto _ hη).exists_norm_le
  obtain ⟨u, θ, hu, hθ, -, R, hR⟩ := exists_smul_forall_norm_ofContMDiffSection_le_of_isSolution hom
    P₁ P₂ P₃ h₂ hc ht ⟨Cη, fun j ↦ hCη _ ⟨j, rfl⟩⟩ hA'
  -- A subsequence converges in `H^q` for some `q` with `r ≤ q` and `2 < q < t + 1`.
  obtain ⟨q, hq, hqt⟩ := exists_between (max_lt hr (show 2 < t + 1 by linarith))
  obtain ⟨hrq, hq₂⟩ := max_lt_iff.1 hq
  obtain ⟨θ₀, ψ₀, φ, hφ, -, hsol₀, hθ₀, hψ₀⟩ := exists_subseq_tendsto_of_monopoleMap_eq_zero
    hs hom (leviCivitaConnection I₀ X) (isMetricCompatible_leviCivitaConnection I₀) hA' P₁ P₂ P₃
    rfl (fun j ↦ monopoleMap_eq_zero_of_isSolution
      ((MonopoleConfiguration.isSolution_smul_iff (u j)).2 (hc j)) _ (hu j))
    hθ hq₂ hqt ⟨R, fun j ↦ (hR j).1⟩ ⟨R, fun j ↦ (hR j).2⟩
    (P₃.tendsto_ofContMDiffSection_of_le (by linarith) hη)
  have hA₀ := hA'.add_mpullback_proj (SmoothForm.mapCoeff realToCircleLieAlgebra θ₀)
  refine ⟨⟨⟨_, mem_connectionForms_iff.2 hA₀⟩, ψ₀⟩, φ, fun j ↦ u (φ j), fun j ↦ θ (φ j) - θ₀, hφ,
    MonopoleConfiguration.isSolution_def.2 hsol₀, fun j ↦ ?_, ?_,
    P₂.tendsto_ofContMDiffSection_of_le hrq.le hψ₀⟩
  · rw [hu, add_assoc, ← map_add, ← map_add, add_sub_cancel]
  · simp only [SmoothBundleForm.sub_toContMDiffSection, map_sub]
    exact tendsto_sub_nhds_zero_iff.2 (P₁.tendsto_ofContMDiffSection_of_le hrq.le hθ₀)

include hom in
/-- **Emptiness of the Seiberg–Witten moduli space is an open condition.** On a closed connected
oriented Riemannian four-manifold with a smooth `Spinᶜ` structure whose positive half-spinors have
complex dimension two, suppose that the Seiberg–Witten equations for the Levi-Civita connection
have no solution for the smooth perturbation `η₀`. Then they have none for any smooth perturbation
`η` with `η⁺` close to `η₀⁺` in `H^t`, `t > 2`. -/
theorem exists_pos_forall_isEmpty_monopoleModuli
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) {t : ℝ} (ht : 2 < t) {η₀ : SmoothForm I₀ X ℝ 2}
    (h₀ : IsEmpty (MonopoleModuli o hQ b ρ hρ hs
      (isMetricCompatible_leviCivitaConnection (M := X) I₀) η₀)) :
    ∃ δ > 0, ∀ η : SmoothForm I₀ X ℝ 2,
      ‖P₃.ofContMDiffSection t
          (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection η)) -
        P₃.ofContMDiffSection t
          (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection η₀))‖ < δ →
      IsEmpty (MonopoleModuli o hQ b ρ hρ hs
        (isMetricCompatible_leviCivitaConnection (M := X) I₀) η) := by
  by_contra! h
  -- Otherwise there are solutions for perturbations converging to `η₀`, and these subconverge.
  choose η hη hne using fun j : ℕ ↦ h (1 / (j + 1)) Nat.one_div_pos_of_nat
  have hsol (j) : ∃ c : s.MonopoleConfiguration o hQ b ρ hρ I₀,
      c.IsSolution hs (isMetricCompatible_leviCivitaConnection I₀) (η j) := by
    obtain ⟨⟨c⟩⟩ := hne j
    exact ⟨c.val, mem_monopoleSolutions.1 c.property⟩
  choose c hc using hsol
  obtain ⟨_, ⟨P₁⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (V := fun x : X ↦ (TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨_, ⟨P₂⟩⟩ := exists_squareChartPartition (I := I₀) (F := S⁺ →L[ℝ] ℝ)
    (V := fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨c₀, -, -, -, -, hc₀, -⟩ := exists_smul_subseq_tendsto_of_isSolution hom P₁ P₂ P₃ h₂ hc ht
    (lt_add_one t) (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun j ↦ (hη j).le) tendsto_one_div_add_atTop_nhds_zero_nat))
  exact h₀.elim (Quotient.mk _ ⟨c₀, mem_monopoleSolutions.2 hc₀⟩)

end TauCeti.SpinCStructure
