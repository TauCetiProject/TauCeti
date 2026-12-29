/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.Bootstrap
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Circle
import TauCeti.Geometry.Manifold.Riemannian.CoulombGauge.HarmonicPart

/-!
# Compactness of the solutions of the Seiberg–Witten equations modulo gauge

Let `X` be a closed connected oriented Riemannian four-manifold with a smooth `Spinᶜ` structure `s`,
whose positive half-spinors have complex dimension two. This file proves that the solutions
`(A, ψ)` of the perturbed Seiberg–Witten equations `F_A⁺ = q(ψ) + η⁺`, `D_A ψ = 0` for the
Levi-Civita connection are compact modulo gauge, uniformly in the perturbation: if `(A j, ψ j)`
solve the equations with perturbations `η j`, and `η j⁺ → η₀⁺` in `H^t` with `t > 2`, then after
gauge transformations a subsequence converges in `H^r`, for any `r < t + 1`, to a smooth solution
with perturbation `η₀`.

The proof fixes the connection `A'` of one solution and writes `A j = A' + i θ j`.

* A gauge transformation `u` replaces `θ j` by `θ j - 2 (-i dlog u)`. The homotopy class of `u` and
  a factor `exp (i f)` can be chosen so that `θ j` is coclosed and its harmonic part lies in a
  compact parallelotope
  (`TauCeti.exists_bound_forall_exists_codifferential_sub_smul_circleLogDeriv_eq_zero`).
* Witten's bound and the elliptic bootstrap then bound `(θ j, ψ j)` in `H^(t + 1)`
  (`SpinCStructure.exists_forall_norm_ofContMDiffSection_le_of_monopoleMap_leviCivita_eq_zero`).
* By Rellich's theorem a subsequence converges, and its limit solves the equations and is smooth
  (`TauCeti.SpinCStructure.exists_subseq_tendsto_of_monopoleMap_eq_zero`).

Consequently the set of perturbations for which the equations have a solution is closed, so if the
moduli space is empty for `η₀`, it is empty for all perturbations close to `η₀`.

## Main results

* `TauCeti.SpinCStructure.exists_smul_forall_norm_ofContMDiffSection_le_of_isSolution`: bounds in
  `H^(t + 1)` for Coulomb representatives of all solutions.
* `TauCeti.SpinCStructure.exists_smul_subseq_tendsto_of_isSolution`: compactness modulo gauge.
* `TauCeti.SpinCStructure.exists_pos_forall_isEmpty_monopoleModuli`: emptiness of the moduli space
  is an open condition on the perturbation.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 5.
* E. Witten, *Monopoles and four-manifolds*, Math. Res. Lett. 1 (1994), 769–796, §3.
* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with b₊ = 1, and the
  universal wall crossing formula*, arXiv:alg-geom/9603003.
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
  [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)
local notation "S⁺" => o.HalfSpinModel hQ b ρ hρ 1
local notation "Λ⁺" => selfDual o hQ b

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceCompactness :
    IsContMDiffRiemannianBundle I₀ 1 (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceCompactness :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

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

omit [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))] in
/-- **Coulomb representatives of configurations.** Relative to a connection form `A'` there are
bounds `C α`, one for each harmonic one-form `α`, such that every configuration is gauge equivalent
to one with connection `A' + i θ`, `d*θ = 0` and `|∫ ⟨θ, α⟩| ≤ C α` for all `α`. -/
private theorem exists_forall_exists_smul_connection_eq [MeasurableSpace X] [BorelSpace X]
    (om : Manifold.Orientation I₀ X (Fin (2 + 2)))
    {A' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1))
      (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA' : IsConnectionForm A') :
    ∃ C : harmonicForms om (show 0 + 1 + 3 = 2 + 2 from rfl) → ℝ,
      ∀ c : s.MonopoleConfiguration o hQ b ρ hρ I₀,
      ∃ (u : C^∞⟮I₀, X; 𝓡 1, Circle⟯) (θ : SmoothForm I₀ X ℝ 1),
        (u • c).connection.val = A' +
          SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I₀ (𝓡 1))
            (SmoothForm.mapCoeff realToCircleLieAlgebra θ) ∧
        SmoothForm.codifferential om (show 0 + 1 + 3 = 2 + 2 from rfl) θ = 0 ∧
        ∀ α, |∫ x, alternatingFormInner (TangentSpace I₀ x) 1 (θ.val x) (α.val.val x)
          ∂riemannianVolume I₀ X| ≤ C α := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) X
  obtain ⟨C, hC⟩ := exists_bound_forall_exists_codifferential_sub_smul_circleLogDeriv_eq_zero om
    (show 0 + 1 + 1 + 2 = 2 + 2 from rfl) (show 0 + 1 + 3 = 2 + 2 from rfl) two_pos
  refine ⟨C, fun c ↦ ?_⟩
  obtain ⟨θ, hθ, -⟩ :=
    hA'.existsUnique_eq_add_mpullback_proj_mapCoeff c.connection.isConnectionForm
  obtain ⟨u, hu, hα⟩ := hC θ
  refine ⟨u, θ - (2 : ℝ) • u.circleLogDeriv, ?_, hu, hα⟩
  have h : θ - (2 : ℝ) • u.circleLogDeriv = θ + (-2 : ℝ) • u.circleLogDeriv := by module
  rw [MonopoleConfiguration.coe_connection_smul, hθ, add_assoc, ← map_add, ← map_add, h]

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

include hom in
/-- **A priori bounds for the Seiberg–Witten solutions modulo gauge.** On a closed connected
oriented Riemannian four-manifold with a smooth `Spinᶜ` structure whose positive half-spinors have
complex dimension two, let `c j` be a family of solutions of the Seiberg–Witten equations for the
Levi-Civita connection with perturbations `η j`, where the `η j⁺` are bounded in `H^t` with `t > 2`,
and let `A'` be a connection form on the determinant circle bundle. Then there are gauge
transformations `u j` such that `u j • c j` has connection `A' + i θ j` with `d* (θ j) = 0`, and the
`θ j` and the spinors of `u j • c j` are bounded in `H^(t + 1)`. -/
theorem exists_smul_forall_norm_ofContMDiffSection_le_of_isSolution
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
      ∃ R, ∀ j,
        ‖P₁.ofContMDiffSection (t + 1) (SmoothBundleForm.toContMDiffSection (θ j))‖ ≤ R ∧
          ‖P₂.ofContMDiffSection (t + 1) (u j • c j).spinor‖ ≤ R := by
  borelize X
  obtain ⟨C, hC⟩ := exists_forall_exists_smul_connection_eq (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ)
    om hA'
  choose u θ hu hθ hθC using fun j ↦ hC (c j)
  have hA'' (j) := hA'.add_mpullback_proj (SmoothForm.mapCoeff realToCircleLieAlgebra (θ j))
  exact ⟨u, θ, hu, hθ, exists_forall_norm_ofContMDiffSection_le_of_monopoleMap_leviCivita_eq_zero
    hs hom hA' P₁ P₂ P₃ h₂ hA'' (fun j ↦ monopoleMap_eq_zero_of_isSolution
      ((MonopoleConfiguration.isSolution_smul_iff (u j)).2 (hc j)) (hA'' j) (hu j))
    hθ (fun α hα ↦ ⟨C ⟨α, hα⟩, fun j ↦ hθC j ⟨α, hα⟩⟩) ht hη⟩

include hom in
/-- **Compactness of the Seiberg–Witten solutions modulo gauge.** On a closed connected oriented
Riemannian four-manifold with a smooth `Spinᶜ` structure whose positive half-spinors have complex
dimension two, let `c j` be solutions of the Seiberg–Witten equations for the Levi-Civita
connection with perturbations `η j`, and let `η j⁺ → η₀⁺` in `H^t` with `t > 2`. Then there are
gauge transformations `u j`, a subsequence `φ` and a smooth solution `c₀` with perturbation `η₀`
such that `u j • c (φ j) → c₀` in `H^r`, where `r < t + 1`: the connections differ by `i θ j` with
`θ j → 0`, and the spinors converge. -/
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
  -- Coulomb representatives relative to the connection of `c 0`, bounded in `H^(t + 1)`.
  have hA' := (c 0).connection.isConnectionForm
  obtain ⟨Cη, hCη⟩ := (Metric.isBounded_range_of_tendsto _ hη).exists_norm_le
  obtain ⟨u, θ, hu, hθ, R, hR⟩ := exists_smul_forall_norm_ofContMDiffSection_le_of_isSolution hom
    P₁ P₂ P₃ h₂ hc ht ⟨Cη, fun j ↦ hCη _ ⟨j, rfl⟩⟩ hA'
  have hA'' (j) := hA'.add_mpullback_proj (SmoothForm.mapCoeff realToCircleLieAlgebra (θ j))
  -- A subsequence converges in `H^q` for some `q` with `r ≤ q` and `2 < q < t + 1`.
  obtain ⟨q, hq, hqt⟩ := exists_between (max_lt hr (show 2 < t + 1 by linarith))
  obtain ⟨hrq, hq₂⟩ := max_lt_iff.1 hq
  obtain ⟨θ₀, ψ₀, φ, hφ, -, hsol₀, hθ₀, hψ₀⟩ := exists_subseq_tendsto_of_monopoleMap_eq_zero
    hs hom (leviCivitaConnection I₀ X) (isMetricCompatible_leviCivitaConnection I₀) hA' P₁ P₂ P₃
    rfl hA'' (fun j ↦ monopoleMap_eq_zero_of_isSolution
      ((MonopoleConfiguration.isSolution_smul_iff (u j)).2 (hc j)) (hA'' j) (hu j))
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
have no solution for the perturbation `η₀`. Then they have none for any perturbation `η` with `η⁺`
close to `η₀⁺` in `H^t`, `t > 2`. -/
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
