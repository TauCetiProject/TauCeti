/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Linearization
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.Configuration.Topology
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.Basic
import TauCeti.Analysis.Calculus.ImplicitFunction.LinearConstraint
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.Configuration.GaugeOrbit
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.GaugeFixedLinearization.Slice
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.SmoothData
import TauCeti.Analysis.PDE.SeibergWitten.GaugeLaplacian.IsolatedOrbit

/-!
# Nondegenerate Seiberg–Witten solutions persist under perturbation

Let `X` be a closed connected Riemannian four-manifold with a smooth `Spinᶜ` structure. Let
`c₀ = (A₀, ψ₀)` be a smooth solution of the Seiberg–Witten equations `F_A⁺ = q(ψ) + η₀⁺`,
`D_A ψ = 0` for the Levi-Civita connection, and suppose that the gauge-fixed linearization `ℒ` at
`c₀` is bijective on smooth sections. This file follows `c₀` when the perturbation changes: if `η l`
are smooth two-forms with `(η l)⁺ → η₀⁺` in `H^(r - 1)`, `r > 2`, then for `l` far along there are
smooth solutions `c l` with perturbation `η l` which converge to `c₀` in the `H^r` topology, and
every solution with perturbation `η l` near `c₀` is gauge equivalent to `c l`. So modulo gauge there
is exactly one solution near `c₀` for each of these perturbations.

**Proof.** In coordinates `A = A₀ + π^* (i θ)`, `ψ = ψ₀ + φ`, the solutions are the zeros of a
smooth map `F` on Sobolev spaces, which depends on the perturbation.

* The derivative of `(θ, φ) ↦ (d₀*(θ, φ), F(θ, φ))` at `0`, where `d₀*(θ, φ) = 0` is the slice at
  `c₀`, is `ℒ : H^r → H^(r - 1)`, which is invertible. By the implicit function theorem
  (`HasStrictFDerivAt.exists_tendsto_eq_zero_of_bijective_prodMk`) there is exactly one small
  solution in the slice, and it tends to `0`.
* This solution is smooth. It satisfies `ℒ (θ, φ) = Q(θ, φ) + f`, where `f` is smooth and `Q` is
  quadratic of order zero, so the elliptic bootstrap applies
  (`TauCeti.IsSectionElliptic.exists_ofContMDiffSection_prod_eq_of_forall_exists_inclusion_eq`).
* Every solution near `c₀` is moved into the slice by a small gauge transformation
  (`TauCeti.SeibergWitten.eventually_exists_sobolevGaugeTransform_eq_of_slice_of_equiv`), which is
  smooth since both configurations are.

The parameters `l` and their filter are arbitrary, so the statement applies to sequences of
perturbations and to continuous families.

## Main results

* `TauCeti.SpinCStructure.exists_tendsto_isSolution_of_bijective`: existence, convergence and local
  uniqueness modulo gauge of the solutions `c l`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapters 4 and 6.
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
local instance instTopologicalSpaceTotalSpaceNegativeSpinorDualPersistence :
    TopologicalSpace (TotalSpace (o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
      fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle I₀ X x) :=
  inferInstance

/-- The real inner product on the model of the positive half-spinors is the real part of the complex
one. -/
local instance instInnerProductSpaceRealHalfSpinModelPersistence :
    InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ 1) :=
  InnerProductSpace.complexToReal

variable (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  {r : ℝ}

/-- The proof that the Levi-Civita connection is compatible with the metric. -/
local notation "hLC" => isMetricCompatible_leviCivitaConnection (M := X) I₀

local notation "Γ(W⁺)" => Cₛ^∞⟮I₀; o.HalfSpinModel hQ b ρ hρ 1, s.halfSpinorBundle o hQ b ρ hρ 1⟯
local notation "Γ(Λ⁺)" => Cₛ^∞⟮I₀; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯

section Coordinates

variable {κ₀ κ κ₃ κ₃' κ₄ : Type*} [Fintype κ₀] [Fintype κ] [Fintype κ₃] [Fintype κ₃'] [Fintype κ₄]
  (P₀ : SquareChartPartition κ₀ 𝓘(ℝ, CoordinateSpace n) (ℝ →L[ℝ] ℝ)
    fun x : X ↦ Trivial X ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, CoordinateSpace n) (selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₃' : SquareChartPartition κ₃' 𝓘(ℝ, CoordinateSpace n) (ℝ × selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ (Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₄ : SquareChartPartition κ₄ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (hr : finrank ℝ (CoordinateSpace n) < 2 * r) (h' : r - 1 + 1 ≤ r)
  (A₀ : s.DetConnection 𝓘(ℝ, CoordinateSpace n))

/-- The Seiberg–Witten map on `H^r`, `r > 2`, for the Levi-Civita connection, in coordinates
relative to a smooth connection. -/
local notation "𝓕[" hA "]" => sobolevMonopoleMap hs P₁ P₃ hr h' (leviCivitaConnection I₀ X) hLC
  hA rfl P₂ P₄

/-- At smooth data `(0, ψ)` the Seiberg–Witten map has smooth values. -/
private theorem exists_sobolevMonopoleMap_eq_ofContMDiffSection (ψ : Γ(W⁺)) (e : Γ(Λ⁺)) :
    ∃ v w, 𝓕[A₀.isConnectionForm]
        ((0, P₂.ofContMDiffSection r ψ), P₃.ofContMDiffSection (r - 1) e) =
      (P₃.ofContMDiffSection (r - 1) v, P₄.ofContMDiffSection (r - 1) w) := by
  have h := sobolevMonopoleMap_ofContMDiffSection hs P₁ P₃ hr h' (leviCivitaConnection I₀ X) hLC
    A₀.isConnectionForm 0 (A₀.isConnectionForm.add_mpullback_proj _) rfl P₂ P₄ ψ e
  rw [SmoothBundleForm.zero_toContMDiffSection, map_zero] at h
  exact ⟨_, _, h⟩

/-- **The nonlinear equation in the slice.** If `(θ, ψ + φ)` solves the Seiberg–Witten equations
with perturbation `e` and lies in the slice `d₀*(θ, φ) = 0` at `(0, ψ)`, then
`ℒ_ψ (θ, φ) = ((0, q(φ) - v), -(i / 2) c(θ♯) φ - w)`, where `(v, w)` is the value of the
Seiberg–Witten map at `(0, ψ)`. -/
private theorem sobolevGaugeFixedLinearizationL_eq_of_sobolevMonopoleMap_eq_zero
    (h : r - 1 + (1 : ℕ) ≤ r) (ψ : Γ(W⁺)) {e : P₃.sobolevSpace (r - 1)}
    {q : P₁.sobolevSpace r × P₂.sobolevSpace r}
    (hslice : SeibergWitten.sobolevGaugeAdjoint P₀ B P₂ hr (P₂.ofContMDiffSection r ψ)
      (P₁.sobolevOneFormEquiv B r q.1, q.2) = 0)
    (hq : 𝓕[A₀.isConnectionForm] ((0, P₂.ofContMDiffSection r ψ) + q, e) = 0) :
    (P₀.sobolevSpaceProdEquiv P₃ P₃' (r - 1)
        (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃' P₄ A₀.isConnectionForm ψ h q).1,
      (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃' P₄ A₀.isConnectionForm ψ h q).2) =
      ((0, P₃.inclusion (by linarith) (s.sobolevQuadraticTwoFormSelfDual P₂ P₃ hr q.2) -
          (𝓕[A₀.isConnectionForm] ((0, P₂.ofContMDiffSection r ψ), e)).1),
        -P₄.inclusion (by linarith) (sobolevHalfCliffordOneFormL hs P₁ hr rfl P₂ P₄ q.1 q.2) -
          (𝓕[A₀.isConnectionForm] ((0, P₂.ofContMDiffSection r ψ), e)).2) := by
  have hadd := sobolevMonopoleMap_add hs P₁ P₃ hr h' (leviCivitaConnection I₀ X) hLC
    A₀.isConnectionForm rfl P₂ P₄ ((0, P₂.ofContMDiffSection r ψ), e) (q, 0)
  have hx : (((0, P₂.ofContMDiffSection r ψ), e) :
      (P₁.sobolevSpace r × P₂.sobolevSpace r) × P₃.sobolevSpace (r - 1)) + (q, 0) =
      ((0, P₂.ofContMDiffSection r ψ) + q, e) := Prod.ext rfl (add_zero e)
  rw [hx, hq,
    s.sobolevMonopoleMapDeriv_zero_eq_sobolevGaugeFixedLinearizationL hs P₁ P₂ P₀ P₃ P₃' P₄
      A₀.isConnectionForm hr h h' ψ q] at hadd
  have h₀ := s.fst_sobolevSpaceProdEquiv_sobolevGaugeFixedLinearizationL hs P₁ P₂ P₀ B P₃ P₃' P₄
    A₀.isConnectionForm hr h ψ q
  rw [hslice] at h₀
  have h₁ := congrArg Prod.fst hadd
  have h₂ := congrArg Prod.snd hadd
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h₁ h₂
  refine Prod.ext (Prod.ext h₀ ?_) ?_
  · refine eq_sub_of_add_eq' (eq_of_sub_eq_zero (.trans ?_ h₁.symm))
    abel
  · refine eq_sub_of_add_eq' (eq_neg_of_add_eq_zero_left h₂.symm)

omit [IsContMDiffRiemannianBundle I₀ ∞ (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))] in
/-- The quadratic term `q(φ) - v` of a spinor of class `H^k` with smooth `v` is of class `H^k`. -/
private theorem inclusion_sobolevQuadraticTwoFormSelfDual_sub {k : ℝ} (hk : r ≤ k)
    (hrk : finrank ℝ (CoordinateSpace n) < 2 * k) (h₁ : r - 1 ≤ r) (h₂ : r - 1 ≤ k) (v : Γ(Λ⁺))
    (φ : P₂.sobolevSpace k) :
    P₃.inclusion h₁ (s.sobolevQuadraticTwoFormSelfDual P₂ P₃ hr (P₂.inclusion hk φ)) -
        P₃.ofContMDiffSection (r - 1) v =
      P₃.inclusion h₂ (s.sobolevQuadraticTwoFormSelfDual P₂ P₃ hrk φ -
        P₃.ofContMDiffSection k v) := by
  rw [ContinuousLinearMap.map_sub, P₃.inclusion_ofContMDiffSection,
    ← inclusion_sobolevQuadraticTwoFormSelfDual P₃ hrk hr hk, P₃.inclusion_inclusion]

/-- The Clifford term `-(i / 2) c(θ♯) φ - w` of a pair of class `H^k` with smooth `w` is of class
`H^k`. -/
private theorem inclusion_neg_sobolevHalfCliffordOneFormL_sub {k : ℝ} (hk : r ≤ k)
    (hrk : finrank ℝ (CoordinateSpace n) < 2 * k) (h₁ : r - 1 ≤ r) (h₂ : r - 1 ≤ k)
    (w : Cₛ^∞⟮I₀; o.HalfSpinModel hQ b ρ hρ (-1), s.halfSpinorBundle o hQ b ρ hρ (-1)⟯)
    (θ : P₁.sobolevSpace k) (φ : P₂.sobolevSpace k) :
    -P₄.inclusion h₁ (sobolevHalfCliffordOneFormL hs P₁ hr rfl P₂ P₄ (P₁.inclusion hk θ)
          (P₂.inclusion hk φ)) - P₄.ofContMDiffSection (r - 1) w =
      P₄.inclusion h₂ (-sobolevHalfCliffordOneFormL hs P₁ hrk rfl P₂ P₄ θ φ -
        P₄.ofContMDiffSection k w) := by
  rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_neg, P₄.inclusion_ofContMDiffSection,
    ← inclusion_sobolevHalfCliffordOneFormL hs P₁ hrk rfl P₂ P₄ hr hk, P₄.inclusion_inclusion]

/-- **Solutions in the slice are smooth.** Let `ψ` be a smooth spinor and `e` a smooth self-dual
form. A solution `(θ, ψ + φ)` of class `H^r`, `r > 2`, of the Seiberg–Witten equations with
perturbation `e`, which lies in the slice `d₀*(θ, φ) = 0` at `(0, ψ)`, is smooth: the equations have
the form `ℒ_ψ (θ, φ) = Q(θ, φ) + f`, where `ℒ_ψ` is elliptic of order one, `Q` is quadratic of
order zero, and `f` is smooth. -/
private theorem exists_ofContMDiffSection_eq_of_sobolevMonopoleMap_eq_zero
    (ψ : Γ(W⁺)) (e : Γ(Λ⁺)) {q : P₁.sobolevSpace r × P₂.sobolevSpace r}
    (hslice : SeibergWitten.sobolevGaugeAdjoint P₀ B P₂ hr (P₂.ofContMDiffSection r ψ)
      (P₁.sobolevOneFormEquiv B r q.1, q.2) = 0)
    (hq : 𝓕[A₀.isConnectionForm]
      ((0, P₂.ofContMDiffSection r ψ) + q, P₃.ofContMDiffSection (r - 1) e) = 0) :
    ∃ θ φ, (P₁.ofContMDiffSection r θ, P₂.ofContMDiffSection r φ) = q := by
  obtain ⟨_, ⟨P₃'⟩⟩ := exists_squareChartPartition (I := I₀) (F := ℝ × Λ⁺ →L[ℝ] ℝ)
    (V := fun x : X ↦ (Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) x →L[ℝ]
      DensityBundle I₀ X x)
  have h : r - 1 + (1 : ℕ) ≤ r := by simp
  obtain ⟨v, w, hvw⟩ := exists_sobolevMonopoleMap_eq_ofContMDiffSection hs P₁ P₂ P₃ P₄ hr h' A₀ ψ e
  have hL := sobolevGaugeFixedLinearizationL_eq_of_sobolevMonopoleMap_eq_zero hs P₁ P₂ P₀ B P₃ P₃'
    P₄ hr h' A₀ h ψ hslice hq
  rw [hvw, Prod.mk.injEq, sobolevGaugeFixedLinearizationL_def] at hL
  refine (s.isSectionElliptic_gaugeFixedLinearizationSection hs A₀.isConnectionForm ψ
    ).exists_ofContMDiffSection_prod_eq_of_forall_exists_inclusion_eq P₁ P₂ P₃' P₄ one_pos h
      fun k hk x hx ↦ ?_
  have hrk : finrank ℝ (CoordinateSpace n) < 2 * k := by linarith
  have hk' : r - 1 ≤ k := by linarith
  refine ⟨hk', ((P₀.sobolevSpaceProdEquiv P₃ P₃' k).symm
      (0, s.sobolevQuadraticTwoFormSelfDual P₂ P₃ hrk x.2 - P₃.ofContMDiffSection k v),
    -sobolevHalfCliffordOneFormL hs P₁ hrk rfl P₂ P₄ x.1 x.2 - P₄.ofContMDiffSection k w), ?_⟩
  subst hx
  refine Prod.ext ((P₀.sobolevSpaceProdEquiv P₃ P₃' (r - 1)).injective (hL.1.trans ?_))
    (hL.2.trans ?_)
  · refine (congrArg₂ Prod.mk (P₀.inclusion hk').map_zero.symm
      (inclusion_sobolevQuadraticTwoFormSelfDual_sub P₂ P₃ hr hk hrk (by linarith) hk' v x.2)).trans
      ?_
    rw [SquareChartPartition.sobolevSpaceProdEquiv_inclusion,
      ContinuousLinearEquiv.apply_symm_apply]
  · exact inclusion_neg_sobolevHalfCliffordOneFormL_sub hs P₁ P₂ P₄ hr hk hrk (by linarith) hk' w
      x.1 x.2

/-- The gauge-fixing row together with the derivative of the Seiberg–Witten map at `(0, ψ)` is
bijective on `H^r` if `ℒ_ψ` is bijective on smooth sections. -/
private theorem bijective_sobolevGaugeAdjoint_sobolevMonopoleMapDeriv (ψ : Γ(W⁺))
    (hb : Function.Bijective (s.gaugeFixedLinearizationSection hs A₀.isConnectionForm ψ)) :
    Function.Bijective fun q : P₁.sobolevSpace r × P₂.sobolevSpace r ↦
      (SeibergWitten.sobolevGaugeAdjoint P₀ B P₂ hr (P₂.ofContMDiffSection r ψ)
          (P₁.sobolevOneFormEquiv B r q.1, q.2),
        sobolevMonopoleMapDeriv hs P₁ P₃ hr h' (leviCivitaConnection I₀ X) hLC
          A₀.isConnectionForm rfl P₂ P₄ 0 (P₂.ofContMDiffSection r ψ) (q, 0)) := by
  obtain ⟨_, ⟨P₃'⟩⟩ := exists_squareChartPartition (I := I₀) (F := ℝ × Λ⁺ →L[ℝ] ℝ)
    (V := fun x : X ↦ (Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) x →L[ℝ]
      DensityBundle I₀ X x)
  have ht : r - 1 + (1 : ℕ) = r := by simp
  have hL : Function.Bijective
      (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃' P₄ A₀.isConnectionForm ψ ht.le) :=
    ⟨(s.injective_sobolevGaugeFixedLinearizationL_iff hs P₁ P₂ P₃' P₄ _ ψ _).2 hb.1,
      (s.surjective_sobolevGaugeFixedLinearizationL_iff hs P₁ P₂ P₃' P₄ _ ψ ht).2 hb.2⟩
  have h := (((P₀.sobolevSpaceProdEquiv P₃ P₃' (r - 1)).toEquiv.prodCongr
    (.refl (P₄.sobolevSpace (r - 1)))).trans (Equiv.prodAssoc _ _ _)).bijective.comp hL
  refine (congrArg Function.Bijective (funext fun q ↦ Prod.ext ?_ ?_)).mp h
  · exact s.fst_sobolevSpaceProdEquiv_sobolevGaugeFixedLinearizationL hs P₁ P₂ P₀ B P₃ P₃' P₄
      A₀.isConnectionForm hr ht.le ψ q
  · exact (s.sobolevMonopoleMapDeriv_zero_eq_sobolevGaugeFixedLinearizationL hs P₁ P₂ P₀ P₃ P₃' P₄
      A₀.isConnectionForm hr ht.le h' ψ q).symm

/-- **Persistence in Sobolev coordinates.** Let `(A₀, ψ)` be a smooth solution with smooth
perturbation `e₀` and bijective `ℒ_ψ`. If `e l → e₀` in `H^(r - 1)`, then for `l` far along there is
a unique small `p l` in the slice at `(0, ψ)` such that `(0, ψ) + p l` solves the equations with
perturbation `e l`, and `p l → 0`. -/
private theorem exists_tendsto_sobolevMonopoleMap_eq_zero
    {Λ : Type*} {ℓ : Filter Λ} (ψ : Γ(W⁺)) {e : Λ → P₃.sobolevSpace (r - 1)}
    {e₀ : P₃.sobolevSpace (r - 1)} (he : Tendsto e ℓ (𝓝 e₀))
    (h₀ : 𝓕[A₀.isConnectionForm] ((0, P₂.ofContMDiffSection r ψ), e₀) = 0)
    (hb : Function.Bijective (s.gaugeFixedLinearizationSection hs A₀.isConnectionForm ψ)) :
    ∃ p : Λ → P₁.sobolevSpace r × P₂.sobolevSpace r, Tendsto p ℓ (𝓝 0) ∧
      (∀ᶠ l in ℓ, SeibergWitten.sobolevGaugeAdjoint P₀ B P₂ hr (P₂.ofContMDiffSection r ψ)
          (P₁.sobolevOneFormEquiv B r (p l).1, (p l).2) = 0 ∧
        𝓕[A₀.isConnectionForm] ((0, P₂.ofContMDiffSection r ψ) + p l, e l) = 0) ∧
      ∀ᶠ x : (P₁.sobolevSpace r × P₂.sobolevSpace r) × Λ in 𝓝 0 ×ˢ ℓ,
        SeibergWitten.sobolevGaugeAdjoint P₀ B P₂ hr (P₂.ofContMDiffSection r ψ)
          (P₁.sobolevOneFormEquiv B r x.1.1, x.1.2) = 0 →
        𝓕[A₀.isConnectionForm] ((0, P₂.ofContMDiffSection r ψ) + x.1, e x.2) = 0 →
          x.1 = p x.2 := by
  let G := SeibergWitten.sobolevGaugeAdjoint P₀ B P₂ hr (P₂.ofContMDiffSection r ψ) ∘L
    ((P₁.sobolevOneFormEquiv B r).prodCongr (.refl ℝ (P₂.sobolevSpace r))).toContinuousLinearMap
  have hG (q : P₁.sobolevSpace r × P₂.sobolevSpace r) : G q =
      SeibergWitten.sobolevGaugeAdjoint P₀ B P₂ hr (P₂.ofContMDiffSection r ψ)
        (P₁.sobolevOneFormEquiv B r q.1, q.2) := rfl
  have hD := hasStrictFDerivAt_sobolevMonopoleMap hs P₁ P₃ hr h' (leviCivitaConnection I₀ X) hLC
    A₀.isConnectionForm rfl P₂ P₄ ((0, P₂.ofContMDiffSection r ψ), e₀)
  have hb' := bijective_sobolevGaugeAdjoint_sobolevMonopoleMapDeriv hs P₁ P₂ P₀ B P₃ P₄ hr h' A₀ ψ
    hb
  simp only [← hG] at hb' ⊢
  exact hD.exists_tendsto_eq_zero_of_bijective_prodMk hb' h₀ he

end Coordinates

/-! ### Smooth configurations -/

variable {hs} {Λ : Type*} {ℓ : Filter Λ} [PreconnectedSpace X]

omit [PreconnectedSpace X]
  [IsContMDiffRiemannianBundle I₀ ∞ (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))] in
/-- Configurations whose `H^r` coordinates differ from those of `c₀` by `p l → 0` converge to `c₀`
in the `H^r` topology. -/
private theorem tendsto_withSobolevTopologyEquiv_of_sobolevCoordinates_eq
    (c₀ : s.MonopoleConfiguration o hQ b ρ hρ I₀) {q₀ : P₁.sobolevSpace r × P₂.sobolevSpace r}
    (hq₀ : sobolevCoordinates P₁ P₂ r c₀.connection c₀ = q₀)
    {c : Λ → s.MonopoleConfiguration o hQ b ρ hρ I₀}
    {p : Λ → P₁.sobolevSpace r × P₂.sobolevSpace r} (hp : Tendsto p ℓ (𝓝 0))
    (hc : ∀ᶠ l in ℓ, sobolevCoordinates P₁ P₂ r c₀.connection (c l) =
      q₀ + p l) :
    Tendsto (fun l ↦ withSobolevTopologyEquiv P₁ P₂ r (c l)) ℓ
      (𝓝 (withSobolevTopologyEquiv P₁ P₂ r c₀)) := by
  rw [(isInducing_sobolevCoordinates P₁ P₂ r c₀.connection).tendsto_nhds_iff]
  simp only [Function.comp_def, Equiv.symm_apply_apply, hq₀]
  refine Tendsto.congr' (hc.mono fun l hl ↦ hl.symm) ?_
  simpa only [add_zero] using hp.const_add q₀

omit [PreconnectedSpace X]
  [IsContMDiffRiemannianBundle I₀ ∞ (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))] in
/-- A smooth function `g` acts on the `H^r` coordinates of a smooth configuration as the gauge
transformation `e^{i g}` acts on the configuration. The one-form in the coordinates is turned into a
section of the cotangent bundle, and back. -/
private theorem sobolevGaugeTransform_smoothToSobolev_sobolevCoordinates {κ₀ κ : Type*} [Fintype κ₀]
    [Fintype κ]
    (P₀ : SquareChartPartition κ₀ I₀ (ℝ →L[ℝ] ℝ)
      fun x : X ↦ Trivial X ℝ x →L[ℝ] DensityBundle I₀ X x)
    (B : SquareChartPartition κ I₀ ((CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
      fun x : X ↦ (TangentSpace I₀ x →L[ℝ] Trivial X ℝ x) →L[ℝ] DensityBundle I₀ X x)
    (hr : finrank ℝ (CoordinateSpace n) < 2 * r) (A₀ : s.DetConnection I₀) (g : C^∞⟮I₀, X; ℝ⟯)
    (c : s.MonopoleConfiguration o hQ b ρ hρ I₀) :
    ((P₁.sobolevOneFormEquiv B r).symm (SeibergWitten.sobolevGaugeTransform P₀ B P₂ hr
        (Manifold.smoothToSobolev P₀ (r + 1) g) (P₁.sobolevOneFormEquiv B r
          (sobolevCoordinates P₁ P₂ r A₀ c).1, (sobolevCoordinates P₁ P₂ r A₀ c).2)).1,
      (SeibergWitten.sobolevGaugeTransform P₀ B P₂ hr (Manifold.smoothToSobolev P₀ (r + 1) g)
        (P₁.sobolevOneFormEquiv B r (sobolevCoordinates P₁ P₂ r A₀ c).1,
          (sobolevCoordinates P₁ P₂ r A₀ c).2)).2) =
      sobolevCoordinates P₁ P₂ r A₀ (g.circleExp • c) := by
  have hg := sobolevCircleTransform_sobolevCoordinates P₁ P₂ B r A₀ g.circleExp c
  rw [SeibergWitten.sobolevCircleTransform_circleExp P₀ B P₂ hr] at hg
  exact (congrArg (fun y : B.sobolevSpace r × P₂.sobolevSpace r ↦
    ((P₁.sobolevOneFormEquiv B r).symm y.1, y.2)) hg).trans
      (Prod.ext (ContinuousLinearEquiv.symm_apply_apply _ _) rfl)

omit [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))] in
/-- **From the slice to gauge orbits.** Let `S l` be gauge-invariant conditions on smooth
configurations, which are the zeros of continuous maps `F l` in `H^r` coordinates. Suppose that
near the coordinates `q₀` of `c₀`, and for `l` far along `ℓ`, the only zero of `F l` in the slice at
`c₀` is that of `c l`. Then the configurations near `c₀` which satisfy `S l` are gauge equivalent
to `c l`. -/
private theorem eventually_exists_smul_eq_of_slice {κ₀ κ : Type*} [Fintype κ₀] [Fintype κ]
    (P₀ : SquareChartPartition κ₀ I₀ (ℝ →L[ℝ] ℝ)
      fun x : X ↦ Trivial X ℝ x →L[ℝ] DensityBundle I₀ X x)
    (B : SquareChartPartition κ I₀ ((CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
      fun x : X ↦ (TangentSpace I₀ x →L[ℝ] Trivial X ℝ x) →L[ℝ] DensityBundle I₀ X x)
    (hr : finrank ℝ (CoordinateSpace n) < 2 * r) (c₀ : s.MonopoleConfiguration o hQ b ρ hρ I₀)
    {q₀ : P₁.sobolevSpace r × P₂.sobolevSpace r}
    (hq₀ : sobolevCoordinates P₁ P₂ r c₀.connection c₀ = q₀)
    {K : Type*} [TopologicalSpace K] [T1Space K] [Zero K]
    {F : Λ → P₁.sobolevSpace r × P₂.sobolevSpace r → K} (hF : ∀ l, Continuous (F l))
    {S : Λ → s.MonopoleConfiguration o hQ b ρ hρ I₀ → Prop}
    (hS : ∀ l (u : C^∞⟮I₀, X; 𝓡 1, Circle⟯) c, S l c → S l (u • c))
    (hFS : ∀ l c, S l c → F l (sobolevCoordinates P₁ P₂ r c₀.connection c) = 0)
    {p : Λ → P₁.sobolevSpace r × P₂.sobolevSpace r} {c : Λ → s.MonopoleConfiguration o hQ b ρ hρ I₀}
    (hc : ∀ᶠ l in ℓ, sobolevCoordinates P₁ P₂ r c₀.connection (c l) = q₀ + p l)
    (huniq : ∀ᶠ x : (P₁.sobolevSpace r × P₂.sobolevSpace r) × Λ in 𝓝 0 ×ˢ ℓ,
      SeibergWitten.sobolevGaugeAdjoint P₀ B P₂ hr q₀.2
        (P₁.sobolevOneFormEquiv B r x.1.1, x.1.2) = 0 →
      F x.2 (q₀ + x.1) = 0 → x.1 = p x.2) :
    ∀ᶠ x in 𝓝 (withSobolevTopologyEquiv P₁ P₂ r c₀) ×ˢ ℓ,
      S x.2 ((withSobolevTopologyEquiv P₁ P₂ r).symm x.1) →
        ∃ u : C^∞⟮I₀, X; 𝓡 1, Circle⟯, u • (withSobolevTopologyEquiv P₁ P₂ r).symm x.1 = c x.2 := by
  have h := SeibergWitten.eventually_exists_sobolevGaugeTransform_eq_of_slice_of_equiv P₀ B P₂ hr
    (P₁.sobolevOneFormEquiv B r) hF huniq
  have ht : Tendsto (sobolevCoordinates P₁ P₂ r c₀.connection ∘
      (withSobolevTopologyEquiv P₁ P₂ r).symm) (𝓝 (withSobolevTopologyEquiv P₁ P₂ r c₀))
      (𝓝 q₀) := by
    have h := (isInducing_sobolevCoordinates P₁ P₂ r c₀.connection).continuous.tendsto
      (withSobolevTopologyEquiv P₁ P₂ r c₀)
    rwa [Function.comp_apply, Equiv.symm_apply_apply, hq₀] at h
  filter_upwards [(ht.prodMap tendsto_id).eventually h, hc.prod_inr _] with ⟨d, l⟩ hx hcx hsol
  simp only [Prod.map_apply, Function.comp_apply, id] at hx hcx hsol
  obtain ⟨f, hf⟩ := hx fun g ↦
    (congrArg (F l) (sobolevGaugeTransform_smoothToSobolev_sobolevCoordinates P₁ P₂ P₀ B hr
      c₀.connection g _)).trans (hFS l _ (hS l g.circleExp _ hsol))
  rw [← hcx] at hf
  exact exists_smul_eq_of_sobolevGaugeTransform_eq P₁ P₂ P₀ B hr c₀.connection hf

omit [PreconnectedSpace X]
  [IsContMDiffRiemannianBundle I₀ ∞ (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))] in
/-- A pair of smooth sections, added to the coordinates of `c₀`, gives the coordinates of a smooth
configuration. -/
private theorem exists_sobolevCoordinates_eq_add (c₀ : s.MonopoleConfiguration o hQ b ρ hρ I₀)
    {p : P₁.sobolevSpace r × P₂.sobolevSpace r}
    (hp : ∃ θ φ, (P₁.ofContMDiffSection r θ, P₂.ofContMDiffSection r φ) = p) :
    ∃ c : s.MonopoleConfiguration o hQ b ρ hρ I₀, sobolevCoordinates P₁ P₂ r c₀.connection c =
      (0, P₂.ofContMDiffSection r c₀.spinor) + p := by
  obtain ⟨θ, φ, rfl⟩ := hp
  obtain ⟨c, hc⟩ := exists_sobolevCoordinates_eq P₁ P₂ r c₀.connection θ (c₀.spinor + φ)
  exact ⟨c, hc.trans (Prod.ext (zero_add _).symm ((P₂.ofContMDiffSection r).map_add _ _))⟩

omit [PreconnectedSpace X] in
/-- **Persistence in the slice, for smooth configurations.** In the situation of
`exists_tendsto_sobolevMonopoleMap_eq_zero` at the coordinates `(0, ψ₀)` of a smooth configuration
`c₀`, with smooth perturbations, the solutions `(0, ψ₀) + p l` are the coordinates of smooth
configurations `c l`. -/
private theorem exists_sobolevCoordinates_eq_add_of_bijective {κ₀ κ κ₃ κ₄ : Type*}
    [Fintype κ₀] [Fintype κ] [Fintype κ₃] [Fintype κ₄]
    (P₀ : SquareChartPartition κ₀ I₀ (ℝ →L[ℝ] ℝ)
      fun x : X ↦ Trivial X ℝ x →L[ℝ] DensityBundle I₀ X x)
    (B : SquareChartPartition κ I₀ ((CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
      fun x : X ↦ (TangentSpace I₀ x →L[ℝ] Trivial X ℝ x) →L[ℝ] DensityBundle I₀ X x)
    (P₃ : SquareChartPartition κ₃ I₀ (Λ⁺ →L[ℝ] ℝ)
      fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle I₀ X x)
    (P₄ : SquareChartPartition κ₄ I₀ (o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
      fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle I₀ X x)
    (hr : finrank ℝ (CoordinateSpace n) < 2 * r) (h' : r - 1 + 1 ≤ r)
    {c₀ : s.MonopoleConfiguration o hQ b ρ hρ I₀} {e : Λ → Γ(Λ⁺)} {e₀ : Γ(Λ⁺)}
    (he : Tendsto (fun l ↦ P₃.ofContMDiffSection (r - 1) (e l)) ℓ
      (𝓝 (P₃.ofContMDiffSection (r - 1) e₀)))
    (h₀ : sobolevMonopoleMap hs P₁ P₃ hr h' (leviCivitaConnection I₀ X) hLC
      c₀.connection.isConnectionForm rfl P₂ P₄
        ((0, P₂.ofContMDiffSection r c₀.spinor), P₃.ofContMDiffSection (r - 1) e₀) = 0)
    (hb : Function.Bijective
      (s.gaugeFixedLinearizationSection hs c₀.connection.isConnectionForm c₀.spinor)) :
    ∃ (c : Λ → s.MonopoleConfiguration o hQ b ρ hρ I₀)
      (p : Λ → P₁.sobolevSpace r × P₂.sobolevSpace r), Tendsto p ℓ (𝓝 0) ∧
      (∀ᶠ l in ℓ, sobolevCoordinates P₁ P₂ r c₀.connection (c l) =
          (0, P₂.ofContMDiffSection r c₀.spinor) + p l ∧
        sobolevMonopoleMap hs P₁ P₃ hr h' (leviCivitaConnection I₀ X) hLC
          c₀.connection.isConnectionForm rfl P₂ P₄
            (sobolevCoordinates P₁ P₂ r c₀.connection (c l),
              P₃.ofContMDiffSection (r - 1) (e l)) = 0) ∧
      ∀ᶠ x : (P₁.sobolevSpace r × P₂.sobolevSpace r) × Λ in 𝓝 0 ×ˢ ℓ,
        SeibergWitten.sobolevGaugeAdjoint P₀ B P₂ hr (P₂.ofContMDiffSection r c₀.spinor)
          (P₁.sobolevOneFormEquiv B r x.1.1, x.1.2) = 0 →
        sobolevMonopoleMap hs P₁ P₃ hr h' (leviCivitaConnection I₀ X) hLC
          c₀.connection.isConnectionForm rfl P₂ P₄ ((0, P₂.ofContMDiffSection r c₀.spinor) + x.1,
            P₃.ofContMDiffSection (r - 1) (e x.2)) = 0 → x.1 = p x.2 := by
  obtain ⟨p, hp, hsol, huniq⟩ := exists_tendsto_sobolevMonopoleMap_eq_zero hs P₁ P₂ P₀ B P₃ P₄ hr
    h' c₀.connection c₀.spinor he h₀ hb
  -- The solutions `(0, ψ₀) + p l` are smooth, so they are the coordinates of configurations.
  have hsmooth := hsol.mono fun l hl ↦ exists_sobolevCoordinates_eq_add P₁ P₂ c₀
    (exists_ofContMDiffSection_eq_of_sobolevMonopoleMap_eq_zero hs P₁ P₂ P₀ B P₃ P₄ hr h'
      c₀.connection c₀.spinor _ hl.1 hl.2)
  have : Nonempty (s.MonopoleConfiguration o hQ b ρ hρ I₀) := ⟨c₀⟩
  obtain ⟨c, hc⟩ := Filter.skolem.1 hsmooth
  exact ⟨c, p, hp, (hc.and hsol).mono fun l hl ↦ ⟨hl.1, hl.1.symm ▸ hl.2.2⟩, huniq⟩

/-- **Nondegenerate solutions persist.** Let `c₀` be a smooth solution of the Seiberg–Witten
equations with perturbation `η₀` at which the gauge-fixed linearization `ℒ` is bijective. If the
self-dual parts of the smooth perturbations `η l` converge to that of `η₀` in `H^(r - 1)`, `r > 2`,
then for `l` far along there are smooth solutions `c l` with perturbation `η l` which converge to
`c₀` in the `H^r` topology, and every solution with perturbation `η l` which is close enough to `c₀`
is gauge equivalent to `c l`. -/
theorem exists_tendsto_isSolution_of_bijective {κ₃ : Type*} [Fintype κ₃]
    (P₃ : SquareChartPartition κ₃ I₀ (Λ⁺ →L[ℝ] ℝ)
      fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle I₀ X x) (hr : 2 < r)
    {η : Λ → SmoothForm I₀ X ℝ 2} {η₀ : SmoothForm I₀ X ℝ 2}
    (hη : Tendsto (fun l ↦ P₃.ofContMDiffSection (r - 1)
      (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection (η l)))) ℓ
      (𝓝 (P₃.ofContMDiffSection (r - 1)
        (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection η₀)))))
    {c₀ : s.MonopoleConfiguration o hQ b ρ hρ I₀} (hc₀ : c₀.IsSolution hs hLC η₀)
    (hb : Function.Bijective
      (s.gaugeFixedLinearizationSection hs c₀.connection.isConnectionForm c₀.spinor)) :
    ∃ c : Λ → s.MonopoleConfiguration o hQ b ρ hρ I₀,
      Tendsto (fun l ↦ withSobolevTopologyEquiv P₁ P₂ r (c l)) ℓ
        (𝓝 (withSobolevTopologyEquiv P₁ P₂ r c₀)) ∧
      (∀ᶠ l in ℓ, (c l).IsSolution hs hLC (η l)) ∧
      ∀ᶠ x in 𝓝 (withSobolevTopologyEquiv P₁ P₂ r c₀) ×ˢ ℓ,
        ((withSobolevTopologyEquiv P₁ P₂ r).symm x.1).IsSolution hs hLC (η x.2) →
          ∃ u : C^∞⟮I₀, X; 𝓡 1, Circle⟯,
            u • (withSobolevTopologyEquiv P₁ P₂ r).symm x.1 = c x.2 := by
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
  obtain ⟨_, ⟨P₄⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    (V := fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle I₀ X x)
  have hco : sobolevCoordinates P₁ P₂ r c₀.connection c₀ =
      (0, P₂.ofContMDiffSection r c₀.spinor) := Prod.ext (by simp) (by simp)
  have h₀ := (sobolevMonopoleMap_sobolevCoordinates_eq_zero_iff hs P₁ P₃ hr' h' _ hLC rfl P₂ P₄
    c₀.connection c₀).2 hc₀
  rw [hco] at h₀
  obtain ⟨c, p, hp, hc, huniq⟩ := exists_sobolevCoordinates_eq_add_of_bijective P₁ P₂ P₀ B P₃ P₄ hr'
    h' hη h₀ hb
  have hiff (l : Λ) (c : s.MonopoleConfiguration o hQ b ρ hρ I₀) :=
    sobolevMonopoleMap_sobolevCoordinates_eq_zero_iff hs P₁ P₃ hr' h' _ hLC rfl P₂ P₄ c₀.connection
      c (η := η l)
  refine ⟨c, tendsto_withSobolevTopologyEquiv_of_sobolevCoordinates_eq P₁ P₂ c₀ hco hp
      (hc.mono fun _ h ↦ h.1), hc.mono fun l h ↦ (hiff l _).1 h.2,
    eventually_exists_smul_eq_of_slice P₁ P₂ P₀ B hr' c₀ hco
      (F := fun l q ↦ sobolevMonopoleMap hs P₁ P₃ hr' h' (leviCivitaConnection I₀ X) hLC
        c₀.connection.isConnectionForm rfl P₂ P₄ (q, P₃.ofContMDiffSection (r - 1)
          (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection (η l)))))
      (S := fun l c ↦ c.IsSolution hs hLC (η l)) (fun l ↦ ?_)
      (fun l u c h ↦ (isSolution_smul_iff u).2 h) (fun l c ↦ (hiff l c).2)
      (hc.mono fun _ h ↦ h.1) huniq⟩
  exact (contDiff_sobolevMonopoleMap hs P₁ P₃ hr' h' (leviCivitaConnection I₀ X) hLC
    c₀.connection.isConnectionForm rfl P₂ P₄ (n := 0)).continuous.comp (.prodMk_left _)

end TauCeti.SpinCStructure
