/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Curvature
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.MaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric

/-!
# The Weitzenböck formula of the `Spinᶜ` Dirac operator

Let `B` be a Riemannian four-manifold with its Levi-Civita connection, `s` a smooth `Spinᶜ`
structure on `TB` with half-spinor bundles `W⁺` and `W⁻`, and `A'` a connection form on the
determinant circle bundle of `s`. The curvature of the determinant connection is `F_A = i F` for a
real two-form `F` of `B` (`TauCeti.PrincipalBundle.IsConnectionForm.circleCurvature`), and `F♯` is
its two-vector at each point. This file proves the Weitzenböck formula

`D_A⁻ D_A⁺ ψ = ∇_A*∇_A ψ + (Scal / 4) ψ + (1 / 2) C(F_A⁺) ψ`

for smooth sections `ψ` of `W⁺`, and its consequences for the Seiberg–Witten equations
`D_A⁺ ψ = 0`, `F_A⁺ = q(ψ) + η`.

**The formula.** The Lichnerowicz formula of the graded Clifford module `W = W⁺ ⊕ W⁻`
(`CovariantDerivative.IsCliffordCompatible.diracOperator_diracOperator_eq_of_prod`) expresses
`D_A⁻ D_A⁺ - ∇_A*∇_A - Scal / 4` as the Clifford contraction of the twisting curvature, which is
multiplication by `i F / 2`
(`TauCeti.SpinCStructure.twistingCurvature_spinorCovariantDerivative_apply`). In an orthonormal
frame `(1 / 2) ∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) (i F(eᵢ, eⱼ) / 2) ψ = (1 / 2) C(F♯) ψ`, where `C_x` is the Clifford
map `TauCeti.SpinCStructure.cliffordRestriction`, normalized by `C_x(u ∧ w) = i c(u) c(w)` for
`u ⟂ w`; so `C_x(F♯)` is the Clifford action of `F_A = i F`. It depends only on the self-dual part.

**The Seiberg–Witten equations.** The curvature equation is written in two-vectors as
`(F♯ + ⋆F♯) / 2 = q(ψ) + η`, with the Hodge star of the orientation induced by `s`. Then
`C(F_A⁺) ψ = (|ψ|² / 2) ψ + C(η) ψ`, so

`Re⟪D_A⁻ D_A⁺ ψ, ψ⟫ = -Δ|ψ|² / 2 + |∇_A ψ|² + Scal |ψ|² / 4 + |ψ|⁴ / 4 + Re⟪C(η) ψ, ψ⟫ / 2`

at each point, with `Δ = div ∘ grad`. If `D_A⁺ ψ = 0` on a closed manifold, the maximum principle
(`CovariantDerivative.IsMetricCompatible.norm_sq_le_max_of_inner_roughLaplacian_add_le`) and
`|C(η) ψ| ≤ √2 |η| |ψ|` give Witten's bound `|ψ|² ≤ max 0 (sup (2 √2 |η| - Scal))`, and `ψ = 0` when
`2 √2 |η| ≤ Scal`. Solutions are assumed smooth; Sobolev solutions are not treated here.

**The curvature term.** For a two-vector `G` the endomorphism `R_G = Scal / 4 + C(G) / 2` of `W⁺`
(`TauCeti.SpinCStructure.weitzenbockTerm`) is the zeroth-order part of the formula, so that
`D_A⁻ D_A⁺ = ∇_A*∇_A + R_F` and harmonic spinors satisfy `∇_A*∇_A ψ + R_F ψ = 0`. It is bounded by
`K` where `|G| ≤ K` and `|Scal| ≤ K`, and on a compact manifold such a `K` exists for the curvature
of any circle connection.

## Main definitions

* `TauCeti.SpinCStructure.weitzenbockTerm`: the curvature term `R_G` of the formula.

## Main results

* `TauCeti.SpinCStructure.halfSpinorDiracOperator_halfSpinorDiracOperator_eq`: the Weitzenböck
  formula.
* `TauCeti.SpinCStructure.roughLaplacian_add_weitzenbockTerm_eq_zero`: `∇_A*∇_A ψ + R_F ψ = 0` if
  `D_A⁺ ψ = 0`.
* `TauCeti.SpinCStructure.norm_weitzenbockTerm_le`: the bound `‖R_G‖ ≤ K`.
* `TauCeti.SpinCStructure.exists_norm_circleCurvature_le_and_abs_scalarCurvature_le`: a common
  bound for the curvature of a circle connection and the scalar curvature on a compact manifold.
* `TauCeti.SpinCStructure.contMDiffCovariantDerivative_connectionForm`: the `Spinᶜ` connection on a
  half-spinor bundle is smooth.
* `TauCeti.SpinCStructure.halfSpinorDiracOperator_halfSpinorDiracOperator_eq_of_selfDualPart_eq`:
  the formula under the curvature equation.
* `TauCeti.SpinCStructure.re_inner_halfSpinorDiracOperator_halfSpinorDiracOperator_self`: the
  pointwise identity obtained by pairing it with `ψ`.
* `TauCeti.SpinCStructure.norm_sq_le_max_of_halfSpinorDiracOperator_eq_zero`: Witten's bound.
* `TauCeti.SpinCStructure.eq_zero_of_halfSpinorDiracOperator_eq_zero_of_le_scalarCurvature`:
  Witten's vanishing theorem.
* `TauCeti.SpinCStructure.norm_selfDualPart_curvature_le_of_halfSpinorDiracOperator_eq_zero`: the
  bound on `F_A⁺`.

## References

* E. Witten, *Monopoles and four-manifolds*, Math. Res. Lett. 1 (1994), 769–796, §3.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.1–§5.2.
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Theorem II.8.17 and Appendix D.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.SpinCStructure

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
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε ε' : ℂ}

/-- The Clifford contraction of a two-form `F` acting through `i / 2` is half the Clifford map of
the two-vector `F♯` of `F`:
`(1 / 2) ∑ⱼ ∑ₖ c(eⱼ) c(eₖ) ((i F(eⱼ, eₖ) / 2) φ) = (1 / 2) C_x(F♯) φ`. -/
private theorem inv_two_smul_sum_sum_cliffordMul_cliffordMul {X : Type*} [TopologicalSpace X]
    {F : Type*} {E : X → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)] (s : SpinCStructure F E 4)
    {x : X} [FiniteDimensional ℝ (E x)] {κ : Type*} [Fintype κ]
    (e : OrthonormalBasis κ ℝ (E x)) (α : E x [⋀^Fin 2]→L[ℝ] ℝ)
    (φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    (2 : ℝ)⁻¹ • ∑ j, ∑ k, s.cliffordMul o hQ b ρ hρ (neg_neg (1 : ℂ)).symm x (e j)
        (s.cliffordMul o hQ b ρ hρ rfl x (e k) ((α ![e j, e k] / 2 * Complex.I : ℂ) • φ)) =
      (2 : ℝ)⁻¹ • s.cliffordRestriction o hQ b ρ hρ x
        ((alternatingFormEquiv (E x) 2).symm α) φ := by
  have hsum := congrArg ((2 : ℝ)⁻¹ • ·)
    (s.sum_sum_inner_smul_cliffordMul_cliffordMul e ((alternatingFormEquiv (E x) 2).symm α) φ)
  simp only [smul_smul, inv_mul_cancel₀ (two_ne_zero (α := ℝ)), one_smul, Finset.smul_sum,
    inner_alternatingFormEquiv_symm_ιMulti] at hsum
  rw [← hsum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [_root_.map_smul, _root_.map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  congr 1
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_ofNat]
  ring

open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)

/-! ### The curvature term -/

section CurvatureTerm

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceWeitzenbockTerm :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

/-- The curvature two-form `F` of a circle connection at `x`, `F_A = i F`, as a two-vector. -/
local notation "F♯[" hA' ", " x "]" => LinearEquiv.symm (alternatingFormEquiv (TangentSpace IB x) 2)
  (Subtype.val (IsConnectionForm.circleCurvature hA') x)

variable [IB.Boundaryless] in
/-- On a compact Riemannian manifold the curvature two-form of a circle connection, as a field of
two-vectors, and the scalar curvature are bounded by a common constant. -/
theorem exists_norm_circleCurvature_le_and_abs_scalarCurvature_le [CompactSpace B]
    {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]
    [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)]
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) :
    ∃ K, ∀ x : B, ‖F♯[hA, x]‖ ≤ K ∧ |(leviCivitaConnection IB B).scalarCurvature x| ≤ K := by
  have : IsManifold IB (∞ + 1) B := by simpa using (inferInstance : IsManifold IB ∞ B)
  have h₁ : Continuous fun x : B ↦ ‖F♯[hA, x]‖ := by
    simp only [← ContinuousAlternatingMap.sqrt_alternatingFormInner_self]
    exact (hA.circleCurvature.isSmoothForm.contMDiff_alternatingFormInner (n := ∞)
      hA.circleCurvature.isSmoothForm).continuous.sqrt
  have hS : ContMDiff IB 𝓘(ℝ) ∞ fun x : B ↦ (leviCivitaConnection IB B).scalarCurvature x :=
    (leviCivitaConnection IB B).contMDiff_scalarCurvature
  have h₂ : Continuous fun x : B ↦ |(leviCivitaConnection IB B).scalarCurvature x| :=
    hS.continuous.abs
  obtain ⟨K₁, hK₁⟩ := (isCompact_range h₁).bddAbove
  obtain ⟨K₂, hK₂⟩ := (isCompact_range h₂).bddAbove
  exact ⟨max K₁ K₂, fun x ↦
    ⟨(hK₁ ⟨x, rfl⟩).trans (le_max_left _ _), (hK₂ ⟨x, rfl⟩).trans (le_max_right _ _)⟩⟩

variable (o hQ b ρ hρ) (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)

/-- **The curvature term of the Weitzenböck formula** for a two-vector `G` at `x`, the endomorphism
`R_G = Scal / 4 + C_x(G) / 2` of `W⁺_x`, with the scalar curvature of the Levi-Civita connection.
For the two-vector `F♯` of the curvature of a determinant connection `A`, it is the difference
`D_A⁻ D_A⁺ - ∇_A*∇_A` (`TauCeti.SpinCStructure.halfSpinorDiracOperator_halfSpinorDiracOperator_eq`).
-/
def weitzenbockTerm (x : B) (G : ⋀[ℝ]^2 (TangentSpace IB x)) :
    s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] s.halfSpinorBundle o hQ b ρ hρ 1 x :=
  ((leviCivitaConnection IB B).scalarCurvature x / 4) •
      ContinuousLinearMap.id ℝ (s.halfSpinorBundle o hQ b ρ hρ 1 x) +
    (2 : ℝ)⁻¹ • (s.cliffordRestriction o hQ b ρ hρ x G).restrictScalars ℝ

/-- `R_G φ = (Scal / 4) φ + (1 / 2) C_x(G) φ`. -/
theorem weitzenbockTerm_apply {x : B} (G : ⋀[ℝ]^2 (TangentSpace IB x))
    (φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.weitzenbockTerm o hQ b ρ hρ x G φ =
      ((leviCivitaConnection IB B).scalarCurvature x / 4) • φ +
        (2 : ℝ)⁻¹ • s.cliffordRestriction o hQ b ρ hρ x G φ := by
  simp [weitzenbockTerm]

/-- **The curvature term is bounded by the curvatures**: `‖R_G‖ ≤ K` if `‖G‖ ≤ K` and
`|Scal| ≤ K`. -/
theorem norm_weitzenbockTerm_le {x : B} {G : ⋀[ℝ]^2 (TangentSpace IB x)} {K : ℝ} (hG : ‖G‖ ≤ K)
    (hK : |(leviCivitaConnection IB B).scalarCurvature x| ≤ K) :
    ‖s.weitzenbockTerm o hQ b ρ hρ x G‖ ≤ K := by
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans hG
  refine ContinuousLinearMap.opNorm_le_bound _ hK₀ fun φ ↦ ?_
  have h := s.norm_cliffordRestriction_apply_le (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) G φ
  have h2 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [weitzenbockTerm_apply]
  calc _ ≤ ‖((leviCivitaConnection IB B).scalarCurvature x / 4) • φ‖ +
        ‖(2 : ℝ)⁻¹ • s.cliffordRestriction o hQ b ρ hρ x G φ‖ := norm_add_le _ _
    _ ≤ K / 4 * ‖φ‖ + 2⁻¹ * (3 / 2 * K * ‖φ‖) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (four_pos (α := ℝ)),
          Real.norm_of_nonneg (inv_nonneg.2 zero_le_two)]
        gcongr
        exact h.trans (by gcongr)
    _ = K * ‖φ‖ := by ring

end CurvatureTerm

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceWeitzenbock :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

-- The tangent spaces have the dimension of the model space.
local instance (x : B) : Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
    finrank_euclideanSpace_fin⟩

/-- The Hodge star of two-vectors of the tangent space at `x`, for the orientation induced by
`s`. -/
local notation "⋆[" s ", " x "]" =>
  Orientation.hodgeStar (OrthonormalFrameLift.fiberOrientation (s : SpinCStructure _ _ 4)
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x)
    (Eq.symm (Fact.out : finrank ℝ (TangentSpace IB x) = 4) :
      2 + 2 = finrank ℝ (TangentSpace IB x))

/-- The `Spinᶜ` connection `∇_A` on `W⁺`, over the Levi-Civita connection. -/
local notation "∇⁺" => AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
  (SpinCStructure.connectionForm s hs (CovariantDerivative.orthonormalFrameConnectionForm
    (EuclideanSpace ℝ (Fin 4)) (leviCivitaConnection IB B)
      (isMetricCompatible_leviCivitaConnection IB)) A')

/-- The `Spinᶜ` connection on `W⁺` of a connection form is smooth. -/
local notation "smooth∇⁺" hA' => AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
  (F := o.HalfSpinModel hQ b ρ hρ 1) (SpinCStructure.isConnectionForm_connectionForm s hs _ A'
    (CovariantDerivative.isConnectionForm_orthonormalFrameConnectionForm
      (leviCivitaConnection IB B) (isMetricCompatible_leviCivitaConnection IB)) hA') ⊤

/-- The curvature two-form `F` of the determinant connection at `x`, `F_A = i F`
(`TauCeti.PrincipalBundle.IsConnectionForm.circleCurvature`), as a two-vector `F♯` of the tangent
space. -/
local notation "F♯[" hA' ", " x "]" => LinearEquiv.symm (alternatingFormEquiv (TangentSpace IB x) 2)
  (Subtype.val (IsConnectionForm.circleCurvature hA') x)

/-! ### The Weitzenböck formula -/

/-- **The Weitzenböck formula of the `Spinᶜ` Dirac operator** (Lichnerowicz). Let `B` be a
Riemannian four-manifold with its Levi-Civita connection, `s` a smooth `Spinᶜ` structure on `TB`
whose half-spinor bundle `W⁺` has complex rank two, and `A'` a connection form on its determinant
circle bundle, with curvature `F_A = i F`. For a smooth section `ψ` of `W⁺`,

`D_A⁻ D_A⁺ ψ = ∇_A*∇_A ψ + (Scal / 4) ψ + (1 / 2) C(F_A) ψ`,

where `C(F_A)` is the Clifford map `C_x` at the two-vector `F♯` of the real two-form `F`. Only the
self-dual part of `F_A` acts on `W⁺` (`TauCeti.SpinCStructure.cliffordRestriction_hodgeStar`), so
the last term is also `(1 / 2) C(F_A⁺) ψ`. -/
theorem halfSpinorDiracOperator_halfSpinorDiracOperator_eq
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y))) (x : B) :
    haveI := smooth∇⁺ hA'
    s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B)
        (neg_neg (1 : ℂ)).symm (isMetricCompatible_leviCivitaConnection IB)
        (s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) rfl
          (isMetricCompatible_leviCivitaConnection IB) ψ) x =
      (∇⁺).roughLaplacian (leviCivitaConnection IB B) ψ x +
        ((leviCivitaConnection IB B).scalarCurvature x / 4) • ψ x +
          (2 : ℝ)⁻¹ • s.cliffordRestriction o hQ b ρ hρ x
            F♯[hA', x] (ψ x) := by
  have hLC := isMetricCompatible_leviCivitaConnection IB (M := B)
  have hK := s.twistingCurvature_spinorCovariantDerivative_apply (hQ := hQ) (b := b)
    (hρ := hρ) hs h₂ hA' x
  have hcomp := s.isCliffordCompatible_spinorCovariantDerivative (o := o) (hQ := hQ) (b := b)
    (ρ := ρ) (hρ := hρ) hs A' (leviCivitaConnection IB B) hLC
  have hω := s.isConnectionForm_connectionForm hs _ A'
    ((leviCivitaConnection IB B).isConnectionForm_orthonormalFrameConnectionForm hLC) hA'
  have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ 1) hω ⊤
  have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ))) hω ⊤
  simp only [spinorCovariantDerivative_def] at hK hcomp
  rw [halfSpinorDiracOperator_def,
    funext (halfSpinorDiracOperator_def s hs A' (leviCivitaConnection IB B) rfl hLC ψ),
    ← s.inv_two_smul_sum_sum_cliffordMul_cliffordMul (stdOrthonormalBasis ℝ (TangentSpace IB x)),
    hcomp.diracOperator_diracOperator_eq_of_prod
      (fun y w φ ↦ by simp only [spinorCliffordMul_apply, cliffordMulL_apply_apply])
      (s.contMDiff_cliffordMulL hs _) (s.contMDiff_cliffordMulL hs _)
      s.spinorCliffordMul_spinorCliffordMul hψ (stdOrthonormalBasis ℝ (TangentSpace IB x))]
  -- The twisting curvature is `i F / 2`, and `c(eᵢ) c(eⱼ)` preserves `W⁺`.
  simp only [hK, Prod.smul_fst, Prod.fst_sum, spinorCliffordMul_apply, smul_zero, Prod.smul_mk]

omit [IB.Boundaryless] in
variable (o hQ b ρ hρ ε A') in
/-- **The `Spinᶜ` connection on a half-spinor bundle is smooth**: the covariant derivative that the
`Spinᶜ` connection form of a smooth metric connection `∇` on `TB` and a connection form `A'` on the
determinant circle bundle induces on `W^ε`. -/
theorem contMDiffCovariantDerivative_connectionForm
    (cov : CovariantDerivative IB EB (fun x : B ↦ TangentSpace IB x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A') :
    (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ ε)
      (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
        A')).ContMDiffCovariantDerivative ∞ :=
  AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ ε) (s.isConnectionForm_connectionForm hs _ A'
      (cov.isConnectionForm_orthonormalFrameConnectionForm hcov) hA') ⊤

/-- **Harmonic spinors in Weitzenböck form**: if `D_A⁺ ψ = 0` for a smooth positive spinor `ψ`, then
`∇_A*∇_A ψ + R_F ψ = 0` for the curvature term `R_F = Scal / 4 + C(F) / 2` of `F_A = i F`
(`TauCeti.SpinCStructure.weitzenbockTerm`). -/
theorem roughLaplacian_add_weitzenbockTerm_eq_zero
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)))
    (hD : ∀ y, s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) rfl
      (isMetricCompatible_leviCivitaConnection IB) ψ y = 0) (x : B) :
    haveI := smooth∇⁺ hA'
    (∇⁺).roughLaplacian (leviCivitaConnection IB B) ψ x +
      s.weitzenbockTerm o hQ b ρ hρ x F♯[hA', x] (ψ x) = 0 := by
  have h := s.halfSpinorDiracOperator_halfSpinorDiracOperator_eq hs h₂ hA' hψ x
  rw [funext hD, halfSpinorDiracOperator_def] at h
  rw [weitzenbockTerm_apply, ← add_assoc]
  exact h.symm.trans (CovariantDerivative.diracOperator_zero _ _ x)

/-- **The Weitzenböck formula under the curvature equation.** If at `x` the self-dual part
`F⁺ = (F♯ + ⋆F♯) / 2` of the curvature `F_A = i F` satisfies the Seiberg–Witten curvature equation
`F⁺ = q(ψ) + η`, then at `x`

`D_A⁻ D_A⁺ ψ = ∇_A*∇_A ψ + (Scal / 4) ψ + (|ψ|² / 4) ψ + (1 / 2) C(η) ψ`,

since `C(q(ψ)) ψ = (|ψ|² / 2) ψ`. -/
theorem halfSpinorDiracOperator_halfSpinorDiracOperator_eq_of_selfDualPart_eq
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y))) {x : B}
    {η : ⋀[ℝ]^2 (TangentSpace IB x)}
    (hF : (2 : ℝ)⁻¹ • (F♯[hA', x] + ⋆[s, x] F♯[hA', x]) =
      s.quadraticTwoForm o hQ b ρ hρ x (ψ x) + η) :
    haveI := smooth∇⁺ hA'
    s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B)
        (neg_neg (1 : ℂ)).symm (isMetricCompatible_leviCivitaConnection IB)
        (s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) rfl
          (isMetricCompatible_leviCivitaConnection IB) ψ) x =
      (∇⁺).roughLaplacian (leviCivitaConnection IB B) ψ x +
        ((leviCivitaConnection IB B).scalarCurvature x / 4) • ψ x +
          (‖ψ x‖ ^ 2 / 4) • ψ x +
            (2 : ℝ)⁻¹ • s.cliffordRestriction o hQ b ρ hρ x η (ψ x) := by
  rw [s.halfSpinorDiracOperator_halfSpinorDiracOperator_eq hs h₂ hA' hψ x,
    s.cliffordRestriction_apply_of_selfDualPart_eq h₂ hF, smul_add, ← add_assoc]
  congr 2
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  congr 1
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_div, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

/-- The Weitzenböck formula under the curvature equation, paired with `ψ` in the Hermitian metric of
`W⁺`. -/
private theorem re_inner_halfSpinorDiracOperator_halfSpinorDiracOperator_eq_add
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y))) {x : B}
    {η : ⋀[ℝ]^2 (TangentSpace IB x)}
    (hF : (2 : ℝ)⁻¹ • (F♯[hA', x] + ⋆[s, x] F♯[hA', x]) =
      s.quadraticTwoForm o hQ b ρ hρ x (ψ x) + η) :
    haveI := smooth∇⁺ hA'
    (⟪s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B)
        (neg_neg (1 : ℂ)).symm (isMetricCompatible_leviCivitaConnection IB)
        (s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) rfl
          (isMetricCompatible_leviCivitaConnection IB) ψ) x, ψ x⟫_ℂ).re =
      (⟪(∇⁺).roughLaplacian (leviCivitaConnection IB B) ψ x, ψ x⟫_ℂ).re +
        (leviCivitaConnection IB B).scalarCurvature x * ‖ψ x‖ ^ 2 / 4 + ‖ψ x‖ ^ 4 / 4 +
          (⟪s.cliffordRestriction o hQ b ρ hρ x η (ψ x), ψ x⟫_ℂ).re / 2 := by
  have hself : (⟪ψ x, ψ x⟫_ℂ).re = ‖ψ x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (ψ x)
  rw [s.halfSpinorDiracOperator_halfSpinorDiracOperator_eq_of_selfDualPart_eq hs h₂ hA' hψ
    hF]
  simp only [inner_add_left, Complex.add_re, RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_left, RCLike.ofReal_eq_complex_ofReal, Complex.conj_ofReal, Complex.re_ofReal_mul,
    hself]
  ring

omit [IB.Boundaryless] in
/-- The Bochner identity `Re⟪∇_A*∇_A ψ, ψ⟫ = |∇_A ψ|² - Δ|ψ|² / 2`, `Δ = div ∘ grad`, for the
Hermitian metric of `W⁺`. -/
private theorem re_inner_roughLaplacian_self (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y))) (x : B)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace IB x)) :
    haveI := smooth∇⁺ hA'
    (⟪(∇⁺).roughLaplacian (leviCivitaConnection IB B) ψ x, ψ x⟫_ℂ).re =
      ∑ i, ‖(∇⁺) ψ x (e i)‖ ^ 2 - Manifold.laplaceBeltrami IB (fun y ↦ ‖ψ y‖ ^ 2) x / 2 := by
  have := smooth∇⁺ hA'
  let : InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ 1) := InnerProductSpace.complexToReal
  have hmet := AssociatedBundle.isMetricCompatible_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ 1) (s.isConnectionForm_connectionForm hs _ A'
      ((leviCivitaConnection IB B).isConnectionForm_orthonormalFrameConnectionForm
        (isMetricCompatible_leviCivitaConnection IB)) hA')
  rw [← RCLike.re_to_complex, ← inner_real_eq_re_inner ℂ, hmet.laplaceBeltrami_norm_sq hψ x e]
  ring

/-- **The pointwise Weitzenböck identity of a Seiberg–Witten spinor.** If `F_A⁺ = q(ψ) + η` at `x`,
then at `x`, for every orthonormal basis `eᵢ` of the tangent space,

`Re⟪D_A⁻ D_A⁺ ψ, ψ⟫ = -Δ|ψ|² / 2 + ∑ᵢ |∇_(A, eᵢ) ψ|² + Scal |ψ|² / 4 + |ψ|⁴ / 4
  + Re⟪C(η) ψ, ψ⟫ / 2`,

where `Δ = div ∘ grad` is `TauCeti.Manifold.laplaceBeltrami`, so that `-Δ` is the nonnegative
Laplacian. -/
theorem re_inner_halfSpinorDiracOperator_halfSpinorDiracOperator_self
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y))) {x : B}
    {η : ⋀[ℝ]^2 (TangentSpace IB x)}
    (hF : (2 : ℝ)⁻¹ • (F♯[hA', x] + ⋆[s, x] F♯[hA', x]) =
      s.quadraticTwoForm o hQ b ρ hρ x (ψ x) + η)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace IB x)) :
    (⟪s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B)
        (neg_neg (1 : ℂ)).symm (isMetricCompatible_leviCivitaConnection IB)
        (s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) rfl
          (isMetricCompatible_leviCivitaConnection IB) ψ) x, ψ x⟫_ℂ).re =
      -Manifold.laplaceBeltrami IB (fun y ↦ ‖ψ y‖ ^ 2) x / 2 + ∑ i, ‖(∇⁺) ψ x (e i)‖ ^ 2 +
        (leviCivitaConnection IB B).scalarCurvature x * ‖ψ x‖ ^ 2 / 4 + ‖ψ x‖ ^ 4 / 4 +
          (⟪s.cliffordRestriction o hQ b ρ hρ x η (ψ x), ψ x⟫_ℂ).re / 2 := by
  rw [s.re_inner_halfSpinorDiracOperator_halfSpinorDiracOperator_eq_add hs h₂ hA' hψ hF,
    s.re_inner_roughLaplacian_self hs hA' hψ x e]
  ring

/-! ### Witten's bound on a closed four-manifold -/

/-- **Witten's bound on the spinor.** Let `(A, ψ)` be a smooth solution of the Seiberg–Witten
equations `D_A⁺ ψ = 0`, `F_A⁺ = q(ψ) + η` on a closed Riemannian four-manifold. If
`2 √2 |η| - Scal ≤ C` everywhere, then `|ψ|² ≤ max 0 C` everywhere. With `C` the supremum this is
`‖ψ‖²_∞ ≤ max 0 (sup (2 √2 |η| - Scal))`. -/
theorem norm_sq_le_max_of_halfSpinorDiracOperator_eq_zero [CompactSpace B]
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)))
    {η : ∀ y : B, ⋀[ℝ]^2 (TangentSpace IB y)}
    (hD : ∀ y, s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) rfl
      (isMetricCompatible_leviCivitaConnection IB) ψ y = 0)
    (hF : ∀ y, (2 : ℝ)⁻¹ • (F♯[hA', y] + ⋆[s, y] F♯[hA', y]) =
      s.quadraticTwoForm o hQ b ρ hρ y (ψ y) + η y)
    {C : ℝ} (hC : ∀ y, 2 * √2 * ‖η y‖ - (leviCivitaConnection IB B).scalarCurvature y ≤ C)
    (x : B) : ‖ψ x‖ ^ 2 ≤ max 0 C := by
  have := smooth∇⁺ hA'
  let : InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ 1) := InnerProductSpace.complexToReal
  have hmet := AssociatedBundle.isMetricCompatible_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ 1) (s.isConnectionForm_connectionForm hs _ A'
      ((leviCivitaConnection IB B).isConnectionForm_orthonormalFrameConnectionForm
        (isMetricCompatible_leviCivitaConnection IB)) hA')
  have hzero (y : B) : s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B)
      (neg_neg (1 : ℂ)).symm (isMetricCompatible_leviCivitaConnection IB) (fun _ ↦ 0) y = 0 := by
    rw [halfSpinorDiracOperator_def]
    exact CovariantDerivative.diracOperator_zero _ _ y
  have hle (y : B) : ⟪(∇⁺).roughLaplacian (leviCivitaConnection IB B) ψ y, ψ y⟫_ℝ +
      1 / 4 * ‖ψ y‖ ^ 4 ≤ C / 4 * ‖ψ y‖ ^ 2 := by
    -- Pair the Weitzenböck formula with `ψ`: the left side `D⁻ D⁺ ψ` vanishes.
    have h := s.re_inner_halfSpinorDiracOperator_halfSpinorDiracOperator_eq_add hs h₂ hA' hψ (hF y)
    rw [funext hD, hzero, inner_zero_left, Complex.zero_re] at h
    rw [inner_real_eq_re_inner ℂ, RCLike.re_to_complex]
    have hη := s.abs_re_inner_cliffordRestriction_apply_self_le (η y) (ψ y)
    have hCy := mul_le_mul_of_nonneg_right (hC y) (sq_nonneg ‖ψ y‖)
    linarith [neg_le_of_abs_le hη]
  simpa only [div_div_div_cancel_right₀ (four_ne_zero (α := ℝ)), div_one] using
    hmet.norm_sq_le_max_of_inner_roughLaplacian_add_le hψ (by norm_num) hle x

/-- **Witten's vanishing theorem.** On a closed Riemannian four-manifold with `2 √2 |η| ≤ Scal`
everywhere, in particular for `η = 0` and nonnegative scalar curvature, every smooth solution
`(A, ψ)` of the Seiberg–Witten equations `D_A⁺ ψ = 0`, `F_A⁺ = q(ψ) + η` has `ψ = 0`: it is
reducible. -/
theorem eq_zero_of_halfSpinorDiracOperator_eq_zero_of_le_scalarCurvature [CompactSpace B]
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)))
    {η : ∀ y : B, ⋀[ℝ]^2 (TangentSpace IB y)}
    (hD : ∀ y, s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) rfl
      (isMetricCompatible_leviCivitaConnection IB) ψ y = 0)
    (hF : ∀ y, (2 : ℝ)⁻¹ • (F♯[hA', y] + ⋆[s, y] F♯[hA', y]) =
      s.quadraticTwoForm o hQ b ρ hρ y (ψ y) + η y)
    (hscal : ∀ y, 2 * √2 * ‖η y‖ ≤ (leviCivitaConnection IB B).scalarCurvature y) (x : B) :
    ψ x = 0 := by
  have h := s.norm_sq_le_max_of_halfSpinorDiracOperator_eq_zero hs h₂ hA' hψ hD hF
    (C := 0) (fun y ↦ sub_nonpos.2 (hscal y)) x
  rw [max_self] at h
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

/-- **The bound on the self-dual curvature.** For a smooth solution `(A, ψ)` of the Seiberg–Witten
equations `D_A⁺ ψ = 0`, `F_A⁺ = q(ψ) + η` on a closed Riemannian four-manifold with
`2 √2 |η| - Scal ≤ C` everywhere, `|F_A⁺| ≤ max 0 C / (2 √2) + |η|` everywhere, since
`|q(ψ)| = |ψ|² / (2 √2)`. -/
theorem norm_selfDualPart_curvature_le_of_halfSpinorDiracOperator_eq_zero [CompactSpace B]
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)))
    {η : ∀ y : B, ⋀[ℝ]^2 (TangentSpace IB y)}
    (hD : ∀ y, s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) rfl
      (isMetricCompatible_leviCivitaConnection IB) ψ y = 0)
    (hF : ∀ y, (2 : ℝ)⁻¹ • (F♯[hA', y] + ⋆[s, y] F♯[hA', y]) =
      s.quadraticTwoForm o hQ b ρ hρ y (ψ y) + η y)
    {C : ℝ} (hC : ∀ y, 2 * √2 * ‖η y‖ - (leviCivitaConnection IB B).scalarCurvature y ≤ C)
    (x : B) :
    ‖(2 : ℝ)⁻¹ • (F♯[hA', x] + ⋆[s, x] F♯[hA', x])‖ ≤ max 0 C / (2 * √2) + ‖η x‖ := by
  have h := s.norm_sq_le_max_of_halfSpinorDiracOperator_eq_zero hs h₂ hA' hψ hD hF hC x
  have hq : ‖s.quadraticTwoForm o hQ b ρ hρ x (ψ x)‖ = ‖ψ x‖ ^ 2 / (2 * √2) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), s.norm_quadraticTwoForm_sq h₂, div_pow,
      mul_pow, Real.sq_sqrt zero_le_two]
    ring
  rw [hF x]
  refine (norm_add_le _ _).trans ?_
  rw [hq]
  gcongr

end TauCeti.SpinCStructure
