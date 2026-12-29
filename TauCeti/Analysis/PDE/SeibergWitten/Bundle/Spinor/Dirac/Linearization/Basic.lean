/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Clifford.Isomorphism
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothQuadraticTwoForm
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Adjoint
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.OneForm
public import TauCeti.Analysis.PDE.SeibergWitten.GaugeLaplacian
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.SelfDual
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SelfDualQuadraticTwoForm
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothHalfSpinor.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Complexification
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.HilbertSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Injectivity of the gauge-fixed linearized Seiberg–Witten equations at a large spinor

Let `B` be a closed Riemannian four-manifold with its Levi-Civita connection, `s` a smooth `Spinᶜ`
structure on `TB` with half-spinor bundles `W⁺` and `W⁻`, `A` a connection on the determinant
circle bundle of `s` and `ψ` a smooth section of `W⁺`. The Seiberg–Witten equations with
perturbation `η` are `F_A⁺ = q(ψ) + η` and `D_A⁺ ψ = 0`. Vary the connection by `i θ`, for a smooth
real one-form `θ`, and the spinor by a smooth section `φ` of `W⁺`. The linearization of the
equations at `(A, ψ)`, with the gauge-fixing row, consists of

* the gauge row `d₀*(θ♯, φ) = 2 div θ♯ + Re⟪i ψ, φ⟫` (`TauCeti.SeibergWitten.gaugeAdjoint`);
* the curvature row `d⁺θ - q'(ψ, φ)`, where `d⁺θ = (dθ + ⋆dθ) / 2` and `q'` is the polarization of
  `q` (`TauCeti.SpinCStructure.curvatureRow`);
* the Dirac row `D_A⁺ φ + (i / 2) c(θ♯) ψ` (`TauCeti.SpinCStructure.diracRow`).

It does not involve `η`. This file defines the linearization
(`TauCeti.SpinCStructure.gaugeFixedLinearization`) and proves that it is injective on smooth
variations once `|ψ|²` is large compared with `|∇_A ψ|`: if `|ψ|² ≥ m` and
`|∇_(A, v) ψ| ≤ κ |v|`, then

`(m / 4 - 3 κ) ∫ (|θ|² + |φ|²) ≤`
`∫ (|d₀*(θ♯, φ)|² / 4 + |d⁺θ - q'(ψ, φ)|² + |D_A⁺ φ + (i / 2) c(θ♯) ψ|²)`

(`TauCeti.SpinCStructure.mul_integral_norm_sq_le_integral_gaugeFixedLinearization`).

For `ψ = √r u` with `u` nowhere zero, `m` grows like `r` and `κ` like `√r`. So for large `r` the
left side is at least `c r ∫ (|θ|² + |φ|²)`, with `c` independent of `r`
(`TauCeti.SpinCStructure.`
`exists_forall_mul_integral_norm_sq_le_integral_gaugeFixedLinearization_sqrt_smul`), and the kernel
is trivial (`TauCeti.SpinCStructure.`
`exists_forall_eq_zero_of_gaugeFixedLinearization_sqrt_smul_eq_zero`). This is the situation of
Taubes's solution `(A₀, √r u₀)` on a symplectic four-manifold, where `u₀` is the canonical
spinor.

## The proof

Expand the three squares at a point. The zeroth-order terms add up to `|ψ|² (|θ|² + |φ|²) / 4`, up
to nonnegative terms: Clifford multiplication gives `|c(θ♯) ψ|² = |θ|² |ψ|²`, and
`|q'(ψ, φ)|² = (|ψ|² |φ|² - Re⟪i ψ, φ⟫²) / 2`
(`TauCeti.SpinCStructure.norm_twoFormEquiv_symm_quadraticTwoFormPolarBundle_sq`), whose defect
along the infinitesimal gauge direction `i ψ` is compensated by the gauge row. The cross terms
contain first derivatives of `θ` and `φ`. The formula for `D_A⁻ (c(θ♯) (i ψ))`
(`TauCeti.SpinCStructure.halfSpinorDiracOperator_cliffordMul_metricDual`) rewrites them as
`Re⟪D_A⁺ φ, c(θ♯) (i ψ)⟫ - Re⟪φ, D_A⁻ (c(θ♯) (i ψ))⟫`, whose integral vanishes because `D_A⁺` and
`D_A⁻` are formal adjoints, plus terms bounded by `6 κ |θ| |φ|`. No equation is imposed on
`(A, ψ)`.

## Main definitions

* `TauCeti.SpinCStructure.curvatureRow`, `TauCeti.SpinCStructure.diracRow`: the linearizations of
  the curvature and Dirac equations.
* `TauCeti.SpinCStructure.gaugeFixedLinearization`: the gauge, curvature and Dirac rows together.

## Main results

* `TauCeti.SpinCStructure.mul_integral_norm_sq_le_integral_gaugeFixedLinearization`: the `L²`
  estimate.
* `TauCeti.SpinCStructure.eq_zero_of_gaugeFixedLinearization_eq_zero`: the kernel is trivial if
  `12 κ < m`.
* `TauCeti.SpinCStructure.`
  `exists_forall_mul_integral_norm_sq_le_integral_gaugeFixedLinearization_sqrt_smul`: the estimate
  at `√r u` for large `r`, with a constant proportional to `r`.
* `TauCeti.SpinCStructure.exists_forall_eq_zero_of_gaugeFixedLinearization_sqrt_smul_eq_zero`: the
  kernel at `√r u` is trivial for large `r`.
* `TauCeti.SpinCStructure.exists_forall_injOn_gaugeFixedLinearization_sqrt_smul`: for large `r` a
  smooth variation is determined by its linearization at `√r u`.
* `TauCeti.SpinCStructure.mul_integral_norm_sq_le_integral_gaugeAdjoint_add_mul_re_inner`: the `L²`
  estimate holds uniformly when `t Re⟪i ψ, φ⟫`, `t ≥ 0`, is added to the gauge row.
* `TauCeti.SpinCStructure.`
  `exists_forall_eq_zero_of_gaugeAdjoint_add_mul_re_inner_sqrt_smul_sq_le_mul`: injectivity at
  `√r u` for large `r` persists, uniformly in `t ≥ 0`, under perturbations of order zero that are
  bounded independently of `r`.
* `TauCeti.SpinCStructure.`
  `exists_forall_exists_le_norm_sqrt_smul_sq_and_norm_covariantDerivative_sqrt_smul_le_and_mul_lt`:
  at `√r u` for large `r`, the covariant derivative is small against the square of the norm.
* `TauCeti.SpinCStructure.gaugeFixedLinearization_add`, `gaugeFixedLinearization_smul`,
  `gaugeFixedLinearization_sub` and the same lemmas for `curvatureRow` and `diracRow`: real
  linearity in the variation.
* `TauCeti.SpinCStructure.contMDiff_diracRow`,
  `TauCeti.SpinCStructure.continuous_norm_curvatureRow_sq`: regularity of the rows at smooth data.
* `TauCeti.SpinCStructure.curvatureRow_mem_selfDualForms`: the curvature row is self-dual.
* `TauCeti.SpinCStructure.abs_re_inner_halfSpinorDiracOperator_cliffordMul_I_smul_sub_le`: the
  first-order terms of the linearization, paired with a spinor, up to an error controlled by
  `|∇_A ψ|`.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §4.6.
-/

public section

noncomputable section

open Bundle Manifold Module MeasureTheory CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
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
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)

/-- Smoothness of a section of `W^ε`. -/
local notation "Smooth[" ε "] " ψ => ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) ∞
  (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y))

/-! ### The self-dual rows at a point -/

variable [FiniteDimensional ℝ EB] [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceLinearization (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
    finrank_euclideanSpace_fin⟩

/-- The Hodge star of two-vectors of the tangent space at `x`, for the orientation induced by
`s`. -/
local notation "⋆[" s ", " x "]" =>
  Orientation.hodgeStar (OrthonormalFrameLift.fiberOrientation (s : SpinCStructure _ _ 4)
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x)
    (Eq.symm (Fact.out : finrank ℝ (TangentSpace IB x) = 4) :
      2 + 2 = finrank ℝ (TangentSpace IB x))

/-- The polarization `q'(ψ, φ)` at `x`, as a two-vector. -/
local notation "q'[" s ", " ψ ", " φ "]" => LinearEquiv.symm (SpinCStructure.twoFormEquiv hQ b s _)
  (SpinCStructure.quadraticTwoFormPolarBundle o hQ b ρ hρ s _ ψ φ)

/-- The exterior derivative `dθ` of a smooth one-form at `x`, as a two-vector. -/
local notation "d♯[" θ ", " x "]" => LinearEquiv.symm (alternatingFormEquiv (TangentSpace IB x) 2)
  (Subtype.val (mextDerivₗ IB 1 θ) x)

/-- **The curvature row** `d⁺θ - q'(ψ, φ)` of the linearized Seiberg–Witten equations at a
configuration with spinor `ψ`, in the direction `(i θ, φ)`: the derivative of `F_A⁺ - q(ψ)`, as a
two-vector. Here `d⁺θ = (dθ + ⋆dθ) / 2` and `q'` is the polarization of `q`
(`TauCeti.SpinCStructure.quadraticTwoFormPolarBundle`). -/
def curvatureRow (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)
    (p : SmoothForm IB B ℝ 1 × (∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)) (x : B) :
    ⋀[ℝ]^2 (TangentSpace IB x) :=
  (2 : ℝ)⁻¹ • (d♯[p.1, x] + ⋆[s, x] d♯[p.1, x]) - q'[s, ψ x, p.2 x]

theorem curvatureRow_apply (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)
    (p : SmoothForm IB B ℝ 1 × (∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)) (x : B) :
    s.curvatureRow ψ p x =
      (2 : ℝ)⁻¹ • (d♯[p.1, x] + ⋆[s, x] d♯[p.1, x]) - q'[s, ψ x, p.2 x] :=
  (rfl)

/-- The curvature row is additive in the variation. -/
theorem curvatureRow_add (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)
    (p p' : SmoothForm IB B ℝ 1 × (∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)) (x : B) :
    s.curvatureRow ψ (p + p') x = s.curvatureRow ψ p x + s.curvatureRow ψ p' x := by
  simp only [curvatureRow_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add,
    Submodule.coe_add]
  module

/-- The curvature row commutes with multiplication of the variation by a real constant. -/
theorem curvatureRow_smul (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y) (a : ℝ)
    (p : SmoothForm IB B ℝ 1 × (∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)) (x : B) :
    s.curvatureRow ψ (a • p) x = a • s.curvatureRow ψ p x := by
  simp only [curvatureRow_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
    _root_.map_smul, Submodule.coe_smul]
  module

/-- The curvature row is subtractive in the variation. -/
theorem curvatureRow_sub (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)
    (p p' : SmoothForm IB B ℝ 1 × (∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)) (x : B) :
    s.curvatureRow ψ (p - p') x = s.curvatureRow ψ p x - s.curvatureRow ψ p' x := by
  rw [eq_sub_iff_add_eq, ← curvatureRow_add, sub_add_cancel]

/-- **The curvature row is self-dual.** -/
theorem curvatureRow_mem_selfDualForms (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)
    (p : SmoothForm IB B ℝ 1 × (∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)) (x : B) :
    s.curvatureRow ψ p x ∈ s.selfDualForms o b x :=
  sub_mem (s.smul_add_hodgeStar_mem_selfDualForms _)
    (s.twoFormEquiv_symm_quadraticTwoFormPolarBundle_mem_selfDualForms _ _)

/-- For a two-vector `α` at `x`, the norm of `(α + ⋆α) / 2 - q'(ψ, φ)`. -/
private theorem norm_sub_twoFormEquiv_symm_quadraticTwoFormPolarBundle_sq
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) {x : B} (α : ⋀[ℝ]^2 (TangentSpace IB x))
    (ψ φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    ‖(2 : ℝ)⁻¹ • (α + ⋆[s, x] α) - q'[s, ψ, φ]‖ ^ 2 =
      ‖(2 : ℝ)⁻¹ • (α + ⋆[s, x] α)‖ ^ 2 -
        (⟪φ, s.cliffordRestriction o hQ b ρ hρ x α ψ⟫_ℂ).re +
          (‖ψ‖ ^ 2 * ‖φ‖ ^ 2 - (⟪Complex.I • ψ, φ⟫_ℂ).re ^ 2) / 2 := by
  rw [norm_sub_sq_real, s.norm_twoFormEquiv_symm_quadraticTwoFormPolarBundle_sq h₂, real_inner_comm,
    inner_twoFormEquiv_symm_quadraticTwoFormPolarBundle, cliffordRestriction_selfDualPart]
  ring

/-! ### The gauge-fixed linearization -/

variable [T2Space B] [SigmaCompactSpace B] [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceLinearization :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

/-- The `Spinᶜ` connection `∇_A` on `W⁺`, over the Levi-Civita connection. -/
local notation "∇⁺" => AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
  (SpinCStructure.connectionForm s hs (CovariantDerivative.orthonormalFrameConnectionForm
    (EuclideanSpace ℝ (Fin 4)) (leviCivitaConnection IB B)
      (isMetricCompatible_leviCivitaConnection IB)) A')

/-- The chiral Dirac operator `D_A⁺ : Γ(W⁺) → Γ(W⁻)`, over the Levi-Civita connection. -/
local notation "D⁺" => SpinCStructure.halfSpinorDiracOperator o hQ b ρ hρ s hs A'
  (leviCivitaConnection IB B) (Eq.refl (-(1 : ℂ))) (isMetricCompatible_leviCivitaConnection IB)

/-- The chiral Dirac operator `D_A⁻ : Γ(W⁻) → Γ(W⁺)`, over the Levi-Civita connection. -/
local notation "D⁻" => SpinCStructure.halfSpinorDiracOperator o hQ b ρ hρ s hs A'
  (leviCivitaConnection IB B) (Eq.symm (neg_neg (1 : ℂ)))
    (isMetricCompatible_leviCivitaConnection IB)

/-- Clifford multiplication `c(v) : W⁺ → W⁻` at `x`. -/
local notation "c⁺[" x "]" => SpinCStructure.cliffordMul s o hQ b ρ hρ (Eq.refl (-(1 : ℂ))) x

/-- The metric dual `θ♯` of a smooth one-form. -/
local notation:max θ "♯" => RoughForm.metricDual (Subtype.val θ)

variable (A') in
/-- **The Dirac row** `D_A⁺ φ + (i / 2) c(θ♯) ψ` of the linearized Seiberg–Witten equations at
`(A, ψ)`, in the direction `(i θ, φ)`: the derivative of `D_A⁺ ψ`. The connection on the tangent
bundle is the Levi-Civita connection. -/
def diracRow (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)
    (p : SmoothForm IB B ℝ 1 × (∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)) (x : B) :
    s.halfSpinorBundle o hQ b ρ hρ (-1) x :=
  (D⁺) p.2 x + (Complex.I / 2) • c⁺[x] (p.1♯ x) (ψ x)

theorem diracRow_apply (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)
    (p : SmoothForm IB B ℝ 1 × (∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)) (x : B) :
    s.diracRow hs A' ψ p x = (D⁺) p.2 x + (Complex.I / 2) • c⁺[x] (p.1♯ x) (ψ x) :=
  (rfl)

/-- The Dirac row is additive in the variation, at a point where the spinor components are
differentiable. -/
theorem diracRow_add (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)
    {p p' : SmoothForm IB B ℝ 1 × (∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)} {x : B}
    (hp : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (p.2 y)) x)
    (hp' : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (p'.2 y)) x) :
    s.diracRow hs A' ψ (p + p') x = s.diracRow hs A' ψ p x + s.diracRow hs A' ψ p' x := by
  simp only [diracRow_apply, halfSpinorDiracOperator_def, Prod.fst_add, Prod.snd_add,
    CovariantDerivative.diracOperator_add _ _ hp hp', Submodule.coe_add, RoughForm.metricDual_add,
    Pi.add_apply, map_add, LinearMap.add_apply, smul_add]
  abel

/-- The Dirac row commutes with multiplication of the variation by a real constant, at a point where
the spinor component is differentiable. -/
theorem diracRow_smul (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y) (a : ℝ)
    {p : SmoothForm IB B ℝ 1 × (∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)} {x : B}
    (hp : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (p.2 y)) x) :
    s.diracRow hs A' ψ (a • p) x = a • s.diracRow hs A' ψ p x := by
  simp only [diracRow_apply, halfSpinorDiracOperator_def, Prod.smul_fst, Prod.smul_snd,
    CovariantDerivative.diracOperator_const_smul _ _ a hp, Submodule.coe_smul,
    RoughForm.metricDual_smul, Pi.smul_apply, _root_.map_smul, LinearMap.smul_apply, smul_add,
    smul_comm a (Complex.I / 2)]

/-- The Dirac row is subtractive in the variation, at a point where the spinor components are
differentiable. -/
theorem diracRow_sub (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)
    {p p' : SmoothForm IB B ℝ 1 × (∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)} {x : B}
    (hp : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (p.2 y)) x)
    (hp' : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (p'.2 y)) x) :
    s.diracRow hs A' ψ (p - p') x = s.diracRow hs A' ψ p x - s.diracRow hs A' ψ p' x := by
  rw [eq_sub_iff_add_eq, ← s.diracRow_add hs ψ (mdifferentiableAt_sub_section hp hp') hp',
    sub_add_cancel]

variable (A') in
/-- **The gauge-fixed linearization of the Seiberg–Witten equations** at `(A, ψ)`, in the direction
`(i θ, φ)`: the gauge row `d₀*(θ♯, φ)` (`TauCeti.SeibergWitten.gaugeAdjoint`), the curvature row
`d⁺θ - q'(ψ, φ)` (`TauCeti.SpinCStructure.curvatureRow`) and the Dirac row
`D_A⁺ φ + (i / 2) c(θ♯) ψ` (`TauCeti.SpinCStructure.diracRow`). -/
def gaugeFixedLinearization (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)
    (p : SmoothForm IB B ℝ 1 × (∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)) (x : B) :
    ℝ × ⋀[ℝ]^2 (TangentSpace IB x) × s.halfSpinorBundle o hQ b ρ hρ (-1) x :=
  (SeibergWitten.gaugeAdjoint IB ψ (p.1♯, p.2) x, s.curvatureRow ψ p x, s.diracRow hs A' ψ p x)

theorem gaugeFixedLinearization_apply (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)
    (p : SmoothForm IB B ℝ 1 × (∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)) (x : B) :
    s.gaugeFixedLinearization hs A' ψ p x =
      (SeibergWitten.gaugeAdjoint IB ψ (p.1♯, p.2) x, s.curvatureRow ψ p x,
        s.diracRow hs A' ψ p x) :=
  (rfl)

/-- The gauge-fixed linearization vanishes at a point exactly when its three rows do. -/
theorem gaugeFixedLinearization_eq_zero_iff {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    {p : SmoothForm IB B ℝ 1 × (∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)} {x : B} :
    s.gaugeFixedLinearization hs A' ψ p x = 0 ↔
      SeibergWitten.gaugeAdjoint IB ψ (p.1♯, p.2) x = 0 ∧ s.curvatureRow ψ p x = 0 ∧
        s.diracRow hs A' ψ p x = 0 := by
  rw [gaugeFixedLinearization_apply, Prod.mk_eq_zero, Prod.mk_eq_zero]

/-- The gauge-fixed linearization is additive in the variation, at a point where the spinor
components are differentiable. -/
theorem gaugeFixedLinearization_add (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)
    {p p' : SmoothForm IB B ℝ 1 × (∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)} {x : B}
    (hp : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (p.2 y)) x)
    (hp' : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (p'.2 y)) x) :
    s.gaugeFixedLinearization hs A' ψ (p + p') x =
      s.gaugeFixedLinearization hs A' ψ p x + s.gaugeFixedLinearization hs A' ψ p' x := by
  have h := SeibergWitten.gaugeAdjoint_add (I := IB) ψ (p := (p.1♯, p.2)) (q := (p'.1♯, p'.2))
    (p.1.mdifferentiableAt_metricDual x) (p'.1.mdifferentiableAt_metricDual x)
  simp only [gaugeFixedLinearization_apply, curvatureRow_add, s.diracRow_add hs ψ hp hp',
    Prod.fst_add, Prod.snd_add, Submodule.coe_add, RoughForm.metricDual_add, Prod.mk_add_mk, ← h]

/-- The gauge-fixed linearization commutes with multiplication of the variation by a real constant,
at a point where the spinor component is differentiable. -/
theorem gaugeFixedLinearization_smul (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y) (a : ℝ)
    {p : SmoothForm IB B ℝ 1 × (∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)} {x : B}
    (hp : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (p.2 y)) x) :
    s.gaugeFixedLinearization hs A' ψ (a • p) x = a • s.gaugeFixedLinearization hs A' ψ p x := by
  have h := SeibergWitten.gaugeAdjoint_smul (I := IB) ψ a (p := (p.1♯, p.2))
    (p.1.mdifferentiableAt_metricDual x)
  simp only [gaugeFixedLinearization_apply, curvatureRow_smul, s.diracRow_smul hs ψ a hp,
    Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, RoughForm.metricDual_smul, Prod.smul_mk,
    smul_eq_mul, ← h]

/-- The gauge-fixed linearization is subtractive in the variation, at a point where the spinor
components are differentiable. -/
theorem gaugeFixedLinearization_sub (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)
    {p p' : SmoothForm IB B ℝ 1 × (∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)} {x : B}
    (hp : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (p.2 y)) x)
    (hp' : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (p'.2 y)) x) :
    s.gaugeFixedLinearization hs A' ψ (p - p') x =
      s.gaugeFixedLinearization hs A' ψ p x - s.gaugeFixedLinearization hs A' ψ p' x := by
  rw [eq_sub_iff_add_eq,
    ← s.gaugeFixedLinearization_add hs ψ (mdifferentiableAt_sub_section hp hp') hp',
    sub_add_cancel]

/-! ### The pointwise estimate -/

/-- The connection `∇_A` on `W⁺` is complex linear. -/
private theorem covariantDerivative_I_smul
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    {x : B} (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)) x)
    (v : TangentSpace IB x) :
    (∇⁺) (fun y ↦ Complex.I • ψ y) x v = Complex.I • (∇⁺) ψ x v :=
  AssociatedBundle.covariantDerivative_const_smul (𝕜 := ℂ) _ hψ Complex.I v

/-- A bound `κ` with `‖∇_(A, v) ψ‖ ≤ κ ‖v‖` for every tangent vector `v` at `x` is nonnegative. -/
theorem nonneg_of_forall_norm_covariantDerivative_le
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} {x : B} {κ : ℝ}
    (hκ : ∀ v, ‖(∇⁺) ψ x v‖ ≤ κ * ‖v‖) : 0 ≤ κ := by
  have : Nontrivial (TangentSpace IB x) :=
    nontrivial_of_finrank_eq_succ (n := 3) (Fact.out : finrank ℝ (TangentSpace IB x) = 4)
  obtain ⟨v, hv⟩ := exists_norm_eq (TangentSpace IB x) zero_le_one
  exact (norm_nonneg _).trans ((hκ v).trans_eq (by rw [hv, mul_one]))

/-- If `‖∇_(A, v) ψ‖ ≤ κ ‖v‖` at `x`, then `‖D_A⁺ (i ψ)‖ ≤ 4 κ` there. -/
private theorem norm_halfSpinorDiracOperator_I_smul_le
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    {x : B} (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)) x) {κ : ℝ} (hκ₀ : 0 ≤ κ)
    (hκ : ∀ v, ‖(∇⁺) ψ x v‖ ≤ κ * ‖v‖) :
    ‖(D⁺) (fun y ↦ Complex.I • ψ y) x‖ ≤ 4 * κ := by
  let e := (stdOrthonormalBasis ℝ (TangentSpace IB x)).reindex
    (finCongr (Fact.out : finrank ℝ (TangentSpace IB x) = 4))
  refine (s.norm_halfSpinorDiracOperator_le hs A' _ rfl _ _ x e).trans ?_
  calc _ ≤ √(Fintype.card (Fin 4)) * √(∑ _i : Fin 4, κ ^ 2) := by
        gcongr with i
        rw [covariantDerivative_I_smul s hs hψ, norm_smul, Complex.norm_I, one_mul]
        simpa [e.orthonormal.1 i] using hκ (e i)
    _ = 4 * κ := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_eq_iff_mul_self_eq (by positivity)
          (by positivity)]
        simp
        ring

/-- **The Dirac operator of `c(θ♯) (i ψ)`**, paired with a positive spinor `φ`. -/
private theorem re_inner_halfSpinorDiracOperator_cliffordMul_I_smul
    (θ : SmoothForm IB B ℝ 1)
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    {x : B} (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)) x)
    (φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    (⟪φ, (D⁻) (fun y ↦ c⁺[y] (θ♯ y) (Complex.I • ψ y)) x⟫_ℂ).re =
      (⟪φ, s.cliffordRestriction o hQ b ρ hρ x d♯[θ, x] (ψ x)⟫_ℂ).re -
        Manifold.divergence IB θ♯ x * (⟪Complex.I • ψ x, φ⟫_ℂ).re -
          (⟪φ, s.cliffordMul o hQ b ρ hρ (neg_neg (1 : ℂ)).symm x (θ♯ x)
              ((D⁺) (fun y ↦ Complex.I • ψ y) x) +
            (2 : ℝ) • Complex.I • (∇⁺) ψ x (θ♯ x)⟫_ℂ).re := by
  have hχ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (Complex.I • ψ y)) x := by
    simpa only [ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply] using
      ((contMDiff_smulIEquiv_bundle (n := 1) x).mdifferentiableAt one_ne_zero).clm_bundle_apply hψ
  have hsymm : (⟪Complex.I • ψ x, φ⟫_ℂ).re = (⟪φ, Complex.I • ψ x⟫_ℂ).re :=
    inner_re_symm (𝕜 := ℂ) _ _
  rw [s.halfSpinorDiracOperator_cliffordMul_metricDual hs A' θ hχ,
    covariantDerivative_I_smul s hs hψ, hsymm]
  simp only [_root_.map_smul, inner_sub_right, inner_add_right, inner_neg_right, inner_smul_right,
    inner_smul_right_eq_smul, Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.smul_re,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, smul_eq_mul]
  ring

/-- **The first-order identity for `D_A⁻ (c(θ♯) (i ψ))`.** At a point `x` where
`‖∇_(A, v) ψ‖ ≤ κ ‖v‖` for every tangent vector `v`, the pairing of `D_A⁻ (c(θ♯) (i ψ))` with a
positive spinor `φ` is `Re⟪φ, C(dθ) ψ⟫ - (div θ♯) Re⟪i ψ, φ⟫`, up to an error of size at most
`6 κ ‖θ♯‖ ‖φ‖`. -/
theorem abs_re_inner_halfSpinorDiracOperator_cliffordMul_I_smul_sub_le
    (θ : SmoothForm IB B ℝ 1)
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    {x : B} (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)) x) {κ : ℝ}
    (hκ : ∀ v, ‖(∇⁺) ψ x v‖ ≤ κ * ‖v‖) (φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    |(⟪φ, s.cliffordRestriction o hQ b ρ hρ x d♯[θ, x] (ψ x)⟫_ℂ).re -
        Manifold.divergence IB θ♯ x * (⟪Complex.I • ψ x, φ⟫_ℂ).re -
          (⟪φ, (D⁻) (fun y ↦ c⁺[y] (θ♯ y) (Complex.I • ψ y)) x⟫_ℂ).re| ≤
      6 * κ * (‖θ♯ x‖ * ‖φ‖) := by
  have hκ₀ := s.nonneg_of_forall_norm_covariantDerivative_le hs hκ
  rw [re_inner_halfSpinorDiracOperator_cliffordMul_I_smul s hs θ hψ, sub_sub_cancel]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  calc _ ≤ ‖φ‖ * (‖θ♯ x‖ * (4 * κ) + 2 * (κ * ‖θ♯ x‖)) := by
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_cliffordMul, norm_smul, norm_smul, Complex.norm_I, one_mul, Real.norm_two]
        gcongr
        · exact norm_halfSpinorDiracOperator_I_smul_le s hs hψ hκ₀ hκ
        · exact hκ _
    _ = _ := by ring

/-- **The scalar algebra of the pointwise estimate.** The expansions of the three rows, with `Y`,
`S`, `P` the lengths of `θ♯`, `ψ`, `φ`, `δ = div θ♯`, `g = Re⟪i ψ, φ⟫`,
`c = Re⟪φ, C(dθ) ψ⟫` and `E = Re⟪φ, D_A⁻ (c(θ♯) (i ψ))⟫`. -/
private theorem pointwise_estimate_aux {Y S P δ g κ a d c R₂ R₃ T E t : ℝ}
    (hR₂ : R₂ = a - c + (S ^ 2 * P ^ 2 - g ^ 2) / 2)
    (hR₃ : R₃ = d + T + (Y * S) ^ 2 / 4) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hg : g ^ 2 ≤ S ^ 2 * P ^ 2) (hE : |c - δ * g - E| ≤ 6 * κ * (Y * P)) (hκ : 0 ≤ κ)
    (ht : 0 ≤ t) :
    (S ^ 2 / 4 - 3 * κ) * (Y ^ 2 + P ^ 2) + (T - E) ≤
      (2 * δ + g + t * g) ^ 2 / (4 * (1 + t)) + R₂ + R₃ := by
  subst hR₂ hR₃
  -- The cross term `δ g` does not depend on `t`.
  have hsq : (2 * δ + g + t * g) ^ 2 / (4 * (1 + t)) =
      δ ^ 2 / (1 + t) + δ * g + (1 + t) * g ^ 2 / 4 := by
    field_simp
    ring
  have hδ : 0 ≤ δ ^ 2 / (1 + t) := by positivity
  rw [hsq]
  nlinarith [le_abs_self (c - δ * g - E), mul_nonneg hκ (sq_nonneg (Y - P)),
    mul_nonneg ht (sq_nonneg g)]

/-- **The pointwise estimate for the linearized equations.** At a point `x` where
`‖∇_(A, v) ψ‖ ≤ κ ‖v‖` for every tangent vector `v`, consider the three rows of the gauge-fixed
linearization at `(A, ψ)`, with `t Re⟪i ψ, φ⟫`, `t ≥ 0`, added to the gauge row. The sum of their
squares, with weight `1 / (4 (1 + t))` on the gauge row, is at least

`(‖ψ‖² / 4 - 3 κ) (‖θ♯‖² + ‖φ‖²) + Re⟪D_A⁺ φ, c(θ♯) (i ψ)⟫ - Re⟪φ, D_A⁻ (c(θ♯) (i ψ))⟫`.

The last two terms have the same integral. -/
private theorem pointwise_estimate (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (θ : SmoothForm IB B ℝ 1)
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)
    {x : B} (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)) x) {κ : ℝ}
    (hκ : ∀ v, ‖(∇⁺) ψ x v‖ ≤ κ * ‖v‖) {t : ℝ} (ht : 0 ≤ t) :
    (‖ψ x‖ ^ 2 / 4 - 3 * κ) * (‖θ♯ x‖ ^ 2 + ‖φ x‖ ^ 2) +
        ((⟪(D⁺) φ x, c⁺[x] (θ♯ x) (Complex.I • ψ x)⟫_ℂ).re -
          (⟪φ x, (D⁻) (fun y ↦ c⁺[y] (θ♯ y) (Complex.I • ψ y)) x⟫_ℂ).re) ≤
      (SeibergWitten.gaugeAdjoint IB ψ (θ♯, φ) x + t * (⟪Complex.I • ψ x, φ x⟫_ℂ).re) ^ 2 /
          (4 * (1 + t)) +
        ‖s.curvatureRow ψ (θ, φ) x‖ ^ 2 +
          ‖s.diracRow hs A' ψ (θ, φ) x‖ ^ 2 := by
  have hκ₀ := nonneg_of_forall_norm_covariantDerivative_le s hs hκ
  -- The Dirac row.
  have hR₃ : ‖s.diracRow hs A' ψ (θ, φ) x‖ ^ 2 =
      ‖(D⁺) φ x‖ ^ 2 + (⟪(D⁺) φ x, c⁺[x] (θ♯ x) (Complex.I • ψ x)⟫_ℂ).re +
        (‖θ♯ x‖ * ‖ψ x‖) ^ 2 / 4 := by
    rw [diracRow_apply, @norm_add_sq ℂ]
    simp only [_root_.map_smul, inner_smul_right, norm_smul, norm_cliffordMul, norm_div,
      Complex.norm_I, Complex.norm_ofNat, RCLike.re_to_complex, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring
  have hE := s.abs_re_inner_halfSpinorDiracOperator_cliffordMul_I_smul_sub_le hs θ hψ hκ (φ x)
  have hg : (⟪Complex.I • ψ x, φ x⟫_ℂ).re ^ 2 ≤ ‖ψ x‖ ^ 2 * ‖φ x‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    gcongr
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq ?_)
    rw [norm_smul, Complex.norm_I, one_mul]
  rw [SeibergWitten.gaugeAdjoint_apply, curvatureRow_apply]
  exact pointwise_estimate_aux
    (norm_sub_twoFormEquiv_symm_quadraticTwoFormPolarBundle_sq s h₂ _ _ _) hR₃ (sq_nonneg _)
    (sq_nonneg _) hg hE hκ₀ ht

/-! ### Smoothness of the terms of the estimate -/

include hs in
/-- The covariant derivative of a smooth positive spinor is a smooth section of `Hom(TB, W⁺)`. -/
private theorem contMDiff_covariantDerivative_spinor (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hψ : Smooth[1] ψ) :
    ContMDiff IB (IB.prod 𝓘(ℝ, EB →L[ℝ] o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (EB →L[ℝ] o.HalfSpinModel hQ b ρ hρ 1)
        (E := fun z ↦ TangentSpace IB z →L[ℝ] s.halfSpinorBundle o hQ b ρ hρ 1 z) y
          ((∇⁺) ψ y)) := by
  have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ 1) (s.isConnectionForm_connectionForm hs _ A'
      ((leviCivitaConnection IB B).isConnectionForm_orthonormalFrameConnectionForm
        (isMetricCompatible_leviCivitaConnection IB)) hA') ⊤
  exact CovariantDerivative.contMDiff_covariantDerivative (n := ∞) _ (by simpa using hψ)

omit [SigmaCompactSpace B] in
include hQ hρ hs in
/-- The squared norm of the self-dual part of `dθ` is continuous. -/
private theorem continuous_norm_selfDualPart_mextDeriv_sq
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (θ : SmoothForm IB B ℝ 1) :
    Continuous fun x ↦ ‖(2 : ℝ)⁻¹ • (d♯[θ, x] + ⋆[s, x] d♯[θ, x])‖ ^ 2 := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  -- Choose a smooth positive spinor `χ` that does not vanish at `x₀`.
  have : Nontrivial (positiveHalfSpinors o ρ) := nontrivial_of_finrank_eq_succ h₂
  obtain ⟨v, hv⟩ := exists_ne (0 : positiveHalfSpinors o ρ)
  obtain ⟨χ, hχ, hχ₀⟩ := FiberBundle.exists_contMDiff_section_eq IB (o.HalfSpinModel hQ b ρ hρ 1) ∞
    (AssociatedBundle.mk SpinC (Classical.arbitrary (s.P x₀))
      ((Orientation.HalfSpinModel.toPositiveHalfSpinors o hQ b ρ hρ).symm v))
  have hχ₀ : χ x₀ ≠ 0 := by
    rw [hχ₀, ← norm_ne_zero_iff, AssociatedBundle.norm_mk, LinearIsometryEquiv.norm_map]
    exact norm_ne_zero_iff.2 hv
  have hne : 2 * ‖χ x₀‖ ^ 2 ≠ 0 := by simpa using hχ₀
  have hden : Continuous fun x ↦ 2 * ‖χ x‖ ^ 2 :=
    continuous_const.mul (continuous_norm_sq_halfSpinorBundle s hχ)
  -- Near `x₀` the self-dual part of `dθ` has the norm of `C(dθ) χ`, up to the factor `√2 ‖χ‖`.
  have hnum := s.continuous_norm_sq_halfSpinorBundle
    (s.contMDiff_cliffordRestriction_alternatingFormEquiv_symm hs (mextDerivₗ IB 1 θ) hχ)
  refine (hnum.continuousAt.div hden.continuousAt hne).congr ?_
  filter_upwards [hden.continuousAt.eventually_ne hne] with x hx
  rw [Pi.div_apply, div_eq_iff hx, ← cliffordRestriction_selfDualPart,
    s.norm_cliffordRestriction_apply_of_mem_selfDualForms
      (s.smul_add_hodgeStar_mem_selfDualForms (o := o) (b := b) _), mul_pow, mul_pow,
    Real.sq_sqrt zero_le_two]
  ring

omit [SigmaCompactSpace B] in
include hs in
/-- The squared norm of the curvature row is continuous for smooth `θ`, `ψ` and `φ`. -/
theorem continuous_norm_curvatureRow_sq (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (θ : SmoothForm IB B ℝ 1) {ψ φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hψ : Smooth[1] ψ)
    (hφ : Smooth[1] φ) : Continuous fun x ↦ ‖s.curvatureRow ψ (θ, φ) x‖ ^ 2 := by
  simp only [curvatureRow_apply, norm_sub_twoFormEquiv_symm_quadraticTwoFormPolarBundle_sq s h₂]
  exact ((continuous_norm_selfDualPart_mextDeriv_sq (hQ := hQ) (hρ := hρ) s hs h₂ θ).sub
    (s.continuous_re_inner_halfSpinorBundle hφ
      (s.contMDiff_cliffordRestriction_alternatingFormEquiv_symm hs (mextDerivₗ IB 1 θ) hψ))).add
      ((((s.continuous_norm_sq_halfSpinorBundle hψ).mul
        (s.continuous_norm_sq_halfSpinorBundle hφ)).sub ((s.continuous_re_inner_halfSpinorBundle
          (s.contMDiff_I_smul_halfSpinorBundle hψ) hφ).pow 2)).div_const 2)

/-- The Dirac row is a smooth section of `W⁻` for smooth `θ`, `ψ` and `φ`. -/
theorem contMDiff_diracRow (hA' : IsConnectionForm A') (θ : SmoothForm IB B ℝ 1)
    {ψ φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hψ : Smooth[1] ψ) (hφ : Smooth[1] φ) :
    Smooth[-1] (s.diracRow hs A' ψ (θ, φ)) := by
  refine ((s.contMDiff_halfSpinorDiracOperator hs A' (leviCivitaConnection IB B) rfl
    (isMetricCompatible_leviCivitaConnection IB) hA' hφ).add_section
      ((s.contMDiff_I_smul_halfSpinorBundle
        (contMDiff_cliffordMul_metricDual s hs rfl θ hψ)).const_smul_section
          (a := (2⁻¹ : ℝ)))).congr fun x ↦ ?_
  simp only [diracRow_apply, Pi.add_apply, Pi.smul_apply, div_eq_inv_mul, mul_smul,
    ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]

/-! ### Injectivity on a closed manifold -/

variable [IB.Boundaryless] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]

omit [IB.Boundaryless] [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)] [T2Space B]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC] in
/-- The squared length `|θ♯|² + |φ|²` of a smooth variation is integrable. -/
private theorem integrable_norm_sq_add_norm_sq (θ : SmoothForm IB B ℝ 1)
    {φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hφ : Smooth[1] φ) :
    Integrable (fun x ↦ ‖θ♯ x‖ ^ 2 + ‖φ x‖ ^ 2) (riemannianVolume IB B) :=
  (((θ.isSmoothForm.of_le (by simp)).continuous_norm_metricDual.pow 2).add
    (continuous_norm_sq_halfSpinorBundle s hφ)).integrable_of_compactSpace

omit [IB.Boundaryless] in
/-- The sum of the squared rows of the linearization, with `t Re⟪i ψ, φ⟫` added to the gauge row, is
integrable for smooth data. -/
private theorem integrable_gaugeFixedLinearization (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hA' : IsConnectionForm A') (θ : SmoothForm IB B ℝ 1)
    {ψ φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hψ : Smooth[1] ψ) (hφ : Smooth[1] φ) (t : ℝ) :
    Integrable (fun x ↦ (SeibergWitten.gaugeAdjoint IB ψ (θ♯, φ) x +
          t * (⟪Complex.I • ψ x, φ x⟫_ℂ).re) ^ 2 / (4 * (1 + t)) +
      ‖s.curvatureRow ψ (θ, φ) x‖ ^ 2 +
        ‖s.diracRow hs A' ψ (θ, φ) x‖ ^ 2)
      (riemannianVolume IB B) := by
  have hre := continuous_re_inner_halfSpinorBundle s (contMDiff_I_smul_halfSpinorBundle s hψ) hφ
  have hgauge : Continuous (SeibergWitten.gaugeAdjoint IB ψ (θ♯, φ)) := by
    simp only [funext (SeibergWitten.gaugeAdjoint_apply ψ (θ♯, φ))]
    exact (continuous_const.mul (Manifold.continuous_divergence
      (θ.contMDiff_metricDual.of_le (by simp)))).add hre
  exact (((((hgauge.add (hre.const_mul t)).pow 2).div_const _).add
    (continuous_norm_curvatureRow_sq s hs h₂ θ hψ hφ)).add
      (s.continuous_norm_sq_halfSpinorBundle
        (s.contMDiff_diracRow hs hA' θ hψ hφ))).integrable_of_compactSpace

/-- **The `L²` estimate for the gauge-fixed linearization with a rescaled gauge row.** On a closed
Riemannian four-manifold let `ψ` be a smooth positive spinor with `|ψ|² ≥ m` and
`|∇_(A, v) ψ| ≤ κ |v|` for every tangent vector `v`, and let `t ≥ 0`. For a smooth real one-form `θ`
and a smooth positive spinor `φ`,

`(m / 4 - 3 κ) ∫ (|θ♯|² + |φ|²) ≤ ∫ (|2 div θ♯ + (1 + t) Re⟪i ψ, φ⟫|² / (4 (1 + t))`
`+ |d⁺θ - q'(ψ, φ)|² + |D_A⁺ φ + (i / 2) c(θ♯) ψ|²)`.

The left side does not depend on `t`. The case `t = 0` is
`TauCeti.SpinCStructure.mul_integral_norm_sq_le_integral_gaugeFixedLinearization`. For `t = 1` the
terms of order zero are complex linear at Taubes's canonical spinor. -/
theorem mul_integral_norm_sq_le_integral_gaugeAdjoint_add_mul_re_inner
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hA' : IsConnectionForm A') (θ : SmoothForm IB B ℝ 1)
    {ψ φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hψ : Smooth[1] ψ) (hφ : Smooth[1] φ)
    {m κ : ℝ} (hm : ∀ x, m ≤ ‖ψ x‖ ^ 2) (hκ : ∀ x v, ‖(∇⁺) ψ x v‖ ≤ κ * ‖v‖) {t : ℝ} (ht : 0 ≤ t) :
    (m / 4 - 3 * κ) * ∫ x, (‖θ♯ x‖ ^ 2 + ‖φ x‖ ^ 2) ∂riemannianVolume IB B ≤
      ∫ x, ((SeibergWitten.gaugeAdjoint IB ψ (θ♯, φ) x +
          t * (⟪Complex.I • ψ x, φ x⟫_ℂ).re) ^ 2 / (4 * (1 + t)) +
        ‖s.curvatureRow ψ (θ, φ) x‖ ^ 2 +
          ‖s.diracRow hs A' ψ (θ, φ) x‖ ^ 2) ∂riemannianVolume IB B := by
  have hZ := contMDiff_cliffordMul_metricDual s hs (Eq.refl (-(1 : ℂ))) θ
    (s.contMDiff_I_smul_halfSpinorBundle hψ)
  have hD := s.integrable_re_inner_halfSpinorDiracOperator_left hs A' rfl hA' hφ hZ
  have hD' := s.integrable_re_inner_halfSpinorDiracOperator_right hs A' (neg_neg (1 : ℂ)).symm hA'
    hφ hZ
  have hTi := hD.sub' hD'
  have hT : ∫ x, ((⟪(D⁺) φ x, c⁺[x] (θ♯ x) (Complex.I • ψ x)⟫_ℂ).re -
      (⟪φ x, (D⁻) (fun y ↦ c⁺[y] (θ♯ y) (Complex.I • ψ y)) x⟫_ℂ).re)
        ∂riemannianVolume IB B = 0 := by
    rw [integral_sub hD hD', sub_eq_zero]
    exact s.integral_re_inner_halfSpinorDiracOperator_left_eq_right_of_compactSpace hs A' rfl hA' hφ
      hZ
  have hN : Integrable (fun x ↦ ‖θ♯ x‖ ^ 2 + ‖φ x‖ ^ 2) (riemannianVolume IB B) :=
    integrable_norm_sq_add_norm_sq s θ hφ
  calc _ = ∫ x, ((m / 4 - 3 * κ) * (‖θ♯ x‖ ^ 2 + ‖φ x‖ ^ 2) +
        ((⟪(D⁺) φ x, c⁺[x] (θ♯ x) (Complex.I • ψ x)⟫_ℂ).re -
          (⟪φ x, (D⁻) (fun y ↦ c⁺[y] (θ♯ y) (Complex.I • ψ y)) x⟫_ℂ).re))
          ∂riemannianVolume IB B := by
        have h := integral_add (hN.const_mul (m / 4 - 3 * κ)) hTi
        rw [hT, integral_const_mul] at h
        exact (add_zero _).symm.trans h.symm
    _ ≤ _ := by
        refine integral_mono ((hN.const_mul _).add hTi)
          (integrable_gaugeFixedLinearization s hs h₂ hA' θ hψ hφ t) fun x ↦ le_trans ?_
          (pointwise_estimate s hs h₂ θ φ ((hψ x).mdifferentiableAt (by simp)) (hκ x) ht)
        dsimp only
        gcongr
        exact hm x

/-- **The `L²` estimate for the gauge-fixed linearized Seiberg–Witten equations.** On a closed
Riemannian four-manifold let `ψ` be a smooth positive spinor with `|ψ|² ≥ m` and
`|∇_(A, v) ψ| ≤ κ |v|` for every tangent vector `v`. For a smooth real one-form `θ` and a smooth
positive spinor `φ`,

`(m / 4 - 3 κ) ∫ (|θ♯|² + |φ|²) ≤`
`∫ (|d₀*(θ♯, φ)|² / 4 + |d⁺θ - q'(ψ, φ)|² + |D_A⁺ φ + (i / 2) c(θ♯) ψ|²)`.

The right side consists of the gauge row and the linearizations at `(A, ψ)` of the curvature and
Dirac equations, in the direction `(i θ, φ)`. The pair `(A, ψ)` need not solve any equation. -/
theorem mul_integral_norm_sq_le_integral_gaugeFixedLinearization
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hA' : IsConnectionForm A') (θ : SmoothForm IB B ℝ 1)
    {ψ φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hψ : Smooth[1] ψ) (hφ : Smooth[1] φ)
    {m κ : ℝ} (hm : ∀ x, m ≤ ‖ψ x‖ ^ 2) (hκ : ∀ x v, ‖(∇⁺) ψ x v‖ ≤ κ * ‖v‖) :
    (m / 4 - 3 * κ) * ∫ x, (‖θ♯ x‖ ^ 2 + ‖φ x‖ ^ 2) ∂riemannianVolume IB B ≤
      ∫ x, (SeibergWitten.gaugeAdjoint IB ψ (θ♯, φ) x ^ 2 / 4 +
        ‖s.curvatureRow ψ (θ, φ) x‖ ^ 2 +
          ‖s.diracRow hs A' ψ (θ, φ) x‖ ^ 2) ∂riemannianVolume IB B := by
  simpa using s.mul_integral_norm_sq_le_integral_gaugeAdjoint_add_mul_re_inner hs h₂ hA' θ hψ hφ hm
    hκ le_rfl

omit [IB.Boundaryless] [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)] [T2Space B]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC] in
/-- A smooth variation `(θ, φ)` with `∫ (‖θ♯‖² + ‖φ‖²) ≤ 0` vanishes. -/
private theorem eq_zero_of_integral_norm_sq_nonpos {θ : SmoothForm IB B ℝ 1}
    {φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hφ : Smooth[1] φ)
    (hle : ∫ x, (‖θ♯ x‖ ^ 2 + ‖φ x‖ ^ 2) ∂riemannianVolume IB B ≤ 0) : θ = 0 ∧ φ = 0 := by
  have hN := ((θ.isSmoothForm.of_le (by simp)).continuous_norm_metricDual.pow 2).add
    (continuous_norm_sq_halfSpinorBundle s hφ)
  have hN₀ : 0 ≤ fun x ↦ ‖θ♯ x‖ ^ 2 + ‖φ x‖ ^ 2 := fun x ↦ by positivity
  have hint : ∫ x, (‖θ♯ x‖ ^ 2 + ‖φ x‖ ^ 2) ∂riemannianVolume IB B = 0 :=
    le_antisymm hle (integral_nonneg hN₀)
  have := isOpenPosMeasure_riemannianVolume (I := IB) (M := B)
  have hN₁ := (hN.ae_eq_iff_eq (riemannianVolume IB B) continuous_const).1
    ((integral_eq_zero_iff_of_nonneg hN₀ hN.integrable_of_compactSpace).1 hint)
  have h (x : B) : ‖θ♯ x‖ ^ 2 = 0 ∧ ‖φ x‖ ^ 2 = 0 :=
    (add_eq_zero_iff_of_nonneg_left (sq_nonneg _) (sq_nonneg _)).1 (congrFun hN₁ x)
  refine ⟨Subtype.ext (funext fun x ↦ RoughForm.metricDual_eq_zero_iff.1 ?_), funext fun x ↦ ?_⟩
  · simpa using (h x).1
  · simpa using (h x).2

omit [IB.Boundaryless] in
/-- If a positive multiple of `∫ (‖θ♯‖² + ‖φ‖²)` is bounded by the integral of the squared rows and
the rows vanish, then `θ` and `φ` vanish. -/
private theorem eq_zero_of_mul_integral_le {θ : SmoothForm IB B ℝ 1}
    {ψ φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hφ : Smooth[1] φ) {c : ℝ} (hc : 0 < c)
    (hle : c * ∫ x, (‖θ♯ x‖ ^ 2 + ‖φ x‖ ^ 2) ∂riemannianVolume IB B ≤
      ∫ x, (SeibergWitten.gaugeAdjoint IB ψ (θ♯, φ) x ^ 2 / 4 +
        ‖s.curvatureRow ψ (θ, φ) x‖ ^ 2 +
          ‖s.diracRow hs A' ψ (θ, φ) x‖ ^ 2) ∂riemannianVolume IB B)
    (hzero : ∀ x, s.gaugeFixedLinearization hs A' ψ (θ, φ) x = 0) : θ = 0 ∧ φ = 0 := by
  simp only [gaugeFixedLinearization_eq_zero_iff, forall_and] at hzero
  obtain ⟨hgauge, hcurv, hdirac⟩ := hzero
  simp only [hgauge, hcurv, hdirac, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, add_zero, integral_zero] at hle
  exact eq_zero_of_integral_norm_sq_nonpos s hφ (nonpos_of_mul_nonpos_right hle hc)

omit [MeasurableSpace B] [BorelSpace B] in
/-- **Injectivity at a large spinor.** Let `|ψ|² ≥ m` and `|∇_(A, v) ψ| ≤ κ |v|` with
`12 κ < m`. If the gauge-fixed linearization at `(A, ψ)` vanishes on a smooth variation `(θ, φ)`,
that is, `d₀*(θ♯, φ) = 0`, `d⁺θ = q'(ψ, φ)` and `D_A⁺ φ + (i / 2) c(θ♯) ψ = 0`, then `θ = 0` and
`φ = 0`. -/
theorem eq_zero_of_gaugeFixedLinearization_eq_zero (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hA' : IsConnectionForm A') {θ : SmoothForm IB B ℝ 1}
    {ψ φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hψ : Smooth[1] ψ) (hφ : Smooth[1] φ)
    {m κ : ℝ} (hm : ∀ x, m ≤ ‖ψ x‖ ^ 2) (hκ : ∀ x v, ‖(∇⁺) ψ x v‖ ≤ κ * ‖v‖) (hκm : 12 * κ < m)
    (hzero : ∀ x, s.gaugeFixedLinearization hs A' ψ (θ, φ) x = 0) : θ = 0 ∧ φ = 0 := by
  let _ : MeasurableSpace B := borel B
  have : BorelSpace B := ⟨rfl⟩
  exact eq_zero_of_mul_integral_le s hs hφ (by linarith)
    (s.mul_integral_norm_sq_le_integral_gaugeFixedLinearization hs h₂ hA' θ hψ hφ hm hκ) hzero

/-! ### Large multiples of a nowhere-vanishing spinor -/

omit [IB.Boundaryless] [MeasurableSpace B] [BorelSpace B] in
/-- On a compact manifold the covariant derivative of a smooth positive spinor is bounded. -/
private theorem exists_norm_covariantDerivative_le (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hψ : Smooth[1] ψ) :
    ∃ K, ∀ x v, ‖(∇⁺) ψ x v‖ ≤ K * ‖v‖ := by
  let _ : InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ 1) := InnerProductSpace.complexToReal
  have hd := contMDiff_covariantDerivative_spinor s hs hA' hψ
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hd.hilbertSchmidtInner_bundle hd).continuous.continuousOn
  refine ⟨√C, fun x v ↦ ((∇⁺) ψ x).le_of_opNorm_le ?_ v⟩
  obtain ⟨w, β, _⟩ := exists_hilbertBasis ℝ (TangentSpace IB x)
  refine (((∇⁺) ψ x).norm_le_hilbertSchmidtNorm β (((∇⁺) ψ x).hilbertSchmidtEnergy_ne_top β)).trans
    (Real.le_sqrt_of_sq_le ?_)
  rw [← ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm]
  exact (le_abs_self _).trans (hC x (Set.mem_univ x))

omit [IB.Boundaryless] [MeasurableSpace B] [BorelSpace B] in
/-- **The size of `√r u` and of its covariant derivative.** For a nowhere-vanishing smooth positive
spinor `u` on a compact manifold there are `m > 0` and `K` with `|√r u|² ≥ r m` and
`|∇_(A, v) (√r u)| ≤ √r K |v|` for every `r ≥ 0`. -/
theorem exists_forall_le_norm_sqrt_smul_sq_and_norm_covariantDerivative_sqrt_smul_le
    (hA' : IsConnectionForm A') {u : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hu : Smooth[1] u)
    (hu₀ : ∀ x, u x ≠ 0) :
    ∃ m > 0, ∃ K, ∀ r : ℝ, 0 ≤ r → (∀ x, r * m ≤ ‖(√r • u) x‖ ^ 2) ∧
      ∀ x v, ‖(∇⁺) (√r • u) x v‖ ≤ √r * K * ‖v‖ := by
  obtain ⟨m, hm₀, hm⟩ := isCompact_univ.exists_forall_le'
    (s.continuous_norm_sq_halfSpinorBundle hu).continuousOn
      (a := 0) fun x _ ↦ by have := hu₀ x; positivity
  obtain ⟨K, hK⟩ := exists_norm_covariantDerivative_le s hs hA' hu
  refine ⟨m, hm₀, K, fun r hr₀ ↦ ⟨fun x ↦ ?_, fun x v ↦ ?_⟩⟩
  · rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg r),
      Real.sq_sqrt hr₀]
    exact mul_le_mul_of_nonneg_left (hm x (Set.mem_univ x)) hr₀
  · refine (congrArg norm (AssociatedBundle.covariantDerivative_const_smul (𝕜 := ℝ) _
      ((hu x).mdifferentiableAt (by simp)) √r v)).trans_le ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg r), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK x v) (Real.sqrt_nonneg r)

omit [IB.Boundaryless] [MeasurableSpace B] [BorelSpace B] in
/-- **At `√r u` the covariant derivative is small against the square of the norm.** For a
nowhere-vanishing smooth positive spinor `u` on a compact manifold and a real number `c`, for every
sufficiently large `r` there are `m > 0` and `κ` with `c κ < m` such that `|√r u|² ≥ m` and
`|∇_(A, v) (√r u)| ≤ κ |v|`. -/
theorem
    exists_forall_exists_le_norm_sqrt_smul_sq_and_norm_covariantDerivative_sqrt_smul_le_and_mul_lt
    (hA' : IsConnectionForm A') {u : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hu : Smooth[1] u)
    (hu₀ : ∀ x, u x ≠ 0) (c : ℝ) :
    ∃ R, ∀ r ≥ R, ∃ m > 0, ∃ κ, (∀ x, m ≤ ‖(√r • u) x‖ ^ 2) ∧
      (∀ x v, ‖(∇⁺) (√r • u) x v‖ ≤ κ * ‖v‖) ∧ c * κ < m := by
  obtain ⟨m, hm₀, K, hmK⟩ :=
    s.exists_forall_le_norm_sqrt_smul_sq_and_norm_covariantDerivative_sqrt_smul_le hs hA' hu hu₀
  refine ⟨max 1 ((c * K / m + 1) ^ 2), fun r hr ↦ ?_⟩
  have hr₀ : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  have hsqrt : c * K / m + 1 ≤ √r := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hr)
  refine ⟨r * m, mul_pos hr₀ hm₀, √r * K, (hmK r hr₀.le).1, (hmK r hr₀.le).2, ?_⟩
  have h : c * K < √r * m := (div_lt_iff₀ hm₀).1 (by linarith)
  calc c * (√r * K) = √r * (c * K) := by ring
    _ < √r * (√r * m) := mul_lt_mul_of_pos_left h (Real.sqrt_pos.2 hr₀)
    _ = r * m := by rw [← mul_assoc, Real.mul_self_sqrt hr₀.le]

/-- **The estimate at `√r u` with a rescaled gauge row.** Let `u` be a nowhere-vanishing smooth
positive spinor on a closed four-manifold. There are `c > 0` and `R` such that, for every `r ≥ R`
and every `t ≥ 0`, the squared `L²` norm of the gauge-fixed linearization at `(A, √r u)`, with
`t Re⟪i √r u, φ⟫` added to the gauge row and with weight `1 / (4 (1 + t))` on that row, is at least
`c r ∫ (|θ|² + |φ|²)`. The constants do not depend on `t`. -/
theorem exists_forall_mul_integral_norm_sq_le_integral_gaugeAdjoint_add_mul_re_inner_sqrt_smul
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    {u : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hu : Smooth[1] u) (hu₀ : ∀ x, u x ≠ 0) :
    ∃ c > 0, ∃ R, ∀ r ≥ R, ∀ t ≥ (0 : ℝ), ∀ (θ : SmoothForm IB B ℝ 1)
      (φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y), (Smooth[1] φ) →
      c * r * ∫ x, (‖θ♯ x‖ ^ 2 + ‖φ x‖ ^ 2) ∂riemannianVolume IB B ≤
        ∫ x, ((SeibergWitten.gaugeAdjoint IB (√r • u) (θ♯, φ) x +
            t * (⟪Complex.I • (√r • u) x, φ x⟫_ℂ).re) ^ 2 / (4 * (1 + t)) +
          ‖s.curvatureRow (√r • u) (θ, φ) x‖ ^ 2 + ‖s.diracRow hs A' (√r • u) (θ, φ) x‖ ^ 2)
          ∂riemannianVolume IB B := by
  obtain ⟨m, hm₀, K, hmK⟩ :=
    s.exists_forall_le_norm_sqrt_smul_sq_and_norm_covariantDerivative_sqrt_smul_le hs hA' hu hu₀
  refine ⟨m / 8, by positivity, (24 * K / m) ^ 2, fun r hr t ht θ φ hφ ↦ ?_⟩
  have hr₀ : 0 ≤ r := (sq_nonneg _).trans hr
  have hsqrt : 24 * K / m ≤ √r := Real.le_sqrt_of_sq_le hr
  refine le_trans ?_ (s.mul_integral_norm_sq_le_integral_gaugeAdjoint_add_mul_re_inner hs h₂ hA' θ
    (hu.const_smul_section (a := √r)) hφ (hmK r hr₀).1 (hmK r hr₀).2 ht)
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x ↦ by positivity)
  rw [div_le_iff₀ hm₀] at hsqrt
  nlinarith [Real.sq_sqrt hr₀, mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg r)]

/-- **The estimate for the gauge-fixed linearization at `√r u`.** Let `u` be a nowhere-vanishing
smooth positive spinor on a closed four-manifold. There are `c > 0` and `R` such that for every
`r ≥ R` the squared `L²` norm of the gauge-fixed linearization at `(A, √r u)`, applied to a smooth
variation `(θ, φ)`, with weight `1 / 4` on the gauge row, is at least `c r ∫ (|θ|² + |φ|²)`. -/
theorem exists_forall_mul_integral_norm_sq_le_integral_gaugeFixedLinearization_sqrt_smul
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    {u : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hu : Smooth[1] u) (hu₀ : ∀ x, u x ≠ 0) :
    ∃ c > 0, ∃ R, ∀ r ≥ R, ∀ (θ : SmoothForm IB B ℝ 1)
      (φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y), (Smooth[1] φ) →
      c * r * ∫ x, (‖θ♯ x‖ ^ 2 + ‖φ x‖ ^ 2) ∂riemannianVolume IB B ≤
        ∫ x, (SeibergWitten.gaugeAdjoint IB (√r • u) (θ♯, φ) x ^ 2 / 4 +
          ‖s.curvatureRow (√r • u) (θ, φ) x‖ ^ 2 + ‖s.diracRow hs A' (√r • u) (θ, φ) x‖ ^ 2)
          ∂riemannianVolume IB B := by
  obtain ⟨c, hc, R, hR⟩ :=
    s.exists_forall_mul_integral_norm_sq_le_integral_gaugeAdjoint_add_mul_re_inner_sqrt_smul hs h₂
      hA' hu hu₀
  exact ⟨c, hc, R, fun r hr θ φ hφ ↦ by simpa using hR r hr 0 le_rfl θ φ hφ⟩

omit [MeasurableSpace B] [BorelSpace B] in
/-- **Injectivity at `√r u` persists under bounded perturbations of order zero.** Let `u` be a
nowhere-vanishing smooth positive spinor on a closed four-manifold and `C` a real number. For every
sufficiently large `r` and every `t ≥ 0`, a smooth variation `(θ, φ)` for which the rows of the
gauge-fixed linearization at `(A, √r u)`, with `t Re⟪i √r u, φ⟫` added to the gauge row, satisfy the
pointwise bound `|gauge row|² + |curvature row|² + |Dirac row|² ≤ C (|θ|² + |φ|²)` is zero. This
applies when the rows cancel a perturbation of order zero whose size does not grow with `r`. The
threshold for `r` depends on `C` but not on `t`. -/
theorem exists_forall_eq_zero_of_gaugeAdjoint_add_mul_re_inner_sqrt_smul_sq_le_mul
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    {u : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hu : Smooth[1] u) (hu₀ : ∀ x, u x ≠ 0) (C : ℝ) :
    ∃ R, ∀ r ≥ R, ∀ t ≥ (0 : ℝ), ∀ (θ : SmoothForm IB B ℝ 1)
      (φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y), (Smooth[1] φ) →
      (∀ x, (SeibergWitten.gaugeAdjoint IB (√r • u) (θ♯, φ) x +
            t * (⟪Complex.I • (√r • u) x, φ x⟫_ℂ).re) ^ 2 +
          ‖s.curvatureRow (√r • u) (θ, φ) x‖ ^ 2 + ‖s.diracRow hs A' (√r • u) (θ, φ) x‖ ^ 2 ≤
        C * (‖θ♯ x‖ ^ 2 + ‖φ x‖ ^ 2)) → θ = 0 ∧ φ = 0 := by
  let _ : MeasurableSpace B := borel B
  have : BorelSpace B := ⟨rfl⟩
  obtain ⟨c, hc, R, hR⟩ :=
    s.exists_forall_mul_integral_norm_sq_le_integral_gaugeAdjoint_add_mul_re_inner_sqrt_smul hs h₂
      hA' hu hu₀
  refine ⟨max R ((C + 1) / c), fun r hr t ht θ φ hφ hle ↦
    eq_zero_of_integral_norm_sq_nonpos s hφ ?_⟩
  have hrC : C + 1 ≤ c * r := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).1 ((le_max_right _ _).trans hr)
  have hupper := (hR r ((le_max_left _ _).trans hr) t ht θ φ hφ).trans
    (integral_mono (integrable_gaugeFixedLinearization s hs h₂ hA' θ
      (hu.const_smul_section (a := √r)) hφ t)
        ((integrable_norm_sq_add_norm_sq s θ hφ).const_mul C) fun x ↦ le_trans ?_ (hle x))
  · rw [integral_const_mul] at hupper
    have hN : 0 ≤ ∫ x, (‖θ♯ x‖ ^ 2 + ‖φ x‖ ^ 2) ∂riemannianVolume IB B :=
      integral_nonneg fun x ↦ by positivity
    nlinarith [mul_le_mul_of_nonneg_right hrC hN]
  · dsimp only
    gcongr
    exact div_le_self (sq_nonneg _) (by linarith)

omit [MeasurableSpace B] [BorelSpace B] in
/-- **Injectivity at `√r u` for large `r`.** Let `u` be a nowhere-vanishing smooth positive
spinor on a closed four-manifold. For every sufficiently large `r`, a smooth variation `(θ, φ)` on
which the gauge-fixed linearization at `(A, √r u)` vanishes is zero. -/
theorem exists_forall_eq_zero_of_gaugeFixedLinearization_sqrt_smul_eq_zero
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    {u : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hu : Smooth[1] u) (hu₀ : ∀ x, u x ≠ 0) :
    ∃ R, ∀ r ≥ R, ∀ (θ : SmoothForm IB B ℝ 1) (φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y),
      (Smooth[1] φ) → (∀ x, s.gaugeFixedLinearization hs A' (√r • u) (θ, φ) x = 0) →
        θ = 0 ∧ φ = 0 := by
  obtain ⟨R, hR⟩ :=
    s.exists_forall_eq_zero_of_gaugeAdjoint_add_mul_re_inner_sqrt_smul_sq_le_mul hs h₂ hA' hu hu₀ 0
  refine ⟨R, fun r hr θ φ hφ hzero ↦ hR r hr 0 le_rfl θ φ hφ fun x ↦ ?_⟩
  obtain ⟨hgauge, hcurv, hdirac⟩ := (s.gaugeFixedLinearization_eq_zero_iff hs).1 (hzero x)
  simp [hgauge, hcurv, hdirac]

omit [MeasurableSpace B] [BorelSpace B] in
/-- **The gauge-fixed linearization at `√r u` is injective for large `r`.** Let `u` be a
nowhere-vanishing smooth positive spinor on a closed four-manifold. For every sufficiently large
`r`, two smooth variations with the same gauge-fixed linearization at `(A, √r u)` are equal. -/
theorem exists_forall_injOn_gaugeFixedLinearization_sqrt_smul
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    {u : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hu : Smooth[1] u) (hu₀ : ∀ x, u x ≠ 0) :
    ∃ R, ∀ r ≥ R, Set.InjOn (s.gaugeFixedLinearization hs A' (√r • u)) {p | Smooth[1] p.2} := by
  obtain ⟨R, hR⟩ := s.exists_forall_eq_zero_of_gaugeFixedLinearization_sqrt_smul_eq_zero hs h₂ hA'
    hu hu₀
  refine ⟨R, fun r hr p hp p' hp' h ↦ sub_eq_zero.1 (Prod.ext_iff.2 ?_)⟩
  refine hR r hr (p - p').1 (p - p').2 (ContMDiff.sub_section hp hp') fun x ↦ ?_
  rw [Prod.mk.eta, s.gaugeFixedLinearization_sub hs _ ((hp x).mdifferentiableAt (by simp))
    ((hp' x).mdifferentiableAt (by simp)), h, sub_self]

end TauCeti.SpinCStructure
