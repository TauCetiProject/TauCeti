/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Clifford
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Translate

/-!
# The `Spinᶜ` Dirac operator of a Riemannian four-manifold

Let `B` be a Riemannian four-manifold, `s` a `Spinᶜ` structure on its tangent bundle with
half-spinor bundles `W⁺ = W^1` and `W⁻ = W^{-1}` (`TauCeti.SpinCStructure.halfSpinorBundle`),
`∇` a metric connection on `TB`, such as the Levi-Civita connection, and `A'` a connection form on
the determinant circle bundle of `s`. They give the `Spinᶜ` connection `∇_A` on
`W = W⁺ ⊕ W⁻` (`TauCeti.SpinCStructure.spinorCovariantDerivative`), Clifford compatible with
Clifford multiplication `c` on `W` (`TauCeti.SpinCStructure.spinorCliffordMul`). This file defines
the **`Spinᶜ` Dirac operator**

`D_A ψ = ∑ᵢ c(eᵢ) ∇_(A, eᵢ) ψ`

on `W` (`TauCeti.SpinCStructure.spinorDiracOperator`) as the Dirac operator
`CovariantDerivative.diracOperator` of the Clifford module `(W, c, ∇_A)`, so that the frame
formula holds in every orthonormal frame of the tangent space
(`TauCeti.SpinCStructure.spinorDiracOperator_eq_sum`). Clifford multiplication exchanges `W⁺` and
`W⁻`, so `D_A` has the block form

`D_A (ψ⁺, ψ⁻) = (D_A⁻ ψ⁻, D_A⁺ ψ⁺)`

(`TauCeti.SpinCStructure.spinorDiracOperator_apply`), with chiral pieces
`D_A^ε : Γ(W^ε) → Γ(W^{-ε})` (`TauCeti.SpinCStructure.halfSpinorDiracOperator`). The positive
piece `D_A⁺ : Γ(W⁺) → Γ(W⁻)` is the Dirac operator of the Seiberg–Witten equations
`D_A⁺ ψ = 0`, `F_A⁺ = q(ψ)`.

The chiral pieces have the first-order calculus of the Dirac operator of a Clifford module:

* **the frame bound** `‖D_A ψ‖ ≤ √n (∑ᵢ ‖∇_(A, eᵢ) ψ‖²)^(1/2)` in an orthonormal frame with `n`
  vectors (`TauCeti.SpinCStructure.norm_halfSpinorDiracOperator_le`), since Clifford multiplication
  by a unit vector is an isometry;
* **smoothness**: `D_A ψ` is smooth for a smooth section `ψ`
  (`TauCeti.SpinCStructure.contMDiff_halfSpinorDiracOperator`), since the `Spinᶜ` connection and
  Clifford multiplication are smooth;
* **the Leibniz rule** `D_A (f ψ) = f D_A ψ + c(grad f) ψ` for real functions `f`
  (`TauCeti.SpinCStructure.halfSpinorDiracOperator_smul`);
* **the change of the determinant connection.** For a real one-form `θ`, translating the circle
  connection by `i θ` changes the connection on the determinant line by `i θ` and the `Spinᶜ`
  connection on spinors by `i θ / 2`
  (`covariantDerivative_connectionForm_add_mpullback_proj_mapCoeff_apply_halfSpinorBundle`),
  so it changes the Dirac operator by Clifford multiplication by half of the imaginary covector
  `i θ`:

  `D_(A + i θ) ψ = D_A ψ + (i / 2) c(θ♯) ψ`,

  where `θ♯` is the metric dual of `θ`
  (`TauCeti.SpinCStructure.halfSpinorDiracOperator_add_mpullback_proj_mapCoeff`).
  This is the law `D_(A + a) = D_A + c(a) / 2` for imaginary one-forms `a = i θ`;
* **gauge covariance.** For a smooth `u : B → U(1)`, with `u⁻¹ du = i λ_u`, the gauge
  transformation `A ↦ Aᵘ = A - 2 u⁻¹ du` of the determinant connection intertwines multiplication
  by `u`,

  `D_(Aᵘ) (u ψ) = u D_A ψ`

  (`TauCeti.SpinCStructure.halfSpinorDiracOperator_add_mpullback_proj_circleLogDeriv_smul`), from
  the gauge covariance of the `Spinᶜ` connection
  (`SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_circleLogDeriv_smul`)
  and the complex linearity of Clifford multiplication.

## Main definitions

* `TauCeti.SpinCStructure.halfSpinorDiracOperator`: the chiral Dirac operator
  `D_A^ε : Γ(W^ε) → Γ(W^{-ε})`.
* `TauCeti.SpinCStructure.spinorDiracOperator`: the `Spinᶜ` Dirac operator `D_A` on
  `W = W⁺ ⊕ W⁻`.

## Main results

* `TauCeti.SpinCStructure.spinorDiracOperator_def`,
  `TauCeti.SpinCStructure.halfSpinorDiracOperator_def`: the operators as Dirac operators of
  Clifford modules.
* `TauCeti.SpinCStructure.spinorDiracOperator_apply`: the block form of `D_A`.
* `TauCeti.SpinCStructure.spinorDiracOperator_eq_sum`,
  `TauCeti.SpinCStructure.halfSpinorDiracOperator_eq_sum`: the frame formulas.
* `TauCeti.SpinCStructure.contMDiff_halfSpinorDiracOperator`: `D_A` preserves smooth sections.
* `TauCeti.SpinCStructure.halfSpinorDiracOperator_smul`: the Leibniz rule, and
  `TauCeti.SpinCStructure.halfSpinorDiracOperator_const_smul`: `D_A (a ψ) = a D_A ψ` for real `a`.
* `TauCeti.SpinCStructure.halfSpinorDiracOperator_complex_smul`: `D_A (c ψ) = c D_A ψ` for complex
  constants `c`.
* `TauCeti.SpinCStructure.halfSpinorDiracOperator_add_mpullback_proj_mapCoeff`:
  `D_(A + i θ) = D_A + (i / 2) c(θ♯)`.
* `TauCeti.SpinCStructure.halfSpinorDiracOperator_add_mpullback_proj_circleLogDeriv_smul`:
  `D_(Aᵘ) (u ψ) = u D_A ψ`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §4.1.
* C. Okonek and A. Teleman, *Seiberg–Witten invariants and the Van de Ven conjecture*, 1995, §1
  (the gauge group `Map(X, S¹)` and its action on connections and spinors).
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II, §5 (Dirac operators of Clifford bundles).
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

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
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
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1)
  (cov : CovariantDerivative IB EB (fun x : B ↦ TangentSpace IB x))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-! ### The chiral Dirac operators -/

variable (o hQ b ρ hρ) in
/-- The **chiral `Spinᶜ` Dirac operator** `D_A^ε : Γ(W^ε) → Γ(W^{ε'})`, `ε' = -ε`: the Dirac
operator `D_A^ε ψ = ∑ᵢ c(eᵢ) ∇_(A, eᵢ) ψ` (`CovariantDerivative.diracOperator`) of the `Spinᶜ`
connection `∇_A` that a metric connection `∇` on the tangent bundle and a connection form `A'` on
the determinant circle bundle induce on the half-spinor bundle `W^ε`, and of Clifford
multiplication `c(v) : W^ε → W^{ε'}` (`TauCeti.SpinCStructure.cliffordMulL`). For `ε = 1` this is
the Dirac operator `D_A⁺ : Γ(W⁺) → Γ(W⁻)` of the Seiberg–Witten equations. -/
def halfSpinorDiracOperator (hε : ε' = -ε)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y) (x : B) : s.halfSpinorBundle o hQ b ρ hρ ε' x :=
  (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ ε)
      (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
        A')).diracOperator (s.cliffordMulL o hQ b ρ hρ hε) ψ x

/-- The chiral Dirac operator is the Dirac operator `CovariantDerivative.diracOperator` of the
`Spinᶜ` connection on `W^ε` and of Clifford multiplication `W^ε → W^{ε'}`, so the first-order
calculus of `CovariantDerivative.diracOperator` applies to it. -/
theorem halfSpinorDiracOperator_def (hε : ε' = -ε)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y) (x : B) :
    s.halfSpinorDiracOperator o hQ b ρ hρ hs A' cov hε hcov ψ x =
      (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ ε)
        (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
          A')).diracOperator (s.cliffordMulL o hQ b ρ hρ hε) ψ x :=
  (rfl)

/-- **The chiral Dirac operator in an orthonormal frame.** For every orthonormal basis `eᵢ` of the
tangent space at `x`, `D_A^ε ψ = ∑ᵢ c(eᵢ) ∇_(A, eᵢ) ψ` at `x`. -/
theorem halfSpinorDiracOperator_eq_sum (hε : ε' = -ε)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y) (x : B) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (TangentSpace IB x)) :
    s.halfSpinorDiracOperator o hQ b ρ hρ hs A' cov hε hcov ψ x =
      ∑ i, s.cliffordMul o hQ b ρ hρ hε x (e i)
        (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ ε)
          (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4))
            hcov) A') ψ x (e i)) := by
  simp only [halfSpinorDiracOperator_def, CovariantDerivative.diracOperator_eq_sum _ _ ψ x e,
    cliffordMulL_apply_apply]

/-- **The chiral Dirac operator is bounded by the covariant derivative.** For every orthonormal
basis `eᵢ`, `i ∈ ι`, of the tangent space at `x`,
`‖D_A^ε ψ‖ ≤ √|ι| (∑ᵢ ‖∇_(A, eᵢ) ψ‖²)^(1/2)` at `x`, since Clifford multiplication by a unit vector
is an isometry. -/
theorem norm_halfSpinorDiracOperator_le (hε : ε' = -ε)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y) (x : B) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (TangentSpace IB x)) :
    ‖s.halfSpinorDiracOperator o hQ b ρ hρ hs A' cov hε hcov ψ x‖ ≤
      √(Fintype.card ι) * √(∑ i, ‖AssociatedBundle.covariantDerivative
        (F := o.HalfSpinModel hQ b ρ hρ ε) (s.connectionForm hs
          (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov) A') ψ x (e i)‖ ^
            2) := by
  rw [halfSpinorDiracOperator_eq_sum s hs A' cov hε hcov ψ x e]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_cliffordMul, e.orthonormal.1, one_mul]
  -- Cauchy–Schwarz over the elements of the basis.
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.le_sqrt_of_sq_le (by simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ))

/-- **The chiral Dirac operator preserves smooth sections.** For a smooth section `ψ` of `W^ε`,
the section `D_A^ε ψ` of `W^{ε'}`, `ε' = -ε`, is smooth: the `Spinᶜ` connection of a connection form
`A'` is a smooth covariant derivative, and Clifford multiplication is a smooth bundle map
(`TauCeti.SpinCStructure.contMDiff_cliffordMulL`). -/
theorem contMDiff_halfSpinorDiracOperator (hε : ε' = -ε)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A') {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y))) :
    ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε')) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε') y
        (s.halfSpinorDiracOperator o hQ b ρ hρ hs A' cov hε hcov ψ y)) := by
  have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ ε) (s.isConnectionForm_connectionForm hs _ A'
      (cov.isConnectionForm_orthonormalFrameConnectionForm hcov) hA') ⊤
  rw [funext (halfSpinorDiracOperator_def s hs A' cov hε hcov ψ)]
  exact CovariantDerivative.contMDiff_diracOperator _ (s.contMDiff_cliffordMulL hs hε) hψ

/-- **The Leibniz rule for the chiral Dirac operator.** For a real function `f` and a section `ψ`
of `W^ε`, both differentiable at `x`, `D_A (f ψ) = f D_A ψ + c(grad f) ψ` at `x`. -/
theorem halfSpinorDiracOperator_smul (hε : ε' = -ε)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {f : B → ℝ} {x : B}
    (hf : MDifferentiableAt IB 𝓘(ℝ) f x)
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)) x) :
    s.halfSpinorDiracOperator o hQ b ρ hρ hs A' cov hε hcov (f • ψ) x =
      f x • s.halfSpinorDiracOperator o hQ b ρ hρ hs A' cov hε hcov ψ x +
        s.cliffordMul o hQ b ρ hρ hε x (TauCeti.Manifold.mgradient IB f x) (ψ x) := by
  rw [halfSpinorDiracOperator_def, halfSpinorDiracOperator_def,
    CovariantDerivative.diracOperator_smul _ _ hf hψ, cliffordMulL_apply_apply]

/-- **The chiral Dirac operator is complex linear**: it commutes with multiplication of a section,
differentiable at `x`, by a complex constant. -/
theorem halfSpinorDiracOperator_complex_smul (hε : ε' = -ε)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {x : B} (c : ℂ)
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)) x) :
    s.halfSpinorDiracOperator o hQ b ρ hρ hs A' cov hε hcov (fun y ↦ c • ψ y) x =
      c • s.halfSpinorDiracOperator o hQ b ρ hρ hs A' cov hε hcov ψ x := by
  have : FiniteDimensional ℝ (TangentSpace IB x) :=
    VectorBundle.finiteDimensional ℝ EB (TangentSpace IB) x
  let e := stdOrthonormalBasis ℝ (TangentSpace IB x)
  rw [s.halfSpinorDiracOperator_eq_sum hs A' cov hε hcov _ x e,
    s.halfSpinorDiracOperator_eq_sum hs A' cov hε hcov _ x e, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [AssociatedBundle.covariantDerivative_const_smul (𝕜 := ℂ) _ hψ c, _root_.map_smul]

/-- The chiral Dirac operator commutes with multiplication of a section, differentiable at `x`, by a
real constant. -/
theorem halfSpinorDiracOperator_const_smul (hε : ε' = -ε)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {x : B} (a : ℝ)
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)) x) :
    s.halfSpinorDiracOperator o hQ b ρ hρ hs A' cov hε hcov (a • ψ) x =
      a • s.halfSpinorDiracOperator o hQ b ρ hρ hs A' cov hε hcov ψ x := by
  have h := s.halfSpinorDiracOperator_complex_smul hs A' cov hε hcov (a : ℂ) hψ
  simp only [Complex.coe_smul] at h
  exact h

/-- The chiral Dirac operator maps the zero section to zero. -/
@[simp]
theorem halfSpinorDiracOperator_zero (hε : ε' = -ε)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (x : B) :
    s.halfSpinorDiracOperator o hQ b ρ hρ hs A' cov hε hcov 0 x = 0 := by
  rw [halfSpinorDiracOperator_def]
  exact CovariantDerivative.diracOperator_zero _ _ x

/-- **Changing the determinant connection by an imaginary one-form.** For a real one-form `θ` on
`B`, translate the circle connection `A'` by the pullback of the `u(1)`-valued one-form
`i θ = θ ξ`, `ξ` the generator of `t ↦ exp (i t)`; this changes the connection on the determinant
line by `i θ`. The chiral Dirac operator changes by Clifford multiplication by half
of the imaginary covector `i θ`:

`D_(A + i θ) ψ = D_A ψ + (i / 2) c(θ♯) ψ`,

where `θ♯` is the metric dual of `θ`. This is the law `D_(A + a) = D_A + c(a) / 2` for imaginary
one-forms `a`. -/
theorem halfSpinorDiracOperator_add_mpullback_proj_mapCoeff (hε : ε' = -ε)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (θ : SmoothForm IB B ℝ 1) (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y) (x : B) :
    s.halfSpinorDiracOperator o hQ b ρ hρ hs
        (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
          (SmoothForm.mapCoeff realToCircleLieAlgebra θ))
        cov hε hcov ψ x =
      s.halfSpinorDiracOperator o hQ b ρ hρ hs A' cov hε hcov ψ x +
        (Complex.I / 2) • s.cliffordMul o hQ b ρ hρ hε x
          (Riemannian.Tensor.rieszDual (I := IB) x (SmoothForm.degreeOneEquiv θ x)) (ψ x) := by
  -- The `Spinᶜ` connection changes by `(i θ(w) / 2) ψ = ⟪θ♯, w⟫ (i / 2) ψ`.
  have key : ∀ w, AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ ε)
      (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
        (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
          (SmoothForm.mapCoeff realToCircleLieAlgebra θ))) ψ x w =
      AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ ε)
        (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
          A') ψ x w +
        ⟪Riemannian.Tensor.rieszDual (I := IB) x (SmoothForm.degreeOneEquiv θ x), w⟫_ℝ •
          ((Complex.I / 2) • ψ x) := fun w ↦ by
    rw [covariantDerivative_connectionForm_add_mpullback_proj_mapCoeff_apply_halfSpinorBundle s hs
      (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov) A' θ ψ w,
      Riemannian.Tensor.inner_rieszDual, SmoothForm.degreeOneEquiv_apply_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    -- The scalar identity `θ ![w] / 2 * i = θ (fun _ ↦ w) * (i / 2)`.
    congr 2
    simp only [Matrix.vec_single_eq_const, Complex.coe_algebraMap]
    ring
  rw [halfSpinorDiracOperator_def, halfSpinorDiracOperator_def,
    CovariantDerivative.diracOperator_eq_add_of_forall_apply_eq _ _ _ key,
    cliffordMulL_apply_apply, _root_.map_smul]

/-- **Gauge covariance of the chiral Dirac operator.** For a smooth map `u : B → U(1)`, with
`u⁻¹ du = i λ_u`, translating the circle connection `A'` by the pullback of
`-2 u⁻¹ du = i (-2 λ_u)`, the gauge transform `Aᵘ = A - 2 u⁻¹ du` of the connection on the
determinant line, intertwines multiplication by `u`: `D_(Aᵘ) (u ψ) = u(x) D_A ψ` for a section `ψ`
differentiable at `x`. -/
theorem halfSpinorDiracOperator_add_mpullback_proj_circleLogDeriv_smul (hε : ε' = -ε)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A') (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {x : B}
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)) x) :
    s.halfSpinorDiracOperator o hQ b ρ hρ hs
        (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
          (SmoothForm.mapCoeff realToCircleLieAlgebra ((-2 : ℝ) • u.circleLogDeriv)))
        cov hε hcov (fun y ↦ (u y : ℂ) • ψ y) x =
      (u x : ℂ) • s.halfSpinorDiracOperator o hQ b ρ hρ hs A' cov hε hcov ψ x := by
  rw [halfSpinorDiracOperator_def, halfSpinorDiracOperator_def]
  refine CovariantDerivative.diracOperator_eq_apply_of_eq_comp _ _ _
    ((u x : ℂ) • ContinuousLinearMap.id ℝ (s.halfSpinorBundle o hQ b ρ hρ ε x))
    ((u x : ℂ) • ContinuousLinearMap.id ℝ (s.halfSpinorBundle o hQ b ρ hρ ε' x))
    (fun v ↦ ContinuousLinearMap.ext fun φ ↦ ?_) (ContinuousLinearMap.ext fun w ↦ ?_)
  · -- Clifford multiplication is complex linear.
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, cliffordMulL_apply_apply, _root_.map_smul]
  · rw [covariantDerivative_connectionForm_add_mpullback_proj_circleLogDeriv_smul s hs
      (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov) A'
      (by apply CovariantDerivative.isConnectionForm_orthonormalFrameConnectionForm) hA' u hψ w,
      ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply]

/-! ### The Dirac operator on `W = W⁺ ⊕ W⁻` -/

variable (o hQ b ρ hρ) in
/-- The **`Spinᶜ` Dirac operator** `D_A` on the spinor bundle `W = W⁺ ⊕ W⁻` of a `Spinᶜ`
structure on a Riemannian four-manifold: the Dirac operator `D_A ψ = ∑ᵢ c(eᵢ) ∇_(A, eᵢ) ψ`
(`CovariantDerivative.diracOperator`) of the Clifford module `(W, c, ∇_A)`, for Clifford
multiplication `c` on `W` (`TauCeti.SpinCStructure.spinorCliffordMul`) and the `Spinᶜ` connection
`∇_A` of a metric connection on the tangent bundle and a connection form `A'` on the determinant
circle bundle (`TauCeti.SpinCStructure.spinorCovariantDerivative`). -/
def spinorDiracOperator
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) y)
    (x : B) : s.halfSpinorBundle o hQ b ρ hρ 1 x × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x :=
  (s.spinorCovariantDerivative o hQ b ρ hρ hs A' cov hcov).diracOperator
    (s.spinorCliffordMul o hQ b ρ hρ) ψ x

/-- The `Spinᶜ` Dirac operator is the Dirac operator `CovariantDerivative.diracOperator` of the
`Spinᶜ` connection on `W` and of Clifford multiplication on `W`, so the first-order calculus of
`CovariantDerivative.diracOperator` applies to it. -/
theorem spinorDiracOperator_def
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) y)
    (x : B) :
    s.spinorDiracOperator o hQ b ρ hρ hs A' cov hcov ψ x =
      (s.spinorCovariantDerivative o hQ b ρ hρ hs A' cov hcov).diracOperator
        (s.spinorCliffordMul o hQ b ρ hρ) ψ x :=
  (rfl)

/-- **The Dirac operator in an orthonormal frame.** For every orthonormal basis `eᵢ` of the
tangent space at `x`, `D_A ψ = ∑ᵢ c(eᵢ) ∇_(A, eᵢ) ψ` at `x`. In particular the sum does not
depend on the frame. -/
theorem spinorDiracOperator_eq_sum
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) y)
    (x : B) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace IB x)) :
    s.spinorDiracOperator o hQ b ρ hρ hs A' cov hcov ψ x =
      ∑ i, s.spinorCliffordMul o hQ b ρ hρ x (e i)
        (s.spinorCovariantDerivative o hQ b ρ hρ hs A' cov hcov ψ x (e i)) :=
  CovariantDerivative.diracOperator_eq_sum _ _ ψ x e

/-- **The block form of the `Spinᶜ` Dirac operator.** Clifford multiplication exchanges `W⁺` and
`W⁻`, so `D_A (ψ⁺, ψ⁻) = (D_A⁻ ψ⁻, D_A⁺ ψ⁺)`, with the chiral pieces
`D_A^± : Γ(W^±) → Γ(W^∓)` (`TauCeti.SpinCStructure.halfSpinorDiracOperator`). -/
@[simp]
theorem spinorDiracOperator_apply
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) y)
    (x : B) :
    s.spinorDiracOperator o hQ b ρ hρ hs A' cov hcov ψ x =
      (s.halfSpinorDiracOperator o hQ b ρ hρ hs A' cov (neg_neg (1 : ℂ)).symm hcov
          (fun y ↦ (ψ y).2) x,
        s.halfSpinorDiracOperator o hQ b ρ hρ hs A' cov (ε := 1) rfl hcov (fun y ↦ (ψ y).1) x) := by
  -- Clifford multiplication on `W` exchanges the summands.
  rw [halfSpinorDiracOperator_def, halfSpinorDiracOperator_def,
    ← CovariantDerivative.diracOperator_prod_apply (fun _ _ _ ↦ by
      rw [spinorCliffordMul_apply, cliffordMulL_apply_apply, cliffordMulL_apply_apply]),
    spinorDiracOperator_def]
  -- The `Spinᶜ` connection on `W` is the direct sum of those on `W⁺` and `W⁻`.
  congr 1
  ext ψ y v <;> rw [spinorCovariantDerivative_apply, CovariantDerivative.prod_apply]

end TauCeti.SpinCStructure
