/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Prod
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SpinCConnection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Prod
public import TauCeti.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexLinear

/-!
# Clifford multiplication and the `Spinᶜ` connection on the spinor bundle `W = W⁺ ⊕ W⁻`

Let `s` be a `Spinᶜ` structure of rank four on a real vector bundle `E → X` with fibre inner
products, with half-spinor bundles `W⁺ = W^1` and `W⁻ = W^{-1}`
(`TauCeti.SpinCStructure.halfSpinorBundle`, for an orthonormal basis `b` positively oriented for
`o`). Clifford multiplication by a vector `v ∈ E x` exchanges them,
`c(v) : W^ε_x → W^{-ε}_x` (`TauCeti.SpinCStructure.cliffordMul`). This file assembles the two
pieces into **Clifford multiplication on the spinor bundle** `W = W⁺ ⊕ W⁻ = W^1 ×ᵇ W^{-1}`,

`c(v) (ψ⁺, ψ⁻) = (c(v) ψ⁻, c(v) ψ⁺)`

(`TauCeti.SpinCStructure.spinorCliffordMul`), a continuous real-bilinear map on each fibre that is
complex linear in the spinor (`TauCeti.SpinCStructure.spinorCliffordMul_smul`), and proves the
algebraic laws that make `W` a bundle of Clifford modules over `E`:

* **the Clifford relation** `c(v) c(v) = -⟪v, v⟫`
  (`TauCeti.SpinCStructure.spinorCliffordMul_spinorCliffordMul`), the form in which the Dirac
  operator `CovariantDerivative.diracOperator` of `(∇, c)` is elliptic;
* **skew-adjointness** for the orthogonal sum `⟪ψ, φ⟫ = ⟪ψ⁺, φ⁺⟫ + ⟪ψ⁻, φ⁻⟫` of the Hermitian
  metrics of the half-spinor bundles
  (`TauCeti.SpinCStructure.inner_fst_add_inner_snd_spinorCliffordMul_left`);
* `c(v)` scales norms by `‖v‖` (`TauCeti.SpinCStructure.norm_spinorCliffordMul`);
* `c(v)` **anticommutes with the chirality** `Γ (ψ⁺, ψ⁻) = (ψ⁺, -ψ⁻)`
  (`TauCeti.SpinCStructure.spinorCliffordMul_apply_neg_snd`).

**The `Spinᶜ` connection on `W`.** A metric connection `∇` on `E`, such as the Levi-Civita
connection of a Riemannian four-manifold with `E = TX`, and a connection form `A'` on the
determinant circle bundle give the `Spinᶜ` connection form `ω` on the principal bundle of `s`
(`TauCeti.SpinCStructure.connectionForm`). It induces a covariant derivative `∇^ω` on each
half-spinor bundle (`TauCeti.AssociatedBundle.covariantDerivative`), and their direct sum
`∇^ω ⊕ ∇^ω` is the `Spinᶜ` connection on `W` (`TauCeti.SpinCStructure.spinorCovariantDerivative`).
It is **Clifford compatible** with `c` and `∇`:

`∇^ω_X (c(Y) ψ) = c(∇_X Y) ψ + c(Y) ∇^ω_X ψ`

for all sections `Y` of `E` and `ψ` of `W` differentiable at the base point
(`TauCeti.SpinCStructure.isCliffordCompatible_spinorCovariantDerivative`). For
`E = TX` with its Levi-Civita connection, `(W, c, ∇^ω)` is thus the input of the Dirac operator
`CovariantDerivative.diracOperator`, `D ψ = ∑ᵢ c(eᵢ) ∇^ω_{eᵢ} ψ`, of a Clifford module with a
Clifford compatible connection. The direct-sum connection preserves the summands, so it commutes
with `Γ` (`CovariantDerivative.prod_apply_neg_snd`), and each of its summands is compatible with
the Hermitian metric of its half-spinor bundle (`TauCeti.AssociatedBundle.mvfderiv_inner_eq`).

## Main definitions

* `TauCeti.SpinCStructure.spinorCliffordMul`: Clifford multiplication
  `E x → End_ℝ (W⁺_x × W⁻_x)` on the spinor bundle, exchanging the half-spinor bundles.
* `TauCeti.SpinCStructure.spinorCovariantDerivative`: the `Spinᶜ` connection `∇^ω ⊕ ∇^ω` on `W`.

## Main results

* `TauCeti.SpinCStructure.spinorCliffordMul_spinorCliffordMul`: the Clifford relation.
* `TauCeti.SpinCStructure.inner_fst_add_inner_snd_spinorCliffordMul_left`: skew-adjointness.
* `TauCeti.SpinCStructure.spinorCliffordMul_apply_neg_snd`: anticommutation with the chirality.
* `TauCeti.SpinCStructure.spinorCovariantDerivative_def`: the `Spinᶜ` connection on `W` as a
  direct-sum connection.
* `TauCeti.SpinCStructure.contMDiffCovariantDerivative_spinorCovariantDerivative`: the `Spinᶜ`
  connection on `W` is smooth.
* `TauCeti.SpinCStructure.isCliffordCompatible_spinorCovariantDerivative`: the `Spinᶜ`
  connection on `W` is Clifford compatible.
* `TauCeti.SpinCStructure.hom_spinorCovariantDerivative_smulIEquiv_eq_zero`: multiplication by `i`
  is parallel for the `Spinᶜ` connection on `W`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II, §5 (Dirac bundles) and Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §4.1.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

universe w

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

/-! ### Clifford multiplication on `W = W⁺ ⊕ W⁻` -/

section CliffordMul

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

variable (o hQ b ρ hρ) in
/-- **Clifford multiplication on the spinor bundle** `W = W⁺ ⊕ W⁻` of a `Spinᶜ` structure of rank
four: a vector `v ∈ E x` acts on `W_x = W⁺_x × W⁻_x` by exchanging the half-spinors,
`c(v) (ψ⁺, ψ⁻) = (c(v) ψ⁻, c(v) ψ⁺)` (`TauCeti.SpinCStructure.spinorCliffordMul_apply`), where
`c(v) : W^ε_x → W^{-ε}_x` is Clifford multiplication between the half-spinor bundles
(`TauCeti.SpinCStructure.cliffordMul`). It is a continuous real-bilinear map, assembled from the
two pieces `TauCeti.SpinCStructure.cliffordMulL`. -/
def spinorCliffordMul (s : SpinCStructure F E 4) (x : X) :
    E x →L[ℝ] (s.halfSpinorBundle o hQ b ρ hρ 1 x × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x)
      →L[ℝ] (s.halfSpinorBundle o hQ b ρ hρ 1 x × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x) :=
  (ContinuousLinearMap.compL ℝ _ _ _).flip
      (ContinuousLinearEquiv.prodComm ℝ (s.halfSpinorBundle o hQ b ρ hρ 1 x)
        (s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x) : _ →L[ℝ] _) ∘L
    ContinuousLinearMap.prodMapL ℝ _ _ _ _ ∘L
      ((s.cliffordMulL o hQ b ρ hρ (neg_neg (1 : ℂ)).symm x).prod
        (s.cliffordMulL o hQ b ρ hρ (ε := 1) rfl x))

/-- **Clifford multiplication on `W` exchanges the half-spinors**:
`c(v) (ψ⁺, ψ⁻) = (c(v) ψ⁻, c(v) ψ⁺)`. -/
@[simp]
theorem spinorCliffordMul_apply (s : SpinCStructure F E 4) {x : X} (v : E x)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x) :
    s.spinorCliffordMul o hQ b ρ hρ x v ψ =
      (s.cliffordMul o hQ b ρ hρ (neg_neg (1 : ℂ)).symm x v ψ.2,
        s.cliffordMul o hQ b ρ hρ rfl x v ψ.1) := by
  -- `delta` rather than the equation lemma, whose generation is slow for this term.
  obtain ⟨ψ₁, ψ₂⟩ := ψ
  delta spinorCliffordMul
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.prodMapL_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_prodMap', ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.prodComm_apply, Prod.swap_prod_mk, Prod.map_apply,
    cliffordMulL_apply_apply]

/-- **The Clifford relation on `W`**: `c(v) c(v) = -⟪v, v⟫` for every vector `v ∈ E x`. -/
theorem spinorCliffordMul_spinorCliffordMul (s : SpinCStructure F E 4) {x : X} (v : E x)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x) :
    s.spinorCliffordMul o hQ b ρ hρ x v (s.spinorCliffordMul o hQ b ρ hρ x v ψ) =
      -⟪v, v⟫_ℝ • ψ := by
  refine Prod.ext ?_ ?_ <;>
    simp only [spinorCliffordMul_apply, cliffordMul_cliffordMul, real_inner_self_eq_norm_sq,
      Prod.smul_fst, Prod.smul_snd, RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.ofReal_eq_complex_ofReal]

/-- **Clifford multiplication on `W` is complex linear**: `c(v) (z • ψ) = z • c(v) ψ` for
`z : ℂ`. -/
theorem spinorCliffordMul_smul (s : SpinCStructure F E 4) {x : X} (v : E x) (z : ℂ)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x) :
    s.spinorCliffordMul o hQ b ρ hρ x v (z • ψ) = z • s.spinorCliffordMul o hQ b ρ hρ x v ψ := by
  simp only [spinorCliffordMul_apply, Prod.smul_fst, Prod.smul_snd, _root_.map_smul, Prod.smul_mk]

/-- **Clifford multiplication on `W` is skew-adjoint** for the orthogonal sum
`⟪ψ, φ⟫ = ⟪ψ⁺, φ⁺⟫ + ⟪ψ⁻, φ⁻⟫` of the Hermitian metrics of the half-spinor bundles:
`⟪c(v) ψ, φ⟫ = -⟪ψ, c(v) φ⟫`. -/
theorem inner_fst_add_inner_snd_spinorCliffordMul_left (s : SpinCStructure F E 4) {x : X}
    (v : E x)
    (ψ φ : s.halfSpinorBundle o hQ b ρ hρ 1 x × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x) :
    ⟪(s.spinorCliffordMul o hQ b ρ hρ x v ψ).1, φ.1⟫_ℂ +
        ⟪(s.spinorCliffordMul o hQ b ρ hρ x v ψ).2, φ.2⟫_ℂ =
      -(⟪ψ.1, (s.spinorCliffordMul o hQ b ρ hρ x v φ).1⟫_ℂ +
        ⟪ψ.2, (s.spinorCliffordMul o hQ b ρ hρ x v φ).2⟫_ℂ) := by
  simp only [spinorCliffordMul_apply, inner_cliffordMul_left]
  ring

/-- Clifford multiplication on `W` scales norms by `‖v‖`: `‖c(v) ψ‖ = ‖v‖ ‖ψ‖`, for the sup norm
of `W⁺_x × W⁻_x`. -/
theorem norm_spinorCliffordMul (s : SpinCStructure F E 4) {x : X} (v : E x)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x) :
    ‖s.spinorCliffordMul o hQ b ρ hρ x v ψ‖ = ‖v‖ * ‖ψ‖ := by
  simp [Prod.norm_def, norm_cliffordMul, mul_max_of_nonneg _ _ (norm_nonneg v), max_comm]

/-- **Clifford multiplication anticommutes with the chirality** `Γ (ψ⁺, ψ⁻) = (ψ⁺, -ψ⁻)` of `W`:
`c(v) (Γ ψ) = -Γ (c(v) ψ)`. -/
theorem spinorCliffordMul_apply_neg_snd (s : SpinCStructure F E 4) {x : X} (v : E x)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x) :
    s.spinorCliffordMul o hQ b ρ hρ x v (ψ.1, -ψ.2) =
      -((s.spinorCliffordMul o hQ b ρ hρ x v ψ).1, -(s.spinorCliffordMul o hQ b ρ hρ x v ψ).2) := by
  simp

end CliffordMul

/-! ### The `Spinᶜ` connection on `W` is Clifford compatible -/

section Connection

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ F)]
  (s : SpinCStructure F E 4) [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1)
  (cov : CovariantDerivative IB F E) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

variable (o hQ b ρ hρ) in
/-- The **`Spinᶜ` connection** `∇^ω` on the spinor bundle `W = W⁺ ⊕ W⁻` of `s`, for a metric
connection `∇` on `E` and a connection form `A'` on the determinant circle bundle: the direct sum
`∇^ω ⊕ ∇^ω` of the covariant derivatives (`TauCeti.AssociatedBundle.covariantDerivative`) that the
`Spinᶜ` connection form `ω` (`TauCeti.SpinCStructure.connectionForm`) induces on the half-spinor
bundles `W⁺ = W^1` and `W⁻ = W^{-1}`. -/
def spinorCovariantDerivative (hcov : cov.IsMetricCompatible) :
    CovariantDerivative IB (o.HalfSpinModel hQ b ρ hρ 1 × o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ)))
      (s.halfSpinorBundle o hQ b ρ hρ 1 ×ᵇ s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ))) :=
  (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
      (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
        A')).prod
    (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ)))
      (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
        A'))

/-- The `Spinᶜ` connection on `W = W⁺ ⊕ W⁻` is the direct-sum connection
(`CovariantDerivative.prod`) of the covariant derivatives of `ω` on the half-spinor bundles, so the
calculus of direct-sum connections applies to it. -/
theorem spinorCovariantDerivative_def (hcov : cov.IsMetricCompatible) :
    s.spinorCovariantDerivative o hQ b ρ hρ hs A' cov hcov =
      (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
        (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
          A')).prod
      (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ)))
        (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
          A')) :=
  (rfl)

/-- The `Spinᶜ` connection on `W = W⁺ ⊕ W⁻` is `∇^ω (ψ⁺, ψ⁻) = (∇^ω ψ⁺, ∇^ω ψ⁻)`. -/
@[simp]
theorem spinorCovariantDerivative_apply (hcov : cov.IsMetricCompatible)
    (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) y)
    (x : B) (v : TangentSpace IB x) :
    s.spinorCovariantDerivative o hQ b ρ hρ hs A' cov hcov ψ x v =
      (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
          (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
            A') (fun y ↦ (ψ y).1) x v,
        AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ)))
          (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
            A') (fun y ↦ (ψ y).2) x v) :=
  CovariantDerivative.prod_apply _ _ ψ x v

/-- **The `Spinᶜ` connection on `W = W⁺ ⊕ W⁻` is smooth**, for a smooth metric connection `∇` on `E`
and a connection form `A'` on the determinant circle bundle. -/
theorem contMDiffCovariantDerivative_spinorCovariantDerivative
    (hcov : cov.IsMetricCompatible) (hA' : IsConnectionForm A') :
    (s.spinorCovariantDerivative o hQ b ρ hρ hs A' cov hcov).ContMDiffCovariantDerivative ∞ := by
  have hω := s.isConnectionForm_connectionForm hs _ A'
    (cov.isConnectionForm_orthonormalFrameConnectionForm hcov) hA'
  have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ 1) hω ⊤
  have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ))) hω ⊤
  rw [spinorCovariantDerivative_def]
  exact CovariantDerivative.contMDiffCovariantDerivative_prod _ _

/-- **The `Spinᶜ` connection on `W = W⁺ ⊕ W⁻` is Clifford compatible.** Let `∇` be a metric
connection on the rank-four Riemannian bundle `E`, such as the Levi-Civita connection of a
Riemannian four-manifold, and `A'` a one-form, such as a connection form, on the determinant circle
bundle. The `Spinᶜ` connection `∇^ω` on `W` (`TauCeti.SpinCStructure.spinorCovariantDerivative`) is
Clifford compatible with Clifford multiplication `c` on `W` and with `∇`: for sections `Y` of `E`
and `ψ` of `W` differentiable at the base point,

`∇^ω_X (c(Y) ψ) = c(∇_X Y) ψ + c(Y) ∇^ω_X ψ`. -/
theorem isCliffordCompatible_spinorCovariantDerivative (hcov : cov.IsMetricCompatible) :
    (s.spinorCovariantDerivative o hQ b ρ hρ hs A' cov hcov).IsCliffordCompatible cov
      (s.spinorCliffordMul o hQ b ρ hρ) := by
  rw [spinorCovariantDerivative]
  refine CovariantDerivative.isCliffordCompatible_prod
    (c₁ := s.cliffordMulL o hQ b ρ hρ (neg_neg (1 : ℂ)).symm) (c₂ := s.cliffordMulL o hQ b ρ hρ rfl)
    (fun y w ψ ↦ by simp only [spinorCliffordMul_apply, cliffordMulL_apply_apply]) ?_ ?_ <;>
  · intro Y ψ x hY hψ X
    simp only [cliffordMulL_apply_apply]
    exact covariantDerivative_cliffordMul_connectionForm s hs A' cov hcov _ hY hψ X

/-- **Multiplication by `i` is parallel** for the `Spinᶜ` connection on `W⁺ ⊕ W⁻`. -/
theorem hom_spinorCovariantDerivative_smulIEquiv_eq_zero (hcov : cov.IsMetricCompatible) (x : B) :
    (s.spinorCovariantDerivative o hQ b ρ hρ hs A' cov hcov).hom
      (s.spinorCovariantDerivative o hQ b ρ hρ hs A' cov hcov)
      (fun y ↦ (Complex.smulIEquiv (s.halfSpinorBundle o hQ b ρ hρ 1 y ×
        s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) y)).toContinuousLinearMap) x = 0 := by
  refine CovariantDerivative.hom_smulIEquiv_eq_zero _ fun σ hσ ↦ ?_
  have hσ' := mdifferentiableAt_section_prod_iff.1 hσ
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [smul_apply, spinorCovariantDerivative_apply, spinorCovariantDerivative_apply]
  simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk]
  rw [AssociatedBundle.covariantDerivative_const_smul (𝕜 := ℂ) _ hσ'.1 Complex.I v,
    AssociatedBundle.covariantDerivative_const_smul (𝕜 := ℂ) _ hσ'.2 Complex.I v]

end Connection

end TauCeti.SpinCStructure
