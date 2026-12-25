/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.QuadraticTwoForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Parallel

/-!
# The curvature and the quadratic form of half-spinors along a parallel vector field

Let `X` be a Riemannian four-manifold with a `Spinᶜ` structure, half-spinor bundles `W⁺`, `W⁻` and
determinant line `L`. A connection form `A'` on the determinant circle bundle gives, with the
Levi-Civita connection, connections on `W⁺`, `W⁻` and `L`. Write the curvature of `L` as `i F`,
with `F` a real two-form. Let `T` be a parallel vector field, such as `T = ∂ₛ` on a
Riemannian product `S¹ × Y`. The energy argument for the unperturbed Seiberg–Witten equations
`D ψ = 0`, `F⁺ = q(ψ)` on `X` (`TauCeti.SeibergWitten.`
`integral_norm_diracOperator_sq_eq_add_integralTopForm_wedge`) splits the Dirac operator along `T`
and needs two facts about half-spinors `ψ`, proved here for the bundles of a `Spinᶜ` structure.

**The curvature along `T`.** The curvature of the spin connection is
`¼ ∑ᵢⱼ ⟪R eᵢ, eⱼ⟫ c(eᵢ) c(eⱼ) + ½ i F`. The Riemann curvature `R(T, v)` vanishes
(`CovariantDerivative.IsMetricCompatible.curvatureTensor_apply_eq_zero_of_cov_eq_zero`), so only
half the curvature of the determinant line remains:

`R(T, v) ψ = (F(T, v) / 2) i ψ`

(`TauCeti.SpinCStructure.curvatureTensor_halfSpinorBundle_eq_smul_of_cov_eq_zero`), for every
connection form `A'`.

**The quadratic form tested on `u ∧ v`.** For orthogonal vectors `u` and `v`,

`Re⟪ψ, c(u) c(v) (i ψ)⟫ = 4 ⟨u♭ ∧ v♭, q(ψ)⟩`

(`TauCeti.SpinCStructure.re_inner_cliffordMul_cliffordMul_I_smul`), as the Clifford map is
`C(u ∧ v) = i c(u) c(v)` and `⟪q(ψ), α⟫ = Re⟪ψ, C(α) ψ⟫ / 4`. For a solution of the curvature
equation `F⁺ = q(ψ)`, and `u = T`, this turns the curvature term `⟪ψ, c(T) c(v) (i ψ)⟫` of the split
energy identity into `4 ⟨ds ∧ v♭, F⁺⟩`, where `ds = ⟪T, ·⟫`.

## Main results

* `TauCeti.SpinCStructure.curvatureTensor_halfSpinorBundle_eq_smul_of_cov_eq_zero`: the curvature
  `R(T, v) ψ = (F(T, v) / 2) i ψ` of half-spinors along a parallel field.
* `TauCeti.SpinCStructure.re_inner_cliffordMul_cliffordMul_I_smul`: the quadratic two-form tested
  on a wedge of orthogonal vectors.

## References

* S. Baldridge, *Seiberg–Witten invariants, orbifolds, and circle actions*, Trans. Amer. Math.
  Soc. 355 (2003), 1669–1697, Theorem 15.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1–§5.2.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection
  torsion_leviCivitaConnection_eq_zero)
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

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

/-! ### The quadratic two-form on a wedge of orthogonal vectors -/

section QuadraticTwoForm

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

/-- **The quadratic two-form tested on `u ∧ v`.** For orthogonal vectors `u` and `v` of the fibre at
`x` of a bundle of rank four with a `Spinᶜ` structure, and a positive half-spinor `ψ`,

`Re⟪ψ, c(u) c(v) (i ψ)⟫ = 4 ⟨u♭ ∧ v♭, q_x(ψ)⟩`,

where `u♭ = ⟪u, ·⟫`. -/
theorem re_inner_cliffordMul_cliffordMul_I_smul (s : SpinCStructure F E 4) {x : X}
    [FiniteDimensional ℝ (E x)] {u v : E x} (h : ⟪u, v⟫_ℝ = 0)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    (⟪ψ, s.cliffordMul o hQ b ρ hρ (ε := (-1 : ℂ)) (neg_neg (1 : ℂ)).symm x u
        (s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) rfl x v (Complex.I • ψ))⟫_ℂ).re =
      4 * alternatingFormInner (E x) 2
        ((ContinuousAlternatingMap.ofSubsingleton ℝ (E x) ℝ (0 : Fin 1) (innerSL ℝ u)).wedge
          (ContinuousAlternatingMap.ofSubsingleton ℝ (E x) ℝ (0 : Fin 1) (innerSL ℝ v)))
        (alternatingFormEquiv (E x) 2 (s.quadraticTwoForm o hQ b ρ hρ x ψ)) := by
  have hv : alternatingFormEquiv (E x) 1 (exteriorPower.ιMulti ℝ 1 ![v]) =
      ContinuousAlternatingMap.ofSubsingleton ℝ (E x) ℝ (0 : Fin 1) (innerSL ℝ v) := by
    ext w
    rw [alternatingFormEquiv_ιMulti_apply]
    simp
  rw [← hv, ← alternatingFormEquiv_ιMulti_pair, alternatingFormInner_alternatingFormEquiv,
    real_inner_comm, inner_quadraticTwoForm_eq_re_inner,
    cliffordRestriction_ιMulti_apply_of_inner_eq_zero s h, _root_.map_smul, _root_.map_smul]
  ring

end QuadraticTwoForm

/-! ### The curvature of half-spinors along a parallel field -/

section Curvature

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [T2Space B] [SigmaCompactSpace B] [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1)

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance halfSpinorIsContinuousRiemannianBundle :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

/-- **The curvature of half-spinors along a parallel vector field.** Let `s` be a smooth `Spinᶜ`
structure on a Riemannian four-manifold, with the connections on the half-spinor bundles and on the
determinant line given by the Levi-Civita connection and a connection form `A'` on the
determinant circle bundle. Let the curvature of the determinant line at `x` be `i F_x`, for a real
two-form `F_x`. If the vector field `T` is smooth and parallel on an open neighbourhood of `x`, then

`R(T, v) ψ = (F_x(T, v) / 2) i ψ`

for every tangent vector `v` at `x` and every half-spinor `ψ` over `x`, positive or negative. -/
theorem curvatureTensor_halfSpinorBundle_eq_smul_of_cov_eq_zero (hA' : IsConnectionForm A')
    {ε : ℂ} {U : Set B} (hU : IsOpen U) {x : B} (hx : x ∈ U) {T : Π y : B, TangentSpace IB y}
    (hT : CMDiff[U] ∞ (T% T)) (hpar : ∀ y ∈ U, leviCivitaConnection IB B T y = 0)
    {F : TangentSpace IB x [⋀^Fin 2]→L[ℝ] ℝ}
    (hF :
      haveI := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
        (F := DeterminantModel 4) (s.isConnectionForm_connectionForm hs _ A'
          ((leviCivitaConnection IB B).isConnectionForm_orthonormalFrameConnectionForm
            (isMetricCompatible_leviCivitaConnection IB)) hA') ⊤
      ∀ (a b : TangentSpace IB x) (l : s.determinantLine x),
        (AssociatedBundle.covariantDerivative (F := DeterminantModel 4) (s.connectionForm hs
          ((leviCivitaConnection IB B).orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4))
            (isMetricCompatible_leviCivitaConnection IB)) A')).curvatureTensor x a b l =
          ((F ![a, b] : ℂ) * Complex.I) • l)
    (v : TangentSpace IB x) (ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) :
    haveI := AssociatedBundle.contMDiffVectorBundle (n := ∞) (IB := IB) (𝕜 := ℝ) (G := SpinC) IC
      (P := s.P) (F := o.HalfSpinModel hQ b ρ hρ ε)
    haveI := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
      (F := o.HalfSpinModel hQ b ρ hρ ε) (s.isConnectionForm_connectionForm hs _ A'
        ((leviCivitaConnection IB B).isConnectionForm_orthonormalFrameConnectionForm
          (isMetricCompatible_leviCivitaConnection IB)) hA') ⊤
    (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ ε) (s.connectionForm hs
      ((leviCivitaConnection IB B).orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4))
        (isMetricCompatible_leviCivitaConnection IB)) A')).curvatureTensor x (T x) v ψ =
      (F ![T x, v] / 2) • (Complex.I • ψ) := by
  have := AssociatedBundle.contMDiffVectorBundle (n := ∞) (IB := IB) (𝕜 := ℝ) (G := SpinC) IC
    (P := s.P) (F := o.HalfSpinModel hQ b ρ hρ ε)
  have := IsContMDiffRiemannianBundle.of_le (IB := IB) (F := EB)
    (E := fun x : B ↦ TangentSpace IB x) (show (2 : ℕ∞ω) ≤ ∞ from ENat.LEInfty.out)
  have hflat := (isMetricCompatible_leviCivitaConnection IB
    (M := B)).curvatureTensor_apply_eq_zero_of_cov_eq_zero
      (torsion_leviCivitaConnection_eq_zero IB) hU hx hT hpar v
  rw [s.curvatureTensor_connectionForm_eq_smul_of_curvatureTensor_eq_zero hs A'
    (leviCivitaConnection IB B) (isMetricCompatible_leviCivitaConnection IB) hA' hflat
    (hF (T x) v) 1 fun z w ↦ by rw [Orientation.HalfSpinModel.ofCircle_smul, zpow_one]]
  refine Eq.trans ?_ (algebraMap_smul ℂ (F ![T x, v] / 2) (Complex.I • ψ))
  rw [smul_smul, Complex.coe_algebraMap]
  congr 1
  push_cast
  ring

end Curvature

end TauCeti.SpinCStructure
