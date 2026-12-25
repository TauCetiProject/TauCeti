/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CliffordIsomorphism
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Clifford
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Lichnerowicz.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric

/-!
# The twisting curvature of the spinor bundle of a `Spinᶜ` structure

Let `B` be a Riemannian four-manifold with its Levi-Civita connection, `s` a smooth `Spinᶜ`
structure on `TB` with half-spinor bundles `W⁺` and `W⁻` of complex rank two, and `A'` a connection
form on the determinant circle bundle of `s`, with curvature `F_A = i F` for a real two-form `F`
(`TauCeti.PrincipalBundle.IsConnectionForm.circleCurvature`). They give the `Spinᶜ` connection
`∇_A` on `W = W⁺ ⊕ W⁻` (`TauCeti.SpinCStructure.spinorCovariantDerivative`). Its curvature is the
spin curvature `R^S`, the Levi-Civita curvature acting through Clifford multiplication
(`TauCeti.spinCurvature`), plus a **twisting curvature** `K`
(`CovariantDerivative.twistingCurvature`). This file proves

`K(u, v) ψ = (i F(u, v) / 2) ψ`

(`TauCeti.SpinCStructure.twistingCurvature_spinorCovariantDerivative_apply`): the twisting curvature
is half the curvature of the determinant connection.

**The argument.** On the fibre of `W⁺` at a point:

* `K(u, v)` commutes with Clifford multiplication, since `∇_A` is Clifford compatible
  (`TauCeti.SpinCStructure.twistingCurvature_spinorCovariantDerivative_spinorCliffordMul`);
* an endomorphism of `W⁺_x` commuting with all products `c(u) c(w)` is half its trace
  (`TauCeti.SpinCStructure.eq_trace_div_two_smul_of_forall_apply_cliffordMul`). Such an endomorphism
  commutes with the Clifford map `C_x` of every two-vector, so with `C_x(q_x(ψ)) = Q₀(ψ)` for every
  `ψ`, and `Q₀(ψ)` has `ψ` as an eigenvector;
* `R^S(u, v)` acts on `W⁺_x` through `C_x`, hence without trace;
* the curvature of `W⁺` has trace `i F(u, v)`
  (`TauCeti.SpinCStructure.trace_eq_of_forall_eq_curvatureTensor_halfSpinorBundle`), because it is
  the curvature of the `Spinᶜ` connection form acting through the Lie algebra of `Spinᶜ(4)`, whose
  elements act on the half-spinors with trace the differential of `det`
  (`TauCeti.SpinCStructure.trace_eq_of_forall_eq_fundamentalLinearMap`).

So `K(u, v)` is `i F(u, v) / 2` on `W⁺`, and Clifford multiplication by a nonzero vector carries
this to `W⁻`.

## Main results

* `TauCeti.SpinCStructure.twistingCurvature_spinorCovariantDerivative_apply`: the twisting curvature
  of the `Spinᶜ` connection is `i F / 2`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Theorem II.8.17 and Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1–§3.2.
-/

public section

noncomputable section

open Bundle Manifold Module Module.End CliffordAlgebra CliffordAlgebra.spinCGroup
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
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ}

/-! ### Products of Clifford multiplications -/

section CliffordProduct

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

/-- A product of two Clifford multiplications preserves `W⁺`. -/
private theorem spinorCliffordMul_spinorCliffordMul_mk_zero (s : SpinCStructure F E 4) {x : X}
    (u w : E x) (φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.spinorCliffordMul o hQ b ρ hρ x u (s.spinorCliffordMul o hQ b ρ hρ x w (φ, 0)) =
      (s.cliffordMul o hQ b ρ hρ (neg_neg (1 : ℂ)).symm x u
        (s.cliffordMul o hQ b ρ hρ rfl x w φ), 0) := by
  simp only [spinorCliffordMul_apply, _root_.map_zero]

end CliffordProduct

/-! ### The twisting curvature of the spinor bundle -/

section Twisting

open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)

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
  {A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance : IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

-- The half-spinor bundles of a smooth `Spinᶜ` structure are smooth.
local instance : ContMDiffVectorBundle ∞ (o.HalfSpinModel hQ b ρ hρ ε)
    (s.halfSpinorBundle o hQ b ρ hρ ε) IB :=
  AssociatedBundle.contMDiffVectorBundle (n := ∞) (IB := IB) (𝕜 := ℝ) (G := SpinC) IC
    (P := s.P) (F := o.HalfSpinModel hQ b ρ hρ ε)

omit [SigmaCompactSpace B] [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC] in
/-- **The spin curvature acts on `W⁺` through the Clifford map**: `R^S(u, v)` acts on `W⁺_x` as
`-i C_x(β)` for a two-vector `β`, namely `β = (1 / 4) ∑ₖ ∑ₗ ⟪R(u, v) eₖ, eₗ⟫ eₖ ∧ eₗ`. -/
private theorem exists_spinCurvature_mk_zero_eq (x : B) (u v : TangentSpace IB x) :
    ∃ β : ⋀[ℝ]^2 (TangentSpace IB x), ∀ φ : s.halfSpinorBundle o hQ b ρ hρ 1 x,
      spinCurvature (s.spinorCliffordMul o hQ b ρ hρ) x u v (φ, 0) =
        (-(Complex.I • s.cliffordRestriction o hQ b ρ hρ x β φ), 0) := by
  let e := stdOrthonormalBasis ℝ (TangentSpace IB x)
  let r := (leviCivitaConnection IB B).curvatureFourTensor x
  refine ⟨(4 : ℝ)⁻¹ • ∑ k, ∑ l, r ![u, v, e l, e k] • exteriorPower.ιMulti ℝ 2 ![e k, e l],
    fun φ ↦ ?_⟩
  have hterm (k l) : r ![u, v, e l, e k] • s.spinorCliffordMul o hQ b ρ hρ x (e k)
        (s.spinorCliffordMul o hQ b ρ hρ x (e l) (φ, 0)) =
      (-(Complex.I • (r ![u, v, e l, e k] • s.cliffordRestriction o hQ b ρ hρ x
        (exteriorPower.ιMulti ℝ 2 ![e k, e l])) φ), 0) := by
    rcases eq_or_ne k l with rfl | hkl
    · -- The diagonal coefficients vanish, since `R(u, v)` is skew.
      have hr : r ![u, v, e k, e k] = 0 := by
        rw [CovariantDerivative.curvatureFourTensor_apply]
        exact (isMetricCompatible_leviCivitaConnection IB).inner_curvatureTensor_self_eq_zero
          x u v (e k)
      simp only [hr, zero_smul, _root_.zero_apply, smul_zero, neg_zero, Prod.zero_eq_mk]
    · refine Prod.ext ?_ (by simp)
      rw [_root_.smul_apply, cliffordRestriction_ιMulti_apply_of_inner_eq_zero s
        (e.orthonormal.2 hkl)]
      simp only [spinorCliffordMul_apply, Prod.smul_fst, smul_comm Complex.I, smul_smul,
        Complex.I_mul_I, neg_smul, one_smul, smul_neg, neg_neg]
  rw [spinCurvature_apply_eq_sum_sum e]
  simp only [r] at hterm
  simp only [hterm, _root_.map_smul, _root_.map_sum, _root_.smul_apply, _root_.sum_apply, r]
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum, Finset.smul_sum, smul_comm Complex.I]
  · simp [Prod.snd_sum]

/-- **The curvature of the `Spinᶜ` connection on `W = W⁺ ⊕ W⁻`** is the direct sum of the
curvatures of the half-spinor bundles. -/
theorem curvatureTensor_spinorCovariantDerivative_apply
    (cov : CovariantDerivative IB EB (fun x : B ↦ TangentSpace IB x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A') (x : B) (u v : TangentSpace IB x)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x) :
    haveI := s.contMDiffCovariantDerivative_spinorCovariantDerivative (o := o) (hQ := hQ) (b := b)
      (ρ := ρ) (hρ := hρ) hs A' cov hcov hA'
    haveI hω := s.isConnectionForm_connectionForm hs _ A'
      (cov.isConnectionForm_orthonormalFrameConnectionForm hcov) hA'
    haveI := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
      (F := o.HalfSpinModel hQ b ρ hρ 1) hω ⊤
    haveI := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
      (F := o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ))) hω ⊤
    (s.spinorCovariantDerivative o hQ b ρ hρ hs A' cov hcov).curvatureTensor x u v ψ =
      ((AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
          (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
            A')).curvatureTensor x u v ψ.1,
        (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ)))
          (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
            A')).curvatureTensor x u v ψ.2) := by
  have := s.contMDiffCovariantDerivative_spinorCovariantDerivative (o := o) (hQ := hQ) (b := b)
    (ρ := ρ) (hρ := hρ) hs A' cov hcov hA'
  have hω := s.isConnectionForm_connectionForm hs _ A'
    (cov.isConnectionForm_orthonormalFrameConnectionForm hcov) hA'
  have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ 1) hω ⊤
  have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ))) hω ⊤
  rw [CovariantDerivative.curvatureTensor_congr _ (cov' := CovariantDerivative.prod _ _)
    (fun σ _ y ↦ by rw [spinorCovariantDerivative_def]),
    CovariantDerivative.curvatureTensor_prod_apply]

/-- **The twisting curvature of the `Spinᶜ` connection commutes with Clifford multiplication.** -/
theorem twistingCurvature_spinorCovariantDerivative_spinorCliffordMul (hA' : IsConnectionForm A')
    (x : B) (u v w : TangentSpace IB x)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x) :
    haveI := s.contMDiffCovariantDerivative_spinorCovariantDerivative (o := o) (hQ := hQ) (b := b)
      (ρ := ρ) (hρ := hρ) hs A' (leviCivitaConnection IB B)
        (isMetricCompatible_leviCivitaConnection IB) hA'
    (s.spinorCovariantDerivative o hQ b ρ hρ hs A' (leviCivitaConnection IB B)
        (isMetricCompatible_leviCivitaConnection IB)).twistingCurvature
          (s.spinorCliffordMul o hQ b ρ hρ) x u v (s.spinorCliffordMul o hQ b ρ hρ x w ψ) =
      s.spinorCliffordMul o hQ b ρ hρ x w
        ((s.spinorCovariantDerivative o hQ b ρ hρ hs A' (leviCivitaConnection IB B)
          (isMetricCompatible_leviCivitaConnection IB)).twistingCurvature
            (s.spinorCliffordMul o hQ b ρ hρ) x u v ψ) := by
  have hLC := isMetricCompatible_leviCivitaConnection IB (M := B)
  set LC := leviCivitaConnection IB B
  have := s.contMDiffCovariantDerivative_spinorCovariantDerivative (o := o) (hQ := hQ) (b := b)
    (ρ := ρ) (hρ := hρ) hs A' LC hLC hA'
  have hω := s.isConnectionForm_connectionForm hs _ A'
    (LC.isConnectionForm_orthonormalFrameConnectionForm hLC) hA'
  have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ 1) hω ⊤
  have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ))) hω ⊤
  refine CovariantDerivative.twistingCurvature_apply_clifford
    (V := fun y ↦ s.halfSpinorBundle o hQ b ρ hρ 1 y × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) y)
    (c := s.spinorCliffordMul o hQ b ρ hρ)
    s.spinorCliffordMul_spinorCliffordMul (fun w e ↦ ?_) w ψ
  have hcomp := s.isCliffordCompatible_spinorCovariantDerivative (o := o) (hQ := hQ) (b := b)
    (ρ := ρ) (hρ := hρ) hs A' LC hLC hA'
  rw [spinorCovariantDerivative_def] at hcomp
  have h := hcomp.curvatureTensor_prod_leibniz
    (c₁ := s.cliffordMulL o hQ b ρ hρ (neg_neg (1 : ℂ)).symm) (c₂ := s.cliffordMulL o hQ b ρ hρ rfl)
    (fun y w ψ ↦ by simp only [spinorCliffordMul_apply, cliffordMulL_apply_apply])
    (s.contMDiff_cliffordMulL hs _) (s.contMDiff_cliffordMulL hs _) x u v w e
  rwa [← CovariantDerivative.curvatureTensor_congr
    (s.spinorCovariantDerivative o hQ b ρ hρ hs A' LC hLC)
    (fun σ _ y ↦ by rw [spinorCovariantDerivative_def])] at h

section Identification

variable [IB.Boundaryless]

/-- The twisting curvature acts on `W⁺` by the scalar `i F(u, v) / 2`: it commutes with Clifford
multiplication, so it is scalar there, and its trace is that of the curvature of `W⁺`, the spin
curvature being trace free. -/
private theorem twistingCurvature_spinorCovariantDerivative_mk_zero
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    (x : B) (u v : TangentSpace IB x) (φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    haveI := s.contMDiffCovariantDerivative_spinorCovariantDerivative (o := o) (hQ := hQ) (b := b)
      (ρ := ρ) (hρ := hρ) hs A' (leviCivitaConnection IB B)
        (isMetricCompatible_leviCivitaConnection IB) hA'
    (s.spinorCovariantDerivative o hQ b ρ hρ hs A' (leviCivitaConnection IB B)
        (isMetricCompatible_leviCivitaConnection IB)).twistingCurvature
          (s.spinorCliffordMul o hQ b ρ hρ) x u v (φ, 0) =
      ((hA'.circleCurvature.val x ![u, v] / 2 * Complex.I : ℂ) • φ, 0) := by
  have hcomm := s.twistingCurvature_spinorCovariantDerivative_spinorCliffordMul (o := o)
    (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) hs hA' x u v
  have hLC := isMetricCompatible_leviCivitaConnection IB (M := B)
  have := s.contMDiffCovariantDerivative_spinorCovariantDerivative (o := o) (hQ := hQ) (b := b)
    (ρ := ρ) (hρ := hρ) hs A' _ hLC hA'
  have hA := CovariantDerivative.isConnectionForm_orthonormalFrameConnectionForm
    (V := EuclideanSpace ℝ (Fin 4)) (F := EB) (E := fun x : B ↦ TangentSpace IB x)
    (cov := leviCivitaConnection IB B) hLC
  have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ 1) (s.isConnectionForm_connectionForm hs _ A' hA hA') ⊤
  obtain ⟨β, hβ⟩ := s.exists_spinCurvature_mk_zero_eq (o := o) (hQ := hQ) (b := b) (ρ := ρ)
    (hρ := hρ) x u v
  -- The curvature `R` of `W⁺` and the twisting curvature `T = R + i C_x(β)`.
  let R : Module.End ℂ (s.halfSpinorBundle o hQ b ρ hρ 1 x) :=
    { toFun := (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
        (s.connectionForm hs ((leviCivitaConnection IB B).orthonormalFrameConnectionForm
          (EuclideanSpace ℝ (Fin 4)) hLC) A')).curvatureTensor x u v
      map_add' := _root_.map_add _
      map_smul' := AssociatedBundle.curvatureTensor_covariantDerivative_const_smul
        (s.isConnectionForm_connectionForm hs _ A' hA hA') x u v }
  let T : Module.End ℂ (s.halfSpinorBundle o hQ b ρ hρ 1 x) :=
    R + Complex.I • (s.cliffordRestriction o hQ b ρ hρ x β).toLinearMap
  have hT (χ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
      (s.spinorCovariantDerivative o hQ b ρ hρ hs A' (leviCivitaConnection IB B)
        hLC).twistingCurvature (s.spinorCliffordMul o hQ b ρ hρ) x u v (χ, 0) = (T χ, 0) := by
    rw [CovariantDerivative.twistingCurvature_apply, hβ,
      s.curvatureTensor_spinorCovariantDerivative_apply hs _ hLC hA']
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sub, sub_neg_eq_add, T, R, LinearMap.add_apply, LinearMap.smul_apply,
        ContinuousLinearMap.coe_coe, LinearMap.coe_mk, AddHom.coe_mk]
    · simp
  have hTc (a w : TangentSpace IB x) (χ) :
      T (s.cliffordMul o hQ b ρ hρ (neg_neg (1 : ℂ)).symm x a
        (s.cliffordMul o hQ b ρ hρ rfl x w χ)) =
      s.cliffordMul o hQ b ρ hρ (neg_neg (1 : ℂ)).symm x a
        (s.cliffordMul o hQ b ρ hρ rfl x w (T χ)) := by
    have h := (hcomm a (s.spinorCliffordMul o hQ b ρ hρ x w (χ, 0))).trans
      (congrArg _ (hcomm w (χ, 0)))
    rw [spinorCliffordMul_spinorCliffordMul_mk_zero, hT, hT,
      spinorCliffordMul_spinorCliffordMul_mk_zero] at h
    exact congrArg Prod.fst h
  have htr : LinearMap.trace ℂ _ T = hA'.circleCurvature.val x ![u, v] * Complex.I := by
    rw [_root_.map_add, _root_.map_smul, trace_cliffordRestriction, smul_zero, add_zero]
    exact s.trace_eq_of_forall_eq_curvatureTensor_halfSpinorBundle hs
      (by rw [← positiveHalfSpinors_eq_eigenspace, h₂]) hA hA' x u v R fun _ ↦ rfl
  rw [hT, eq_trace_div_two_smul_of_forall_apply_cliffordMul h₂ s hTc, htr, LinearMap.smul_apply,
    one_apply_eq_self, mul_div_right_comm]

/-- **The twisting curvature of the `Spinᶜ` connection is half the curvature of the determinant
connection.** For the `Spinᶜ` connection `∇_A` on `W = W⁺ ⊕ W⁻` over the Levi-Civita connection and
a determinant connection with curvature `F_A = i F`, when `W⁺` has complex rank two,
`K(u, v) ψ = (i F(u, v) / 2) ψ`. -/
theorem twistingCurvature_spinorCovariantDerivative_apply
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    (x : B) (u v : TangentSpace IB x)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x) :
    haveI := s.contMDiffCovariantDerivative_spinorCovariantDerivative (o := o) (hQ := hQ) (b := b)
      (ρ := ρ) (hρ := hρ) hs A' (leviCivitaConnection IB B)
        (isMetricCompatible_leviCivitaConnection IB) hA'
    (s.spinorCovariantDerivative o hQ b ρ hρ hs A' (leviCivitaConnection IB B)
        (isMetricCompatible_leviCivitaConnection IB)).twistingCurvature
          (s.spinorCliffordMul o hQ b ρ hρ) x u v ψ =
      (hA'.circleCurvature.val x ![u, v] / 2 * Complex.I : ℂ) • ψ := by
  have hK := s.twistingCurvature_spinorCovariantDerivative_mk_zero (hQ := hQ) (b := b)
    (hρ := hρ) hs h₂ hA' x u v
  have hcomm := s.twistingCurvature_spinorCovariantDerivative_spinorCliffordMul (o := o)
    (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) hs hA' x u v
  have := s.contMDiffCovariantDerivative_spinorCovariantDerivative (o := o) (hQ := hQ) (b := b)
    (ρ := ρ) (hρ := hρ) hs A' (leviCivitaConnection IB B)
      (isMetricCompatible_leviCivitaConnection IB) hA'
  set K := (s.spinorCovariantDerivative o hQ b ρ hρ hs A' (leviCivitaConnection IB B)
    (isMetricCompatible_leviCivitaConnection IB)).twistingCurvature
      (s.spinorCliffordMul o hQ b ρ hρ) x u v
  set a : ℂ := hA'.circleCurvature.val x ![u, v] / 2 * Complex.I
  -- On `W⁻` the scalar is carried over from `W⁺` by Clifford multiplication by some `w ≠ 0`.
  have hneg (χ : s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x) :
      K ((0 : s.halfSpinorBundle o hQ b ρ hρ 1 x), χ) = (0, a • χ) := by
    have hEB : finrank ℝ EB = 4 := by
      rw [← (Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB),
        finrank_euclideanSpace_fin]
    have : Nontrivial (TangentSpace IB x) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (M := EB) (by rw [hEB]; norm_num)
    obtain ⟨w, hw⟩ := exists_ne (0 : TangentSpace IB x)
    have h := hcomm w (s.spinorCliffordMul o hQ b ρ hρ x w (0, χ))
    have hc : s.spinorCliffordMul o hQ b ρ hρ x w ((0 : s.halfSpinorBundle o hQ b ρ hρ 1 x), χ) =
        (s.cliffordMul o hQ b ρ hρ (neg_neg (1 : ℂ)).symm x w χ, 0) := by
      simp only [spinorCliffordMul_apply, _root_.map_zero]
    rw [spinorCliffordMul_spinorCliffordMul, _root_.map_smul, hc, hK,
      show ((a • s.cliffordMul o hQ b ρ hρ (neg_neg (1 : ℂ)).symm x w χ,
          (0 : s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x))) =
        a • s.spinorCliffordMul o hQ b ρ hρ x w (0, χ) by rw [hc, Prod.smul_mk, smul_zero],
      spinorCliffordMul_smul, spinorCliffordMul_spinorCliffordMul, smul_comm a] at h
    simpa only [Prod.smul_mk, smul_zero] using
      smul_right_injective _ (neg_ne_zero.2 (inner_self_ne_zero.2 hw)) h
  obtain ⟨φ, χ⟩ := ψ
  have hsplit : (φ, χ) = (φ, (0 : s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x)) + (0, χ) := by
    simp
  rw [hsplit, _root_.map_add, hK, hneg, smul_add, Prod.smul_mk, Prod.smul_mk, smul_zero,
    smul_zero]

end Identification

end Twisting

end TauCeti.SpinCStructure
