/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.QuadraticTwoForm
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.OneForm.Basic
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothHalfSpinor.Basic
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.LeviCivita
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Prod
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis

/-!
# The `Spinᶜ` Dirac operator and Clifford multiplication by a one-form

Let `B` be a Riemannian four-manifold with its Levi-Civita connection, `s` a smooth `Spinᶜ`
structure on `TB` with half-spinor bundles `W⁺` and `W⁻`, and `A'` a connection form on the
determinant circle bundle of `s`, with chiral Dirac operators `D_A⁺ : Γ(W⁺) → Γ(W⁻)` and
`D_A⁻ : Γ(W⁻) → Γ(W⁺)` (`TauCeti.SpinCStructure.halfSpinorDiracOperator`). For a smooth real
one-form `θ` with metric dual `θ♯` and a section `ψ` of `W⁺` this file proves

`D_A⁻ (c(θ♯) ψ) = -c(θ♯) D_A⁺ ψ - 2 ∇_(A, θ♯) ψ - (div θ♯) ψ - i C(dθ) ψ`

(`TauCeti.SpinCStructure.halfSpinorDiracOperator_cliffordMul_metricDual`), where
`C_x(u ∧ w) = i c(u) c(w)` for `u ⟂ w` is the Clifford map of two-vectors
(`TauCeti.SpinCStructure.cliffordRestriction`). Since `div θ♯ = -d*θ` and only the self-dual part of
a two-form acts on `W⁺`, the zeroth-order terms in `ψ` are `d*θ` and `d⁺θ`. These are the two
components of the gauge-fixed linearization `d* ⊕ d⁺` of the anti-self-dual equations, so the
identity couples that operator to the Dirac operator in the linearization of the Seiberg–Witten
equations.

It is `CovariantDerivative.IsCliffordCompatibleAt.diracOperator_clifford_eq` on the graded Clifford
module `W⁺ ⊕ W⁻`, with `dθ(u, w) = ⟪∇_u θ♯, w⟫ - ⟪∇_w θ♯, u⟫`.

The section `c(θ♯) ψ` is smooth when `ψ` is
(`TauCeti.SpinCStructure.contMDiff_cliffordMul_metricDual`). The adjoint of `θ ↦ c(θ♯) ψ` sends a
smooth section `χ` of `W⁻` to the smooth one-form `v ↦ Re⟪χ, c(v) ψ⟫`
(`TauCeti.SpinCStructure.exists_forall_inner_metricDual_eq_re_inner_cliffordMul`). When `W⁺` has
rank two and `ψ` has no zeros, every smooth section of `W⁻` is `c(θ♯) ψ` for a smooth real one-form
`θ` (`TauCeti.SpinCStructure.exists_forall_cliffordMul_metricDual_eq`).

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II, §5.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §4.6.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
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
local instance instIsContinuousRiemannianBundleTangentSpaceOneForm :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceOneForm (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
    finrank_euclideanSpace_fin⟩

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

/-- The exterior derivative `dθ` of a smooth one-form at `x`, as a two-vector. -/
local notation "d♯[" θ ", " x "]" => LinearEquiv.symm (alternatingFormEquiv (TangentSpace IB x) 2)
  (Subtype.val (mextDerivₗ IB 1 θ) x)

omit [SigmaCompactSpace B] in
include hs in
/-- Clifford multiplication by the metric dual of a smooth one-form preserves smoothness: for a
smooth section `ψ` of `W^ε`, the section `c(θ♯) ψ` of `W^{ε'}`, `ε' = -ε`, is smooth. -/
theorem contMDiff_cliffordMul_metricDual {ε ε' : ℂ} (hε : ε' = -ε)
    (θ : SmoothForm IB B ℝ 1) {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y))) :
    ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε')) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε') y
        (s.cliffordMul o hQ b ρ hρ hε y (θ♯ y) (ψ y))) := by
  simpa only [cliffordMulL_apply_apply] using
    (s.contMDiff_cliffordMulL hs hε).clm_bundle_apply₂ θ.contMDiff_metricDual hψ

omit [SigmaCompactSpace B] in
include hs in
/-- **The one-form of a pair of half-spinors.** For smooth sections `ψ` of `W^ε` and `χ` of
`W^{ε'}`, `ε' = -ε`, the real one-form `v ↦ Re⟪χ, c(v) ψ⟫` is smooth. It is the adjoint of
`θ ↦ c(θ♯) ψ` applied to `χ`. -/
theorem exists_forall_inner_metricDual_eq_re_inner_cliffordMul {ε ε' : ℂ} (hε : ε' = -ε)
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)))
    {χ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε' y}
    (hχ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε')) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε') y (χ y))) :
    ∃ θ : SmoothForm IB B ℝ 1, ∀ x v,
      ⟪θ♯ x, v⟫_ℝ = (⟪χ x, s.cliffordMul o hQ b ρ hρ hε x v (ψ x)⟫_ℂ).re := by
  let α (x : B) : TangentSpace IB x →L[ℝ] ℝ :=
    (Complex.reCLM ∘L (innerSL ℂ (χ x)).restrictScalars ℝ) ∘L
      (s.cliffordMulL o hQ b ρ hρ hε x).flip (ψ x)
  have hα (x : B) (v : TangentSpace IB x) :
      α x v = (⟪χ x, s.cliffordMul o hQ b ρ hρ hε x v (ψ x)⟫_ℂ).re := by
    simp [α, cliffordMulL_apply_apply]
  have hsmooth : ContMDiff IB (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EB →L[ℝ] ℝ) (E := fun x : B ↦ TangentSpace IB x →L[ℝ] ℝ)
        x (α x)) := by
    refine (Manifold.contMDiff_hom_iff (W := Bundle.Trivial B ℝ) α).2 fun Y hY ↦ ?_
    have h : ContMDiff IB 𝓘(ℝ) ∞ fun x ↦ α x (Y x) := by
      simp only [hα, ← cliffordMulL_apply_apply]
      exact Complex.reCLM.contMDiff.comp (hχ.inner_associatedBundle (𝕜 := ℂ)
        ((s.contMDiff_cliffordMulL hs hε).clm_bundle_apply₂ hY hψ))
    intro x
    rw [contMDiffAt_section_iff]
    simpa only [Trivial.eq_trivialization B ℝ, Trivial.trivialization_apply] using h x
  refine ⟨SmoothForm.degreeOneEquiv.symm ⟨α, hsmooth⟩, fun x v ↦ ?_⟩
  rw [RoughForm.inner_metricDual, SmoothForm.degreeOneEquiv_symm_apply_apply,
    ContMDiffSection.coeFn_mk, Matrix.cons_val_zero, hα]

omit [SigmaCompactSpace B] in
include hs in
/-- **Division by a nowhere-vanishing half-spinor.** If `W^ε` has complex rank two and `ψ` is a
smooth section of `W^ε` without zeros, then every smooth section `χ` of `W^{ε'}`, `ε' = -ε`, is
`c(θ♯) ψ` for a smooth real one-form `θ`, namely `θ(v) = Re⟪χ, c(v) ψ⟫ / ‖ψ‖²`. -/
theorem exists_forall_cliffordMul_metricDual_eq {ε ε' : ℂ} (hε : ε' = -ε)
    (h₂ : finrank ℂ (Module.End.eigenspace (ρ (chirality Q o)) ε) = 2)
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y))) (hψ₀ : ∀ y, ψ y ≠ 0)
    {χ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε' y}
    (hχ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε')) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε') y (χ y))) :
    ∃ θ : SmoothForm IB B ℝ 1, ∀ x, s.cliffordMul o hQ b ρ hρ hε x (θ♯ x) (ψ x) = χ x := by
  obtain ⟨θ, hθ⟩ := s.exists_forall_inner_metricDual_eq_re_inner_cliffordMul hs hε hψ
    ((s.contMDiff_inv_norm_sq_halfSpinorBundle hψ hψ₀).smul_section hχ)
  refine ⟨θ, fun x ↦ ?_⟩
  obtain ⟨w, hw⟩ := (s.bijective_cliffordMul_apply hε h₂ (hψ₀ x)).2 (χ x)
  have hx : ‖ψ x‖ ^ 2 ≠ 0 := by simpa using hψ₀ x
  have hθw : θ♯ x = w := ext_inner_right ℝ fun v ↦ by
    rw [hθ, Pi.smul_apply', ← hw, inner_smul_left_eq_smul, Complex.smul_re,
      re_inner_cliffordMul_cliffordMul, smul_eq_mul]
    exact (inv_mul_eq_iff_eq_mul₀ hx).2 (mul_comm _ _)
  rw [hθw]
  exact hw

variable (A') in
/-- **The Dirac operator of `c(θ♯) ψ`.** Let `B` be a Riemannian four-manifold with its Levi-Civita
connection, `s` a smooth `Spinᶜ` structure on `TB` and `A'` a one-form, such as a connection form,
on its determinant circle bundle. For a smooth real one-form `θ` and a section `ψ` of `W⁺`
differentiable at `x`,

`D_A⁻ (c(θ♯) ψ) = -c(θ♯) D_A⁺ ψ - 2 ∇_(A, θ♯) ψ - (div θ♯) ψ - i C(dθ) ψ`

at `x`, where `dθ` is read as a two-vector and `C` is the Clifford map
`TauCeti.SpinCStructure.cliffordRestriction`. -/
theorem halfSpinorDiracOperator_cliffordMul_metricDual (θ : SmoothForm IB B ℝ 1)
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} {x : B}
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y)) x) :
    (D⁻) (fun y ↦ c⁺[y] (θ♯ y) (ψ y)) x =
      -s.cliffordMul o hQ b ρ hρ (neg_neg (1 : ℂ)).symm x (θ♯ x) ((D⁺) ψ x) -
          (2 : ℝ) • (∇⁺) ψ x (θ♯ x) - Manifold.divergence IB θ♯ x • ψ x -
        Complex.I • s.cliffordRestriction o hQ b ρ hρ x d♯[θ, x] (ψ x) := by
  have hLC := isMetricCompatible_leviCivitaConnection IB (M := B)
  have : IsManifold IB 2 B := .of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle IB 1 EB (fun x : B ↦ TangentSpace IB x) :=
    .of_le (n := ∞) (by simp)
  set e := stdOrthonormalBasis ℝ (TangentSpace IB x)
  have hcl (u w : TangentSpace IB x) (t : s.halfSpinorBundle o hQ b ρ hρ 1 x ×
      s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x) :
      s.spinorCliffordMul o hQ b ρ hρ x u (s.spinorCliffordMul o hQ b ρ hρ x w t) +
        s.spinorCliffordMul o hQ b ρ hρ x w (s.spinorCliffordMul o hQ b ρ hρ x u t) =
          -(2 * ⟪u, w⟫_ℝ) • t :=
    (s.spinorCliffordMul o hQ b ρ hρ x).apply_apply_add_swap_eq_neg_two_inner
      s.spinorCliffordMul_spinorCliffordMul u w t
  have hpair : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1 ×
      o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ))))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1 × o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ)))
        (E := s.halfSpinorBundle o hQ b ρ hρ 1 ×ᵇ s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ))) y
          (ψ y, 0)) x :=
    Bundle.mdifferentiableAt_section_prod_iff.2
      ⟨hψ, (contMDiff_zeroSection ℝ _ (n := 1) x).mdifferentiableAt one_ne_zero⟩
  have h := congrArg Prod.fst <|
    ((s.isCliffordCompatible_spinorCovariantDerivative (o := o) (hQ := hQ) (b := b) (ρ := ρ)
      (hρ := hρ) hs A' (leviCivitaConnection IB B) hLC).isCliffordCompatibleAt x
        ).diracOperator_clifford_eq hcl (θ.mdifferentiableAt_metricDual x) hpair e
  -- The curvature term is the Clifford map of `dθ`.
  have hC := congrArg (Complex.I • ·)
    (s.sum_sum_inner_smul_cliffordMul_cliffordMul (o := o) (hQ := hQ) (b := b) (hρ := hρ) e
      d♯[θ, x] (ψ x))
  simp only [inner_alternatingFormEquiv_symm_ιMulti,
    SmoothForm.mextDerivₗ_one_apply_eq_inner_leviCivitaConnection, Finset.smul_sum] at hC
  simp only [← spinorDiracOperator_def, spinorDiracOperator_apply, spinorCliffordMul_apply,
    spinorCovariantDerivative_apply, Prod.fst_add, Prod.fst_sub, Prod.fst_neg, Prod.smul_fst,
    Prod.fst_sum, ← Manifold.divergence_eq_sum_inner] at h
  rw [h]
  have hC' : ∑ i, ∑ j, (⟪leviCivitaConnection IB B θ♯ x (e i), e j⟫_ℝ -
      ⟪leviCivitaConnection IB B θ♯ x (e j), e i⟫_ℝ) •
        s.cliffordMul o hQ b ρ hρ (neg_neg (1 : ℂ)).symm x (e i) (c⁺[x] (e j) (ψ x)) =
      -((2 : ℝ) • Complex.I • s.cliffordRestriction o hQ b ρ hρ x d♯[θ, x] (ψ x)) := by
    rw [smul_comm (2 : ℝ), ← hC, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_comm Complex.I, smul_smul Complex.I, Complex.I_mul_I, neg_one_smul, smul_neg]
    exact (neg_neg _).symm
  rw [hC']
  module

end TauCeti.SpinCStructure
