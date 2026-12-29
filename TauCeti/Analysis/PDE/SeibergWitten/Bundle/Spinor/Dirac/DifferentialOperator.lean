/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Basic
public import TauCeti.Geometry.Manifold.DifferentialOperator.Elliptic
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.HalfSpinor
import TauCeti.Geometry.Manifold.Riemannian.OneForm.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# The `Spinᶜ` Dirac operator as a differential operator

Let `s` be a smooth `Spinᶜ` structure on the tangent bundle of a Riemannian four-manifold `B`, with
half-spinor bundles `W^ε`, let `∇` be a smooth metric connection on `TB`, and let `A` be a
connection on the determinant circle bundle. The chiral Dirac operator `D_A : Γ(W^ε) → Γ(W^{-ε})`
(`TauCeti.SpinCStructure.halfSpinorDiracOperator`) sends smooth sections to smooth sections, and it
is a differential operator of order one. This is the form in which it acts on Sobolev spaces.

Its principal symbol at a covector `ξ` is Clifford multiplication `c(ξ♯) : W^ε → W^{-ε}` by the
metric dual vector. By the Clifford relation `c(v) c(v) = -‖v‖²` this is invertible for `ξ ≠ 0`,
with inverse `-c(ξ♯) / ‖ξ‖²`, so `D_A` is elliptic.

Translating `A` by an imaginary one-form `i θ` adds the term `(i / 2) c(θ♯) ψ` of order zero. This
file records that term as a smooth section of `Hom(Λ¹ T*B, Hom(W^ε, W^{-ε}))`.

The opposite chirality is a parameter `ε'` with `ε' = -ε`, as in
`TauCeti.SpinCStructure.halfSpinorDiracOperator`.

## Main definitions

* `TauCeti.SpinCStructure.halfCliffordOneFormSection`: the section `α ↦ (ψ ↦ (i / 2) c(α♯) ψ)`.
* `TauCeti.SpinCStructure.halfSpinorDiracSection`: the Dirac operator on smooth sections.

## Main results

* `TauCeti.SpinCStructure.halfSpinorDiracSection_mem_differentialOperators_one`: the Dirac operator
  has order one.
* `TauCeti.SpinCStructure.halfSpinorDiracSection_add_mpullback_proj_mapCoeff`:
  `D_{A + iθ} ψ = D_A ψ + (i / 2) c(θ♯) ψ`.
* `TauCeti.SpinCStructure.halfSpinorDiracSection_sub_mem_differentialOperators_zero`:
  the Dirac operators of two pairs of connections differ by an operator of order zero.
* `TauCeti.SpinCStructure.sectionPrincipalSymbol_halfSpinorDiracSection`: the principal symbol is
  `ξ ↦ c(ξ♯)`.
* `TauCeti.SpinCStructure.isSectionElliptic_halfSpinorDiracSection`: the Dirac operator is
  elliptic.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §5 and Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 3.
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

local notation "S[" ε "]" => o.HalfSpinModel hQ b ρ hρ ε

/-! ### Clifford multiplication by one-forms -/

variable (o hQ b ρ hρ) in
/-- **Half Clifford multiplication by an imaginary one-form**: the smooth section
`α ↦ (ψ ↦ (i / 2) c(α♯) ψ)` of `Hom(Λ¹ T*B, Hom(W^ε, W^{ε'}))`, `ε' = -ε`. It is the change
`c(a) / 2` of the Dirac operator when the determinant connection is translated by `a = i α`. -/
def halfCliffordOneFormSection (hε : ε' = -ε) :
    Cₛ^∞⟮IB; (EB [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] S[ε] →L[ℝ] S[ε'],
      fun x : B ↦ (TangentSpace IB x [⋀^Fin 1]→L[ℝ] Trivial B ℝ x) →L[ℝ]
        s.halfSpinorBundle o hQ b ρ hρ ε x →L[ℝ] s.halfSpinorBundle o hQ b ρ hρ ε' x⟯ where
  toFun x := LinearMap.toContinuousLinearMap
    { toFun := fun α ↦ ((Complex.I / 2) • ContinuousLinearMap.id ℝ
          (s.halfSpinorBundle o hQ b ρ hρ ε' x)) ∘L s.cliffordMulL o hQ b ρ hρ hε x
        (Riemannian.Tensor.rieszDual (I := IB) x
          ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := TangentSpace IB x) (F := ℝ)
            (0 : Fin 1)).symm α))
      map_add' := fun α β ↦ by simp only [map_add, ContinuousLinearMap.comp_add]
      map_smul' := fun c α ↦ by
        simp only [_root_.map_smul, ContinuousLinearMap.comp_smul, RingHom.id_apply] }
  contMDiff_toFun := by
    rw [Manifold.contMDiff_hom_iff]
    intro θ hθ
    rw [Manifold.contMDiff_hom_iff]
    intro ψ hψ
    -- For a smooth one-form `θ` and a smooth section `ψ`, `c(θ♯) ψ` is smooth.
    have hθ' := SmoothForm.contMDiff_metricDual
      (SmoothBundleForm.ofContMDiffSection ⟨θ, hθ⟩ : SmoothForm IB B ℝ 1)
    have hc := ((s.contMDiff_cliffordMulL (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) hs
      hε).clm_bundle_apply hθ').clm_bundle_apply hψ
    refine ((contMDiff_const (c := Complex.I / 2)).smul_totalSpace hc).congr fun x ↦ ?_
    congr 1
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
      RoughForm.metricDual_def, SmoothBundleForm.coe_ofContMDiffSection, ContMDiffSection.coeFn_mk]

omit [SigmaCompactSpace B] in
/-- The value at `α` and `ψ` of the section is `(i / 2) c(α♯) ψ`. -/
@[simp]
theorem halfCliffordOneFormSection_apply (hε : ε' = -ε) (x : B)
    (α : TangentSpace IB x [⋀^Fin 1]→L[ℝ] ℝ) (ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) :
    s.halfCliffordOneFormSection o hQ b ρ hρ hs hε x α ψ =
      (Complex.I / 2) • s.cliffordMul o hQ b ρ hρ hε x
        (Riemannian.Tensor.rieszDual (I := IB) x
          ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace IB x) ℝ (0 : Fin 1)).symm α))
        ψ := by
  rw [← cliffordMulL_apply_apply, ← ContinuousAlternatingMap.ofSubsingletonLIE_symm_apply]
  -- Generating the equation lemma of the definition times out in its match splitter, so the
  -- definition is unfolded with `delta`.
  delta halfCliffordOneFormSection
  rw [ContMDiffSection.coeFn_mk, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, ContinuousLinearMap.comp_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply]

/-! ### The Dirac operator on smooth sections -/

variable (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1)
  (cov : CovariantDerivative IB EB (fun x : B ↦ TangentSpace IB x))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

variable (o hQ b ρ hρ) {A'} in
/-- **The chiral Dirac operator on smooth sections** `D_A^ε : Γ(W^ε) → Γ(W^{ε'})`, `ε' = -ε`, as a
real-linear map. -/
def halfSpinorDiracSection (hε : ε' = -ε)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A') :
    Cₛ^∞⟮IB; S[ε], s.halfSpinorBundle o hQ b ρ hρ ε⟯ →ₗ[ℝ]
      Cₛ^∞⟮IB; S[ε'], s.halfSpinorBundle o hQ b ρ hρ ε'⟯ :=
  have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ ε) (s.isConnectionForm_connectionForm hs _ A'
      (cov.isConnectionForm_orthonormalFrameConnectionForm hcov) hA') ⊤
  CovariantDerivative.smoothDiracOperator
    (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ ε)
      (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
        A')) (s.contMDiff_cliffordMulL hs hε)

variable {A'}

/-- The operator on sections is the chiral Dirac operator pointwise. -/
@[simp]
theorem halfSpinorDiracSection_apply (hε : ε' = -ε)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A') (ψ : Cₛ^∞⟮IB; S[ε], s.halfSpinorBundle o hQ b ρ hρ ε⟯) (x : B) :
    s.halfSpinorDiracSection o hQ b ρ hρ hs cov hε hcov hA' ψ x =
      s.halfSpinorDiracOperator o hQ b ρ hρ hs A' cov hε hcov ψ x := by
  rw [halfSpinorDiracOperator_def, halfSpinorDiracSection,
    CovariantDerivative.smoothDiracOperator_apply]

/-- **The chiral Dirac operator has order one.** -/
theorem halfSpinorDiracSection_mem_differentialOperators_one (hε : ε' = -ε)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A') :
    s.halfSpinorDiracSection o hQ b ρ hρ hs cov hε hcov hA' ∈
      differentialOperators ℝ C^∞⟮IB, B; ℝ⟯ Cₛ^∞⟮IB; S[ε], s.halfSpinorBundle o hQ b ρ hρ ε⟯
        Cₛ^∞⟮IB; S[ε'], s.halfSpinorBundle o hQ b ρ hρ ε'⟯ 1 := by
  have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ ε) (s.isConnectionForm_connectionForm hs _ A'
      (cov.isConnectionForm_orthonormalFrameConnectionForm hcov) hA') ⊤
  rw [halfSpinorDiracSection]
  exact CovariantDerivative.smoothDiracOperator_mem_differentialOperators_one _ _

/-- **Changing the determinant connection by an imaginary one-form**, on sections:
`D_(A + i θ) ψ = D_A ψ + (i / 2) c(θ♯) ψ`. -/
theorem halfSpinorDiracSection_add_mpullback_proj_mapCoeff_apply (hε : ε' = -ε)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A') (θ : SmoothForm IB B ℝ 1)
    (hA'' : IsConnectionForm
      (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra θ)))
    (ψ : Cₛ^∞⟮IB; S[ε], s.halfSpinorBundle o hQ b ρ hρ ε⟯) (x : B) :
    s.halfSpinorDiracSection o hQ b ρ hρ hs cov hε hcov hA'' ψ x =
      s.halfSpinorDiracSection o hQ b ρ hρ hs cov hε hcov hA' ψ x +
        s.halfCliffordOneFormSection o hQ b ρ hρ hs hε x (θ.val x) (ψ x) := by
  have h : SmoothForm.degreeOneEquiv θ x = (ContinuousAlternatingMap.ofSubsingleton ℝ
      (TangentSpace IB x) ℝ (0 : Fin 1)).symm (θ.val x) :=
    ContinuousLinearMap.ext fun w ↦ (SmoothForm.degreeOneEquiv_apply_apply θ x w).trans
      (ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply ..).symm
  rw [halfSpinorDiracSection_apply, halfSpinorDiracSection_apply,
    halfSpinorDiracOperator_add_mpullback_proj_mapCoeff, halfCliffordOneFormSection_apply, h]

/-- **Changing the determinant connection by an imaginary one-form**, as an identity of smooth
sections: `D_(A + i θ) ψ = D_A ψ + (i / 2) c(θ♯) ψ`. -/
theorem halfSpinorDiracSection_add_mpullback_proj_mapCoeff (hε : ε' = -ε)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A') (θ : SmoothForm IB B ℝ 1)
    (hA'' : IsConnectionForm
      (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra θ)))
    (ψ : Cₛ^∞⟮IB; S[ε], s.halfSpinorBundle o hQ b ρ hρ ε⟯) :
    s.halfSpinorDiracSection o hQ b ρ hρ hs cov hε hcov hA'' ψ =
      s.halfSpinorDiracSection o hQ b ρ hρ hs cov hε hcov hA' ψ +
        ⟨fun x ↦ s.halfCliffordOneFormSection o hQ b ρ hρ hs hε x
            (SmoothBundleForm.toContMDiffSection θ x) (ψ x),
          ((s.halfCliffordOneFormSection o hQ b ρ hρ hs hε).contMDiff.clm_bundle_apply
            (SmoothBundleForm.toContMDiffSection θ).contMDiff).clm_bundle_apply ψ.contMDiff⟩ := by
  refine ContMDiffSection.ext fun x ↦ ?_
  have h := congrArg (fun α ↦ s.halfCliffordOneFormSection o hQ b ρ hρ hs hε x α (ψ x))
    (SmoothBundleForm.toContMDiffSection_apply θ x)
  exact (s.halfSpinorDiracSection_add_mpullback_proj_mapCoeff_apply hs cov hε hcov hA' θ hA''
    ψ x).trans (congrArg _ h.symm)

/-- **Changing the connections changes the Dirac operator by an operator of order zero**: for two
smooth metric connections on `TB` and two connections on the determinant circle bundle, the
difference of the Dirac operators commutes with multiplication by smooth functions. -/
theorem halfSpinorDiracSection_sub_mem_differentialOperators_zero (hε : ε' = -ε)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A')
    (cov' : CovariantDerivative IB EB (fun x : B ↦ TangentSpace IB x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov' ∞]
    (hcov' : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov')
    {A'' : SmoothForm (IB.prod (𝓡 1))
      (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA'' : IsConnectionForm A'') :
    s.halfSpinorDiracSection o hQ b ρ hρ hs cov' hε hcov' hA'' -
        s.halfSpinorDiracSection o hQ b ρ hρ hs cov hε hcov hA' ∈
      differentialOperators ℝ C^∞⟮IB, B; ℝ⟯ Cₛ^∞⟮IB; S[ε], s.halfSpinorBundle o hQ b ρ hρ ε⟯
        Cₛ^∞⟮IB; S[ε'], s.halfSpinorBundle o hQ b ρ hρ ε'⟯ 0 := by
  have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ ε) (s.isConnectionForm_connectionForm hs _ A'
      (cov.isConnectionForm_orthonormalFrameConnectionForm hcov) hA') ⊤
  have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ ε) (s.isConnectionForm_connectionForm hs _ A''
      (cov'.isConnectionForm_orthonormalFrameConnectionForm hcov') hA'') ⊤
  rw [halfSpinorDiracSection, halfSpinorDiracSection]
  exact CovariantDerivative.smoothDiracOperator_sub_mem_differentialOperators_zero _ _ _

/-! ### The principal symbol and ellipticity -/

/-- **The principal symbol of the chiral Dirac operator** at a covector `ξ` is Clifford
multiplication by its metric dual vector: `σ(D_A)(ξ) = c(ξ♯) : W^ε_x → W^{ε'}_x`. -/
@[simp]
theorem sectionPrincipalSymbol_halfSpinorDiracSection (hε : ε' = -ε)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A') {x : B} (hx : IB.IsInteriorPoint x)
    (ξ : TangentSpace IB x →L[ℝ] ℝ) :
    sectionPrincipalSymbol IB hx ⟨s.halfSpinorDiracSection o hQ b ρ hρ hs cov hε hcov hA',
        s.halfSpinorDiracSection_mem_differentialOperators_one hs cov hε hcov hA'⟩ ξ =
      (s.cliffordMulL o hQ b ρ hρ hε x (Riemannian.Tensor.rieszDual (I := IB) x ξ) :
        s.halfSpinorBundle o hQ b ρ hρ ε x →ₗ[ℝ] s.halfSpinorBundle o hQ b ρ hρ ε' x) := by
  have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ ε) (s.isConnectionForm_connectionForm hs _ A'
      (cov.isConnectionForm_orthonormalFrameConnectionForm hcov) hA') ⊤
  -- `halfSpinorDiracSection` is by definition the Dirac operator of the `Spinᶜ` connection and
  -- of Clifford multiplication, whose principal symbol is computed in general.
  exact CovariantDerivative.sectionPrincipalSymbol_smoothDiracOperator _ _ hx ξ

/-- **The chiral Dirac operator is elliptic.** Its principal symbol at a nonzero covector `ξ` is
`c(ξ♯) : W^ε_x → W^{ε'}_x`, which is invertible with inverse `-c(ξ♯) / ‖ξ‖²` by the Clifford
relation `c(v) c(v) = -‖v‖²`. -/
theorem isSectionElliptic_halfSpinorDiracSection (hε : ε' = -ε)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A') :
    IsSectionElliptic ⟨s.halfSpinorDiracSection o hQ b ρ hρ hs cov hε hcov hA',
      s.halfSpinorDiracSection_mem_differentialOperators_one hs cov hε hcov hA'⟩ := by
  refine isSectionElliptic_iff.2 fun x ↦ isSectionEllipticAt_iff.2 fun hx ξ hξ ↦ ?_
  rw [sectionPrincipalSymbol_halfSpinorDiracSection]
  set v := Riemannian.Tensor.rieszDual (I := IB) x ξ
  have hv : ‖v‖ ≠ 0 := fun h ↦
    hξ ((LinearIsometryEquiv.map_eq_zero_iff _).1 (norm_eq_zero.1 h))
  have hε' : ε = -ε' := neg_eq_iff_eq_neg.mp hε.symm
  refine ⟨(injective_iff_map_eq_zero _).2 fun ψ hψ ↦ ?_, fun φ ↦
    ⟨((-(‖v‖ ^ 2)⁻¹ : ℝ) : ℂ) • s.cliffordMul o hQ b ρ hρ hε' x v φ, ?_⟩⟩
  · -- `‖c(v) ψ‖ = ‖v‖ ‖ψ‖`.
    have h := congrArg norm hψ
    rw [ContinuousLinearMap.coe_coe, cliffordMulL_apply_apply, norm_cliffordMul, norm_zero,
      mul_eq_zero] at h
    exact norm_eq_zero.1 (h.resolve_left hv)
  · -- `c(v) (-c(v) φ / ‖v‖²) = φ`.
    rw [ContinuousLinearMap.coe_coe, cliffordMulL_apply_apply, _root_.map_smul,
      cliffordMul_cliffordMul, smul_smul, ← Complex.ofReal_mul, neg_mul_neg,
      inv_mul_cancel₀ (pow_ne_zero 2 hv), Complex.ofReal_one, one_smul]

end TauCeti.SpinCStructure
