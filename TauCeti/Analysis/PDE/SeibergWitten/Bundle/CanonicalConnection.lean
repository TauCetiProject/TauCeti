/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothCanonicalSpinor
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.UnitSection
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric
import TauCeti.Analysis.InnerProductSpace.Complex.Basic

/-!
# Taubes's canonical connection of the canonical spinor

Let `s` be a `Spinᶜ` structure of rank four over a manifold `X` whose principal `Spinᶜ(4)`-bundle
`P` is smooth, with half-spinor bundles `W^ε = P ×_{Spinᶜ(4)} S^ε`
(`TauCeti.SpinCStructure.halfSpinorBundle`), and let `A` be a connection form on `P`. On an almost
Hermitian four-manifold, Taubes's canonical connection `A₀` is the connection for which the
covariant derivative of the canonical spinor `u₀`
(`TauCeti.OrthonormalFrameBundle.canonicalSpinor`), the unit section spanning the trivial summand
of `W⁺ = ℂ ⊕ K⁻¹`, is Hermitian orthogonal to `u₀`:

`⟪∇^{A₀}_v u₀, u₀⟫ = 0` for every tangent vector `v`.

This file constructs `A₀` as a connection form on the principal bundle of the canonical `Spinᶜ`
structure, induced by any reference connection form `A` and translated by a central one-form, and
proves that this property characterizes it among the central translates of `A`
(`TauCeti.OrthonormalFrameBundle.`
`exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection_canonicalSpinor`).

**Central translations.** Translating `A` by the central lift `ã` of a real one-form `a`
(`CliffordAlgebra.spinCGroup.realDetLiftForm`) translates the connection on the half-spinors by
`i a / 2`, because the central circle acts on them with weight one
(`TauCeti.SpinCStructure.covariantDerivative_add_mpullback_proj_realDetLiftForm_apply`).

**The phase form.** For multiplication `J` by `i` and the real inner product `Re ⟪·, ·⟫`, the
phase form `θ(v) = ⟪i u, ∇_v u⟫` of a section `u` (`CovariantDerivative.phaseForm`) is the
imaginary part `Im ⟪u, ∇_v u⟫` of the Hermitian pairing
(`TauCeti.SpinCStructure.phaseForm_apply_eq_im_inner`), and a central translation by `a` adds
`‖u‖² a / 2` to it
(`TauCeti.SpinCStructure.phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_apply`).
The real part `Re ⟪u, ∇_v u⟫` is half the derivative of `‖u‖²`, since connections induced by
connection forms preserve the fibre metric, so it vanishes for a unit section. Hence, for a
connection form and a section of unit length near `x`, `⟪∇_v u, u⟫ = 0` at `x` as soon as the
phase form vanishes there (`TauCeti.SpinCStructure.inner_covariantDerivative_apply_self_eq_zero`).

**The canonical connection.** For a smooth section `u`, the phase form of `u` for `A` is a smooth
one-form `θ`, and `A₀ = A + π^* (-2 θ)~` is a connection form inducing on `W^ε` the connection
`∇^A - θ ⊗ J` adapted to `u` (`CovariantDerivative.unitSectionConnection`)
(`TauCeti.SpinCStructure.exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection`).
For a unit section, a central translate `A + π^* ã` makes `∇u` Hermitian orthogonal to `u`
everywhere exactly when `a = -2 θ`
(`TauCeti.SpinCStructure.inner_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff`).
The canonical spinor of a unit model spinor on Taubes's canonical line is a smooth unit section
(`TauCeti.OrthonormalFrameBundle.contMDiff_canonicalSpinor`,
`TauCeti.OrthonormalFrameBundle.norm_canonicalSpinor`), which gives `A₀`.

The same translation statements for the spinor bundles `Orientation.spinorBundle` of a principal
`Spinᶜ(4)`-bundle are in `TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.UnitSection`.
Those bundles are built on the half-spinor model `Orientation.SpinCHalfSpinor`. The half-spinor
bundles of a `Spinᶜ` structure, on which the canonical spinor, Clifford multiplication
(`TauCeti.SpinCStructure.cliffordMul`) and the Clifford compatible `Spinᶜ` connection
(`TauCeti.SpinCStructure.covariantDerivative_cliffordMul_connectionForm`) are defined, are built
on the separately defined model `Orientation.HalfSpinModel`, so the statements are proved here for
them.

Taubes's identity `D_{A₀} u₀ = 0` where the Kähler form is closed is proved pointwise for the
connection adapted to `u₀` in
`TauCeti.SeibergWitten.diracOperator_unitSectionConnection_self_eq_zero`.
Its instantiation on the spinor bundle `W⁺ ⊕ W⁻`, for `A` the `Spinᶜ` connection form of the
Levi-Civita connection (`TauCeti.SpinCStructure.connectionForm`), is not made here.

## Main results

* `TauCeti.SpinCStructure.covariantDerivative_add_mpullback_proj_realDetLiftForm_apply`:
  `∇^(A + π^* ã) = ∇^A + i a / 2` on the half-spinors.
* `TauCeti.SpinCStructure.phaseForm_apply_eq_im_inner`: the phase form is `Im ⟪u, ∇u⟫`.
* `TauCeti.SpinCStructure.inner_covariantDerivative_apply_self_eq_zero`: a unit section with
  vanishing phase form has `⟪∇u, u⟫ = 0`.
* `TauCeti.SpinCStructure.exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection`:
  the canonical connection form of a smooth section exists.
* `TauCeti.SpinCStructure.inner_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff`:
  it is the only central translate of `A` with `⟪∇u, u⟫ = 0`.
* `TauCeti.OrthonormalFrameBundle.`
  `exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection_canonicalSpinor`:
  Taubes's canonical connection `A₀` of the canonical spinor.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c) (the canonical connection `A₀`).
* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

noncomputable section

open Bundle Manifold TauCeti TauCeti.CliffordAlgebra CliffordAlgebra CovariantDerivative Module
open scoped Manifold ContDiff InnerProductSpace Topology

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

/-- The real inner product `Re ⟪·, ·⟫` of the model half-spinors. It is declared on the model only,
so that the half-spinor fibres inherit it through `TauCeti.AssociatedBundle.instInnerProductSpace`
together with their own real module structure. -/
local instance instInnerProductSpaceRealHalfSpinModel {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
    {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
    {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ} :
    InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ ε) :=
  InnerProductSpace.complexToReal

namespace TauCeti.SpinCStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HB X] [IsManifold IB ∞ X]
  {F : Type*} {E : X → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  (s : SpinCStructure F E 4) [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (A : SmoothForm (IB.prod IC) (ManifoldTotalSpace SpinC s.P)
    (realSpinLieModel 4 × EuclideanSpace ℝ (Fin 1)) 1)

/-- **The `Spinᶜ` connection on the half-spinors changes by `i a / 2`.** Translating a connection
form `A` on the principal bundle of a `Spinᶜ` structure by the central lift of a real one-form `a`,
which changes the connection on the determinant line by `i a`, translates the covariant derivative
induced on the half-spinor bundle `W^ε` by half of it:
`∇^(A + π^* ã)_v ψ = ∇^A_v ψ + (i a(v) / 2) ψ(x)`. -/
theorem covariantDerivative_add_mpullback_proj_realDetLiftForm_apply
    (a : SmoothForm IB X ℝ 1) (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y) {x : X}
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj SpinC s.P) (ManifoldTotalSpace.contMDiff_proj ∞ _ s.P IB _)
        (spinCGroup.realDetLiftForm 4 hpos a)) ψ x v =
      AssociatedBundle.covariantDerivative A ψ x v + ((a.val x ![v] : ℂ) / 2 * Complex.I) • ψ x :=
  AssociatedBundle.covariantDerivative_add_mpullback_proj_apply A _ ψ v fun w ↦ by
    rw [spinCGroup.fundamentalLinearMap_realDetLiftForm_apply 4 hpos 1
      (fun z w ↦ by rw [Orientation.HalfSpinModel.ofCircle_smul, zpow_one]) a x ![v] w,
      Int.cast_one, one_mul]

section Unit

variable {J : Π x, s.halfSpinorBundle o hQ b ρ hρ ε x →L[ℝ] s.halfSpinorBundle o hQ b ρ hρ ε x}
  (hJ : ∀ x ψ, J x ψ = Complex.I • ψ) (u : Π x, s.halfSpinorBundle o hQ b ρ hρ ε x)

omit [IsManifold IB ∞ X] [ContMDiffFiberBundle ∞ SpinC s.P IB IC] in
include hJ in
/-- **The phase form is the imaginary part of the Hermitian pairing**: for every connection `∇` on
the half-spinors, `⟪i u, ∇_v u⟫ = Im ⟪u, ∇_v u⟫`. -/
theorem phaseForm_apply_eq_im_inner
    (cov : _root_.CovariantDerivative IB (o.HalfSpinModel hQ b ρ hρ ε)
      (s.halfSpinorBundle o hQ b ρ hρ ε)) (x : X) (v : TangentSpace IB x) :
    cov.phaseForm J u x v = (⟪u x, cov u x v⟫_ℂ).im := by
  rw [phaseForm_apply, hJ, im_inner_eq_real_inner_I_smul]

include hJ in
/-- **The phase form under a central translation.** Translating `A` by the central lift of a
one-form `a` adds `‖u‖² a / 2` to the phase form of `u`. -/
theorem phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_apply
    (a : SmoothForm IB X ℝ 1) (x : X) (v : TangentSpace IB x) :
    (AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj SpinC s.P) (ManifoldTotalSpace.contMDiff_proj ∞ _ s.P IB _)
        (spinCGroup.realDetLiftForm 4 hpos a))).phaseForm J u x v =
      (AssociatedBundle.covariantDerivative A).phaseForm J u x v +
        ‖u x‖ ^ 2 * a.val x ![v] / 2 := by
  rw [phaseForm_apply_eq_im_inner s hJ, phaseForm_apply_eq_im_inner s hJ,
    covariantDerivative_add_mpullback_proj_realDetLiftForm_apply, inner_add_right,
    inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.add_im]
  congr 1
  simp [Complex.mul_im, Complex.mul_re, pow_two]
  ring

include hJ in
/-- **A unit spinor with vanishing phase form has covariant derivative orthogonal to `ℂ u`.** For
a connection form `A` and a section `u` of the half-spinors of unit length near `x`,
differentiable at `x`, whose phase form vanishes at `x`, `⟪∇_v u, u⟫ = 0` there: the real part
vanishes because `‖u‖` is constant near `x`, and the imaginary part is the phase form. -/
theorem inner_covariantDerivative_apply_self_eq_zero (hA : PrincipalBundle.IsConnectionForm A)
    {x : X} (hu : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (u y)) x)
    (hu₁ : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1)
    (hθ : (AssociatedBundle.covariantDerivative A).phaseForm J u x = 0) (v : TangentSpace IB x) :
    ⟪AssociatedBundle.covariantDerivative A u x v, u x⟫_ℂ = 0 := by
  -- `⟪u, u⟫` is constant near `x`, so its derivative vanishes there.
  have hconst : (fun y ↦ ⟪u y, u y⟫_ℂ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℂ) :=
    hu₁.mono fun y hy ↦ by
      -- Beta-reduce the two sides before rewriting the inner product.
      simp only
      rw [inner_self_eq_norm_sq_to_K, hy]
      simp
  have hd : mvfderiv IB (fun y ↦ ⟪u y, u y⟫_ℂ) x = 0 := by
    rw [mvfderiv, hconst.mfderiv_eq, mfderiv_const]
    exact ContinuousLinearMap.comp_zero _
  have h := AssociatedBundle.mvfderiv_inner_eq (𝕜 := ℂ) hA hu hu v
  rw [hd, zero_apply, ← inner_conj_symm (u x)] at h
  have him := phaseForm_apply_eq_im_inner s hJ u (AssociatedBundle.covariantDerivative A) x v
  rw [hθ, zero_apply, ← inner_conj_symm, Complex.conj_im] at him
  apply Complex.ext
  · have := congrArg Complex.re h
    simp only [Complex.zero_re, Complex.add_re, Complex.conj_re] at this
    simp only [Complex.zero_re]
    linarith
  · simp only [Complex.zero_im]
    linarith

include hJ in
/-- **The canonical connection of a smooth spinor exists as a connection form.** For a connection
form `A` on the principal bundle of a `Spinᶜ` structure and a smooth section `u` of a half-spinor
bundle, the phase form of `u` is a smooth one-form `θ`, and `A₀ = A + π^* (-2 θ)~` is a connection
form whose connection on the half-spinors is the connection `∇^A - θ ⊗ J` adapted to `u`. -/
theorem exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection
    [FiniteDimensional ℝ EB] (hA : PrincipalBundle.IsConnectionForm A)
    (hu : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) ∞
      (fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) x (u x))) :
    ∃ θ : SmoothForm IB X ℝ 1,
      (∀ x (v : TangentSpace IB x),
        θ.val x ![v] = (AssociatedBundle.covariantDerivative A).phaseForm J u x v) ∧
      PrincipalBundle.IsConnectionForm (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj SpinC s.P) (ManifoldTotalSpace.contMDiff_proj ∞ _ s.P IB IC)
        (spinCGroup.realDetLiftForm 4 hpos ((-2 : ℝ) • θ))) ∧
      AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj SpinC s.P) (ManifoldTotalSpace.contMDiff_proj ∞ _ s.P IB IC)
        (spinCGroup.realDetLiftForm 4 hpos ((-2 : ℝ) • θ))) =
      (AssociatedBundle.covariantDerivative A).unitSectionConnection J u := by
  have : ContMDiffVectorBundle ∞ (o.HalfSpinModel hQ b ρ hρ ε)
      (s.halfSpinorBundle o hQ b ρ hρ ε) IB :=
    AssociatedBundle.contMDiffVectorBundle (𝕜 := ℝ) IC
  have : (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ ε)
      A).ContMDiffCovariantDerivative (⊤ : ℕ∞) :=
    AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative hA ⊤
  -- `J` is the multiplication by `i`, a smooth endomorphism field.
  obtain rfl : J = fun x ↦
      (Complex.smulIEquiv (s.halfSpinorBundle o hQ b ρ hρ ε x) : _ →L[ℝ] _) :=
    funext fun x ↦ ContinuousLinearMap.ext fun ψ ↦ (hJ x ψ).trans (Complex.smulIEquiv_apply ψ).symm
  obtain ⟨θ, hθ⟩ := (AssociatedBundle.covariantDerivative A).exists_smoothForm_eq_phaseForm _ u
    contMDiff_smulIEquiv_bundle hu
  refine ⟨θ, hθ, hA.add_mpullback_proj_realDetLiftForm _, ?_⟩
  -- Both connections are the twist `∇^A - θ ⊗ J`.
  rw [unitSectionConnection_eq_addOneForm_smulRightOneForm _ _ u θ hθ]
  ext σ x v
  rw [covariantDerivative_add_mpullback_proj_realDetLiftForm_apply,
    addOneForm_smulRightOneForm_apply]
  simp [hJ, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, div_eq_inv_mul]

include hJ in
/-- **Taubes's characterization of the canonical connection.** For a connection form `A`, a
smooth unit section `u` of the half-spinors and a one-form `θ` with the values of the phase form
of `u` for `A`, the translate `A + π^* ã` of `A` by the central lift of a one-form `a` makes `∇u`
Hermitian orthogonal to `u` everywhere exactly when `a = -2 θ`. -/
theorem inner_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff
    (hA : PrincipalBundle.IsConnectionForm A)
    (hu : MDifferentiable IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) x (u x)))
    (hu₁ : ∀ x, ‖u x‖ = 1) (θ : SmoothForm IB X ℝ 1)
    (hθ : ∀ x (v : TangentSpace IB x),
      θ.val x ![v] = (AssociatedBundle.covariantDerivative A).phaseForm J u x v)
    (a : SmoothForm IB X ℝ 1) :
    (∀ x (v : TangentSpace IB x), ⟪AssociatedBundle.covariantDerivative (A +
        SmoothForm.mpullback (ManifoldTotalSpace.proj SpinC s.P)
          (ManifoldTotalSpace.contMDiff_proj ∞ _ s.P IB IC)
          (spinCGroup.realDetLiftForm 4 hpos a)) u x v, u x⟫_ℂ = 0) ↔
      a = (-2 : ℝ) • θ := by
  set A' := A + SmoothForm.mpullback (ManifoldTotalSpace.proj SpinC s.P)
    (ManifoldTotalSpace.contMDiff_proj ∞ _ s.P IB IC) (spinCGroup.realDetLiftForm 4 hpos a)
  -- The phase form of `u` for the translate is `θ + a / 2`.
  have hphase (x : X) (v : TangentSpace IB x) :
      (AssociatedBundle.covariantDerivative A').phaseForm J u x v =
        θ.val x ![v] + a.val x ![v] / 2 := by
    rw [phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_apply s A hJ, hu₁, hθ]
    ring
  constructor
  · intro h
    refine SmoothBundleForm.ext_eval₁ fun x v ↦ ?_
    have him := phaseForm_apply_eq_im_inner s hJ u (AssociatedBundle.covariantDerivative A') x v
    rw [hphase, ← inner_conj_symm, h x v, map_zero, Complex.zero_im] at him
    simp only [SetLike.val_smul, Pi.smul_apply, smul_apply, smul_eq_mul]
    linarith
  · rintro rfl x v
    refine inner_covariantDerivative_apply_self_eq_zero s _ hJ u
      (hA.add_mpullback_proj_realDetLiftForm _) (hu x) (.of_forall hu₁) ?_ v
    ext w
    rw [hphase]
    simp only [SetLike.val_smul, Pi.smul_apply, smul_apply, smul_eq_mul, zero_apply]
    ring

end Unit

end TauCeti.SpinCStructure

/-! ### The canonical spinor -/

namespace TauCeti.OrthonormalFrameBundle

open TauCeti.SeibergWitten

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {J : ∀ x, E x ≃ₗᵢ[ℝ] E x}
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E))
  (hJ₂ : ∀ x v, J x (J x v) = -v)
  (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (hF : finrank ℝ F = 4) (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
  (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensionalCanonicalConnectionModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

variable {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  {u : o.HalfSpinModel hQ b ρ hρ 1}
  (hu : cliffordProjection o ρ JV.kahlerForm (Orientation.HalfSpinModel.toPositiveHalfSpinors
    o hQ b ρ hρ u) = Orientation.HalfSpinModel.toPositiveHalfSpinors o hQ b ρ hρ u)
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X] [IsManifold IB ∞ X]
  [ContMDiffFiberBundle ∞ SpinC (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P IB IC]
  {A : SmoothForm (IB.prod IC)
    (ManifoldTotalSpace SpinC (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P)
    (realSpinLieModel 4 × EuclideanSpace ℝ (Fin 1)) 1}
  {JW : Π x, (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ]
    (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).halfSpinorBundle o hQ b ρ hρ 1 x}
  (hJW : ∀ x ψ, JW x ψ = Complex.I • ψ)

include hJV hu hJW in
/-- **Taubes's canonical connection.** Let `u₀` be the canonical spinor of the canonical `Spinᶜ`
structure of a rank-four bundle with an orthogonal complex structure, for a unit model spinor on
Taubes's canonical line, and let `A` be a connection form on the principal `Spinᶜ(4)`-bundle of
that structure, assumed smooth (when the unitary frames form a smooth principal bundle,
`TauCeti.PrincipalBundle.Extend.contMDiffFiberBundle` supplies this). Then the
phase form of `u₀` for `A` is a smooth one-form `θ`, and `A₀ = A + π^* (-2 θ)~` is a connection
form whose connection on `W⁺` is the connection adapted to `u₀`, for which `∇u₀` is Hermitian
orthogonal to `u₀`. By
`TauCeti.SpinCStructure.inner_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff`
it is the only central translate of `A` with this property. -/
theorem exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection_canonicalSpinor
    [FiniteDimensional ℝ EB] (hu₁ : ‖u‖ = 1) (hA : PrincipalBundle.IsConnectionForm A) :
    ∃ θ : SmoothForm IB X ℝ 1,
      (∀ x (v : TangentSpace IB x), θ.val x ![v] =
        (AssociatedBundle.covariantDerivative A).phaseForm JW
          (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u) x v) ∧
      PrincipalBundle.IsConnectionForm (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj SpinC (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ _ IB IC)
        (spinCGroup.realDetLiftForm 4 hpos ((-2 : ℝ) • θ))) ∧
      AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj SpinC (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ _ IB IC)
        (spinCGroup.realDetLiftForm 4 hpos ((-2 : ℝ) • θ))) =
        (AssociatedBundle.covariantDerivative A).unitSectionConnection JW
          (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u) ∧
      ∀ x (v : TangentSpace IB x),
        ⟪AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
            (ManifoldTotalSpace.proj SpinC (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P)
            (ManifoldTotalSpace.contMDiff_proj ∞ _ _ IB IC)
            (spinCGroup.realDetLiftForm 4 hpos ((-2 : ℝ) • θ)))
            (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u) x v,
          canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x⟫_ℂ = 0 := by
  have hsmooth := contMDiff_canonicalSpinor (IB := IB) (n := ∞) hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ
    hJV hu
  obtain ⟨θ, hθ, hA₀, hcov⟩ :=
    SpinCStructure.exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection _ A hJW _
      hA hsmooth
  refine ⟨θ, hθ, hA₀, hcov, ?_⟩
  exact (SpinCStructure.inner_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff
    _ A hJW _ hA (hsmooth.mdifferentiable (by simp))
    (fun x ↦ (norm_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ x).trans hu₁) θ hθ _).2 rfl

end TauCeti.OrthonormalFrameBundle
