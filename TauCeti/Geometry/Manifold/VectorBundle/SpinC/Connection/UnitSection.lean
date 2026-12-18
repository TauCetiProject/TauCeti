/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.UnitSection
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.LinearMap

/-!
# The `Spinᶜ` connection adapted to a unit spinor

Let `P` be a smooth principal `Spinᶜ(4)`-bundle over `B`, with spinor bundle
`W^ε = P ×_{Spinᶜ(4)} W^ε` (`Orientation.spinorBundle`) and determinant line
`L = P ×_{Spinᶜ(4)} ℂ` (`CliffordAlgebra.spinCGroup.detLineBundle`), and let `A` be a connection
form on `P`. Translating `A` by the central lift `ã` of a real one-form `a`
(`CliffordAlgebra.spinCGroup.realDetLiftForm`) changes the connection on `L` by `i a` and the
`Spinᶜ` connection on spinors by `i a / 2`
(`CliffordAlgebra.spinCGroup.covariantDerivative_add_mpullback_proj_realDetLiftForm_apply`,
`Orientation.covariantDerivative_add_mpullback_proj_realDetLiftForm_apply`). In the language of
twists by scalar one-forms (`CovariantDerivative.smulRightOneForm`), with `J` the multiplication
by `i`, this reads

`∇^(A + π^* ã) = ∇^A + (a / 2) ⊗ J` on `W^ε`,  `∇^(A + π^* ã) = ∇^A + a ⊗ J` on `L`

(`Orientation.covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_addOneForm`,
`CliffordAlgebra.spinCGroup.covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_addOneForm`),
so the results on twisted connections and on the connection adapted to a unit section
(`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.UnitSection`) apply to `Spinᶜ`
connections. On `L` this gives the curvature `F_(A + π^* ã) = F_A + i da`
(`CliffordAlgebra.spinCGroup.`
`curvatureOperator_covariantDerivative_add_mpullback_proj_realDetLiftForm`).

**The canonical connection of a unit spinor.** Let `u` be a section of unit spinors, and let
`θ(v) = ⟪i u, ∇^A_v u⟫` be its phase form for `∇^A` (`CovariantDerivative.phaseForm`), for the
real inner product `Re ⟪·, ·⟫` of the Hermitian metric of `W^ε`, which exists when `Spinᶜ(4)` acts
isometrically on the model. Then:

* the phase form of `u` for `∇^(A + π^* ã)` is `θ + ‖u‖² a / 2`
  (`Orientation.phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_apply`), so it
  vanishes at a point where `‖u‖ = 1` exactly when `a = -2 θ` there
  (`Orientation.phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff`);
* for a smooth one-form `θ` with the values of the phase form, the connection form
  `A₀ = A + π^* (-2 θ)~` induces on `W^ε` the connection `∇^A - θ ⊗ J` adapted to `u`
  (`CovariantDerivative.unitSectionConnection`), for which `∇u` is orthogonal to the complex
  line `ℂ u`
  (`Orientation.covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_unitSectionConnection`);
  on `L` it induces `∇^A - 2 i θ`, of curvature `F_A - 2 i dθ`;
* `A₀` does not depend on the reference connection: starting from `A + π^* ã` instead of `A`
  gives the same connection form when `‖u‖ = 1`
  (`Orientation.add_mpullback_proj_realDetLiftForm_add_mpullback_proj_realDetLiftForm_eq`);
* for a connection form `A` and a smooth unit section `u` the phase form is a smooth one-form, so
  `A₀` exists and is a connection form on `P`
  (`Orientation.exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection`). Its
  smoothness uses that multiplication by `i` is a smooth endomorphism field of `W^ε`
  (`TauCeti.AssociatedBundle.contMDiff_of_apply_eq_smul`).

On a symplectic four-manifold with its canonical `Spinᶜ` structure, Taubes takes for `u` the
canonical spinor `u₀`, spanning the trivial summand of `W⁺ = ℂ ⊕ K⁻¹`; then `A₀` is his canonical
connection, the connection on the determinant line `L = K⁻¹` characterized by
`∇_(A₀) u₀ ⊥ ℂ u₀`, and the results above construct it as a global connection form on `P`. The
pointwise identity `D_(A₀) u₀ = 0` of its Dirac operator where the symplectic form is closed is
`TauCeti.SeibergWitten.diracOperator_unitSectionConnection_self_eq_zero`, stated for the connection
adapted to `u₀`. The canonical spinor `TauCeti.OrthonormalFrameBundle.canonicalSpinor` is a section
of the half-spinor bundle `TauCeti.SpinCStructure.halfSpinorBundle`, built on another model of the
half-spinors; its comparison with `Orientation.spinorBundle` is not made here.

The real inner product of the spinor fibres is the real part of their Hermitian inner product. It
is introduced on the model by `Orientation.instInnerProductSpaceRealSpinCHalfSpinor`, a local
instance because `InnerProductSpace.complexToReal` is not a global one, so that the fibres carry it
through `TauCeti.AssociatedBundle.instInnerProductSpace` with their own real module structure. A
file using the statements below makes it a local instance with `attribute [local instance]`.

## Main results

* `Orientation.covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_addOneForm`: translating
  a connection form by `ã` twists the `Spinᶜ` connection by `(a / 2) ⊗ J`.
* `Orientation.phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff`: the
  translate by `ã` is adapted to a unit spinor exactly when `a = -2 θ`.
* `Orientation.covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_unitSectionConnection`:
  the connection form `A + π^* (-2 θ)~` induces the connection adapted to `u`.
* `Orientation.exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection`: the
  canonical connection of a smooth unit spinor exists as a connection form.
* `CliffordAlgebra.spinCGroup.`
  `curvatureOperator_covariantDerivative_add_mpullback_proj_realDetLiftForm`: the curvature of the
  determinant line changes by `i da`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c) (the canonical connection `A₀`).
* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

noncomputable section

open Bundle Manifold TauCeti TauCeti.CliffordAlgebra CliffordAlgebra CovariantDerivative
open scoped Manifold ContDiff

local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos
local notation "I" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

/-! ### The determinant line -/

namespace CliffordAlgebra.spinCGroup

variable {n : ℕ} {hQ : realCliffordForm n 0 ≠ 0}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle (spinCGroup (realCliffordForm n 0) hQ) P]
  [∀ x, MulAction (spinCGroup (realCliffordForm n 0) hQ)ᵐᵒᵖ (P x)]
  [PrincipalBundle (spinCGroup (realCliffordForm n 0) hQ) P]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hQ) P IB
    (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]

/-- **The connection on the determinant line is twisted by `a ⊗ J`.** Translating a connection
form `A` on a principal `Spinᶜ(n)`-bundle by the central lift of a real one-form `a` twists the
connection induced on the determinant line `L` by the scalar one-form `a`, acting through the
multiplication `J` by `i`: `∇^(A + π^* ã) = ∇^A + a ⊗ J`. -/
theorem covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_addOneForm
    (A : SmoothForm (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1)
    (a : SmoothForm IB B ℝ 1)
    {J : Π x, detLineBundle n hQ P x →L[ℝ] detLineBundle n hQ P x}
    (hJ : ∀ x l, J x l = Complex.I • l) :
    AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _) (realDetLiftForm n hQ a)) =
      (AssociatedBundle.covariantDerivative A).addOneForm (smulRightOneForm a J) := by
  ext σ x v
  rw [covariantDerivative_add_mpullback_proj_realDetLiftForm_apply,
    addOneForm_smulRightOneForm_apply, hJ, mul_smul,
    ← algebraMap_smul ℂ (a.val x ![v]), Complex.coe_algebraMap]

/-- **The curvature of the determinant line changes by `i da`.** Translating a connection form `A`
on a principal `Spinᶜ(n)`-bundle by the central lift of a real one-form `a` adds `i da` to the
curvature of the connection induced on the determinant line:

`R^(A + π^* ã)(X, Y) λ = R^A(X, Y) λ + da(X, Y) i λ`

at `x`, for a section `λ` differentiable at `x`. The other hypotheses are the differentiability at
`x` of the vector fields and of the sections `∇^A_X λ`, `∇^A_Y λ`. -/
theorem curvatureOperator_covariantDerivative_add_mpullback_proj_realDetLiftForm
    (A : SmoothForm (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1)
    (a : SmoothForm IB B ℝ 1) {X Y : Π x : B, TangentSpace IB x}
    {σ : Π x : B, detLineBundle n hQ P x} {x : B}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, DetFiber n hQ))
      (fun y ↦ TotalSpace.mk' (DetFiber n hQ) y (σ y)) x)
    (hXσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, DetFiber n hQ)) (fun y ↦ TotalSpace.mk'
      (DetFiber n hQ) y (AssociatedBundle.covariantDerivative A σ y (X y))) x)
    (hYσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, DetFiber n hQ)) (fun y ↦ TotalSpace.mk'
      (DetFiber n hQ) y (AssociatedBundle.covariantDerivative A σ y (Y y))) x) :
    curvatureOperator (AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _) (realDetLiftForm n hQ a))) X Y σ x =
      curvatureOperator (AssociatedBundle.covariantDerivative A) X Y σ x +
        mextDeriv a.val x ![X x, Y x] • (Complex.I • σ x) := by
  set J : Π x, detLineBundle n hQ P x →L[ℝ] detLineBundle n hQ P x :=
    fun x ↦ (Complex.I • ContinuousLinearMap.id ℂ (detLineBundle n hQ P x)).restrictScalars ℝ
  have hJ (x : B) (l : detLineBundle n hQ P x) : J x l = Complex.I • l := by simp [J]
  -- Multiplication by `i` is smooth, and parallel for the induced connection.
  have hJσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, DetFiber n hQ))
      (fun y ↦ TotalSpace.mk' (DetFiber n hQ) y (J y (σ y))) x :=
    ((AssociatedBundle.contMDiff_of_apply_eq_smul (n := ∞) Complex.I hJ).mdifferentiableAt
      (by simp)).clm_bundle_apply hσ
  have hJpar (v : TangentSpace IB x) :
      AssociatedBundle.covariantDerivative A (fun y ↦ J y (σ y)) x v =
        J x (AssociatedBundle.covariantDerivative A σ x v) := by
    simp only [hJ]
    exact AssociatedBundle.covariantDerivative_const_smul A hσ Complex.I v
  rw [covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_addOneForm A a hJ,
    curvatureOperator_addOneForm_smulRightOneForm _ a J hX hY hXσ hYσ hJσ hJpar, hJ]

end CliffordAlgebra.spinCGroup

/-! ### The spinor bundles -/

namespace Orientation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V} {ε : ℂ}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace SpinC P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle SpinC P] [∀ x, MulAction SpinCᵐᵒᵖ (P x)] [PrincipalBundle SpinC P]
  [ContMDiffFiberBundle ∞ SpinC P IB I]

section Twist

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}

/-- **The `Spinᶜ` connection on spinors is twisted by `(a / 2) ⊗ J`.** Translating a connection
form `A` on a principal `Spinᶜ(4)`-bundle by the central lift of a real one-form `a` twists the
`Spinᶜ` connection on the spinor bundle `W^ε` by the scalar one-form `a / 2`, acting through the
multiplication `J` by `i`: `∇^(A + π^* ã) = ∇^A + (a / 2) ⊗ J`. -/
theorem covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_addOneForm
    (A : SmoothForm (IB.prod I) (ManifoldTotalSpace SpinC P)
      (realSpinLieModel 4 × EuclideanSpace ℝ (Fin 1)) 1)
    (a : SmoothForm IB B ℝ 1)
    {J : Π x, o.spinorBundle hQ b ρ ε P x →L[ℝ] o.spinorBundle hQ b ρ ε P x}
    (hJ : ∀ x ψ, J x ψ = Complex.I • ψ) :
    AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj SpinC P) (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm 4 hpos a)) =
      (AssociatedBundle.covariantDerivative A).addOneForm
        (smulRightOneForm ((2⁻¹ : ℝ) • a) J) := by
  ext σ x v
  rw [covariantDerivative_add_mpullback_proj_realDetLiftForm_apply,
    addOneForm_smulRightOneForm_apply, hJ, ← algebraMap_smul ℂ ((2⁻¹ • a).val x ![v]),
    Complex.coe_algebraMap, ← mul_smul]
  congr 2
  simp [div_eq_inv_mul]

end Twist

section Unit

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}

/-- The real inner product `Re ⟪·, ·⟫` of the half-spinor model. It is declared on the model only,
so that the spinor fibres inherit it through `TauCeti.AssociatedBundle.instInnerProductSpace`
together with their own real module structure. -/
local instance instInnerProductSpaceRealSpinCHalfSpinor :
    InnerProductSpace ℝ (SpinCHalfSpinor o hQ b ρ ε) :=
  InnerProductSpace.complexToReal

variable [IsIsometricSMul SpinC (SpinCHalfSpinor o hQ b ρ ε)]
  (A : SmoothForm (IB.prod I) (ManifoldTotalSpace SpinC P)
      (realSpinLieModel 4 × EuclideanSpace ℝ (Fin 1)) 1)
  {J : Π x, o.spinorBundle hQ b ρ ε P x →L[ℝ] o.spinorBundle hQ b ρ ε P x}
  (hJ : ∀ x ψ, J x ψ = Complex.I • ψ) (u : Π x, o.spinorBundle hQ b ρ ε P x)

include hJ in
/-- **The phase form of a spinor for a translated connection.** Translating a connection form `A`
by the central lift of a real one-form `a` adds `‖u‖² a / 2` to the phase form `⟪i u, ∇u⟫` of a
spinor `u`. -/
theorem phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_apply
    (a : SmoothForm IB B ℝ 1) (x : B) (v : TangentSpace IB x) :
    (AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj SpinC P) (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm 4 hpos a))).phaseForm J u x v =
      (AssociatedBundle.covariantDerivative A).phaseForm J u x v +
        ‖u x‖ ^ 2 * a.val x ![v] / 2 := by
  rw [covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_addOneForm A a hJ,
    phaseForm_addOneForm_smulRightOneForm, hJ, norm_smul, Complex.norm_I, one_mul]
  simp only [SetLike.val_smul, Pi.smul_apply, smul_apply, smul_eq_mul]
  ring

include hJ in
/-- **Which translate is adapted to a unit spinor.** At a point where `‖u‖ = 1`, the translate of
`A` by the central lift of `a` makes `∇u` orthogonal to `i u`, its phase form vanishing, exactly
when `a = -2 θ` there, for the phase form `θ` of `u` for `A`. -/
theorem phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff
    (a : SmoothForm IB B ℝ 1) {x : B} (hu : ‖u x‖ = 1) :
    (AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj SpinC P) (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm 4 hpos a))).phaseForm J u x = 0 ↔
      ∀ v : TangentSpace IB x,
        a.val x ![v] = -2 * (AssociatedBundle.covariantDerivative A).phaseForm J u x v := by
  rw [ContinuousLinearMap.ext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_apply A hJ u, hu,
    zero_apply]
  constructor <;> intro h <;> linarith

include hJ in
/-- **The canonical connection of a unit spinor.** Let `θ` be a smooth one-form with the values of
the phase form `⟪i u, ∇^A u⟫` of a spinor `u`. Then the connection form `A₀ = A + π^* (-2 θ)~`
induces on the spinor bundle the connection `∇^A - θ ⊗ J` adapted to `u`
(`CovariantDerivative.unitSectionConnection`). For Taubes's canonical spinor `u₀`, `A₀` is his
canonical connection. -/
theorem covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_unitSectionConnection
    (θ : SmoothForm IB B ℝ 1)
    (hθ : ∀ x (v : TangentSpace IB x),
      θ.val x ![v] = (AssociatedBundle.covariantDerivative A).phaseForm J u x v) :
    AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj SpinC P) (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm 4 hpos ((-2 : ℝ) • θ))) =
      (AssociatedBundle.covariantDerivative A).unitSectionConnection J u := by
  rw [covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_addOneForm A _ hJ,
    unitSectionConnection_eq_addOneForm_smulRightOneForm _ J u θ hθ, smul_smul]
  norm_num

include hJ in
/-- **The canonical connection does not depend on the reference connection.** For a section `u` of
unit spinors, let `θ` and `θ'` be smooth one-forms with the values of the phase forms of `u` for
`A` and for its translate `A + π^* ã` by the central lift of a one-form `a`. Then the two canonical
connection forms agree: `(A + π^* ã) + π^* (-2 θ')~ = A + π^* (-2 θ)~`. -/
theorem add_mpullback_proj_realDetLiftForm_add_mpullback_proj_realDetLiftForm_eq
    (hu : ∀ x, ‖u x‖ = 1) (a θ θ' : SmoothForm IB B ℝ 1)
    (hθ : ∀ x (v : TangentSpace IB x),
      θ.val x ![v] = (AssociatedBundle.covariantDerivative A).phaseForm J u x v)
    (hθ' : ∀ x (v : TangentSpace IB x),
      θ'.val x ![v] = (AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj SpinC P) (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm 4 hpos a))).phaseForm J u x v) :
    A + SmoothForm.mpullback (ManifoldTotalSpace.proj SpinC P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _) (spinCGroup.realDetLiftForm 4 hpos a) +
      SmoothForm.mpullback (ManifoldTotalSpace.proj SpinC P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm 4 hpos ((-2 : ℝ) • θ')) =
    A + SmoothForm.mpullback (ManifoldTotalSpace.proj SpinC P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm 4 hpos ((-2 : ℝ) • θ)) := by
  -- The phase form of the translate is `θ + a / 2`.
  have h : θ' = θ + (2⁻¹ : ℝ) • a := SmoothBundleForm.ext_eval₁ fun x v ↦ by
    rw [hθ', phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_apply A hJ u,
      ← hθ, hu x]
    simp only [one_pow, one_mul, Submodule.coe_add, SetLike.val_smul, Pi.add_apply,
      Pi.smul_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [h, smul_add, smul_smul, spinCGroup.realDetLiftForm_add, map_add,
    spinCGroup.realDetLiftForm_smul 4 hpos ((-2 : ℝ) * 2⁻¹), map_smul]
  module

include hJ in
/-- **The canonical connection of a smooth unit spinor exists as a connection form.** For a
connection form `A` on `P` and a smooth section `u` of the spinor bundle, the phase form of `u` is
a smooth one-form `θ`, and `A₀ = A + π^* (-2 θ)~` is a connection form whose `Spinᶜ` connection on
the spinor bundle is the connection adapted to `u`. -/
theorem exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection
    [FiniteDimensional ℝ EB] (hA : PrincipalBundle.IsConnectionForm A)
    (hu : ContMDiff IB (IB.prod 𝓘(ℝ, SpinCHalfSpinor o hQ b ρ ε)) ∞
      (fun x ↦ TotalSpace.mk' (SpinCHalfSpinor o hQ b ρ ε) x (u x))) :
    ∃ θ : SmoothForm IB B ℝ 1,
      (∀ x (v : TangentSpace IB x),
        θ.val x ![v] = (AssociatedBundle.covariantDerivative A).phaseForm J u x v) ∧
      PrincipalBundle.IsConnectionForm (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj SpinC P) (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB I)
        (spinCGroup.realDetLiftForm 4 hpos ((-2 : ℝ) • θ))) ∧
      AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj SpinC P) (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB I)
        (spinCGroup.realDetLiftForm 4 hpos ((-2 : ℝ) • θ))) =
      (AssociatedBundle.covariantDerivative A).unitSectionConnection J u := by
  have : (AssociatedBundle.covariantDerivative (F := SpinCHalfSpinor o hQ b ρ ε)
      A).ContMDiffCovariantDerivative (⊤ : ℕ∞) :=
    AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative hA ⊤
  obtain ⟨θ, hθ⟩ := (AssociatedBundle.covariantDerivative A).exists_smoothForm_eq_phaseForm J u
    (AssociatedBundle.contMDiff_of_apply_eq_smul Complex.I hJ) hu
  exact ⟨θ, hθ, hA.add_mpullback_proj_realDetLiftForm _,
    covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_unitSectionConnection A hJ u θ hθ⟩

end Unit

end Orientation
