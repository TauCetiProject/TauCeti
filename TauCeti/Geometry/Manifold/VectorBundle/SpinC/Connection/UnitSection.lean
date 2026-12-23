/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.UnitSection
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Complexification

/-!
# The `Spinᶜ` connection adapted to a unit spinor

Let `P` be a smooth principal `Spinᶜ(n)`-bundle over `B`, let `F` be a complex representation of
`Spinᶜ(n)` on which the central circle acts with weight one, `[1, z] • w = z • w`, as it does on the
half-spinors, and let `W = P ×_{Spinᶜ(n)} F` be the associated bundle. For example, the spinor
bundles `Orientation.spinorBundle` of a principal `Spinᶜ(4)`-bundle and the half-spinor bundles
`TauCeti.SpinCStructure.halfSpinorBundle` of a `Spinᶜ` structure are of this form, built on the
models `Orientation.SpinCHalfSpinor` and `Orientation.HalfSpinModel`. Let `A` be a connection form
on `P`. Translating `A` by the central lift `ã` of a real one-form `a`
(`CliffordAlgebra.spinCGroup.realDetLiftForm`) changes the connection on the determinant line by
`i a` and the connection on `W` by `i a / 2`
(`CliffordAlgebra.spinCGroup.covariantDerivative_add_mpullback_proj_realDetLiftForm_apply`, and
`TauCeti.AssociatedBundle.covariantDerivative_add_mpullback_proj_realDetLiftForm_apply` for central
weight `k = 1`). In the language of twists by scalar one-forms
(`CovariantDerivative.smulRightOneForm`), with `J` the multiplication by `i`, this reads

`∇^(A + π^* ã) = ∇^A + (a / 2) ⊗ J` on `W`,  `∇^(A + π^* ã) = ∇^A + a ⊗ J` on `L`

(`TauCeti.AssociatedBundle.`
`covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_addOneForm_smulRightOneForm`,
`CliffordAlgebra.spinCGroup.`
`covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_addOneForm_smulRightOneForm`),
so the results on twisted connections and on the connection adapted to a unit section
(`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.UnitSection`) apply to `Spinᶜ`
connections. On `L` this gives the curvature `F_(A + π^* ã) = F_A + i da`
(`CliffordAlgebra.spinCGroup.`
`curvatureOperator_covariantDerivative_add_mpullback_proj_realDetLiftForm`, in
`TauCeti.Geometry.Manifold.VectorBundle.SpinC.Curvature`).

**The canonical connection of a unit spinor.** Let `u` be a section of unit spinors, and let
`θ(v) = ⟪i u, ∇^A_v u⟫` be its phase form for `∇^A` (`CovariantDerivative.phaseForm`), for the
real inner product `Re ⟪·, ·⟫` of the Hermitian metric of `W`, which exists when `Spinᶜ(n)` acts
isometrically on `F`. Then:

* the phase form of `u` for `∇^(A + π^* ã)` is `θ + ‖u‖² a / 2`
  (`TauCeti.AssociatedBundle.`
  `phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_apply`), so it vanishes at a
  point where `‖u‖ = 1` exactly when `a = -2 θ` there (`TauCeti.AssociatedBundle.`
  `phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff`);
* for a smooth one-form `θ` with the values of the phase form, the connection form
  `A₀ = A + π^* (-2 θ)~` induces on `W` the connection `∇^A - θ ⊗ J` adapted to `u`
  (`CovariantDerivative.unitSectionConnection`), for which `∇u` is orthogonal to the complex
  line `ℂ u` (`TauCeti.AssociatedBundle.`
  `covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_unitSectionConnection`);
* `A₀` does not depend on the reference connection: starting from `A + π^* ã` instead of `A`
  gives the same connection form when `‖u‖ = 1` (`TauCeti.AssociatedBundle.`
  `add_mpullback_proj_realDetLiftForm_add_mpullback_proj_realDetLiftForm_eq`);
* for a connection form `A` and a smooth unit section `u` the phase form is a smooth one-form, so
  `A₀` exists and is a connection form on `P` (`TauCeti.AssociatedBundle.`
  `exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection`). Its smoothness uses that
  multiplication by `i` is a smooth endomorphism field of `W`
  (`TauCeti.contMDiff_smulIEquiv_bundle`);
* among the central translates of a connection form `A`, `A₀` is the only one for which `∇u` is
  Hermitian orthogonal to `u` everywhere, `⟪∇_v u, u⟫ = 0`: the real part of `⟪∇_v u, u⟫` vanishes
  because induced connections are metric
  (`TauCeti.AssociatedBundle.isMetricCompatible_covariantDerivative`), and its imaginary part is the
  phase form (`CovariantDerivative.IsMetricCompatible.inner_complex_apply_self_eq_zero`,
  `TauCeti.AssociatedBundle.`
  `inner_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff`).

On a symplectic four-manifold with its canonical `Spinᶜ` structure, Taubes takes for `u` the
canonical spinor `u₀`, spanning the trivial summand of `W⁺ = ℂ ⊕ K⁻¹`; then `A₀` is his canonical
connection, the connection on the determinant line `L = K⁻¹` characterized by
`∇_(A₀) u₀ ⊥ ℂ u₀`, and the results above construct it as a global connection form on `P`
(`TauCeti.OrthonormalFrameBundle.`
`exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection_canonicalSpinor`). The
pointwise identity `D_(A₀) u₀ = 0` of its Dirac operator where the symplectic form is closed is
`TauCeti.SeibergWitten.diracOperator_unitSectionConnection_self_eq_zero`, stated for the connection
adapted to `u₀`; for the chiral Dirac operator of the canonical `Spinᶜ` structure it is
`TauCeti.OrthonormalFrameBundle.`
`halfSpinorDiracOperator_canonicalSpinor_eq_zero_of_phaseForm_eq_zero`.

The real inner product of `F` is a separate instance with the same norm as the Hermitian one, so it
is the real part `Re ⟪·, ·⟫` of the Hermitian inner product (`TauCeti.inner_real_eq_re_inner`);
the compatibility `IsScalarTower ℝ ℂ F` of the real and complex scalar actions is a separate
assumption, used by the translation laws. For a particular model the real inner product is
`InnerProductSpace.complexToReal`, which is not a global instance; a file using the statements below
makes it a local instance on the model, so that the fibres carry it through
`TauCeti.AssociatedBundle.instInnerProductSpace` with their own real module structure.

## Main results

* `TauCeti.AssociatedBundle.`
  `phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff`: the translate
  by `ã` is adapted to a unit spinor exactly when `a = -2 θ`.
* `TauCeti.AssociatedBundle.`
  `covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_unitSectionConnection`:
  the connection form `A + π^* (-2 θ)~` induces the connection adapted to `u`.
* `TauCeti.AssociatedBundle.exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection`:
  the canonical connection of a smooth unit spinor exists as a connection form.
* `TauCeti.AssociatedBundle.`
  `inner_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff`: it is the only
  central translate of `A` with `⟪∇u, u⟫ = 0`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c) (the canonical connection `A₀`).
* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

noncomputable section

open Bundle Manifold TauCeti TauCeti.CliffordAlgebra CliffordAlgebra CovariantDerivative
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti.AssociatedBundle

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
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [InnerProductSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  [DistribMulAction (spinCGroup (realCliffordForm n 0) hQ) F]
  [SMulCommClass (spinCGroup (realCliffordForm n 0) hQ) ℝ F]
  [SMulCommClass (spinCGroup (realCliffordForm n 0) hQ) ℂ F]
  [ContinuousSMul (spinCGroup (realCliffordForm n 0) hQ) F]
  [IsIsometricSMul (spinCGroup (realCliffordForm n 0) hQ) F]
  [ContMDiffSMul (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)) 𝓘(ℝ, F) 1
    (spinCGroup (realCliffordForm n 0) hQ) F]
  (hk : ∀ (z : Circle) (w : F), spinCGroup.ofCircle _ hQ z • w = (z : ℂ) • w)
  (A : SmoothForm (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
    (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)
    (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1)
  {J : Π x, AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) P F x →L[ℝ]
    AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) P F x}
  (hJ : ∀ x ψ, J x ψ = Complex.I • ψ)
  (u : Π x, AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) P F x)

include hk hJ in
/-- **The phase form of a spinor for a translated connection.** Translating a connection form `A`
by the central lift of a real one-form `a` adds `‖u‖² a / 2` to the phase form `⟪i u, ∇u⟫` of a
section `u` of a bundle of central weight one. -/
theorem phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_apply
    (a : SmoothForm IB B ℝ 1) (x : B) (v : TangentSpace IB x) :
    (covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm n hQ a))).phaseForm J u x v =
      (covariantDerivative A).phaseForm J u x v + ‖u x‖ ^ 2 * a.val x ![v] / 2 := by
  rw [covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_addOneForm_smulRightOneForm 1
    (fun z w ↦ by rw [hk, zpow_one]) A a hJ, phaseForm_addOneForm_smulRightOneForm, hJ, norm_smul,
    Complex.norm_I, one_mul]
  simp only [SetLike.val_smul, Pi.smul_apply, smul_apply, smul_eq_mul, Int.cast_one]
  ring

include hk hJ in
/-- **Which translate is adapted to a unit spinor.** At a point where `‖u‖ = 1`, the translate of
`A` by the central lift of `a` makes `∇u` orthogonal to `i u`, its phase form vanishing, exactly
when `a = -2 θ` there, for the phase form `θ` of `u` for `A`. -/
theorem phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff
    (a : SmoothForm IB B ℝ 1) {x : B} (hu : ‖u x‖ = 1) :
    (covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm n hQ a))).phaseForm J u x = 0 ↔
      ∀ v : TangentSpace IB x, a.val x ![v] = -2 * (covariantDerivative A).phaseForm J u x v := by
  rw [ContinuousLinearMap.ext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_apply hk A hJ u, hu,
    zero_apply]
  constructor <;> intro h <;> linarith

include hk hJ in
/-- **The canonical connection of a unit spinor.** Let `θ` be a smooth one-form with the values of
the phase form `⟪i u, ∇^A u⟫` of a section `u` of a bundle of central weight one. Then the
connection form `A₀ = A + π^* (-2 θ)~` induces on the bundle the connection `∇^A - θ ⊗ J` adapted
to `u` (`CovariantDerivative.unitSectionConnection`). For Taubes's canonical spinor `u₀`, `A₀` is
his canonical connection. -/
theorem covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_unitSectionConnection
    (θ : SmoothForm IB B ℝ 1)
    (hθ : ∀ x (v : TangentSpace IB x), θ.val x ![v] = (covariantDerivative A).phaseForm J u x v) :
    covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm n hQ ((-2 : ℝ) • θ))) =
      (covariantDerivative A).unitSectionConnection J u := by
  rw [covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_addOneForm_smulRightOneForm 1
    (fun z w ↦ by rw [hk, zpow_one]) A _ hJ,
    unitSectionConnection_eq_addOneForm_smulRightOneForm _ J u θ hθ, smul_smul]
  norm_num

include hk hJ in
/-- **The canonical connection does not depend on the reference connection.** For a section `u` of
unit spinors, let `θ` and `θ'` be smooth one-forms with the values of the phase forms of `u` for
`A` and for its translate `A + π^* ã` by the central lift of a one-form `a`. Then the two canonical
connection forms agree: `(A + π^* ã) + π^* (-2 θ')~ = A + π^* (-2 θ)~`. -/
theorem add_mpullback_proj_realDetLiftForm_add_mpullback_proj_realDetLiftForm_eq
    (hu : ∀ x, ‖u x‖ = 1) (a θ θ' : SmoothForm IB B ℝ 1)
    (hθ : ∀ x (v : TangentSpace IB x), θ.val x ![v] = (covariantDerivative A).phaseForm J u x v)
    (hθ' : ∀ x (v : TangentSpace IB x),
      θ'.val x ![v] = (covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
        (spinCGroup.realDetLiftForm n hQ a))).phaseForm J u x v) :
    A + SmoothForm.mpullback (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _) (spinCGroup.realDetLiftForm n hQ a) +
      SmoothForm.mpullback (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm n hQ ((-2 : ℝ) • θ')) =
    A + SmoothForm.mpullback (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm n hQ ((-2 : ℝ) • θ)) := by
  -- The phase form of the translate is `θ + a / 2`.
  have h : θ' = θ + (2⁻¹ : ℝ) • a := SmoothBundleForm.ext_eval₁ fun x v ↦ by
    rw [hθ', phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_apply hk A hJ u,
      ← hθ, hu x]
    simp only [one_pow, one_mul, Submodule.coe_add, SetLike.val_smul, Pi.add_apply,
      Pi.smul_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [h, smul_add, smul_smul, spinCGroup.realDetLiftForm_add, map_add,
    spinCGroup.realDetLiftForm_smul n hQ ((-2 : ℝ) * 2⁻¹), map_smul]
  module

include hk hJ in
/-- **The canonical connection of a smooth unit spinor exists as a connection form.** For a
connection form `A` on `P` and a smooth section `u` of a bundle of central weight one, the phase
form of `u` is a smooth one-form `θ`, and `A₀ = A + π^* (-2 θ)~` is a connection form whose
connection on the bundle is the connection adapted to `u`. -/
theorem exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection
    [FiniteDimensional ℝ EB] [FiniteDimensional ℂ F]
    [ContMDiffSMul (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)) 𝓘(ℝ, F) ∞
      (spinCGroup (realCliffordForm n 0) hQ) F]
    (hA : PrincipalBundle.IsConnectionForm A)
    (hu : ContMDiff IB (IB.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F x (u x))) :
    ∃ θ : SmoothForm IB B ℝ 1,
      (∀ x (v : TangentSpace IB x), θ.val x ![v] = (covariantDerivative A).phaseForm J u x v) ∧
      PrincipalBundle.IsConnectionForm (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
        (spinCGroup.realDetLiftForm n hQ ((-2 : ℝ) • θ))) ∧
      covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
        (spinCGroup.realDetLiftForm n hQ ((-2 : ℝ) • θ))) =
      (covariantDerivative A).unitSectionConnection J u := by
  have : ContMDiffVectorBundle ∞ F (AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) P F)
      IB :=
    contMDiffVectorBundle (𝕜 := ℝ) (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
  have : (covariantDerivative (F := F) A).ContMDiffCovariantDerivative (⊤ : ℕ∞) :=
    contMDiffCovariantDerivative_covariantDerivative hA ⊤
  -- `J` is the multiplication by `i`, a smooth endomorphism field.
  obtain rfl : J = fun x ↦ (Complex.smulIEquiv
      (AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) P F x) : _ →L[ℝ] _) :=
    funext fun x ↦ ContinuousLinearMap.ext fun ψ ↦ (hJ x ψ).trans (Complex.smulIEquiv_apply ψ).symm
  obtain ⟨θ, hθ⟩ := (covariantDerivative A).exists_smoothForm_eq_phaseForm _ u
    contMDiff_smulIEquiv_bundle hu
  exact ⟨θ, hθ, hA.add_mpullback_proj_realDetLiftForm _,
    covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_unitSectionConnection hk A hJ u θ hθ⟩

include hk hJ in
/-- **Taubes's characterization of the canonical connection.** For a connection form `A`, a
differentiable section `u` of unit spinors of a bundle of central weight one and a one-form `θ` with
the values of the phase form of `u` for `A`, the translate `A + π^* ã` of `A` by the central lift
of a one-form `a` makes `∇u` Hermitian orthogonal to `u` everywhere exactly when `a = -2 θ`. -/
theorem inner_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff
    (hA : PrincipalBundle.IsConnectionForm A)
    (hu : MDifferentiable IB (IB.prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (u x)))
    (hu₁ : ∀ x, ‖u x‖ = 1) (θ : SmoothForm IB B ℝ 1)
    (hθ : ∀ x (v : TangentSpace IB x), θ.val x ![v] = (covariantDerivative A).phaseForm J u x v)
    (a : SmoothForm IB B ℝ 1) :
    (∀ x (v : TangentSpace IB x), ⟪covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
        (spinCGroup.realDetLiftForm n hQ a)) u x v, u x⟫_ℂ = 0) ↔
      a = (-2 : ℝ) • θ := by
  set A' := A + SmoothForm.mpullback
    (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
    (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _) (spinCGroup.realDetLiftForm n hQ a)
  -- The phase form of `u` for the translate is `θ + a / 2`.
  have hphase (x : B) (v : TangentSpace IB x) :
      (covariantDerivative A').phaseForm J u x v = θ.val x ![v] + a.val x ![v] / 2 := by
    rw [phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_apply hk A hJ u, hu₁, hθ]
    ring
  constructor
  · intro h
    refine SmoothBundleForm.ext_eval₁ fun x v ↦ ?_
    have him := (covariantDerivative A').phaseForm_apply_eq_im_inner J u hJ x v
    rw [hphase, ← inner_conj_symm, h x v, map_zero, Complex.zero_im] at him
    simp only [SetLike.val_smul, Pi.smul_apply, smul_apply, smul_eq_mul]
    linarith
  · rintro rfl x v
    have : ContMDiffVectorBundle 1 F
        (AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) P F) IB :=
      contMDiffVectorBundle (𝕜 := ℝ) (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
    refine (isMetricCompatible_covariantDerivative (hA.add_mpullback_proj_realDetLiftForm _)
      ).inner_complex_apply_self_eq_zero J u hJ (hu x) (.of_forall hu₁) ?_ v
    ext w
    rw [hphase]
    simp only [SetLike.val_smul, Pi.smul_apply, smul_apply, smul_eq_mul, zero_apply]
    ring

end TauCeti.AssociatedBundle
