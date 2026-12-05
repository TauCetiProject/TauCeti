/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.DeformationSymbol
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Green

/-!
# The abelian deformation operator of the Seiberg–Witten equations

On an oriented Riemannian four-manifold `X`, the Seiberg–Witten equations for a pair `(A, ψ)`
impose the curvature equation `F_A⁺ = q(ψ) + η` and are gauge fixed on the Coulomb slice
`d*(A - A₀) = 0`. Varying only the imaginary connection form `a`, with the spinor held at zero,
gives the first-order operator

`T a = (-2 d*a, d⁺a) : iΩ¹(X) → iΩ⁰(X) ⊕ iΩ⁺(X)`,  `d⁺a = (da)⁺ = (da + ⋆da) / 2`.

Its second component is the derivative of the curvature equation. Its first component is the
formal adjoint `d₀* = -2 d*` of the infinitesimal gauge action `d₀ξ = -2 dξ`, coming from the
action `A ↦ A - 2u⁻¹du` of gauge transformations on determinant connections; it rescales the
derivative `d*a` of the Coulomb condition and cuts out the same slice. As for the quadratic
two-form `TauCeti.SeibergWitten.quadraticTwoForm`, an imaginary form `i a` is indexed here by the
real form `a`, so that `T` is a real-linear map from smooth real one-forms to pairs of a smooth
function and a smooth self-dual two-form (`TauCeti.SeibergWitten.abelianDeformationOperator`),
the self-dual forms being `TauCeti.SmoothForm.selfDualForms`.
Together with the complex Dirac operator `D_A⁺`, `T` is the leading part of the gauge-fixed
linearization of the Seiberg–Witten map, and its index enters the expected dimension of the moduli
space.

On a closed four-manifold the kernel of `T` consists of the closed and coclosed one-forms, the
harmonic one-forms `H¹(X)` (`TauCeti.SeibergWitten.ker_abelianDeformationOperator`). The extra
condition `da = 0` comes from the vanishing of `(da)⁺`: an exact two-form `β` has
`∫_X |β⁺|² vol = ∫_X |β⁻|² vol` by Stokes' theorem
(`TauCeti.SmoothForm.integralTopForm_inner_selfDualPart_eq_inner_antiSelfDualPart`), so
`β⁺ = 0` forces `β = 0`.

The range of `T` is `L²`-orthogonal to the closed functions and to the closed self-dual two-forms:
for `df = 0`, `∫_X ⟨f, -2 d*a⟩ vol = -2 ∫_X ⟨df, a⟩ vol = 0`, and for a closed self-dual `γ`,
`∫_X ⟨(da)⁺, γ⟩ vol = ∫_X da ∧ γ = 0`
(`TauCeti.SmoothForm.integralTopForm_inner_selfDualPart_eq_zero`). These are the harmonic
functions and harmonic self-dual two-forms, so `H⁰ ⊕ H⁺` lies in the `L²`-orthogonal complement of
the range of `T`. The formal adjoint is `T*(f, γ) = -2 df + d*γ`, and its kernel consists
exactly of these closed pairs. Green's formula identifies them with the whole smooth annihilator
of the range. This does not identify a Sobolev cokernel: closed range and regularity of weak
annihilators are separate analytic requirements.

## Main definitions

* `TauCeti.SeibergWitten.abelianDeformationOperator o`: the operator `a ↦ (-2 d*a, (da)⁺)` from
  smooth one-forms to smooth functions and smooth self-dual two-forms.
* `TauCeti.SeibergWitten.abelianDeformationFormalAdjoint o`: the formal adjoint
  `(f, γ) ↦ -2 df + d*γ`.

## Main results

* `Manifold.Orientation.abelianDeformationSymbol_injective`: the pointwise symbol
  `Orientation.abelianDeformationSymbol` is injective at nonzero covectors, by rescaling
  `TauCeti.SeibergWitten.deformationSymbol`.

* `TauCeti.SeibergWitten.abelianDeformationOperator_eq_zero_iff`: on a closed four-manifold,
  `T a = 0` exactly when `da = 0` and `d*a = 0`.
* `TauCeti.SeibergWitten.ker_abelianDeformationOperator`: on a closed four-manifold, the kernel of
  `T` is the intersection of the kernels of `d` and `d*`.
* `TauCeti.SeibergWitten.integralTopForm_inner_abelianDeformationOperator_fst_eq_zero`,
  `TauCeti.SeibergWitten.integralTopForm_inner_abelianDeformationOperator_snd_eq_zero`: on a closed
  four-manifold, the range of `T` is `L²`-orthogonal to the closed functions and to the closed
  self-dual two-forms.
* `TauCeti.SeibergWitten.ker_abelianDeformationFormalAdjoint`: the formal-adjoint kernel is the
  product of the closed functions and closed self-dual two-forms.
* `TauCeti.SeibergWitten.forall_integralTopForm_inner_abelianDeformationOperator_eq_zero_iff`:
  these pairs are exactly the smooth annihilator of the range of `T`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University
  Press (1990).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

section PrincipalSymbol

open Module Real exteriorPower
open TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)]

namespace Orientation

/-- The principal symbol of `(-2 d*, d⁺)` in an oriented four-dimensional inner product space.
It rescales the function and bivector components of `deformationSymbol` by `2` and `√2 / 2`,
respectively, with covectors identified with vectors by the inner product. -/
def abelianDeformationSymbol (o : Orientation ℝ V (Fin 4)) (ξ : V) : V →ₗ[ℝ] ℝ × ⋀[ℝ]^2 V :=
  (LinearEquiv.toLinearMap <|
    (LinearEquiv.smulOfUnit (M := ℝ) (Units.mk0 (2 : ℝ) two_ne_zero)).prodCongr
      (LinearEquiv.smulOfUnit (M := ⋀[ℝ]^2 V)
        (Units.mk0 (√2 / 2 : ℝ)
          (div_ne_zero (ne_of_gt (Real.sqrt_pos.2 zero_lt_two)) two_ne_zero)))) ∘ₗ
    deformationSymbol o (Fact.out : finrank ℝ V = 4).symm ξ

/-- `abelianDeformationSymbol` multiplies the normalized symbol's components by `2` and `√2 / 2`. -/
@[simp]
theorem abelianDeformationSymbol_apply (o : Orientation ℝ V (Fin 4)) (ξ v : V) :
    o.abelianDeformationSymbol ξ v =
      ((2 : ℝ) • (deformationSymbol o (Fact.out : finrank ℝ V = 4).symm ξ v).1,
        (√2 / 2 : ℝ) • (deformationSymbol o (Fact.out : finrank ℝ V = 4).symm ξ v).2) := (rfl)

end Orientation

namespace TauCeti.SeibergWitten

/-- The principal symbol `Orientation.abelianDeformationSymbol` of the abelian deformation operator
is injective at every nonzero covector `ξ`. -/
theorem _root_.Orientation.abelianDeformationSymbol_injective (o : Orientation ℝ V (Fin 4))
    {ξ : V} (hξ : ξ ≠ 0) : Function.Injective (o.abelianDeformationSymbol ξ) := by
  rw [Orientation.abelianDeformationSymbol, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact (LinearEquiv.injective _).comp (deformationSymbol_injective o _ hξ)

end TauCeti.SeibergWitten

end PrincipalSymbol

namespace TauCeti.SeibergWitten

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (o : Manifold.Orientation I M (Fin (2 + 2)))

/-- The **abelian deformation operator** `T a = (-2 d*a, (da)⁺)` of the Seiberg–Witten equations on
an oriented Riemannian four-manifold, from smooth one-forms to smooth functions and smooth
self-dual two-forms, an imaginary form `i a` being indexed by the real form `a`. Its first
component is the formal adjoint `-2 d*` of the infinitesimal gauge action, a rescaling of the
derivative of the Coulomb gauge condition; its second is the derivative of the curvature equation
in the connection direction. -/
def abelianDeformationOperator :
    SmoothForm I M ℝ 1 →ₗ[ℝ] SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o :=
  ((-2 : ℝ) • SmoothForm.codifferential o (show 0 + 1 + 3 = 2 + 2 from rfl)).prod
    ((SmoothForm.selfDualPart o ∘ₗ mextDerivₗ I 1).codRestrict _ fun _ ↦
      SmoothForm.selfDualPart_mem_selfDualForms o even_two _)

/-- The function component of `T a` is `-2 d*a`. -/
@[simp]
theorem abelianDeformationOperator_apply_fst (a : SmoothForm I M ℝ 1) :
    (abelianDeformationOperator o a).1 =
      (-2 : ℝ) • SmoothForm.codifferential o (show 0 + 1 + 3 = 2 + 2 from rfl) a :=
  (rfl)

/-- The two-form component of `T a` is `d⁺a = (da)⁺`. -/
@[simp]
theorem coe_abelianDeformationOperator_apply_snd (a : SmoothForm I M ℝ 1) :
    ((abelianDeformationOperator o a).2 : SmoothForm I M ℝ 2) =
      SmoothForm.selfDualPart o (mextDerivₗ I 1 a) :=
  (rfl)

/-- The formal adjoint of the abelian deformation operator, with scalar component first:
`T*(f, γ) = -2 df + d*γ`. -/
def abelianDeformationFormalAdjoint :
    (SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) →ₗ[ℝ]
      SmoothForm I M ℝ 1 :=
  (-2 : ℝ) • (mextDerivₗ I 0).comp (LinearMap.fst ℝ _ _) +
    (SmoothForm.codifferential o (show 1 + 1 + 2 = 2 + 2 from rfl)).comp
      ((SmoothForm.selfDualForms o).subtype.comp (LinearMap.snd ℝ _ _))

/-- The formal adjoint acts by `-2 df + d*γ`. -/
@[simp]
theorem abelianDeformationFormalAdjoint_apply
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    abelianDeformationFormalAdjoint o p = (-2 : ℝ) • mextDerivₗ I 0 p.1 +
      SmoothForm.codifferential o (show 1 + 1 + 2 = 2 + 2 from rfl) p.2 :=
  (rfl)

variable [CompactSpace M] [BoundarylessManifold I M] [T2Space M]

/-- On a closed oriented Riemannian four-manifold, `T a = (-2 d*a, (da)⁺)` vanishes exactly when the
one-form `a` is closed and coclosed. -/
theorem abelianDeformationOperator_eq_zero_iff (a : SmoothForm I M ℝ 1) :
    abelianDeformationOperator o a = 0 ↔
      mextDerivₗ I 1 a = 0 ∧
        SmoothForm.codifferential o (show 0 + 1 + 3 = 2 + 2 from rfl) a = 0 := by
  have hsnd : (abelianDeformationOperator o a).2 = 0 ↔
      SmoothForm.selfDualPart o (mextDerivₗ I 1 a) = 0 := by
    rw [← coe_abelianDeformationOperator_apply_snd, Submodule.coe_eq_zero]
  simp only [Prod.ext_iff, abelianDeformationOperator_apply_fst, Prod.fst_zero, Prod.snd_zero,
    hsnd, smul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, false_or]
  refine and_comm.trans <| and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have hex : mextDerivₗ I 1 a ∈ exactForms I M (1 + 1) := by
    rw [exactForms_succ]
    exact LinearMap.mem_range_self _ a
  exact SmoothForm.eq_zero_of_selfDualPart_eq_zero o even_two hex
    (by simp only [compactlySupportedForms_eq_top, Submodule.mem_top]) h

/-- On a closed oriented Riemannian four-manifold, the kernel of `T` consists of the closed and
coclosed one-forms: it is the intersection of the kernels of `d` and `d*`. -/
theorem ker_abelianDeformationOperator :
    LinearMap.ker (abelianDeformationOperator o) =
      LinearMap.ker (mextDerivₗ I (F := ℝ) 1) ⊓
        LinearMap.ker (SmoothForm.codifferential o (show 0 + 1 + 3 = 2 + 2 from rfl)) := by
  ext a
  simp only [LinearMap.mem_ker, Submodule.mem_inf, abelianDeformationOperator_eq_zero_iff]

/-- **The range of `T` is orthogonal to the closed functions**: on a closed oriented Riemannian
four-manifold, `∫_X ⟨f, -2 d*a⟩ vol = 0` for every one-form `a` and every function `f` with
`df = 0`. -/
theorem integralTopForm_inner_abelianDeformationOperator_fst_eq_zero (a : SmoothForm I M ℝ 1)
    {f : SmoothForm I M ℝ 0} (hf : mextDerivₗ I 0 f = 0) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 0 (f.val x)
      ((abelianDeformationOperator o a).1.val x) • riemannianVolumeForm o x) = 0 := by
  -- `∫ ⟨f, d*a⟩ vol = ∫ ⟨df, a⟩ vol = 0`.
  have h := SmoothForm.integralTopForm_inner_mextDeriv_eq_inner_codifferential o
    (show 0 + 1 + 3 = 2 + 2 from rfl) f a (.inl (by simp [compactlySupportedForms_eq_top]))
  rw [hf] at h
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, LinearMap.zero_apply,
    zero_smul] at h
  simp only [abelianDeformationOperator_apply_fst, Submodule.coe_smul, Pi.smul_apply, map_smul,
    smul_eq_mul, mul_smul]
  rw [← Pi.smul_def, integralTopForm_smul, ← h]
  exact mul_eq_zero_of_right _ (integralTopForm_zero o)

/-- **The range of `T` is orthogonal to the closed self-dual two-forms**: on a closed oriented
Riemannian four-manifold, `∫_X ⟨(da)⁺, γ⟩ vol = 0` for every one-form `a` and every closed
self-dual two-form `γ`. -/
theorem integralTopForm_inner_abelianDeformationOperator_snd_eq_zero (a : SmoothForm I M ℝ 1)
    {γ : SmoothForm.selfDualForms (I := I) (M := M) o}
    (hγ : mextDerivₗ I 2 (γ : SmoothForm I M ℝ 2) = 0) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2
      (((abelianDeformationOperator o a).2 : SmoothForm I M ℝ 2).val x)
        ((γ : SmoothForm I M ℝ 2).val x) • riemannianVolumeForm o x) = 0 := by
  rw [coe_abelianDeformationOperator_apply_snd]
  exact SmoothForm.integralTopForm_inner_selfDualPart_eq_zero o even_two
    (by rw [exactForms_succ]; exact LinearMap.mem_range_self _ a)
    ((mem_compactlySupportedClosedForms I).2 ⟨by simp [compactlySupportedForms_eq_top],
      (mem_closedForms_iff_mextDerivₗ_eq_zero I _).2 hγ⟩) γ.property

/-- On a closed four-manifold the formal adjoint vanishes exactly on closed functions and
closed self-dual two-forms, the harmonic `H⁰ ⊕ H⁺` representatives. -/
theorem abelianDeformationFormalAdjoint_eq_zero_iff
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    abelianDeformationFormalAdjoint o p = 0 ↔
      mextDerivₗ I 0 p.1 = 0 ∧ mextDerivₗ I 2 (p.2 : SmoothForm I M ℝ 2) = 0 := by
  have hclosed := SmoothForm.codifferential_eq_zero_iff_mextDeriv_eq_zero_of_mem_selfDualForms
    o p.2.property
  rw [abelianDeformationFormalAdjoint_apply]
  constructor
  · intro h
    have hδ := congrArg (SmoothForm.codifferential o
      (show 0 + 1 + 3 = 2 + 2 from rfl)) h
    have hΔ : SmoothForm.hodgeLaplacian o (show 0 + 4 = 2 + 2 from rfl) p.1 = 0 := by
      rw [SmoothForm.hodgeLaplacian_zero_add_one o rfl rfl]
      simpa using hδ
    have hf := (SmoothForm.hodgeLaplacian_eq_zero_iff_mextDeriv_eq_zero o rfl
      (by simp [compactlySupportedForms_eq_top])).mp hΔ
    refine ⟨hf, hclosed.mp ?_⟩
    simpa [hf] using h
  · rintro ⟨hf, hγ⟩
    simp [hf, hclosed.mpr hγ]

/-- The formal-adjoint kernel is the product of closed functions and closed self-dual
two-forms on a closed four-manifold. -/
theorem ker_abelianDeformationFormalAdjoint :
    LinearMap.ker (abelianDeformationFormalAdjoint o) =
      (LinearMap.ker (mextDerivₗ I (F := ℝ) 0)).prod
        (LinearMap.ker (mextDerivₗ I 2 ∘ₗ (SmoothForm.selfDualForms o).subtype)) := by
  ext p
  simp only [LinearMap.mem_ker, Submodule.mem_prod, LinearMap.comp_apply,
    Submodule.subtype_apply, abelianDeformationFormalAdjoint_eq_zero_iff]

/-- Green's formula for the abelian deformation operator and its formal adjoint. The target
pairing is the sum of the scalar and self-dual pairings, in that order. -/
theorem integralTopForm_inner_abelianDeformationOperator_eq_inner_abelianDeformationFormalAdjoint
    (a : SmoothForm I M ℝ 1)
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 0
      ((abelianDeformationOperator o a).1.val x) (p.1.val x) • riemannianVolumeForm o x) +
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2
      (((abelianDeformationOperator o a).2 : SmoothForm I M ℝ 2).val x)
      ((p.2 : SmoothForm I M ℝ 2).val x) • riemannianVolumeForm o x) =
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 1
      (a.val x) ((abelianDeformationFormalAdjoint o p).val x) • riemannianVolumeForm o x) := by
  have hf := SmoothForm.integralTopForm_inner_mextDeriv_eq_inner_codifferential o
    (show 0 + 1 + 3 = 2 + 2 from rfl) p.1 a
    (.inl (by simp [compactlySupportedForms_eq_top]))
  have hγ := SmoothForm.integralTopForm_inner_mextDeriv_eq_inner_codifferential o
    (show 1 + 1 + 2 = 2 + 2 from rfl) a (p.2 : SmoothForm I M ℝ 2)
    (.inl (by simp [compactlySupportedForms_eq_top]))
  rw [RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm (α := a.val),
    abelianDeformationFormalAdjoint_apply,
    SmoothForm.integralTopForm_inner_add_left o (show 1 + 3 = 2 + 2 from rfl) _ _ _
      (.inr (by simp [compactlySupportedForms_eq_top]))]
  congr 1
  · simp only [abelianDeformationOperator_apply_fst, Submodule.coe_smul, Pi.smul_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul]
    rw [← Pi.smul_def, integralTopForm_smul, ← Pi.smul_def, integralTopForm_smul]
    congr 1
    rw [RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm]
    exact hf.symm
  · simp only [coe_abelianDeformationOperator_apply_snd, SmoothForm.coe_selfDualPart,
      RoughForm.alternatingFormInner_selfDualPart_of_mem_selfDualForms o even_two _
        (SmoothForm.coe_mem_selfDualForms_iff.mpr p.2.property)]
    rw [RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm
      (α := (SmoothForm.codifferential o rfl (p.2 : SmoothForm I M ℝ 2)).val)]
    exact hγ

/-- The smooth annihilator of the range of `T` is exactly the closed scalar and self-dual
pairs. This does not assert closed range or regularity of distributional annihilators. -/
theorem forall_integralTopForm_inner_abelianDeformationOperator_eq_zero_iff
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    (∀ a : SmoothForm I M ℝ 1,
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 0
        ((abelianDeformationOperator o a).1.val x) (p.1.val x) • riemannianVolumeForm o x) +
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2
        (((abelianDeformationOperator o a).2 : SmoothForm I M ℝ 2).val x)
        ((p.2 : SmoothForm I M ℝ 2).val x) • riemannianVolumeForm o x) = 0) ↔
      mextDerivₗ I 0 p.1 = 0 ∧ mextDerivₗ I 2 (p.2 : SmoothForm I M ℝ 2) = 0 := by
  simp_rw [
    integralTopForm_inner_abelianDeformationOperator_eq_inner_abelianDeformationFormalAdjoint]
  rw [← abelianDeformationFormalAdjoint_eq_zero_iff]
  constructor
  · intro h
    exact (SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o
      (show 1 + 3 = 2 + 2 from rfl) (by simp [compactlySupportedForms_eq_top])).mp
        (h (abelianDeformationFormalAdjoint o p))
  · intro h a
    simp only [h, ZeroMemClass.coe_zero, Pi.zero_apply, LinearMap.map_zero, zero_smul]
    exact integralTopForm_zero o

end TauCeti.SeibergWitten
