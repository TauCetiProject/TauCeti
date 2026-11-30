/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Pulling back Cauchy–Riemann operators along a diffeomorphism

A smooth pseudoholomorphic diffeomorphism identifies sections and type `(0,1)` forms with
coefficients in a vector bundle with those of its pullback bundle. These identifications
transport real and complex linear Cauchy–Riemann operators, their regularity and the solutions
of the Cauchy–Riemann equation.
-/

public noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Manifold

namespace Diffeomorph

variable {E E' H H' M N F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I ∞ M] [IsManifold J ∞ N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : N → Type*}
  [∀ y, Nonempty (V y)] [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V]
  [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, Module ℂ (V y)]
  (φ : M ≃ₘ^∞⟮I, J⟯ N)

local notation "PB" => ((φ : M → N) *ᵖ V)

section Forms

variable [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [VectorBundle ℝ F V]

variable {j : SmoothAlmostComplexStructure I M} {j' : SmoothAlmostComplexStructure J N}

omit [∀ y, Nonempty (V y)] [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] in
/-- A pseudoholomorphic diffeomorphism pulls a form of type `(0,1)` back to a form of the same
type, and the form type can be checked after the pullback. -/
theorem isZeroOneForm_formPullback_iff (hφ : IsPseudoholomorphic j j' φ)
    {η : ∀ y, TangentSpace J y →L[ℝ] V y} {x : M} :
    j.IsZeroOneForm (φ.formPullback η x) ↔ j'.IsZeroOneForm (η (φ x)) := by
  rw [SmoothAlmostComplexStructure.isZeroOneForm_iff,
    SmoothAlmostComplexStructure.isZeroOneForm_iff]
  simp only [formPullback_apply, (hφ.isPseudoholomorphicAt x).mfderiv_apply_commute]
  refine ⟨fun h w ↦ ?_, fun h v ↦ h (mfderiv I J φ x v)⟩
  obtain ⟨v, rfl⟩ := (φ.isInvertible_mfderiv (x := x) (by simp)).surjective w
  exact h v

omit [∀ y, Nonempty (V y)] in
/-- At points where `g` is differentiable, the pullback of `j'.dbarSMulRight g σ` is the
`j.dbarSMulRight` term of `g ∘ φ` and the pulled-back section. -/
theorem formPullback_dbarSMulRight (hφ : IsPseudoholomorphic j j' φ) (g : N → ℝ)
    (σ : ∀ y, V y) {x : M} (hg : MDifferentiableAt J 𝓘(ℝ, ℝ) g (φ x)) :
    φ.formPullback (j'.dbarSMulRight g σ) x =
      j.dbarSMulRight (g ∘ φ) (φ.toEquiv.sectionPullbackEquiv σ) x := by
  ext v
  have hcomp := mvfderiv_comp x hg (φ.contMDiff.mdifferentiableAt (by simp))
  simp only [formPullback_apply, SmoothAlmostComplexStructure.dbarSMulRight_apply,
    hcomp, ContinuousLinearMap.comp_apply, (hφ.isPseudoholomorphicAt x).mfderiv_apply_commute,
    Equiv.sectionPullbackEquiv_apply]
  -- The pullback coefficient fibre and its scalar action are those at `φ x`.
  rfl

section SmoothForms

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {n : ℕ∞ω}

/-- Pullback by a pseudoholomorphic diffeomorphism identifies the smooth forms of type
(0,1) in the original and pullback bundles. -/
def smoothZeroOneFormPullbackEquiv (hφ : IsPseudoholomorphic j j' φ) :
    {η : Cₛ^∞⟮J; E' →L[ℝ] F, fun y ↦ TangentSpace J y →L[ℝ] V y⟯ //
      ∀ y, j'.IsZeroOneForm (η y)} ≃
    {η : Cₛ^∞⟮I; E →L[ℝ] F, fun x ↦ TangentSpace I x →L[ℝ] PB x⟯ //
      ∀ x, j.IsZeroOneForm (η x)} :=
  (φ.smoothFormPullbackEquiv (F := F) (V := V)).toEquiv.subtypeEquiv fun η ↦ by
    -- The underlying equivalence has the same action on smooth sections.
    change (∀ y, j'.IsZeroOneForm (η y)) ↔
      ∀ x, j.IsZeroOneForm (φ.smoothFormPullbackEquiv η x)
    simp only [smoothFormPullbackEquiv_apply, φ.isZeroOneForm_formPullback_iff hφ]
    exact φ.surjective.forall

omit [∀ y, Nonempty (V y)] in
/-- The smooth form equivalence reads by tangent pullback at each point. -/
@[simp]
theorem smoothZeroOneFormPullbackEquiv_apply (hφ : IsPseudoholomorphic j j' φ)
    (η : {η : Cₛ^∞⟮J; E' →L[ℝ] F, fun y ↦ TangentSpace J y →L[ℝ] V y⟯ //
      ∀ y, j'.IsZeroOneForm (η y)}) (x : M) :
    (φ.smoothZeroOneFormPullbackEquiv hφ η).val x = φ.formPullback η.val x :=
  φ.smoothFormPullbackEquiv_apply η.val x

/-- The inverse smooth form equivalence is the inverse smooth tangent-form pullback. -/
@[simp]
theorem smoothZeroOneFormPullbackEquiv_symm_apply (hφ : IsPseudoholomorphic j j' φ)
    (η : {η : Cₛ^∞⟮I; E →L[ℝ] F, fun x ↦ TangentSpace I x →L[ℝ] PB x⟯ //
      ∀ x, j.IsZeroOneForm (η x)}) :
    ((φ.smoothZeroOneFormPullbackEquiv hφ).symm η).val = φ.smoothFormPullbackEquiv.symm η.val :=
  (rfl)

end SmoothForms

end Forms

section Operators

variable [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [VectorBundle ℝ F V]
  {j : SmoothAlmostComplexStructure I M} {j' : SmoothAlmostComplexStructure J N}

/-- Transport a section operator along a diffeomorphism by applying it to the original section
and pulling back the resulting tangent form. -/
def operatorPullback
    (D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y) (σ : ∀ x, PB x) :
    ∀ x, TangentSpace I x →L[ℝ] PB x :=
  φ.formPullback (D (φ.toEquiv.sectionPullbackEquiv.symm σ))

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)] [∀ y, Module ℂ (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] in
theorem operatorPullback_def (D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y)
    (σ : ∀ x, PB x) :
    φ.operatorPullback D σ = φ.formPullback (D (φ.toEquiv.sectionPullbackEquiv.symm σ)) :=
  (rfl)

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)] [∀ y, Module ℂ (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] in
@[simp]
theorem operatorPullback_apply (D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y)
    (σ : ∀ x, PB x) (x : M) (v : TangentSpace I x) :
    φ.operatorPullback D σ x v =
      D (φ.toEquiv.sectionPullbackEquiv.symm σ) (φ x) (mfderiv I J φ x v) :=
  φ.formPullback_apply _ x v

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)] [∀ y, Module ℂ (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] in
/-- Pullback of sections and forms intertwines the original operator and its transport. -/
@[simp]
theorem operatorPullback_sectionPullbackEquiv
    (D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y) (σ : ∀ y, V y) :
    φ.operatorPullback D (φ.toEquiv.sectionPullbackEquiv σ) = φ.formPullback (D σ) := by
  simp only [operatorPullback_def, Equiv.symm_apply_apply]

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)] [∀ y, Module ℂ (V y)] in
/-- The original section satisfies its Cauchy–Riemann equation exactly when its pullback
satisfies the transported equation. -/
theorem operatorPullback_sectionPullbackEquiv_eq_zero_iff
    (D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y) (σ : ∀ y, V y) :
    φ.operatorPullback D (φ.toEquiv.sectionPullbackEquiv σ) = 0 ↔ D σ = 0 := by
  simp only [φ.operatorPullback_sectionPullbackEquiv, formPullback_eq_zero_iff]

omit [VectorBundle ℝ F V] in
/-- A pseudoholomorphic change of base preserves the Cauchy–Riemann Leibniz rule. -/
theorem isRealCauchyRiemannOperator_operatorPullback (hφ : IsPseudoholomorphic j j' φ)
    {D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y}
    (hD : IsRealCauchyRiemannOperator F j' D) :
    IsRealCauchyRiemannOperator (V := PB) F j (φ.operatorPullback D) where
  isZeroOneForm σ x := (φ.isZeroOneForm_formPullback_iff hφ).2 (hD.isZeroOneForm _ _)
  add {σ σ' x} hσ hσ' := by
    simp only [operatorPullback_def, Equiv.sectionPullbackEquiv_symm_add]
    exact (φ.formPullback_congr_apply (hD.add (φ.mdifferentiableAt_sectionPullbackEquiv_symm hσ)
      (φ.mdifferentiableAt_sectionPullbackEquiv_symm hσ'))).trans
      (congrFun (φ.formPullback_add _ _) x)
  leibniz {σ g x} hσ hg := by
    have hg' : MDifferentiableAt I 𝓘(ℝ, ℝ) g (φ.symm (φ x)) := by
      rwa [φ.symm_apply_apply]
    have hτg : MDifferentiableAt J 𝓘(ℝ, ℝ) (g ∘ φ.symm) (φ x) :=
      hg'.comp (φ x) (φ.symm.contMDiff.mdifferentiableAt (by simp))
    have hgg : (g ∘ φ.symm) ∘ φ = g := funext fun y ↦ congrArg g (φ.symm_apply_apply y)
    have hd := φ.formPullback_dbarSMulRight hφ (g ∘ φ.symm)
      (φ.toEquiv.sectionPullbackEquiv.symm σ) hτg
    rw [hgg, Equiv.apply_symm_apply] at hd
    have hs : φ.toEquiv.sectionPullbackEquiv.symm (g • σ) =
        (g ∘ φ.symm) • φ.toEquiv.sectionPullbackEquiv.symm σ :=
      Equiv.sectionPullbackEquiv_symm_smul _ g σ
    ext v
    simp only [operatorPullback_apply, hs,
      hD.leibniz (φ.mdifferentiableAt_sectionPullbackEquiv_symm hσ) hτg, add_apply,
      Function.comp_apply, Diffeomorph.symm_apply_apply]
    -- `hd` identifies the `dbarSMulRight` term of the pulled-back section with the pullback of
    -- the original one; the remaining scalar term acts on the fibre over `φ x` on both sides.
    rw [← hd, formPullback_apply]
    simp only [_root_.smul_apply, operatorPullback_apply]
    rfl

omit [VectorBundle ℝ F V] [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] in
/-- Pullback commutes with complex scalar multiplication of tangent forms. -/
@[simp]
theorem formPullback_complex_smul [∀ y, IsScalarTower ℝ ℂ (V y)] [∀ y, ContinuousSMul ℂ (V y)]
    (c : ℂ) (η : ∀ y, TangentSpace J y →L[ℝ] V y) :
    φ.formPullback (c • η) = c • φ.formPullback η := by
  ext x v
  simp only [formPullback_apply, Pi.smul_apply, _root_.smul_apply]
  -- The complex action on the pullback fibre is the one on `V (φ x)`.
  rfl

omit [VectorBundle ℝ F V] [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- A smooth diffeomorphism preserves the complex linearity of a section operator. -/
theorem isComplexLinearOperator_operatorPullback [∀ y, IsScalarTower ℝ ℂ (V y)]
    [∀ y, ContinuousSMul ℂ (V y)]
    {D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y}
    (hD : IsComplexLinearOperator F D) :
    IsComplexLinearOperator (V := PB) F (φ.operatorPullback D) where
  add {σ σ' x} hσ hσ' := by
    simp only [operatorPullback_def, Equiv.sectionPullbackEquiv_symm_add]
    exact (φ.formPullback_congr_apply (hD.add (φ.mdifferentiableAt_sectionPullbackEquiv_symm hσ)
      (φ.mdifferentiableAt_sectionPullbackEquiv_symm hσ'))).trans
      (congrFun (φ.formPullback_add _ _) x)
  smul_const c {σ x} hσ := by
    simp only [operatorPullback_def, Equiv.sectionPullbackEquiv_symm_const_smul]
    exact (φ.formPullback_congr_apply
      (hD.smul_const c (φ.mdifferentiableAt_sectionPullbackEquiv_symm hσ))).trans
      (congrFun (φ.formPullback_smul c _) x)
  complex_I_smul {σ x} hσ := by
    simp only [operatorPullback_def, Equiv.sectionPullbackEquiv_symm_const_smul]
    exact (φ.formPullback_congr_apply
      (hD.complex_I_smul (φ.mdifferentiableAt_sectionPullbackEquiv_symm hσ))).trans
      (congrFun (φ.formPullback_complex_smul Complex.I _) x)

omit [∀ y, Module ℂ (V y)] in
/-- The transported operator takes sections of class C^(n + 1) to forms of class C^n. -/
theorem contMDiffCovariantDerivativeOn_operatorPullback [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] {n : ℕ∞ω} (hn : n + 1 ≤ ∞)
    {D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y}
    (hD : ContMDiffCovariantDerivativeOn F n D univ) :
    ContMDiffCovariantDerivativeOn (V := PB) F n (φ.operatorPullback D) univ where
  contMDiff {σ} hσ := by
    have hσ' := (φ.contMDiff_sectionPullbackEquiv_iff hn (φ.toEquiv.sectionPullbackEquiv.symm σ)).1
      (by simpa only [Equiv.apply_symm_apply] using contMDiffOn_univ.1 hσ)
    exact contMDiffOn_univ.2 <| (φ.contMDiff_formPullback_iff hn _).2
      (contMDiffOn_univ.1 (hD.contMDiff hσ'.contMDiffOn))

end Operators

end Diffeomorph
