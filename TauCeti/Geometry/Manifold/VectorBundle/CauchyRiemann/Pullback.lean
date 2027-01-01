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

A map that is pseudoholomorphic at a point pulls forms of type `(0,1)` back to forms of the same
type there, the `(0,1)`-part of a pulled-back form is the pullback of its `(0,1)`-part
(`TauCeti.SmoothAlmostComplexStructure.zeroOnePart_comp_mfderiv_apply_of_isPseudoholomorphicAt`),
and the pullback of a `dbarSMulRight` term is the corresponding term of the pulled-back data. A
smooth pseudoholomorphic diffeomorphism identifies sections and type `(0,1)` forms with coefficients
in a vector bundle with those of its pullback bundle. These identifications transport real and
complex linear Cauchy–Riemann operators, their regularity on open sets and the solutions of the
Cauchy–Riemann equation.
-/

public noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Manifold

namespace TauCeti

section General

variable {E E' H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I ∞ M] [IsManifold J ∞ N] {V : N → Type*}
  [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, Module ℂ (V y)]
  [∀ y, TopologicalSpace (V y)] {f : M → N}
  {j : SmoothAlmostComplexStructure I M} {j' : SmoothAlmostComplexStructure J N}

/-- A map that is pseudoholomorphic at `x` pulls a form of type `(0,1)` at `f x` back to a form of
the same type at `x`. -/
theorem isZeroOneForm_formPullback {x : M} (hf : IsPseudoholomorphicAt j j' f x)
    {η : ∀ y, TangentSpace J y →L[ℝ] V y} (h : j'.IsZeroOneForm (η (f x))) :
    j.IsZeroOneForm (formPullback I J f η x) := by
  rw [SmoothAlmostComplexStructure.isZeroOneForm_iff] at h ⊢
  intro v
  simp only [formPullback_apply, hf.mfderiv_apply_commute]
  exact h (mfderiv I J f x v)

/-- **The `(0,1)`-part commutes with pseudoholomorphic pullback**: `(η ∘ df)^{0,1} = η^{0,1} ∘ df`
for a one-form `η` at `f x` with values in `V`, where `η ∘ df` has values in `f *ᵖ V`. -/
theorem SmoothAlmostComplexStructure.zeroOnePart_comp_mfderiv_apply_of_isPseudoholomorphicAt
    [∀ y, IsScalarTower ℝ ℂ (V y)] [∀ y, IsTopologicalAddGroup (V y)]
    [∀ y, ContinuousSMul ℂ (V y)] {x : M} (hf : IsPseudoholomorphicAt j j' f x)
    (η : TangentSpace J (f x) →L[ℝ] V (f x)) (v : TangentSpace I x) :
    j.zeroOnePart (V := f *ᵖ V) (η.comp (mfderiv I J f x)) v =
      j'.zeroOnePart η (mfderiv I J f x v) := by
  refine (zeroOnePart_apply (V := f *ᵖ V) _ v).trans ?_
  -- The fibre of `f *ᵖ V` at `x` is `V (f x)` by definition, with the same operations. `rw` does
  -- not identify them, so both sides are first restated in `V (f x)`.
  change (2⁻¹ : ℝ) • (η (mfderiv I J f x v) + Complex.I • η (mfderiv I J f x (j x v))) =
    j'.zeroOnePart η (mfderiv I J f x v)
  rw [zeroOnePart_apply, hf.mfderiv_apply_commute]

/-- At a point `x` where `f` is pseudoholomorphic and `g` is differentiable at `f x`, the pullback
of `j'.dbarSMulRight g σ` is the `j.dbarSMulRight` term of `g ∘ f` and the pulled-back section. -/
theorem formPullback_dbarSMulRight [∀ y, IsTopologicalAddGroup (V y)]
    [∀ y, ContinuousSMul ℝ (V y)] {x : M} (hf : IsPseudoholomorphicAt j j' f x) (g : N → ℝ)
    (σ : ∀ y, V y) (hg : MDifferentiableAt J 𝓘(ℝ, ℝ) g (f x)) :
    formPullback I J f (j'.dbarSMulRight g σ) x =
      j.dbarSMulRight (V := f *ᵖ V) (g ∘ f) (fun x ↦ σ (f x)) x := by
  ext v
  have hcomp := mvfderiv_comp x hg hf.mdifferentiableAt
  -- Unfold both sides by their evaluation lemmas; the coefficient fibre of the pullback at `x`
  -- is `V (f x)`, so the equations are chained rather than rewritten.
  refine (formPullback_apply _ x v).trans <|
    (SmoothAlmostComplexStructure.dbarSMulRight_apply g σ (f x) _).trans <|
      Eq.trans ?_ (SmoothAlmostComplexStructure.dbarSMulRight_apply (V := f *ᵖ V) (j := j)
        (g ∘ f) (fun x ↦ σ (f x)) x v).symm
  rw [hcomp]
  simp only [ContinuousLinearMap.comp_apply, hf.mfderiv_apply_commute]
  -- The two sides differ only in reading the scalar actions on `(f *ᵖ V) x` or on `V (f x)`.
  rfl

end General

end TauCeti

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

variable {j : SmoothAlmostComplexStructure I M} {j' : SmoothAlmostComplexStructure J N}

omit [∀ y, Nonempty (V y)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] in
/-- A diffeomorphism that is pseudoholomorphic at `x` pulls a form of type `(0,1)` back to a form
of the same type, and the form type can be checked after the pullback. -/
theorem isZeroOneForm_formPullback_iff {x : M} (hφ : IsPseudoholomorphicAt j j' φ x)
    {η : ∀ y, TangentSpace J y →L[ℝ] V y} :
    j.IsZeroOneForm (formPullback I J φ η x) ↔ j'.IsZeroOneForm (η (φ x)) := by
  refine ⟨fun h ↦ ?_, isZeroOneForm_formPullback hφ⟩
  rw [SmoothAlmostComplexStructure.isZeroOneForm_iff] at h ⊢
  intro w
  obtain ⟨v, rfl⟩ := (φ.isInvertible_mfderiv (x := x) (by simp)).surjective w
  have hv := h v
  simp only [formPullback_apply, hφ.mfderiv_apply_commute] at hv
  -- The pullback fibre at `x` is `V (φ x)` with the same complex action.
  exact hv

variable [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [VectorBundle ℝ F V]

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
    simp only [smoothFormPullbackEquiv_apply]
    exact φ.surjective.forall.trans (forall_congr' fun x ↦
      (φ.isZeroOneForm_formPullback_iff (hφ.isPseudoholomorphicAt x)).symm)

omit [∀ y, Nonempty (V y)] in
/-- The smooth form equivalence reads by tangent pullback at each point. -/
@[simp]
theorem smoothZeroOneFormPullbackEquiv_apply (hφ : IsPseudoholomorphic j j' φ)
    (η : {η : Cₛ^∞⟮J; E' →L[ℝ] F, fun y ↦ TangentSpace J y →L[ℝ] V y⟯ //
      ∀ y, j'.IsZeroOneForm (η y)}) (x : M) :
    (φ.smoothZeroOneFormPullbackEquiv hφ η).val x = formPullback I J φ η.val x :=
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
  formPullback I J φ (D (φ.toEquiv.sectionPullbackEquiv.symm σ))

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)] [∀ y, Module ℂ (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] in
theorem operatorPullback_def (D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y)
    (σ : ∀ x, PB x) :
    φ.operatorPullback D σ = formPullback I J φ (D (φ.toEquiv.sectionPullbackEquiv.symm σ)) :=
  (rfl)

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)] [∀ y, Module ℂ (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] in
@[simp]
theorem operatorPullback_apply (D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y)
    (σ : ∀ x, PB x) (x : M) (v : TangentSpace I x) :
    φ.operatorPullback D σ x v =
      D (φ.toEquiv.sectionPullbackEquiv.symm σ) (φ x) (mfderiv I J φ x v) :=
  formPullback_apply _ x v

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)] [∀ y, Module ℂ (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] in
/-- Pullback of sections and forms intertwines the original operator and its transport. -/
@[simp]
theorem operatorPullback_sectionPullbackEquiv
    (D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y) (σ : ∀ y, V y) :
    φ.operatorPullback D (φ.toEquiv.sectionPullbackEquiv σ) = formPullback I J φ (D σ) := by
  simp only [operatorPullback_def, Equiv.symm_apply_apply]

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)] [∀ y, Module ℂ (V y)] in
/-- The original section satisfies its Cauchy–Riemann equation exactly when its pullback
satisfies the transported equation. -/
theorem operatorPullback_sectionPullbackEquiv_eq_zero_iff
    (D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y) (σ : ∀ y, V y) :
    φ.operatorPullback D (φ.toEquiv.sectionPullbackEquiv σ) = 0 ↔ D σ = 0 := by
  simp only [φ.operatorPullback_sectionPullbackEquiv, formPullback_eq_zero_iff]

omit [VectorBundle ℝ F V] [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)]
  [∀ y, Module ℂ (V y)] [∀ y, ContinuousSMul ℝ (V y)] in
/-- The transport is additive at `x` whenever the original operator is additive at `φ x` on the
corresponding original sections. -/
theorem operatorPullback_add_apply {D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y}
    {σ σ' : ∀ x, PB x} {x : M}
    (h : D (φ.toEquiv.sectionPullbackEquiv.symm σ + φ.toEquiv.sectionPullbackEquiv.symm σ') (φ x) =
      D (φ.toEquiv.sectionPullbackEquiv.symm σ) (φ x) +
        D (φ.toEquiv.sectionPullbackEquiv.symm σ') (φ x)) :
    φ.operatorPullback D (σ + σ') x = φ.operatorPullback D σ x + φ.operatorPullback D σ' x := by
  rw [operatorPullback_def, Equiv.sectionPullbackEquiv_symm_add]
  exact (formPullback_congr_apply h).trans (congrFun (formPullback_add _ _) x)

omit [VectorBundle ℝ F V] [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)]
  [∀ y, Module ℂ (V y)] [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] in
/-- The transport commutes at `x` with a constant scalar whenever the original operator does at
`φ x` on the corresponding original section. -/
theorem operatorPullback_const_smul_apply {R : Type*} [CommSemiring R] [Algebra ℝ R]
    [TopologicalSpace R] [∀ y, Module R (V y)] [∀ y, IsScalarTower ℝ R (V y)]
    [∀ y, ContinuousSMul R (V y)] {D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y} (c : R)
    {σ : ∀ x, PB x} {x : M}
    (h : D (c • φ.toEquiv.sectionPullbackEquiv.symm σ) (φ x) =
      c • D (φ.toEquiv.sectionPullbackEquiv.symm σ) (φ x)) :
    φ.operatorPullback D (c • σ) x = c • φ.operatorPullback D σ x := by
  rw [operatorPullback_def, Equiv.sectionPullbackEquiv_symm_const_smul]
  exact (formPullback_congr_apply h).trans (congrFun (formPullback_const_smul c _) x)

omit [VectorBundle ℝ F V] in
/-- Transport along a pseudoholomorphic diffeomorphism takes real Cauchy–Riemann operators to real
Cauchy–Riemann operators. -/
theorem isRealCauchyRiemannOperator_operatorPullback (hφ : IsPseudoholomorphic j j' φ)
    {D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y}
    (hD : IsRealCauchyRiemannOperator F j' D) :
    IsRealCauchyRiemannOperator (V := PB) F j (φ.operatorPullback D) where
  isZeroOneForm σ x :=
    (φ.isZeroOneForm_formPullback_iff (hφ.isPseudoholomorphicAt x)).2 (hD.isZeroOneForm _ _)
  add hσ hσ' := φ.operatorPullback_add_apply
    (hD.add (φ.mdifferentiableAt_sectionPullbackEquiv_symm hσ)
      (φ.mdifferentiableAt_sectionPullbackEquiv_symm hσ'))
  leibniz {σ g x} hσ hg := by
    have hg' : MDifferentiableAt I 𝓘(ℝ, ℝ) g (φ.symm (φ x)) := by
      rwa [φ.symm_apply_apply]
    have hτg : MDifferentiableAt J 𝓘(ℝ, ℝ) (g ∘ φ.symm) (φ x) :=
      hg'.comp (φ x) (φ.symm.contMDiff.mdifferentiableAt (by simp))
    have hgg : (g ∘ φ.symm) ∘ φ = g := funext fun y ↦ congrArg g (φ.symm_apply_apply y)
    have hd := formPullback_dbarSMulRight (I := I) (hφ.isPseudoholomorphicAt x) (g ∘ φ.symm)
      (φ.toEquiv.sectionPullbackEquiv.symm σ) hτg
    have hσx : (fun y ↦ (φ.toEquiv.sectionPullbackEquiv.symm σ (φ y) : PB y)) = σ :=
      funext fun y ↦ φ.toEquiv.sectionPullbackEquiv_symm_apply_image σ y
    rw [hgg, hσx] at hd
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

omit [VectorBundle ℝ F V] [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- A smooth diffeomorphism preserves the complex linearity of a section operator. -/
theorem isComplexLinearOperator_operatorPullback [∀ y, IsScalarTower ℝ ℂ (V y)]
    [∀ y, ContinuousSMul ℂ (V y)]
    {D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y}
    (hD : IsComplexLinearOperator F D) :
    IsComplexLinearOperator (V := PB) F (φ.operatorPullback D) where
  add hσ hσ' := φ.operatorPullback_add_apply
    (hD.add (φ.mdifferentiableAt_sectionPullbackEquiv_symm hσ)
      (φ.mdifferentiableAt_sectionPullbackEquiv_symm hσ'))
  smul_const c _ _ hσ := φ.operatorPullback_const_smul_apply c
    (hD.smul_const c (φ.mdifferentiableAt_sectionPullbackEquiv_symm hσ))
  complex_I_smul hσ := φ.operatorPullback_const_smul_apply Complex.I
    (hD.complex_I_smul (φ.mdifferentiableAt_sectionPullbackEquiv_symm hσ))

omit [VectorBundle ℝ F V] [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ y, ContinuousSMul ℝ (V y)] in
/-- The complex linear part of the transport of an operator along a diffeomorphism is the transport
of its complex linear part. -/
theorem sectionComplexLinearPart_operatorPullback [∀ y, IsScalarTower ℝ ℂ (V y)]
    [∀ y, ContinuousSMul ℂ (V y)] (D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y) :
    sectionComplexLinearPart (V := PB) (φ.operatorPullback D) =
      φ.operatorPullback (sectionComplexLinearPart D) := by
  funext σ x
  ext v
  have hI : φ.toEquiv.sectionPullbackEquiv.symm (Complex.I • σ) =
      Complex.I • φ.toEquiv.sectionPullbackEquiv.symm σ :=
    Equiv.sectionPullbackEquiv_symm_const_smul _ _ σ
  simp only [sectionComplexLinearPart_apply, operatorPullback_apply, _root_.smul_apply,
    sub_apply, hI]
  -- The scalar actions on the pullback fibre at `x` are those on `V (φ x)`.
  rfl

omit [∀ y, Module ℂ (V y)] in
/-- If `D` takes sections of class `C^(n + 1)` on an open set `s` to forms of class `Cⁿ` there,
with `n + 1 ≤ ∞`, then its transport `φ.operatorPullback D` does the same on `φ ⁻¹' s`. -/
theorem contMDiffCovariantDerivativeOn_operatorPullback [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] {n : ℕ∞ω} (hn : n + 1 ≤ ∞)
    {D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y} {s : Set N} (hs : IsOpen s)
    (hD : ContMDiffCovariantDerivativeOn F n D s) :
    ContMDiffCovariantDerivativeOn (V := PB) F n (φ.operatorPullback D) (φ ⁻¹' s) where
  contMDiff {σ} hσ := by
    have hσ' := (φ.contMDiffOn_sectionPullbackEquiv_iff hn
      (φ.toEquiv.sectionPullbackEquiv.symm σ)).1
      (by simpa only [Equiv.apply_symm_apply] using hσ)
    have hη := hD.contMDiff hσ'
    intro x hx
    exact ((φ.contMDiffAt_formPullback_iff hn _ x).2
      (hη.contMDiffAt (hs.mem_nhds hx))).contMDiffWithinAt

omit [∀ y, Module ℂ (V y)] in
/-- If `D` takes sections of class `C^(n + 1)` to forms of class `Cⁿ`, with `n + 1 ≤ ∞`, then so
does its transport `φ.operatorPullback D`. -/
theorem contMDiffCovariantDerivativeOn_univ_operatorPullback [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] {n : ℕ∞ω} (hn : n + 1 ≤ ∞)
    {D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y}
    (hD : ContMDiffCovariantDerivativeOn F n D univ) :
    ContMDiffCovariantDerivativeOn (V := PB) F n (φ.operatorPullback D) univ := by
  simpa only [preimage_univ] using
    φ.contMDiffCovariantDerivativeOn_operatorPullback hn isOpen_univ hD

end Operators

end Diffeomorph
