/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Smooth
public import TauCeti.Data.Bundle
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Reflection of smooth Cauchy–Riemann operators

Over a smooth anti-pseudoholomorphic base involution, a smooth conjugate-linear lift acts on
sections and on bundle-valued tangent forms. The anti-complex signs on the tangent and on the
coefficient fibre preserve the space of `(0,1)`-forms. Conjugation of an operator by the two
actions preserves the Cauchy–Riemann Leibniz rule. Averaging the complex linear part of a smooth
Cauchy–Riemann operator with its conjugate gives a smooth complex linear operator commuting with
reflection. This is the reflection-and-averaging step of McDuff–Salamon's doubling argument.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C, proof of Theorem C.1.10.
-/

public noncomputable section

open Bundle Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, Module ℂ (V x)]

variable [IsManifold I ∞ M] (j : SmoothAlmostComplexStructure I M)

/-- A smooth reflection on a complex bundle over an almost complex manifold consists of an
anti-pseudoholomorphic base involution and a smooth conjugate-linear involution on the total
space covering it. The fibre maps are indexed by their target points. -/
structure CauchyRiemannReflection (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : M → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] where
  /-- The reflection of the base manifold. -/
  base : M → M
  base_involutive : Involutive base
  contMDiff_base : ContMDiff I I ∞ base
  mfderiv_apply_j (x : M) (v : TangentSpace I x) :
    mfderiv I I base x (j x v) = -(j (base x) (mfderiv I I base x v))
  /-- The fibre map to the fibre at the point indexing it. -/
  fiberMap : ∀ x, V (base x) →L[ℝ] V x
  fiberMap_smul (x : M) (a : ℂ) (e : V (base x)) :
    fiberMap x (a • e) = starRingEnd ℂ a • fiberMap x e
  lift_involutive : Involutive (bundleReflectionMap F base base_involutive fun x ↦ fiberMap x)
  contMDiff_lift : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
    (bundleReflectionMap F base base_involutive fun x ↦ fiberMap x)

namespace CauchyRiemannReflection

variable {j} (R : CauchyRiemannReflection j F V)

/-- The reflected section takes the value at the reflected point and applies the fibre lift. -/
def reflectSection (σ : ∀ x, V x) (x : M) : V x := R.fiberMap x (σ (R.base x))

@[simp]
theorem reflectSection_apply (σ : ∀ x, V x) (x : M) :
    R.reflectSection σ x = R.fiberMap x (σ (R.base x)) :=
  (rfl)

/-- Reflect a tangent form by precomposing with the base differential and applying the fibre
lift to its value. -/
def reflectForm (η : ∀ x, TangentSpace I x →L[ℝ] V x) (x : M) : TangentSpace I x →L[ℝ] V x :=
  (R.fiberMap x).comp ((η (R.base x)).comp (mfderiv I I R.base x))

@[simp]
theorem reflectForm_apply (η : ∀ x, TangentSpace I x →L[ℝ] V x) (x : M)
    (v : TangentSpace I x) :
    R.reflectForm η x v = R.fiberMap x (η (R.base x) (mfderiv I I R.base x v)) := by
  simp [reflectForm]

@[simp]
theorem reflectSection_add (σ σ' : ∀ x, V x) :
    R.reflectSection (σ + σ') = R.reflectSection σ + R.reflectSection σ' := by
  funext x
  exact map_add _ _ _

@[simp]
theorem reflectSection_smul (g : M → ℝ) (σ : ∀ x, V x) :
    R.reflectSection (g • σ) = (g ∘ R.base) • R.reflectSection σ := by
  funext x
  exact map_smul _ _ _

/-- Multiplication of a section by a complex scalar is reflected to its conjugate action. -/
@[simp]
theorem reflectSection_complex_smul (c : ℂ) (σ : ∀ x, V x) :
    R.reflectSection (c • σ) = (starRingEnd ℂ c) • R.reflectSection σ := by
  funext x
  exact R.fiberMap_smul x c (σ (R.base x))

variable [∀ x, IsTopologicalAddGroup (V x)] in
@[simp]
theorem reflectForm_add (η η' : ∀ x, TangentSpace I x →L[ℝ] V x) :
    R.reflectForm (η + η') = R.reflectForm η + R.reflectForm η' := by
  ext x v
  simp only [reflectForm_apply, Pi.add_apply, add_apply, map_add]

variable [∀ x, ContinuousSMul ℝ (V x)] in
@[simp]
theorem reflectForm_smul (g : M → ℝ) (η : ∀ x, TangentSpace I x →L[ℝ] V x) :
    R.reflectForm (g • η) = (g ∘ R.base) • R.reflectForm η := by
  ext x v
  simp only [reflectForm_apply, Pi.smul_apply', smul_apply, Function.comp_apply, map_smul]

/-- The composite of the two fibre lifts is the identity on the total space. -/
theorem mk_fiberMap_fiberMap (x : M) (v : V (R.base (R.base x))) :
    (⟨x, R.fiberMap x (R.fiberMap (R.base x) v)⟩ : TotalSpace F V) =
      ⟨R.base (R.base x), v⟩ := by
  rw [← bundleReflectionMap_mk (F := F) R.base R.base_involutive fun x ↦ R.fiberMap x,
    ← bundleReflectionMap_mk (F := F) R.base R.base_involutive fun x ↦ R.fiberMap x]
  exact R.lift_involutive _

/-- The fibre lifts compose to the identity on the values of a section. -/
theorem fiberMap_fiberMap_apply (σ : ∀ x, V x) (x : M) :
    R.fiberMap x (R.fiberMap (R.base x) (σ (R.base (R.base x)))) = σ x := by
  apply TotalSpace.mk_injective (F := F) x
  rw [R.mk_fiberMap_fiberMap]
  exact congrArg (fun y ↦ (⟨y, σ y⟩ : TotalSpace F V)) (R.base_involutive x)

/-- Reflecting a section twice gives the original section. -/
@[simp]
theorem reflectSection_reflectSection (σ : ∀ x, V x) :
    R.reflectSection (R.reflectSection σ) = σ :=
  funext (R.fiberMap_fiberMap_apply σ)

theorem reflectSection_involutive : Involutive R.reflectSection :=
  R.reflectSection_reflectSection

/-- Reflecting a tangent form twice gives the original form. -/
@[simp]
theorem reflectForm_reflectForm (η : ∀ x, TangentSpace I x →L[ℝ] V x) :
    R.reflectForm (R.reflectForm η) = η := by
  have hbase : R.base ∘ R.base = id := funext R.base_involutive
  have hm := R.contMDiff_base.mdifferentiable (by simp)
  have ht : Involutive (tangentMap I I R.base) := fun p ↦ by
    rw [← tangentMap_comp_at p (hm _) (hm _), hbase, tangentMap_id, id_eq]
  ext x v
  apply TotalSpace.mk_injective (F := F) x
  simp only [reflectForm_apply]
  rw [R.mk_fiberMap_fiberMap]
  have h := congrArg (fun p : TangentBundle I M ↦ (⟨p.proj, η p.proj p.snd⟩ : TotalSpace F V))
    (ht ⟨x, v⟩)
  -- The base point and fibre component of `tangentMap` at `⟨y, w⟩` are `R.base y` and
  -- `mfderiv I I R.base y w`.
  simp only [tangentMap] at h
  exact h

theorem reflectForm_involutive : Involutive R.reflectForm :=
  R.reflectForm_reflectForm

/-- Reflection preserves differentiability of sections at the reflected point. -/
theorem mdifferentiableAt_reflectSection {σ : ∀ x, V x} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) (R.base x)) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% (R.reflectSection σ)) x := by
  have hs := hσ.comp x (R.contMDiff_base.mdifferentiableAt (by simp))
  have h := (R.contMDiff_lift.mdifferentiableAt (by simp)).comp x hs
  rwa [bundleReflectionMap_comp_section] at h

/-- Reflection takes a `C^n` section to a `C^n` section. -/
theorem contMDiff_reflectSection {n : ℕ∞ω} (hn : n ≤ ∞) {σ : ∀ x, V x}
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, F)) n (T% σ)) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) n (T% (R.reflectSection σ)) := by
  have h := (R.contMDiff_lift.of_le hn).comp (hσ.comp (R.contMDiff_base.of_le hn))
  rwa [bundleReflectionMap_comp_section] at h

/-- Reflection preserves type `(0,1)`: a `(0,1)` form at `R.base x` reflects to a `(0,1)` form
at `x`. -/
theorem isZeroOneForm_reflectForm {η : ∀ x, TangentSpace I x →L[ℝ] V x} {x : M}
    (hη : j.IsZeroOneForm (η (R.base x))) : j.IsZeroOneForm (R.reflectForm η x) := by
  rw [SmoothAlmostComplexStructure.isZeroOneForm_iff] at hη ⊢
  intro v
  simp only [reflectForm_apply, R.mfderiv_apply_j, map_neg, hη, neg_neg, R.fiberMap_smul,
    Complex.conj_I, neg_smul]

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]

/-- The real function term in the Cauchy–Riemann Leibniz rule is natural under reflection. -/
theorem reflectForm_dbarSMulRight (g : M → ℝ) (σ : ∀ x, V x) {x : M}
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g (R.base x)) :
    R.reflectForm (j.dbarSMulRight g σ) x =
      j.dbarSMulRight (g ∘ R.base) (R.reflectSection σ) x := by
  ext v
  have hcomp := mvfderiv_comp x hg (R.contMDiff_base.mdifferentiableAt (by simp))
  simp only [reflectForm_apply, SmoothAlmostComplexStructure.dbarSMulRight_apply,
    hcomp, ContinuousLinearMap.comp_apply, R.mfderiv_apply_j, map_add, map_neg, map_smul,
    R.fiberMap_smul, Complex.conj_I, neg_smul, smul_neg, reflectSection_apply]

/-- Conjugation of a section operator by reflection on sections and tangent forms. -/
def reflectOperator (D : (∀ x, V x) → ∀ x, TangentSpace I x →L[ℝ] V x)
    (σ : ∀ x, V x) : ∀ x, TangentSpace I x →L[ℝ] V x :=
  R.reflectForm (D (R.reflectSection σ))

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
@[simp]
theorem reflectOperator_apply
    (D : (∀ x, V x) → ∀ x, TangentSpace I x →L[ℝ] V x) (σ : ∀ x, V x) :
    R.reflectOperator D σ = R.reflectForm (D (R.reflectSection σ)) :=
  (rfl)

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
/-- Conjugating an operator by reflection twice gives the original operator. -/
@[simp]
theorem reflectOperator_reflectOperator (D : (∀ x, V x) → ∀ x, TangentSpace I x →L[ℝ] V x) :
    R.reflectOperator (R.reflectOperator D) = D := by
  funext σ
  simp only [reflectOperator_apply, reflectSection_reflectSection, reflectForm_reflectForm]

variable {D : (∀ x, V x) → ∀ x, TangentSpace I x →L[ℝ] V x}

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
private theorem mdifferentiableAt_reflectSection_base {σ : ∀ x, V x} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% (R.reflectSection σ)) (R.base x) :=
  R.mdifferentiableAt_reflectSection (by rwa [R.base_involutive x])

/-- Reflection conjugation preserves the Cauchy–Riemann rule. -/
theorem isRealCauchyRiemannOperator_reflectOperator (hD : IsRealCauchyRiemannOperator F j D) :
    IsRealCauchyRiemannOperator F j (R.reflectOperator D) where
  isZeroOneForm σ x := R.isZeroOneForm_reflectForm (hD.isZeroOneForm _ _)
  add {σ σ' x} hσ hσ' := by
    ext v
    simp only [reflectOperator_apply, reflectForm_apply, reflectSection_add,
      hD.add (R.mdifferentiableAt_reflectSection_base hσ)
        (R.mdifferentiableAt_reflectSection_base hσ'),
      add_apply, map_add]
  leibniz {σ g x} hσ hg := by
    have hg' : MDifferentiableAt I 𝓘(ℝ, ℝ) g (R.base (R.base x)) := by
      rwa [R.base_involutive x]
    have hτg := hg'.comp (R.base x) (R.contMDiff_base.mdifferentiableAt (by simp))
    have hgg : (g ∘ R.base) ∘ R.base = g := funext fun y ↦ congrArg g (R.base_involutive y)
    have hd := R.reflectForm_dbarSMulRight (g ∘ R.base) (R.reflectSection σ) hτg
    rw [hgg, R.reflectSection_involutive σ] at hd
    ext v
    simp only [reflectOperator_apply, reflectForm_apply, reflectSection_smul,
      hD.leibniz (R.mdifferentiableAt_reflectSection_base hσ) hτg, add_apply,
      smul_apply, map_add, map_smul, Function.comp_apply, R.base_involutive x]
    rw [← hd, reflectForm_apply]

section Smoothness

variable [FiniteDimensional ℝ E] [VectorBundle ℝ F V]

/-- Reflection sends `C^n` tangent forms to `C^n` tangent forms. -/
theorem contMDiff_reflectForm {n : ℕ∞ω} (hn : n + 1 ≤ ∞)
    {η : ∀ x, TangentSpace I x →L[ℝ] V x}
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F) x (η x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F) x (R.reflectForm η x)) := by
  refine (contMDiff_hom_bundle_iff (R.reflectForm η)).2 ?_
  -- As a map on tangent vectors, reflection composes evaluation with the two lifts.
  have hEval := (contMDiff_hom_bundle_iff η).1 hη
  have ht := R.contMDiff_base.contMDiff_tangentMap hn
  have h := (R.contMDiff_lift.of_le (le_self_add.trans hn)).comp (hEval.comp ht)
  refine h.congr fun z ↦ ?_
  simp only [Function.comp_apply, tangentMap, reflectForm_apply]
  exact (bundleReflectionMap_mk R.base R.base_involutive (fun x ↦ R.fiberMap x) z.proj _).symm

/-- Conjugation preserves the property of taking `C^(n + 1)` sections to `C^n` forms. -/
theorem contMDiffCovariantDerivativeOn_reflectOperator {n : ℕ∞ω} (hn : n + 1 ≤ ∞)
    (hD : ContMDiffCovariantDerivativeOn F n D univ) :
    ContMDiffCovariantDerivativeOn F n (R.reflectOperator D) univ where
  contMDiff hσ := contMDiffOn_univ.2 <| R.contMDiff_reflectForm hn <|
    contMDiffOn_univ.1 <| hD.contMDiff <| contMDiffOn_univ.2 <|
      R.contMDiff_reflectSection hn (contMDiffOn_univ.1 hσ)

end Smoothness

variable [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)] in
omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
/-- Reflection conjugates complex scalar multiplication on tangent forms. -/
@[simp]
theorem reflectForm_complex_smul (c : ℂ) (η : ∀ x, TangentSpace I x →L[ℝ] V x) :
    R.reflectForm (c • η) = (starRingEnd ℂ c) • R.reflectForm η := by
  ext x v
  simp only [reflectForm_apply, Pi.smul_apply, smul_apply, R.fiberMap_smul]

section ComplexLinearity

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [VectorBundle ℂ F V]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]

/-- Conjugation by the two reflection actions preserves complex linearity. -/
theorem isComplexLinearOperator_reflectOperator (hD : IsRealCauchyRiemannOperator F j D)
    (hDℂ : IsComplexLinearOperator F D) :
    IsComplexLinearOperator F (R.reflectOperator D) := by
  apply (R.isRealCauchyRiemannOperator_reflectOperator hD).isComplexLinearOperator
  intro σ x hσ
  have hσ' := R.mdifferentiableAt_reflectSection_base hσ
  ext v
  simp only [reflectOperator_apply, reflectForm_apply, reflectSection_complex_smul, Complex.conj_I,
    neg_smul, hD.neg (hσ'.const_smul_section Complex.I), hDℂ.complex_I_smul hσ',
    neg_apply, smul_apply, map_neg, R.fiberMap_smul, neg_neg]

end ComplexLinearity

/-- The average of an operator and its reflection conjugate. -/
def averageOperator (D : (∀ x, V x) → ∀ x, TangentSpace I x →L[ℝ] V x)
    (σ : ∀ x, V x) : ∀ x, TangentSpace I x →L[ℝ] V x :=
  (fun _ : M ↦ (2⁻¹ : ℝ)) • D σ + (fun _ : M ↦ (2⁻¹ : ℝ)) • R.reflectOperator D σ

@[simp]
theorem averageOperator_apply
    (D : (∀ x, V x) → ∀ x, TangentSpace I x →L[ℝ] V x) (σ : ∀ x, V x) (x : M) :
    R.averageOperator D σ x = (2⁻¹ : ℝ) • D σ x + (2⁻¹ : ℝ) • R.reflectOperator D σ x :=
  (rfl)

/-- The average as a sum of sections scaled by the constant weight `2⁻¹`. -/
theorem averageOperator_def (D : (∀ x, V x) → ∀ x, TangentSpace I x →L[ℝ] V x) :
    R.averageOperator D = fun σ ↦
      (fun _ : M ↦ (2⁻¹ : ℝ)) • D σ + (fun _ : M ↦ (2⁻¹ : ℝ)) • R.reflectOperator D σ :=
  (rfl)

/-- The average intertwines the reflection actions on sections and forms. -/
theorem reflectForm_averageOperator (σ : ∀ x, V x) :
    R.reflectForm (R.averageOperator D σ) = R.averageOperator D (R.reflectSection σ) := by
  simp only [averageOperator_def, reflectForm_add, reflectForm_smul, reflectOperator_apply,
    reflectForm_reflectForm, reflectSection_reflectSection, Function.comp_def]
  exact add_comm _ _

/-- The average of a real Cauchy–Riemann operator and its reflection is a real Cauchy–Riemann
operator. -/
theorem isRealCauchyRiemannOperator_averageOperator [∀ x, IsScalarTower ℝ ℂ (V x)]
    (hD : IsRealCauchyRiemannOperator F j D) :
    IsRealCauchyRiemannOperator F j (R.averageOperator D) := by
  rw [show R.averageOperator D = _ from funext₂ (R.averageOperator_apply D)]
  exact hD.smul_add_smul (R.isRealCauchyRiemannOperator_reflectOperator hD)
    (fun _ ↦ 2⁻¹) (fun _ ↦ 2⁻¹) fun _ ↦ by norm_num

/-- The average of a complex-linear Cauchy–Riemann operator is complex linear. -/
theorem isComplexLinearOperator_averageOperator
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [VectorBundle ℂ F V]
    [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
    (hD : IsRealCauchyRiemannOperator F j D) (hDℂ : IsComplexLinearOperator F D) :
    IsComplexLinearOperator F (R.averageOperator D) := by
  rw [show R.averageOperator D = _ from funext₂ (R.averageOperator_apply D)]
  exact IsComplexLinearOperator.smul_add_smul (F := F) (V := V) hDℂ
    (R.isComplexLinearOperator_reflectOperator hD hDℂ)
    (S := fun _ ↦ ℝ) (fun _ ↦ 2⁻¹) (fun _ ↦ 2⁻¹)

/-- Averaging preserves the regularity of the original operator on global sections. -/
theorem contMDiffCovariantDerivativeOn_averageOperator
    [FiniteDimensional ℝ E] [VectorBundle ℝ F V]
    {n : ℕ∞ω} (hn : n + 1 ≤ ∞) (hD : ContMDiffCovariantDerivativeOn F n D univ) :
    ContMDiffCovariantDerivativeOn F n (R.averageOperator D) univ := by
  have h := hD.affine_combination (f := fun _ ↦ (2⁻¹ : ℝ)) contMDiffOn_const
    (R.contMDiffCovariantDerivativeOn_reflectOperator hn hD)
  have hw : (1 : M → ℝ) - (fun _ ↦ (2⁻¹ : ℝ)) = fun _ ↦ 2⁻¹ := by
    funext
    norm_num
  rw [hw] at h
  rw [averageOperator_def]
  exact h

/-- If a real Cauchy–Riemann operator taking `C^(n + 1)` sections to `C^n` forms exists, then
there is a complex linear real Cauchy–Riemann operator with the same regularity that commutes
with reflection. The case `n = ∞` is smooth. -/
theorem exists_reflectionInvariant_complexLinear
    [FiniteDimensional ℝ E] [T2Space M] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]
    [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
    {n : ℕ∞ω} (hn : n + 1 ≤ ∞) (hD : IsRealCauchyRiemannOperator F j D)
    (hDs : ContMDiffCovariantDerivativeOn F n D univ) :
    ∃ D', IsRealCauchyRiemannOperator F j D' ∧ IsComplexLinearOperator F D' ∧
      Nonempty (ContMDiffCovariantDerivativeOn F n D' univ) ∧
      ∀ σ, R.reflectForm (D' σ) = D' (R.reflectSection σ) := by
  have hD₀ := hD.isRealCauchyRiemannOperator_sectionComplexLinearPart
  refine ⟨R.averageOperator (sectionComplexLinearPart D),
    R.isRealCauchyRiemannOperator_averageOperator hD₀,
    R.isComplexLinearOperator_averageOperator hD₀
      hD.isComplexLinearOperator_sectionComplexLinearPart,
    ⟨R.contMDiffCovariantDerivativeOn_averageOperator hn
      (contMDiffCovariantDerivativeOn_sectionComplexLinearPart hn hDs)⟩,
    R.reflectForm_averageOperator⟩

end CauchyRiemannReflection

end TauCeti
