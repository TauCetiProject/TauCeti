/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.Geometry.Hodge.WeightOne.RiemannForm.Basic
public import TauCeti.NumberTheory.NumberField.CMField.HermitianLine.Basic
public import TauCeti.NumberTheory.NumberField.CMType.LatticeComplexStructure
import TauCeti.LinearAlgebra.SesquilinearForm.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.NumberTheory.NumberField.CMField.HermitianLine.SkewCMLine
import TauCeti.NumberTheory.NumberField.CMType.PolarizedLattice

/-!
# The trace polarization of a skew-hermitian line

Let `K` be a CM field and `(X, b)` a skew-hermitian line over `𝓞 K`, with values in the inverse
different `𝔡⁻¹`. The *trace form* `E(x, y) = -Tr_{K/ℚ} (b x y)` is an integral bilinear form on
`X`. It is alternating and perfect, and multiplication by `a` is adjoint to multiplication by
`conj a`. The form `b` can be recovered from `E`: skew-hermitian perfect pairings `X × X → 𝔡⁻¹`
correspond to perfect alternating forms `X × X → ℤ` with this adjunction.

Let `J` be the complex structure on `ℝ ⊗[ℤ] X` defined by the CM type of `(X, b)`. Then `E` is a
Riemann form for `J`, that is, `H(x, y) = E(J x, y) + i E(x, y)` is a positive definite Hermitian
form. In a linear coordinate `X ⊆ K` in which `b x y = δ x conj y`, this says that
`Im τ(δ) > 0` for every `τ` in the CM type.

## Main definitions

* `TauCeti.NumberField.IsCMField.SkewHermitianCMLine.traceForm`: the trace form `E = -Tr b`.
* `TauCeti.NumberField.IsCMField.SkewHermitianCMLine.complexStructure`: the complex structure of the
  CM type of a skew-hermitian line.
* `TauCeti.NumberField.IsCMField.SkewHermitianCMLine.pairingOfTraceForm`: the pairing into the
  inverse different with a given trace form.
* `TauCeti.NumberField.IsCMField.SkewHermitianCMLine.ofTraceForm`: the skew-hermitian line with a
  given trace form.

## Main results

* `TauCeti.NumberField.IsCMField.SkewHermitianCMLine.isPerfPair_traceForm`: the trace form is
  perfect.
* `TauCeti.NumberField.IsCMField.SkewHermitianCMLine.isRiemannForm_traceForm`: the trace form is a
  Riemann form for the complex structure of the CM type.
* `TauCeti.NumberField.IsCMField.SkewHermitianCMLine.eq_complexStructure`: this is the only complex
  structure commuting with `𝓞 K` for which the trace form is a Riemann form.
* `TauCeti.NumberField.IsCMField.SkewHermitianCMLine.traceForm_actionObj_tmul_tmul` and
  `TauCeti.NumberField.IsCMField.SkewHermitianCMLine.isComplexLinearMap_tmul`: the trace form and,
  for a totally positive hermitian line `X`, the complex structure of `X ⊗ Y`.
* `TauCeti.NumberField.IsCMField.SkewHermitianCMLine.isComplexLinearMap_ofUnit_neg_one_tmul`:
  tensoring with `(𝓞 K, -1)` gives the opposite complex structure.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*,
  Invent. Math. 230 (2022), §4.3.
* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §4.1.
-/

public section

open CategoryTheory Module MonoidalCategory NumberField
open scoped MonoidalLeftAction TensorProduct ComplexConjugate

universe u

namespace TauCeti.NumberField.IsCMField

open _root_.NumberField.IsCMField

variable {K : Type u} [Field K] [NumberField K] [IsCMField K]

namespace SkewHermitianCMLine

section TraceForm

variable (X : SkewHermitianCMLine K)

/-- The trace form `E(x, y) = -Tr_{K/ℚ} (b x y)` of a skew-hermitian line `(X, b)`. -/
noncomputable def traceForm : LinearMap.BilinForm ℤ X :=
  LinearMap.mk₂ ℤ (fun x y ↦ -traceInverseDifferent K (X.form x y))
    (fun _ _ _ ↦ by simp [add_comm]) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp [add_comm]) (fun _ _ _ ↦ by simp)

theorem traceForm_apply (x y : X) :
    X.traceForm x y = -traceInverseDifferent K (X.form x y) :=
  (rfl)

/-- The trace form as a rational number. -/
theorem coe_traceForm_apply (x y : X) :
    (X.traceForm x y : ℚ) = -Algebra.trace ℚ K (X.form x y : K) := by
  simp [traceForm_apply]

/-- For the trace form, multiplication by `a` is adjoint to multiplication by `conj a`. -/
theorem traceForm_smul_left (a : 𝓞 K) (x y : X) :
    X.traceForm (a • x) y = X.traceForm x (star a • y) := by
  simp [traceForm_apply, starRingEnd_apply]

theorem traceForm_smul_right (a : 𝓞 K) (x y : X) :
    X.traceForm x (a • y) = X.traceForm (star a • x) y := by
  rw [traceForm_smul_left, star_star]

/-- The trace form of a skew-hermitian line is alternating. -/
theorem isAlt_traceForm : X.traceForm.IsAlt := fun x ↦ by
  have h := congrArg (traceInverseDifferent K) (X.form_swap x x)
  rw [LinearMap.neg_apply, map_neg, traceInverseDifferent_conjInverseDifferent] at h
  rw [traceForm_apply]
  lia

/-- **The trace form of a skew-hermitian line is perfect.** -/
instance isPerfPair_traceForm : X.traceForm.IsPerfPair := by
  have hflip : Function.Bijective (LinearMap.flip X.traceForm) := by
    -- `E · y` is the composite of `-b · y` with the trace on the inverse different.
    have h : (LinearMap.flip X.traceForm : X → X →ₗ[ℤ] ℤ) =
        (LinearEquiv.neg ℤ) ∘ ((traceInverseDifferent K).homTransferEquiv
          (bijective_smulPairing_traceInverseDifferent K)) ∘ X.form.flip :=
      funext fun y ↦ LinearMap.ext fun x ↦ by simp [traceForm_apply]
    rw [h]
    exact (LinearEquiv.neg ℤ).bijective.comp
      ((LinearEquiv.bijective _).comp X.bijective_flip_form)
  refine ⟨?_, hflip⟩
  have h : (X.traceForm : X → X →ₗ[ℤ] ℤ) = (LinearEquiv.neg ℤ) ∘ LinearMap.flip X.traceForm :=
    funext fun x ↦ LinearMap.ext fun y ↦ (LinearMap.IsAlt.neg X.isAlt_traceForm y x).symm
  rw [h]
  exact (LinearEquiv.neg ℤ).bijective.comp hflip

variable {X}

/-- A linear map between skew-hermitian lines preserves the pairings as soon as it preserves the
trace forms. -/
theorem form_apply_apply_of_traceForm {Y : SkewHermitianCMLine K} (f : X →ₗ[𝓞 K] Y)
    (h : ∀ x y, Y.traceForm (f x) (f y) = X.traceForm x y) (x y : X) :
    Y.form (f x) (f y) = X.form x y :=
  inverseDifferent_ext fun a ↦ by
    simpa [traceForm_apply] using h (a • x) y

/-- Isometries of skew-hermitian lines preserve the trace forms. -/
@[simp]
theorem traceForm_hom_apply_apply {Y : SkewHermitianCMLine K} (f : X ⟶ Y) (x y : X) :
    Y.traceForm (f.toLinearEquiv x) (f.toLinearEquiv y) = X.traceForm x y := by
  rw [traceForm_apply, traceForm_apply, HermitianLine.Hom.form_map]

end TraceForm

section OfTraceForm

variable {V : Type u} [AddCommGroup V] [Module (𝓞 K) V]

/-- The pairing with values in the inverse different whose trace form is a given integral form for
which multiplication by `a` is adjoint to multiplication by `conj a`. -/
noncomputable def pairingOfTraceForm (E : LinearMap.BilinForm ℤ V)
    (hE : ∀ (a : 𝓞 K) x y, E (a • x) y = E x (star a • y)) :
    V →ₗ[𝓞 K] V →ₗ⋆[𝓞 K] inverseDifferent K :=
  let T := (traceInverseDifferent K).homTransferEquiv (M := V)
    (bijective_smulPairing_traceInverseDifferent K)
  LinearMap.mk₂'ₛₗ _ _ (fun x y ↦ T.symm (-LinearMap.flip E y) x)
    (fun _ _ _ ↦ map_add _ _ _) (fun _ _ _ ↦ map_smul _ _ _)
    (fun _ _ _ ↦ by simp only [map_add, neg_add, LinearMap.add_apply])
    (fun a x y ↦ inverseDifferent_ext fun c ↦ by
      simp only [T, starRingEnd_apply, smul_smul, LinearMap.apply_smul_homTransferEquiv_symm_apply,
        LinearMap.neg_apply, LinearMap.flip_apply]
      rw [mul_comm, mul_smul, hE (star a), star_star])

/-- The pairing with trace form `E` is `b · y = T⁻¹ (-E · y)`, where `T` is composition with the
trace on the inverse different. -/
theorem pairingOfTraceForm_apply (E : LinearMap.BilinForm ℤ V)
    (hE : ∀ (a : 𝓞 K) x y, E (a • x) y = E x (star a • y)) (x y : V) :
    pairingOfTraceForm E hE x y =
      ((traceInverseDifferent K).homTransferEquiv
        (bijective_smulPairing_traceInverseDifferent K)).symm (-LinearMap.flip E y) x :=
  (rfl)

/-- The defining property of the pairing with a given trace form. -/
@[simp]
theorem traceInverseDifferent_smul_pairingOfTraceForm (E : LinearMap.BilinForm ℤ V)
    (hE : ∀ (a : 𝓞 K) x y, E (a • x) y = E x (star a • y)) (a : 𝓞 K) (x y : V) :
    traceInverseDifferent K (a • pairingOfTraceForm E hE x y) = -E (a • x) y := by
  rw [pairingOfTraceForm_apply, LinearMap.apply_smul_homTransferEquiv_symm_apply,
    LinearMap.neg_apply, LinearMap.flip_apply]

/-- The trace of the pairing with trace form `E` is `-E`. -/
@[simp]
theorem traceInverseDifferent_pairingOfTraceForm (E : LinearMap.BilinForm ℤ V)
    (hE : ∀ (a : 𝓞 K) x y, E (a • x) y = E x (star a • y)) (x y : V) :
    traceInverseDifferent K (pairingOfTraceForm E hE x y) = -E x y := by
  simpa using traceInverseDifferent_smul_pairingOfTraceForm E hE 1 x y

private theorem pairingOfTraceForm_swap (E : LinearMap.BilinForm ℤ V)
    (hE : ∀ (a : 𝓞 K) x y, E (a • x) y = E x (star a • y)) (hA : E.IsAlt) (x y : V) :
    pairingOfTraceForm E hE y x = (-conjInverseDifferent K) (pairingOfTraceForm E hE x y) :=
  inverseDifferent_ext fun a ↦ by
    have h : a • (-conjInverseDifferent K) (pairingOfTraceForm E hE x y) =
        -conjInverseDifferent K (star a • pairingOfTraceForm E hE x y) := by
      simp [starRingEnd_apply]
    rw [h, map_neg, traceInverseDifferent_conjInverseDifferent,
      traceInverseDifferent_smul_pairingOfTraceForm, traceInverseDifferent_smul_pairingOfTraceForm,
      neg_neg, LinearMap.IsAlt.neg hA, hE, star_star]

private theorem bijective_pairingOfTraceForm (E : LinearMap.BilinForm ℤ V) [E.IsPerfPair]
    (hE : ∀ (a : 𝓞 K) x y, E (a • x) y = E x (star a • y)) (hA : E.IsAlt) :
    Function.Bijective (pairingOfTraceForm E hE) := by
  rw [← LinearMap.bijective_flip_iff_of_apply_swap
    (LinearEquiv.ofInvolutive (-conjInverseDifferent K) fun x ↦ by ext; simp)
    (pairingOfTraceForm_swap E hE hA)]
  -- The flip of the pairing is `y ↦ T⁻¹ (-E · y)`, where `T` is composition with the trace on the
  -- inverse different.
  have h : ((pairingOfTraceForm E hE).flip : V → V →ₗ[𝓞 K] inverseDifferent K) =
      ((traceInverseDifferent K).homTransferEquiv
        (bijective_smulPairing_traceInverseDifferent K)).symm ∘ (LinearEquiv.neg ℤ) ∘
          LinearMap.flip E :=
    funext fun y ↦ LinearMap.ext fun x ↦ by
      rw [LinearMap.flip_apply, pairingOfTraceForm_apply, Function.comp_apply, Function.comp_apply,
        LinearEquiv.neg_apply]
  rw [h]
  exact (LinearEquiv.bijective _).comp
    ((LinearEquiv.neg ℤ).bijective.comp (LinearMap.IsPerfPair.bijective_right E))

/-- The skew-hermitian line whose trace form is a given perfect alternating integral form `E` on an
invertible `𝓞 K`-module, for which multiplication by `a` is adjoint to multiplication by
`conj a`. -/
noncomputable abbrev ofTraceForm [Module.Invertible (𝓞 K) V] (E : LinearMap.BilinForm ℤ V)
    [E.IsPerfPair] (hA : E.IsAlt) (hE : ∀ (a : 𝓞 K) x y, E (a • x) y = E x (star a • y)) :
    SkewHermitianCMLine K where
  carrier := V
  form := pairingOfTraceForm E hE
  -- In tactic mode, since the lemmas are private and this definition is exposed.
  form_swap := by exact pairingOfTraceForm_swap E hE hA
  bijective_form := by exact bijective_pairingOfTraceForm E hE hA

/-- The trace form of `TauCeti.NumberField.IsCMField.SkewHermitianCMLine.ofTraceForm E` is `E`. -/
@[simp]
theorem traceForm_ofTraceForm [Module.Invertible (𝓞 K) V] (E : LinearMap.BilinForm ℤ V)
    [E.IsPerfPair] (hA : E.IsAlt) (hE : ∀ (a : 𝓞 K) x y, E (a • x) y = E x (star a • y)) :
    (ofTraceForm E hA hE).traceForm = E := by
  refine LinearMap.ext₂ fun x y ↦ ?_
  rw [traceForm_apply, traceInverseDifferent_pairingOfTraceForm, neg_neg]

end OfTraceForm

section RiemannForm

variable (X : SkewHermitianCMLine K)

/-- The complex structure on the realification of a skew-hermitian line defined by its CM type. -/
noncomputable def complexStructure : AlmostComplexStructure (Hodge.Realification X) :=
  X.cmType.latticeComplexStructure (𝓞 K) X

theorem complexStructure_def :
    X.complexStructure = X.cmType.latticeComplexStructure (𝓞 K) X :=
  (rfl)

/-- The complex structure of a skew-hermitian line commutes with the action of `𝓞 K`. -/
theorem commute_complexStructure (a : 𝓞 K) :
    Commute X.complexStructure.toLinearMap (baseChangeToModuleEnd ℤ ℝ (𝓞 K) X a) := by
  rw [complexStructure_def]
  exact X.cmType.commute_latticeComplexStructure_baseChangeToModuleEnd (𝓞 K) X a

/-- **The trace form of a skew-hermitian line is a Riemann form** for the complex structure of its
CM type. -/
theorem isRiemannForm_traceForm : X.complexStructure.IsRiemannForm X.traceForm := by
  obtain ⟨φ, δ, hφ, -, hpos, hform⟩ := X.exists_coe_form_eq_mul_mul_complexConj
  have hstar (τ : K →+* ℂ) (x : K) : τ (star x) = conj (τ x) := by
    rw [star_eq_complexConj, complexEmbedding_complexConj]
  -- The linear coordinate `ψ : ℝ ⊗ X → ℝ ⊗ K` carries the trace form to `-E_δ` and the complex
  -- structure to multiplication by `i`.
  let ε := TensorProduct.equivOfCompatibleSMul ℚ ℤ ℝ ℝ K
  let ψ : Hodge.Realification X →ₗ[ℝ] ℝ ⊗[ℚ] K :=
    ε.toLinearMap ∘ₗ (φ.restrictScalars ℤ).baseChange ℝ
  have hψ : Function.Injective ψ := ε.injective.comp <| by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap (φ.restrictScalars ℤ) hφ
  have hψJ (u) : ψ (X.complexStructure u) = X.cmType.complexScalarHom Complex.I * ψ u := by
    have h := (isComplexLinearMap_iff_apply _ _ _).1
      (X.cmType.isComplexLinearMap_latticeComplexStructure φ) u
    rw [CMType.latticeComplexStructure_toLinearMap (O := 𝓞 K) (M := K)] at h
    rw [complexStructure_def]
    exact (congrArg ε h).trans
      (X.cmType.equivOfCompatibleSMul_latticeScalarHom (O := 𝓞 K) Complex.I _)
  have hE (u v) :
      X.traceForm.baseChange ℝ u v = -(traceRiemannForm δ).baseChange ℝ (ψ u) (ψ v) := by
    induction u with
    | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu', neg_add]
    | tmul r x =>
      induction v with
      | add v v' hv hv' => simp only [map_add, hv, hv', neg_add]
      | tmul s y =>
        have h := congrArg ((↑) : ℚ → ℝ) (X.coe_traceForm_apply x y)
        rw [hform] at h
        push_cast at h
        simp [ψ, ε, star_eq_complexConj, h, Rat.smul_def]
  refine ⟨X.isAlt_traceForm, fun u v ↦ ?_, fun u hu ↦ ?_⟩
  · rw [hE, hE, hψJ, hψJ, X.cmType.baseChange_traceRiemannForm_complexScalarHom_mul_mul hstar,
      Complex.normSq_I, one_mul]
  · have h := (X.cmType.forall_pos_baseChange_traceRiemannForm_iff hstar δ).2 hpos (ψ u)
      ((map_ne_zero_iff ψ hψ).2 hu)
    have hneg := LinearMap.IsAlt.neg (X.isAlt_traceForm.baseChange (A := ℝ)) u
      (X.complexStructure u)
    rwa [← hneg, hE, neg_neg, hψJ]

/-- **Uniqueness of the complex structure.** The complex structure defined by the CM type is the
only one which commutes with the action of `𝓞 K` and for which the trace form is a Riemann form. -/
theorem eq_complexStructure {J : AlmostComplexStructure (Hodge.Realification X)}
    (hJ : ∀ a : 𝓞 K, Commute J.toLinearMap (baseChangeToModuleEnd ℤ ℝ (𝓞 K) X a))
    (h : J.IsRiemannForm X.traceForm) : J = X.complexStructure :=
  h.eq_of_commute X.isRiemannForm_traceForm <| by
    rw [complexStructure_def]
    exact X.cmType.commute_latticeComplexStructure hJ

end RiemannForm

section Tensor

variable (X : HermitianCMLine K) (Y : SkewHermitianCMLine K)

/-- The trace form of the tensor product of a hermitian line `(X, h)` with a skew-hermitian line
`Y`: `E(x ⊗ y, x' ⊗ y') = E_Y(h(x, x') y, y')`. -/
theorem traceForm_actionObj_tmul_tmul (x x' : X) (y y' : Y) :
    traceForm (X ⊙ₗ Y) (x ⊗ₜ y) (x' ⊗ₜ y') = Y.traceForm (X.form x x' • y) y' := by
  rw [traceForm_apply, ScalarHermitianLine.actionObj_form_tmul_tmul, traceForm_apply,
    LinearMap.map_smul₂]

variable {X} in
/-- For a totally positive hermitian line `X`, the maps `y ↦ x ⊗ y` from `Y` to `X ⊗ Y` are complex
linear. -/
theorem isComplexLinearMap_tmul (hX : ∀ τ, X.IsPositiveAt τ) (x : X) :
    IsComplexLinearMap Y.complexStructure (complexStructure (X ⊙ₗ Y))
      (((TensorProduct.mk (𝓞 K) X Y x).restrictScalars ℤ).baseChange ℝ) := by
  rw [complexStructure_def, complexStructure_def, cmType_actionObj_of_forall_isPositiveAt hX]
  exact Y.cmType.isComplexLinearMap_latticeComplexStructure (TensorProduct.mk (𝓞 K) X Y x)

/-- Tensoring with the hermitian line `(𝓞 K, -1)` replaces the trace form by its negative. -/
theorem traceForm_ofUnit_neg_one_actionObj_one_tmul (y y' : Y) :
    traceForm (ScalarHermitianLine.ofUnit (-1 : (𝓞 K)ˣ) (by simp) ⊙ₗ Y)
      ((1 : 𝓞 K) ⊗ₜ y) ((1 : 𝓞 K) ⊗ₜ y') = -Y.traceForm y y' := by
  rw [traceForm_actionObj_tmul_tmul]
  simp

/-- Tensoring with the hermitian line `(𝓞 K, -1)` replaces the complex structure by its negative:
the maps `y ↦ a ⊗ y` are complex linear for the opposite complex structure on `Y`. -/
theorem isComplexLinearMap_ofUnit_neg_one_tmul (a : 𝓞 K) :
    IsComplexLinearMap (-Y.complexStructure)
      (complexStructure (ScalarHermitianLine.ofUnit (-1 : (𝓞 K)ˣ) (by simp) ⊙ₗ Y))
      (((TensorProduct.mk (𝓞 K) (𝓞 K) Y a).restrictScalars ℤ).baseChange ℝ) := by
  rw [complexStructure_def, complexStructure_def, cmType_ofUnit_neg_one_actionObj,
    ← CMType.latticeComplexStructure_star]
  exact (star Y.cmType).isComplexLinearMap_latticeComplexStructure
    (TensorProduct.mk (𝓞 K) (𝓞 K) Y a)

end Tensor

end SkewHermitianCMLine

end TauCeti.NumberField.IsCMField
