/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Translation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Pullback of Appell–Humbert data

Precomposing a theta function with a continuous complex linear map pulls back its form and
semicharacter. The twisted translations are natural for this pullback. If the form scales by a
natural number and the map intertwines the endomorphisms defining the canonical semicharacters,
then the pulled-back datum is the corresponding multiple of the source datum.

This is the factor-of-automorphy description of pullback on complex tori (Birkenhake–Lange,
*Complex Abelian Varieties*, Chapter 2).
-/

public section

open Complex
open scoped Real

namespace TauCeti.AppellHumbertData

variable {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]
  {L : Submodule ℤ V} {M : Submodule ℤ W} {K : Submodule ℤ U}

/-- Pull back the form in both arguments and the semicharacter along the induced map of periods. -/
noncomputable def pullback (D : AppellHumbertData M) (A : V →L[ℂ] W)
    (hA : Set.MapsTo A L M) : AppellHumbertData L where
  form := D.form.pullbackForm A
  re_form_comm u v := by
    simpa only [ContinuousLinearMap.pullbackForm_apply] using D.re_form_comm (A u) (A v)
  semichar l := D.semichar ⟨A l, hA l.property⟩
  semichar_add_eq_circleExp_mul_mul l m := by
    have hlm : (⟨A (l + m : L), hA (l + m).property⟩ : M) =
        ⟨A l, hA l.property⟩ + ⟨A m, hA m.property⟩ := Subtype.ext (A.map_add l m)
    rw [hlm, ContinuousLinearMap.pullbackForm_apply, ContinuousLinearMap.pullbackForm_apply]
    exact D.semichar_add_eq_circleExp_mul_mul ⟨A l, hA l.property⟩ ⟨A m, hA m.property⟩

/-- The form of the pulled-back datum is the pullback of its form. -/
theorem form_pullback (D : AppellHumbertData M) (A : V →L[ℂ] W) (hA : Set.MapsTo A L M) :
    (D.pullback A hA).form = D.form.pullbackForm A := (rfl)

/-- The pullback form is obtained by applying the map to both arguments. -/
@[simp]
theorem form_pullback_apply (D : AppellHumbertData M) (A : V →L[ℂ] W)
    (hA : Set.MapsTo A L M) (u v : V) : (D.pullback A hA).form u v = D.form (A u) (A v) := by
  rw [form_pullback, ContinuousLinearMap.pullbackForm_apply]

/-- The pullback semicharacter evaluates the original semicharacter on the image period. -/
@[simp]
theorem semichar_pullback (D : AppellHumbertData M) (A : V →L[ℂ] W)
    (hA : Set.MapsTo A L M) (l : L) :
    (D.pullback A hA).semichar l = D.semichar ⟨A l, hA l.property⟩ := (rfl)

/-- The Riemann form of the pullback is the pullback of the Riemann form. -/
@[simp]
theorem riemannForm_pullback_apply (D : AppellHumbertData M) (A : V →L[ℂ] W)
    (hA : Set.MapsTo A L M) (u v : V) :
    (D.pullback A hA).riemannForm u v = D.riemannForm (A u) (A v) := by
  simpa only [riemannForm_eq_form_riemannForm, form_pullback] using
    D.form.riemannForm_pullbackForm A u v

/-- The factor of automorphy pulls back in the period and in the argument. -/
@[simp]
theorem factor_pullback (D : AppellHumbertData M) (A : V →L[ℂ] W)
    (hA : Set.MapsTo A L M) (l : L) (z : V) :
    (D.pullback A hA).factor l z = D.factor ⟨A l, hA l.property⟩ (A z) := by
  simp [factor_def]

/-- Pullback along the identity leaves the datum unchanged. -/
@[simp]
theorem pullback_id (D : AppellHumbertData L) :
    D.pullback (ContinuousLinearMap.id ℂ V) (by
      intro x hx
      rwa [ContinuousLinearMap.id_apply]) = D := by
  apply AppellHumbertData.ext
  · rw [form_pullback, ContinuousLinearMap.pullbackForm_id]
  · funext l
    simp only [semichar_pullback, ContinuousLinearMap.id_apply, Subtype.coe_eta]

/-- Successive pullbacks agree with pullback along the composite map. -/
@[simp]
theorem pullback_pullback (D : AppellHumbertData K) (B : W →L[ℂ] U) (hB : Set.MapsTo B M K)
    (A : V →L[ℂ] W) (hA : Set.MapsTo A L M) :
    (D.pullback B hB).pullback A hA = D.pullback (B.comp A)
      (by simpa only [ContinuousLinearMap.coe_comp] using hB.comp hA) := by
  apply AppellHumbertData.ext
  · simp only [form_pullback, ContinuousLinearMap.pullbackForm_comp]
  · funext l
    simp only [semichar_pullback, ContinuousLinearMap.comp_apply]

/-- Pullback preserves the zero datum. -/
@[simp]
theorem pullback_zero (A : V →L[ℂ] W) (hA : Set.MapsTo A L M) :
    (0 : AppellHumbertData M).pullback A hA = 0 := by
  apply AppellHumbertData.ext
  · simp only [form_pullback, form_zero, ContinuousLinearMap.pullbackForm_zero]
  · funext l
    simp

/-- Pullback preserves addition of data. -/
@[simp]
theorem pullback_add (D D' : AppellHumbertData M) (A : V →L[ℂ] W)
    (hA : Set.MapsTo A L M) : (D + D').pullback A hA = D.pullback A hA + D'.pullback A hA := by
  apply AppellHumbertData.ext
  · simp only [form_pullback, form_add, ContinuousLinearMap.pullbackForm_add]
  · funext l
    simp

/-- Pullback along a fixed period-preserving map as an additive homomorphism of data. -/
noncomputable def pullbackAddHom (A : V →L[ℂ] W) (hA : Set.MapsTo A L M) :
    AppellHumbertData M →+ AppellHumbertData L where
  toFun D := D.pullback A hA
  map_zero' := pullback_zero A hA
  map_add' D D' := pullback_add D D' A hA

/-- The additive homomorphism evaluates to the pullback of the datum. -/
@[simp]
theorem pullbackAddHom_apply (A : V →L[ℂ] W) (hA : Set.MapsTo A L M)
    (D : AppellHumbertData M) : pullbackAddHom A hA D = D.pullback A hA := (rfl)

/-- Pullback commutes with negation of the datum. -/
@[simp]
theorem pullback_neg (D : AppellHumbertData M) (A : V →L[ℂ] W)
    (hA : Set.MapsTo A L M) : (-D).pullback A hA = -D.pullback A hA := by
  simpa only [pullbackAddHom_apply] using (pullbackAddHom A hA).map_neg D

/-- Pullback preserves subtraction of data. -/
@[simp]
theorem pullback_sub (D D' : AppellHumbertData M) (A : V →L[ℂ] W)
    (hA : Set.MapsTo A L M) : (D - D').pullback A hA = D.pullback A hA - D'.pullback A hA := by
  simpa only [pullbackAddHom_apply] using (pullbackAddHom A hA).map_sub D D'

/-- Pullback commutes with taking a natural multiple of the datum. -/
@[simp]
theorem pullback_nsmul (D : AppellHumbertData M) (A : V →L[ℂ] W)
    (hA : Set.MapsTo A L M) (n : ℕ) : (n • D).pullback A hA = n • D.pullback A hA := by
  simpa only [pullbackAddHom_apply] using (pullbackAddHom A hA).map_nsmul n D

/-- Pullback commutes with taking an integer multiple of the datum. -/
@[simp]
theorem pullback_zsmul (D : AppellHumbertData M) (A : V →L[ℂ] W)
    (hA : Set.MapsTo A L M) (n : ℤ) : (n • D).pullback A hA = n • D.pullback A hA := by
  simpa only [pullbackAddHom_apply] using (pullbackAddHom A hA).map_zsmul n D

/-- Precomposing a theta function produces a theta function of the pulled-back datum. -/
theorem comp_mem_thetaSpace_pullback {D : AppellHumbertData M} {f : W → ℂ}
    (hf : f ∈ D.thetaSpace) (A : V →L[ℂ] W) (hA : Set.MapsTo A L M) :
    f ∘ A ∈ (D.pullback A hA).thetaSpace := by
  refine (mem_thetaSpace_iff _).mpr ⟨(differentiable_of_mem_thetaSpace hf).comp A.differentiable,
    fun l z ↦ ?_⟩
  simpa only [Function.comp_apply, map_add, factor_pullback] using
    apply_add_of_mem_thetaSpace hf ⟨A l, hA l.property⟩ (A z)

/-- Twisted translation by `u` on a pulled-back function is pullback of translation by `A u`. -/
theorem twistedTranslate_pullback_comp (D : AppellHumbertData M) (A : V →L[ℂ] W)
    (hA : Set.MapsTo A L M) (u : V) (f : W → ℂ) :
    (D.pullback A hA).twistedTranslate u (f ∘ A) = (D.twistedTranslate (A u) f) ∘ A := by
  funext z
  simp [twistedTranslate_apply, map_add]

/-- A translated theta function still pulls back to the original pulled-back datum if the
translation character is trivial on the image of the source periods. -/
theorem comp_twistedTranslate_mem_thetaSpace_pullback {D : AppellHumbertData M} {f : W → ℂ}
    (hf : f ∈ D.thetaSpace) (A : V →L[ℂ] W) (hA : Set.MapsTo A L M) (u : W)
    (hu : ∀ l : L, ∃ n : ℤ, D.riemannForm u (A l) = n) :
    (D.twistedTranslate u f) ∘ A ∈ (D.pullback A hA).thetaSpace := by
  have ht := comp_mem_thetaSpace_pullback (twistedTranslate_mem_thetaSpace hf u) A hA
  refine (mem_thetaSpace_iff _).mpr ⟨differentiable_of_mem_thetaSpace ht, fun l z ↦ ?_⟩
  obtain ⟨n, hn⟩ := hu l
  simpa only [factor_pullback, factor_add, factor_ofAddChar, riemannChar_apply, hn,
    Circle.exp_two_pi_mul_int, Circle.coe_one, mul_one] using apply_add_of_mem_thetaSpace ht l z

/-- If the pulled-back form is `n` times the source form, and the map intertwines the
endomorphisms defining the canonical semicharacters, the entire datum pulls back to `n • D`. -/
theorem pullback_eq_nsmul_of_semichar_eq_circleExp (D : AppellHumbertData L)
    (D' : AppellHumbertData M) (A : V →L[ℂ] W) (hA : Set.MapsTo A L M) (n : ℕ)
    (b : V →L[ℂ] V) (b' : W →L[ℂ] W)
    (hχ : ∀ l : L, D.semichar l = Circle.exp (π * D.riemannForm l (b l)))
    (hχ' : ∀ l : L,
      D'.semichar ⟨A l, hA l.property⟩ = Circle.exp (π * D'.riemannForm (A l) (b' (A l))))
    (hcomm : ∀ l : L, A (b l) = b' (A l))
    (hform : (D'.pullback A hA).form = n • D.form) : D'.pullback A hA = n • D := by
  have hE : (D'.pullback A hA).riemannForm = n • D.riemannForm := by
    simpa only [riemannForm_eq_form_riemannForm, ContinuousLinearMap.riemannForm_nsmul] using
      congrArg ContinuousLinearMap.riemannForm hform
  apply AppellHumbertData.ext (hform.trans (form_nsmul D n).symm)
  funext l
  have hl := congrArg (fun E : LinearMap.BilinForm ℝ V ↦ E l (b l)) hE
  simp only [riemannForm_pullback_apply, LinearMap.smul_apply, nsmul_eq_mul] at hl
  rw [semichar_pullback, hχ' l, ← hcomm, hl, semichar_nsmul, Pi.pow_apply, hχ, ← Circle.exp_nsmul]
  congr 1
  simp [nsmul_eq_mul, mul_left_comm]

end TauCeti.AppellHumbertData
