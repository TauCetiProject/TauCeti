/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Translation

/-!
# Pullback of Appell–Humbert data

Precomposing with a complex-linear map that sends one lattice into another pulls back both
slots of the form and restricts the semicharacter along the lattice map. This description
also gives the pullback of theta functions and its compatibility with twisted translation.

This is the pullback of factors of automorphy (Birkenhake and Lange, *Complex Abelian
Varieties*, 2nd ed., Chapter 2). The translation identity generalizes the scalar identity
`New.CMLattice.twistedTranslate_comp_isogeny` in `Lib/CM/Sigma/ThetaSections.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

namespace TauCeti.AppellHumbertData

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {L : Submodule ℤ V} {M : Submodule ℤ W}

/-- The pullback of an Appell–Humbert datum under a complex-linear map carrying `L` into `M`. -/
noncomputable def comap (D : AppellHumbertData M) (A : V →L[ℂ] W)
    (hA : Set.MapsTo A L M) : AppellHumbertData L where
  form := ((A.precomp ℂ).restrictScalars ℝ).comp (D.form.comp (A.restrictScalars ℝ))
  re_form_comm u v := D.re_form_comm (A u) (A v)
  semichar l := D.semichar ⟨A l, hA l.property⟩
  semichar_add_eq_circleExp_mul_mul l m := by
    have hlm : (⟨A (l + m : L), hA (l + m : L).property⟩ : M) =
        (⟨A l, hA l.property⟩ : M) + ⟨A m, hA m.property⟩ := by
      apply Subtype.ext
      simp
    rw [hlm]
    exact D.semichar_add_eq_circleExp_mul_mul _ _

variable (D : AppellHumbertData M) (A : V →L[ℂ] W) (hA : Set.MapsTo A L M)

/-- The pullback evaluates the form on the images of both arguments. -/
@[simp] theorem form_comap_apply (u v : V) :
    (D.comap A hA).form u v = D.form (A u) (A v) := (rfl)

/-- The pullback evaluates the semicharacter on the image of the period. -/
@[simp] theorem semichar_comap_apply (l : L) :
    (D.comap A hA).semichar l = D.semichar ⟨A l, hA l.property⟩ := (rfl)

/-- The factor of automorphy pulls back along the map on periods and points. -/
@[simp] theorem factor_comap (l : L) (v : V) :
    (D.comap A hA).factor l v = D.factor ⟨A l, hA l.property⟩ (A v) := by
  simp [factor_def]

/-- Pullback commutes with taking a natural multiple of the datum. -/
@[simp] theorem comap_nsmul (n : ℕ) : (n • D).comap A hA = n • D.comap A hA := by
  apply AppellHumbertData.ext
  · ext u v
    simp
  · funext l
    simp

/-- Pullback takes theta functions into the theta space for the pulled-back datum. -/
theorem comp_mem_thetaSpace {f : W → ℂ} (hf : f ∈ D.thetaSpace) :
    f ∘ A ∈ (D.comap A hA).thetaSpace := by
  refine (mem_thetaSpace_iff _).mpr ⟨(D.differentiable_of_mem_thetaSpace hf).comp A.differentiable,
    fun l v ↦ ?_⟩
  simpa only [Function.comp_apply, map_add, factor_comap] using
    D.apply_add_of_mem_thetaSpace hf ⟨A l, hA l.property⟩ (A v)

/-- Twisted translation on a pullback is the pullback of translation at the image point. -/
@[simp] theorem twistedTranslate_comap_comp (u : V) (f : W → ℂ) :
    (D.comap A hA).twistedTranslate u (f ∘ A) = D.twistedTranslate (A u) f ∘ A := by
  funext v
  simp [twistedTranslate_apply]

end TauCeti.AppellHumbertData
