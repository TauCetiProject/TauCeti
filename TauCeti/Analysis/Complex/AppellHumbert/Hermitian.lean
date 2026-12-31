/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Positive
public import TauCeti.Geometry.Hodge.WeightOne.ComplexTorus
import Mathlib.Analysis.RCLike.Extend
import TauCeti.Geometry.Symplectic.Complex.Module.Hermitian
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Semicharacter

/-!
# Hermitian Appell–Humbert data

An Appell–Humbert datum `(B, χ)` for a subgroup `L` of a complex normed space `V` is *Hermitian*
(`TauCeti.AppellHumbertData.IsHermitian`) if `conj (B (u, v)) = B (v, u)`, that is, if
`B (u, v) = π H (v, u)` for a Hermitian form `H`. These are the data `(H, χ)` of the classical
Appell–Humbert theorem: `H` is `TauCeti.AppellHumbertData.IsHermitian.hermitianForm`, and the datum
is `TauCeti.AppellHumbertData.ofHermitian` of `H` and `χ`
(`TauCeti.AppellHumbertData.IsHermitian.ofHermitian_hermitianForm`). A Hermitian datum is determined
by its Riemann form `E = Im H` and its semicharacter
(`TauCeti.AppellHumbertData.IsHermitian.ext`).

Every datum `D` has a Hermitian datum `D.toHermitian` with the same Riemann form and the same
semicharacter, whose form is the Hermitian part of the form of `D`. The factors of automorphy of `D`
and `D.toHermitian` differ by a holomorphic change of frame
(`TauCeti.AppellHumbertData.differentiable_exp_and_automorphyFactor_eq_changeFrame`), so they define
isomorphic line bundles.

Conversely, a real alternating form `E` on a finite-dimensional `V` with `E (i u, i v) = E (u, v)`,
with a semicharacter `χ` on `L`, comes from a Hermitian datum
(`TauCeti.AppellHumbertData.ofRiemannForm`), with `H (u, v) = E (i u, v) + i E (u, v)`. If `L` is a
full lattice, every integral alternating form on `L` with this invariance is therefore the Riemann
form of a Hermitian datum (`TauCeti.AppellHumbertData.exists_isHermitian_riemannForm_eq`).

## Main declarations

* `TauCeti.AppellHumbertData.IsHermitian`, `TauCeti.AppellHumbertData.hermitianAddSubgroup`: the
  Hermitian data, and the subgroup they form.
* `TauCeti.AppellHumbertData.IsHermitian.hermitianForm`: the Hermitian form `H` of a Hermitian
  datum.
* `TauCeti.AppellHumbertData.toHermitian`: the Hermitian datum of an Appell–Humbert datum.
* `TauCeti.AppellHumbertData.ofRiemannForm`: the Hermitian datum of a real alternating form
  invariant under multiplication by `i` and a semicharacter.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §§2.1, 2.2 and 3.2.
* D. Mumford, *Abelian Varieties*, §2.
-/

public section

open Complex
open scoped Real ComplexConjugate

namespace TauCeti.AppellHumbertData

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  {D D' : AppellHumbertData L}

/-! ### Hermitian data -/

/-- An Appell–Humbert datum is **Hermitian** if its form satisfies `conj (B (u, v)) = B (v, u)`,
that is, if `B (u, v) = π H (v, u)` for a Hermitian form `H`. -/
def IsHermitian (D : AppellHumbertData L) : Prop :=
  ∀ u v : V, conj (D.form u v) = D.form v u

/-- The defining property of a Hermitian datum. -/
theorem isHermitian_iff : D.IsHermitian ↔ ∀ u v : V, conj (D.form u v) = D.form v u := Iff.rfl

/-- The form of a Hermitian datum is Hermitian. -/
theorem IsHermitian.conj_form_apply (hD : D.IsHermitian) (u v : V) :
    conj (D.form u v) = D.form v u := hD u v

/-- A datum is Hermitian if and only if its form is equal to its Hermitian part. -/
theorem isHermitian_iff_hermitianPart_eq : D.IsHermitian ↔ D.hermitianPart = D.form := by
  refine ⟨fun hD ↦ ?_, fun h u v ↦ by rw [← h, conj_hermitianPart_apply]⟩
  ext u v
  have h : D.form (I • u) v = -(I * D.form u v) := by
    rw [← hD v, map_smul, smul_eq_mul, map_mul, conj_I, hD v, neg_mul]
  rw [hermitianPart_apply, complexBilinearPart_apply, h]
  linear_combination (-(D.form u v) / 2) * I_mul_I

/-- The form of a Hermitian datum is its Hermitian part. -/
theorem IsHermitian.hermitianPart_eq (hD : D.IsHermitian) : D.hermitianPart = D.form :=
  isHermitian_iff_hermitianPart_eq.1 hD

/-- The datum of a Hermitian form and a semicharacter is Hermitian. -/
theorem isHermitian_ofHermitian (H : V →L[ℂ] V →L⋆[ℂ] ℂ) (hH : ∀ u v, conj (H u v) = H v u)
    (h_int : ∀ l m : L, ∃ n : ℤ, (H l m).im = n) (α : L → Circle)
    (hα : ∀ (l m : L) (n : ℤ), (H l m).im = n → (α (l + m) : ℂ) = (-1) ^ n * α l * α m) :
    (ofHermitian H hH h_int α hα).IsHermitian := fun u v ↦ by
  rw [form_ofHermitian_apply, form_ofHermitian_apply, map_mul, conj_ofReal, hH]

/-- The Hermitian form `H (u, v) = π⁻¹ B (v, u)` of a Hermitian datum: complex linear in the first
variable and conjugate linear in the second. The datum is that of `H` and its semicharacter
(`TauCeti.AppellHumbertData.IsHermitian.ofHermitian_hermitianForm`). -/
noncomputable def IsHermitian.hermitianForm (hD : D.IsHermitian) : V →L[ℂ] V →L⋆[ℂ] ℂ :=
  ContinuousLinearMap.flip
    { toFun u := (π : ℂ)⁻¹ • D.form u
      map_add' u v := by rw [map_add, smul_add]
      map_smul' c u := by
        ext v
        simp only [← hD.hermitianPart_eq, _root_.smul_apply, hermitianPart_smul_apply, smul_eq_mul]
        ring
      cont := by fun_prop }

/-- The defining formula `H (u, v) = π⁻¹ B (v, u)` of the Hermitian form of a Hermitian datum. -/
theorem IsHermitian.hermitianForm_apply (hD : D.IsHermitian) (u v : V) :
    hD.hermitianForm u v = (π : ℂ)⁻¹ * D.form v u := (rfl)

/-- The Hermitian form of a Hermitian datum is Hermitian. -/
theorem IsHermitian.conj_hermitianForm_apply (hD : D.IsHermitian) (u v : V) :
    conj (hD.hermitianForm u v) = hD.hermitianForm v u := by
  rw [hermitianForm_apply, hermitianForm_apply, map_mul, hD.conj_form_apply, map_inv₀, conj_ofReal]

/-- The imaginary part of the Hermitian form of a Hermitian datum is its Riemann form. -/
@[simp]
theorem IsHermitian.im_hermitianForm_apply (hD : D.IsHermitian) (u v : V) :
    (hD.hermitianForm u v).im = D.riemannForm u v := by
  rw [hermitianForm_apply, ← hD.hermitianPart_eq, ← ofReal_inv, im_ofReal_mul,
    im_hermitianPart_apply, D.riemannForm_swap]
  field_simp

/-- **A Hermitian datum is the datum of its Hermitian form and its semicharacter.** -/
theorem IsHermitian.ofHermitian_hermitianForm (hD : D.IsHermitian) :
    ofHermitian hD.hermitianForm hD.conj_hermitianForm_apply
      (fun l m ↦ by simpa using D.exists_riemannForm_eq_intCast l m) D.semichar
      (fun l m _ hn ↦ D.semichar_add_eq_neg_one_zpow_mul l m (by simpa using hn)) = D := by
  refine AppellHumbertData.ext ?_ (semichar_ofHermitian ..)
  ext u v
  rw [form_ofHermitian_apply, hermitianForm_apply,
    mul_inv_cancel_left₀ (ofReal_ne_zero.2 Real.pi_ne_zero)]

/-- The form of a Hermitian datum is determined by its Riemann form `E`, as
`B (u, v) = π (E (i u, v) - i E (u, v))`. -/
theorem IsHermitian.form_eq_of_riemannForm_eq (hD : D.IsHermitian) (hD' : D'.IsHermitian)
    (hE : D.riemannForm = D'.riemannForm) : D.form = D'.form := by
  rw [← hD.hermitianPart_eq, ← hD'.hermitianPart_eq]
  ext u v
  apply Complex.ext
  · rw [re_hermitianPart_apply, re_hermitianPart_apply, hE]
  · rw [im_hermitianPart_apply, im_hermitianPart_apply, hE]

/-- **A Hermitian datum is determined by its Riemann form and its semicharacter.** -/
theorem IsHermitian.ext (hD : D.IsHermitian) (hD' : D'.IsHermitian)
    (hE : D.riemannForm = D'.riemannForm) (hχ : D.semichar = D'.semichar) : D = D' :=
  AppellHumbertData.ext (hD.form_eq_of_riemannForm_eq hD' hE) hχ

variable (L) in
/-- The subgroup of Hermitian Appell–Humbert data. -/
def hermitianAddSubgroup : AddSubgroup (AppellHumbertData L) where
  carrier := {D | D.IsHermitian}
  zero_mem' u v := by simp
  add_mem' hD hD' u v := by simp [hD.conj_form_apply u v, hD'.conj_form_apply u v]
  neg_mem' hD u v := by simp [IsHermitian.conj_form_apply hD u v]

/-- A datum belongs to the subgroup of Hermitian data if and only if it is Hermitian. -/
@[simp]
theorem mem_hermitianAddSubgroup : D ∈ hermitianAddSubgroup L ↔ D.IsHermitian := Iff.rfl

/-! ### The Hermitian datum of an Appell–Humbert datum -/

variable (D)

/-- **The Hermitian datum of an Appell–Humbert datum** `D`: its form is the Hermitian part of the
form of `D`, and it has the semicharacter of `D`. -/
noncomputable def toHermitian : AppellHumbertData L where
  form := D.hermitianPart
  re_form_comm u v := by rw [← D.conj_hermitianPart_apply u v, conj_re]
  semichar := D.semichar
  semichar_add_eq_circleExp_mul_mul l m := by
    rw [D.semichar_add_eq_circleExp_mul_mul, hermitianPart_sub_hermitianPart, form_sub_form]

/-- The form of `D.toHermitian` is the Hermitian part of the form of `D`. -/
@[simp] theorem form_toHermitian : D.toHermitian.form = D.hermitianPart := (rfl)

/-- The semicharacter of `D.toHermitian` is that of `D`. -/
@[simp] theorem semichar_toHermitian : D.toHermitian.semichar = D.semichar := (rfl)

/-- The Riemann form of `D.toHermitian` is that of `D`. -/
@[simp]
theorem riemannForm_toHermitian : D.toHermitian.riemannForm = D.riemannForm := by
  rw [riemannForm_eq_form_riemannForm, form_toHermitian, riemannForm_hermitianPart]

/-- The datum `D.toHermitian` is Hermitian. -/
theorem isHermitian_toHermitian : D.toHermitian.IsHermitian := D.conj_hermitianPart_apply

/-- A Hermitian datum is its own Hermitian datum. -/
theorem IsHermitian.toHermitian_eq {D : AppellHumbertData L} (hD : D.IsHermitian) :
    D.toHermitian = D :=
  D.isHermitian_toHermitian.ext hD D.riemannForm_toHermitian D.semichar_toHermitian

/-! ### The Hermitian datum of a real alternating form -/

section OfRiemannForm

variable [FiniteDimensional ℂ V] (E : LinearMap.BilinForm ℝ V)

/-- The form `(u, v) ↦ π (E (i u, v) - i E (i u, i v))`. -/
private noncomputable def formOfRiemannForm : V →L[ℝ] V →L[ℂ] ℂ :=
  have : FiniteDimensional ℝ V := .complexToReal V
  LinearMap.toContinuousLinearMap <|
    (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := V) (F' := ℂ)).toLinearMap.restrictScalars ℝ ∘ₗ
      (Module.Dual.extendRCLikeₗ (𝕜 := ℂ) (F := V)).toLinearMap ∘ₗ
        (π • E) ∘ₗ (I • LinearMap.id : V →ₗ[ℂ] V).restrictScalars ℝ

variable {E}

private theorem formOfRiemannForm_apply (hI : ∀ u v, E (I • u) (I • v) = E u v) (u v : V) :
    formOfRiemannForm E u v = π * (E (I • u) v - I * E u v) := by
  simp [formOfRiemannForm, Module.Dual.extendRCLikeₗ_apply, Module.Dual.extendRCLike_apply, hI]

/-- **The Hermitian datum of a real alternating form** `E` on a finite-dimensional complex space
`V` with `E (i u, i v) = E (u, v)`, and of a semicharacter `χ` for `E` on `L`. Its Riemann form is
`E`, and its form is `B (u, v) = π (E (i u, v) - i E (u, v))`. -/
noncomputable def ofRiemannForm (hE : E.IsAlt) (hI : ∀ u v, E (I • u) (I • v) = E u v)
    (χ : L → Circle) (hχ : ∀ l m : L, χ (l + m) = Circle.exp (π * E l m) * χ l * χ m) :
    AppellHumbertData L where
  form := formOfRiemannForm E
  re_form_comm u v := by
    simp [formOfRiemannForm_apply hI, hE.apply_I_smul_comm hI u v]
  semichar := χ
  semichar_add_eq_circleExp_mul_mul l m := by
    rw [hχ]
    congr 3
    simp only [formOfRiemannForm_apply hI, hE.apply_I_smul_comm hI (l : V) m,
      ← hE.neg_eq (l : V) m]
    simp

variable (hE : E.IsAlt) (hI : ∀ u v, E (I • u) (I • v) = E u v) (χ : L → Circle)
  (hχ : ∀ l m : L, χ (l + m) = Circle.exp (π * E l m) * χ l * χ m)

/-- The form of the Hermitian datum of `E` is `B (u, v) = π (E (i u, v) - i E (u, v))`. -/
@[simp]
theorem form_ofRiemannForm_apply (u v : V) :
    (ofRiemannForm hE hI χ hχ).form u v = π * (E (I • u) v - I * E u v) :=
  formOfRiemannForm_apply hI u v

/-- The semicharacter of the Hermitian datum of `E` and `χ` is `χ`. -/
@[simp]
theorem semichar_ofRiemannForm : (ofRiemannForm hE hI χ hχ).semichar = χ := (rfl)

/-- The Riemann form of the Hermitian datum of `E` is `E`. -/
@[simp]
theorem riemannForm_ofRiemannForm : (ofRiemannForm hE hI χ hχ).riemannForm = E := by
  refine LinearMap.ext₂ fun u v ↦ ?_
  rw [riemannForm_apply, form_ofRiemannForm_apply, form_ofRiemannForm_apply,
    hE.apply_I_smul_comm hI u v, ← hE.neg_eq u v]
  simp only [ofReal_neg, mul_neg, sub_neg_eq_add, sub_im, mul_im, ofReal_re, ofReal_im, I_re,
    I_im, sub_re, add_re, add_im, mul_re, mul_zero, zero_mul, one_mul, zero_add, add_zero, sub_zero,
    zero_sub, sub_self]
  field_simp
  ring

/-- The datum of a real alternating form and a semicharacter is Hermitian. -/
theorem isHermitian_ofRiemannForm : (ofRiemannForm hE hI χ hχ).IsHermitian := fun u v ↦ by
  rw [form_ofRiemannForm_apply, form_ofRiemannForm_apply, hE.apply_I_smul_comm hI u v,
    ← hE.neg_eq u v]
  simp

end OfRiemannForm

/-- **Every integral alternating form of Hodge type `(1,1)` is the Riemann form of a Hermitian
Appell–Humbert datum.** Let `L` be a full lattice in a finite-dimensional complex space `V`, and let
`E` be an alternating integral form on `L` whose real extension satisfies `E (i u, i v) = E (u, v)`.
Then `E` is the Riemann form of a Hermitian datum for `L`. -/
theorem exists_isHermitian_riemannForm_eq [FiniteDimensional ℂ V] [DiscreteTopology L]
    [IsZLattice ℝ L] {E : LinearMap.BilinForm ℤ L} (hE : E.IsAlt)
    (hI : ∀ u v, ComplexTorus.realForm L E (I • u) (I • v) = ComplexTorus.realForm L E u v) :
    ∃ D : AppellHumbertData L, D.IsHermitian ∧ D.riemannForm = ComplexTorus.realForm L E := by
  obtain ⟨χ, hχ⟩ := hE.exists_semicharacter
  have halt : (ComplexTorus.realForm L E).IsAlt := fun v ↦ by
    rw [ComplexTorus.realForm_apply]
    exact hE.baseChange _
  exact ⟨ofRiemannForm halt hI χ fun l m ↦ by rw [ComplexTorus.realForm_coe, hχ],
    isHermitian_ofRiemannForm _ _ _ _, riemannForm_ofRiemannForm _ _ _ _⟩

end TauCeti.AppellHumbertData
