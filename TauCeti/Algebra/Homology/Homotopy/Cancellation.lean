/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Idempotents.HomologicalComplex
import TauCeti.Algebra.Homology.Homotopy

/-!
# Cancelling a block of a differential

Let `C` be a complex in an idempotent complete preadditive category, `d : Cⁱ ⟶ Cʲ` one of its
differentials with `i ≠ j`, and `σ : Cʲ ⟶ Cⁱ` a morphism with `σ ∘ d ∘ σ = σ`. The homotopy `σ`
from `Cʲ` to `Cⁱ` produces the null-homotopic chain map `π` equal to `σ ∘ d` in degree `i`, to
`d ∘ σ` in degree `j`, and `0` elsewhere. It is an idempotent, so its kernel is a deformation
retract of `C` (`HomotopyEquiv.ofKernel`), and the idempotent of `C` it cuts out is `𝟙 C - π`. The
summand removed is contractible: on it `d` is an isomorphism with inverse `σ`.

## Main results

* `HomologicalComplex.exists_homotopyEquiv_of_comp_d_comp_eq`: a morphism `σ` with
  `σ ∘ d ∘ σ = σ` against a differential `d` splits off a contractible summand, leaving a
  deformation retract cut out by the idempotent `𝟙 C - π`.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {V : Type*} [Category* V] [Preadditive V] {ι : Type*} {c : ComplexShape ι}
  (C : HomologicalComplex V c) {i j : ι} (σ : C.X j ⟶ C.X i)

open scoped Classical in
/-- The components of the homotopy `σ` from degree `j` to degree `i`, zero elsewhere. -/
private noncomputable def cancelHom (k l : ι) : C.X k ⟶ C.X l :=
  if h : k = j ∧ l = i then
    eqToHom (congrArg C.X h.1) ≫ σ ≫ eqToHom (congrArg C.X h.2.symm)
  else 0

private theorem cancelHom_self : cancelHom C σ j i = σ := by
  simp [cancelHom]

private theorem cancelHom_of_ne_left {k l : ι} (hk : k ≠ j) : cancelHom C σ k l = 0 := by
  simp [cancelHom, hk]

private theorem cancelHom_of_ne_right {k l : ι} (hl : l ≠ i) : cancelHom C σ k l = 0 := by
  simp [cancelHom, hl]

/-- The null-homotopic chain map `d h + h d` of the homotopy `h = cancelHom`. -/
private noncomputable def cancelMap : C ⟶ C :=
  Homotopy.nullHomotopicMap (cancelHom C σ)

private theorem cancelMap_f (k : ι) :
    (cancelMap C σ).f k = dNext k (cancelHom C σ) + prevD k (cancelHom C σ) :=
  (rfl)

variable {C σ}

private theorem cancelMap_f_left (hij : c.Rel i j) (hne : i ≠ j) :
    (cancelMap C σ).f i = C.d i j ≫ σ := by
  have h : prevD i (cancelHom C σ) = 0 := by
    simp [prevD, cancelHom_of_ne_left C σ hne]
  rw [cancelMap_f, dNext_eq _ hij, h, add_zero, cancelHom_self]

private theorem cancelMap_f_right (hij : c.Rel i j) (hne : i ≠ j) :
    (cancelMap C σ).f j = σ ≫ C.d i j := by
  have h : dNext j (cancelHom C σ) = 0 := by
    simp [dNext, cancelHom_of_ne_right C σ hne.symm]
  rw [cancelMap_f, prevD_eq _ hij, h, zero_add, cancelHom_self]

private theorem cancelMap_f_of_ne {k : ι} (hki : k ≠ i) (hkj : k ≠ j) :
    (cancelMap C σ).f k = 0 := by
  simp [cancelMap_f, dNext, prevD, cancelHom_of_ne_right C σ hki, cancelHom_of_ne_left C σ hkj]

private theorem cancelMap_idem (hij : c.Rel i j) (hne : i ≠ j) (hσ : σ ≫ C.d i j ≫ σ = σ) :
    cancelMap C σ ≫ cancelMap C σ = cancelMap C σ := by
  ext k : 1
  rw [comp_f]
  by_cases hki : k = i
  · subst hki
    rw [cancelMap_f_left hij hne, Category.assoc, hσ]
  by_cases hkj : k = j
  · subst hkj
    rw [cancelMap_f_right hij hne, Category.assoc, reassoc_of% hσ]
  simp [cancelMap_f_of_ne hki hkj]

/-- The null-homotopy of `cancelMap`. -/
private noncomputable def cancelHomotopy (hij : c.Rel i j) : Homotopy (cancelMap C σ) 0 :=
  Homotopy.nullHomotopy _ fun k l hlk ↦ by
    by_cases hk : k = j
    · subst hk
      exact cancelHom_of_ne_right C σ fun hl ↦ hlk (hl ▸ hij)
    · exact cancelHom_of_ne_left C σ hk

variable (C σ) in
/-- **Cancelling a block.** Let `d : Cⁱ ⟶ Cʲ`, with `i ≠ j`, be a differential of a complex in an
idempotent complete preadditive category and `σ : Cʲ ⟶ Cⁱ` a morphism with `σ ∘ d ∘ σ = σ`. Then
`C` has a deformation retract `N`, with chain maps `e.hom : N ⟶ C` and `e.inv : C ⟶ N` such that
`e.hom ≫ e.inv = 𝟙 N` and `e.inv ≫ e.hom` is homotopic to `𝟙 C`. The idempotent `e.inv ≫ e.hom` of
`C` is `1 - σ ∘ d` in degree `i`, `1 - d ∘ σ` in degree `j`, and the identity elsewhere. -/
theorem exists_homotopyEquiv_of_comp_d_comp_eq [IsIdempotentComplete V] (hne : i ≠ j)
    (hσ : σ ≫ C.d i j ≫ σ = σ) :
    ∃ (N : HomologicalComplex V c) (e : HomotopyEquiv N C),
      e.hom ≫ e.inv = 𝟙 N ∧ (e.inv ≫ e.hom).f i = 𝟙 _ - C.d i j ≫ σ ∧
        (e.inv ≫ e.hom).f j = 𝟙 _ - σ ≫ C.d i j ∧
        ∀ k, k ≠ i → k ≠ j → (e.inv ≫ e.hom).f k = 𝟙 _ := by
  by_cases hij : c.Rel i j
  swap
  -- Off the shape `d = 0`, and `C` is its own retract.
  · exact ⟨C, HomotopyEquiv.refl C, by simp, by simp [C.shape i j hij],
      by simp [C.shape i j hij], by simp⟩
  have hp := cancelMap_idem hij hne hσ
  have : HasKernel (cancelMap C σ) :=
    (Idempotents.isIdempotentComplete_iff_idempotents_have_kernels _).1 inferInstance _ _ hp
  have he : (HomotopyEquiv.ofKernel _ hp (cancelHomotopy hij)).inv ≫
      (HomotopyEquiv.ofKernel _ hp (cancelHomotopy hij)).hom = 𝟙 C - cancelMap C σ := by
    simp
  refine ⟨_, HomotopyEquiv.ofKernel _ hp (cancelHomotopy hij), by simp, ?_, ?_, fun k hki hkj ↦ ?_⟩
  · rw [he, sub_f_apply, id_f, cancelMap_f_left hij hne]
  · rw [he, sub_f_apply, id_f, cancelMap_f_right hij hne]
  · rw [he, sub_f_apply, id_f, cancelMap_f_of_ne hki hkj, sub_zero]

end HomologicalComplex
