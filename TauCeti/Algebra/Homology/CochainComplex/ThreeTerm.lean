/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.ShortComplex.Basic

/-!
# The three-term cochain complex of a short complex

A short complex `S : X₁ --f--> X₂ --g--> X₃` is a cochain complex concentrated in degrees `0`, `1`
and `2`. This file defines that complex, `S.threeTerm`, functorially in `S`, together with the
homotopies between maps of three-term complexes: a homotopy is a pair of maps `X₂ ⟶ Y₁` and
`X₃ ⟶ Y₂`. It is the three-term analogue of the two-term complex `HomologicalComplex.double`.

## Main definitions

* `CategoryTheory.ShortComplex.threeTerm`: the complex `X₁ ⟶ X₂ ⟶ X₃` in degrees `0`, `1`, `2`,
  with its terms `threeTermXIso₀`, `threeTermXIso₁`, `threeTermXIso₂` and its differentials
  `threeTerm_d₀₁` and `threeTerm_d₁₂`.
* `CategoryTheory.ShortComplex.threeTermMap`: the map of complexes induced by a map of short
  complexes.
* `CategoryTheory.ShortComplex.threeTermHomotopy`: the homotopy between two such maps given by
  its two components.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C]

section ZeroMorphisms

variable [HasZeroMorphisms C] [HasZeroObject C]

open ZeroObject in
/-- The terms of `ShortComplex.threeTerm`. -/
private noncomputable def threeTermX (S : ShortComplex C) : ℤ → C
  | 0 => S.X₁
  | 1 => S.X₂
  | 2 => S.X₃
  | _ => 0

/-- The differentials of `ShortComplex.threeTerm`. -/
private noncomputable def threeTermD (S : ShortComplex C) :
    ∀ n : ℤ, S.threeTermX n ⟶ S.threeTermX (n + 1)
  | 0 => S.f
  | 1 => S.g
  | _ => 0

private theorem isZero_threeTermX (S : ShortComplex C) (n : ℤ) (h₀ : n ≠ 0) (h₁ : n ≠ 1)
    (h₂ : n ≠ 2) : IsZero (S.threeTermX n) := by
  unfold threeTermX
  split
  · exact absurd rfl h₀
  · exact absurd rfl h₁
  · exact absurd rfl h₂
  · exact isZero_zero C

private theorem threeTermD_comp (S : ShortComplex C) (n : ℤ) :
    S.threeTermD n ≫ S.threeTermD (n + 1) = 0 := by
  by_cases h₀ : n = 0
  · subst h₀
    -- Since 0 + 1 reduces to 1, the two matches give S.f ≫ S.g by definition.
    exact S.zero
  by_cases h : n = 1 ∨ n = 2
  · exact (S.isZero_threeTermX (n + 1 + 1) (by lia) (by lia) (by lia)).eq_of_tgt _ _
  · exact (S.isZero_threeTermX n h₀ (by lia) (by lia)).eq_of_src _ _

/-- The cochain complex `X₁ --f--> X₂ --g--> X₃` of a short complex, in degrees `0`, `1` and `2`. -/
noncomputable def threeTerm (S : ShortComplex C) : CochainComplex C ℤ :=
  CochainComplex.of S.threeTermX S.threeTermD S.threeTermD_comp

variable (S : ShortComplex C)

/-- The term of `S.threeTerm` in degree `0` is `S.X₁`. -/
noncomputable def threeTermXIso₀ : S.threeTerm.X 0 ≅ S.X₁ := Iso.refl _

/-- The term of `S.threeTerm` in degree `1` is `S.X₂`. -/
noncomputable def threeTermXIso₁ : S.threeTerm.X 1 ≅ S.X₂ := Iso.refl _

/-- The term of `S.threeTerm` in degree `2` is `S.X₃`. -/
noncomputable def threeTermXIso₂ : S.threeTerm.X 2 ≅ S.X₃ := Iso.refl _

/-- The terms of `S.threeTerm` outside degrees `0`, `1` and `2` are zero. -/
theorem isZero_threeTerm_X (n : ℤ) (h₀ : n ≠ 0) (h₁ : n ≠ 1) (h₂ : n ≠ 2) :
    IsZero (S.threeTerm.X n) :=
  S.isZero_threeTermX n h₀ h₁ h₂

/-- The differential of `S.threeTerm` from degree `0` to degree `1` is `S.f`. -/
theorem threeTerm_d₀₁ :
    S.threeTerm.d 0 1 = S.threeTermXIso₀.hom ≫ S.f ≫ S.threeTermXIso₁.inv := by
  refine (CochainComplex.of_d S.threeTermX S.threeTermD 0).trans ?_
  -- The `threeTermXIso`s are identities by definition, so the right-hand side is `𝟙 ≫ S.f ≫ 𝟙`.
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The differential of `S.threeTerm` from degree `1` to degree `2` is `S.g`. -/
theorem threeTerm_d₁₂ :
    S.threeTerm.d 1 2 = S.threeTermXIso₁.hom ≫ S.g ≫ S.threeTermXIso₂.inv := by
  refine (CochainComplex.of_d S.threeTermX S.threeTermD 1).trans ?_
  -- The `threeTermXIso`s are identities by definition, so the right-hand side is `𝟙 ≫ S.g ≫ 𝟙`.
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {S}

/-- Maps out of a three-term complex are determined by their components in degrees `0`, `1`, `2`. -/
@[ext]
theorem from_threeTerm_hom_ext {K : CochainComplex C ℤ} {φ φ' : S.threeTerm ⟶ K}
    (h₀ : φ.f 0 = φ'.f 0) (h₁ : φ.f 1 = φ'.f 1) (h₂ : φ.f 2 = φ'.f 2) : φ = φ' := by
  ext n
  by_cases h : n = 0 ∨ n = 1 ∨ n = 2
  · obtain rfl | rfl | rfl := h <;> assumption
  · exact (S.isZero_threeTerm_X n (by lia) (by lia) (by lia)).eq_of_src _ _

variable {T U : ShortComplex C}

/-- The components of `ShortComplex.threeTermMap`. -/
private noncomputable def threeTermMapF (φ : S ⟶ T) : ∀ n : ℤ, S.threeTerm.X n ⟶ T.threeTerm.X n
  | 0 => S.threeTermXIso₀.hom ≫ φ.τ₁ ≫ T.threeTermXIso₀.inv
  | 1 => S.threeTermXIso₁.hom ≫ φ.τ₂ ≫ T.threeTermXIso₁.inv
  | 2 => S.threeTermXIso₂.hom ≫ φ.τ₃ ≫ T.threeTermXIso₂.inv
  | _ => 0

private theorem threeTermMapF_zero (φ : S ⟶ T) :
    threeTermMapF φ 0 = S.threeTermXIso₀.hom ≫ φ.τ₁ ≫ T.threeTermXIso₀.inv := rfl

private theorem threeTermMapF_one (φ : S ⟶ T) :
    threeTermMapF φ 1 = S.threeTermXIso₁.hom ≫ φ.τ₂ ≫ T.threeTermXIso₁.inv := rfl

private theorem threeTermMapF_two (φ : S ⟶ T) :
    threeTermMapF φ 2 = S.threeTermXIso₂.hom ≫ φ.τ₃ ≫ T.threeTermXIso₂.inv := rfl

private theorem threeTermMapF_comm (φ : S ⟶ T) (n : ℤ) :
    threeTermMapF φ n ≫ T.threeTerm.d n (n + 1) =
      S.threeTerm.d n (n + 1) ≫ threeTermMapF φ (n + 1) := by
  by_cases h₀ : n = 0
  · subst h₀
    simp [threeTermMapF_zero, threeTermMapF_one, threeTerm_d₀₁, φ.comm₁₂_assoc]
  by_cases h₁ : n = 1
  · subst h₁
    simp [threeTermMapF_one, threeTermMapF_two, threeTerm_d₁₂, φ.comm₂₃_assoc]
  by_cases h₂ : n = 2
  · exact (T.isZero_threeTerm_X (n + 1) (by lia) (by lia) (by lia)).eq_of_tgt _ _
  · exact (S.isZero_threeTerm_X n h₀ h₁ h₂).eq_of_src _ _

/-- The map of three-term complexes induced by a map of short complexes. -/
noncomputable def threeTermMap (φ : S ⟶ T) : S.threeTerm ⟶ T.threeTerm :=
  CochainComplex.ofHom (threeTermMapF φ) fun n ↦ (threeTermMapF_comm φ n).symm

/-- The degree-`0` component of `threeTermMap φ` is `φ.τ₁`. -/
@[simp]
theorem threeTermMap_f₀ (φ : S ⟶ T) :
    (threeTermMap φ).f 0 = S.threeTermXIso₀.hom ≫ φ.τ₁ ≫ T.threeTermXIso₀.inv := (rfl)

/-- The degree-`1` component of `threeTermMap φ` is `φ.τ₂`. -/
@[simp]
theorem threeTermMap_f₁ (φ : S ⟶ T) :
    (threeTermMap φ).f 1 = S.threeTermXIso₁.hom ≫ φ.τ₂ ≫ T.threeTermXIso₁.inv := (rfl)

/-- The degree-`2` component of `threeTermMap φ` is `φ.τ₃`. -/
@[simp]
theorem threeTermMap_f₂ (φ : S ⟶ T) :
    (threeTermMap φ).f 2 = S.threeTermXIso₂.hom ≫ φ.τ₃ ≫ T.threeTermXIso₂.inv := (rfl)

variable (S) in
/-- The identity of a short complex induces the identity of its three-term complex. -/
@[simp]
theorem threeTermMap_id : threeTermMap (𝟙 S) = 𝟙 S.threeTerm := by
  apply from_threeTerm_hom_ext <;> simp

/-- The map of three-term complexes induced by a composite is the composite. -/
@[reassoc]
theorem threeTermMap_comp (φ : S ⟶ T) (χ : T ⟶ U) :
    threeTermMap (φ ≫ χ) = threeTermMap φ ≫ threeTermMap χ := by
  apply from_threeTerm_hom_ext <;> simp

end ZeroMorphisms

section Preadditive

variable [Preadditive C] [HasZeroObject C] {S T : ShortComplex C}

/-- The map of three-term complexes induced by a sum is the sum. -/
@[simp]
theorem threeTermMap_add (φ χ : S ⟶ T) :
    threeTermMap (φ + χ) = threeTermMap φ + threeTermMap χ := by
  apply from_threeTerm_hom_ext <;> simp

/-- The components of `ShortComplex.threeTermHomotopy`. -/
private noncomputable def threeTermHomotopyHom (h₁ : S.X₂ ⟶ T.X₁) (h₂ : S.X₃ ⟶ T.X₂) (i j : ℤ) :
    S.threeTerm.X i ⟶ T.threeTerm.X j :=
  if hi : i = 1 ∧ j = 0 then
    eqToHom (by rw [hi.1]) ≫ S.threeTermXIso₁.hom ≫ h₁ ≫ T.threeTermXIso₀.inv ≫
      eqToHom (by rw [hi.2])
  else if hi : i = 2 ∧ j = 1 then
    eqToHom (by rw [hi.1]) ≫ S.threeTermXIso₂.hom ≫ h₂ ≫ T.threeTermXIso₁.inv ≫
      eqToHom (by rw [hi.2])
  else 0

/-- A homotopy between the maps of three-term complexes induced by `φ` and `χ`, given by maps
`h₁ : S.X₂ ⟶ T.X₁` and `h₂ : S.X₃ ⟶ T.X₂` with `φ - χ = d h + h d` in each of the three degrees. -/
noncomputable def threeTermHomotopy {φ χ : S ⟶ T} (h₁ : S.X₂ ⟶ T.X₁) (h₂ : S.X₃ ⟶ T.X₂)
    (comm₁ : φ.τ₁ = S.f ≫ h₁ + χ.τ₁) (comm₂ : φ.τ₂ = S.g ≫ h₂ + h₁ ≫ T.f + χ.τ₂)
    (comm₃ : φ.τ₃ = h₂ ≫ T.g + χ.τ₃) : 
    _root_.Homotopy (threeTermMap φ) (threeTermMap χ) where
  hom := threeTermHomotopyHom h₁ h₂
  zero i j hij := by
    have h₀ : ¬ (i = 1 ∧ j = 0) := by rintro ⟨rfl, rfl⟩; exact hij (by simp)
    have h₁ : ¬ (i = 2 ∧ j = 1) := by rintro ⟨rfl, rfl⟩; exact hij (by simp)
    simp [threeTermHomotopyHom, h₀, h₁]
  comm n := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) by simp),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by simp)]
    by_cases h₀ : n = 0
    · subst h₀
      simp [threeTermHomotopyHom, threeTerm_d₀₁, comm₁]
    by_cases h₁ : n = 1
    · subst h₁
      simp [threeTermHomotopyHom, threeTerm_d₀₁, threeTerm_d₁₂, comm₂]
    by_cases h₂ : n = 2
    · subst h₂
      simp [threeTermHomotopyHom, threeTerm_d₁₂, comm₃]
    · exact (S.isZero_threeTerm_X n h₀ h₁ h₂).eq_of_src _ _

/-- The component `X₂ ⟶ Y₁` of `threeTermHomotopy`. -/
@[simp]
theorem threeTermHomotopy_hom₁₀ {φ χ : S ⟶ T} (h₁ : S.X₂ ⟶ T.X₁) (h₂ : S.X₃ ⟶ T.X₂)
    (comm₁ : φ.τ₁ = S.f ≫ h₁ + χ.τ₁) (comm₂ : φ.τ₂ = S.g ≫ h₂ + h₁ ≫ T.f + χ.τ₂)
    (comm₃ : φ.τ₃ = h₂ ≫ T.g + χ.τ₃) :
    (threeTermHomotopy h₁ h₂ comm₁ comm₂ comm₃).hom 1 0 =
      S.threeTermXIso₁.hom ≫ h₁ ≫ T.threeTermXIso₀.inv := by
  simp [threeTermHomotopy, threeTermHomotopyHom]

/-- The component `X₃ ⟶ Y₂` of `threeTermHomotopy`. -/
@[simp]
theorem threeTermHomotopy_hom₂₁ {φ χ : S ⟶ T} (h₁ : S.X₂ ⟶ T.X₁) (h₂ : S.X₃ ⟶ T.X₂)
    (comm₁ : φ.τ₁ = S.f ≫ h₁ + χ.τ₁) (comm₂ : φ.τ₂ = S.g ≫ h₂ + h₁ ≫ T.f + χ.τ₂)
    (comm₃ : φ.τ₃ = h₂ ≫ T.g + χ.τ₃) :
    (threeTermHomotopy h₁ h₂ comm₁ comm₂ comm₃).hom 2 1 =
      S.threeTermXIso₂.hom ≫ h₂ ≫ T.threeTermXIso₁.inv := by
  simp [threeTermHomotopy, threeTermHomotopyHom]

end Preadditive

end CategoryTheory.ShortComplex
