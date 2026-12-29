/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.Algebra.Homology.ShortComplex.Pullback
public import Mathlib.Algebra.Homology.ShortComplex.Pushout
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Baer sums and native extension classes

The Baer sum of two short exact sequences with common endpoints is formed by
pulling their componentwise direct sum back along the diagonal and pushing out
along the codiagonal. Its native `ShortComplex.ShortExact.extClass` is the sum of
the two extension classes. The construction reuses Mathlib's `ShortComplex.pull` and
`ShortComplex.push`, together with `CategoryTheory.ShortComplex.biprod`; the comparison uses
`ShortComplex.ShortExact.extClass_naturality`. This identifies the geometric pullback and pushout
construction with addition in the derived-category definition of `Ext¹`.

## Main definitions

* `CategoryTheory.ShortComplex.baerSum`: the Baer sum of two short complexes with common
  endpoints.

## Main results

* `CategoryTheory.ShortComplex.ShortExact.baerSum`: the Baer sum of short exact sequences is
  short exact.
* `CategoryTheory.ShortComplex.ShortExact.extClass_pull`,
  `CategoryTheory.ShortComplex.ShortExact.extClass_push` and
  `CategoryTheory.ShortComplex.ShortExact.extClass_biprod`: the extension class of a pullback,
  a pushout and a componentwise direct sum.
* `CategoryTheory.ShortComplex.ShortExact.extClass_baerSum`: the extension class of the Baer sum
  is the sum of the extension classes.
* `CategoryTheory.ShortComplex.ShortExact.extClass_add_comp_eq_of_pullback`: a morphism from
  the fibre product of two extensions to a third one compares the sum of their classes with the
  third class.

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Section 3.4.
* Saunders Mac Lane, *Homology*, Springer (1963), Chapter III, Section 2.
-/

public section

namespace CategoryTheory.ShortComplex

open Limits Abelian

universe w v u

variable {C : Type u} [Category.{v} C]

section

variable [HasZeroMorphisms C] [HasBinaryBiproducts C] [HasPullbacks C] [HasPushouts C]

/-- The Baer sum of `S` and `S.X₁ ⟶ E ⟶ S.X₃`, formed by pulling the componentwise
sum back along the diagonal and then pushing out along the codiagonal. The construction
needs only zero morphisms, binary biproducts, pullbacks and pushouts; that it is again an
extension and realises the group law of `Ext¹` is proved below for abelian categories.

The body is exposed because the literal endpoint and middle-object carriers are
needed when composing the canonical pullback and pushout maps. -/
@[expose, implicit_reducible, simps! X₁ X₂ f g]
noncomputable def baerSum (S : ShortComplex C) {E : C}
    (i : S.X₁ ⟶ E) (p : E ⟶ S.X₃) (w : i ≫ p = 0) : ShortComplex C :=
  ((S.biprod (ShortComplex.mk i p w)).pull
    (biprod.lift (𝟙 _) (𝟙 _))).push (biprod.desc (𝟙 _) (𝟙 _))

/-- The Baer sum retains the common right endpoint `S.X₃`. -/
@[simp]
lemma baerSum_X₃ (S : ShortComplex C) {E : C}
    (i : S.X₁ ⟶ E) (p : E ⟶ S.X₃) (w : i ≫ p = 0) :
    (S.baerSum i p w).X₃ = S.X₃ := rfl

end

variable [Abelian C]

/-- The pullback and pushout defining a Baer sum preserve short exactness. -/
lemma ShortExact.baerSum {S : ShortComplex C} (hS : S.ShortExact)
    {E : C} {i : S.X₁ ⟶ E} {p : E ⟶ S.X₃} {w : i ≫ p = 0}
    (hT : (ShortComplex.mk i p w).ShortExact) : (S.baerSum i p w).ShortExact :=
  ((hS.biprod hT).pull (biprod.lift (𝟙 _) (𝟙 _))).push (biprod.desc (𝟙 _) (𝟙 _))

variable [HasExt.{w} C]

/-- Pullback of a short exact sequence pulls its extension class back in the first
variable of `Ext`. -/
@[simp]
lemma ShortExact.extClass_pull {S : ShortComplex C} (hS : S.ShortExact)
    {Y : C} (f : Y ⟶ S.X₃) :
    (hS.pull f).extClass = (Ext.mk₀ f).comp hS.extClass (zero_add 1) := by
  let φ : S.pull f ⟶ S :=
    ⟨𝟙 _, pullback.snd _ _, f, by simp, pullback.condition.symm⟩
  simpa only [φ, Ext.comp_mk₀_id] using (hS.pull f).extClass_naturality hS φ

/-- Pushout of a short exact sequence pushes its extension class forward in the
second variable of `Ext`. -/
@[simp]
lemma ShortExact.extClass_push {S : ShortComplex C} (hS : S.ShortExact)
    {Y : C} (f : S.X₁ ⟶ Y) :
    (hS.push f).extClass = hS.extClass.comp (Ext.mk₀ f) (add_zero 1) := by
  let φ : S ⟶ S.push f :=
    ⟨f, pushout.inl _ _, 𝟙 _, pushout.condition.symm, by simp⟩
  simpa only [φ, Ext.mk₀_id_comp] using (hS.extClass_naturality (hS.push f) φ).symm

/-- The extension class of a componentwise direct sum is block diagonal. -/
@[simp]
lemma ShortExact.extClass_biprod {S T : ShortComplex C}
    (hS : S.ShortExact) (hT : T.ShortExact) :
    (hS.biprod hT).extClass =
      (Ext.mk₀ biprod.fst).comp
          (hS.extClass.comp (Ext.mk₀ biprod.inl) (add_zero 1)) (zero_add 1) +
        (Ext.mk₀ biprod.snd).comp
          (hT.extClass.comp (Ext.mk₀ biprod.inr) (add_zero 1)) (zero_add 1) := by
  let ιS : S ⟶ S.biprod T :=
    ⟨biprod.inl, biprod.inl, biprod.inl, biprod.inl_map _ _, biprod.inl_map _ _⟩
  let ιT : T ⟶ S.biprod T :=
    ⟨biprod.inr, biprod.inr, biprod.inr, biprod.inr_map _ _, biprod.inr_map _ _⟩
  -- Normalize the component carriers before applying the dependent Ext API.
  dsimp only [ShortComplex.biprod]
  apply Ext.biprod_ext
  · have h := hS.extClass_naturality (hS.biprod hT) ιS
    dsimp only [ιS, ShortComplex.biprod] at h
    simpa using h.symm
  · have h := hT.extClass_naturality (hS.biprod hT) ιT
    dsimp only [ιT, ShortComplex.biprod] at h
    simpa using h.symm

/-- The pullback and pushout Baer sum represents addition of the native extension
classes, in every abelian category with `HasExt`. -/
@[simp]
lemma ShortExact.extClass_baerSum {S : ShortComplex C} (hS : S.ShortExact)
    {E : C} {i : S.X₁ ⟶ E} {p : E ⟶ S.X₃} {w : i ≫ p = 0}
    (hT : (ShortComplex.mk i p w).ShortExact) :
    (hS.baerSum hT).extClass = hS.extClass + hT.extClass := by
  have hpush := ((hS.biprod hT).pull (biprod.lift (𝟙 _) (𝟙 _))).extClass_push
    (biprod.desc (𝟙 _) (𝟙 _))
  have hpull := (hS.biprod hT).extClass_pull (biprod.lift (𝟙 _) (𝟙 _))
  have hsum := hS.extClass_biprod hT
  -- Normalize the component and endpoint carriers in these dependent Ext equations.
  dsimp only [ShortComplex.baerSum, ShortComplex.pull, ShortComplex.push,
    ShortComplex.biprod] at hpush hpull hsum ⊢
  rw [hpush, hpull, hsum]
  simp

/-- **Recognizing a sum of extension classes.** Let `E₁` and `E₂` be extensions of `Y` by `X`, and
let `T` be a short exact sequence with maps `α : X ⟶ T.X₁` and `γ : Y ⟶ T.X₃`. If the fibre product
`E₁ ×_Y E₂` maps to `T.X₂` over `γ` by a morphism which restricts to `α` on both copies of `X`, then
the sum of the classes of `E₁` and `E₂` is compatible with the class of `T`. The Baer sum need not
be formed. For `α` and `γ` identities, the class of `T` is the sum of the two classes. -/
lemma ShortExact.extClass_add_comp_eq_of_pullback {X Y E₁ E₂ : C} {i₁ : X ⟶ E₁} {p₁ : E₁ ⟶ Y}
    {i₂ : X ⟶ E₂} {p₂ : E₂ ⟶ Y} {w₁ : i₁ ≫ p₁ = 0} {w₂ : i₂ ≫ p₂ = 0}
    (h₁ : (ShortComplex.mk i₁ p₁ w₁).ShortExact) (h₂ : (ShortComplex.mk i₂ p₂ w₂).ShortExact)
    {T : ShortComplex C} (hT : T.ShortExact) {α : X ⟶ T.X₁} {γ : Y ⟶ T.X₃}
    (φ : pullback p₁ p₂ ⟶ T.X₂) (hφ₁ : pullback.lift i₁ 0 (by simp [w₁]) ≫ φ = α ≫ T.f)
    (hφ₂ : pullback.lift 0 i₂ (by simp [w₂]) ≫ φ = α ≫ T.f)
    (hφ : φ ≫ T.g = pullback.fst p₁ p₂ ≫ p₁ ≫ γ) :
    (h₁.extClass + h₂.extClass).comp (Ext.mk₀ α) (add_zero 1) =
      (Ext.mk₀ γ).comp hT.extClass (zero_add 1) := by
  -- The pullback of the direct sum along the diagonal maps to `T`, by `α` on both copies of
  -- `X` and by `φ`.
  let d : Y ⟶ Y ⊞ Y := biprod.lift (𝟙 Y) (𝟙 Y)
  let a : pullback d (biprod.map p₁ p₂) ⟶ Y := pullback.fst _ _
  let b : pullback d (biprod.map p₁ p₂) ⟶ E₁ ⊞ E₂ := pullback.snd _ _
  have hab : a ≫ d = b ≫ biprod.map p₁ p₂ := pullback.condition
  have hb₁ : (b ≫ biprod.fst) ≫ p₁ = a := by simpa [d] using (hab =≫ biprod.fst).symm
  have hb₂ : (b ≫ biprod.snd) ≫ p₂ = a := by simpa [d] using (hab =≫ biprod.snd).symm
  let c := pullback.lift (b ≫ biprod.fst) (b ≫ biprod.snd) (hb₁.trans hb₂.symm)
  let j : X ⊞ X ⟶ pullback d (biprod.map p₁ p₂) :=
    pullback.lift 0 (biprod.map i₁ i₂) (by ext <;> simp [w₁, w₂])
  have hj : j ≫ c = biprod.fst ≫ pullback.lift i₁ 0 (by simp [w₁]) +
      biprod.snd ≫ pullback.lift 0 i₂ (by simp [w₂]) := by
    ext <;> simp [j, c, b]
  let ψ : ((ShortComplex.mk i₁ p₁ w₁).biprod (ShortComplex.mk i₂ p₂ w₂)).pull d ⟶ T :=
    { τ₁ := biprod.desc α α
      τ₂ := c ≫ φ
      τ₃ := γ
      comm₁₂ := by
        dsimp only [ShortComplex.pull, ShortComplex.biprod]
        rw [reassoc_of% hj, Preadditive.add_comp, Category.assoc, Category.assoc, hφ₁, hφ₂]
        ext <;> simp
      comm₂₃ := by
        dsimp only [ShortComplex.pull, ShortComplex.biprod]
        simpa [hφ, c] using hb₁ =≫ γ }
  have hn := ((h₁.biprod h₂).pull d).extClass_naturality hT ψ
  have hp := (h₁.biprod h₂).extClass_pull d
  have hs := h₁.extClass_biprod h₂
  dsimp only [ψ, ShortComplex.pull, ShortComplex.biprod] at hn hp hs
  rw [hp, hs] at hn
  rw [← hn]
  simp [d]

end CategoryTheory.ShortComplex
