/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.TwoTermComplex.Monoidal.Basic

/-!
# Pullback and maps of complexes preserve addition on `h¹/h⁰`

Let `K` be a presheaf of two-term complexes `E⁰ ⟶ E¹` of abelian groups whose quotient groupoids
form a prestack. The sections over `U` of the stack `h¹/h⁰(K)` are a strictly commutative Picard
groupoid (`TauCeti.Stack.quotientGroupoidStack.picardGroupoid`). This file shows that the functors
between these groupoids given by pullback along a morphism `V ⟶ U` and by a morphism `K ⟶ K'` of
complexes are symmetric monoidal, and that the isomorphisms comparing them are monoidal.

## Main declarations

* `TauCeti.Stack.quotientGroupoidStack.braidedPullFunctor`: pullback along `V ⟶ U` preserves
  addition.
* `TauCeti.Stack.quotientGroupoidStack.braidedMapFunctor`: the functor induced by a morphism of
  complexes preserves addition.
* `TauCeti.Stack.quotientGroupoidStack.pullFunctorμ_comp_pullFunctorId_hom_app`,
  `TauCeti.Stack.quotientGroupoidStack.pullFunctorμ_comp_pullFunctorComp_hom_app`,
  `TauCeti.Stack.quotientGroupoidStack.mapFunctorμ_comp_stackificationMapNatIso_hom_app`: the
  comparison isomorphisms are compatible with addition.

## References

* P. Deligne, *La formule de dualité globale*, SGA 4, Exposé XVIII, §1.4.
* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §2.
-/

public noncomputable section

universe w v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor MonoidalCategory

namespace TauCeti.Stack.quotientGroupoidStack

open Stackification

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {K K' : Cᵒᵖ ⥤ Arrow AddCommGrpCat.{w}} {U V W : C} [HasPullbacks C]
  [(quotientGroupoid K).IsPrestack J] [(quotientGroupoid K').IsPrestack J]

section Pullback

variable (q : V ⟶ U) (A B : Obj.{v} J (quotientGroupoid K) U)

omit [(quotientGroupoid K).IsPrestack J] in
variable {A B} in
/-- Local sections of `q^* A + q^* B` and of `q^* (A + B)` over the same morphism to `V` have
components in `A` over the same morphism to `U`. -/
lemma pullFunctor_fst_eq ⦃T : C⦄ ⦃i j : A.ι × B.ι⦄
    {a : T ⟶ pullback (pullback.snd (A.f i.1) q) (pullback.snd (B.f i.2) q)}
    {b : T ⟶ pullback (tensorCover A B j) q}
    (h : a ≫ pullback.fst _ _ ≫ pullback.snd _ _ = b ≫ pullback.snd _ _) :
    (a ≫ pullback.fst _ _ ≫ pullback.fst _ _) ≫ A.f i.1 =
      (b ≫ pullback.fst _ _ ≫ pullback.fst _ _) ≫ A.f j.1 := by
  have h' : b ≫ pullback.fst _ _ ≫ tensorCover A B j = b ≫ pullback.snd _ _ ≫ q :=
    congrArg (b ≫ ·) pullback.condition
  simp only [Category.assoc, pullback.condition (f := A.f i.1), reassoc_of% h]
  exact h'.symm

omit [(quotientGroupoid K).IsPrestack J] in
variable {A B} in
/-- Local sections of `q^* A + q^* B` and of `q^* (A + B)` over the same morphism to `V` have
components in `B` over the same morphism to `U`. -/
lemma pullFunctor_snd_eq ⦃T : C⦄ ⦃i j : A.ι × B.ι⦄
    {a : T ⟶ pullback (pullback.snd (A.f i.1) q) (pullback.snd (B.f i.2) q)}
    {b : T ⟶ pullback (tensorCover A B j) q}
    (h : a ≫ pullback.fst _ _ ≫ pullback.snd _ _ = b ≫ pullback.snd _ _) :
    (a ≫ pullback.snd _ _ ≫ pullback.fst _ _) ≫ B.f i.2 =
      (b ≫ pullback.fst _ _ ≫ pullback.snd _ _) ≫ B.f j.2 := by
  have h' : b ≫ pullback.fst _ _ ≫ tensorCover A B j = b ≫ pullback.snd _ _ ≫ q :=
    congrArg (b ≫ ·) pullback.condition
  have h'' : a ≫ pullback.snd _ _ ≫ pullback.snd _ _ = b ≫ pullback.snd _ _ :=
    (congrArg (a ≫ ·) pullback.condition).symm.trans h
  simp only [Category.assoc, pullback.condition (f := B.f i.2), reassoc_of% h'',
    ← pullback.condition (f := A.f j.1)]
  exact h'.symm

variable (J K) in
/-- The comparison `0 ⟶ q^* 0`, with zero labels. -/
def pullFunctorε : 𝟙_ (Obj.{v} J (quotientGroupoid K) V) ⟶
    Obj.pullObj q (𝟙_ (Obj.{v} J (quotientGroupoid K) U)) :=
  homOfLabel (fun _ _ _ _ _ _ ↦ 0)
    (fun T i j a b _ ↦ by
      rw [sec_tensorUnit, sec_pullObj, sec_tensorUnit]
      simp only [map_zero, add_zero])
    (fun _ _ _ _ _ _ _ _ ↦ map_zero _)
    (fun T i i' j j' a a' b b' _ _ ha hb ↦ by
      refine congrArg₂ (· + ·) (transition_tensorUnit a a' ha) rfl |>.trans ?_
      rw [transition_pullObj, transition_tensorUnit])

/-- The comparison `q^* A + q^* B ⟶ q^* (A + B)`, labelled by transition sections. -/
def pullFunctorμ : Obj.pullObj q A ⊗ Obj.pullObj q B ⟶ Obj.pullObj q (A ⊗ B) :=
  homOfLabel (fun T (i : A.ι × B.ι) (j : A.ι × B.ι)
      (a : T ⟶ pullback (pullback.snd (A.f i.1) q) (pullback.snd (B.f i.2) q))
      (b : T ⟶ pullback (tensorCover A B j) q) h ↦
        transition A (a ≫ pullback.fst _ _ ≫ pullback.fst _ _)
          (b ≫ pullback.fst _ _ ≫ pullback.fst _ _)
          (pullFunctor_fst_eq q h) +
        transition B (a ≫ pullback.snd _ _ ≫ pullback.fst _ _)
          (b ≫ pullback.fst _ _ ≫ pullback.snd _ _)
          (pullFunctor_snd_eq q h))
    (fun T i j a b h ↦ by
      rw [sec_tensorObj, sec_pullObj, sec_pullObj, sec_pullObj, sec_tensorObj]
      simp only [map_add, TwoTermComplex.map_right_map_right, ← op_comp]
      exact (add_add_add_comm _ _ _ _).trans (congrArg₂ (· + ·)
        (d_transition_add A _ _ (pullFunctor_fst_eq q h))
        (d_transition_add B _ _ (pullFunctor_snd_eq q h))))
    (fun T i j a b h T' g ↦ by simp only [map_add, map_transition, Category.assoc])
    (fun T i i' j j' a a' b b' h h' ha hb ↦ by
      obtain ⟨s₁, h₁⟩ := exists_transition_eq_sub A T
      obtain ⟨s₂, h₂⟩ := exists_transition_eq_sub B T
      simp only [transition_tensorObj, transition_pullObj, tensorObj_f, Category.assoc, *]
      abel)

/-- The labels of `pullFunctorε` are zero. -/
@[simp]
lemma localLabel_pullFunctorε ⦃T : C⦄ ⦃i j : PUnit⦄ (a : T ⟶ V) (b : T ⟶ pullback (𝟙 U) q)
    (h : a ≫ 𝟙 V = b ≫ pullback.snd _ _) :
    localLabel (pullFunctorε J K q) (i := i) (j := j) a b h = 0 :=
  localLabel_homOfLabel (A := 𝟙_ (Obj.{v} J (quotientGroupoid K) V))
    (B := Obj.pullObj q (𝟙_ (Obj.{v} J (quotientGroupoid K) U))) _ _ _ _ a b h

variable {A B} in
/-- The labels of `pullFunctorμ` are sums of transition sections. -/
@[simp]
lemma localLabel_pullFunctorμ ⦃T : C⦄ ⦃i j : A.ι × B.ι⦄
    (a : T ⟶ pullback (pullback.snd (A.f i.1) q) (pullback.snd (B.f i.2) q))
    (b : T ⟶ pullback (tensorCover A B j) q)
    (h : a ≫ pullback.fst _ _ ≫ pullback.snd _ _ = b ≫ pullback.snd _ _) :
    localLabel (pullFunctorμ q A B) a b h =
      transition A (a ≫ pullback.fst _ _ ≫ pullback.fst _ _)
          (b ≫ pullback.fst _ _ ≫ pullback.fst _ _) (pullFunctor_fst_eq q h) +
        transition B (a ≫ pullback.snd _ _ ≫ pullback.fst _ _)
          (b ≫ pullback.fst _ _ ≫ pullback.snd _ _) (pullFunctor_snd_eq q h) :=
  localLabel_homOfLabel (A := Obj.pullObj q A ⊗ Obj.pullObj q B) (B := Obj.pullObj q (A ⊗ B))
    _ _ _ _ a b h

variable {A B} in
/-- The image `q^* φ : q^* A ⟶ q^* A'` of a morphism of `h¹/h⁰(K)`. -/
private abbrev pullMap {A' : Obj.{v} J (quotientGroupoid K) U} (φ : A ⟶ A') :
    Obj.pullObj q A ⟶ Obj.pullObj q A' :=
  (Obj.pullFunctor J (quotientGroupoid K) q).map φ

private lemma pullFunctorμ_natural_left {A A' : Obj.{v} J (quotientGroupoid K) U} (φ : A ⟶ A')
    (B : Obj.{v} J (quotientGroupoid K) U) :
    pullMap q φ ▷ Obj.pullObj q B ≫ pullFunctorμ q A' B = pullFunctorμ q A B ≫ pullMap q (φ ▷ B) :=
  hom_ext_of_sieve
    (J.intersection_covering (Obj.pullObj q A' ⊗ Obj.pullObj q B).mem (Obj.pullObj q (A ⊗ B)).mem)
    fun T _ _ a d h ⟨mb, mc⟩ ↦ by
    obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
    obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
    obtain ⟨s₁, t₁, hs₁, ht₁, h₁⟩ := exists_localLabel_eq_sub φ T
    obtain ⟨s₂, h₂⟩ := exists_transition_eq_sub B T
    rw [localLabel_comp _ _ a b d hb (hb.symm.trans h),
      localLabel_comp _ _ a c d hc (hc.symm.trans h)]
    simp only [localLabel_whiskerRight, localLabel_pullFunctorμ, localLabel_pullFunctor_map,
      transition_pullObj, tensorObj_f, tensorCover, Category.assoc, *]
    abel

private lemma pullFunctorμ_natural_right (A : Obj.{v} J (quotientGroupoid K) U)
    {B B' : Obj.{v} J (quotientGroupoid K) U} (ψ : B ⟶ B') :
    Obj.pullObj q A ◁ pullMap q ψ ≫ pullFunctorμ q A B' = pullFunctorμ q A B ≫ pullMap q (A ◁ ψ) :=
  hom_ext_of_sieve
    (J.intersection_covering (Obj.pullObj q A ⊗ Obj.pullObj q B').mem (Obj.pullObj q (A ⊗ B)).mem)
    fun T _ _ a d h ⟨mb, mc⟩ ↦ by
    obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
    obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
    obtain ⟨s₁, h₁⟩ := exists_transition_eq_sub A T
    obtain ⟨s₂, t₂, hs₂, ht₂, h₂⟩ := exists_localLabel_eq_sub ψ T
    rw [localLabel_comp _ _ a b d hb (hb.symm.trans h),
      localLabel_comp _ _ a c d hc (hc.symm.trans h)]
    simp only [localLabel_whiskerLeft, localLabel_pullFunctorμ, localLabel_pullFunctor_map,
      transition_pullObj, tensorObj_f, tensorCover, Category.assoc, *]
    abel

private lemma pullFunctorμ_associativity (D : Obj.{v} J (quotientGroupoid K) U) :
    pullFunctorμ q A B ▷ Obj.pullObj q D ≫ pullFunctorμ q (A ⊗ B) D ≫ pullMap q (α_ A B D).hom =
      (α_ (Obj.pullObj q A) (Obj.pullObj q B) (Obj.pullObj q D)).hom ≫
        Obj.pullObj q A ◁ pullFunctorμ q B D ≫ pullFunctorμ q A (B ⊗ D) :=
  hom_ext_of_sieve
    (J.intersection_covering
      (J.intersection_covering (Obj.pullObj q (A ⊗ B) ⊗ Obj.pullObj q D).mem
        (Obj.pullObj q ((A ⊗ B) ⊗ D)).mem)
      (J.intersection_covering (Obj.pullObj q A ⊗ Obj.pullObj q B ⊗ Obj.pullObj q D).mem
        (Obj.pullObj q A ⊗ Obj.pullObj q (B ⊗ D)).mem))
    fun T _ _ a d h ⟨⟨mb, mc⟩, mb', mc'⟩ ↦ by
    obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
    obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
    obtain ⟨_, b', hb'⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb'
    obtain ⟨_, c', hc'⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc'
    obtain ⟨s₁, h₁⟩ := exists_transition_eq_sub A T
    obtain ⟨s₂, h₂⟩ := exists_transition_eq_sub B T
    obtain ⟨s₃, h₃⟩ := exists_transition_eq_sub D T
    rw [localLabel_comp _ _ a b d hb (hb.symm.trans h),
      localLabel_comp _ _ b c d (hb.symm.trans hc) (hc.symm.trans h),
      localLabel_comp _ _ a b' d hb' (hb'.symm.trans h),
      localLabel_comp _ _ b' c' d (hb'.symm.trans hc') (hc'.symm.trans h)]
    simp only [localLabel_whiskerLeft, localLabel_whiskerRight, localLabel_pullFunctorμ,
      localLabel_pullFunctor_map, localLabel_associator_hom, transition_tensorObj,
      transition_pullObj, tensorObj_f, tensorCover, Category.assoc, *]
    abel

private lemma pullFunctorμ_left_unitality :
    (λ_ (Obj.pullObj q A)).hom = pullFunctorε J K q ▷ Obj.pullObj q A ≫
      pullFunctorμ q (𝟙_ _) A ≫ pullMap q (λ_ A).hom :=
  hom_ext_of_sieve
    (J.intersection_covering (Obj.pullObj q (𝟙_ _) ⊗ Obj.pullObj q A).mem
      (Obj.pullObj q (𝟙_ _ ⊗ A)).mem)
    fun T _ _ a d h ⟨mb, mc⟩ ↦ by
    obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
    obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
    obtain ⟨s, hs⟩ := exists_transition_eq_sub A T
    rw [localLabel_comp _ _ a b d hb (hb.symm.trans h),
      localLabel_comp _ _ b c d (hb.symm.trans hc) (hc.symm.trans h)]
    simp only [localLabel_whiskerRight, localLabel_pullFunctorε, localLabel_pullFunctorμ,
      localLabel_pullFunctor_map, localLabel_leftUnitor_hom, transition_tensorUnit,
      transition_pullObj, tensorObj_f, tensorUnit_f, tensorCover, Category.assoc, *]
    abel

private lemma pullFunctorμ_right_unitality :
    (ρ_ (Obj.pullObj q A)).hom = Obj.pullObj q A ◁ pullFunctorε J K q ≫
      pullFunctorμ q A (𝟙_ _) ≫ pullMap q (ρ_ A).hom :=
  hom_ext_of_sieve
    (J.intersection_covering (Obj.pullObj q A ⊗ Obj.pullObj q (𝟙_ _)).mem
      (Obj.pullObj q (A ⊗ 𝟙_ _)).mem)
    fun T _ _ a d h ⟨mb, mc⟩ ↦ by
    obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
    obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
    obtain ⟨s, hs⟩ := exists_transition_eq_sub A T
    rw [localLabel_comp _ _ a b d hb (hb.symm.trans h),
      localLabel_comp _ _ b c d (hb.symm.trans hc) (hc.symm.trans h)]
    simp only [localLabel_whiskerLeft, localLabel_pullFunctorε, localLabel_pullFunctorμ,
      localLabel_pullFunctor_map, localLabel_rightUnitor_hom, transition_tensorUnit,
      transition_pullObj, tensorObj_f, tensorUnit_f, tensorCover, Category.assoc, *]
    abel

private lemma pullFunctorμ_braided :
    pullFunctorμ q A B ≫ pullMap q (β_ A B).hom =
      (β_ (Obj.pullObj q A) (Obj.pullObj q B)).hom ≫ pullFunctorμ q B A :=
  hom_ext_of_sieve
    (J.intersection_covering (Obj.pullObj q (A ⊗ B)).mem (Obj.pullObj q B ⊗ Obj.pullObj q A).mem)
    fun T _ _ a d h ⟨mb, mc⟩ ↦ by
    obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
    obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
    obtain ⟨s₁, h₁⟩ := exists_transition_eq_sub A T
    obtain ⟨s₂, h₂⟩ := exists_transition_eq_sub B T
    rw [localLabel_comp _ _ a b d hb (hb.symm.trans h),
      localLabel_comp _ _ a c d hc (hc.symm.trans h)]
    simp only [localLabel_pullFunctorμ, localLabel_pullFunctor_map, localLabel_braiding_hom,
      transition_pullObj, tensorObj_f, tensorCover, Category.assoc, *]
    abel

/-- Pullback along `q : V ⟶ U` preserves addition on the sections of `h¹/h⁰(K)`. -/
instance braidedPullFunctor : (Obj.pullFunctor.{v} J (quotientGroupoid K) q).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := asIso (Y := (Obj.pullFunctor J _ q).obj (𝟙_ _)) (pullFunctorε J K q)
      μIso A B := asIso (X := (Obj.pullFunctor J _ q).obj A ⊗ (Obj.pullFunctor J _ q).obj B)
        (Y := (Obj.pullFunctor J _ q).obj (A ⊗ B)) (pullFunctorμ q A B)
      μIso_hom_natural_left := by exact pullFunctorμ_natural_left q
      μIso_hom_natural_right A ψ := by exact pullFunctorμ_natural_right q A ψ
      associativity := by exact pullFunctorμ_associativity q
      left_unitality := by exact pullFunctorμ_left_unitality q
      right_unitality := by exact pullFunctorμ_right_unitality q }
  braided A B := by exact pullFunctorμ_braided q A B

/-- The unit comparison of `Obj.pullFunctor` is `pullFunctorε`. -/
@[simp]
lemma pullFunctor_ε :
    Functor.LaxMonoidal.ε (Obj.pullFunctor.{v} J (quotientGroupoid K) q) = pullFunctorε J K q :=
  (rfl)

/-- The tensorator of `Obj.pullFunctor` is `pullFunctorμ`. -/
@[simp]
lemma pullFunctor_μ :
    Functor.LaxMonoidal.μ (Obj.pullFunctor.{v} J (quotientGroupoid K) q) A B = pullFunctorμ q A B :=
  (rfl)

end Pullback

section Map

variable (φ : K ⟶ K') (A B : Obj.{v} J (quotientGroupoid K) U)

variable (J U) in
/-- The comparison `0 ⟶ φ(0)`, with zero labels. -/
def mapFunctorε : 𝟙_ (Obj.{v} J (quotientGroupoid K') U) ⟶
    Obj.mapObj (quotientGroupoidMap φ) (𝟙_ (Obj.{v} J (quotientGroupoid K) U)) :=
  homOfLabel (fun _ _ _ _ _ _ ↦ 0)
    (fun T i j a b _ ↦ by
      rw [sec_tensorUnit, sec_mapObj, sec_tensorUnit]
      simp only [map_zero, add_zero])
    (fun _ _ _ _ _ _ _ _ ↦ map_zero _)
    (fun T i i' j j' a a' b b' _ _ ha hb ↦ by
      refine congrArg₂ (· + ·) (transition_tensorUnit a a' ha) rfl |>.trans ?_
      rw [transition_mapObj, transition_tensorUnit, map_zero])

/-- The comparison `φ(A) + φ(B) ⟶ φ(A + B)`, labelled by the images of transition sections. -/
def mapFunctorμ : Obj.mapObj (quotientGroupoidMap φ) A ⊗ Obj.mapObj (quotientGroupoidMap φ) B ⟶
    Obj.mapObj (quotientGroupoidMap φ) (A ⊗ B) :=
  homOfLabel (fun T (i j : A.ι × B.ι) (a : T ⟶ pullback (A.f i.1) (B.f i.2))
      (b : T ⟶ pullback (A.f j.1) (B.f j.2)) h ↦
        (φ.app _).left.hom (transition (A ⊗ B) a b h))
    (fun T i j a b h ↦ by
      rw [sec_tensorObj, sec_mapObj, sec_mapObj, sec_mapObj,
        ← TwoTermComplex.app_right_apply_hom, ← TwoTermComplex.app_right_map_right,
        ← TwoTermComplex.app_right_map_right, ← map_add, ← sec_tensorObj,
        ← TwoTermComplex.app_right_map_right]
      refine (congrArg (_ + ·)
        (TwoTermComplex.app_right_map_right φ a.op (sec (A ⊗ B) i)).symm).trans ?_
      rw [← map_add]
      exact congrArg _ (d_transition_add (A ⊗ B) a b h))
    (fun T i j a b h T' g ↦ by
      rw [← TwoTermComplex.app_left_map_left, map_transition])
    (fun T i i' j j' a a' b b' h h' ha hb ↦ by
      refine (congrArg₂ (· + ·) (transition_tensorObj _ _ a a' ha) rfl).trans ?_
      rw [transition_mapObj, transition_mapObj, transition_mapObj, ← map_add,
        ← transition_tensorObj, ← map_add, ← map_add, transition_add_transition,
        transition_add_transition]
      exact ha)

/-- The labels of `mapFunctorε` are zero. -/
@[simp]
lemma localLabel_mapFunctorε ⦃T : C⦄ ⦃i j : PUnit⦄ (a b : T ⟶ U) (h : a ≫ 𝟙 U = b ≫ 𝟙 U) :
    localLabel (mapFunctorε J U φ) (i := i) (j := j) a b h = 0 :=
  localLabel_homOfLabel (A := 𝟙_ (Obj.{v} J (quotientGroupoid K') U))
    (B := Obj.mapObj (quotientGroupoidMap φ) (𝟙_ (Obj.{v} J (quotientGroupoid K) U)))
    _ _ _ _ a b h

variable {A B} in
/-- The labels of `mapFunctorμ` are the images of transition sections. -/
@[simp]
lemma localLabel_mapFunctorμ ⦃T : C⦄ ⦃i j : A.ι × B.ι⦄ (a : T ⟶ pullback (A.f i.1) (B.f i.2))
    (b : T ⟶ pullback (A.f j.1) (B.f j.2)) (h : a ≫ tensorCover A B i = b ≫ tensorCover A B j) :
    localLabel (mapFunctorμ φ A B) a b h = (φ.app _).left.hom (transition (A ⊗ B) a b h) :=
  localLabel_homOfLabel
    (A := Obj.mapObj (quotientGroupoidMap φ) A ⊗ Obj.mapObj (quotientGroupoidMap φ) B)
    (B := Obj.mapObj (quotientGroupoidMap φ) (A ⊗ B))    _ _ _ _ a b h

/-- The image `φ(A)` of an object of `h¹/h⁰(K)`. -/
private abbrev mapO : Obj.{v} J (quotientGroupoid K') U :=
  Obj.mapObj (quotientGroupoidMap φ) A

variable {A} in
/-- The image `φ(χ) : φ(A) ⟶ φ(A')` of a morphism of `h¹/h⁰(K)`. -/
private abbrev mapMap {A' : Obj.{v} J (quotientGroupoid K) U} (χ : A ⟶ A') :
    mapO φ A ⟶ mapO φ A' :=
  (Obj.mapFunctor J (quotientGroupoidMap φ) U).map χ

private lemma mapFunctorμ_natural_left {A A' : Obj.{v} J (quotientGroupoid K) U} (χ : A ⟶ A')
    (B : Obj.{v} J (quotientGroupoid K) U) :
    mapMap φ χ ▷ mapO φ B ≫ mapFunctorμ φ A' B = mapFunctorμ φ A B ≫ mapMap φ (χ ▷ B) :=
  hom_ext_of_sieve (J.intersection_covering (mapO φ A' ⊗ mapO φ B).mem (mapO φ (A ⊗ B)).mem)
    fun T _ _ a d h ⟨mb, mc⟩ ↦ by
    obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
    obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
    obtain ⟨s₁, t₁, hs₁, ht₁, h₁⟩ := exists_localLabel_eq_sub χ T
    obtain ⟨s₂, h₂⟩ := exists_transition_eq_sub B T
    rw [localLabel_comp _ _ a b d hb (hb.symm.trans h),
      localLabel_comp _ _ a c d hc (hc.symm.trans h)]
    simp only [localLabel_whiskerRight, localLabel_mapFunctorμ, localLabel_mapFunctor_map,
      transition_mapObj, transition_tensorObj, map_add, map_sub, *]
    abel

private lemma mapFunctorμ_natural_right (A : Obj.{v} J (quotientGroupoid K) U)
    {B B' : Obj.{v} J (quotientGroupoid K) U} (ψ : B ⟶ B') :
    mapO φ A ◁ mapMap φ ψ ≫ mapFunctorμ φ A B' = mapFunctorμ φ A B ≫ mapMap φ (A ◁ ψ) :=
  hom_ext_of_sieve (J.intersection_covering (mapO φ A ⊗ mapO φ B').mem (mapO φ (A ⊗ B)).mem)
    fun T _ _ a d h ⟨mb, mc⟩ ↦ by
    obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
    obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
    obtain ⟨s₁, h₁⟩ := exists_transition_eq_sub A T
    obtain ⟨s₂, t₂, hs₂, ht₂, h₂⟩ := exists_localLabel_eq_sub ψ T
    rw [localLabel_comp _ _ a b d hb (hb.symm.trans h),
      localLabel_comp _ _ a c d hc (hc.symm.trans h)]
    simp only [localLabel_whiskerLeft, localLabel_mapFunctorμ, localLabel_mapFunctor_map,
      transition_mapObj, transition_tensorObj, map_add, map_sub, *]
    abel

private lemma mapFunctorμ_associativity (D : Obj.{v} J (quotientGroupoid K) U) :
    mapFunctorμ φ A B ▷ mapO φ D ≫ mapFunctorμ φ (A ⊗ B) D ≫ mapMap φ (α_ A B D).hom =
      (α_ (mapO φ A) (mapO φ B) (mapO φ D)).hom ≫
        mapO φ A ◁ mapFunctorμ φ B D ≫ mapFunctorμ φ A (B ⊗ D) :=
  hom_ext_of_sieve
    (J.intersection_covering
      (J.intersection_covering (mapO φ (A ⊗ B) ⊗ mapO φ D).mem (mapO φ ((A ⊗ B) ⊗ D)).mem)
      (J.intersection_covering (mapO φ A ⊗ mapO φ B ⊗ mapO φ D).mem
        (mapO φ A ⊗ mapO φ (B ⊗ D)).mem))
    fun T _ _ a d h ⟨⟨mb, mc⟩, mb', mc'⟩ ↦ by
    obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
    obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
    obtain ⟨_, b', hb'⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb'
    obtain ⟨_, c', hc'⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc'
    obtain ⟨s₁, h₁⟩ := exists_transition_eq_sub A T
    obtain ⟨s₂, h₂⟩ := exists_transition_eq_sub B T
    obtain ⟨s₃, h₃⟩ := exists_transition_eq_sub D T
    rw [localLabel_comp _ _ a b d hb (hb.symm.trans h),
      localLabel_comp _ _ b c d (hb.symm.trans hc) (hc.symm.trans h),
      localLabel_comp _ _ a b' d hb' (hb'.symm.trans h),
      localLabel_comp _ _ b' c' d (hb'.symm.trans hc') (hc'.symm.trans h)]
    simp only [localLabel_whiskerLeft, localLabel_whiskerRight, localLabel_mapFunctorμ,
      localLabel_mapFunctor_map, localLabel_associator_hom, transition_tensorObj,
      transition_mapObj, tensorObj_f, tensorCover, Category.assoc,
      map_add, map_sub, *]
    abel

private lemma mapFunctorμ_left_unitality :
    (λ_ (mapO φ A)).hom = mapFunctorε J U φ ▷ mapO φ A ≫
      mapFunctorμ φ (𝟙_ _) A ≫ mapMap φ (λ_ A).hom :=
  hom_ext_of_sieve (J.intersection_covering (mapO φ (𝟙_ _) ⊗ mapO φ A).mem (mapO φ (𝟙_ _ ⊗ A)).mem)
    fun T _ _ a d h ⟨mb, mc⟩ ↦ by
    obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
    obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
    obtain ⟨s, hs⟩ := exists_transition_eq_sub A T
    rw [localLabel_comp _ _ a b d hb (hb.symm.trans h),
      localLabel_comp _ _ b c d (hb.symm.trans hc) (hc.symm.trans h)]
    simp only [localLabel_whiskerRight, localLabel_mapFunctorε, localLabel_mapFunctorμ,
      localLabel_mapFunctor_map, localLabel_leftUnitor_hom, transition_tensorUnit,
      transition_mapObj, transition_tensorObj, tensorUnit_f,
      map_add, map_sub, map_zero, *]
    abel

private lemma mapFunctorμ_right_unitality :
    (ρ_ (mapO φ A)).hom = mapO φ A ◁ mapFunctorε J U φ ≫
      mapFunctorμ φ A (𝟙_ _) ≫ mapMap φ (ρ_ A).hom :=
  hom_ext_of_sieve (J.intersection_covering (mapO φ A ⊗ mapO φ (𝟙_ _)).mem (mapO φ (A ⊗ 𝟙_ _)).mem)
    fun T _ _ a d h ⟨mb, mc⟩ ↦ by
    obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
    obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
    obtain ⟨s, hs⟩ := exists_transition_eq_sub A T
    rw [localLabel_comp _ _ a b d hb (hb.symm.trans h),
      localLabel_comp _ _ b c d (hb.symm.trans hc) (hc.symm.trans h)]
    simp only [localLabel_whiskerLeft, localLabel_mapFunctorε, localLabel_mapFunctorμ,
      localLabel_mapFunctor_map, localLabel_rightUnitor_hom, transition_tensorUnit,
      transition_mapObj, transition_tensorObj, tensorUnit_f,
      map_add, map_sub, map_zero, *]
    abel

private lemma mapFunctorμ_braided :
    mapFunctorμ φ A B ≫ mapMap φ (β_ A B).hom =
      (β_ (mapO φ A) (mapO φ B)).hom ≫ mapFunctorμ φ B A :=
  hom_ext_of_sieve (J.intersection_covering (mapO φ (A ⊗ B)).mem (mapO φ B ⊗ mapO φ A).mem)
    fun T _ _ a d h ⟨mb, mc⟩ ↦ by
    obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
    obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
    obtain ⟨s₁, h₁⟩ := exists_transition_eq_sub A T
    obtain ⟨s₂, h₂⟩ := exists_transition_eq_sub B T
    rw [localLabel_comp _ _ a b d hb (hb.symm.trans h),
      localLabel_comp _ _ a c d hc (hc.symm.trans h)]
    simp only [localLabel_mapFunctorμ, localLabel_mapFunctor_map, localLabel_braiding_hom,
      transition_mapObj, transition_tensorObj, map_add, map_sub, *]
    abel

/-- The functor `h¹/h⁰(K) ⟶ h¹/h⁰(K')` induced by `φ : K ⟶ K'` preserves addition. -/
instance braidedMapFunctor :
    (Obj.mapFunctor.{v} J (quotientGroupoidMap φ) U).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := asIso (Y := (Obj.mapFunctor J (quotientGroupoidMap φ) U).obj (𝟙_ _))
        (mapFunctorε J U φ)
      μIso A B := asIso
        (X := (Obj.mapFunctor J (quotientGroupoidMap φ) U).obj A ⊗
          (Obj.mapFunctor J (quotientGroupoidMap φ) U).obj B)
        (Y := (Obj.mapFunctor J (quotientGroupoidMap φ) U).obj (A ⊗ B)) (mapFunctorμ φ A B)
      μIso_hom_natural_left := by exact mapFunctorμ_natural_left φ
      μIso_hom_natural_right A ψ := by exact mapFunctorμ_natural_right φ A ψ
      associativity := by exact mapFunctorμ_associativity φ
      left_unitality := by exact mapFunctorμ_left_unitality φ
      right_unitality := by exact mapFunctorμ_right_unitality φ }
  braided A B := by exact mapFunctorμ_braided φ A B

/-- The unit comparison of `Obj.mapFunctor` is `mapFunctorε`. -/
@[simp]
lemma mapFunctor_ε :
    Functor.LaxMonoidal.ε (Obj.mapFunctor.{v} J (quotientGroupoidMap φ) U) = mapFunctorε J U φ :=
  (rfl)

/-- The tensorator of `Obj.mapFunctor` is `mapFunctorμ`. -/
@[simp]
lemma mapFunctor_μ :
    Functor.LaxMonoidal.μ (Obj.mapFunctor.{v} J (quotientGroupoidMap φ) U) A B =
      mapFunctorμ φ A B :=
  (rfl)

end Map

section Comparison

variable (A B : Obj.{v} J (quotientGroupoid K) U)

variable (J K U) in
/-- The isomorphism `(𝟙 U)^* ≅ 𝟭` is compatible with zero. -/
lemma pullFunctorε_comp_pullFunctorId_hom_app : pullFunctorε J K (𝟙 U) ≫
    (Obj.pullFunctorId J (quotientGroupoid K) U).hom.app (𝟙_ _) = 𝟙 (𝟙_ _) :=
  hom_ext_of_sieve (Obj.pullObj (𝟙 U) (𝟙_ (Obj.{v} J (quotientGroupoid K) U))).mem
    fun T _ _ a d h mb ↦ by
    obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
    refine (localLabel_comp (B := Obj.pullObj (𝟙 U) (𝟙_ _)) (D := 𝟙_ _) _ _ a b d hb
      (hb.symm.trans h)).trans ?_
    simp only [localLabel_pullFunctorε, localLabel_pullFunctorId_hom_app, localLabel_id,
      transition_tensorUnit, add_zero]

/-- The isomorphism `(𝟙 U)^* ≅ 𝟭` is compatible with addition. -/
lemma pullFunctorμ_comp_pullFunctorId_hom_app : pullFunctorμ (𝟙 U) A B ≫
    (Obj.pullFunctorId J (quotientGroupoid K) U).hom.app (A ⊗ B) =
      (Obj.pullFunctorId J (quotientGroupoid K) U).hom.app A ⊗ₘ
        (Obj.pullFunctorId J (quotientGroupoid K) U).hom.app B :=
  hom_ext_of_sieve (Obj.pullObj (𝟙 U) (A ⊗ B)).mem
    fun T _ _ a d h mb ↦ by
    obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
    obtain ⟨s₁, h₁⟩ := exists_transition_eq_sub A T
    obtain ⟨s₂, h₂⟩ := exists_transition_eq_sub B T
    refine (localLabel_comp (B := Obj.pullObj (𝟙 U) (A ⊗ B)) (D := A ⊗ B) _ _ a b d hb
      (hb.symm.trans h)).trans (.trans ?_
        (localLabel_tensorHom (A := Obj.pullObj (𝟙 U) A) (B := Obj.pullObj (𝟙 U) B) _ _ a d h).symm)
    simp only [localLabel_pullFunctorμ, localLabel_pullFunctorId_hom_app, transition_tensorObj,
      tensorObj_f, tensorCover, Category.assoc, *]
    abel

variable (J K) in
/-- The isomorphism `(r ≫ q)^* ≅ r^* q^*` is compatible with zero. -/
lemma pullFunctorε_comp_pullFunctorComp_hom_app (q : V ⟶ U) (r : W ⟶ V) (rq : W ⟶ U)
    (hq : r ≫ q = rq) :
    pullFunctorε J K rq ≫ (Obj.pullFunctorComp J (quotientGroupoid K) q r rq hq).hom.app (𝟙_ _) =
      pullFunctorε J K r ≫
        (Obj.pullFunctor J (quotientGroupoid K) r).map (pullFunctorε J K q) := by
  exact hom_ext_of_sieve (B := Obj.pullObj r (Obj.pullObj q (𝟙_ _)))
    (J.intersection_covering (Obj.pullObj rq (𝟙_ (Obj.{v} J (quotientGroupoid K) U))).mem
      (Obj.pullObj r (𝟙_ (Obj.{v} J (quotientGroupoid K) V))).mem)
    fun T _ _ a d h ⟨mb, mc⟩ ↦ by
    obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
    obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
    refine (localLabel_comp (B := Obj.pullObj rq (𝟙_ _))
      (D := Obj.pullObj r (Obj.pullObj q (𝟙_ _))) _ _ a b d hb
      (hb.symm.trans h)).trans (.trans ?_ (localLabel_comp (B := Obj.pullObj r (𝟙_ _))
        (D := Obj.pullObj r (Obj.pullObj q (𝟙_ _))) _ (pullMap r _) a c d hc
        (hc.symm.trans h)).symm)
    simp only [localLabel_pullFunctorε, localLabel_pullFunctorComp_hom_app,
      localLabel_pullFunctor_map, transition_tensorUnit]

/-- The isomorphism `(r ≫ q)^* ≅ r^* q^*` is compatible with addition. -/
lemma pullFunctorμ_comp_pullFunctorComp_hom_app (q : V ⟶ U) (r : W ⟶ V) (rq : W ⟶ U)
    (hq : r ≫ q = rq) :
    pullFunctorμ rq A B ≫ (Obj.pullFunctorComp J (quotientGroupoid K) q r rq hq).hom.app (A ⊗ B) =
      ((Obj.pullFunctorComp J (quotientGroupoid K) q r rq hq).hom.app A ⊗ₘ
        (Obj.pullFunctorComp J (quotientGroupoid K) q r rq hq).hom.app B) ≫
          pullFunctorμ r (Obj.pullObj q A) (Obj.pullObj q B) ≫
            (Obj.pullFunctor J (quotientGroupoid K) r).map (pullFunctorμ q A B) := by
  exact hom_ext_of_sieve (A := Obj.pullObj rq A ⊗ Obj.pullObj rq B)
    (B := Obj.pullObj r (Obj.pullObj q (A ⊗ B)))
    (J.intersection_covering
      (J.intersection_covering (Obj.pullObj rq (A ⊗ B)).mem
        (Obj.pullObj r (Obj.pullObj q A) ⊗ Obj.pullObj r (Obj.pullObj q B)).mem)
      (Obj.pullObj r (Obj.pullObj q A ⊗ Obj.pullObj q B)).mem)
    fun T _ _ a d h ⟨⟨mb, mc⟩, mc'⟩ ↦ by
    obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
    obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
    obtain ⟨_, c', hc'⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc'
    obtain ⟨s₁, h₁⟩ := exists_transition_eq_sub A T
    obtain ⟨s₂, h₂⟩ := exists_transition_eq_sub B T
    refine (localLabel_comp (B := Obj.pullObj rq (A ⊗ B))
      (D := Obj.pullObj r (Obj.pullObj q (A ⊗ B))) _ _ a b d hb (hb.symm.trans h)).trans
      (.trans ?_ (localLabel_comp
        (B := Obj.pullObj r (Obj.pullObj q A) ⊗ Obj.pullObj r (Obj.pullObj q B))
        (D := Obj.pullObj r (Obj.pullObj q (A ⊗ B)))
        _ (pullFunctorμ r (Obj.pullObj q A) (Obj.pullObj q B) ≫ pullMap r (pullFunctorμ q A B))
        a c d hc (hc.symm.trans h)).symm)
    rw [localLabel_comp _ (pullMap r (pullFunctorμ q A B)) c c' d (hc.symm.trans hc')
      (hc'.symm.trans h)]
    refine .trans ?_ (congrArg (· + _) (localLabel_tensorHom (A := Obj.pullObj rq A)
      (B := Obj.pullObj rq B) (A' := Obj.pullObj r (Obj.pullObj q A))
      (B' := Obj.pullObj r (Obj.pullObj q B)) _ _ a c hc).symm)
    simp only [localLabel_pullFunctorμ, localLabel_pullFunctorComp_hom_app,
      localLabel_pullFunctor_map, transition_pullObj, transition_tensorObj, tensorObj_f,
      tensorCover, Category.assoc, *]
    abel

variable (J) in
/-- The isomorphism comparing pullback with the functor induced by a morphism `φ` of complexes is
compatible with zero. -/
lemma mapFunctorε_comp_stackificationMapNatIso_hom_app (φ : K ⟶ K') (q : V ⟶ U) :
    mapFunctorε J V φ ≫ (Obj.mapFunctor J (quotientGroupoidMap φ) V).map (pullFunctorε J K q) ≫
        (stackificationMapNatIso J (quotientGroupoidMap φ) q).hom.app (𝟙_ _) =
      pullFunctorε J K' q ≫
        (Obj.pullFunctor J (quotientGroupoid K') q).map (mapFunctorε J U φ) := by
  exact hom_ext_of_sieve (B := Obj.pullObj q (mapO φ (𝟙_ _)))
    (J.intersection_covering
      (J.intersection_covering (mapO φ (𝟙_ _)).mem (mapO φ (Obj.pullObj q (𝟙_ _))).mem)
      (Obj.pullObj q (𝟙_ (Obj.{v} J (quotientGroupoid K') U))).mem)
    fun T _ _ a d h ⟨⟨mb, mc⟩, mc'⟩ ↦ by
    obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
    obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
    obtain ⟨_, c', hc'⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc'
    refine (localLabel_comp (B := mapO φ (𝟙_ _)) (D := Obj.pullObj q (mapO φ (𝟙_ _)))
      _ (mapMap φ (pullFunctorε J K q) ≫ _) a b d hb (hb.symm.trans h)).trans ?_
    refine (congrArg (_ + ·) (localLabel_comp (B := mapO φ (Obj.pullObj q (𝟙_ _)))
      (D := Obj.pullObj q (mapO φ (𝟙_ _))) (mapMap φ (pullFunctorε J K q)) _ b c d
      (hb.symm.trans hc) (hc.symm.trans h))).trans (.trans ?_
        (localLabel_comp (B := Obj.pullObj q (𝟙_ _)) (D := Obj.pullObj q (mapO φ (𝟙_ _)))
          _ (pullMap q (mapFunctorε J U φ)) a c' d hc' (hc'.symm.trans h)).symm)
    simp only [localLabel_pullFunctorε, localLabel_mapFunctorε, localLabel_mapFunctor_map,
      localLabel_stackificationMapNatIso_hom_app, localLabel_pullFunctor_map,
      transition_tensorUnit, map_zero, add_zero]

/-- The isomorphism comparing pullback with the functor induced by a morphism `φ` of complexes is
compatible with addition. -/
lemma mapFunctorμ_comp_stackificationMapNatIso_hom_app (φ : K ⟶ K') (q : V ⟶ U) :
    mapFunctorμ φ (Obj.pullObj q A) (Obj.pullObj q B) ≫
        (Obj.mapFunctor J (quotientGroupoidMap φ) V).map (pullFunctorμ q A B) ≫
          (stackificationMapNatIso J (quotientGroupoidMap φ) q).hom.app (A ⊗ B) =
      ((stackificationMapNatIso J (quotientGroupoidMap φ) q).hom.app A ⊗ₘ
        (stackificationMapNatIso J (quotientGroupoidMap φ) q).hom.app B) ≫
          pullFunctorμ q (Obj.mapObj (quotientGroupoidMap φ) A)
            (Obj.mapObj (quotientGroupoidMap φ) B) ≫
              (Obj.pullFunctor J (quotientGroupoid K') q).map (mapFunctorμ φ A B) := by
  exact hom_ext_of_sieve (A := mapO φ (Obj.pullObj q A) ⊗ mapO φ (Obj.pullObj q B))
    (B := Obj.pullObj q (mapO φ (A ⊗ B)))
    (J.intersection_covering
      (J.intersection_covering (mapO φ (Obj.pullObj q A ⊗ Obj.pullObj q B)).mem
        (mapO φ (Obj.pullObj q (A ⊗ B))).mem)
      (J.intersection_covering (Obj.pullObj q (mapO φ A) ⊗ Obj.pullObj q (mapO φ B)).mem
        (Obj.pullObj q (mapO φ A ⊗ mapO φ B)).mem))
    fun T _ _ a d h ⟨⟨mb, mb'⟩, mc, mc'⟩ ↦ by
    obtain ⟨_, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb
    obtain ⟨_, b', hb'⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mb'
    obtain ⟨_, c, hc⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc
    obtain ⟨_, c', hc'⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 mc'
    obtain ⟨s₁, h₁⟩ := exists_transition_eq_sub A T
    obtain ⟨s₂, h₂⟩ := exists_transition_eq_sub B T
    refine (localLabel_comp (B := mapO φ (Obj.pullObj q A ⊗ Obj.pullObj q B))
      (D := Obj.pullObj q (mapO φ (A ⊗ B))) _ (mapMap φ (pullFunctorμ q A B) ≫ _) a b d hb
      (hb.symm.trans h)).trans ?_
    refine (congrArg (_ + ·) (localLabel_comp (B := mapO φ (Obj.pullObj q (A ⊗ B)))
      (D := Obj.pullObj q (mapO φ (A ⊗ B))) (mapMap φ (pullFunctorμ q A B)) _ b b' d
      (hb.symm.trans hb') (hb'.symm.trans h))).trans (.trans ?_
        (localLabel_comp (B := Obj.pullObj q (mapO φ A) ⊗ Obj.pullObj q (mapO φ B))
          (D := Obj.pullObj q (mapO φ (A ⊗ B))) _
          (pullFunctorμ q (mapO φ A) (mapO φ B) ≫ pullMap q (mapFunctorμ φ A B)) a c d hc
          (hc.symm.trans h)).symm)
    rw [localLabel_comp _ (pullMap q (mapFunctorμ φ A B)) c c' d (hc.symm.trans hc')
      (hc'.symm.trans h)]
    refine .trans ?_ (congrArg (· + _) (localLabel_tensorHom (A := mapO φ (Obj.pullObj q A))
      (B := mapO φ (Obj.pullObj q B)) (A' := Obj.pullObj q (mapO φ A))
      (B' := Obj.pullObj q (mapO φ B)) _ _ a c hc).symm)
    simp only [localLabel_pullFunctorμ, localLabel_mapFunctorμ, localLabel_mapFunctor_map,
      localLabel_stackificationMapNatIso_hom_app, localLabel_pullFunctor_map,
      transition_pullObj, transition_mapObj, transition_tensorObj, tensorObj_f, tensorCover,
      Category.assoc, map_add, map_sub, *]
    abel

end Comparison

end TauCeti.Stack.quotientGroupoidStack

end
