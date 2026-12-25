/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Right adjoints from finite generators

The construction of a right adjoint to a right exact functor on a finite linear category
starts with a finite sum of a generator and an evaluation morphism. The largest
subobject killed by that morphism supplies the quotient through which evaluation descends.
The ascending chain condition makes this largest subobject exist. Additivity and preservation
of epimorphisms ensure that the killed subobjects are closed under binary suprema.

Evaluation on the quotient detects morphisms from every object. Finite generation supplies
their existence by descending morphisms from finite sums through a generator presentation.
The resulting Hom equivalences construct `finiteGeneratorRightAdjoint` and the actual
adjunction `finiteGeneratorAdjunction`. This needs only finite-dimensional spaces of maps
from the image of the generator to target objects, and Noetherian source objects.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §1.8.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  (F : C ⥤ D) [F.PreservesEpimorphisms]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The image of a morphism is killed by evaluation whenever the morphism itself is killed. -/
lemma map_imageSubobject_arrow_comp_eq_zero {A B : C} {Y : D}
    (f : A ⟶ B) (e : F.obj B ⟶ Y) (h : F.map f ≫ e = 0) :
    F.map (imageSubobject f).arrow ≫ e = 0 := by
  apply (cancel_epi (F.map (factorThruImageSubobject f))).1
  rw [← Category.assoc, ← F.map_comp, imageSubobject_arrow_comp, comp_zero]
  exact h

variable [F.Additive]

/-- The subobjects killed by a fixed evaluation morphism are closed under binary suprema. -/
lemma map_sup_arrow_comp_eq_zero {A : C} {Y : D} (e : F.obj A ⟶ Y)
    (S T : Subobject A) (hS : F.map S.arrow ≫ e = 0) (hT : F.map T.arrow ≫ e = 0) :
    F.map (S ⊔ T).arrow ≫ e = 0 := by
  rw [Subobject.sup_eq_imageSubobject]
  apply F.map_imageSubobject_arrow_comp_eq_zero
  let p : (S : C) ⨿ (T : C) ⟶ A := coprod.desc S.arrow T.arrow
  have h₁ : F.map (coprod.inl : (S : C) ⟶ (S : C) ⨿ (T : C)) ≫ F.map p ≫ e = 0 := by
    simpa only [← F.map_comp_assoc, p, coprod.inl_desc] using hS
  have h₂ : F.map (coprod.inr : (T : C) ⟶ (S : C) ⨿ (T : C)) ≫ F.map p ≫ e = 0 := by
    simpa only [← F.map_comp_assoc, p, coprod.inr_desc] using hT
  apply (isColimitOfPreserves F (coprodIsCoprod (S : C) (T : C))).hom_ext
  rintro ⟨j⟩
  cases j
  -- The two components of the mapped binary cofan are the mapped coproduct inclusions.
  · change F.map (coprod.inl : (S : C) ⟶ (S : C) ⨿ (T : C)) ≫
      F.map (coprod.desc S.arrow T.arrow) ≫ e = F.map coprod.inl ≫ 0
    simpa only [p, comp_zero] using h₁
  · change F.map (coprod.inr : (T : C) ⟶ (S : C) ⨿ (T : C)) ≫
      F.map (coprod.desc S.arrow T.arrow) ≫ e = F.map coprod.inr ≫ 0
    simpa only [p, comp_zero] using h₂

/-- On a Noetherian object there is a greatest subobject killed by evaluation. -/
theorem exists_isGreatest_killedSubobject {A : C} [IsNoetherianObject A] {Y : D}
    (e : F.obj A ⟶ Y) :
    ∃ S : Subobject A, IsGreatest {T | F.map T.arrow ≫ e = 0} S := by
  let K : Set (Subobject A) := {S | F.map S.arrow ≫ e = 0}
  have hK : K.Nonempty := ⟨⊥, by simp [K]⟩
  let S := Function.argmaxOn (fun S : Subobject A ↦ S) K hK
  have hS : S ∈ K := Function.argmaxOn_mem _ K hK
  refine ⟨S, hS, fun T hT ↦ ?_⟩
  have hST : S ⊔ T ∈ K := F.map_sup_arrow_comp_eq_zero e S T hS hT
  have hmax : ¬ S < S ⊔ T := Function.not_argmaxOn_lt (fun S : Subobject A ↦ S) K hST
  exact le_sup_right.trans_eq (eq_of_le_of_not_lt le_sup_left hmax).symm

variable {A : C} [IsNoetherianObject A] {Y : D}

/-- The greatest subobject killed by evaluation. -/
noncomputable def killedSubobject (e : F.obj A ⟶ Y) : Subobject A :=
  (F.exists_isGreatest_killedSubobject e).choose

@[simp]
lemma map_killedSubobject_arrow_comp (e : F.obj A ⟶ Y) :
    F.map (F.killedSubobject e).arrow ≫ e = 0 :=
  (F.exists_isGreatest_killedSubobject e).choose_spec.1

/-- Every killed subobject is contained in `killedSubobject`. -/
lemma le_killedSubobject (e : F.obj A ⟶ Y) (T : Subobject A)
    (hT : F.map T.arrow ≫ e = 0) : T ≤ F.killedSubobject e :=
  (F.exists_isGreatest_killedSubobject e).choose_spec.2 hT

/-- A subobject lies in the greatest killed subobject exactly when evaluation kills it. -/
lemma le_killedSubobject_iff (e : F.obj A ⟶ Y) (T : Subobject A) :
    T ≤ F.killedSubobject e ↔ F.map T.arrow ≫ e = 0 := by
  refine ⟨fun h ↦ ?_, F.le_killedSubobject e T⟩
  rw [← Subobject.ofLE_arrow h, F.map_comp, Category.assoc,
    F.map_killedSubobject_arrow_comp, comp_zero]

/-- The quotient by the greatest killed subobject. -/
noncomputable abbrev evaluationQuotient (e : F.obj A ⟶ Y) : C :=
  cokernel (F.killedSubobject e).arrow

variable [PreservesFiniteColimits F]

/-- Evaluation descends to the quotient because the functor preserves cokernels. -/
noncomputable def quotientEvaluation (e : F.obj A ⟶ Y) :
    F.obj (F.evaluationQuotient e) ⟶ Y :=
  (CokernelCofork.IsColimit.desc'
    (isColimitOfHasCokernelOfPreservesColimit F (F.killedSubobject e).arrow) e
    (F.map_killedSubobject_arrow_comp e)).val

@[reassoc (attr := simp)]
lemma map_cokernel_π_quotientEvaluation (e : F.obj A ⟶ Y) :
    F.map (cokernel.π (F.killedSubobject e).arrow) ≫ F.quotientEvaluation e = e :=
  (CokernelCofork.IsColimit.desc'
    (isColimitOfHasCokernelOfPreservesColimit F (F.killedSubobject e).arrow) e
    (F.map_killedSubobject_arrow_comp e)).property

/-- A morphism into the evaluation quotient is zero if and only if its image under the functor
followed by quotient evaluation is zero. -/
lemma map_comp_quotientEvaluation_eq_zero_iff (e : F.obj A ⟶ Y) {X : C}
    (f : X ⟶ F.evaluationQuotient e) : F.map f ≫ F.quotientEvaluation e = 0 ↔ f = 0 := by
  -- Pull back along the quotient epimorphism. Its killed image lies in the greatest killed
  -- subobject, so the original morphism vanishes after the quotient.
  refine ⟨fun hf ↦ ?_, fun hf ↦ by simp [hf]⟩
  let q := cokernel.π (F.killedSubobject e).arrow
  have hp : F.map (pullback.fst q f) ≫ e = 0 := by
    calc
      F.map (pullback.fst q f) ≫ e =
          F.map (pullback.fst q f) ≫ F.map q ≫ F.quotientEvaluation e :=
        congrArg (F.map (pullback.fst q f) ≫ ·)
          (F.map_cokernel_π_quotientEvaluation e).symm
      _ = 0 := by
        rw [← F.map_comp_assoc, pullback.condition, F.map_comp, Category.assoc, hf, comp_zero]
  have hi := F.le_killedSubobject e (imageSubobject (pullback.fst q f))
    (F.map_imageSubobject_arrow_comp_eq_zero _ e hp)
  let l := factorThruImageSubobject (pullback.fst q f) ≫ Subobject.ofLE _ _ hi
  have hl : l ≫ (F.killedSubobject e).arrow = pullback.fst q f := by simp [l]
  have hz : pullback.fst q f ≫ q = 0 := by
    rw [← hl, Category.assoc]
    simp only [q, cokernel.condition, comp_zero]
  apply (cancel_epi (pullback.snd q f)).1
  simpa only [pullback.condition, comp_zero] using hz

/-- The map from morphisms into the quotient to their evaluations is injective. -/
lemma map_comp_quotientEvaluation_injective (e : F.obj A ⟶ Y) (X : C) :
    Function.Injective fun f : X ⟶ F.evaluationQuotient e ↦ F.map f ≫ F.quotientEvaluation e := by
  intro f g h
  apply sub_eq_zero.1
  apply (F.map_comp_quotientEvaluation_eq_zero_iff e (f - g)).1
  simpa only [F.map_sub, Preadditive.sub_comp, sub_eq_zero] using h

section Generator

variable {k : Type*} [Field k] [CategoryTheory.Linear k C] [CategoryTheory.Linear k D]
  [F.Linear k]
  (G : C) (Y : D) [FiniteDimensional k (F.obj G ⟶ Y)]

/-- A finite sum of the generator indexed by a basis of maps from its image to the target. -/
noncomputable abbrev evaluationSource : C :=
  ⨁ fun _ : Fin (Module.finrank k (F.obj G ⟶ Y)) ↦ G

/-- Evaluation on the finite sum uses a basis of `F G ⟶ Y`. -/
noncomputable def generatorEvaluation : F.obj (F.evaluationSource (k := k) G Y) ⟶ Y :=
  ∑ i, F.map (biproduct.π _ i) ≫ Module.finBasis k (F.obj G ⟶ Y) i

omit [F.PreservesEpimorphisms] [PreservesFiniteColimits F] [CategoryTheory.Linear k C]
  [F.Linear k] in
@[reassoc (attr := simp)]
lemma map_ι_generatorEvaluation (i : Fin (Module.finrank k (F.obj G ⟶ Y))) :
    F.map (biproduct.ι (fun _ : Fin (Module.finrank k (F.obj G ⟶ Y)) ↦ G) i) ≫
      F.generatorEvaluation (k := k) G Y = Module.finBasis k (F.obj G ⟶ Y) i := by
  rw [generatorEvaluation, Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [← F.map_comp_assoc, biproduct.ι_π_self, F.map_id, Category.id_comp]
  · intro j _ hji
    rw [← F.map_comp_assoc, biproduct.ι_π_ne _ (Ne.symm hji), F.map_zero, zero_comp]
  · simp

omit [F.PreservesEpimorphisms] [PreservesFiniteColimits F] in
/-- Every morphism `F G ⟶ Y` is obtained by evaluating a morphism from the generator. -/
lemma exists_map_comp_generatorEvaluation (f : F.obj G ⟶ Y) :
    ∃ g : G ⟶ F.evaluationSource (k := k) G Y,
      F.map g ≫ F.generatorEvaluation (k := k) G Y = f := by
  let b := Module.finBasis k (F.obj G ⟶ Y)
  refine ⟨∑ i, b.repr f i •
    biproduct.ι (fun _ : Fin (Module.finrank k (F.obj G ⟶ Y)) ↦ G) i, ?_⟩
  simpa only [F.map_sum, F.map_smul, Preadditive.sum_comp, Linear.smul_comp,
    map_ι_generatorEvaluation] using b.sum_repr f

omit [F.PreservesEpimorphisms] in
/-- Finite generation makes the evaluation morphism weakly universal: every morphism
`F X ⟶ Y` lifts after precomposition by a finite-generator epimorphism. -/
lemma exists_generatorEvaluation_lift (hgen : ∀ X : C,
    ∃ (n : ℕ) (p : (⨁ fun _ : Fin n ↦ G) ⟶ X), Epi p)
    (X : C) (f : F.obj X ⟶ Y) :
    ∃ (n : ℕ) (p : (⨁ fun _ : Fin n ↦ G) ⟶ X), Epi p ∧
      ∃ g : (⨁ fun _ : Fin n ↦ G) ⟶ F.evaluationSource (k := k) G Y,
        F.map g ≫ F.generatorEvaluation (k := k) G Y = F.map p ≫ f := by
  obtain ⟨n, p, hp⟩ := hgen X
  choose g hg using fun i : Fin n ↦ F.exists_map_comp_generatorEvaluation (k := k) G Y
    (F.map (biproduct.ι (fun _ : Fin n ↦ G) i) ≫ F.map p ≫ f)
  refine ⟨n, p, hp, biproduct.desc g, ?_⟩
  apply (isColimitOfPreserves F (biproduct.isColimit (fun _ : Fin n ↦ G))).hom_ext
  rintro ⟨i⟩
  -- A component of the mapped cofan is the mapped inclusion of that generator summand.
  change F.map (biproduct.ι _ i) ≫ F.map (biproduct.desc g) ≫
    F.generatorEvaluation (k := k) G Y = F.map (biproduct.ι _ i) ≫ F.map p ≫ f
  simpa only [← F.map_comp_assoc, biproduct.ι_desc] using hg i

variable [IsNoetherianObject (F.evaluationSource (k := k) G Y)]

/-- Every morphism `F X ⟶ Y` factors as `F.map g` followed by quotient evaluation of the
finite-generator evaluation morphism. -/
lemma map_comp_quotientEvaluation_generatorEvaluation_surjective (hgen : ∀ X : C,
    ∃ (n : ℕ) (p : (⨁ fun _ : Fin n ↦ G) ⟶ X), Epi p) (X : C) :
    Function.Surjective fun g : X ⟶ F.evaluationQuotient (F.generatorEvaluation (k := k) G Y) ↦
      F.map g ≫ F.quotientEvaluation (F.generatorEvaluation (k := k) G Y) := by
  intro f
  obtain ⟨n, p, hp, g, hg⟩ := F.exists_generatorEvaluation_lift (k := k) G Y hgen X f
  let e := F.generatorEvaluation (k := k) G Y
  let q := cokernel.π (F.killedSubobject e).arrow
  have he : F.map (g ≫ q) ≫ F.quotientEvaluation e = F.map p ≫ f := by
    rw [F.map_comp, Category.assoc, F.map_cokernel_π_quotientEvaluation]
    exact hg
  have hk : kernel.ι p ≫ g ≫ q = 0 := by
    apply (F.map_comp_quotientEvaluation_eq_zero_iff e _).1
    rw [F.map_comp, Category.assoc, he, ← F.map_comp_assoc,
      kernel.condition, F.map_zero, zero_comp]
  refine ⟨Abelian.epiDesc p (g ≫ q) hk, ?_⟩
  apply (cancel_epi (F.map p)).1
  rw [← F.map_comp_assoc, Abelian.comp_epiDesc]
  exact he

end Generator

section Adjunction

variable {k : Type*} [Field k] [CategoryTheory.Linear k C] [CategoryTheory.Linear k D]
  [F.Linear k] (G : C) [∀ Y : D, FiniteDimensional k (F.obj G ⟶ Y)]
  [∀ X : C, IsNoetherianObject X]
  (hgen : ∀ X : C, ∃ (n : ℕ) (p : (⨁ fun _ : Fin n ↦ G) ⟶ X), Epi p)

/-- The representing object obtained from the finite generator and the universal quotient. -/
noncomputable abbrev finiteGeneratorRightAdjointObj (Y : D) : C :=
  F.evaluationQuotient (F.generatorEvaluation (k := k) G Y)

/-- Evaluation gives the Hom equivalence for the right adjoint. -/
noncomputable def finiteGeneratorHomEquiv (X : C) (Y : D) :
    (F.obj X ⟶ Y) ≃ (X ⟶ F.finiteGeneratorRightAdjointObj (k := k) G Y) :=
  (Equiv.ofBijective (fun g ↦ F.map g ≫
    F.quotientEvaluation (F.generatorEvaluation (k := k) G Y))
    ⟨F.map_comp_quotientEvaluation_injective _ X,
      F.map_comp_quotientEvaluation_generatorEvaluation_surjective (k := k) G Y hgen X⟩).symm

@[simp]
lemma finiteGeneratorHomEquiv_symm_apply (X : C) (Y : D)
    (g : X ⟶ F.finiteGeneratorRightAdjointObj (k := k) G Y) :
    (F.finiteGeneratorHomEquiv (k := k) G hgen X Y).symm g =
      F.map g ≫ F.quotientEvaluation (F.generatorEvaluation (k := k) G Y) :=
  by
    rw [finiteGeneratorHomEquiv, Equiv.symm_symm]
    exact congrFun (Equiv.coe_ofBijective _ _) g

@[simp]
lemma map_finiteGeneratorHomEquiv_comp (X : C) (Y : D) (f : F.obj X ⟶ Y) :
    F.map (F.finiteGeneratorHomEquiv (k := k) G hgen X Y f) ≫
      F.quotientEvaluation (F.generatorEvaluation (k := k) G Y) = f :=
  (F.finiteGeneratorHomEquiv (k := k) G hgen X Y).symm_apply_apply f

/-- The representing Hom equivalences are natural in the source object. -/
lemma finiteGeneratorHomEquiv_naturality_left {X' X : C} (Y : D)
    (f : X' ⟶ X) (g : F.obj X ⟶ Y) :
    F.finiteGeneratorHomEquiv (k := k) G hgen X' Y (F.map f ≫ g) =
      f ≫ F.finiteGeneratorHomEquiv (k := k) G hgen X Y g := by
  apply (F.finiteGeneratorHomEquiv (k := k) G hgen X' Y).symm.injective
  simp only [Equiv.symm_apply_apply, finiteGeneratorHomEquiv_symm_apply, F.map_comp,
    Category.assoc, map_finiteGeneratorHomEquiv_comp]

/-- A right adjoint to a linear functor preserving finite colimits, with finite-dimensional
spaces `F G ⟶ Y`, Noetherian source objects and finite generation by `G`. -/
noncomputable def finiteGeneratorRightAdjoint : D ⥤ C :=
  Adjunction.rightAdjointOfEquiv (F.finiteGeneratorHomEquiv (k := k) G hgen)
    (fun _ _ Y f g ↦ F.finiteGeneratorHomEquiv_naturality_left (k := k) G hgen Y f g)

/-- The universal quotients and evaluations form an actual adjunction. -/
noncomputable def finiteGeneratorAdjunction : F ⊣ F.finiteGeneratorRightAdjoint (k := k) G hgen :=
  Adjunction.adjunctionOfEquivRight (F.finiteGeneratorHomEquiv (k := k) G hgen)
    (fun _ _ Y f g ↦ F.finiteGeneratorHomEquiv_naturality_left (k := k) G hgen Y f g)

/-- The right adjoint sends each target to the finite-generator evaluation quotient. -/
@[simp]
lemma finiteGeneratorRightAdjoint_obj (Y : D) :
    (F.finiteGeneratorRightAdjoint (k := k) G hgen).obj Y =
      F.finiteGeneratorRightAdjointObj (k := k) G Y := by
  simp [finiteGeneratorRightAdjoint]

/-- After identifying the right adjoint object with its quotient, the adjunction applies
the quotient evaluation Hom equivalence. -/
lemma finiteGeneratorAdjunction_homEquiv (X : C) (Y : D) (f : F.obj X ⟶ Y) :
    (F.finiteGeneratorAdjunction (k := k) G hgen).homEquiv X Y f ≫
        eqToHom (F.finiteGeneratorRightAdjoint_obj (k := k) G hgen Y) =
      F.finiteGeneratorHomEquiv (k := k) G hgen X Y f := by
  -- Expose the opaque right adjoint so constructor formulae have matching object types.
  unfold finiteGeneratorRightAdjoint
  rw [finiteGeneratorAdjunction, Adjunction.adjunctionOfEquivRight,
    Adjunction.mkOfHomEquiv_homEquiv]
  -- The exported object equality identifies an opaque right-adjoint object with its quotient.
  -- Rewriting at reducible transparency then removes only the identity transport.
  erw [eqToHom_refl]
  rw [Category.comp_id]

/-- After identifying the right adjoint object with its quotient, the counit component is
quotient evaluation of the finite-generator evaluation morphism. -/
lemma finiteGeneratorAdjunction_counit_app (Y : D) :
    F.map (eqToHom (F.finiteGeneratorRightAdjoint_obj (k := k) G hgen Y).symm) ≫
        (F.finiteGeneratorAdjunction (k := k) G hgen).counit.app Y =
      F.quotientEvaluation (F.generatorEvaluation (k := k) G Y) := by
  -- Expose the opaque right adjoint before applying the generated counit formula.
  unfold finiteGeneratorRightAdjoint
  rw [finiteGeneratorAdjunction, Adjunction.adjunctionOfEquivRight_counit_app,
    finiteGeneratorHomEquiv_symm_apply]
  -- The component formula is explicit; only the opaque object equality needs full unfolding.
  erw [eqToHom_refl]
  rw [F.map_id, Category.id_comp, Category.id_comp]

include k G hgen in
/-- A right exact linear functor under the finite-generator hypotheses has a right adjoint. -/
theorem isLeftAdjoint_of_finite_generator : F.IsLeftAdjoint :=
  ⟨_, ⟨F.finiteGeneratorAdjunction (k := k) G hgen⟩⟩

end Adjunction

end CategoryTheory.Functor
