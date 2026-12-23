/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Equivalence
public import TauCeti.CategoryTheory.Simple.Classes
import Mathlib.Algebra.Category.ModuleCat.Simple
import TauCeti.CategoryTheory.GradedObject.Monoidal
import TauCeti.CategoryTheory.Linear.FullyFaithful

/-!
# Simple objects and the grading monoid of a twisted pointed category

Over a field the objects `δ_g` form a complete family of pairwise nonisomorphic simple objects
of `VecTwisted`. Each nonzero homogeneous vector gives a monomorphism from the corresponding
`δ_g`, so simplicity forces that map to be an isomorphism. The grading monoid need not be finite.

The product `δ_g ⊗ δ_h ≅ δ_{gh}` recovers multiplication from the tensor category. Thus the
bijection on simple classes induced by a monoidal equivalence recovers an isomorphism of the
grading monoids. This is the first invariant in the classification of pointed categories,
before comparing the associator cocycles.

The action on degrees determines a linear equivalence up to ordinary natural isomorphism
(`CategoryTheory.Equivalence.vecTwistedGradingEquiv_eq_iff_nonempty_iso`). Indeed, a choice of
identifications on graded lines determines natural comparisons on all homogeneous components
via the linear equivalence `TauCeti.VecTwisted.deltaHomEquiv`. For a monoidal equivalence,
`CategoryTheory.Equivalence.vecTwistedGradingMulEquiv` bundles the induced monoid isomorphism.
For pullback along `f` it is `f.symm`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §2.6.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe u v

namespace TauCeti.VecTwisted

section Ring

variable {R G : Type u} [CommRing R] [Monoid G]
  {c : GradedObject.TwistingCocycle (Additive G) R}

/-- Evaluation on the generator identifies maps out of a graded line with the corresponding
homogeneous component, linearly over the base ring. -/
def deltaHomEquiv [DecidableEq G] (X : VecTwisted R G c) (g : G) :
    (delta g ⟶ X) ≃ₗ[R] X.obj (Additive.ofMul g) where
  toFun f := (f.hom (Additive.ofMul g)).hom ((deltaObjIso (c := c) g _ rfl).inv.hom 1)
  invFun := deltaHom X g
  left_inv f := (eq_deltaHom f).symm
  right_inv := deltaHom_apply X g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem deltaHomEquiv_apply [DecidableEq G] (X : VecTwisted R G c) (g : G) (f : delta g ⟶ X) :
    deltaHomEquiv X g f =
      (f.hom (Additive.ofMul g)).hom ((deltaObjIso (c := c) g _ rfl).inv.hom 1) := (rfl)

@[simp]
theorem deltaHomEquiv_symm_apply [DecidableEq G] (X : VecTwisted R G c) (g : G)
    (x : X.obj (Additive.ofMul g)) : (deltaHomEquiv X g).symm x = deltaHom X g x := (rfl)

/-- Postcomposition with a graded map acts on vectors by its homogeneous components. -/
@[simp]
theorem deltaHom_comp [DecidableEq G] {X Y : VecTwisted R G c} (f : X ⟶ Y) (g : G)
    (x : X.obj (Additive.ofMul g)) :
    deltaHom X g x ≫ f = deltaHom Y g ((f.hom (Additive.ofMul g)).hom x) := by
  apply hom_ext_delta
  rw [ObjectProperty.FullSubcategory.comp_hom, TwistedGradedObject.comp_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply, deltaHom_apply, deltaHom_apply]

/-- Support is detected by maps out of the graded lines. -/
theorem mem_support_iff_nontrivial_hom_delta [DecidableEq G] (X : VecTwisted R G c) (g : G) :
    Additive.ofMul g ∈ X.obj.support ↔ Nontrivial (delta g ⟶ X) := by
  rw [CategoryTheory.GradedObject.mem_support X.obj, ModuleCat.isZero_iff_subsingleton,
    (deltaHomEquiv X g).toEquiv.nontrivial_congr, not_subsingleton_iff_nontrivial]

/-- Monomorphisms of twisted graded modules are exactly the degreewise monomorphisms. -/
theorem mono_iff_mono_hom {X Y : VecTwisted R G c} (f : X ⟶ Y) :
    Mono f ↔ ∀ i, Mono (f.hom i) := by
  classical
  refine ⟨fun hf i ↦ ?_, fun h ↦ (forget c).mono_of_mono_map
    (CategoryTheory.GradedObject.mono_of_mono_apply f.hom h)⟩
  obtain ⟨g, rfl⟩ := Additive.ofMul.surjective i
  rw [ModuleCat.mono_iff_injective]
  intro x y h
  apply (deltaHomEquiv X g).symm.injective
  apply (cancel_mono f).mp
  rw [deltaHomEquiv_symm_apply, deltaHomEquiv_symm_apply, deltaHom_comp, deltaHom_comp]
  exact congrArg (deltaHom Y g) h

variable [DecidableEq G]

/-- The component of a delta object vanishes away from its defining degree. -/
theorem isZero_delta_obj_of_ne (g : G) {i : Additive G} (hi : i ≠ Additive.ofMul g) :
    IsZero ((delta (c := c) g).obj i) := by
  rw [delta_obj]
  exact (GradedObject.isInitialSingleObjApply _ _ _ hi).isZero

/-- Over a nontrivial ring, delta objects are isomorphic exactly in equal degrees. -/
@[simp]
theorem nonempty_iso_delta_iff [Nontrivial R] (g h : G) :
    Nonempty (delta (c := c) g ≅ delta h) ↔ g = h := by
  refine ⟨fun ⟨e⟩ ↦ ?_, by rintro rfl; exact ⟨Iso.refl _⟩⟩
  have he := CategoryTheory.GradedObject.support_eq_of_iso
    (X := (delta (c := c) g).obj) (Y := (delta h).obj) ((forget c).mapIso e)
  simpa using he

open CategoryTheory.GradedObject.Monoidal

private theorem isZero_delta_tensor_component (g h : G) (i j : Additive G)
    (hne : (i, j) ≠ (Additive.ofMul g, Additive.ofMul h)) :
    IsZero ((delta (c := c) g).obj i ⊗ (delta (c := c) h).obj j) := by
  by_cases hi : i = Additive.ofMul g
  · exact (tensorLeft _).map_isZero
      (isZero_delta_obj_of_ne h fun hj ↦ hne (Prod.ext hi hj))
  · exact (tensorRight _).map_isZero (isZero_delta_obj_of_ne g hi)

/-- The unique potentially nonzero summand of the convolution of two graded lines
is the entire component in the product degree. -/
instance isIso_ιTensorObj_delta (g h : G) :
    IsIso (ιTensorObj (delta (c := c) g).obj (delta (c := c) h).obj
      (Additive.ofMul g) (Additive.ofMul h) (Additive.ofMul (g * h)) rfl) :=
  CategoryTheory.GradedObject.isIso_ιMapBifunctorMapObj_of_isZero _ _ _ _ rfl
    fun i j _ ↦ isZero_delta_tensor_component g h i j

private theorem isZero_delta_tensor_obj_of_ne (g h : G) {i : Additive G}
    (hi : i ≠ Additive.ofMul (g * h)) :
    IsZero ((delta (c := c) g ⊗ delta h).obj i) :=
  CategoryTheory.GradedObject.isZero_mapBifunctorMapObj (curriedTensor (ModuleCat R))
    (fun p : Additive G × Additive G ↦ p.1 + p.2) (delta g).obj (delta h).obj
    fun a b hab ↦ isZero_delta_tensor_component g h a b fun he ↦
      hi (hab.symm.trans (congrArg (fun p ↦ p.1 + p.2) he))

private def deltaTensorIsoApp (g h : G) (i : Additive G) :
    (delta (c := c) g ⊗ delta h).obj i ≅ (delta (c := c) (g * h)).obj i := by
  by_cases hi : i = Additive.ofMul (g * h)
  · subst i
    exact (asIso (ιTensorObj _ _ (Additive.ofMul g) (Additive.ofMul h)
        (Additive.ofMul (g * h)) rfl)).symm ≪≫
      (deltaObjIso g _ rfl ⊗ᵢ deltaObjIso h _ rfl) ≪≫
      λ_ (ModuleCat.of R R) ≪≫ (deltaObjIso (g * h) _ rfl).symm
  · exact (isZero_delta_tensor_obj_of_ne g h hi).iso (isZero_delta_obj_of_ne _ hi)

/-- The product of the graded lines in degrees `g` and `h` is the graded line in degree
`g * h`. On the unique contributing summand the identification is multiplication in `R`. -/
def deltaTensorIso (g h : G) : delta (c := c) g ⊗ delta h ≅ delta (g * h) :=
  ObjectProperty.isoMk _ (CategoryTheory.GradedObject.isoMk _ _ (deltaTensorIsoApp g h))

/-- The identification of the product of two lines on its contributing summand. -/
@[reassoc (attr := simp)]
theorem ι_deltaTensorIso_hom_hom (g h : G) :
    ιTensorObj (delta (c := c) g).obj (delta (c := c) h).obj
        (Additive.ofMul g) (Additive.ofMul h) (Additive.ofMul g + Additive.ofMul h) rfl ≫
      (deltaTensorIso (c := c) g h).hom.hom (Additive.ofMul g + Additive.ofMul h) =
    ((deltaObjIso g _ rfl).hom ⊗ₘ (deltaObjIso h _ rfl).hom) ≫
      (λ_ (ModuleCat.of R R)).hom ≫ (deltaObjIso (g * h) _ rfl).inv := by
  dsimp only [deltaTensorIso, ObjectProperty.isoMk, CategoryTheory.GradedObject.isoMk,
    ObjectProperty.homMk]
  simp [deltaTensorIsoApp]

/-- The inverse identification inserts the tensor of the two generators into the convolution. -/
@[simp]
theorem deltaTensorIso_inv_hom (g h : G) :
    (deltaTensorIso (c := c) g h).inv.hom (Additive.ofMul g + Additive.ofMul h) =
      (deltaObjIso (g * h) _ rfl).hom ≫ (λ_ (ModuleCat.of R R)).inv ≫
        ((deltaObjIso g _ rfl).inv ⊗ₘ (deltaObjIso h _ rfl).inv) ≫
          ιTensorObj (delta (c := c) g).obj (delta (c := c) h).obj
            (Additive.ofMul g) (Additive.ofMul h) (Additive.ofMul g + Additive.ofMul h) rfl := by
  dsimp only [deltaTensorIso, ObjectProperty.isoMk, CategoryTheory.GradedObject.isoMk,
    ObjectProperty.homMk]
  simp [deltaTensorIsoApp]

end Ring

section Field

variable {k G : Type u} [Field k] [Monoid G] [DecidableEq G]
  {c : GradedObject.TwistingCocycle (Additive G) k}

/-- A graded line over a field is simple. -/
instance simple_delta (g : G) : Simple (delta (c := c) g) where
  mono_isIso_iff_nonzero {X} f hf := by
    have hs : Simple ((delta (c := c) g).obj (Additive.ofMul g)) :=
      Simple.of_iso (deltaObjIso g _ rfl)
    have hm := (mono_iff_mono_hom f).mp hf
    constructor
    · intro hi h
      have hz := IsZero.of_epi_eq_zero f h
      apply Simple.not_isZero ((delta (c := c) g).obj (Additive.ofMul g))
      rw [IsZero.iff_id_eq_zero]
      exact congrFun (congrArg (·.hom) ((IsZero.iff_id_eq_zero _).mp hz)) (Additive.ofMul g)
    · intro h
      apply (ObjectProperty.isIso_hom_iff f).mp
      suffices ∀ i, IsIso (f.hom i) from
        CategoryTheory.GradedObject.isIso_of_isIso_apply f.hom
      intro i
      by_cases hi : i = Additive.ofMul g
      · subst i
        apply isIso_of_mono_of_ne_zero
        intro he
        apply h
        refine InducedCategory.hom_ext (funext fun j ↦ ?_)
        by_cases hj : j = Additive.ofMul g
        · subst j
          exact he
        · exact (isZero_delta_obj_of_ne g hj).eq_of_tgt _ _
      · have hz := isZero_delta_obj_of_ne (c := c) g hi
        exact (IsZero.of_mono (f.hom i) hz).isIso hz _

/-- Every nonzero map from a graded line over a field is monic. -/
theorem mono_of_ne_zero_from_delta {X : VecTwisted k G c} {g : G} {f : delta g ⟶ X}
    (hf : f ≠ 0) : Mono f := by
  rw [mono_iff_mono_hom]
  intro i
  by_cases hi : i = Additive.ofMul g
  · subst i
    have hs : Simple ((delta (c := c) g).obj (Additive.ofMul g)) :=
      Simple.of_iso (deltaObjIso g _ rfl)
    apply mono_of_ne_zero_from_simple
    intro he
    apply hf
    apply hom_ext_delta
    rw [he]
    rfl
  · exact (isZero_delta_obj_of_ne g hi).mono _

/-- Every simple object is a graded line, in a unique degree. -/
theorem existsUnique_nonempty_iso_delta (X : VecTwisted k G c) [Simple X] :
    ∃! g, Nonempty (X ≅ delta g) := by
  have hx : ∃ g : G, ∃ x : X.obj (Additive.ofMul g), x ≠ 0 := by
    by_contra! h
    apply id_ne_zero X
    refine InducedCategory.hom_ext (funext fun i ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
    exact h i.toMul x
  obtain ⟨g, x, hx⟩ := hx
  have hf : deltaHom X g x ≠ 0 := by
    rw [← deltaHomEquiv_symm_apply]
    exact (map_ne_zero_iff _ (deltaHomEquiv X g).symm.injective).mpr hx
  have := mono_of_ne_zero_from_delta hf
  have := isIso_of_mono_of_ne_zero hf
  let e := asIso (deltaHom X g x)
  refine ⟨g, ⟨e.symm⟩, ?_⟩
  rintro h ⟨i⟩
  exact (nonempty_iso_delta_iff (c := c) h g).mp ⟨i.symm ≪≫ e.symm⟩

/-- Simplicity in the twisted graded category is equivalent to being a graded line. -/
theorem simple_iff_exists_nonempty_iso_delta (X : VecTwisted k G c) :
    Simple X ↔ ∃ g, Nonempty (X ≅ delta g) :=
  ⟨fun _ ↦ (existsUnique_nonempty_iso_delta X).exists, fun ⟨_, ⟨i⟩⟩ ↦ Simple.of_iso i⟩

variable (c)

/-- The grading monoid indexes the simple isomorphism classes via its graded lines. -/
def simpleClassesEquiv : G ≃ SimpleClasses (VecTwisted k G c) :=
  SimpleClasses.equivOfFamily delta (fun X _ ↦ (existsUnique_nonempty_iso_delta X).exists)
    fun g h ↦ (nonempty_iso_delta_iff g h).mp

@[simp]
theorem simpleClassesEquiv_apply (g : G) :
    simpleClassesEquiv c g = SimpleClasses.classOf (delta g) := by
  rw [simpleClassesEquiv, SimpleClasses.equivOfFamily_apply]

/-- The degree of a simple class is characterized by its chosen representative. -/
theorem simpleClassesEquiv_symm_apply_eq_iff (S : SimpleClasses (VecTwisted k G c)) (g : G) :
    (simpleClassesEquiv c).symm S = g ↔ Nonempty (S.repr ≅ delta g) := by
  rw [Equiv.symm_apply_eq, simpleClassesEquiv_apply,
    ← SimpleClasses.classOf_eq_iff_nonempty_iso, SimpleClasses.classOf_repr]

end Field

end TauCeti.VecTwisted

namespace CategoryTheory.Functor

open TauCeti TauCeti.VecTwisted

variable {R G H : Type u} [CommRing R] [Monoid G] [Monoid H] [DecidableEq G] [DecidableEq H]
  {c : TauCeti.GradedObject.TwistingCocycle (_root_.Additive G) R}
  {d : TauCeti.GradedObject.TwistingCocycle (_root_.Additive H) R}
  (F : VecTwisted R G c ⥤ VecTwisted R H d) [F.Full] [F.Faithful] [F.Additive] [F.Linear R]
  {g : G} {h : H} (i : F.obj (delta g) ≅ delta h)

/-- For a fully faithful linear functor, identifying the image of a graded line identifies
the corresponding components of all objects. The choice of identification matters. -/
def vecTwistedComponentIso (X : VecTwisted R G c) :
    X.obj (Additive.ofMul g) ≅ (F.obj X).obj (Additive.ofMul h) :=
  ((deltaHomEquiv X g).symm.trans ((F.homLinearEquiv R _ _).trans
    ((CategoryTheory.Linear.homCongr R i (Iso.refl _)).trans
      (deltaHomEquiv (F.obj X) h)))).toModuleIso

/-- On a homogeneous vector the comparison evaluates the transported map out of the
graded line on the generator in the new degree. -/
@[simp]
theorem vecTwistedComponentIso_hom_apply (X : VecTwisted R G c) (x : X.obj (Additive.ofMul g)) :
    (F.vecTwistedComponentIso i X).hom.hom x =
      deltaHomEquiv (F.obj X) h (i.inv ≫ F.map (deltaHom X g x)) := by
  simp only [vecTwistedComponentIso, LinearEquiv.toModuleIso, ModuleCat.hom_ofHom,
    LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, deltaHomEquiv_symm_apply,
    homLinearEquiv_apply, CategoryTheory.Linear.homCongr_apply, Iso.refl_hom, Category.comp_id]

/-- The inverse comparison takes the preimage of the map from the transported line. -/
@[simp]
theorem vecTwistedComponentIso_inv_apply (X : VecTwisted R G c)
    (x : (F.obj X).obj (Additive.ofMul h)) :
    (F.vecTwistedComponentIso i X).inv.hom x =
      deltaHomEquiv X g (F.preimage (i.hom ≫ deltaHom (F.obj X) h x)) := by
  simp only [vecTwistedComponentIso, LinearEquiv.toModuleIso, ModuleCat.hom_ofHom,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    deltaHomEquiv_symm_apply,
    homLinearEquiv_symm_apply, CategoryTheory.Linear.homCongr_symm_apply, Iso.refl_inv,
    Category.comp_id]

/-- The component identifications commute with every graded map. -/
@[reassoc (attr := simp)]
theorem vecTwistedComponentIso_naturality {X Y : VecTwisted R G c} (f : X ⟶ Y) :
    f.hom (Additive.ofMul g) ≫ (F.vecTwistedComponentIso i Y).hom =
      (F.vecTwistedComponentIso i X).hom ≫ (F.map f).hom (Additive.ofMul h) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, vecTwistedComponentIso_hom_apply]
  rw [← deltaHom_comp, F.map_comp, ← Category.assoc]
  simp only [deltaHomEquiv_apply, ObjectProperty.FullSubcategory.comp_hom,
    TwistedGradedObject.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply]

end CategoryTheory.Functor

namespace CategoryTheory.Equivalence

open TauCeti TauCeti.VecTwisted

variable {k G : Type u} {k' H : Type v} [Field k] [Field k'] [Monoid G] [Monoid H]
  [DecidableEq G] [DecidableEq H]
  {c : TauCeti.GradedObject.TwistingCocycle (Additive G) k}
  {d : TauCeti.GradedObject.TwistingCocycle (Additive H) k'}
  (e : VecTwisted k G c ≌ VecTwisted k' H d)

/-- The bijection of grading sets induced by an equivalence of twisted graded categories,
without any monoidality or linearity assumption. -/
def vecTwistedGradingEquiv : G ≃ H :=
  (simpleClassesEquiv c).trans ((SimpleClasses.equiv e).trans (simpleClassesEquiv d).symm)

/-- The image of a graded line determines the induced bijection of grading sets. -/
theorem vecTwistedGradingEquiv_apply_eq_iff (g : G) (h : H) :
    e.vecTwistedGradingEquiv g = h ↔ Nonempty (e.functor.obj (delta g) ≅ delta h) := by
  rw [vecTwistedGradingEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_eq,
    simpleClassesEquiv_apply, simpleClassesEquiv_apply, SimpleClasses.equiv_apply_classOf,
    SimpleClasses.classOf_eq_iff_nonempty_iso]

/-- The image of a graded line is a graded line in the transported degree. -/
theorem nonempty_iso_delta_vecTwistedGradingEquiv (g : G) :
    Nonempty (e.functor.obj (delta g) ≅ delta (e.vecTwistedGradingEquiv g)) :=
  (e.vecTwistedGradingEquiv_apply_eq_iff g _).mp rfl

/-- The bijection of grading sets transports the support of every object. -/
@[simp]
theorem mem_support_vecTwistedGradingEquiv_iff (X : VecTwisted k G c) (g : G) :
    Additive.ofMul (e.vecTwistedGradingEquiv g) ∈ (e.functor.obj X).obj.support ↔
      Additive.ofMul g ∈ X.obj.support := by
  obtain ⟨i⟩ := e.nonempty_iso_delta_vecTwistedGradingEquiv g
  rw [mem_support_iff_nontrivial_hom_delta, mem_support_iff_nontrivial_hom_delta]
  exact (e.fullyFaithfulFunctor.homEquiv.trans i.homFromEquiv).nontrivial_congr.symm

/-- Naturally isomorphic equivalences act identically on grading sets. -/
theorem vecTwistedGradingEquiv_eq_of_iso (e' : VecTwisted k G c ≌ VecTwisted k' H d)
    (i : e.functor ≅ e'.functor) :
    e.vecTwistedGradingEquiv = e'.vecTwistedGradingEquiv := by
  ext g
  exact (e.vecTwistedGradingEquiv_apply_eq_iff g _).mpr
    ⟨i.app _ ≪≫ (e'.nonempty_iso_delta_vecTwistedGradingEquiv g).some⟩

section Linear

variable {L : Type u} [Monoid L] [DecidableEq L]
  {b : TauCeti.GradedObject.TwistingCocycle (Additive L) k}
  (E E' : VecTwisted k G c ≌ VecTwisted k L b)
  [E.functor.Additive] [E.functor.Linear k] [E'.functor.Additive] [E'.functor.Linear k]

/-- The action on grading sets classifies linear equivalences up to ordinary natural
isomorphism. For a monoidal comparison one must additionally compare tensorators. -/
theorem vecTwistedGradingEquiv_eq_iff_nonempty_iso :
    E.vecTwistedGradingEquiv = E'.vecTwistedGradingEquiv ↔ Nonempty (E.functor ≅ E'.functor) := by
  refine ⟨fun he ↦ ?_, fun ⟨i⟩ ↦ E.vecTwistedGradingEquiv_eq_of_iso E' i⟩
  let f := E.vecTwistedGradingEquiv.symm
  have h (l : L) : E.vecTwistedGradingEquiv (f l) = l := Equiv.apply_symm_apply _ _
  let i (l : L) := ((E.vecTwistedGradingEquiv_apply_eq_iff (f l) l).mp (h l)).some
  let j (l : L) := ((E'.vecTwistedGradingEquiv_apply_eq_iff (f l) l).mp
    (by rw [← he]; exact h l)).some
  let a (X : VecTwisted k G c) (l : Additive L) :=
    (E.functor.vecTwistedComponentIso (i l.toMul) X).symm ≪≫
      E'.functor.vecTwistedComponentIso (j l.toMul) X
  refine ⟨NatIso.ofComponents (fun X ↦ ObjectProperty.isoMk _
    (GradedObject.isoMk _ _ (a X))) fun {X Y} φ ↦ ?_⟩
  refine InducedCategory.hom_ext (funext fun l ↦ ?_)
  obtain ⟨l, rfl⟩ := Additive.ofMul.surjective l
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    TwistedGradedObject.comp_apply, TwistedGradedObject.comp_apply]
  dsimp only [ObjectProperty.isoMk, ObjectProperty.homMk, GradedObject.isoMk, a,
    Iso.trans_hom, Iso.symm_hom, toMul_ofMul]
  rw [← cancel_epi (E.functor.vecTwistedComponentIso (i l) X).hom,
    ← Functor.vecTwistedComponentIso_naturality_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Functor.vecTwistedComponentIso_naturality]

end Linear

variable [e.functor.Monoidal]

/-- The grading monoid is recovered from a monoidal equivalence by its action on graded
lines. Its multiplication is detected by the tensorator on pairs of lines. -/
def vecTwistedGradingMulEquiv : G ≃* H where
  toEquiv := e.vecTwistedGradingEquiv
  map_mul' g h := by
    obtain ⟨ig⟩ := e.nonempty_iso_delta_vecTwistedGradingEquiv g
    obtain ⟨ih⟩ := e.nonempty_iso_delta_vecTwistedGradingEquiv h
    exact (e.vecTwistedGradingEquiv_apply_eq_iff _ _).mpr
      ⟨e.functor.mapIso (deltaTensorIso g h).symm ≪≫
        (Functor.Monoidal.μIso e.functor _ _).symm ≪≫ (ig ⊗ᵢ ih) ≪≫ deltaTensorIso _ _⟩

@[simp]
theorem coe_vecTwistedGradingMulEquiv :
    (e.vecTwistedGradingMulEquiv : G ≃ H) = e.vecTwistedGradingEquiv := (rfl)

/-- A monoid isomorphism is the induced one precisely when it describes the images
of all graded lines. -/
theorem vecTwistedGradingMulEquiv_eq_iff (f : G ≃* H) :
    e.vecTwistedGradingMulEquiv = f ↔ ∀ g, Nonempty (e.functor.obj (delta g) ≅ delta (f g)) := by
  simp only [← vecTwistedGradingEquiv_apply_eq_iff]
  exact MulEquiv.ext_iff

/-- Naturally isomorphic monoidal equivalences give the same grading isomorphism. -/
theorem vecTwistedGradingMulEquiv_eq_of_iso (e' : VecTwisted k G c ≌ VecTwisted k' H d)
    [e'.functor.Monoidal] (i : e.functor ≅ e'.functor) :
    e.vecTwistedGradingMulEquiv = e'.vecTwistedGradingMulEquiv :=
  MulEquiv.toEquiv_injective (e.vecTwistedGradingEquiv_eq_of_iso e' i)

end CategoryTheory.Equivalence

namespace TauCeti.VecTwisted

variable {k G H : Type u} [Field k] [Monoid G] [Monoid H] [DecidableEq G] [DecidableEq H]
  {c : GradedObject.TwistingCocycle (Additive G) k}
  {d : GradedObject.TwistingCocycle (Additive H) k}

/-- Pullback along `f` sends a line in degree `f g` to one in degree `g`, independently
of the gauge. Thus the recovered grading isomorphism is `f.symm`. -/
@[simp]
theorem vecTwistedGradingMulEquiv_equivalenceOfMulEquiv (f : G ≃* H)
    (u : GradedObject.TwistingCocycle.Gauge (d.comap f.toAdditive.toAddMonoidHom) c) :
    (equivalenceOfMulEquiv f u).vecTwistedGradingMulEquiv = f.symm := by
  rw [Equivalence.vecTwistedGradingMulEquiv_eq_iff]
  intro h
  obtain ⟨g, rfl⟩ := f.surjective h
  rw [f.symm_apply_apply]
  exact ⟨equivalenceOfMulEquivFunctorObjDeltaIso f u g⟩

end TauCeti.VecTwisted
