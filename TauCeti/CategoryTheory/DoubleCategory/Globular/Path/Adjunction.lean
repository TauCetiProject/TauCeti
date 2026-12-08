/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adjunction.FullyFaithful
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Strict
public import TauCeti.CategoryTheory.Bicategory.Path.Adjunction.Evaluation
public import TauCeti.CategoryTheory.DoubleCategory.Globular.Path.Comparison
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Adjunction

/-!
# Adjunctions in globular path bicategories

Using the locally fully faithful strict `2`-isomorphisms from
`TauCeti.CategoryTheory.DoubleCategory.Globular.Path.Comparison`, specified adjunctions
between generators in `(Paths.horizontalRepresentation B).GeneratorBicategory` correspond
to specified adjunctions in `B`, and specified adjunctions between globular paths in
`(Paths.implicitDoubleCategory B).HorizontalBicategory` correspond to specified adjunctions
in `Paths B`.

Through `Paths.pathEvaluation`, the canonical singleton adjunction equivalence
`HorizontalRepresentation.singletonAdjunctionEquiv` agrees with `Adjunction.toPaths`, and its
identity and composite adjunction isomorphisms map componentwise to the corresponding
components of `(Paths.singleton B).mapAdjunctionIdIso` and
`(Paths.singleton B).mapAdjunctionCompIso`. Because
`(implicitDoubleCategory B).HorizontalBicategory` is strict, its zigzag composites reduce to
equality transports and agree heterogeneously with identities even when `B` is not strict and
the strict and represented identity paths are distinct.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Propositions 2.7 and 2.9–2.10, Remark 3.5.
-/

public section

namespace TauCeti.Bicategory.Paths

open CategoryTheory StrictDoubleCategory
open scoped Bicategory

variable (B : Type u) [Bicategory.{w, v} B]

/-- Transfer specified adjunctions in the represented generator bicategory to specified
adjunctions in `B` along `Paths.generatorEvaluation`. -/
def generatorAdjunctionEquiv
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f : a ⟶ b} {g : b ⟶ a} :
    (f ⊣ g) ≃ ((generatorEvaluation B).map f ⊣ (generatorEvaluation B).map g) :=
  (generatorEvaluation B).toPseudofunctor.adjunctionEquiv
    (fullyFaithfulGeneratorEvaluation B)

variable {B}

@[simp]
theorem generatorAdjunctionEquiv_apply
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f : a ⟶ b} {g : b ⟶ a}
    (adj : f ⊣ g) :
    generatorAdjunctionEquiv B adj = (generatorEvaluation B).toPseudofunctor.mapAdjunction adj :=
  (generatorEvaluation B).toPseudofunctor.adjunctionEquiv_apply
    (fullyFaithfulGeneratorEvaluation B) adj

@[simp]
theorem generatorAdjunctionEquiv_symm_apply
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f : a ⟶ b} {g : b ⟶ a}
    (adj : (generatorEvaluation B).map f ⊣ (generatorEvaluation B).map g) :
    (generatorAdjunctionEquiv B).symm adj =
      (generatorInclusion B).toPseudofunctor.mapAdjunction adj :=
  ((generatorEvaluation B).toPseudofunctor.adjunctionEquiv_symm_apply
    (fullyFaithfulGeneratorEvaluation B) adj).trans
    (eq_of_heq (StrictPseudofunctor.liftAdjunction_heq_mapAdjunction
      (generatorEvaluation B) (generatorInclusion B)
      (fullyFaithfulGeneratorEvaluation B) (generatorEvaluation_comp_generatorInclusion B) adj))

theorem generatorAdjunctionEquiv_unit
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f : a ⟶ b} {g : b ⟶ a}
    (adj : f ⊣ g) :
    (generatorAdjunctionEquiv B adj).unit = (generatorEvaluation B).map₂ adj.unit := by
  rw [generatorAdjunctionEquiv_apply]
  exact eq_of_heq ((CategoryTheory.conj_eqToHom_iff_heq' _ _ _ _).mp
    ((generatorEvaluation B).mapAdjunction_unit' adj))

theorem generatorAdjunctionEquiv_counit
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f : a ⟶ b} {g : b ⟶ a}
    (adj : f ⊣ g) :
    (generatorAdjunctionEquiv B adj).counit = (generatorEvaluation B).map₂ adj.counit := by
  rw [generatorAdjunctionEquiv_apply]
  exact eq_of_heq ((CategoryTheory.conj_eqToHom_iff_heq' _ _ _ _).mp
    ((generatorEvaluation B).mapAdjunction_counit' adj))

theorem generatorAdjunctionEquiv_symm_unit
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f : a ⟶ b} {g : b ⟶ a}
    (adj : (generatorEvaluation B).map f ⊣ (generatorEvaluation B).map g) :
    ((generatorAdjunctionEquiv B).symm adj).unit = (generatorInclusion B).map₂ adj.unit := by
  rw [generatorAdjunctionEquiv_symm_apply]
  exact eq_of_heq ((CategoryTheory.conj_eqToHom_iff_heq' _ _ _ _).mp
    ((generatorInclusion B).mapAdjunction_unit' adj))

theorem generatorAdjunctionEquiv_symm_counit
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f : a ⟶ b} {g : b ⟶ a}
    (adj : (generatorEvaluation B).map f ⊣ (generatorEvaluation B).map g) :
    ((generatorAdjunctionEquiv B).symm adj).counit = (generatorInclusion B).map₂ adj.counit := by
  rw [generatorAdjunctionEquiv_symm_apply]
  exact eq_of_heq ((CategoryTheory.conj_eqToHom_iff_heq' _ _ _ _).mp
    ((generatorInclusion B).mapAdjunction_counit' adj))

variable (B)

/-- Transfer specified adjunctions in the globular path bicategory to specified adjunctions in
`Paths B` along `Paths.pathEvaluation`. -/
def pathAdjunctionEquiv
    {a b : (implicitDoubleCategory B).HorizontalBicategory} {p : a ⟶ b} {q : b ⟶ a} :
    (p ⊣ q) ≃ ((pathEvaluation B).map p ⊣ (pathEvaluation B).map q) :=
  (pathEvaluation B).toPseudofunctor.adjunctionEquiv (fullyFaithfulPathEvaluation B)

variable {B}

@[simp]
theorem pathAdjunctionEquiv_apply
    {a b : (implicitDoubleCategory B).HorizontalBicategory} {p : a ⟶ b} {q : b ⟶ a}
    (adj : p ⊣ q) :
    pathAdjunctionEquiv B adj = (pathEvaluation B).toPseudofunctor.mapAdjunction adj :=
  (pathEvaluation B).toPseudofunctor.adjunctionEquiv_apply
    (fullyFaithfulPathEvaluation B) adj

@[simp]
theorem pathAdjunctionEquiv_symm_apply
    {a b : (implicitDoubleCategory B).HorizontalBicategory} {p : a ⟶ b} {q : b ⟶ a}
    (adj : (pathEvaluation B).map p ⊣ (pathEvaluation B).map q) :
    (pathAdjunctionEquiv B).symm adj = (pathInclusion B).toPseudofunctor.mapAdjunction adj :=
  ((pathEvaluation B).toPseudofunctor.adjunctionEquiv_symm_apply
    (fullyFaithfulPathEvaluation B) adj).trans
    (eq_of_heq (StrictPseudofunctor.liftAdjunction_heq_mapAdjunction
      (pathEvaluation B) (pathInclusion B)
      (fullyFaithfulPathEvaluation B) (pathEvaluation_comp_pathInclusion B) adj))

theorem pathAdjunctionEquiv_unit
    {a b : (implicitDoubleCategory B).HorizontalBicategory} {p : a ⟶ b} {q : b ⟶ a}
    (adj : p ⊣ q) :
    (pathAdjunctionEquiv B adj).unit = (pathEvaluation B).map₂ adj.unit := by
  rw [pathAdjunctionEquiv_apply]
  exact eq_of_heq ((CategoryTheory.conj_eqToHom_iff_heq' _ _ _ _).mp
    ((pathEvaluation B).mapAdjunction_unit' adj))

theorem pathAdjunctionEquiv_counit
    {a b : (implicitDoubleCategory B).HorizontalBicategory} {p : a ⟶ b} {q : b ⟶ a}
    (adj : p ⊣ q) :
    (pathAdjunctionEquiv B adj).counit = (pathEvaluation B).map₂ adj.counit := by
  rw [pathAdjunctionEquiv_apply]
  exact eq_of_heq ((CategoryTheory.conj_eqToHom_iff_heq' _ _ _ _).mp
    ((pathEvaluation B).mapAdjunction_counit' adj))

theorem pathAdjunctionEquiv_symm_unit
    {a b : (implicitDoubleCategory B).HorizontalBicategory} {p : a ⟶ b} {q : b ⟶ a}
    (adj : (pathEvaluation B).map p ⊣ (pathEvaluation B).map q) :
    ((pathAdjunctionEquiv B).symm adj).unit = (pathInclusion B).map₂ adj.unit := by
  rw [pathAdjunctionEquiv_symm_apply]
  exact eq_of_heq ((CategoryTheory.conj_eqToHom_iff_heq' _ _ _ _).mp
    ((pathInclusion B).mapAdjunction_unit' adj))

theorem pathAdjunctionEquiv_symm_counit
    {a b : (implicitDoubleCategory B).HorizontalBicategory} {p : a ⟶ b} {q : b ⟶ a}
    (adj : (pathEvaluation B).map p ⊣ (pathEvaluation B).map q) :
    ((pathAdjunctionEquiv B).symm adj).counit = (pathInclusion B).map₂ adj.counit := by
  rw [pathAdjunctionEquiv_symm_apply]
  exact eq_of_heq ((CategoryTheory.conj_eqToHom_iff_heq' _ _ _ _).mp
    ((pathInclusion B).mapAdjunction_counit' adj))

/-- Evaluating a singleton-transferred adjunction along `pathEvaluation` agrees with lifting
its `B`-adjunction to `Paths B` via `Adjunction.toPaths`. -/
theorem pathAdjunctionEquiv_singletonAdjunctionEquiv_symm
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f : a ⟶ b} {g : b ⟶ a}
    (adj : f ⊣ g) :
    pathAdjunctionEquiv B ((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj) =
      (generatorAdjunctionEquiv B adj).toPaths := by
  apply CategoryTheory.Bicategory.Adjunction.ext
  · rw [pathAdjunctionEquiv_unit, HorizontalRepresentation.singletonAdjunctionEquiv_symm_unit,
      CategoryTheory.Bicategory.Adjunction.toPaths_unit, generatorAdjunctionEquiv_unit]
    refine (((pathEvaluation B).map₂_comp _ _).trans
      (congrArg (_ ≫ ·) ((pathEvaluation B).map₂_comp _ _))).trans ?_
    have hu : (horizontalEvaluation B a.obj a.obj).map
        ((horizontalRepresentation B).unitIso a.obj).hom = 𝟙 (𝟙 a.obj) :=
      horizontalRepresentation_unitIso_hom a.obj
    have hm : (horizontalEvaluation B a.obj a.obj).map
        ((horizontalRepresentation B).mulIso f g).inv = 𝟙 (f ≫ g : a.obj ⟶ a.obj) :=
      @horizontalRepresentation_mulIso_inv B _ a.obj b.obj a.obj f g
    exact (congrArg₂ (· ≫ ·) hu (congrArg (_ ≫ ·) hm)).trans
      ((congrArg (𝟙 (𝟙 a.obj) ≫ ·) (Category.comp_id _)).trans (Category.id_comp _))
  · rw [pathAdjunctionEquiv_counit, HorizontalRepresentation.singletonAdjunctionEquiv_symm_counit,
      CategoryTheory.Bicategory.Adjunction.toPaths_counit, generatorAdjunctionEquiv_counit]
    refine (((pathEvaluation B).map₂_comp _ _).trans
      (congrArg (_ ≫ ·) ((pathEvaluation B).map₂_comp _ _))).trans ?_
    have hm : (horizontalEvaluation B b.obj b.obj).map
        ((horizontalRepresentation B).mulIso g f).hom = 𝟙 (g ≫ f : b.obj ⟶ b.obj) :=
      @horizontalRepresentation_mulIso_hom B _ b.obj a.obj b.obj g f
    have hu : (horizontalEvaluation B b.obj b.obj).map
        ((horizontalRepresentation B).unitIso b.obj).inv = 𝟙 (𝟙 b.obj) :=
      horizontalRepresentation_unitIso_inv b.obj
    exact (congrArg₂ (· ≫ ·) hm (congrArg (_ ≫ ·) hu)).trans
      ((congrArg (𝟙 (g ≫ f : b.obj ⟶ b.obj) ≫ ·) (Category.comp_id _)).trans
        (Category.id_comp _))

/-- Converting the evaluated singleton path adjunction to `Paths B` agrees with evaluating the
globular singleton path adjunction directly via `pathAdjunctionEquiv`. -/
theorem toPaths_generatorAdjunctionEquiv_singletonAdjunctionEquiv
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f : a ⟶ b} {g : b ⟶ a}
    (adj : (horizontalRepresentation B).singletonPseudofunctor.map f ⊣
      (horizontalRepresentation B).singletonPseudofunctor.map g) :
    (generatorAdjunctionEquiv B
        ((horizontalRepresentation B).singletonAdjunctionEquiv adj)).toPaths =
      pathAdjunctionEquiv B adj := by
  rw [← pathAdjunctionEquiv_singletonAdjunctionEquiv_symm, Equiv.symm_apply_apply]

/-- Evaluating the left component of `(horizontalRepresentation B).singletonAdjunctionIdIso`
gives `((Paths.singleton B).mapAdjunctionIdIso a.obj).hom.τl`. -/
theorem pathEvaluation_map₂_singletonAdjunctionIdIso_hom_τl
    (a : (horizontalRepresentation B).GeneratorBicategory) :
    (pathEvaluation B).map₂
        ((horizontalRepresentation B).singletonAdjunctionIdIso a).hom.τl =
      ((Paths.singleton B).mapAdjunctionIdIso a.obj).hom.τl := by
  rw [HorizontalRepresentation.singletonAdjunctionIdIso_hom_τl,
    Pseudofunctor.mapAdjunctionIdIso_hom_τl, singleton_mapId_hom]
  exact horizontalRepresentation_unitIso_inv a.obj

/-- Evaluating the right component of `(horizontalRepresentation B).singletonAdjunctionIdIso`
gives `((Paths.singleton B).mapAdjunctionIdIso a.obj).hom.τr`. -/
theorem pathEvaluation_map₂_singletonAdjunctionIdIso_hom_τr
    (a : (horizontalRepresentation B).GeneratorBicategory) :
    (pathEvaluation B).map₂
        ((horizontalRepresentation B).singletonAdjunctionIdIso a).hom.τr =
      ((Paths.singleton B).mapAdjunctionIdIso a.obj).hom.τr := by
  rw [HorizontalRepresentation.singletonAdjunctionIdIso_hom_τr,
    Pseudofunctor.mapAdjunctionIdIso_hom_τr, singleton_mapId_inv]
  exact horizontalRepresentation_unitIso_hom a.obj

/-- Evaluating the left component of `(horizontalRepresentation B).singletonAdjunctionCompIso`
gives `((Paths.singleton B).mapAdjunctionCompIso ...).hom.τl`. -/
theorem pathEvaluation_map₂_singletonAdjunctionCompIso_hom_τl
    {a b c : (horizontalRepresentation B).GeneratorBicategory}
    {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (adj₁ : (horizontalRepresentation B).singletonPseudofunctor.map f₁ ⊣
      (horizontalRepresentation B).singletonPseudofunctor.map g₁)
    (adj₂ : (horizontalRepresentation B).singletonPseudofunctor.map f₂ ⊣
      (horizontalRepresentation B).singletonPseudofunctor.map g₂) :
    (pathEvaluation B).map₂
        ((horizontalRepresentation B).singletonAdjunctionCompIso adj₁ adj₂).hom.τl =
      ((Paths.singleton B).mapAdjunctionCompIso
        (generatorAdjunctionEquiv B
          ((horizontalRepresentation B).singletonAdjunctionEquiv adj₁))
        (generatorAdjunctionEquiv B
          ((horizontalRepresentation B).singletonAdjunctionEquiv adj₂))).hom.τl := by
  rw [HorizontalRepresentation.singletonAdjunctionCompIso_hom_τl,
    Pseudofunctor.mapAdjunctionCompIso_hom_τl, singleton_mapComp_hom]
  exact @horizontalRepresentation_mulIso_inv B _ a.obj b.obj c.obj f₁ f₂

/-- Evaluating the right component of `(horizontalRepresentation B).singletonAdjunctionCompIso`
gives `((Paths.singleton B).mapAdjunctionCompIso ...).hom.τr`. -/
theorem pathEvaluation_map₂_singletonAdjunctionCompIso_hom_τr
    {a b c : (horizontalRepresentation B).GeneratorBicategory}
    {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (adj₁ : (horizontalRepresentation B).singletonPseudofunctor.map f₁ ⊣
      (horizontalRepresentation B).singletonPseudofunctor.map g₁)
    (adj₂ : (horizontalRepresentation B).singletonPseudofunctor.map f₂ ⊣
      (horizontalRepresentation B).singletonPseudofunctor.map g₂) :
    (pathEvaluation B).map₂
        ((horizontalRepresentation B).singletonAdjunctionCompIso adj₁ adj₂).hom.τr =
      ((Paths.singleton B).mapAdjunctionCompIso
        (generatorAdjunctionEquiv B
          ((horizontalRepresentation B).singletonAdjunctionEquiv adj₁))
        (generatorAdjunctionEquiv B
          ((horizontalRepresentation B).singletonAdjunctionEquiv adj₂))).hom.τr := by
  rw [HorizontalRepresentation.singletonAdjunctionCompIso_hom_τr,
    Pseudofunctor.mapAdjunctionCompIso_hom_τr, singleton_mapComp_inv]
  exact @horizontalRepresentation_mulIso_hom B _ c.obj b.obj a.obj g₂ g₁

/-- In the strict horizontal bicategory `(implicitDoubleCategory B).HorizontalBicategory`, the
strict identity path and the represented singleton identity path are distinct `1`-morphisms,
although they evaluate to the same identity `1`-morphism in `B`. -/
theorem nil_ne_unit_toPath (a : B) :
    𝟙 (⟨a⟩ : (implicitDoubleCategory B).HorizontalBicategory) ≠
      (horizontalRepresentation B).singletonPseudofunctor.map
        (𝟙 (⟨a⟩ : (horizontalRepresentation B).GeneratorBicategory)) := by
  intro h
  have he := congrArg HorizontalGlobular.edge h
  cases he

section

variable {a b : (horizontalRepresentation B).GeneratorBicategory} {f : a ⟶ b} {g : b ⟶ a}

example (adj : f ⊣ g) :
    CategoryTheory.Bicategory.leftZigzag
        ((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj).unit
        ((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj).counit =
      eqToHom (by rw [Bicategory.Strict.id_comp, Bicategory.Strict.comp_id]) :=
  CategoryTheory.Bicategory.Adjunction.leftZigzag_eq_eqToHom
    ((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj)

example (adj : f ⊣ g) :
    CategoryTheory.Bicategory.rightZigzag
        ((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj).unit
        ((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj).counit =
      eqToHom (by rw [Bicategory.Strict.id_comp, Bicategory.Strict.comp_id]) :=
  CategoryTheory.Bicategory.Adjunction.rightZigzag_eq_eqToHom
    ((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj)

example (adj : f ⊣ g) :
    HEq (CategoryTheory.Bicategory.leftZigzag
          ((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj).unit
          ((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj).counit)
      (𝟙 ((horizontalRepresentation B).singletonPseudofunctor.map f)) :=
  CategoryTheory.Bicategory.Adjunction.leftZigzag_heq_id
    ((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj)

example (adj : f ⊣ g) :
    HEq (CategoryTheory.Bicategory.rightZigzag
          ((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj).unit
          ((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj).counit)
      (𝟙 ((horizontalRepresentation B).singletonPseudofunctor.map g)) :=
  CategoryTheory.Bicategory.Adjunction.rightZigzag_heq_id
    ((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj)

end

end TauCeti.Bicategory.Paths
