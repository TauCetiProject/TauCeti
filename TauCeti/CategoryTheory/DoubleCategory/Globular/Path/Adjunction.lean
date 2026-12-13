/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Globular.Path.Comparison
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Adjunction
public import TauCeti.CategoryTheory.Bicategory.Path.Adjunction.Evaluation
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Strict

/-!
# Adjunctions in represented globular path 2-categories

For any bicategory `B`, the strict `2`-isomorphisms of `Globular.Path.Comparison` transfer
specified adjunctions between `B` and the represented horizontal generator bicategory, and
between `Paths B` and the horizontal globular path bicategory.

We also establish compatibility between the horizontal-representation singleton adjunction
equivalence on `implicitDoubleCategory B` and `Paths.singletonAdjunctionEquiv`, including their
identity and composite adjunction comparisons (`Pseudofunctor.mapAdjunctionIdIso` and
`Pseudofunctor.mapAdjunctionCompIso`), together with represented-implicit-`2`-category checks for an
arbitrary non-strict bicategory `B`.

The horizontal zigzags of any specified adjunction in the horizontal globular path bicategory
evaluate to identities up to heterogeneous equality (`pathCellEquiv_leftZigzag_heq_id`,
`pathCellEquiv_rightZigzag_heq_id`).

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Propositions 2.5 and 2.7 and comparisons 2.9–2.10.
* Y. Mizuno and F. Chu, specified bicategorical adjunctions
  (`Mathlib.CategoryTheory.Bicategory.Adjunction.Basic`).
-/

public section

namespace TauCeti.Bicategory.Paths

open CategoryTheory CategoryTheory.Bicategory Quiver
open TauCeti.StrictDoubleCategory TauCeti.StrictDoubleCategory.HorizontalRepresentation

universe w v u

variable {B : Type u} [bicB : Bicategory.{w, v} B]

section GeneratorAdjunction

/-- Strict evaluation and singleton generator inclusion identify specified adjunctions in
`GeneratorBicategory` with specified adjunctions in `B`. -/
def generatorAdjunctionEquiv {x y : (horizontalRepresentation B).GeneratorBicategory}
    (f : x ⟶ y) (g : y ⟶ x) :
    (f ⊣ g) ≃ ((generatorEvaluation B).map f ⊣ (generatorEvaluation B).map g) :=
  (generatorEvaluation B).toPseudofunctor.adjunctionEquiv (fullyFaithfulGeneratorEvaluation B)

@[simp]
theorem generatorAdjunctionEquiv_apply
    {x y : (horizontalRepresentation B).GeneratorBicategory} {f : x ⟶ y} {g : y ⟶ x}
    (adj : f ⊣ g) :
    generatorAdjunctionEquiv f g adj =
      (generatorEvaluation B).toPseudofunctor.mapAdjunction adj :=
  Pseudofunctor.adjunctionEquiv_apply _ _ adj

@[simp]
theorem generatorAdjunctionEquiv_symm_apply
    {x y : (horizontalRepresentation B).GeneratorBicategory} {f : x ⟶ y} {g : y ⟶ x}
    (adj : (generatorEvaluation B).map f ⊣ (generatorEvaluation B).map g) :
    (generatorAdjunctionEquiv f g).symm adj =
      (generatorInclusion B).toPseudofunctor.mapAdjunction adj := by
  dsimp only [generatorAdjunctionEquiv]
  erw [Pseudofunctor.adjunctionEquiv_symm_apply]
  ext
  · apply (fullyFaithfulGeneratorEvaluation B x x).map_injective
    -- Compare the specified lifts through their common fully faithful evaluation.
    change (generatorEvaluation B).map₂ _ = (generatorEvaluation B).map₂ _
    erw [Pseudofunctor.map₂_liftAdjunction_unit, generatorEvaluation_mapId,
      generatorEvaluation_mapComp, Iso.refl_hom, Iso.refl_inv, Category.id_comp,
      Category.comp_id, (fun adj ↦ eq_of_heq ((conj_eqToHom_iff_heq' ..).mp
        ((generatorInclusion B).mapAdjunction_unit' adj))),
      generatorEvaluation_generatorInclusion_map₂]
  · apply (fullyFaithfulGeneratorEvaluation B y y).map_injective
    -- Compare the specified lifts through their common fully faithful evaluation.
    change (generatorEvaluation B).map₂ _ = (generatorEvaluation B).map₂ _
    erw [Pseudofunctor.map₂_liftAdjunction_counit, generatorEvaluation_mapComp,
      generatorEvaluation_mapId, Iso.refl_hom, Iso.refl_inv, Category.id_comp,
      Category.comp_id, (fun adj ↦ eq_of_heq ((conj_eqToHom_iff_heq' ..).mp
        ((generatorInclusion B).mapAdjunction_counit' adj))),
      generatorEvaluation_generatorInclusion_map₂]

theorem generatorAdjunctionEquiv_unit
    {x y : (horizontalRepresentation B).GeneratorBicategory} {f : x ⟶ y} {g : y ⟶ x}
    (adj : f ⊣ g) :
    (generatorAdjunctionEquiv f g adj).unit = (generatorEvaluation B).map₂ adj.unit := by
  erw [generatorAdjunctionEquiv_apply]
  exact eq_of_heq ((conj_eqToHom_iff_heq' ..).mp
    ((generatorEvaluation B).mapAdjunction_unit' adj))

theorem generatorAdjunctionEquiv_counit
    {x y : (horizontalRepresentation B).GeneratorBicategory} {f : x ⟶ y} {g : y ⟶ x}
    (adj : f ⊣ g) :
    (generatorAdjunctionEquiv f g adj).counit = (generatorEvaluation B).map₂ adj.counit := by
  erw [generatorAdjunctionEquiv_apply]
  exact eq_of_heq ((conj_eqToHom_iff_heq' ..).mp
    ((generatorEvaluation B).mapAdjunction_counit' adj))

theorem generatorEvaluation_map₂_generatorAdjunctionEquiv_symm_unit
    {x y : (horizontalRepresentation B).GeneratorBicategory} {f : x ⟶ y} {g : y ⟶ x}
    (adj : (generatorEvaluation B).map f ⊣ (generatorEvaluation B).map g) :
    (generatorEvaluation B).map₂ ((generatorAdjunctionEquiv f g).symm adj).unit = adj.unit := by
  have h := congrArg (fun a ↦ a.unit) ((generatorAdjunctionEquiv f g).apply_symm_apply adj)
  erw [generatorAdjunctionEquiv_unit] at h
  exact h

theorem generatorEvaluation_map₂_generatorAdjunctionEquiv_symm_counit
    {x y : (horizontalRepresentation B).GeneratorBicategory} {f : x ⟶ y} {g : y ⟶ x}
    (adj : (generatorEvaluation B).map f ⊣ (generatorEvaluation B).map g) :
    (generatorEvaluation B).map₂ ((generatorAdjunctionEquiv f g).symm adj).counit =
      adj.counit := by
  have h := congrArg (fun a ↦ a.counit) ((generatorAdjunctionEquiv f g).apply_symm_apply adj)
  erw [generatorAdjunctionEquiv_counit] at h
  exact h

end GeneratorAdjunction

section PathAdjunction

/-- Strict evaluation and inclusion of paths identify specified adjunctions in the horizontal
globular bicategory with specified adjunctions in `Paths B`. -/
def pathAdjunctionEquiv {a b : (implicitDoubleCategory B).HorizontalBicategory}
    (p : a ⟶ b) (q : b ⟶ a) :
    (p ⊣ q) ≃ Adjunction (B := Paths B) (a := ⟨a.obj⟩) (b := ⟨b.obj⟩) p.edge q.edge :=
  (pathEvaluation B).toPseudofunctor.adjunctionEquiv (fullyFaithfulPathEvaluation B)

@[simp]
theorem pathAdjunctionEquiv_apply {a b : (implicitDoubleCategory B).HorizontalBicategory}
    {p : a ⟶ b} {q : b ⟶ a} (adj : p ⊣ q) :
    pathAdjunctionEquiv p q adj = (pathEvaluation B).toPseudofunctor.mapAdjunction adj :=
  Pseudofunctor.adjunctionEquiv_apply _ _ adj

@[simp]
theorem pathAdjunctionEquiv_symm_apply {a b : (implicitDoubleCategory B).HorizontalBicategory}
    {p : a ⟶ b} {q : b ⟶ a}
    (adj : Adjunction (B := Paths B) (a := ⟨a.obj⟩) (b := ⟨b.obj⟩) p.edge q.edge) :
    (pathAdjunctionEquiv p q).symm adj =
      (pathInclusion B).toPseudofunctor.mapAdjunction adj := by
  dsimp only [pathAdjunctionEquiv]
  erw [Pseudofunctor.adjunctionEquiv_symm_apply]
  ext
  · apply HorizontalGlobular.hom_ext
    apply (pathCellEquiv _ _).injective
    -- Express the globular cell comparison using the path evaluation map.
    change (pathEvaluation B).map₂ _ = (pathEvaluation B).map₂ _
    erw [Pseudofunctor.map₂_liftAdjunction_unit, (pathEvaluation B).mapId_eq_eqToIso,
      (pathEvaluation B).mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_refl,
      eqToHom_refl, Category.id_comp, Category.comp_id,
      (fun adj ↦ eq_of_heq ((conj_eqToHom_iff_heq' ..).mp
        ((pathInclusion B).mapAdjunction_unit' adj)))]
    exact (pathInclusion_map₂ B adj.unit).symm
  · apply HorizontalGlobular.hom_ext
    apply (pathCellEquiv _ _).injective
    -- Express the globular cell comparison using the path evaluation map.
    change (pathEvaluation B).map₂ _ = (pathEvaluation B).map₂ _
    erw [Pseudofunctor.map₂_liftAdjunction_counit, (pathEvaluation B).mapComp_eq_eqToIso,
      (pathEvaluation B).mapId_eq_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_refl,
      eqToHom_refl, Category.id_comp, Category.comp_id,
      (fun adj ↦ eq_of_heq ((conj_eqToHom_iff_heq' ..).mp
        ((pathInclusion B).mapAdjunction_counit' adj)))]
    exact (pathInclusion_map₂ B adj.counit).symm

theorem pathAdjunctionEquiv_unit {a b : (implicitDoubleCategory B).HorizontalBicategory}
    {p : a ⟶ b} {q : b ⟶ a} (adj : p ⊣ q) :
    (pathAdjunctionEquiv p q adj).unit = (pathEvaluation B).map₂ adj.unit :=
  (congrArg (fun a ↦ a.unit) (pathAdjunctionEquiv_apply adj)).trans
    (eq_of_heq ((conj_eqToHom_iff_heq' ..).mp
      ((pathEvaluation B).mapAdjunction_unit' adj)))

theorem pathAdjunctionEquiv_counit {a b : (implicitDoubleCategory B).HorizontalBicategory}
    {p : a ⟶ b} {q : b ⟶ a} (adj : p ⊣ q) :
    (pathAdjunctionEquiv p q adj).counit = (pathEvaluation B).map₂ adj.counit :=
  (congrArg (fun a ↦ a.counit) (pathAdjunctionEquiv_apply adj)).trans
    (eq_of_heq ((conj_eqToHom_iff_heq' ..).mp
      ((pathEvaluation B).mapAdjunction_counit' adj)))

end PathAdjunction

section SingletonCompatibility

/-- Inserting an adjunction via `generatorInclusion`, transferring to singleton paths via the
horizontal representation, and evaluating to `Paths B` recovers `adj.toPaths`. -/
theorem pathEvaluation_mapAdjunction_singletonAdjunctionEquiv_symm_generatorInclusion
    {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    (pathEvaluation B).toPseudofunctor.mapAdjunction
        ((horizontalRepresentation B).singletonAdjunctionEquiv.symm
          ((generatorInclusion B).toPseudofunctor.mapAdjunction adj)) =
      adj.toPaths := by
  ext
  · erw [← pathAdjunctionEquiv_apply, pathAdjunctionEquiv_unit,
      HorizontalRepresentation.singletonAdjunctionEquiv_symm_unit, Adjunction.toPaths_unit]
    -- Unfold `pathEvaluation` to `horizontalEvaluation` on the conjugated unit composite.
    change (horizontalEvaluation B a a).map
        (((horizontalRepresentation B).unitIso a).hom ≫
          ((generatorInclusion B).toPseudofunctor.mapAdjunction adj).unit.hom ≫
          ((horizontalRepresentation B).mulIso f g).inv) =
      adj.unit
    erw [Functor.map_comp, Functor.map_comp, horizontalRepresentation_unitIso_hom,
      horizontalRepresentation_mulIso_inv, Category.id_comp, Category.comp_id]
    have h := generatorEvaluation_map₂_generatorAdjunctionEquiv_symm_unit
      (x := ⟨a⟩) (y := ⟨b⟩) (f := f) (g := g) adj
    erw [generatorAdjunctionEquiv_symm_apply] at h
    exact h
  · erw [← pathAdjunctionEquiv_apply, pathAdjunctionEquiv_counit,
      HorizontalRepresentation.singletonAdjunctionEquiv_symm_counit, Adjunction.toPaths_counit]
    -- Unfold `pathEvaluation` to `horizontalEvaluation` on the conjugated counit composite.
    change (horizontalEvaluation B b b).map
        (((horizontalRepresentation B).mulIso g f).hom ≫
          ((generatorInclusion B).toPseudofunctor.mapAdjunction adj).counit.hom ≫
          ((horizontalRepresentation B).unitIso b).inv) =
      adj.counit
    erw [Functor.map_comp, Functor.map_comp, horizontalRepresentation_mulIso_hom,
      horizontalRepresentation_unitIso_inv, Category.id_comp, Category.comp_id]
    have h := generatorEvaluation_map₂_generatorAdjunctionEquiv_symm_counit
      (x := ⟨a⟩) (y := ⟨b⟩) (f := f) (g := g) adj
    erw [generatorAdjunctionEquiv_symm_apply] at h
    exact h

/-- Transferring an adjunction to singleton paths via the horizontal representation agrees with
`pathInclusion` applied to `adj.toPaths`. -/
theorem singletonAdjunctionEquiv_symm_generatorInclusion_eq_pathInclusion
    {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    (horizontalRepresentation B).singletonAdjunctionEquiv.symm
        ((generatorInclusion B).toPseudofunctor.mapAdjunction adj) =
      (pathInclusion B).toPseudofunctor.mapAdjunction adj.toPaths := by
  rw [← pathEvaluation_mapAdjunction_singletonAdjunctionEquiv_symm_generatorInclusion adj]
  have h := (pathAdjunctionEquiv _ _).symm_apply_apply
    ((horizontalRepresentation B).singletonAdjunctionEquiv.symm
      ((generatorInclusion B).toPseudofunctor.mapAdjunction adj))
  rw [pathAdjunctionEquiv_symm_apply, pathAdjunctionEquiv_apply] at h
  exact h.symm

/-- Applying the horizontal representation's singleton adjunction equivalence and evaluating to `B`
agrees with evaluating to `Paths B` and stripping singleton paths (`Adjunction.ofPaths`). -/
@[simp]
theorem generatorEvaluation_mapAdjunction_singletonAdjunctionEquiv
    {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : (horizontalRepresentation B).singletonPseudofunctor.map
        (f : (⟨a⟩ : (horizontalRepresentation B).GeneratorBicategory) ⟶ ⟨b⟩) ⊣
      (horizontalRepresentation B).singletonPseudofunctor.map
        (g : (⟨b⟩ : (horizontalRepresentation B).GeneratorBicategory) ⟶ ⟨a⟩)) :
    (generatorEvaluation B).toPseudofunctor.mapAdjunction
        ((horizontalRepresentation B).singletonAdjunctionEquiv adj) =
      ((pathEvaluation B).toPseudofunctor.mapAdjunction adj).ofPaths := by
  ext
  · erw [← generatorAdjunctionEquiv_apply, generatorAdjunctionEquiv_unit,
      generatorEvaluation_map₂, ← horizontalEvaluation_map,
      HorizontalRepresentation.singletonAdjunctionEquiv_unit_hom, Functor.map_comp,
      Functor.map_comp, horizontalRepresentation_unitIso_inv,
      horizontalRepresentation_mulIso_hom, Category.id_comp, Category.comp_id]
    -- Evaluate the RHS path unit to match the underlying horizontal evaluation cell.
    erw [Adjunction.ofPaths_unit,
      ← pathAdjunctionEquiv_apply, pathAdjunctionEquiv_unit]
    rfl
  · erw [← generatorAdjunctionEquiv_apply, generatorAdjunctionEquiv_counit,
      generatorEvaluation_map₂, ← horizontalEvaluation_map,
      HorizontalRepresentation.singletonAdjunctionEquiv_counit_hom, Functor.map_comp,
      Functor.map_comp, horizontalRepresentation_mulIso_inv,
      horizontalRepresentation_unitIso_hom, Category.id_comp, Category.comp_id]
    -- Evaluate the RHS path counit to match the underlying horizontal evaluation cell.
    erw [Adjunction.ofPaths_counit,
      ← pathAdjunctionEquiv_apply, pathAdjunctionEquiv_counit]
    rfl

end SingletonCompatibility

section IdentityAndCompCompatibility

/-- Evaluating the left 2-cell component of the horizontal representation's
`singletonAdjunctionIdIso` recovers `Pseudofunctor.mapAdjunctionIdIso`. -/
theorem pathEvaluation_map₂_singletonAdjunctionIdIso_hom_τl (a : B) :
    (pathEvaluation B).map₂
        ((horizontalRepresentation B).singletonAdjunctionIdIso ⟨a⟩).hom.τl =
      ((singleton B).mapId a).hom := by
  erw [HorizontalRepresentation.singletonAdjunctionIdIso_hom_τl]
  exact horizontalRepresentation_unitIso_inv a

/-- Evaluating the right 2-cell component of the horizontal representation's
`singletonAdjunctionIdIso` recovers `Pseudofunctor.mapAdjunctionIdIso`. -/
theorem pathEvaluation_map₂_singletonAdjunctionIdIso_hom_τr (a : B) :
    (pathEvaluation B).map₂
        ((horizontalRepresentation B).singletonAdjunctionIdIso ⟨a⟩).hom.τr =
      ((singleton B).mapId a).inv := by
  erw [HorizontalRepresentation.singletonAdjunctionIdIso_hom_τr]
  exact horizontalRepresentation_unitIso_hom a

/-- Evaluating the left 2-cell component of the horizontal representation's
`singletonAdjunctionCompIso` recovers `Pseudofunctor.mapAdjunctionCompIso`. -/
theorem pathEvaluation_map₂_singletonAdjunctionCompIso_hom_τl {a b c : B}
    {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    (pathEvaluation B).map₂
        ((horizontalRepresentation B).singletonAdjunctionCompIso
          ((horizontalRepresentation B).singletonAdjunctionEquiv.symm
            ((generatorInclusion B).toPseudofunctor.mapAdjunction adj₁))
          ((horizontalRepresentation B).singletonAdjunctionEquiv.symm
            ((generatorInclusion B).toPseudofunctor.mapAdjunction adj₂))).hom.τl =
      ((singleton B).mapAdjunctionCompIso adj₁ adj₂).hom.τl := by
  erw [HorizontalRepresentation.singletonAdjunctionCompIso_hom_τl,
    Pseudofunctor.mapAdjunctionCompIso_hom_τl]
  exact horizontalRepresentation_mulIso_inv f₁ f₂

/-- Evaluating the right 2-cell component of the horizontal representation's
`singletonAdjunctionCompIso` recovers `Pseudofunctor.mapAdjunctionCompIso`. -/
theorem pathEvaluation_map₂_singletonAdjunctionCompIso_hom_τr {a b c : B}
    {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    (pathEvaluation B).map₂
        ((horizontalRepresentation B).singletonAdjunctionCompIso
          ((horizontalRepresentation B).singletonAdjunctionEquiv.symm
            ((generatorInclusion B).toPseudofunctor.mapAdjunction adj₁))
          ((horizontalRepresentation B).singletonAdjunctionEquiv.symm
            ((generatorInclusion B).toPseudofunctor.mapAdjunction adj₂))).hom.τr =
      ((singleton B).mapAdjunctionCompIso adj₁ adj₂).hom.τr := by
  erw [HorizontalRepresentation.singletonAdjunctionCompIso_hom_τr,
    Pseudofunctor.mapAdjunctionCompIso_hom_τr]
  exact horizontalRepresentation_mulIso_hom g₂ g₁

end IdentityAndCompCompatibility

section RepresentedChecks

/-- The empty horizontal path on `a` is distinct from the singleton path generated by
`(horizontalRepresentation B).unit a`, witnessing that `unitIso` compares non-strictly equal
1-cells in `implicitDoubleCategory B`. -/
theorem nil_ne_unit_toPath (a : B) :
    (Path.nil : Path a a) ≠ ((horizontalRepresentation B).unit a).toPath := by
  rw [horizontalRepresentation_unit]
  rintro ⟨⟩

/-- In the represented implicit `2`-category `implicitDoubleCategory B`, for an arbitrary
non-strict bicategory `B`, the identity `1`-cell at `a` of the underlying generator bicategory
is the chosen unit generator, which is `𝟙 a`, while the identity of the strict horizontal path
bicategory is the empty path `[]`, which differs from the singleton path on that generator. -/
example (a : B) :
    (𝟙 (⟨a⟩ : (horizontalRepresentation B).GeneratorBicategory) : _ ⟶ _) =
        (horizontalRepresentation B).unit a ∧
      (horizontalRepresentation B).unit a = 𝟙 a ∧
      (𝟙 (⟨a⟩ : (implicitDoubleCategory B).HorizontalBicategory) : _ ⟶ _).edge = Path.nil ∧
      (Path.nil : Path a a) ≠ ((horizontalRepresentation B).unit a).toPath :=
  ⟨rfl, horizontalRepresentation_unit a, rfl, nil_ne_unit_toPath a⟩

/-- Explicit left zigzag identity for the conjugated singleton adjunction in the represented
implicit `2`-category `implicitDoubleCategory B`, for an arbitrary non-strict bicategory `B`. -/
theorem leftZigzag_singletonAdjunctionEquiv_symm
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f : a ⟶ b} {g : b ⟶ a}
    (adj : f ⊣ g) :
    leftZigzag
        ((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj).unit
        ((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj).counit =
      eqToHom (by simp only [CategoryTheory.Bicategory.Strict.id_comp,
        CategoryTheory.Bicategory.Strict.comp_id]) := by
  rw [((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj).left_triangle,
    CategoryTheory.Bicategory.Strict.leftUnitor_eqToIso,
    CategoryTheory.Bicategory.Strict.rightUnitor_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_trans]

/-- Explicit right zigzag identity for the conjugated singleton adjunction in the represented
implicit `2`-category `implicitDoubleCategory B`, for an arbitrary non-strict bicategory `B`. -/
theorem rightZigzag_singletonAdjunctionEquiv_symm
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f : a ⟶ b} {g : b ⟶ a}
    (adj : f ⊣ g) :
    rightZigzag
        ((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj).unit
        ((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj).counit =
      eqToHom (by simp only [CategoryTheory.Bicategory.Strict.id_comp,
        CategoryTheory.Bicategory.Strict.comp_id]) := by
  rw [((horizontalRepresentation B).singletonAdjunctionEquiv.symm adj).right_triangle,
    CategoryTheory.Bicategory.Strict.rightUnitor_eqToIso,
    CategoryTheory.Bicategory.Strict.leftUnitor_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_trans]

end RepresentedChecks

/-- The horizontal left zigzag of any adjunction in
`(implicitDoubleCategory B).HorizontalBicategory` is heterogeneously equal to `𝟙 p.edge.eval`
after evaluation. -/
theorem pathCellEquiv_leftZigzag_heq_id
    {a b : (implicitDoubleCategory B).HorizontalBicategory} {p : a ⟶ b} {q : b ⟶ a}
    (adj : p ⊣ q) :
    HEq (pathCellEquiv _ _ (leftZigzag adj.unit adj.counit).cell) (𝟙 p.edge.eval) := by
  rw [← pathEvaluation_map₂, Adjunction.leftZigzag_eq_eqToHom, PrelaxFunctor.map₂_eqToHom,
    Paths.eqToHom_def]
  have h₁ : (𝟙 a ≫ p).edge.eval = p.edge.eval := by
    rw [Bicategory.Strict.id_comp]
  exact (eqToHom_heq_id_dom _ _ _).trans (congr_arg_heq (fun x ↦ 𝟙 x) h₁)

/-- The horizontal right zigzag of any adjunction in
`(implicitDoubleCategory B).HorizontalBicategory` is heterogeneously equal to `𝟙 q.edge.eval`
after evaluation. -/
theorem pathCellEquiv_rightZigzag_heq_id
    {a b : (implicitDoubleCategory B).HorizontalBicategory} {p : a ⟶ b} {q : b ⟶ a}
    (adj : p ⊣ q) :
    HEq (pathCellEquiv _ _ (rightZigzag adj.unit adj.counit).cell) (𝟙 q.edge.eval) := by
  rw [← pathEvaluation_map₂, Adjunction.rightZigzag_eq_eqToHom, PrelaxFunctor.map₂_eqToHom,
    Paths.eqToHom_def]
  have h₁ : (q ≫ 𝟙 a).edge.eval = q.edge.eval := by
    rw [Bicategory.Strict.comp_id]
  exact (eqToHom_heq_id_dom _ _ _).trans (congr_arg_heq (fun x ↦ 𝟙 x) h₁)

end TauCeti.Bicategory.Paths
