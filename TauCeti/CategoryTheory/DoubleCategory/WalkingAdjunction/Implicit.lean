/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Universal
public import TauCeti.CategoryTheory.DoubleCategory.Globular.OfBicategory.Comparison
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.Adjunction
import TauCeti.CategoryTheory.Bicategory.Adjunction.Pseudofunctor

/-!
# The walking adjunction in implicit 2-categories

An adjunction between singleton paths in an implicit 2-category extends to a
generator-preserving strict 2-functor from the walking adjunction. The construction
uses only the empty-vertical presentation; it requires no representation or chosen
composites of generators. Forgetting the presentations recovers the universal
extension of the full specified adjunction, including its unit and counit.

Packaging the generating adjunction inside `implicitTwoCategory` as `implicitAdjunction`
and `implicitSingletonAdjunction` yields direct unit and counit evaluation lemmas
(`implicitExtension_map₂_unit`, `implicitExtension_map₂_counit`), a bijective
correspondence `implicitAdjunctionEquiv` between horizontal singleton-path adjunctions
in `D` and `ImplicitTwoFunctor implicitTwoCategory D` functorially in `D`
(`implicitExtension_id`, `implicitExtension_comp`, `implicitAdjunctionEquiv_comp`), and
extensionality from unit and counit images (`implicitTwoFunctor_ext_unit_counit`).

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Definitions 2.1 and 3.1.
-/

public section

universe s s₂ u u₂ h h₂

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

variable {O : Type u} {H : Quiver.{h} O} (D : ImplicitTwoCategory.{s} O H)
  {a b : O} (F : @Quiver.Hom O H a b) (G : @Quiver.Hom O H b a)

variable (A : CategoryTheory.Bicategory.Adjunction (B := D.HorizontalBicategory)
  (a := ⟨a⟩) (b := ⟨b⟩)
  (⟨F.toPath⟩ : (⟨a⟩ : D.HorizontalBicategory) ⟶ ⟨b⟩)
  (⟨G.toPath⟩ : (⟨b⟩ : D.HorizontalBicategory) ⟶ ⟨a⟩))

/-- The universal extension of an adjunction between singleton paths, as a
generator-preserving functor of implicit 2-categories. Its object and arrow maps
compute so the generator images can be used in dependent adjunction types. -/
@[expose]
def implicitExtension : ImplicitTwoFunctor implicitTwoCategory D where
  toStrictPseudofunctor := (GlobularDouble.evaluation WalkingAdjunction).comp A.walkingExtension
  generator e := match e with
    | .f => F
    | .g => G
  map_singleton e := by
    cases e
    · -- Match the free singleton and the horizontal-edge wrapper with the named generator.
      change (A.walkingExtension.map WalkingAdjunction.f).edge = F.toPath
      rw [A.walkingExtension_map_f]
    · -- The same boundary normalization is needed for the generating right adjoint.
      change (A.walkingExtension.map WalkingAdjunction.g).edge = G.toPath
      rw [A.walkingExtension_map_g]

@[simp]
theorem implicitExtension_obj_plus :
    (implicitExtension D F G A).obj ⟨plus⟩ = ⟨a⟩ := by
  exact A.walkingExtension_obj_plus

@[simp]
theorem implicitExtension_obj_minus :
    (implicitExtension D F G A).obj ⟨minus⟩ = ⟨b⟩ := by
  exact A.walkingExtension_obj_minus

@[simp]
theorem implicitExtension_generator_f :
    (implicitExtension D F G A).generator WalkingAdjunctionQuiver.Arrow.f = F := (rfl)

@[simp]
theorem implicitExtension_generator_g :
    (implicitExtension D F G A).generator WalkingAdjunctionQuiver.Arrow.g = G := (rfl)

/-- Forgetting the generator-preserving structure evaluates the source
presentation before applying the universal extension. -/
theorem implicitExtension_toStrictPseudofunctor :
    (implicitExtension D F G A).toStrictPseudofunctor =
      (GlobularDouble.evaluation WalkingAdjunction).comp A.walkingExtension := (rfl)

/-- On any path the implicit extension is the original free-path extension. -/
@[simp]
theorem implicitExtension_map {x y : implicitTwoCategory.HorizontalBicategory} (p : x ⟶ y) :
    (implicitExtension D F G A).map p = A.walkingExtension.map p.edge := (rfl)

/-- A globular cell is interpreted by the universal extension of the specified
adjunction after removing its empty-vertical presentation. -/
theorem implicitExtension_map₂ {x y : implicitTwoCategory.HorizontalBicategory}
    {p q : x ⟶ y} (α : p ⟶ q) :
    (implicitExtension D F G A).map₂ α =
      A.walkingExtension.map₂ (GlobularDouble.cellEquiv WalkingAdjunction p.edge q.edge α.cell) :=
  (rfl)

/-- Removing the source's double presentation recovers the universal extension
on the full strict 2-functor data. -/
@[simp]
theorem inclusion_comp_implicitExtension :
    (GlobularDouble.inclusion WalkingAdjunction).comp
      (implicitExtension D F G A).toStrictPseudofunctor = A.walkingExtension := by
  apply StrictPseudofunctor.ext
  exact congrArg (fun J ↦ (J.comp A.walkingExtension).toPrelaxFunctor)
    (GlobularDouble.inclusion_comp_evaluation WalkingAdjunction)

/-- Restricting the implicit extension recovers the specified adjunction,
including its unit and counit, up to the equalities of the generator images. -/
theorem implicitExtension_mapAdjunction_heq :
    HEq (((GlobularDouble.inclusion WalkingAdjunction).comp
      (implicitExtension D F G A).toStrictPseudofunctor).mapAdjunction adjunction) A := by
  rw [inclusion_comp_implicitExtension]
  exact A.walkingExtension_mapAdjunction_heq

/-- An implicit extension is uniquely determined by its two object images,
singleton arrow images, and full specified adjunction. -/
theorem implicitExtension_unique (K : ImplicitTwoFunctor implicitTwoCategory D)
    (hplus : K.obj ⟨plus⟩ = ⟨a⟩) (hminus : K.obj ⟨minus⟩ = ⟨b⟩)
    (hf : HEq (K.map (⟨f⟩ : (⟨plus⟩ : implicitTwoCategory.HorizontalBicategory) ⟶ ⟨minus⟩))
      (⟨F.toPath⟩ : (⟨a⟩ : D.HorizontalBicategory) ⟶ ⟨b⟩))
    (hg : HEq (K.map (⟨g⟩ : (⟨minus⟩ : implicitTwoCategory.HorizontalBicategory) ⟶ ⟨plus⟩))
      (⟨G.toPath⟩ : (⟨b⟩ : D.HorizontalBicategory) ⟶ ⟨a⟩))
    (hA : HEq (((GlobularDouble.inclusion WalkingAdjunction).comp
      K.toStrictPseudofunctor).mapAdjunction adjunction) A) :
    K = implicitExtension D F G A := by
  have h : (GlobularDouble.inclusion WalkingAdjunction).comp K.toStrictPseudofunctor =
      A.walkingExtension := by
    apply StrictPseudofunctor.ext_walkingAdjunction_generators
    · exact hplus.trans A.walkingExtension_obj_plus.symm
    · exact hminus.trans A.walkingExtension_obj_minus.symm
    · exact hf.trans (heq_of_eq A.walkingExtension_map_f.symm)
    · exact hg.trans (heq_of_eq A.walkingExtension_map_g.symm)
    · exact hA.trans A.walkingExtension_mapAdjunction_heq.symm
  have recover (J : StrictPseudofunctor implicitTwoCategory.HorizontalBicategory
      D.HorizontalBicategory) :
      (GlobularDouble.evaluation WalkingAdjunction).comp
        ((GlobularDouble.inclusion WalkingAdjunction).comp J) = J := by
    apply StrictPseudofunctor.ext
    exact congrArg (fun L ↦ (L.comp J).toPrelaxFunctor)
      (GlobularDouble.evaluation_comp_inclusion WalkingAdjunction)
  apply ImplicitTwoFunctor.ext
  rw [← recover K.toStrictPseudofunctor, h, implicitExtension_toStrictPseudofunctor]

/-- The generating adjunction `f ⊣ g` inside the empty-vertical implicit 2-category
presentation of the walking adjunction. -/
@[expose]
def implicitAdjunction :
    CategoryTheory.Bicategory.Adjunction (B := implicitTwoCategory.HorizontalBicategory)
      (a := ⟨plus⟩) (b := ⟨minus⟩)
      (HorizontalGlobular.mk f) (HorizontalGlobular.mk g) :=
  (GlobularDouble.inclusion WalkingAdjunction).mapAdjunction adjunction

private theorem cellEquiv_eqToHom_inclusion_map₂_eqToHom
    {a b : WalkingAdjunction} {p q p₀ q₀ : a ⟶ b}
    (hp : (⟨p₀⟩ : (GlobularDouble.inclusion WalkingAdjunction).obj a ⟶
        (GlobularDouble.inclusion WalkingAdjunction).obj b) =
      (GlobularDouble.inclusion WalkingAdjunction).map p)
    (hq : (GlobularDouble.inclusion WalkingAdjunction).map q =
      (⟨q₀⟩ : (GlobularDouble.inclusion WalkingAdjunction).obj a ⟶
        (GlobularDouble.inclusion WalkingAdjunction).obj b))
    (α : p ⟶ q) {β : p₀ ⟶ q₀} (h : HEq α β) :
    GlobularDouble.cellEquiv WalkingAdjunction p₀ q₀
      (eqToHom hp ≫ (GlobularDouble.inclusion WalkingAdjunction).map₂ α ≫ eqToHom hq).cell =
      β := by
  have hp' : p₀ = p := congrArg HorizontalGlobular.edge hp
  have hq' : q = q₀ := congrArg HorizontalGlobular.edge hq
  subst hp' hq'
  cases eq_of_heq h
  rw [HorizontalGlobular.eqToHom_comp_eqToHom_cell]
  -- Reduce the empty-path boundaries of `inclusion` to match `cellEquiv_cast`.
  erw [GlobularDouble.cellEquiv_cast, GlobularDouble.inclusion_map₂, eqToHom_refl,
    eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Removing the empty-vertical presentation from `implicitAdjunction`'s unit recovers `unit`. -/
@[simp]
theorem implicitAdjunction_unit_cell :
    GlobularDouble.cellEquiv WalkingAdjunction (𝟙 plus) (f ≫ g)
      implicitAdjunction.unit.cell = unit := by
  dsimp only [implicitAdjunction]
  rw [StrictPseudofunctor.mapAdjunction_unit']
  exact cellEquiv_eqToHom_inclusion_map₂_eqToHom _ _ adjunction.unit (heq_of_eq adjunction_unit)

/-- Removing the empty-vertical presentation from `implicitAdjunction`'s counit recovers
`counit`. -/
@[simp]
theorem implicitAdjunction_counit_cell :
    GlobularDouble.cellEquiv WalkingAdjunction (g ≫ f) (𝟙 minus)
      implicitAdjunction.counit.cell = counit := by
  dsimp only [implicitAdjunction]
  rw [StrictPseudofunctor.mapAdjunction_counit']
  exact cellEquiv_eqToHom_inclusion_map₂_eqToHom _ _ adjunction.counit (heq_of_eq adjunction_counit)

/-- Evaluating the implicit generating adjunction recovers `WalkingAdjunction.adjunction`. -/
@[simp]
theorem evaluation_mapAdjunction_implicitAdjunction :
    (GlobularDouble.evaluation WalkingAdjunction).mapAdjunction implicitAdjunction =
      adjunction := by
  apply eq_of_heq
  have h : HEq ((GlobularDouble.evaluation WalkingAdjunction).mapAdjunction implicitAdjunction)
      (((GlobularDouble.inclusion WalkingAdjunction).comp
        (GlobularDouble.evaluation WalkingAdjunction)).mapAdjunction adjunction) :=
    heq_of_eq (StrictPseudofunctor.comp_mapAdjunction _ _ _).symm
  refine h.trans ?_
  rw [GlobularDouble.inclusion_comp_evaluation, StrictPseudofunctor.id_mapAdjunction]
  exact HEq.rfl

/-- The generating adjunction packaged as a horizontal singleton-path adjunction in
`implicitTwoCategory`. Its body is exposed so its endpoints and generating arrows compute in
dependent adjunction types. -/
@[expose]
def implicitSingletonAdjunction :
    StrictDoubleCategory.HorizontalSingletonAdjunction implicitTwoCategory where
  src := plus
  dst := minus
  left := WalkingAdjunctionQuiver.Arrow.f
  right := WalkingAdjunctionQuiver.Arrow.g
  adj := implicitAdjunction

@[simp]
theorem implicitSingletonAdjunction_src : implicitSingletonAdjunction.src = plus := (rfl)

@[simp]
theorem implicitSingletonAdjunction_dst : implicitSingletonAdjunction.dst = minus := (rfl)

@[simp]
theorem implicitSingletonAdjunction_left :
    implicitSingletonAdjunction.left = WalkingAdjunctionQuiver.Arrow.f := (rfl)

@[simp]
theorem implicitSingletonAdjunction_right :
    implicitSingletonAdjunction.right = WalkingAdjunctionQuiver.Arrow.g := (rfl)

@[simp]
theorem implicitSingletonAdjunction_adj :
    implicitSingletonAdjunction.adj = implicitAdjunction := (rfl)

/-- Evaluating `implicitExtension` on the generating unit recovers `A.unit` up to free-path
evaluation equalities. -/
@[simp]
theorem implicitExtension_map₂_unit :
    (implicitExtension D F G A).map₂ implicitAdjunction.unit =
      eqToHom ((pathFunctor _ _).map_id plus) ≫ A.unit ≫
        eqToHom ((congrArg₂ (· ≫ ·) (pathFunctor_map_f _ _).symm
          (pathFunctor_map_g _ _).symm).trans ((pathFunctor _ _).map_comp f g).symm) := by
  rw [implicitExtension_map₂]
  -- Match the `implicitTwoCategory` path endpoints with `WalkingAdjunction`.
  erw [implicitAdjunction_unit_cell]
  exact A.walkingExtension_map₂_unit

/-- Evaluating `implicitExtension` on the generating counit recovers `A.counit` up to free-path
evaluation equalities. -/
@[simp]
theorem implicitExtension_map₂_counit :
    (implicitExtension D F G A).map₂ implicitAdjunction.counit =
      eqToHom (((pathFunctor _ _).map_comp g f).trans
        (congrArg₂ (· ≫ ·) (pathFunctor_map_g _ _) (pathFunctor_map_f _ _))) ≫
        A.counit ≫ eqToHom ((pathFunctor _ _).map_id minus).symm := by
  rw [implicitExtension_map₂]
  -- Match the `implicitTwoCategory` path endpoints with `WalkingAdjunction`.
  erw [implicitAdjunction_counit_cell]
  exact A.walkingExtension_map₂_counit

/-- Restricting the implicit extension along `implicitSingletonAdjunction` recovers
`⟨a, b, F, G, A⟩`. -/
@[simp]
theorem implicitExtension_mapSingletonAdjunction :
    (implicitExtension D F G A).mapSingletonAdjunction implicitSingletonAdjunction =
      ⟨a, b, F, G, A⟩ := by
  refine StrictDoubleCategory.HorizontalSingletonAdjunction.ext rfl rfl HEq.rfl HEq.rfl ?_
  refine (ImplicitTwoFunctor.mapSingletonAdjunction_adj_heq _ _).trans ?_
  have h : HEq ((implicitExtension D F G A).toStrictPseudofunctor.mapAdjunction
      ((GlobularDouble.inclusion WalkingAdjunction).mapAdjunction adjunction))
      (((GlobularDouble.inclusion WalkingAdjunction).comp
        (implicitExtension D F G A).toStrictPseudofunctor).mapAdjunction adjunction) :=
    heq_of_eq (StrictPseudofunctor.comp_mapAdjunction _ _ _).symm
  refine h.trans ?_
  rw [inclusion_comp_implicitExtension]
  exact A.walkingExtension_mapAdjunction_heq

/-- Every generator-preserving strict 2-functor from `implicitTwoCategory` is the universal
implicit extension of its image of `implicitSingletonAdjunction`. -/
@[simp]
theorem implicitExtension_restrict (K : ImplicitTwoFunctor implicitTwoCategory D) :
    implicitExtension D (K.generator .f) (K.generator .g)
        (K.mapSingletonAdjunction implicitSingletonAdjunction).adj = K := by
  symm
  refine implicitExtension_unique D _ _ _ K rfl rfl
    (heq_of_eq (HorizontalGlobular.ext (K.map_singleton .f)))
    (heq_of_eq (HorizontalGlobular.ext (K.map_singleton .g))) ?_
  dsimp only [implicitAdjunction]
  refine (heq_of_eq (StrictPseudofunctor.comp_mapAdjunction _ _ _)).trans ?_
  have h := (ImplicitTwoFunctor.mapSingletonAdjunction_adj_heq K implicitSingletonAdjunction).symm
  rw [implicitSingletonAdjunction_adj] at h
  exact h

/-- Extending the generating singleton-path adjunction inside `implicitTwoCategory` gives the
identity implicit 2-functor. -/
@[simp]
theorem implicitExtension_id :
    implicitExtension implicitTwoCategory .f .g implicitAdjunction =
      ImplicitTwoFunctor.id implicitTwoCategory := by
  symm
  refine implicitExtension_unique implicitTwoCategory .f .g implicitAdjunction
    (ImplicitTwoFunctor.id implicitTwoCategory) rfl rfl HEq.rfl HEq.rfl ?_
  have h1 : HEq (((GlobularDouble.inclusion WalkingAdjunction).comp
      (ImplicitTwoFunctor.id implicitTwoCategory).toStrictPseudofunctor).mapAdjunction adjunction)
      ((ImplicitTwoFunctor.id implicitTwoCategory).toStrictPseudofunctor.mapAdjunction
        implicitAdjunction) :=
    heq_of_eq (StrictPseudofunctor.comp_mapAdjunction _ _ _)
  have h2 : HEq ((ImplicitTwoFunctor.id implicitTwoCategory).toStrictPseudofunctor.mapAdjunction
      implicitAdjunction)
      ((StrictPseudofunctor.id implicitTwoCategory.HorizontalBicategory).mapAdjunction
        implicitAdjunction) := by
    rw [ImplicitTwoFunctor.id_toStrictPseudofunctor]
  exact h1.trans (h2.trans (heq_of_eq (StrictPseudofunctor.id_mapAdjunction implicitAdjunction)))

/-- Postcomposing an implicit extension with an implicit 2-functor extends the transported
singleton-path adjunction. -/
@[simp]
theorem implicitExtension_comp {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂}
    {D₂ : ImplicitTwoCategory.{s₂} O₂ H₂} (K : ImplicitTwoFunctor D D₂) :
    (implicitExtension D F G A).comp K =
      implicitExtension D₂ (K.generator F) (K.generator G)
        (K.mapSingletonAdjunction ⟨a, b, F, G, A⟩).adj := by
  refine implicitExtension_unique D₂ _ _ _ ((implicitExtension D F G A).comp K) rfl rfl ?_ ?_ ?_
  · exact heq_of_eq (HorizontalGlobular.ext
      (((implicitExtension D F G A).comp K).map_singleton .f))
  · exact heq_of_eq (HorizontalGlobular.ext
      (((implicitExtension D F G A).comp K).map_singleton .g))
  · have hcomp :
        (GlobularDouble.inclusion WalkingAdjunction).comp
          ((implicitExtension D F G A).comp K).toStrictPseudofunctor =
          A.walkingExtension.comp K.toStrictPseudofunctor := by
      rw [ImplicitTwoFunctor.comp_toStrictPseudofunctor,
        ← inclusion_comp_implicitExtension D F G A]
      -- `StrictPseudofunctor.comp` is definitionally associative on underlying prelax functors.
      exact StrictPseudofunctor.ext rfl
    rw [hcomp, StrictPseudofunctor.comp_mapAdjunction]
    exact (K.toStrictPseudofunctor.mapAdjunction_congr_heq
      A.walkingExtension_map_f A.walkingExtension_map_g
      A.walkingExtension_mapAdjunction_heq).trans
      (ImplicitTwoFunctor.mapSingletonAdjunction_adj_heq K ⟨a, b, F, G, A⟩).symm

/-- Generator-preserving strict 2-functors out of the walking adjunction into an implicit
2-category `D` correspond bijectively to horizontal singleton-path adjunctions in `D`. Its body is
exposed so object and generator projections compute in dependent adjunction types. -/
@[expose]
def implicitAdjunctionEquiv (D : ImplicitTwoCategory.{s} O H) :
    StrictDoubleCategory.HorizontalSingletonAdjunction D ≃
      ImplicitTwoFunctor implicitTwoCategory D where
  toFun A := implicitExtension D A.left A.right A.adj
  invFun K := K.mapSingletonAdjunction implicitSingletonAdjunction
  left_inv A := implicitExtension_mapSingletonAdjunction D A.left A.right A.adj
  right_inv K := implicitExtension_restrict D K

@[simp]
theorem implicitAdjunctionEquiv_apply
    (A : StrictDoubleCategory.HorizontalSingletonAdjunction D) :
    implicitAdjunctionEquiv D A = implicitExtension D A.left A.right A.adj := (rfl)

@[simp]
theorem implicitAdjunctionEquiv_symm_apply (K : ImplicitTwoFunctor implicitTwoCategory D) :
    (implicitAdjunctionEquiv D).symm K =
      K.mapSingletonAdjunction implicitSingletonAdjunction := (rfl)

/-- Under `implicitAdjunctionEquiv`, the generating singleton-path adjunction corresponds to
the identity implicit 2-functor. -/
theorem implicitAdjunctionEquiv_id :
    implicitAdjunctionEquiv implicitTwoCategory implicitSingletonAdjunction =
      ImplicitTwoFunctor.id implicitTwoCategory :=
  implicitExtension_id

/-- Postcomposition with an implicit 2-functor commutes with `implicitAdjunctionEquiv`. -/
theorem implicitAdjunctionEquiv_comp {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂}
    {D₂ : ImplicitTwoCategory.{s₂} O₂ H₂}
    (A : StrictDoubleCategory.HorizontalSingletonAdjunction D)
    (K : ImplicitTwoFunctor D D₂) :
    (implicitAdjunctionEquiv D A).comp K =
      implicitAdjunctionEquiv D₂ (K.mapSingletonAdjunction A) :=
  implicitExtension_comp D A.left A.right A.adj K

/-- Postcomposition with an implicit 2-functor commutes with the inverse of
`implicitAdjunctionEquiv`. -/
theorem implicitAdjunctionEquiv_symm_comp {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂}
    {D₂ : ImplicitTwoCategory.{s₂} O₂ H₂}
    (K₁ : ImplicitTwoFunctor implicitTwoCategory D) (K₂ : ImplicitTwoFunctor D D₂) :
    (implicitAdjunctionEquiv D₂).symm (K₁.comp K₂) =
      K₂.mapSingletonAdjunction ((implicitAdjunctionEquiv D).symm K₁) := by
  simp

/-- Two generator-preserving strict 2-functors from `implicitTwoCategory` are equal if they
agree on the two objects, the two generating arrows, and the generating unit and counit. -/
theorem implicitTwoFunctor_ext_unit_counit
    {K₁ K₂ : ImplicitTwoFunctor implicitTwoCategory D}
    (hplus : K₁.obj ⟨plus⟩ = K₂.obj ⟨plus⟩) (hminus : K₁.obj ⟨minus⟩ = K₂.obj ⟨minus⟩)
    (hf : HEq (K₁.generator .f) (K₂.generator .f))
    (hg : HEq (K₁.generator .g) (K₂.generator .g))
    (hunit : HEq (K₁.map₂ implicitAdjunction.unit) (K₂.map₂ implicitAdjunction.unit))
    (hcounit : HEq (K₁.map₂ implicitAdjunction.counit) (K₂.map₂ implicitAdjunction.counit)) :
    K₁ = K₂ := by
  apply (implicitAdjunctionEquiv D).symm.injective
  refine StrictDoubleCategory.HorizontalSingletonAdjunction.ext_unit_counit
    (congrArg StrictDoubleCategory.HorizontalBicategory.obj hplus)
    (congrArg StrictDoubleCategory.HorizontalBicategory.obj hminus) hf hg ?_ ?_
  · have hu1 := ImplicitTwoFunctor.mapSingletonAdjunction_adj_unit K₁ implicitSingletonAdjunction
    have hu2 := ImplicitTwoFunctor.mapSingletonAdjunction_adj_unit K₂ implicitSingletonAdjunction
    exact (heq_of_eq hu1).trans ((comp_eqToHom_heq _ _).trans
      ((K₁.toStrictPseudofunctor.mapAdjunction_unit_heq implicitAdjunction).trans
        (hunit.trans
          ((K₂.toStrictPseudofunctor.mapAdjunction_unit_heq implicitAdjunction).symm.trans
            ((comp_eqToHom_heq _ _).symm.trans (heq_of_eq hu2.symm))))))
  · have hc1 := ImplicitTwoFunctor.mapSingletonAdjunction_adj_counit K₁ implicitSingletonAdjunction
    have hc2 := ImplicitTwoFunctor.mapSingletonAdjunction_adj_counit K₂ implicitSingletonAdjunction
    exact (heq_of_eq hc1).trans ((eqToHom_comp_heq _ _).trans
      ((K₁.toStrictPseudofunctor.mapAdjunction_counit_heq implicitAdjunction).trans
        (hcounit.trans
          ((K₂.toStrictPseudofunctor.mapAdjunction_counit_heq implicitAdjunction).symm.trans
            ((eqToHom_comp_heq _ _).symm.trans (heq_of_eq hc2.symm))))))

end TauCeti.WalkingAdjunction
