/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.SheafHom

/-!
# Common refinements and joint faithfulness for covering families

Given two families of objects `X₁` and `X₂` that cover the terminal object of a site, this file
constructs a third covering family each of whose members maps to a member of `X₁` and to a member
of `X₂`. It also shows that for any family `Y` covering the terminal object of `(C, J)`, the
restriction functors `J.overPullback A (Y i) : Sheaf J A ⥤ Sheaf (J.over (Y i)) A` are jointly
faithful (and therefore jointly reflect epimorphisms) for any coefficient category `A`. Finally,
a cocone of sheaves is a colimit cocone as soon as its restrictions to the slice sites over all
objects mapping to a member of `Y` are colimit cocones, because the local descending morphisms
glue as sections of `sheafHom`.

## Main declarations

* `CategoryTheory.GrothendieckTopology.CoversTop.CommonRefinement`: a covering family together
  with arrows from each of its members to a member of each of two given families.
* `CategoryTheory.GrothendieckTopology.CoversTop.commonRefinement`: a common refinement of two
  families covering the terminal object.
* `CategoryTheory.GrothendieckTopology.CoversTop.jointlyFaithful_overPullback` and
  `CategoryTheory.GrothendieckTopology.CoversTop.jointlyReflectEpimorphisms_overPullback`:
  restrictions to slice sites over a covering family are jointly faithful and jointly reflect
  epimorphisms.
* `CategoryTheory.GrothendieckTopology.CoversTop.isColimitOfOverPullback`: being a colimit cocone
  of sheaves is local over a covering family.
* `CategoryTheory.GrothendieckTopology.CoversTop.of_isCocontinuous`: local nonemptiness of a
  presheaf of types is preserved by precomposition with a cocontinuous functor.
* `CategoryTheory.GrothendieckTopology.CoversTop.of_coverPreserving`: a cover-preserving functor
  whose image contains a terminal object preserves covering families.
* `CategoryTheory.GrothendieckTopology.CoversTop.ext_of_sheaf`: two sections of a sheaf of types
  over any object are equal once they agree on all objects mapping to a member of the family.
* `CategoryTheory.GrothendieckTopology.coversTop_iff_isLocallySurjective`: a presheaf of sets is
  locally nonempty exactly when its morphism to the constant presheaf with value a point is locally
  surjective.
-/

public section

open CategoryTheory Limits

universe w u v

namespace CategoryTheory.GrothendieckTopology

/-- The objects over which a presheaf of sets `F` has a section cover the site if and only if the
morphism from `F` to the constant presheaf with value a point is locally surjective. -/
theorem coversTop_iff_isLocallySurjective {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) {F : Cᵒᵖ ⥤ Type w} (φ : F ⟶ (Functor.const _).obj PUnit) :
    (J.CoversTop fun U : {U : C // Nonempty (F.obj (Opposite.op U))} ↦ U.val) ↔
      Presheaf.IsLocallySurjective J φ := by
  have h (U : C) (s : PUnit) : Presheaf.imageSieve φ (U := U) s =
      Sieve.ofObjects (fun V : {V : C // Nonempty (F.obj (Opposite.op V))} ↦ V.val) U := by
    ext V f
    exact ⟨fun ⟨t, _⟩ ↦ ⟨⟨V, ⟨t⟩⟩, ⟨𝟙 V⟩⟩, fun ⟨⟨_, ⟨t⟩⟩, ⟨g⟩⟩ ↦ ⟨F.map g.op t, rfl⟩⟩
  exact ⟨fun hF ↦ ⟨fun {U} s ↦ h U s ▸ hF U⟩,
    fun _ U ↦ h U PUnit.unit ▸ Presheaf.imageSieve_mem J φ (U := Opposite.op U) PUnit.unit⟩

namespace CoversTop

variable {C : Type u} [Category.{v} C]

/-- A common refinement of two covering families.

Each object in the refined family admits arrows to one member of each original family. -/
structure CommonRefinement (J : GrothendieckTopology C) {I₁ I₂ : Type*}
    (X₁ : I₁ → C) (X₂ : I₂ → C) where
  /-- The indexing type of the common refinement. -/
  I : Type w
  /-- The objects in the common refinement. -/
  X : I → C
  /-- The member of the first covering family above each refined object. -/
  leftIndex : I → I₁
  /-- The arrow from each refined object to its member of the first covering family. -/
  left : ∀ i, X i ⟶ X₁ (leftIndex i)
  /-- The member of the second covering family above each refined object. -/
  rightIndex : I → I₂
  /-- The arrow from each refined object to its member of the second covering family. -/
  right : ∀ i, X i ⟶ X₂ (rightIndex i)
  /-- The refined family covers the top. -/
  coversTop : J.CoversTop X

/-- A common refinement of two families covering the terminal object.

The refined family consists of all objects admitting an arrow to a member of each original
family, so it is indexed by a type in the universe of the objects of `C`. -/
noncomputable def commonRefinement {I₁ I₂ : Type*} {X₁ : I₁ → C} {X₂ : I₂ → C}
    {J : GrothendieckTopology C} (h₁ : J.CoversTop X₁) (h₂ : J.CoversTop X₂) :
    CommonRefinement.{u} J X₁ X₂ where
  I := {W : C // (∃ i, Nonempty (W ⟶ X₁ i)) ∧ ∃ j, Nonempty (W ⟶ X₂ j)}
  X := Subtype.val
  leftIndex w := w.property.1.choose
  left w := w.property.1.choose_spec.some
  rightIndex w := w.property.2.choose
  right w := w.property.2.choose_spec.some
  coversTop A := J.superset_covering (fun Z _ hZ ↦ ⟨⟨Z, hZ⟩, ⟨𝟙 Z⟩⟩)
    (J.intersection_covering (h₁ A) (h₂ A))

/-- If `Y : I → C` covers the terminal object for `J`, then the restriction functors
`J.overPullback A (Y i) : Sheaf J A ⥤ Sheaf (J.over (Y i)) A` are jointly faithful for any
coefficient category `A`. -/
theorem jointlyFaithful_overPullback {I : Type*} {Y : I → C} {J : GrothendieckTopology C}
    (hY : J.CoversTop Y) (A : Type*) [Category* A] :
    JointlyFaithful (fun i ↦ J.overPullback A (Y i)) where
  map_injective {F G φ ψ} h := by
    ext ⟨W⟩
    refine G.property.hom_ext (hY.cover W) _ _ ?_
    rintro ⟨Z, a, ⟨i, ⟨b⟩⟩⟩
    have hi : φ.hom.app (Opposite.op Z) = ψ.hom.app (Opposite.op Z) :=
      congr(($(h i)).hom.app (Opposite.op (Over.mk b)))
    rw [← φ.hom.naturality, ← ψ.hom.naturality, hi]

/-- If `Y : I → C` covers the terminal object for `J`, then the restriction functors
`J.overPullback A (Y i) : Sheaf J A ⥤ Sheaf (J.over (Y i)) A` jointly reflect epimorphisms for any
coefficient category `A`. -/
theorem jointlyReflectEpimorphisms_overPullback {I : Type*} {Y : I → C}
    {J : GrothendieckTopology C} (hY : J.CoversTop Y) (A : Type*) [Category* A] :
    JointlyReflectEpimorphisms (fun i ↦ J.overPullback A (Y i)) :=
  (hY.jointlyFaithful_overPullback A).jointlyReflectEpimorphisms

/-- If `Y : I → C` covers the terminal object for `J`, a cocone `c` of sheaves is a colimit cocone
as soon as its restriction to `J.over X` is one for every object `X` mapping to a member of `Y`.
The colimit need not be known to exist: the morphisms out of the restricted cocone points glue as
sections of `sheafHom`. -/
noncomputable def isColimitOfOverPullback {I : Type*} {Y : I → C} {J : GrothendieckTopology C}
    (hY : J.CoversTop Y) {A : Type*} [Category* A] {K : Type*} [Category* K] {G : K ⥤ Sheaf J A}
    (c : Cocone G)
    (hc : ∀ (X : C) (i : I), (X ⟶ Y i) → IsColimit ((J.overPullback A X).mapCocone c)) :
    IsColimit c :=
  IsColimit.ofExistsUnique fun s ↦ by
    let x : Presheaf.FamilyOfElementsOnObjects (sheafHom c.pt s.pt).obj Y :=
      fun i ↦ (hc (Y i) i (𝟙 _)).desc ((J.overPullback A (Y i)).mapCocone s)
    have hx₁ (i : I) (j : K) :
        (J.overPullback A (Y i)).map (c.ι.app j) ≫ x i = (J.overPullback A (Y i)).map (s.ι.app j) :=
      (hc (Y i) i (𝟙 _)).fac _ j
    have hx : x.IsCompatible := by
      -- Both restrictions to `Z` are descending morphisms of the colimit cocone over `Z`.
      intro Z i k a b
      refine (hc Z i a).hom_ext fun j ↦ ?_
      -- By definition of `sheafHom'`, restriction in `sheafHom c.pt s.pt` along `a` is the action
      -- of `J.overMapPullback A a` on morphisms, and the cocone maps of
      -- `(J.overPullback A Z).mapCocone c` are the restrictions of those of `c`.
      change (J.overMapPullback A a).map ((J.overPullback A (Y i)).map (c.ι.app j) ≫ x i) =
        (J.overMapPullback A b).map ((J.overPullback A (Y k)).map (c.ι.app j) ≫ x k)
      rw [hx₁, hx₁]
      -- `Over.map a ⋙ Over.forget (Y i)` is definitionally `Over.forget Z`, so both sides are
      -- `(J.overPullback A Z).map (s.ι.app j)`.
      rfl
    have hfac (d : c.pt ⟶ s.pt) (hd : ∀ i, (J.overPullback A (Y i)).map d = x i) (j : K) :
        c.ι.app j ≫ d = s.ι.app j :=
      (hY.jointlyFaithful_overPullback A).map_injective fun i ↦ by
        rw [Functor.map_comp, hd, hx₁]
    obtain ⟨σ, hσ, -⟩ := hx.existsUnique_section hY (sheafHom c.pt s.pt).property
    have hσ' (i : I) : (J.overPullback A (Y i)).map (sheafHomSectionsEquiv _ _ σ) = x i := by
      rw [← hσ i, ← sheafHomSectionsEquiv_symm_apply_coe_apply, Equiv.symm_apply_apply]
    refine ⟨sheafHomSectionsEquiv _ _ σ, hfac _ hσ', fun d hd ↦ ?_⟩
    refine (hY.jointlyFaithful_overPullback A).map_injective fun i ↦ ?_
    rw [hσ']
    exact (hc (Y i) i (𝟙 _)).uniq ((J.overPullback A (Y i)).mapCocone s) _ fun j ↦ by
      simp [← Functor.map_comp, hd j]

/-- If the objects over which a presheaf of types `F` on `C` has a section cover the terminal
object for `J`, then for a cocontinuous functor `u : D ⥤ C` the objects `Z` such that `F` has a
section over `u Z` cover the terminal object for `K`. This restricts locally nonempty sheaves,
such as torsors, along `u`. -/
theorem of_isCocontinuous {D : Type*} [Category* D] {J : GrothendieckTopology C}
    {K : GrothendieckTopology D} (u : D ⥤ C) [u.IsCocontinuous K J] (F : Cᵒᵖ ⥤ Type*)
    (h : J.CoversTop fun X : {X : C // Nonempty (F.obj (Opposite.op X))} ↦ X.val) :
    K.CoversTop fun Z : {Z : D // Nonempty (F.obj (Opposite.op (u.obj Z)))} ↦ Z.val := by
  intro Z
  refine K.superset_covering ?_ (u.cover_lift K J (h (u.obj Z)))
  rintro Z' - ⟨⟨_, ⟨x⟩⟩, ⟨b⟩⟩
  exact ⟨⟨Z', ⟨F.map b.op x⟩⟩, ⟨𝟙 Z'⟩⟩

/-- A cover-preserving functor with a terminal object in its image preserves covering families. -/
theorem of_coverPreserving {D : Type*} [Category* D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {ι : Type*} {U : ι → C}
    (hU : J.CoversTop U) {p : C ⥤ D} (hp : CoverPreserving J K p)
    {T : C} (hpT : IsTerminal (p.obj T)) : K.CoversTop (p.obj ∘ U) :=
  (K.coversTop_iff_of_isTerminal _ hpT _).2 <|
    K.superset_covering (Sieve.functorPushforward_ofObjects_le p U T) (hp.cover_preserve (hU T))

/-- If `Y : I → C` covers the terminal object for `J`, two sections of a sheaf of types `F` over
any object `U` are equal as soon as their restrictions along every `g : V ⟶ U` with `V` mapping to
some `Y i` agree. This is the version over an arbitrary object of Mathlib's `CoversTop.sections_ext`
for global sections. -/
theorem ext_of_sheaf {I : Type*} {Y : I → C} {J : GrothendieckTopology C} (hY : J.CoversTop Y)
    (F : Sheaf J (Type*)) {U : C} {x y : F.obj.obj (Opposite.op U)}
    (h : ∀ ⦃V : C⦄ (g : V ⟶ U) (i : I) (_ : V ⟶ Y i),
      F.obj.map g.op x = F.obj.map g.op y) : x = y :=
  (((isSheaf_iff_isSheaf_of_type J _).1 F.property).isSeparated _ (hY U)).ext
    fun _ g ⟨i, ⟨b⟩⟩ ↦ h g i b

end CoversTop

end CategoryTheory.GrothendieckTopology
