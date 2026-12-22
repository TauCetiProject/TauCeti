/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Sections and morphisms of represented sheaves

For a subcanonical topology `J` on `C`, the sheaf `J.uliftYoneda.obj X` represented by `X` has the
lifted morphisms `T ⟶ X` as its sections over `T`, and its restriction to the slice over `T` has
the lifted morphisms `U.left ⟶ X` as its sections over `U`
(`CategoryTheory.GrothendieckTopology.uliftYonedaOverObjEquiv`). A morphism of represented sheaves
acts on these sections by composition with the morphism of `C` it comes from, and the global
sections of the sheaf represented by `X` are the morphisms from a terminal object to `X`.

The morphism of represented sheaves induced by a morphism whose singleton sieve is covering is
locally surjective (`CategoryTheory.Sheaf.isLocallySurjective_uliftYoneda_map_of_mem`).

Represented presheaves are separated, so morphisms into `X` that agree on a covering sieve are
equal (`CategoryTheory.GrothendieckTopology.hom_ext_of_mem`), and their restrictions to a slice
are sheaves for the induced topology
(`CategoryTheory.GrothendieckTopology.isSheaf_over_forget_op_comp_yoneda_obj`).
-/

public section

open CategoryTheory Opposite Limits

universe w v u

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} [J.Subcanonical]

/-- A morphism `F` of represented sheaves evaluates on a point `z : T ⟶ X` by composition with the
morphism `X ⟶ Y` it comes from. -/
lemma down_hom_app_up_eq_comp_preimage {X Y : C}
    (F : J.uliftYoneda.{w}.obj X ⟶ J.uliftYoneda.{w}.obj Y) {T : C} (z : T ⟶ X) :
    (F.hom.app (op T) (ULift.up z)).down = z ≫ J.fullyFaithfulUliftYoneda.preimage F := by
  conv_lhs => rw [← J.fullyFaithfulUliftYoneda.map_preimage F]
  rfl

variable (J) in
/-- The sheaf represented by `X` has a global section if and only if there is a morphism from a
terminal object `T` to `X`. -/
lemma nonempty_sections_uliftYoneda_obj_iff {T : C} (hT : IsTerminal T) {X : C} :
    (J.uliftYoneda.{w}.obj X).obj.sections.Nonempty ↔ Nonempty (T ⟶ X) := by
  refine ⟨fun ⟨s, _⟩ ↦ ⟨(s (op T)).down⟩, fun ⟨x⟩ ↦ ?_⟩
  refine ⟨fun U ↦ ULift.up (hT.from (unop U) ≫ x), fun {U U'} f ↦ ?_⟩
  exact congrArg ULift.up (by simp [← Category.assoc, hT.comp_from])

variable (J) in
/-- The sections over `U` of the restriction `(J.uliftYoneda.obj X).over T` of the sheaf
represented by `X` to the slice over `T` are the morphisms `U.left ⟶ X`. -/
def uliftYonedaOverObjEquiv (X : C) {T : C} (U : (Over T)ᵒᵖ) :
    ((J.uliftYoneda.{w}.obj X).over T).obj.obj U ≃ (U.unop.left ⟶ X) :=
  Equiv.ulift

/-- A section of the sheaf represented by `X` on the slice is a lifted morphism into `X`. -/
lemma uliftYonedaOverObjEquiv_apply (X : C) {T : C} (U : (Over T)ᵒᵖ)
    (x : ((J.uliftYoneda.{w}.obj X).over T).obj.obj U) :
    J.uliftYonedaOverObjEquiv X U x = ULift.down x :=
  (rfl)

/-- Restriction of sections of the sheaf represented by `X` on the slice over `T` is
precomposition. It is a pre-simp lemma (`↓`): otherwise `simp` first rewrites the restriction
in the slice into a restriction in `C` (`Functor.sheafPushforwardContinuous_obj_obj_map`), and the
result no longer matches this lemma. -/
@[simp↓]
lemma uliftYonedaOverObjEquiv_map (X : C) {T : C} {U U' : (Over T)ᵒᵖ} (f : U ⟶ U')
    (x : ((J.uliftYoneda.{w}.obj X).over T).obj.obj U) :
    J.uliftYonedaOverObjEquiv X U' (((J.uliftYoneda.{w}.obj X).over T).obj.map f x) =
      f.unop.left ≫ J.uliftYonedaOverObjEquiv X U x :=
  (rfl)

/-- For a subcanonical topology, two morphisms `T ⟶ X` that agree on a covering sieve of `T` are
equal: the presheaf represented by `X` is separated. -/
theorem hom_ext_of_mem {T X : C} {y y' : T ⟶ X} {S : Sieve T} (hS : S ∈ J T)
    (h : ∀ ⦃Z : C⦄ (g : Z ⟶ T), S g → g ≫ y = g ≫ y') : y = y' :=
  ((Subcanonical.isSheaf_of_isRepresentable (J := J)
    (CategoryTheory.yoneda.obj X)).isSeparated S hS).ext fun _ g hg ↦ h g hg

/-- For a subcanonical topology `J`, the presheaf `V ↦ (V.left ⟶ X)` of points of `X` on the slice
over `U` is a sheaf for the induced topology `J.over U`. -/
theorem isSheaf_over_forget_op_comp_yoneda_obj (U X : C) :
    Presieve.IsSheaf (J.over U) ((Over.forget U).op ⋙ CategoryTheory.yoneda.obj X) :=
  (isSheaf_iff_isSheaf_of_type _ _).1
    ((Over.forget U).op_comp_isSheaf (J.over U) J (J.yoneda.obj X))

end CategoryTheory.GrothendieckTopology

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The map of representable sheaves induced by a morphism `q : U ⟶ M` whose singleton sieve is
`J`-covering is `J`-locally surjective: every `T`-point of `M` lifts to `U` on a covering sieve
of `T`. -/
theorem isLocallySurjective_uliftYoneda_map_of_mem [J.Subcanonical] {U M : C} {q : U ⟶ M}
    (hq : Sieve.generate (Presieve.singleton q) ∈ J M) :
    IsLocallySurjective (J.uliftYoneda.{w}.map q) where
  imageSieve_mem {T} x := by
    refine J.superset_covering ?_ (J.pullback_stable x.down hq)
    rintro T' g ⟨W, a, b, ⟨⟩, hab⟩
    -- sections of `h_M` over `T'` are `ULift`-wrapped morphisms `T' ⟶ M`
    exact ⟨ULift.up a, congrArg ULift.up hab⟩

end CategoryTheory.Sheaf
