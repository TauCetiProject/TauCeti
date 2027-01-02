/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Units of the endomorphism monoid of a functor

A unit `z` of the monoid `End F` of natural endomorphisms of a functor `F : C ⥤ D` acts on every
object `X` by an isomorphism: its component `z.val.asHom.app X` has inverse
`z⁻¹.val.asHom.app X`. For `F = 𝟭 C` these are the units of the centre `CatCenter C`.
Evaluation at `X` is a group homomorphism `(End F)ˣ →* Aut (F.obj X)`
(`CategoryTheory.NatTrans.unitsEndEval`).

The action `Functor.mapAut` of a composite functor on automorphisms is the composite of the
actions (`CategoryTheory.Functor.comp_mapAut`), and it is injective for a faithful functor
(`CategoryTheory.Functor.mapAut_injective`). Its range consists of the automorphisms whose morphism
is the image of an automorphism (`CategoryTheory.Functor.mem_range_mapAut_iff`), and
`CategoryTheory.Functor.mem_comap_range_mapAut_iff` describes the automorphisms which are in this
range after a second functor and conjugation by an isomorphism.

An automorphism `σ` of a functor `F` gives an automorphism of every composite `P ⋙ F`, whose
components are those of `σ` at the objects `P.obj X`
(`CategoryTheory.Functor.mapAut_whiskeringLeft_asIso_hom_app`). Conjugation by an isomorphism
`ε : P ⋙ F ≅ Q ⋙ G` carries the automorphism given by `σ` to the one given by an automorphism `τ`
of `G` exactly when the components of `ε` intertwine `σ` and `τ`
(`CategoryTheory.Iso.conjAut_mapAut_whiskeringLeft_eq_iff`).

The monoid homomorphism `Functor.mapEnd X` is the
functor's action on `X ⟶ X` read through `End.homEquiv`
(`CategoryTheory.Functor.coe_mapEnd_eq_comp`), so it is injective, surjective or bijective exactly
when the functor is so on `X ⟶ X`
(`CategoryTheory.Functor.mapEnd_injective_iff`, `CategoryTheory.Functor.mapEnd_surjective_iff`,
`CategoryTheory.Functor.mapEnd_bijective_iff`). If it is surjective, then the functor is surjective
on `X ⟶ Y` for every object `Y` isomorphic to `X`
(`CategoryTheory.Functor.map_surjective_of_mapEnd_surjective`).

An object with more than one endomorphism is nonzero (`TauCeti.not_isZero_of_nontrivial_end`), and
conversely a nonzero object in a category with zero morphisms has more than one endomorphism
(`TauCeti.nontrivial_end_of_not_isZero`). A zero object has a single endomorphism
(`CategoryTheory.Limits.IsZero.subsingleton_end`).

An action of `G × G × G` on an object `Y` contracts along two maps `X ⟶ Y ⟶ X` that absorb the
diagonal pairs: the triple `(a, b, c)` acts on `X` as `a * b⁻¹ * c`
(`TauCeti.comp_asHom_comp_eq_asHom_mul_inv_mul_of_diagonal`).
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.NatTrans

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D}

/-- The component of `z⁻¹` at `X` is a left inverse of that of `z`. -/
@[reassoc (attr := simp)]
lemma inv_app_comp_app (z : (End F)ˣ) (X : C) :
    z⁻¹.val.asHom.app X ≫ z.val.asHom.app X = 𝟙 (F.obj X) := by
  rw [← NatTrans.comp_app, ← End.mul_asHom, z.mul_inv, End.one_asHom, NatTrans.id_app]

/-- The component of `z⁻¹` at `X` is a right inverse of that of `z`. -/
@[reassoc (attr := simp)]
lemma app_comp_inv_app (z : (End F)ˣ) (X : C) :
    z.val.asHom.app X ≫ z⁻¹.val.asHom.app X = 𝟙 (F.obj X) := by
  rw [← NatTrans.comp_app, ← End.mul_asHom, z.inv_mul, End.one_asHom, NatTrans.id_app]

/-- The component of a unit of `End F` at every object is an isomorphism. -/
instance isIso_app (z : (End F)ˣ) (X : C) : IsIso (z.val.asHom.app X) :=
  ⟨⟨_, app_comp_inv_app z X, inv_app_comp_app z X⟩⟩

/-- The component of the inverse of a unit of `End F` is the inverse of its component. -/
lemma inv_val_app (z : (End F)ˣ) (X : C) : z⁻¹.val.asHom.app X = inv (z.val.asHom.app X) :=
  (IsIso.inv_eq_of_hom_inv_id (app_comp_inv_app z X)).symm

variable (F) in
/-- **Evaluation of a unit of `End F` at `X`**, as a group homomorphism `(End F)ˣ →* Aut (F.obj X)`:
Mathlib's `Aut.unitsEndEquivAut` at `F`, followed by the component at `X` of a natural
automorphism. -/
def unitsEndEval (X : C) : (End F)ˣ →* Aut (F.obj X) :=
  (((evaluation C D).obj X).mapAut F).comp (Aut.unitsEndEquivAut F).toMonoidHom

/-- The automorphism of `F.obj X` given by a unit `z` of `End F` is the component of `z`. -/
@[simp]
lemma unitsEndEval_asIso_hom (X : C) (z : (End F)ˣ) :
    (unitsEndEval F X z).asIso.hom = z.val.asHom.app X :=
  (rfl)

/-- The inverse of the automorphism given by `z` is the component of `z⁻¹`. -/
@[simp]
lemma unitsEndEval_asIso_inv (X : C) (z : (End F)ˣ) :
    (unitsEndEval F X z).asIso.inv = z⁻¹.val.asHom.app X :=
  (rfl)

end CategoryTheory.NatTrans

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {E : Type*} [Category* E]

/-- The action of a composite functor on automorphisms is the composite of the actions. -/
theorem comp_mapAut (G : C ⥤ D) (H : D ⥤ E) (y : C) (b : Aut y) :
    (G ⋙ H).mapAut y b = H.mapAut (G.obj y) (G.mapAut y b) :=
  Aut.ext (Iso.ext (by simp))

/-- A faithful functor is injective on the automorphisms of an object. -/
theorem mapAut_injective (F : C ⥤ D) [F.Faithful] (X : C) : Function.Injective (F.mapAut X) :=
  fun _ _ h ↦ Aut.ext (F.mapIso_injective congr(($h).asIso))

/-- An automorphism `g` of `F X` is in the range of `F.mapAut X` exactly when its morphism is the
image under `F` of an automorphism of `X`. -/
theorem mem_range_mapAut_iff (F : C ⥤ D) {X : C} {g : Aut (F.obj X)} :
    g ∈ (F.mapAut X).range ↔ ∃ f : Aut X, F.map f.asIso.hom = g.asIso.hom := by
  simp only [MonoidHom.mem_range, Aut.ext_iff, Iso.ext_iff, mapAut_apply_asIso, mapIso_hom]

/-- For functors `F` and `G` with the same target and an isomorphism `e : G Y ≅ F X`, an
automorphism `g` of `Y` has its transport to `F X` in the range of `F.mapAut X` exactly when
`e⁻¹ ≫ G g ≫ e` is the image under `F` of an automorphism of `X`. -/
theorem mem_comap_range_mapAut_iff (F : C ⥤ D) {G : E ⥤ D} {X : C} {Y : E}
    (e : G.obj Y ≅ F.obj X) {g : Aut Y} :
    g ∈ (F.mapAut X).range.comap
      ((e.conjAut : Aut (G.obj Y) →* Aut (F.obj X)).comp (G.mapAut Y)) ↔
      ∃ f : Aut X, F.map f.asIso.hom = e.inv ≫ G.map g.asIso.hom ≫ e.hom := by
  simp only [Subgroup.mem_comap, mem_range_mapAut_iff, MonoidHom.comp_apply,
    MonoidHom.coe_ofClass, mapAut_apply_asIso, Iso.conjAut_apply, Iso.trans_hom, Iso.symm_hom,
    mapIso_hom]

/-- The components of the automorphism of `P ⋙ F` obtained from an automorphism `σ` of `F` by
precomposition with `P` are those of `σ` at the objects `P.obj X`. Not `@[simp]`: its
left-hand side is not in simp normal form, and simp does not rewrite through `mapAut`. -/
lemma mapAut_whiskeringLeft_asIso_hom_app (P : C ⥤ D) (F : D ⥤ E) (σ : Aut F) (X : C) :
    (((whiskeringLeft C D E).obj P).mapAut F σ).asIso.hom.app X = σ.asIso.hom.app (P.obj X) := by
  rw [mapAut_apply_asIso]
  simp

/-- Let `σ` and `τ` be automorphisms of functors `F` and `G`. Conjugation by an isomorphism
`ε : P ⋙ F ≅ Q ⋙ G` carries the automorphism of `P ⋙ F` given by `σ` to the automorphism of
`Q ⋙ G` given by `τ` exactly when the components of `ε` intertwine `σ` and `τ`. For `F = G` and
`σ = τ`, this says that the components of `ε` commute with `σ`. -/
theorem _root_.CategoryTheory.Iso.conjAut_mapAut_whiskeringLeft_eq_iff {D' : Type*}
    [Category* D'] {P : C ⥤ D} {Q : C ⥤ D'} {F : D ⥤ E} {G : D' ⥤ E} (ε : P ⋙ F ≅ Q ⋙ G)
    (σ : Aut F) (τ : Aut G) :
    ε.conjAut (((whiskeringLeft C D E).obj P).mapAut F σ) =
        ((whiskeringLeft C D' E).obj Q).mapAut G τ ↔
      ∀ X, σ.asIso.hom.app (P.obj X) ≫ ε.hom.app X =
        ε.hom.app X ≫ τ.asIso.hom.app (Q.obj X) := by
  rw [Aut.ext_iff, Iso.ext_iff, NatTrans.ext_iff, funext_iff]
  refine forall_congr' fun X ↦ ?_
  rw [Iso.conjAut_apply, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    NatTrans.comp_app, mapAut_whiskeringLeft_asIso_hom_app, mapAut_whiskeringLeft_asIso_hom_app]
  simpa only [Iso.app_inv, Iso.app_hom] using (ε.app X).inv_comp_eq

/-- The induced monoid homomorphism on `End X` is the functor's action on `X ⟶ X`, read through
the bijection `End.homEquiv` on both sides. -/
theorem coe_mapEnd_eq_comp (F : C ⥤ D) (X : C) :
    ⇑(F.mapEnd X) = End.homEquiv.symm ∘ (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X)) ∘
      End.homEquiv :=
  rfl

/-- The induced monoid homomorphism on `End X` is injective exactly when the functor is injective
on the endomorphisms of `X`, as it is for a faithful functor. -/
@[simp]
theorem mapEnd_injective_iff (F : C ⥤ D) (X : C) :
    Function.Injective (F.mapEnd X) ↔
      Function.Injective (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X)) := by
  rw [coe_mapEnd_eq_comp]
  exact (End.homEquiv.symm.comp_injective _).trans (End.homEquiv.injective_comp F.map)

/-- The induced monoid homomorphism on `End X` is surjective exactly when the functor is
surjective on the endomorphisms of `X`, as it is for a full functor. -/
@[simp]
theorem mapEnd_surjective_iff (F : C ⥤ D) (X : C) :
    Function.Surjective (F.mapEnd X) ↔
      Function.Surjective (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X)) := by
  rw [coe_mapEnd_eq_comp]
  exact (End.homEquiv.symm.comp_surjective _).trans (End.homEquiv.surjective_comp F.map)

/-- If a functor is surjective on the endomorphisms of `X`, then it is surjective on the morphisms
from `X` to every object isomorphic to `X`. -/
theorem map_surjective_of_mapEnd_surjective (F : C ⥤ D) {X Y : C} (e : X ≅ Y)
    (h : Function.Surjective (F.mapEnd X)) :
    Function.Surjective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := fun p ↦ by
  obtain ⟨f, hf⟩ := (F.mapEnd_surjective_iff X).1 h (p ≫ F.map e.inv)
  exact ⟨f ≫ e.hom, by simp [hf]⟩

/-- The induced monoid homomorphism on `End X` is bijective exactly when the functor is bijective
on the endomorphisms of `X`. -/
@[simp]
theorem mapEnd_bijective_iff (F : C ⥤ D) (X : C) :
    Function.Bijective (F.mapEnd X) ↔
      Function.Bijective (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X)) :=
  and_congr (F.mapEnd_injective_iff X) (F.mapEnd_surjective_iff X)

/-- The fully faithful automorphism equivalence acts by the functor on automorphisms. -/
@[simp]
theorem FullyFaithful.autMulEquivOfFullyFaithful_apply {G : C ⥤ D} (hG : G.FullyFaithful)
    (x : C) (a : Aut x) : hG.autMulEquivOfFullyFaithful x a = G.mapAut x a :=
  (rfl)

end CategoryTheory.Functor

/-- A zero object has only one endomorphism. -/
theorem CategoryTheory.Limits.IsZero.subsingleton_end {C : Type*} [Category* C] {X : C}
    (hX : IsZero X) : Subsingleton (End X) :=
  ⟨fun f g ↦ End.ext (hX.eq_of_src f.asHom g.asHom)⟩

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

/-- An object with more than one endomorphism is nonzero. -/
theorem not_isZero_of_nontrivial_end {C : Type*} [Category* C] {X : C} [Nontrivial (End X)] :
    ¬ IsZero X :=
  fun hX ↦ not_subsingleton (End X) hX.subsingleton_end

/-- In a category with zero morphisms, a nonzero object has more than one endomorphism. -/
theorem nontrivial_end_of_not_isZero {C : Type*} [Category* C] [HasZeroMorphisms C] {X : C}
    (hX : ¬ IsZero X) : Nontrivial (End X) :=
  have : Nontrivial (X ⟶ X) := nontrivial_of_ne (𝟙 X) 0 (mt (IsZero.iff_id_eq_zero X).mpr hX)
  End.homEquiv.nontrivial

/-- **Contraction of three legs.** Let `σ` be an action of `G × G × G` on `Y` and `ρ` an action of
`G` on `X`. Let `i : X ⟶ Y` satisfy `i ≫ σ (b, b, c) = ρ c ≫ i`, so the diagonal pair `(b, b)` acts
trivially on `i`. Let `p : Y ⟶ X` satisfy `σ (a, 1, 1) ≫ p = p ≫ ρ a`. If `i ≫ p` is the identity,
then `(a, b, c)` contracts to `a * b⁻¹ * c`. For example, `i` inserts a coevaluation and `p`
contracts with an evaluation. -/
theorem comp_asHom_comp_eq_asHom_mul_inv_mul_of_diagonal {C : Type*} [Category* C]
    {G : Type*} [Group G] {X Y : C} {ρ : G →* End X}
    {σ : G × G × G →* End Y} {i : X ⟶ Y} {p : Y ⟶ X}
    (hi : ∀ b c, i ≫ (σ (b, b, c)).asHom = (ρ c).asHom ≫ i)
    (hp : ∀ a, (σ (a, 1, 1)).asHom ≫ p = p ≫ (ρ a).asHom) (h : i ≫ p = 𝟙 X) (a b c : G) :
    i ≫ (σ (a, b, c)).asHom ≫ p = (ρ (a * b⁻¹ * c)).asHom := by
  have hσ : (σ (a, b, c)).asHom = (σ (b, b, c)).asHom ≫ (σ (a * b⁻¹, 1, 1)).asHom := by
    rw [← End.mul_asHom, ← map_mul]
    simp
  have hρ : (ρ (a * b⁻¹ * c)).asHom = (ρ c).asHom ≫ (ρ (a * b⁻¹)).asHom := by
    rw [map_mul, End.mul_asHom]
  simp only [hσ, hρ, Category.assoc, hp, reassoc_of% (hi b c), reassoc_of% h]

end TauCeti
