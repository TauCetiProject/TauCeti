/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import TauCeti.CategoryTheory.CommSq
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Descent data utilities

For a descent datum `D` for a pseudofunctor `F` along a family `f : ∀ i, X i ⟶ S`, Mathlib's
morphisms `D.hom q f₁ f₂ hf₁ hf₂` carry the common composite `q : Y ⟶ S` of `f₁ ≫ f i₁` and
`f₂ ≫ f i₂` as an argument. This file records that they do not depend on `q`
(`DescentData.hom_congr`), states the cocycle condition `DescentData.hom_comp` for two morphisms
whose common composites are only propositionally equal (`DescentData.hom_comp_hom`), extracts
component isomorphisms from an isomorphism of descent data (`DescentData.isoApp`,
`DescentData.isoApp_hom_comm`, `DescentData.isoApp_isoMk`), and expresses transition maps and
compatibility squares of `toDescentData` and `pullFunctor` in terms of `Pseudofunctor.compIso`
and flexible factorizations (`DescentData.toDescentData_obj_hom`,
`DescentData.hom_toDescentData_obj_iff`, `DescentData.pullFunctor_obj_hom_eq`), and compares the
restrictions by `pullHom` of two components of a family of morphisms between canonical descent
data related by the gluing morphisms (`DescentData.pullHom_eq_comp_pullHom`). The components of a
morphism between canonical descent data agree on overlaps
(`DescentData.pullHom_hom_eq_pullHom_hom`).
It expresses the compatibility of two morphisms out of a canonical descent datum with a gluing
morphism given over `q` as an equation between their restrictions to `q`
(`DescentData.map_comp_conj_compIso_eq_iff`), a case of the two-sided
`DescentData.map_comp_conj_compIso_eq_conj_compIso_comp_map_iff`. It also states the
identity, cocycle and symmetry laws of the gluing isomorphisms `DescentData.iso`
(`DescentData.iso_self`, `DescentData.iso_trans`, `DescentData.iso_symm`); the inverse law is
Mathlib's `DescentData.iso_inv`. For descent along one morphism, the restrictions of a single
transition morphism satisfy the cocycle and unit conditions
(`DescentData.pullHom_comp_pullHom_of_eq_hom`, `DescentData.pullHom_eq_id_of_eq_hom`).
The restriction of a canonical descent datum to a refinement of the family is again canonical
(`DescentData.toDescentDataCompPullFunctorIdIso`).
When `F.toDescentData f` is fully faithful, an isomorphism of canonical descent data comes from a
unique isomorphism of the objects over `S`
(`CategoryTheory.Functor.FullyFaithful.existsUnique_iso_map_hom_eq`).

The functor from `F(S)` to descent data along `f` is faithful if and only if the pullback functors
along the `f i` are jointly faithful (`Pseudofunctor.faithful_toDescentData_iff`).

Descent data form a groupoid when each fibre over the cover is a groupoid
(`Pseudofunctor.descentData_isGroupoid`).

A morphism of Mathlib's descent data `D₁ ⟶ D₂` along `f` is a family of morphisms
`φ i : D₁.obj i ⟶ D₂.obj i` commuting with the gluing morphisms over every `Y` mapping to two of
the `X i` compatibly with the maps to `S`. When the pairs `X i₁ ×_S X i₂` have pullbacks, it is
enough to check this on the pullbacks themselves: every other `Y` maps to one of them, and the
gluing morphisms over `Y` are pulled back from those over the pullback
(`CategoryTheory.Pseudofunctor.DescentData.homMkOfIsPullback`). This is the form of the
compatibility condition used when descent data are compared with coalgebras.

The commutation of a family of morphisms `φ i : D₁.obj i ⟶ D₂.obj i` with the gluing morphisms can
be studied for one pair of maps `c : Y ⟶ X i`, `d : Y ⟶ X k` over `S` at a time. It holds for
`c = d` (`DescentData.comm_of_eq`), is symmetric (`DescentData.comm_symm`) and transitive
(`DescentData.comm_trans`), and passes to the composites of `c` and `d` with a morphism `Y' ⟶ Y`
(`DescentData.comm_of_comp`), because `LocallyDiscreteOpToCat.pullHom` preserves commutative squares
(`LocallyDiscreteOpToCat.map_comp_pullHom`). For a prestack it can be checked on a covering sieve of
`Y` (`DescentData.comm_of_mem`).

The argument for `homMkOfIsPullback` is that of Mathlib's
`CategoryTheory.Pseudofunctor.DescentData'.comm`, which proves the same compatibility for descent
data stated on chosen pullbacks.
-/

public section

open CategoryTheory Bicategory Opposite

/-- Descent data form a groupoid when each covering fibre is a groupoid. -/
instance CategoryTheory.Pseudofunctor.descentData_isGroupoid {C : Type*} [Category* C]
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat) {ι : Type*} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)
    [∀ i, IsGroupoid (F.obj (.mk (op (X i))))] : IsGroupoid (F.DescentData f) where
  all_isIso φ :=
    letI (i : ι) : IsIso (φ.hom i) := IsGroupoid.all_isIso (φ.hom i)
    (Pseudofunctor.DescentData.isoMk (fun i ↦ asIso (φ.hom i)) φ.comm).isIso_hom

/-- The functor to descent data along a family `f` is faithful if and only if the pullback functors
along the members of the family are jointly faithful. -/
lemma CategoryTheory.Pseudofunctor.faithful_toDescentData_iff {C : Type*} [Category* C]
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat) {ι : Type*} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S) :
    (F.toDescentData f).Faithful ↔ JointlyFaithful fun i ↦ (F.map (f i).op.toLoc).toFunctor where
  mp _ := ⟨fun h ↦ (F.toDescentData f).map_injective <| DescentData.hom_ext fun i ↦ by
    rw [toDescentData_map_hom, toDescentData_map_hom, h]⟩
  mpr hF := ⟨fun {_ _ φ ψ} h ↦ hF.map_injective fun i ↦ by
    rw [← toDescentData_map_hom, ← toDescentData_map_hom, h]⟩

namespace CategoryTheory.Pseudofunctor.DescentData

variable {C : Type*} [Category* C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} {ι : Type*}
  {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S} (D : F.DescentData f)

/-- Extract the component isomorphism `D₁.obj i ≅ D₂.obj i` from an isomorphism of descent data
`e : D₁ ≅ D₂`. -/
def isoApp {D₁ D₂ : F.DescentData f} (e : D₁ ≅ D₂) (i : ι) :
    D₁.obj i ≅ D₂.obj i where
  hom := e.hom.hom i
  inv := e.inv.hom i
  hom_inv_id := by
    simpa only [DescentData.comp_hom, DescentData.id_hom] using
      congrArg (fun φ : D₁ ⟶ D₁ ↦ φ.hom i) e.hom_inv_id
  inv_hom_id := by
    simpa only [DescentData.comp_hom, DescentData.id_hom] using
      congrArg (fun φ : D₂ ⟶ D₂ ↦ φ.hom i) e.inv_hom_id

/-- The forward morphism of `DescentData.isoApp e i` is the `i`-th component of `e.hom`. -/
@[simp]
lemma isoApp_hom {D₁ D₂ : F.DescentData f} (e : D₁ ≅ D₂) (i : ι) :
    (isoApp e i).hom = e.hom.hom i :=
  (rfl)

/-- The inverse morphism of `DescentData.isoApp e i` is the `i`-th component of `e.inv`. -/
@[simp]
lemma isoApp_inv {D₁ D₂ : F.DescentData f} (e : D₁ ≅ D₂) (i : ι) :
    (isoApp e i).inv = e.inv.hom i :=
  (rfl)

/-- Extracting the `i`-th component isomorphism from `Iso.refl D` gives `Iso.refl (D.obj i)`. -/
@[simp]
lemma isoApp_refl (D : F.DescentData f) (i : ι) :
    isoApp (Iso.refl D) i = Iso.refl (D.obj i) :=
  Iso.ext rfl

/-- Extracting the `i`-th component isomorphism from `e.symm` gives `(isoApp e i).symm`. -/
@[simp]
lemma isoApp_symm {D₁ D₂ : F.DescentData f} (e : D₁ ≅ D₂) (i : ι) :
    isoApp e.symm i = (isoApp e i).symm :=
  Iso.ext rfl

/-- Extracting the `i`-th component isomorphism from `e₁ ≪≫ e₂` gives
`isoApp e₁ i ≪≫ isoApp e₂ i`. -/
@[simp]
lemma isoApp_trans {D₁ D₂ D₃ : F.DescentData f} (e₁ : D₁ ≅ D₂) (e₂ : D₂ ≅ D₃) (i : ι) :
    isoApp (e₁ ≪≫ e₂) i = isoApp e₁ i ≪≫ isoApp e₂ i :=
  Iso.ext rfl

/-- The component morphisms `(isoApp e i).hom` commute with the descent-data transition maps. -/
@[reassoc]
lemma isoApp_hom_comm {D₁ D₂ : F.DescentData f} (e : D₁ ≅ D₂) ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄
    (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (hf₁ : f₁ ≫ f i₁ = q := by cat_disch)
    (hf₂ : f₂ ≫ f i₂ = q := by cat_disch) :
    (F.map f₁.op.toLoc).toFunctor.map (isoApp e i₁).hom ≫ D₂.hom q f₁ f₂ =
      D₁.hom q f₁ f₂ ≫ (F.map f₂.op.toLoc).toFunctor.map (isoApp e i₂).hom := by
  simpa only [isoApp_hom] using e.hom.comm q f₁ f₂ hf₁ hf₂

/-- Extracting the `i`-th component isomorphism from `DescentData.isoMk e comm` recovers `e i`. -/
@[simp]
lemma isoApp_isoMk {D₁ D₂ : F.DescentData f} (e : ∀ i, D₁.obj i ≅ D₂.obj i)
    (comm : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄ (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
      (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q),
      (F.map f₁.op.toLoc).toFunctor.map (e i₁).hom ≫ D₂.hom q f₁ f₂ =
        D₁.hom q f₁ f₂ ≫ (F.map f₂.op.toLoc).toFunctor.map (e i₂).hom) (i : ι) :
    isoApp (DescentData.isoMk e comm) i = e i :=
  Iso.ext (by simp only [isoApp_hom, isoMk_hom_hom])

/-- The morphisms `D.hom q f₁ f₂` do not depend on the common composite `q`, which is determined
by `f₁`. -/
lemma hom_congr ⦃Y : C⦄ ⦃i₁ i₂ : ι⦄ (q q' : Y ⟶ S) (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) (hq : q = q') :
    D.hom q f₁ f₂ hf₁ hf₂ = D.hom q' f₁ f₂ (hf₁.trans hq) (hf₂.trans hq) := by
  subst hq
  rfl

/-- The cocycle condition `DescentData.hom_comp` for possibly different common composites. -/
@[reassoc]
lemma hom_comp_hom ⦃Y : C⦄ ⦃i₁ i₂ i₃ : ι⦄ (q q' : Y ⟶ S) (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (f₃ : Y ⟶ X i₃) (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) (hf₂' : f₂ ≫ f i₂ = q')
    (hf₃ : f₃ ≫ f i₃ = q') :
    D.hom q f₁ f₂ hf₁ hf₂ ≫ D.hom q' f₂ f₃ hf₂' hf₃ =
      D.hom q f₁ f₃ hf₁ (hf₃.trans (hf₂'.symm.trans hf₂)) := by
  obtain rfl : q' = q := hf₂'.symm.trans hf₂
  exact D.hom_comp _ _ _ _ _ _ _

section Self

/-! For a family of copies of one morphism `p : Z ⟶ S`, the laws of a descent datum give the cocycle
and unit conditions for the restrictions of a single transition morphism `φ`. -/

variable {Z : C} {p : Z ⟶ S} (D : F.DescentData (fun _ : ι ↦ p)) {i : ι} {Y Y' : C} {a b : Y ⟶ Z}
  (h : a ≫ p = b ≫ p)
  {φ : (F.map a.op.toLoc).toFunctor.obj (D.obj i) ⟶ (F.map b.op.toLoc).toFunctor.obj (D.obj i)}

include h

/-- **The cocycle condition for one transition morphism.** Let `φ` be the transition morphism over
`Y` of a descent datum along `p`, for `a, b : Y ⟶ Z` with `a ≫ p = b ≫ p`. If `g₁`, `g₂` and `g₃`
send a point of `Y'` to points of `Y` over `(x, y)`, `(y, z)` and `(x, z)`, then the restrictions of
`φ` along `g₁` and `g₂` compose to its restriction along `g₃`. -/
lemma pullHom_comp_pullHom_of_eq_hom (hφ : φ = D.hom (a ≫ p) a b rfl h.symm) {g₁ g₂ g₃ : Y' ⟶ Y}
    {x y z : Y' ⟶ Z} (h₁ : g₁ ≫ a = x) (h₁' : g₁ ≫ b = y) (h₂ : g₂ ≫ a = y) (h₂' : g₂ ≫ b = z)
    (h₃ : g₃ ≫ a = x) (h₃' : g₃ ≫ b = z) :
    LocallyDiscreteOpToCat.pullHom φ g₁ x y h₁ h₁' ≫
        LocallyDiscreteOpToCat.pullHom φ g₂ y z h₂ h₂' =
      LocallyDiscreteOpToCat.pullHom φ g₃ x z h₃ h₃' := by
  rw [hφ, D.pullHom_hom g₁ _ (x ≫ p) (by rw [← h₁, Category.assoc]) _ _ rfl h.symm _ _ h₁ h₁',
    D.pullHom_hom g₂ _ (y ≫ p) (by rw [← h₂, Category.assoc]) _ _ rfl h.symm _ _ h₂ h₂',
    D.pullHom_hom g₃ _ (x ≫ p) (by rw [← h₃, Category.assoc]) _ _ rfl h.symm _ _ h₃ h₃',
    D.hom_comp_hom]

/-- **The unit condition for one transition morphism.** The restriction of a transition morphism
`φ` of a descent datum along `p` to a point of `Y` over `(x, x)` is the identity. -/
lemma pullHom_eq_id_of_eq_hom (hφ : φ = D.hom (a ≫ p) a b rfl h.symm) {g : Y' ⟶ Y} {x : Y' ⟶ Z}
    (h₁ : g ≫ a = x) (h₂ : g ≫ b = x) :
    LocallyDiscreteOpToCat.pullHom φ g x x h₁ h₂ = 𝟙 _ := by
  rw [hφ, D.pullHom_hom g _ (x ≫ p) (by rw [← h₁, Category.assoc]) _ _ rfl h.symm _ _ h₁ h₂,
    D.hom_self _ _ rfl]

end Self

/-- On the diagonal, the gluing isomorphism `DescentData.iso` is the identity. -/
@[simp]
lemma iso_self ⦃Y : C⦄ (q : Y ⟶ S) ⦃i : ι⦄ (g : Y ⟶ X i) (hg : g ≫ f i = q) :
    D.iso q g g hg hg = Iso.refl _ :=
  Iso.ext (D.hom_self q g hg)

/-- **The cocycle condition** for the gluing isomorphisms `DescentData.iso`. -/
@[simp]
lemma iso_trans ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ i₃ : ι⦄ (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (f₃ : Y ⟶ X i₃) (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) (hf₃ : f₃ ≫ f i₃ = q) :
    D.iso q f₁ f₂ hf₁ hf₂ ≪≫ D.iso q f₂ f₃ hf₂ hf₃ = D.iso q f₁ f₃ hf₁ hf₃ :=
  Iso.ext (D.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃)

/-- Interchanging the two maps inverts the gluing isomorphism `DescentData.iso`. -/
@[simp]
lemma iso_symm ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄ (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    (D.iso q f₁ f₂ hf₁ hf₂).symm = D.iso q f₂ f₁ hf₂ hf₁ :=
  rfl

/-- The transition morphisms of `(F.toDescentData f).obj M` expressed in terms of
`Pseudofunctor.compIso`. -/
lemma toDescentData_obj_hom {M : F.obj (.mk (op S))} ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄
    (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    ((F.toDescentData f).obj M).hom q f₁ f₂ hf₁ hf₂ =
      (F.compIso (f i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) M).inv ≫
        (F.compIso (f i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) M).hom := by
  dsimp [toDescentData, DescentData.ofObj]
  rw [compIso_inv, compIso_hom]

/-- Restricting a fully faithful descent preimage to a chart recovers the given component. -/
@[simp]
lemma toDescentData_preimage_hom (hF : (F.toDescentData f).FullyFaithful)
    {M N : F.obj (.mk (op S))}
    (φ : (F.toDescentData f).obj M ⟶ (F.toDescentData f).obj N) (i : ι) :
    (F.map (f i).op.toLoc).toFunctor.map (hF.preimage φ) = φ.hom i :=
  congrArg (fun ψ ↦ ψ.hom i) (hF.map_preimage φ)

/-- **Descent of isomorphisms.** If the functor `F.toDescentData f` is fully faithful, every
isomorphism `a` between the canonical descent data of `M` and `N` along `f` comes from a unique
isomorphism `b : M ≅ N`: the pullback of `b.hom` along each `f i` is the component of `a.hom`
at `i`. This is Mathlib's `CategoryTheory.Functor.FullyFaithful.isoEquiv`, read off on the
components of the descent data; `b` is `hF.preimageIso a`. -/
lemma _root_.CategoryTheory.Functor.FullyFaithful.existsUnique_iso_map_hom_eq
    (hF : (F.toDescentData f).FullyFaithful)
    {M N : F.obj (.mk (op S))} (a : (F.toDescentData f).obj M ≅ (F.toDescentData f).obj N) :
    ∃! b : M ≅ N, ∀ i, (F.map (f i).op.toLoc).toFunctor.map b.hom = a.hom.hom i := by
  have h (i : ι) : (F.map (f i).op.toLoc).toFunctor.map (hF.preimageIso a).hom = a.hom.hom i := by
    rw [hF.preimageIso_hom, toDescentData_preimage_hom]
  exact ⟨hF.preimageIso a, h, fun b hb ↦ Iso.ext (hF.map_injective (hom_ext fun i ↦ by
    rw [toDescentData_map_hom, toDescentData_map_hom, hb, h]))⟩

/-- The component of the descent comparison is the inverse pseudofunctor isomorphism
associated to the corresponding commutative square. -/
lemma toDescentDataCompPullFunctorIso_hom_app_hom
    {S' : C} {p : S' ⟶ S} {ι' : Type*} {X' : ι' → C}
    {f' : ∀ j, X' j ⟶ S'} {α : ι' → ι} {p' : ∀ j, X' j ⟶ X (α j)}
    (w : ∀ j, p' j ≫ f (α j) = f' j ≫ p) (M : F.obj (.mk (op S))) (j : ι') :
    ((toDescentDataCompPullFunctorIso F w).hom.app M).hom j =
      (Cat.Hom.toNatIso (F.isoMapOfCommSq (CommSq.mk (w j)).op.toLoc)).inv.app M := by
  rfl

/-- The inverse descent comparison is the forward pseudofunctor square comparison. -/
lemma toDescentDataCompPullFunctorIso_inv_app_hom
    {S' : C} {p : S' ⟶ S} {ι' : Type*} {X' : ι' → C}
    {f' : ∀ j, X' j ⟶ S'} {α : ι' → ι} {p' : ∀ j, X' j ⟶ X (α j)}
    (w : ∀ j, p' j ≫ f (α j) = f' j ≫ p) (M : F.obj (.mk (op S))) (j : ι') :
    ((toDescentDataCompPullFunctorIso F w).inv.app M).hom j =
      (Cat.Hom.toNatIso (F.isoMapOfCommSq (CommSq.mk (w j)).op.toLoc)).hom.app M :=
  rfl

variable (F) in
/-- Let `p' j : X' j ⟶ X (α j)` be morphisms over `S` from a family `f'` to the family `f`. The
restriction along the `p' j` of the canonical descent datum of an object along `f` is its canonical
descent datum along `f'`. This is `toDescentDataCompPullFunctorIso` over the identity of `S`. -/
def toDescentDataCompPullFunctorIdIso {ι' : Type*} {X' : ι' → C} {f' : ∀ j, X' j ⟶ S}
    {α : ι' → ι} {p' : ∀ j, X' j ⟶ X (α j)} (w : ∀ j, p' j ≫ f (α j) = f' j ≫ 𝟙 S) :
    F.toDescentData f ⋙ pullFunctor F w ≅ F.toDescentData f' :=
  toDescentDataCompPullFunctorIso F w ≪≫
    Functor.isoWhiskerRight (Cat.Hom.toNatIso (F.mapId _)) _ ≪≫ Functor.leftUnitor _

/-- Over `X' j`, `toDescentDataCompPullFunctorIdIso` is the isomorphism
`(p' j)^* (f (α j))^* M ≅ (f' j)^* M`, the inverse of the composition isomorphism of `F`. -/
@[simp]
lemma toDescentDataCompPullFunctorIdIso_hom_app_hom {ι' : Type*} {X' : ι' → C}
    {f' : ∀ j, X' j ⟶ S} {α : ι' → ι} {p' : ∀ j, X' j ⟶ X (α j)}
    (w : ∀ j, p' j ≫ f (α j) = f' j ≫ 𝟙 S) (M : F.obj (.mk (op S))) (j : ι') :
    ((toDescentDataCompPullFunctorIdIso F w).hom.app M).hom j =
      (F.compIso (f (α j)).op (p' j).op (f' j).op
        (by rw [← op_comp, w, Category.comp_id]) M).inv := by
  have h : (Cat.Hom.toNatIso (F.isoMapOfCommSq (CommSq.mk (w j)).op.toLoc)).inv.app M ≫
      (F.map (f' j).op.toLoc).toFunctor.map ((F.mapId _).hom.toNatTrans.app M) =
        (F.compIso (f (α j)).op (p' j).op (f' j).op
          (by rw [← op_comp, w, Category.comp_id]) M).inv := by
    rw [F.isoMapOfCommSq_eq _ (f' j).op.toLoc
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, Category.comp_id])]
    simp [compIso_inv, F.mapComp'_id_comp_hom_app, ← Functor.map_comp]
  rw [toDescentDataCompPullFunctorIdIso, Iso.trans_hom, NatTrans.comp_app, DescentData.comp_hom,
    toDescentDataCompPullFunctorIso_hom_app_hom]
  -- The second factor is by definition the image of a component of `F.mapId`, followed by the
  -- identity that is the component of the left unitor.
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans h

/-- Over `X' j`, the inverse of `toDescentDataCompPullFunctorIdIso` is the composition isomorphism
`(f' j)^* M ≅ (p' j)^* (f (α j))^* M` of `F`. -/
@[simp]
lemma toDescentDataCompPullFunctorIdIso_inv_app_hom {ι' : Type*} {X' : ι' → C}
    {f' : ∀ j, X' j ⟶ S} {α : ι' → ι} {p' : ∀ j, X' j ⟶ X (α j)}
    (w : ∀ j, p' j ≫ f (α j) = f' j ≫ 𝟙 S) (M : F.obj (.mk (op S))) (j : ι') :
    ((toDescentDataCompPullFunctorIdIso F w).inv.app M).hom j =
      (F.compIso (f (α j)).op (p' j).op (f' j).op
        (by rw [← op_comp, w, Category.comp_id]) M).hom :=
  -- The components of `isoApp` are by definition those of the isomorphism of descent data.
  (Iso.inv_eq_inv (isoApp ((toDescentDataCompPullFunctorIdIso F w).app M) j)
    (F.compIso (f (α j)).op (p' j).op (f' j).op
      (by rw [← op_comp, w, Category.comp_id]) M).symm).mpr
      (toDescentDataCompPullFunctorIdIso_hom_app_hom w M j)

/-- A compatibility square with `((F.toDescentData f).obj M).hom` on the right-hand side reduces,
after cancelling the left `compIso`, to matching `compIso.hom` components on both sides. -/
lemma hom_toDescentData_obj_iff {M : F.obj (.mk (op S))} ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄
    (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q)
    {T₁ T₂ : F.obj (.mk (op Y))}
    (lhs : (F.map f₁.op.toLoc).toFunctor.obj ((F.map (f i₁).op.toLoc).toFunctor.obj M) ⟶ T₁)
    (m : T₁ ⟶ T₂)
    (rhs : (F.map f₂.op.toLoc).toFunctor.obj ((F.map (f i₂).op.toLoc).toFunctor.obj M) ⟶ T₂) :
    lhs ≫ m = ((F.toDescentData f).obj M).hom q f₁ f₂ hf₁ hf₂ ≫ rhs ↔
      (F.compIso (f i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) M).hom ≫ lhs ≫ m =
        (F.compIso (f i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) M).hom ≫ rhs := by
  refine (iff_of_eq (congrArg (lhs ≫ m = · ≫ rhs) (toDescentData_obj_hom q f₁ f₂ hf₁ hf₂))).trans
    ?_
  rw [Category.assoc, ← Iso.eq_inv_comp]

open LocallyDiscreteOpToCat in
/-- Let `e₁ : (f i₁)^* E ⟶ (f i₁)^* M`, `e₂ : (f i₂)^* E' ⟶ (f i₂)^* N`, `b : q^* E ⟶ q^* E'` and
`a : q^* M ⟶ q^* N`, where `f₁ : Y ⟶ X i₁` and `f₂ : Y ⟶ X i₂` lie over `q : Y ⟶ S`. Then `e₁` and
`e₂` commute with the morphisms `f₁^* (f i₁)^* E ⟶ f₂^* (f i₂)^* E'` and
`f₁^* (f i₁)^* M ⟶ f₂^* (f i₂)^* N` corresponding to `b` and `a` if and only if their restrictions
to `q` satisfy `pullHom e₁ ≫ a = b ≫ pullHom e₂`. -/
lemma map_comp_conj_compIso_eq_conj_compIso_comp_map_iff {E E' M N : F.obj (.mk (op S))} ⦃Y : C⦄
    (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄
    (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q)
    (e₁ : (F.map (f i₁).op.toLoc).toFunctor.obj E ⟶ (F.map (f i₁).op.toLoc).toFunctor.obj M)
    (e₂ : (F.map (f i₂).op.toLoc).toFunctor.obj E' ⟶ (F.map (f i₂).op.toLoc).toFunctor.obj N)
    (b : (F.map q.op.toLoc).toFunctor.obj E ⟶ (F.map q.op.toLoc).toFunctor.obj E')
    (a : (F.map q.op.toLoc).toFunctor.obj M ⟶ (F.map q.op.toLoc).toFunctor.obj N) :
    (F.map f₁.op.toLoc).toFunctor.map e₁ ≫
          (F.compIso (f i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) M).inv ≫ a ≫
            (F.compIso (f i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) N).hom =
        ((F.compIso (f i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) E).inv ≫ b ≫
          (F.compIso (f i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) E').hom) ≫
            (F.map f₂.op.toLoc).toFunctor.map e₂ ↔
      pullHom e₁ f₁ q q hf₁ hf₁ ≫ a = b ≫ pullHom e₂ f₂ q q hf₂ hf₂ := by
  have h₁ : (f i₁).op ≫ f₁.op = q.op := by rw [← op_comp, hf₁]
  have h₂ : (f i₂).op ≫ f₂.op = q.op := by rw [← op_comp, hf₂]
  rw [← cancel_epi (F.compIso (f i₁).op f₁.op q.op h₁ E).hom,
    ← cancel_mono (F.compIso (f i₂).op f₂.op q.op h₂ N).inv]
  simp [compIso_hom, compIso_inv, pullHom]

open LocallyDiscreteOpToCat in
/-- Let `e₁ : (f i₁)^* E ⟶ (f i₁)^* M`, `e₂ : (f i₂)^* E ⟶ (f i₂)^* N` and `a : q^* M ⟶ q^* N`,
where `f₁ : Y ⟶ X i₁` and `f₂ : Y ⟶ X i₂` lie over `q : Y ⟶ S`. Then `e₁` and `e₂` commute with the
canonical gluing morphism of `E` and the morphism `f₁^* (f i₁)^* M ⟶ f₂^* (f i₂)^* N` corresponding
to `a` if and only if their restrictions to `q` satisfy `pullHom e₁ ≫ a = pullHom e₂`. -/
lemma map_comp_conj_compIso_eq_iff {E M N : F.obj (.mk (op S))} ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄
    (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q)
    (e₁ : (F.map (f i₁).op.toLoc).toFunctor.obj E ⟶ (F.map (f i₁).op.toLoc).toFunctor.obj M)
    (e₂ : (F.map (f i₂).op.toLoc).toFunctor.obj E ⟶ (F.map (f i₂).op.toLoc).toFunctor.obj N)
    (a : (F.map q.op.toLoc).toFunctor.obj M ⟶ (F.map q.op.toLoc).toFunctor.obj N) :
    (F.map f₁.op.toLoc).toFunctor.map e₁ ≫
          (F.compIso (f i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) M).inv ≫ a ≫
            (F.compIso (f i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) N).hom =
        ((F.toDescentData f).obj E).hom q f₁ f₂ hf₁ hf₂ ≫ (F.map f₂.op.toLoc).toFunctor.map e₂ ↔
      pullHom e₁ f₁ q q hf₁ hf₁ ≫ a = pullHom e₂ f₂ q q hf₂ hf₂ := by
  rw [← Category.id_comp (pullHom e₂ f₂ q q hf₂ hf₂),
    ← map_comp_conj_compIso_eq_conj_compIso_comp_map_iff q f₁ f₂ hf₁ hf₂ e₁ e₂ (𝟙 _) a,
    toDescentData_obj_hom, Category.id_comp]
  -- The two sides differ only in the objects `((F.toDescentData f).obj E).obj i` and
  -- `(F.map (f i).op.toLoc).obj E`, which agree by definition.
  exact Iff.rfl

/-- The transition morphisms of `(pullFunctor F w).obj D`, rewritten to an arbitrary common
composite `q'` and factored morphisms `f₁'`, `f₂'`. -/
@[reassoc]
lemma pullFunctor_obj_hom_eq {S' : C} {p : S' ⟶ S} {ι' : Type*} {X' : ι' → C}
    {f' : ∀ j, X' j ⟶ S'} {α : ι' → ι} {p' : ∀ j, X' j ⟶ X (α j)}
    (w : ∀ j, p' j ≫ f (α j) = f' j ≫ p) (D : F.DescentData f)
    ⦃Y : C⦄ (q : Y ⟶ S') ⦃j₁ j₂ : ι'⦄ (f₁ : Y ⟶ X' j₁) (f₂ : Y ⟶ X' j₂)
    (q' : Y ⟶ S) (f₁' : Y ⟶ X (α j₁)) (f₂' : Y ⟶ X (α j₂))
    (hf₁ : f₁ ≫ f' j₁ = q := by cat_disch) (hf₂ : f₂ ≫ f' j₂ = q := by cat_disch)
    (hq' : q ≫ p = q' := by cat_disch)
    (hf₁' : f₁ ≫ p' j₁ = f₁' := by cat_disch)
    (hf₂' : f₂ ≫ p' j₂ = f₂' := by cat_disch) :
    ((pullFunctor F w).obj D).hom q f₁ f₂ hf₁ hf₂ =
      (F.compIso (p' j₁).op f₁.op f₁'.op (by rw [← op_comp, hf₁']) (D.obj (α j₁))).inv ≫
        D.hom q' f₁' f₂'
          (by rw [← hq', ← hf₁', Category.assoc, w, reassoc_of% hf₁])
          (by rw [← hq', ← hf₂', Category.assoc, w, reassoc_of% hf₂]) ≫
        (F.compIso (p' j₂).op f₂.op f₂'.op (by rw [← op_comp, hf₂']) (D.obj (α j₂))).hom := by
  subst hf₁
  rw [compIso_inv, compIso_hom]
  exact (pullFunctorObj_hom w D Y (f₁ ≫ f' j₁) j₁ j₂ f₁ f₂ rfl hf₂).trans
    (pullFunctorObjHom_eq w D (f₁ ≫ f' j₁) f₁ f₂ q' f₁' f₂' rfl hf₂ hq' hf₁' hf₂')

open LocallyDiscreteOpToCat

/-- Let `ψ` be a family of morphisms `(f i)^* N ⟶ (f i)^* M` and `σ'` an endomorphism of `q^* N`,
corresponding to the endomorphism `σ` of `f₁^* (f i₁)^* N` for some `f₁ : Y ⟶ X i₁` and
`f₂ : Y ⟶ X i₂` over `q : Y ⟶ S`. If `ψ i₁` and `ψ i₂` commute with the gluing morphisms of the
canonical descent data of `N` and `M` up to `σ`, then their restrictions to `q` satisfy
`pullHom (ψ i₁) = σ' ≫ pullHom (ψ i₂)`. -/
lemma pullHom_eq_comp_pullHom {N M : F.obj (.mk (op S))}
    (ψ : ∀ i, ((F.toDescentData f).obj N).obj i ⟶ ((F.toDescentData f).obj M).obj i)
    {Y : C} (q : Y ⟶ S) {i₁ i₂ : ι} (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q)
    (σ : (F.map f₁.op.toLoc).toFunctor.obj ((F.map (f i₁).op.toLoc).toFunctor.obj N) ⟶
      (F.map f₁.op.toLoc).toFunctor.obj ((F.map (f i₁).op.toLoc).toFunctor.obj N))
    (σ' : (F.map q.op.toLoc).toFunctor.obj N ⟶ (F.map q.op.toLoc).toFunctor.obj N)
    (hσ : σ ≫ (F.mapComp' (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc (by grind)).inv.toNatTrans.app N =
      (F.mapComp' (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc (by grind)).inv.toNatTrans.app N ≫ σ')
    (hψ : (F.map f₁.op.toLoc).toFunctor.map (ψ i₁) ≫
        ((F.toDescentData f).obj M).hom q f₁ f₂ hf₁ hf₂ =
      (σ ≫ ((F.toDescentData f).obj N).hom q f₁ f₂ hf₁ hf₂) ≫
        (F.map f₂.op.toLoc).toFunctor.map (ψ i₂)) :
    pullHom (M₁ := N) (M₂ := M) (ψ i₁) f₁ q q hf₁ hf₁ =
      σ' ≫ pullHom (M₁ := N) (M₂ := M) (ψ i₂) f₂ q q hf₂ hf₂ := by
  -- Retype the components of `ψ` as morphisms of pullbacks.
  obtain ⟨ψ', rfl⟩ : ∃ ψ' : ∀ i, (F.map (f i).op.toLoc).toFunctor.obj N ⟶
      (F.map (f i).op.toLoc).toFunctor.obj M, ψ' = ψ := ⟨ψ, rfl⟩
  rw [← Category.comp_id (pullHom (ψ' i₁) f₁ q q hf₁ hf₁),
    ← map_comp_conj_compIso_eq_conj_compIso_comp_map_iff q f₁ f₂ hf₁ hf₂ (ψ' i₁) (ψ' i₂) σ' (𝟙 _),
    Category.id_comp]
  have hσ' : (σ ≫
      (F.mapComp' (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc (by grind)).inv.toNatTrans.app N ≫
      (F.mapComp' (f i₂).op.toLoc f₂.op.toLoc q.op.toLoc (by grind)).hom.toNatTrans.app N) ≫
        (F.map f₂.op.toLoc).toFunctor.map (ψ' i₂) =
      ((F.mapComp' (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc (by grind)).inv.toNatTrans.app N ≫ σ' ≫
      (F.mapComp' (f i₂).op.toLoc f₂.op.toLoc q.op.toLoc (by grind)).hom.toNatTrans.app N) ≫
        (F.map f₂.op.toLoc).toFunctor.map (ψ' i₂) := by
    rw [reassoc_of% hσ]
  simp only [toDescentData_obj_hom, compIso_inv, compIso_hom] at hψ ⊢
  -- The `exact` also identifies the objects `((F.toDescentData f).obj _).obj i` with the pullbacks
  -- `(F.map (f i).op.toLoc).obj _`, which hold by definition but cannot be rewritten inside the
  -- dependent types of the morphisms.
  exact hψ.trans hσ'

section SectionPullback

variable {Z : C} {Y : ι → C} (d : ∀ i, Y i ⟶ Z)
  {Z' : C} {Y' : ι → C} (d' : ∀ i, Y' i ⟶ Z')
  (σ : Z' ⟶ Z) (σ' : ∀ i, Y' i ⟶ Y i) (w : ∀ i, σ' i ≫ d i = d' i ≫ σ)

/-- The restricted transition has the two pullback comparisons around the pulled-back map. -/
lemma pullFunctorObjHom_eq_mapComp_inv_comp_pullHom_comp_mapComp_hom
    (D : F.DescentData d)
    {W : C} {W' : C} (r : W' ⟶ W)
    (q : W ⟶ Z) (q' : W' ⟶ Z')
    {i j : ι} (a : W ⟶ Y i) (b : W ⟶ Y j) (ha : a ≫ d i = q) (hb : b ≫ d j = q)
    (a' : W' ⟶ Y' i) (b' : W' ⟶ Y' j) (ha' : a' ≫ d' i = q') (hb' : b' ≫ d' j = q')
    (wa : r ≫ a = a' ≫ σ' i) (wb : r ≫ b = b' ≫ σ' j) :
    let c₁ := (F.mapComp (σ' i).op.toLoc a'.op.toLoc).inv.toNatTrans.app (D.obj i)
    let c₂ := (F.mapComp (σ' j).op.toLoc b'.op.toLoc).hom.toNatTrans.app (D.obj j)
    DescentData.pullFunctorObjHom (α := _root_.id) (p := σ) (p' := σ') w D q' a' b' ha' hb' =
      c₁ ≫ pullHom (D.hom q a b ha hb) r (a' ≫ σ' i) (b' ≫ σ' j) wa wb ≫ c₂ := by
  have hr := CommSq.vert_comp_w_of_eq wa (w i) ha ha'
  rw [DescentData.pullFunctorObjHom_eq _ _ _ _ _ (q' ≫ σ) (a' ≫ σ' i) (b' ≫ σ' j)
    ha' hb' rfl rfl rfl, D.pullHom_hom r q (q' ≫ σ) hr a b ha hb _ _ wa wb]
  simp only [op_comp, Quiver.Hom.comp_toLoc, mapComp'_eq_mapComp]
  -- In this comparison the pseudonatural transformation is the identity.
  rfl

end SectionPullback

variable {D₁ D₂ : F.DescentData f}

/-! ### Families of morphisms commuting with one gluing morphism -/

section Comm

variable (φ : ∀ i, D₁.obj i ⟶ D₂.obj i)

/-- Component morphisms commute with the transitions between equal maps. -/
lemma comm_of_eq ⦃Y : C⦄ (q : Y ⟶ S) ⦃i : ι⦄ (c d : Y ⟶ X i) (hc : c ≫ f i = q)
    (hd : d ≫ f i = q) (h : c = d) :
    (F.map c.op.toLoc).toFunctor.map (φ i) ≫ D₂.hom q c d hc hd =
      D₁.hom q c d hc hd ≫ (F.map d.op.toLoc).toFunctor.map (φ i) := by
  subst h
  rw [D₂.hom_self q c hc, D₁.hom_self q c hc, Category.comp_id, Category.id_comp]

/-- If component morphisms commute with the transition from `c` to `d`, they commute with the
transition from `d` to `c`. -/
lemma comm_symm ⦃Y : C⦄ (q : Y ⟶ S) ⦃i k : ι⦄ (c : Y ⟶ X i) (d : Y ⟶ X k)
    (hc : c ≫ f i = q) (hd : d ≫ f k = q)
    (h : (F.map c.op.toLoc).toFunctor.map (φ i) ≫ D₂.hom q c d hc hd =
      D₁.hom q c d hc hd ≫ (F.map d.op.toLoc).toFunctor.map (φ k)) :
    (F.map d.op.toLoc).toFunctor.map (φ k) ≫ D₂.hom q d c hd hc =
      D₁.hom q d c hd hc ≫ (F.map c.op.toLoc).toFunctor.map (φ i) := by
  rw [← cancel_epi (D₁.hom q c d hc hd), ← Category.assoc, ← h, Category.assoc, D₂.hom_comp,
    D₂.hom_self q c hc, D₁.hom_comp_assoc, D₁.hom_self q c hc, Category.comp_id, Category.id_comp]

/-- If component morphisms commute with the transitions from `c` to `d` and from `d` to `e`,
they commute with the transition from `c` to `e`. -/
lemma comm_trans ⦃Y : C⦄ (q : Y ⟶ S) ⦃i k l : ι⦄ (c : Y ⟶ X i) (d : Y ⟶ X k)
    (e : Y ⟶ X l) (hc : c ≫ f i = q) (hd : d ≫ f k = q) (he : e ≫ f l = q)
    (h₁ : (F.map c.op.toLoc).toFunctor.map (φ i) ≫ D₂.hom q c d hc hd =
      D₁.hom q c d hc hd ≫ (F.map d.op.toLoc).toFunctor.map (φ k))
    (h₂ : (F.map d.op.toLoc).toFunctor.map (φ k) ≫ D₂.hom q d e hd he =
      D₁.hom q d e hd he ≫ (F.map e.op.toLoc).toFunctor.map (φ l)) :
    (F.map c.op.toLoc).toFunctor.map (φ i) ≫ D₂.hom q c e hc he =
      D₁.hom q c e hc he ≫ (F.map e.op.toLoc).toFunctor.map (φ l) := by
  rw [← D₂.hom_comp q c d e hc hd he, ← D₁.hom_comp q c d e hc hd he, ← Category.assoc, h₁,
    Category.assoc, h₂, Category.assoc]

/-- If component morphisms commute with the transition from `c` to `d`, they commute with the
transition between the composites of `c` and `d` with any morphism. -/
lemma comm_of_comp ⦃Y : C⦄ (q : Y ⟶ S) ⦃i k : ι⦄ (c : Y ⟶ X i) (d : Y ⟶ X k)
    (hc : c ≫ f i = q) (hd : d ≫ f k = q)
    (h : (F.map c.op.toLoc).toFunctor.map (φ i) ≫ D₂.hom q c d hc hd =
      D₁.hom q c d hc hd ≫ (F.map d.op.toLoc).toFunctor.map (φ k))
    ⦃Y' : C⦄ (g : Y' ⟶ Y) (q' : Y' ⟶ S) (c' : Y' ⟶ X i) (d' : Y' ⟶ X k) (hgc : g ≫ c = c')
    (hgd : g ≫ d = d') (hc' : c' ≫ f i = q') (hd' : d' ≫ f k = q') :
    (F.map c'.op.toLoc).toFunctor.map (φ i) ≫ D₂.hom q' c' d' hc' hd' =
      D₁.hom q' c' d' hc' hd' ≫ (F.map d'.op.toLoc).toFunctor.map (φ k) := by
  have hq : g ≫ q = q' := by rw [← hc', ← hgc, Category.assoc, hc]
  rw [← D₂.pullHom_hom g q q' hq c d hc hd c' d' hgc hgd,
    ← D₁.pullHom_hom g q q' hq c d hc hd c' d' hgc hgd]
  exact map_comp_pullHom h g c' d' hgc hgd

/-- In a prestack, component morphisms commute with the transition from `c` to `d` if they do so
after composition with the members of a covering sieve. -/
lemma comm_of_mem {J : GrothendieckTopology C} [F.IsPrestack J] ⦃Y : C⦄ (q : Y ⟶ S)
    ⦃i k : ι⦄ (c : Y ⟶ X i) (d : Y ⟶ X k) (hc : c ≫ f i = q) (hd : d ≫ f k = q) {R : Sieve Y}
    (hR : R ∈ J Y)
    (h : ∀ ⦃Y' : C⦄ (g : Y' ⟶ Y), R g →
      (F.map (g ≫ c).op.toLoc).toFunctor.map (φ i) ≫
          D₂.hom (g ≫ q) (g ≫ c) (g ≫ d) (by rw [Category.assoc, hc])
            (by rw [Category.assoc, hd]) =
        D₁.hom (g ≫ q) (g ≫ c) (g ≫ d) (by rw [Category.assoc, hc])
            (by rw [Category.assoc, hd]) ≫
          (F.map (g ≫ d).op.toLoc).toFunctor.map (φ k)) :
    (F.map c.op.toLoc).toFunctor.map (φ i) ≫ D₂.hom q c d hc hd =
      D₁.hom q c d hc hd ≫ (F.map d.op.toLoc).toFunctor.map (φ k) := by
  refine IsPrestack.pullHom_ext hR fun Y' g hg ↦ ?_
  rw [pullHom_comp _ _ g (g ≫ c) (g ≫ c) (g ≫ d) rfl rfl rfl,
    pullHom_comp _ _ g (g ≫ c) (g ≫ d) (g ≫ d) rfl rfl rfl, pullHom_map, pullHom_map,
    D₂.pullHom_hom g q (g ≫ q) rfl c d hc hd (g ≫ c) (g ≫ d) rfl rfl,
    D₁.pullHom_hom g q (g ≫ q) rfl c d hc hd (g ≫ c) (g ≫ d) rfl rfl]
  exact h g hg

end Comm

/-- **Morphisms of descent data are checked on pullbacks.** Given, for all `i j`, a pullback square
`P i j` of `f i` and `f j` with projections `p₁ i j` and `p₂ i j`, a family of morphisms
`φ i : D₁.obj i ⟶ D₂.obj i` which commutes with the gluing morphisms over every `P i j` is a
morphism of descent data. -/
def homMkOfIsPullback (φ : ∀ i, D₁.obj i ⟶ D₂.obj i) {P : ι → ι → C}
    {p₁ : ∀ i j, P i j ⟶ X i} {p₂ : ∀ i j, P i j ⟶ X j}
    (h : ∀ i j, IsPullback (p₁ i j) (p₂ i j) (f i) (f j))
    (comm : ∀ i j, (F.map (p₁ i j).op.toLoc).toFunctor.map (φ i) ≫
        D₂.hom (p₁ i j ≫ f i) (p₁ i j) (p₂ i j) rfl (h i j).w.symm =
      D₁.hom (p₁ i j ≫ f i) (p₁ i j) (p₂ i j) rfl (h i j).w.symm ≫
        (F.map (p₂ i j).op.toLoc).toFunctor.map (φ j)) :
    D₁ ⟶ D₂ where
  hom := φ
  comm _ q i₁ i₂ f₁ f₂ hf₁ hf₂ :=
    -- Every object over `X i₁` and `X i₂` maps to `P i₁ i₂`.
    comm_of_comp φ _ _ _ _ _ (comm i₁ i₂) ((h i₁ i₂).lift f₁ f₂ (hf₁.trans hf₂.symm)) q f₁ f₂
      ((h i₁ i₂).lift_fst _ _ _) ((h i₁ i₂).lift_snd _ _ _) hf₁ hf₂

/-- The components of `homMkOfIsPullback φ h comm` are the given morphisms `φ i`. -/
@[simp]
lemma homMkOfIsPullback_hom (φ : ∀ i, D₁.obj i ⟶ D₂.obj i) {P : ι → ι → C}
    {p₁ : ∀ i j, P i j ⟶ X i} {p₂ : ∀ i j, P i j ⟶ X j}
    (h : ∀ i j, IsPullback (p₁ i j) (p₂ i j) (f i) (f j))
    (comm : ∀ i j, (F.map (p₁ i j).op.toLoc).toFunctor.map (φ i) ≫
        D₂.hom (p₁ i j ≫ f i) (p₁ i j) (p₂ i j) rfl (h i j).w.symm =
      D₁.hom (p₁ i j ≫ f i) (p₁ i j) (p₂ i j) rfl (h i j).w.symm ≫
        (F.map (p₂ i j).op.toLoc).toFunctor.map (φ j)) (i : ι) :
    (homMkOfIsPullback φ h comm).hom i = φ i :=
  -- The body of `homMkOfIsPullback` is not exposed, so this is not a `rfl` lemma for `dsimp`
  -- outside this module.
  by rfl

/-- The components of a morphism `g` between the canonical descent data of two objects `M` and `N`
agree on overlaps: if `q ≫ f i₁ = r = q' ≫ f i₂`, the pullbacks of `g.hom i₁` along `q` and of
`g.hom i₂` along `q'`, as morphisms from `r^* M` to `r^* N`, are equal. -/
lemma pullHom_hom_eq_pullHom_hom {M N : F.obj (.mk (op S))}
    (g : (F.toDescentData f).obj M ⟶ (F.toDescentData f).obj N) ⦃i₁ i₂ : ι⦄ ⦃Y : C⦄ (r : Y ⟶ S)
    (q : Y ⟶ X i₁) (q' : Y ⟶ X i₂) (hq : q ≫ f i₁ = r) (hq' : q' ≫ f i₂ = r) :
    LocallyDiscreteOpToCat.pullHom (M₁ := M) (M₂ := N) (g.hom i₁) q r r hq hq =
      LocallyDiscreteOpToCat.pullHom (M₁ := M) (M₂ := N) (g.hom i₂) q' r r hq' hq' :=
  -- The restriction maps of `F.presheafHom M N` are `pullHom` by definition.
  ((subtypeCompatibleHomEquiv F f).symm g).property i₁ i₂ (Over.mk r) (Over.homMk q hq)
    (Over.homMk q' hq') (by cat_disch)

end CategoryTheory.Pseudofunctor.DescentData
