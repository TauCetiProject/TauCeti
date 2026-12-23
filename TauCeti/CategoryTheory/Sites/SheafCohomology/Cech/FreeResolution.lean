/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.Resolved
public import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda
public import TauCeti.CategoryTheory.Sites.Hypercover.One
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import TauCeti.Algebra.Homology.ShortComplex.Abelian
import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import TauCeti.AlgebraicTopology.ExtraDegeneracy

/-!
# The free resolution of a covering family

Let `E` be a family of morphisms `E.X i ⟶ U` in a category `C`. For a topology on `C`, this file
constructs the complex of abelian sheaves
`⋯ ⟶ ⨁ ℤ[E.X i ×_U E.X j] ⟶ ⨁ ℤ[E.X i] ⟶ ℤ[U] ⟶ 0`, where `ℤ[V]` is the free abelian sheaf on
`V`, and shows that it is a resolution of `ℤ[U]` when `E` is a covering.

No fibre products need to exist for the construction. The term of degree `n` is the free abelian
sheaf on the presheaf of sets `cechPresheaf E n`, whose sections over `W` are the morphisms `W ⟶ U`
together with `n` lifts to members of `E`. For `n ≥ 1` these presheaves form a simplicial object, by
omitting and repeating lifts, and the differentials are those of its alternating face map complex.
The complex is exact in positive degrees already as a complex of presheaves: over `W`, prepending a
chosen lift is an extra degeneracy, once the augmentation is restricted to the morphisms `W ⟶ U`
which have a lift. When the fibre products of
`n` members of `E` over `U` exist, `cechPresheaf E n` is the coproduct of the presheaves which they
represent, so for finite `E` the term of degree `n` is a finite biproduct of free abelian sheaves
on objects of `C`.

The files on Čech complexes in `TauCeti/CategoryTheory/Sites/SheafCohomology/Cech` take a family in
a category with finite products. The construction here asks only for the fibre products of members
of `E`, and only where they are used.

## Main definitions

* `TauCeti.CategoryTheory.cechPresheaf`: the presheaf of morphisms to `U` with `n` lifts.
* `TauCeti.CategoryTheory.cechFreeD`, `TauCeti.CategoryTheory.cechFreeπ`: the differential of the
  complex of free abelian presheaves and its augmentation to the free abelian presheaf on `U`.
* `TauCeti.CategoryTheory.cechFreeSheaf`, `TauCeti.CategoryTheory.cechFreeSheafπ`: the terms of the
  complex of sheaves and its augmentation to the free abelian sheaf on `U`.

## Main results

* `TauCeti.CategoryTheory.exact_cechFreeD`, `TauCeti.CategoryTheory.exact_cechFreeD_cechFreeπ`: the
  complex of presheaves is exact, except at the free abelian presheaf on `U`.
* `TauCeti.CategoryTheory.isColimitCechCofan`: `cechPresheaf E n` as a coproduct of representable
  presheaves.
* `TauCeti.CategoryTheory.isBilimitCechFreeSheafBicone`: the terms as finite biproducts.
* `TauCeti.CategoryTheory.exists_shortExact_cechFreeSheafπ`: the resolution of a covering family.

## References

* [Stacks: Tag 03AU](https://stacks.math.columbia.edu/tag/03AU), Lemma 21.9.6, for the free complex
  of a family.
-/

public section

noncomputable section

universe v u

open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial

namespace TauCeti.CategoryTheory

/-! ### The simplicial set of tuples in the fibres of a family of sets -/

section Types

variable {B : Type v} (E : B → Type v)

/-- For a family of sets `E b`, the simplicial set of nonempty tuples of elements of one `E b`,
augmented over the set of those `b` for which `E b` is nonempty. -/
private def fiberTuples : SimplicialObject.Augmented (Type v) where
  left :=
    { obj n := Σ b, Fin (n.unop.len + 1) → E b
      map φ := TypeCat.ofHom fun x ↦ ⟨x.1, x.2 ∘ φ.unop.toOrderHom⟩ }
  right := { b // Nonempty (E b) }
  hom := { app n := TypeCat.ofHom fun x ↦ ⟨x.1, ⟨x.2 0⟩⟩ }

/-- Prepending a chosen element of `E b` to the tuples in `E b` is an extra degeneracy. -/
private def fiberTuplesExtraDegeneracy : (fiberTuples E).ExtraDegeneracy where
  s' := TypeCat.ofHom fun b ↦ ⟨b.val, fun _ ↦ b.property.some⟩
  s n := TypeCat.ofHom fun x ↦
    ⟨x.1, Fin.cons (Nonempty.some ⟨x.2 0⟩) x.2⟩
  s'_comp_ε := rfl
  s₀_comp_δ₁ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ congrArg (Sigma.mk x.1) (funext fun k ↦ ?_)
    exact Fin.cases rfl (fun k ↦ k.elim0) k
  s_comp_δ₀ n := rfl
  s_comp_δ n i := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ congrArg (Sigma.mk x.1) (funext fun k ↦ ?_)
    cases k using Fin.cases with
    | zero => rfl
    | succ k => exact congrArg (Fin.cons _ x.2 : Fin (n + 3) → E x.1) (Fin.succ_succAbove_succ i k)
  s_comp_σ n i := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ congrArg (Sigma.mk x.1) (funext fun k ↦ ?_)
    cases k using Fin.cases with
    | zero => rfl
    | succ k => exact congrArg (Fin.cons _ x.2 : Fin (n + 2) → E x.1) (Fin.succ_predAbove_succ i k)

/-- The free simplicial abelian group on the tuples in the fibres of a family of sets. -/
private abbrev freeFiberTuples : SimplicialObject.Augmented AddCommGrpCat.{v} :=
  ((SimplicialObject.Augmented.whiskering _ _).obj AddCommGrpCat.free).obj (fiberTuples E)

end Types

/-! ### The free complex of a family of morphisms -/

section Presheaf

variable {C : Type u} [Category.{v} C] {U : C} (E : PreZeroHypercover.{v} U)

/-- The lifts of a morphism `g : W ⟶ U` to the members of the family `E`. -/
abbrev CechLift {W : C} (g : W ⟶ U) : Type v :=
  Σ i : E.I₀, { s : W ⟶ E.X i // s ≫ E.f i = g }

variable {E} in
/-- Restriction of a lift along a morphism. The body is exposed because the type of the lift depends
on the member of the family. -/
@[expose, simps]
def CechLift.restrict {W W' : C} (r : W' ⟶ W) {g : W ⟶ U} (x : CechLift E g) :
    CechLift E (r ≫ g) :=
  ⟨x.1, r ≫ x.2.val, by rw [Category.assoc, x.2.property]⟩

variable {E} in
lemma CechLift.ext {W : C} {g : W ⟶ U} {x y : CechLift E g} (h₁ : x.1 = y.1)
    (h₂ : x.2.val ≫ eqToHom (congrArg E.X h₁) = y.2.val) : x = y := by
  obtain ⟨i, x, hx⟩ := x
  obtain ⟨j, y, hy⟩ := y
  obtain rfl : i = j := h₁
  obtain rfl : x = y := by simpa using h₂
  rfl

variable {E} in
lemma CechLift.ext' {W : C} {n : ℕ} {x y : Σ g : W ⟶ U, Fin n → CechLift E g} (h : x.1 = y.1)
    (h₁ : ∀ k, (x.2 k).1 = (y.2 k).1)
    (h₂ : ∀ k, (x.2 k).2.val ≫ eqToHom (congrArg E.X (h₁ k)) = (y.2 k).2.val) : x = y := by
  obtain ⟨g, x⟩ := x
  obtain ⟨g', y⟩ := y
  obtain rfl : g = g' := h
  exact congrArg _ (funext fun k ↦ CechLift.ext (h₁ k) (h₂ k))

variable {E} in
/-- Restriction of a morphism to `U` with `n` lifts along a morphism. The body is exposed because
the type of the lifts depends on the restricted morphism. -/
@[expose, simps]
def cechRestrict {W W' : C} (r : W' ⟶ W) {n : ℕ} (x : Σ g : W ⟶ U, Fin n → CechLift E g) :
    Σ g : W' ⟶ U, Fin n → CechLift E g :=
  ⟨r ≫ x.1, fun k ↦ (x.2 k).restrict r⟩

/-- The presheaf whose sections over `W` are the morphisms `W ⟶ U` with `n` lifts to members of
the family `E`. It is the coproduct of the presheaves represented by the fibre products over `U` of
`n` members of `E`, when these fibre products exist (`isColimitCechCofan`). -/
@[expose, simps]
def cechPresheaf (n : ℕ) : Cᵒᵖ ⥤ Type v where
  obj W := Σ g : W.unop ⟶ U, Fin n → CechLift E g
  map r := TypeCat.ofHom (cechRestrict r.unop)
  map_id W := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact CechLift.ext' (Category.id_comp _) (fun _ ↦ rfl) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _)
  map_comp r s := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact CechLift.ext' (Category.assoc _ _ _) (fun _ ↦ rfl) fun _ ↦
      (Category.comp_id _).trans (Category.assoc _ _ _)

/-- The free abelian presheaf on `cechPresheaf E n`. -/
abbrev cechFree (n : ℕ) : Cᵒᵖ ⥤ AddCommGrpCat.{v} := cechPresheaf E n ⋙ AddCommGrpCat.free

/-- The simplicial presheaf which in degree `n` is `cechPresheaf E (n + 1)`, with faces and
degeneracies omitting and repeating lifts, augmented over the presheaf represented by `U`. -/
private def cechAugmented : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type v) where
  left :=
    { obj n := cechPresheaf E (n.unop.len + 1)
      map φ := { app W := TypeCat.ofHom fun x ↦ ⟨x.1, x.2 ∘ φ.unop.toOrderHom⟩ } }
  right := yoneda.obj U
  hom := { app n := { app W := TypeCat.ofHom Sigma.fst } }

/-- The augmented simplicial abelian presheaf which is free on `cechAugmented E`. -/
private abbrev cechFreeAugmented : SimplicialObject.Augmented (Cᵒᵖ ⥤ AddCommGrpCat.{v}) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj
    ((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free)).obj (cechAugmented E)

/-- The free complex of the family `E`, with term `cechFree E (n + 1)` in degree `n`. -/
private abbrev cechFreeComplex : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{v}) ℕ :=
  (alternatingFaceMapComplex _).obj (cechFreeAugmented E).left

/-- The free complex of `E`, evaluated at `W`, is the free complex of the family of the sets of
lifts of the morphisms `W ⟶ U`. -/
private def evaluationCechFreeComplexIso (W : Cᵒᵖ) :
    (((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj W).mapHomologicalComplex _).obj (cechFreeComplex E) ≅
      (alternatingFaceMapComplex AddCommGrpCat.{v}).obj
        (freeFiberTuples fun g : W.unop ⟶ U ↦ CechLift E g).left :=
  (alternatingFaceMapComplexCompMapHomologicalComplexIso
    ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj W)).app (cechFreeAugmented E).left

/-- The differential of the free complex of the family `E`: the alternating sum of the maps omitting
one of the lifts. It is a differential of Mathlib's alternating face map complex. -/
def cechFreeD (n : ℕ) : cechFree E (n + 2) ⟶ cechFree E (n + 1) :=
  (cechFreeComplex E).d (n + 1) n

/-- The augmentation of the free complex of the family `E`, onto the free abelian presheaf on `U`.
It forgets the lift. -/
def cechFreeπ : cechFree E 1 ⟶ yoneda.obj U ⋙ AddCommGrpCat.free :=
  (cechFreeAugmented E).hom.app (op ⦋0⦌)

/-- On generators, `cechFreeD E n` is the alternating sum of the sections omitting one lift. -/
lemma cechFreeD_app_of (n : ℕ) {W : C} (g : W ⟶ U) (x : Fin (n + 2) → CechLift E g) :
    (cechFreeD E n).app (op W) (FreeAddCommGroup.of ⟨g, x⟩) =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
        (FreeAddCommGroup.of ⟨g, fun k ↦ x (j.succAbove k)⟩ : (cechFree E (n + 1)).obj (op W)) := by
  have h : cechFreeD E n = ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • (cechFreeAugmented E).left.δ j :=
    alternatingFaceMapComplex_obj_d _ _
  -- Evaluation at a section is additive in the morphism.
  let ev : (cechFree E (n + 2) ⟶ cechFree E (n + 1)) →+ (cechFree E (n + 1)).obj (op W) :=
    { toFun f := f.app (op W) (FreeAddCommGroup.of ⟨g, x⟩)
      map_zero' := rfl
      map_add' _ _ := rfl }
  exact (congrArg ev h).trans ((map_sum ev _ _).trans (Finset.sum_congr rfl fun j _ ↦
    (map_zsmul ev _ _).trans (congrArg _ (FreeAddCommGroup.map_of_apply _))))

/-- On generators, `cechFreeπ E` forgets the lift. -/
lemma cechFreeπ_app_of {W : C} (g : W ⟶ U) (x : Fin 1 → CechLift E g) :
    (cechFreeπ E).app (op W) (FreeAddCommGroup.of ⟨g, x⟩) =
      (FreeAddCommGroup.of g : (yoneda.obj U ⋙ AddCommGrpCat.free).obj (op W)) :=
  FreeAddCommGroup.map_of_apply _

@[reassoc (attr := simp)]
lemma cechFreeD_comp_cechFreeD (n : ℕ) : cechFreeD E (n + 1) ≫ cechFreeD E n = 0 :=
  (cechFreeComplex E).d_comp_d _ _ _

@[reassoc (attr := simp)]
lemma cechFreeD_comp_cechFreeπ : cechFreeD E 0 ≫ cechFreeπ E = 0 :=
  AlternatingFaceMapComplex.d_comp_hom_app_zero (cechFreeAugmented E)

/-- The free complex of the family `E` is exact in positive degrees, as a complex of presheaves. -/
lemma exact_cechFreeD (n : ℕ) :
    (ShortComplex.mk _ _ (cechFreeD_comp_cechFreeD E n)).Exact := by
  refine (HomologicalComplex.exactAt_iff' (cechFreeComplex E) (n + 2) (n + 1) n (by simp)
    (by simp)).1 ?_
  rw [HomologicalComplex.exactAt_iff, ShortComplex.exact_iff_evaluation]
  exact fun W ↦ (exactAt_iff_of_quasiIsoAt (evaluationCechFreeComplexIso E W).hom (n + 1)).2
    (((fiberTuplesExtraDegeneracy _).map AddCommGrpCat.free).exactAt_succ n)

/-- The free complex of the family `E` is exact in degree zero, at the kernel of the
augmentation. -/
lemma exact_cechFreeD_cechFreeπ :
    (ShortComplex.mk _ _ (cechFreeD_comp_cechFreeπ E)).Exact := by
  rw [ShortComplex.exact_iff_evaluation]
  intro W
  let e := evaluationCechFreeComplexIso E W
  -- The augmentation of the free complex of the sets of lifts lands in the free group on those
  -- morphisms to `U` which have a lift, a subgroup of the free group on all of them.
  let i : { g : W.unop ⟶ U // Nonempty (CechLift E g) } ⟶ (W.unop ⟶ U) := TypeCat.ofHom Subtype.val
  have : Mono i := (mono_iff_injective i).2 Subtype.val_injective
  let φ : ShortComplex.mk _ _ (AlternatingFaceMapComplex.d_comp_hom_app_zero
      (freeFiberTuples fun g : W.unop ⟶ U ↦ CechLift E g)) ⟶
      (ShortComplex.mk _ _ (cechFreeD_comp_cechFreeπ E)).map ((evaluation _ _).obj W) :=
    { τ₁ := e.inv.f 1
      τ₂ := e.inv.f 0
      τ₃ := AddCommGrpCat.free.map i
      comm₁₂ := e.inv.comm 1 0
      comm₂₃ := (Category.id_comp _).trans
        (AddCommGrpCat.free.map_comp ((fiberTuples _).hom.app (op ⦋0⦌)) i) }
  have : Epi φ.τ₁ := inferInstanceAs (Epi (e.inv.f 1))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (e.inv.f 0))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (AddCommGrpCat.free.map i))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 
    ((fiberTuplesExtraDegeneracy _).map AddCommGrpCat.free).exact_d_hom_app_zero

variable {E} in
/-- The wide pullback over `U` of the `n` members `E.X (a 0), …, E.X (a (n - 1))` of the family. -/
abbrev cechWidePullback {n : ℕ} (a : Fin n → E.I₀)
    [HasWidePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k)] : C :=
  widePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k)

section

variable {n : ℕ} [∀ a : Fin n → E.I₀, HasWidePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k)]

/-- The morphism from the presheaf represented by a fibre product of `n` members of the family to
`cechPresheaf E n`, given by the structure morphism to `U` and the projections. -/
def cechι (a : Fin n → E.I₀) : yoneda.obj (cechWidePullback a) ⟶ cechPresheaf E n where
  app W := TypeCat.ofHom fun t ↦ ⟨t ≫ WidePullback.base _, fun k ↦
    ⟨a k, t ≫ WidePullback.π _ k, by rw [Category.assoc, WidePullback.π_arrow]⟩⟩
  naturality W W' r := by
    refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
    exact CechLift.ext' (Category.assoc _ _ _) (fun _ ↦ rfl) fun _ ↦
      (Category.comp_id _).trans (Category.assoc _ _ _)

@[simp]
lemma cechι_app_apply (a : Fin n → E.I₀) {W : C} (t : W ⟶ cechWidePullback a) :
    (cechι E a).app (op W) t = ⟨t ≫ WidePullback.base _, fun k ↦
      ⟨a k, t ≫ WidePullback.π _ k, by rw [Category.assoc, WidePullback.π_arrow]⟩⟩ :=
  (rfl)

/-- The morphism to a fibre product of `n` members given by a section of `cechPresheaf E n`. -/
abbrev cechToWidePullback {W : C} (x : Σ g : W ⟶ U, Fin n → CechLift E g) :
    W ⟶ cechWidePullback fun k ↦ (x.2 k).1 :=
  WidePullback.lift x.1 (fun k ↦ (x.2 k).2.val) fun k ↦ (x.2 k).2.property

variable {E} in
@[reassoc]
lemma cechToWidePullback_π {W : C} (x : Σ g : W ⟶ U, Fin n → CechLift E g) (j : Fin n) :
    cechToWidePullback E x ≫ WidePullback.π (fun k ↦ E.f (x.2 k).1) j = (x.2 j).2.val :=
  WidePullback.lift_π _ _ _ _ _

variable {E} in
@[reassoc]
lemma cechToWidePullback_base {W : C} (x : Σ g : W ⟶ U, Fin n → CechLift E g) :
    cechToWidePullback E x ≫ WidePullback.base (fun k ↦ E.f (x.2 k).1) = x.1 :=
  WidePullback.lift_base _ _ _ _

variable {E} in
lemma comp_cechToWidePullback {W W' : C} (r : W' ⟶ W) (x : Σ g : W ⟶ U, Fin n → CechLift E g) :
    r ≫ cechToWidePullback E x = cechToWidePullback E (cechRestrict r x) := by
  refine WidePullback.hom_ext _ _ _ (fun j ↦ ?_) ?_
  · rw [Category.assoc, cechToWidePullback_π]
    exact (cechToWidePullback_π (cechRestrict r x) j).symm
  · rw [Category.assoc, cechToWidePullback_base]
    exact (cechToWidePullback_base (cechRestrict r x)).symm

/-- `cechPresheaf E n` is the coproduct of the presheaves represented by the fibre products of `n`
members of the family. -/
def isColimitCechCofan : IsColimit (Cofan.mk (cechPresheaf E n) (cechι E)) :=
  Cofan.IsColimit.mk _
    (fun t ↦
      { app := fun W ↦ TypeCat.ofHom fun x ↦
          (t.inj fun k ↦ (x.2 k).1).app W (cechToWidePullback E x)
        naturality := fun W W' r ↦ by
          refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
          refine Eq.trans ?_ (ConcreteCategory.congr_hom ((t.inj fun k ↦ (x.2 k).1).naturality r) _)
          exact congrArg ((t.inj fun k ↦ (x.2 k).1).app W')
            (comp_cechToWidePullback r.unop x).symm })
    (fun t a ↦ by
      ext W : 2
      refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
      exact congrArg ((t.inj a).app W) (WidePullback.hom_ext _ _ _
        (fun j ↦ WidePullback.lift_π _ _ _ _ _) (WidePullback.lift_base _ _ _ _)))
    (fun t m hm ↦ by
      ext W : 2
      refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
        (hm fun k ↦ (x.2 k).1) W) (cechToWidePullback E x))
      refine congrArg (m.app W)
        (CechLift.ext' (cechToWidePullback_base x).symm (fun _ ↦ rfl) fun k ↦ ?_)
      exact (Category.comp_id _).trans (cechToWidePullback_π x k).symm)

end

end Presheaf

/-! ### The free resolution of sheaves -/

section Sheaf

variable {C : Type u} [Category.{v} C] {U : C} (E : PreZeroHypercover.{v} U)
  (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v}]

/-- The terms of the free complex of sheaves of the family `E`. -/
abbrev cechFreeSheaf (n : ℕ) : Sheaf J AddCommGrpCat.{v} :=
  (presheafToSheaf J AddCommGrpCat.{v}).obj (cechFree E n)

/-- The augmentation of the free complex of sheaves of the family `E`, onto the free abelian sheaf
on `U`. -/
def cechFreeSheafπ : cechFreeSheaf E J 1 ⟶ (freeYonedaSheafFunctor J).obj U :=
  (presheafToSheaf J AddCommGrpCat.{v}).map (cechFreeπ E)

section

variable {n : ℕ} [∀ a : Fin n → E.I₀, HasWidePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k)]

/-- The terms of the free complex of sheaves, as a colimit cofan on the free abelian sheaves on the
fibre products of `n` members of the family. -/
def isColimitCechFreeSheafCofan :
    IsColimit (Cofan.mk (cechFreeSheaf E J n) fun a : Fin n → E.I₀ ↦
      ((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free.{v} ⋙
        presheafToSheaf J AddCommGrpCat.{v}).map (cechι E a)) :=
  isColimitMapCoconeCofanMkEquiv ((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free.{v} ⋙
    presheafToSheaf J AddCommGrpCat.{v}) _ _ (isColimitOfPreserves
    ((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free.{v} ⋙
      presheafToSheaf J AddCommGrpCat.{v}) (isColimitCechCofan E))

/-- The terms of the free complex of sheaves of `E`, as a bicone on the free abelian sheaves on the
fibre products of `n` members of the family.

The body is exposed so that the inclusions `(cechFreeSheafBicone E J).ι a` compose with morphisms
out of `cechFreeSheaf E J n`. -/
@[expose]
def cechFreeSheafBicone :
    Bicone fun a : Fin n → E.I₀ ↦ (freeYonedaSheafFunctor J).obj (cechWidePullback a) :=
  Bicone.ofColimitCocone (isColimitCechFreeSheafCofan E J)

@[simp]
lemma cechFreeSheafBicone_pt : (cechFreeSheafBicone E J (n := n)).pt = cechFreeSheaf E J n :=
  rfl

/-- For a finite family, the terms of the free complex of sheaves are the biproducts of the free
abelian sheaves on the fibre products of members of the family. -/
def isBilimitCechFreeSheafBicone [Finite E.I₀] : (cechFreeSheafBicone E J (n := n)).IsBilimit :=
  haveI := Fintype.ofFinite (Fin n → E.I₀)
  biconeIsBilimitOfColimitCoconeOfIsColimit _

end

/-- On the summand of a member of the family, the augmentation is the map induced by the structure
morphism to `U`. -/
@[reassoc]
lemma cechFreeSheafBicone_ι_comp_cechFreeSheafπ
    [∀ a : Fin 1 → E.I₀, HasWidePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k)]
    (a : Fin 1 → E.I₀) :
    (cechFreeSheafBicone E J).ι a ≫ cechFreeSheafπ E J =
      (freeYonedaSheafFunctor J).map (WidePullback.base _) := by
  refine ((presheafToSheaf J AddCommGrpCat.{v}).map_comp _ _).symm.trans
    (congrArg (presheafToSheaf J AddCommGrpCat.{v}).map ?_)
  ext W : 2
  refine AddCommGrpCat.hom_ext (FreeAddCommGroup.lift_ext _ _ fun s ↦ ?_)
  refine (congrArg ((cechFreeπ E).app W) (FreeAddCommGroup.map_of_apply s)).trans ?_
  exact (cechFreeπ_app_of E _ _).trans
    (FreeAddCommGroup.map_of_apply (f := (yoneda.map (WidePullback.base _)).app W) s).symm

/-- The augmentation of the free complex of sheaves of a covering family is an epimorphism. -/
lemma epi_cechFreeSheafπ
    [∀ a : Fin 1 → E.I₀, HasWidePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k)]
    (hE : E.sieve₀ ∈ J U) : Epi (cechFreeSheafπ E J) := by
  refine Preadditive.epi_of_cancel_zero _ fun {F} h hh ↦ ?_
  -- The morphism `h` is a section `s` of `F` over `U`, and it vanishes on the members of `E`.
  apply (freeYonedaSheafSectionsEquiv J U F).injective
  rw [map_zero]
  refine E.ext_of_sieve₀_mem F hE fun i ↦ ?_
  let l : E.X i ⟶ cechWidePullback fun _ : Fin 1 ↦ i :=
    WidePullback.lift (E.f i) (fun _ ↦ 𝟙 _) fun _ ↦ Category.id_comp _
  have hl : l ≫ WidePullback.base _ = E.f i := WidePullback.lift_base _ _ _ _
  have h₀ : F.obj.map (WidePullback.base fun _ : Fin 1 ↦ E.f i).op
      (freeYonedaSheafSectionsEquiv J U F h) = 0 := by
    have h₁ : (freeYonedaSheafFunctor J).map (WidePullback.base fun _ : Fin 1 ↦ E.f i) ≫ h = 0 :=
      (congrArg (· ≫ h) (cechFreeSheafBicone_ι_comp_cechFreeSheafπ E J fun _ ↦ i).symm).trans <|
        (Category.assoc _ _ _).trans <|
          (congrArg ((cechFreeSheafBicone E J).ι (fun _ ↦ i) ≫ ·) hh).trans comp_zero
    rw [← freeYonedaSheafSectionsEquiv_naturality_left, h₁, map_zero]
  rw [map_zero, ← hl, op_comp, F.obj.map_comp, ConcreteCategory.comp_apply, h₀, map_zero]

/-- **The free resolution of a covering family.** For a covering family `E` of `U`, the free
abelian sheaf on `U` is the quotient of the degree one term of the free complex of `E` by a sheaf
which is resolved by the terms of higher degree. -/
theorem exists_shortExact_cechFreeSheafπ
    [∀ a : Fin 1 → E.I₀, HasWidePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k)]
    (hE : E.sieve₀ ∈ J U) {P : ObjectProperty (Sheaf J AddCommGrpCat.{v})}
    (hP : ∀ n, P (cechFreeSheaf E J (n + 1))) :
    ∃ (N : Sheaf J AddCommGrpCat.{v}) (f : N ⟶ cechFreeSheaf E J 1)
      (w : f ≫ cechFreeSheafπ E J = 0),
        P.IsResolved N ∧ (ShortComplex.mk f (cechFreeSheafπ E J) w).ShortExact := by
  let a := presheafToSheaf J AddCommGrpCat.{v}
  have := epi_cechFreeSheafπ E J hE
  have hπ := (exact_cechFreeD_cechFreeπ E).map a
  refine ⟨kernel (cechFreeSheafπ E J), kernel.ι _, kernel.condition _, ?_, ?_⟩
  · refine .of_shortExact hπ.shortExact_kernelι_kernelLift ?_ (hP 1)
    exact .of_forall_shortExact (fun n ↦ kernel (a.map (cechFreeD E n))) fun n ↦
      ⟨cechFreeSheaf E J (n + 3), _, _, _, hP (n + 2),
        ((exact_cechFreeD E n).map a).shortExact_kernelι_kernelLift⟩
  · exact { exact := ShortComplex.exact_kernel _
            mono_f := inferInstance
            epi_g := this }

end Sheaf

end TauCeti.CategoryTheory
