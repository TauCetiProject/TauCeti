/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import TauCeti.ModelTheory.Substructures.Cardinality

/-!
# Cardinal-bounded cofiltered closure of arrows

`Set.cofilteredArrowClosure` enlarges a set of arrows in a cofiltered category
by adding endpoint identities, composites, and chosen cone and equalizing arrows. Unlike
full subcategory closure, it need not add all morphisms between its objects. It is monotone
in the generating set. `Set.mem_cofilteredArrowClosure_iff` characterizes membership by closed
supersets, `Set.cofilteredArrowClosure_idem` gives idempotence, and
`Set.mk_cofilteredArrowClosure_le` bounds the cardinal by `max ℵ₀ #s` for generators `s`.

The closure spans a subcategory `Set.CofilteredArrowClosureCat s` of `C`, which is in general not
full: its objects are those whose identity lies in the closure, and its morphisms are the arrows
of the closure. It is cofiltered or empty, cofiltered when `s` is nonempty, and its arrows
(`Set.mk_arrow_cofilteredArrowClosureCat_le`) and objects
(`Set.lift_mk_cofilteredArrowClosureCat_le`) number at most `max ℵ₀ #s`.

The construction uses Mathlib's `IsCofiltered.minToLeft`, `IsCofiltered.minToRight`,
`IsCofiltered.eqHom` and Tau Ceti's `FirstOrder.Language.Substructure.lift_mk_closure_le`.
It gives the closure step for the cardinal induction on cofiltered diagrams in Scholze,
*Étale cohomology of diamonds*, Lemma 11.22 and Proposition 11.23.
-/

public section

open Cardinal

universe u v

namespace Set

open CategoryTheory CategoryTheory.IsCofiltered

variable {C : Type*} [Category* C] [IsCofilteredOrEmpty C]

-- The language and its numbered operations are internal to the closure construction.
private def arrowLanguage : FirstOrder.Language :=
  ⟨fun n ↦ {_i : Fin 6 // n = 2}, fun _ ↦ Empty⟩

private noncomputable def arrowOp (i : Fin 6) (a b : Arrow C) : Arrow C := by
  classical
  exact ![Arrow.mk (𝟙 a.left), Arrow.mk (𝟙 a.right),
    if h : a.right = b.left then Arrow.mk (a.hom ≫ eqToHom h ≫ b.hom) else a,
    Arrow.mk (minToLeft a.left b.left), Arrow.mk (minToRight a.left b.left),
    if h : a.left = b.left ∧ a.right = b.right then
      Arrow.mk (eqHom a.hom (eqToHom h.1 ≫ b.hom ≫ eqToHom h.2.symm)) else a] i

@[simp] private theorem arrowOp_zero (a b : Arrow C) :
    arrowOp 0 a b = Arrow.mk (𝟙 a.left) := rfl

@[simp] private theorem arrowOp_one (a b : Arrow C) :
    arrowOp 1 a b = Arrow.mk (𝟙 a.right) := rfl

open scoped Classical in
@[simp] private theorem arrowOp_two (a b : Arrow C) :
    arrowOp 2 a b = if h : a.right = b.left then
      Arrow.mk (a.hom ≫ eqToHom h ≫ b.hom) else a := by classical rfl

@[simp] private theorem arrowOp_three (a b : Arrow C) :
    arrowOp 3 a b = Arrow.mk (minToLeft a.left b.left) := rfl

@[simp] private theorem arrowOp_four (a b : Arrow C) :
    arrowOp 4 a b = Arrow.mk (minToRight a.left b.left) := rfl

open scoped Classical in
@[simp] private theorem arrowOp_five (a b : Arrow C) :
    arrowOp 5 a b = if h : a.left = b.left ∧ a.right = b.right then
      Arrow.mk (eqHom a.hom (eqToHom h.1 ≫ b.hom ≫ eqToHom h.2.symm)) else a := by classical rfl

private noncomputable instance : arrowLanguage.Structure (Arrow C) where
  funMap f x := arrowOp f.val (x ⟨0, f.property ▸ Nat.zero_lt_two⟩)
    (x ⟨1, f.property ▸ Nat.one_lt_two⟩)
  RelMap f := Empty.elim f

/-- The least set containing `s` closed under endpoint identities, composition, and the
chosen pair-cone and equalizing arrows of the ambient cofiltered category.
See Scholze, *Étale cohomology of diamonds*, Lemma 11.22. -/
noncomputable def cofilteredArrowClosure (s : Set (Arrow C)) : Set (Arrow C) :=
  FirstOrder.Language.Substructure.closure arrowLanguage s

variable {s : Set (Arrow C)} {X Y Z : C}

/-- The generating arrows are included in the closure as a set of ambient arrows. -/
theorem subset_cofilteredArrowClosure : s ⊆ cofilteredArrowClosure s := by
  exact FirstOrder.Language.Substructure.subset_closure

/-- Enlarging the generators enlarges the cofiltered arrow closure. -/
theorem cofilteredArrowClosure_mono : Monotone (cofilteredArrowClosure (C := C)) := by
  exact SetLike.coe_mono.comp (FirstOrder.Language.Substructure.closure arrowLanguage).monotone

private theorem arrowOp_mem (i : Fin 6) {a b : Arrow C}
    (ha : a ∈ cofilteredArrowClosure s) (hb : b ∈ cofilteredArrowClosure s) :
    arrowOp i a b ∈ cofilteredArrowClosure s := by
  let S := FirstOrder.Language.Substructure.closure arrowLanguage s
  have hargs : ∀ j : Fin 2, (![a, b] : Fin 2 → Arrow C) j ∈ S :=
    Fin.forall_fin_two.2 ⟨ha, hb⟩
  exact S.fun_mem (n := 2) ⟨i, rfl⟩ ![a, b] hargs

/-- The identity of the source of an arrow in the closure belongs to the closure. -/
theorem id_left_mem_cofilteredArrowClosure {a : Arrow C} (ha : a ∈ cofilteredArrowClosure s) :
    Arrow.mk (𝟙 a.left) ∈ cofilteredArrowClosure s := by
  simpa only [arrowOp_zero] using arrowOp_mem 0 ha ha

/-- The identity of the target of an arrow in the closure belongs to the closure. -/
theorem id_right_mem_cofilteredArrowClosure {a : Arrow C} (ha : a ∈ cofilteredArrowClosure s) :
    Arrow.mk (𝟙 a.right) ∈ cofilteredArrowClosure s := by
  simpa only [arrowOp_one] using arrowOp_mem 1 ha ha

/-- Composites of arrows in the closure belong to the closure. -/
theorem comp_mem_cofilteredArrowClosure {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Arrow.mk f ∈ cofilteredArrowClosure s) (hg : Arrow.mk g ∈ cofilteredArrowClosure s) :
    Arrow.mk (f ≫ g) ∈ cofilteredArrowClosure s := by
  have he : (Arrow.mk f).right = (Arrow.mk g).left := by
    simp only [Arrow.mk_right, Arrow.mk_left]
  have h := arrowOp_mem 2 hf hg
  rw [arrowOp_two, dite_eq_left he] at h
  simpa only [Arrow.mk_hom, Arrow.mk_right, Arrow.mk_left, eqToHom_refl,
    Category.id_comp] using h

/-- The chosen cone over two objects whose identities lie in the closure has its left leg in
the closure. -/
theorem minToLeft_mem_cofilteredArrowClosure (hX : Arrow.mk (𝟙 X) ∈ cofilteredArrowClosure s)
    (hY : Arrow.mk (𝟙 Y) ∈ cofilteredArrowClosure s) :
    Arrow.mk (minToLeft X Y) ∈ cofilteredArrowClosure s := by
  simpa only [arrowOp_three, Arrow.mk_left] using arrowOp_mem 3 hX hY

/-- The chosen cone over two objects whose identities lie in the closure has its right leg in
the closure. -/
theorem minToRight_mem_cofilteredArrowClosure (hX : Arrow.mk (𝟙 X) ∈ cofilteredArrowClosure s)
    (hY : Arrow.mk (𝟙 Y) ∈ cofilteredArrowClosure s) :
    Arrow.mk (minToRight X Y) ∈ cofilteredArrowClosure s := by
  simpa only [arrowOp_four, Arrow.mk_left] using arrowOp_mem 4 hX hY

/-- The chosen arrow equalizing two parallel arrows in the closure belongs to the closure. -/
theorem eqHom_mem_cofilteredArrowClosure {f g : X ⟶ Y}
    (hf : Arrow.mk f ∈ cofilteredArrowClosure s) (hg : Arrow.mk g ∈ cofilteredArrowClosure s) :
    Arrow.mk (eqHom f g) ∈ cofilteredArrowClosure s := by
  have he : (Arrow.mk f).left = (Arrow.mk g).left ∧ (Arrow.mk f).right = (Arrow.mk g).right :=
    ⟨by simp only [Arrow.mk_left], by simp only [Arrow.mk_right]⟩
  have h := arrowOp_mem 5 hf hg
  rw [arrowOp_five, dite_eq_left he] at h
  have hg' : eqToHom he.1 ≫ (Arrow.mk g).hom ≫ eqToHom he.2.symm = g := by
    simp only [Arrow.mk_hom, Arrow.mk_left, Arrow.mk_right, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  rwa [hg', congrArg (fun k : X ⟶ Y ↦ Arrow.mk (eqHom k g)) (Arrow.mk_hom f)] at h

/-- The cofiltered arrow closure is contained in every set that contains the generators
and is closed under the chosen cofiltered operations. -/
theorem cofilteredArrowClosure_subset {t : Set (Arrow C)} (hst : s ⊆ t)
    (hright : ∀ a ∈ t, Arrow.mk (𝟙 a.right) ∈ t)
    (hcomp : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z},
      Arrow.mk f ∈ t → Arrow.mk g ∈ t → Arrow.mk (f ≫ g) ∈ t)
    (hminLeft : ∀ X Y : C, Arrow.mk (𝟙 X) ∈ t → Arrow.mk (𝟙 Y) ∈ t →
      Arrow.mk (minToLeft X Y) ∈ t)
    (hminRight : ∀ X Y : C, Arrow.mk (𝟙 X) ∈ t → Arrow.mk (𝟙 Y) ∈ t →
      Arrow.mk (minToRight X Y) ∈ t)
    (heq : ∀ {X Y : C} {f g : X ⟶ Y},
      Arrow.mk f ∈ t → Arrow.mk g ∈ t → Arrow.mk (eqHom f g) ∈ t) :
    s.cofilteredArrowClosure ⊆ t := by
  classical
  -- The right endpoint of an equalizing arrow is the common source.
  have hleft (a : Arrow C) (ha : a ∈ t) : Arrow.mk (𝟙 a.left) ∈ t := by
    have ha' : Arrow.mk a.hom ∈ t := (Arrow.mk_eq a).symm ▸ ha
    exact hright _ (heq ha' ha')
  have hop (i : Fin 6) (a b : Arrow C) (ha : a ∈ t) (hb : b ∈ t) : arrowOp i a b ∈ t := by
    fin_cases i
    · exact (arrowOp_zero a b).symm ▸ hleft a ha
    · exact (arrowOp_one a b).symm ▸ hright a ha
    -- Normalize the index term from `fin_cases` so `rw [arrowOp_two]` matches.
    · change arrowOp 2 a b ∈ t
      rw [arrowOp_two]
      by_cases e : a.right = b.left
      · rw [dite_eq_left e]
        have hg : Arrow.mk (eqToHom e ≫ b.hom) ∈ t := by
          rwa [Arrow.arrow_mk_eqToHom_comp, Arrow.mk_eq]
        exact hcomp (by rwa [Arrow.mk_eq]) hg
      · rwa [dite_eq_right e]
    · exact (arrowOp_three a b).symm ▸ hminLeft a.left b.left (hleft a ha) (hleft b hb)
    · exact (arrowOp_four a b).symm ▸ hminRight a.left b.left (hleft a ha) (hleft b hb)
    -- Normalize the index term from `fin_cases` so `rw [arrowOp_five]` matches.
    · change arrowOp 5 a b ∈ t
      rw [arrowOp_five]
      by_cases e : a.left = b.left ∧ a.right = b.right
      · rw [dite_eq_left e]
        have hg : Arrow.mk (eqToHom e.1 ≫ b.hom ≫ eqToHom e.2.symm) ∈ t := by
          rwa [← Category.assoc, Arrow.arrow_mk_comp_eqToHom,
            Arrow.arrow_mk_eqToHom_comp, Arrow.mk_eq]
        exact heq (by rwa [Arrow.mk_eq]) hg
      · rwa [dite_eq_right e]
  let T : arrowLanguage.Substructure (Arrow C) :=
    ⟨t, fun f x hx ↦ hop f.val _ _ (hx _) (hx _)⟩
  -- The anonymous substructure coerces to its carrier set `t` definitionally.
  have hT : s ⊆ T := hst
  exact FirstOrder.Language.Substructure.closure_le.mpr hT

/-- An arrow belongs to the cofiltered closure of `s` exactly when it belongs to every superset
of `s` closed under target identities, composition, and the chosen cone and equalizing arrows. -/
-- Not `@[simp]`: the right-hand side expands membership into a quantified closure condition.
theorem mem_cofilteredArrowClosure_iff {a : Arrow C} : a ∈ s.cofilteredArrowClosure ↔
    ∀ t : Set (Arrow C), s ⊆ t →
      (∀ b ∈ t, Arrow.mk (𝟙 b.right) ∈ t) →
      (∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z},
        Arrow.mk f ∈ t → Arrow.mk g ∈ t → Arrow.mk (f ≫ g) ∈ t) →
      (∀ X Y : C, Arrow.mk (𝟙 X) ∈ t → Arrow.mk (𝟙 Y) ∈ t → Arrow.mk (minToLeft X Y) ∈ t) →
      (∀ X Y : C, Arrow.mk (𝟙 X) ∈ t → Arrow.mk (𝟙 Y) ∈ t → Arrow.mk (minToRight X Y) ∈ t) →
      (∀ {X Y : C} {f g : X ⟶ Y},
        Arrow.mk f ∈ t → Arrow.mk g ∈ t → Arrow.mk (eqHom f g) ∈ t) → a ∈ t := by
  constructor
  · intro ha t hst hright hcomp hminLeft hminRight heq
    exact cofilteredArrowClosure_subset hst hright hcomp hminLeft hminRight heq ha
  · intro ha
    exact ha _ subset_cofilteredArrowClosure (fun _ h ↦ id_right_mem_cofilteredArrowClosure h)
      comp_mem_cofilteredArrowClosure (fun _ _ ↦ minToLeft_mem_cofilteredArrowClosure)
      (fun _ _ ↦ minToRight_mem_cofilteredArrowClosure) eqHom_mem_cofilteredArrowClosure

/-- Applying cofiltered arrow closure twice gives the same set as applying it once. -/
@[simp]
theorem cofilteredArrowClosure_idem (s : Set (Arrow C)) :
    s.cofilteredArrowClosure.cofilteredArrowClosure = s.cofilteredArrowClosure := by
  exact congrArg (fun S : arrowLanguage.Substructure (Arrow C) ↦ (S : Set (Arrow C)))
    (FirstOrder.Language.Substructure.closure_eq (S :=
      FirstOrder.Language.Substructure.closure arrowLanguage s))

/-- The closure of the empty set of arrows is empty. -/
@[simp]
theorem cofilteredArrowClosure_empty : (∅ : Set (Arrow C)).cofilteredArrowClosure = ∅ := by
  apply eq_empty_of_subset_empty
  apply cofilteredArrowClosure_subset <;> simp

/-- Cofiltered arrow closure commutes with unions of families whose closures are directed. -/
theorem cofilteredArrowClosure_iUnion_eq_iUnion {ι : Sort*} {s : ι → Set (Arrow C)}
    (hs : Directed (· ⊆ ·) fun i ↦ (s i).cofilteredArrowClosure) :
    (⋃ i, s i).cofilteredArrowClosure = ⋃ i, (s i).cofilteredArrowClosure := by
  have common {f g : Arrow C} (hf : f ∈ ⋃ i, (s i).cofilteredArrowClosure)
      (hg : g ∈ ⋃ i, (s i).cofilteredArrowClosure) :
      ∃ k, f ∈ (s k).cofilteredArrowClosure ∧ g ∈ (s k).cofilteredArrowClosure := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hf
    obtain ⟨j, hj⟩ := mem_iUnion.1 hg
    obtain ⟨k, hik, hjk⟩ := hs i j
    exact ⟨k, hik hi, hjk hj⟩
  refine Subset.antisymm
    (cofilteredArrowClosure_subset (iUnion_mono fun _ ↦ subset_cofilteredArrowClosure)
      ?_ ?_ ?_ ?_ ?_)
    (iUnion_subset fun i ↦ cofilteredArrowClosure_mono (subset_iUnion s i))
  · rintro a ha
    obtain ⟨i, hi⟩ := mem_iUnion.1 ha
    exact mem_iUnion.2 ⟨i, id_right_mem_cofilteredArrowClosure hi⟩
  · rintro _ _ _ f g hf hg
    obtain ⟨k, hk, hk'⟩ := common hf hg
    exact mem_iUnion.2 ⟨k, comp_mem_cofilteredArrowClosure hk hk'⟩
  · rintro X Y hf hg
    obtain ⟨k, hk, hk'⟩ := common hf hg
    exact mem_iUnion.2 ⟨k, minToLeft_mem_cofilteredArrowClosure hk hk'⟩
  · rintro X Y hf hg
    obtain ⟨k, hk, hk'⟩ := common hf hg
    exact mem_iUnion.2 ⟨k, minToRight_mem_cofilteredArrowClosure hk hk'⟩
  · rintro _ _ f g hf hg
    obtain ⟨k, hk, hk'⟩ := common hf hg
    exact mem_iUnion.2 ⟨k, eqHom_mem_cofilteredArrowClosure hk hk'⟩

/-- A directed union of cofiltered arrow closures is closed. -/
theorem cofilteredArrowClosure_iUnion_cofilteredArrowClosure {ι : Sort*} {s : ι → Set (Arrow C)}
    (hs : Directed (· ⊆ ·) fun i ↦ (s i).cofilteredArrowClosure) :
    (⋃ i, (s i).cofilteredArrowClosure).cofilteredArrowClosure =
      ⋃ i, (s i).cofilteredArrowClosure := by
  rw [← cofilteredArrowClosure_iUnion_eq_iUnion hs, cofilteredArrowClosure_idem]

/-- Closing a set of arrows under the chosen cofiltered operations takes at most
`max ℵ₀ #s` arrows. -/
theorem mk_cofilteredArrowClosure_le (s : Set (Arrow C)) :
    #s.cofilteredArrowClosure ≤ max ℵ₀ #s := by
  have hinj : Function.Injective
      (fun f : Σ n, arrowLanguage.Functions n ↦ f.2.val) := by
    rintro ⟨_, ⟨i, rfl⟩⟩ ⟨_, ⟨j, rfl⟩⟩ rfl
    rfl
  have hsym : #(Σ n, arrowLanguage.Functions n) ≤ ℵ₀ :=
    (mk_le_of_injective hinj).trans mk_le_aleph0
  have hs : lift.{0} #s ≤ max ℵ₀ #s := by
    rw [lift_uzero]
    exact le_max_right _ _
  have hc : lift.{0} #s.cofilteredArrowClosure ≤ max ℵ₀ #s :=
    FirstOrder.Language.Substructure.lift_mk_closure_le (L := arrowLanguage) (le_max_left _ _)
      ((lift_le_aleph0.mpr hsym).trans (le_max_left _ _)) hs
  rwa [lift_uzero] at hc

/-! ### The subcategory spanned by the closure -/

section Subcategory

variable (s) {t : Set (Arrow C)}

/-- The objects of `C` whose identity arrow lies in the cofiltered arrow closure of `s`. -/
def cofilteredArrowClosureObj : ObjectProperty C :=
  fun X ↦ Arrow.mk (𝟙 X) ∈ s.cofilteredArrowClosure

/-- The morphisms between objects of `s.cofilteredArrowClosureObj` lying in the cofiltered arrow
closure of `s`. -/
def cofilteredArrowClosureHom : MorphismProperty s.cofilteredArrowClosureObj.FullSubcategory :=
  fun _ _ f ↦ Arrow.mk f.hom ∈ s.cofilteredArrowClosure

/-- An object lies in `s.cofilteredArrowClosureObj` when its identity lies in the closure. -/
@[simp]
theorem cofilteredArrowClosureObj_iff {X : C} :
    s.cofilteredArrowClosureObj X ↔ Arrow.mk (𝟙 X) ∈ s.cofilteredArrowClosure :=
  Iff.rfl

/-- A morphism satisfies `s.cofilteredArrowClosureHom` when it lies in the closure. -/
@[simp]
theorem cofilteredArrowClosureHom_iff {X Y : s.cofilteredArrowClosureObj.FullSubcategory}
    (f : X ⟶ Y) : s.cofilteredArrowClosureHom f ↔ Arrow.mk f.hom ∈ s.cofilteredArrowClosure :=
  Iff.rfl

instance : s.cofilteredArrowClosureHom.IsMultiplicative where
  id_mem X := X.property
  comp_mem f g hf hg := comp_mem_cofilteredArrowClosure (f := f.hom) (g := g.hom) hf hg

/-- The subcategory of `C` spanned by the cofiltered arrow closure of `s`. Its objects are the
objects of `C` whose identity lies in the closure, and its morphisms are the arrows of the
closure; it is in general not a full subcategory. -/
abbrev CofilteredArrowClosureCat : Type _ :=
  WideSubcategory s.cofilteredArrowClosureHom

/-- The inclusion of the subcategory spanned by the cofiltered arrow closure of `s`. It is
definitionally the composite `wideSubcategoryInclusion _ ⋙ ObjectProperty.ι _`. -/
-- Written out as a reducible structure: through the semireducible `wideSubcategoryInclusion`,
-- `(s.cofilteredArrowClosureι ⋙ F).obj X` is not seen as `F.obj X.obj.obj` when rewriting.
@[simps]
abbrev cofilteredArrowClosureι : s.CofilteredArrowClosureCat ⥤ C where
  obj X := X.obj.obj
  map f := f.hom.hom

instance : s.cofilteredArrowClosureι.Faithful :=
  inferInstanceAs
    (wideSubcategoryInclusion s.cofilteredArrowClosureHom ⋙ s.cofilteredArrowClosureObj.ι).Faithful

variable {s}

/-- The object of `s.CofilteredArrowClosureCat` given by an object of `C` whose identity lies in
the closure. -/
@[simps! obj_obj]
abbrev CofilteredArrowClosureCat.mk (X : C) (hX : Arrow.mk (𝟙 X) ∈ s.cofilteredArrowClosure) :
    s.CofilteredArrowClosureCat :=
  ⟨⟨X, (cofilteredArrowClosureObj_iff s).2 hX⟩⟩

/-- Every object of `s.CofilteredArrowClosureCat` is built by `CofilteredArrowClosureCat.mk` from
its underlying object. -/
@[simp]
theorem CofilteredArrowClosureCat.mk_eta (X : s.CofilteredArrowClosureCat)
    (hX : Arrow.mk (𝟙 X.obj.obj) ∈ s.cofilteredArrowClosure) : mk X.obj.obj hX = X :=
  rfl

/-- The morphism of `s.CofilteredArrowClosureCat` given by an arrow of the closure. -/
@[simps! hom_hom]
abbrev CofilteredArrowClosureCat.homMk {X Y : s.CofilteredArrowClosureCat}
    (f : X.obj.obj ⟶ Y.obj.obj) (hf : Arrow.mk f ∈ s.cofilteredArrowClosure) : X ⟶ Y :=
  ⟨ObjectProperty.homMk f, (cofilteredArrowClosureHom_iff s _).2 hf⟩

/-- The identity arrows of the objects of the subcategory lie in the closure. -/
theorem CofilteredArrowClosureCat.arrow_mk_id_mem (X : s.CofilteredArrowClosureCat) :
    Arrow.mk (𝟙 X.obj.obj) ∈ s.cofilteredArrowClosure :=
  (cofilteredArrowClosureObj_iff s).1 X.obj.property

/-- The arrows of the subcategory lie in the closure. -/
theorem arrow_mk_map_cofilteredArrowClosureι_mem {X Y : s.CofilteredArrowClosureCat}
    (f : X ⟶ Y) : Arrow.mk (s.cofilteredArrowClosureι.map f) ∈ s.cofilteredArrowClosure :=
  f.property

/-- Enlarging the generators includes the subcategory spanned by the smaller closure into the
subcategory spanned by the larger one. -/
abbrev cofilteredArrowClosureιOfLE (h : s ⊆ t) :
    s.CofilteredArrowClosureCat ⥤ t.CofilteredArrowClosureCat where
  obj X := .mk X.obj.obj (cofilteredArrowClosure_mono h X.arrow_mk_id_mem)
  map f := CofilteredArrowClosureCat.homMk f.hom.hom
    (cofilteredArrowClosure_mono h (arrow_mk_map_cofilteredArrowClosureι_mem f))

@[simp]
theorem cofilteredArrowClosureιOfLE_obj (h : s ⊆ t) (X : s.CofilteredArrowClosureCat) :
    (cofilteredArrowClosureιOfLE h).obj X =
      .mk X.obj.obj (cofilteredArrowClosure_mono h X.arrow_mk_id_mem) :=
  rfl

@[simp]
theorem cofilteredArrowClosureιOfLE_map_hom_hom (h : s ⊆ t) {X Y : s.CofilteredArrowClosureCat}
    (f : X ⟶ Y) : ((cofilteredArrowClosureιOfLE h).map f).hom.hom = f.hom.hom :=
  rfl

/-- The inclusion between the subcategories of two closures commutes with the inclusions into
`C`. -/
@[simp]
theorem cofilteredArrowClosureιOfLE_comp_ι (h : s ⊆ t) :
    cofilteredArrowClosureιOfLE h ⋙ t.cofilteredArrowClosureι = s.cofilteredArrowClosureι :=
  rfl

instance : IsCofilteredOrEmpty s.CofilteredArrowClosureCat where
  cone_objs X Y := by
    have hl := minToLeft_mem_cofilteredArrowClosure X.arrow_mk_id_mem Y.arrow_mk_id_mem
    have hr := minToRight_mem_cofilteredArrowClosure X.arrow_mk_id_mem Y.arrow_mk_id_mem
    exact ⟨.mk _ (id_left_mem_cofilteredArrowClosure hl), CofilteredArrowClosureCat.homMk _ hl,
      CofilteredArrowClosureCat.homMk _ hr, trivial⟩
  cone_maps X Y f g := by
    have he := eqHom_mem_cofilteredArrowClosure f.property g.property
    exact ⟨.mk _ (id_left_mem_cofilteredArrowClosure he), CofilteredArrowClosureCat.homMk _ he,
      s.cofilteredArrowClosureι.map_injective (eq_condition f.hom.hom g.hom.hom)⟩

/-- The subcategory spanned by the closure of a nonempty set of arrows is cofiltered. -/
theorem isCofiltered_cofilteredArrowClosureCat (hs : s.Nonempty) :
    IsCofiltered s.CofilteredArrowClosureCat := by
  obtain ⟨a, ha⟩ := hs
  have : Nonempty s.CofilteredArrowClosureCat :=
    ⟨.mk a.left (id_left_mem_cofilteredArrowClosure (subset_cofilteredArrowClosure ha))⟩
  exact {}

/-- The subcategory spanned by the closure of `s` has at most `max ℵ₀ #s` arrows. -/
theorem mk_arrow_cofilteredArrowClosureCat_le (s : Set (Arrow C)) :
    #(Arrow s.CofilteredArrowClosureCat) ≤ max ℵ₀ #s := by
  -- Every arrow of the subcategory is recovered from its underlying arrow in the closure.
  let g : s.cofilteredArrowClosure → Arrow s.CofilteredArrowClosureCat := fun a ↦
    have ha : Arrow.mk a.val.hom ∈ s.cofilteredArrowClosure :=
      (Arrow.mk_eq a.val).symm ▸ a.property
    Arrow.mk (X := .mk _ (id_left_mem_cofilteredArrowClosure ha))
      (Y := .mk _ (id_right_mem_cofilteredArrowClosure ha))
      (CofilteredArrowClosureCat.homMk a.val.hom ha)
  have hg : Function.Surjective g := fun b ↦
    ⟨⟨Arrow.mk (s.cofilteredArrowClosureι.map b.hom),
      arrow_mk_map_cofilteredArrowClosureι_mem b.hom⟩, rfl⟩
  exact (mk_le_of_surjective hg).trans (mk_cofilteredArrowClosure_le s)

/-- The subcategory spanned by the closure of `s` has at most `max ℵ₀ #s` objects. -/
theorem lift_mk_cofilteredArrowClosureCat_le {C : Type u} [Category.{v} C] [IsCofilteredOrEmpty C]
    (s : Set (Arrow C)) : lift.{v} #s.CofilteredArrowClosureCat ≤ max ℵ₀ #s := by
  have hinj : Function.Injective fun X : s.CofilteredArrowClosureCat ↦ Arrow.mk (𝟙 X) :=
    fun _ _ h ↦ congrArg Comma.left h
  refine le_trans ?_ (mk_arrow_cofilteredArrowClosureCat_le s)
  have h := lift_mk_le_lift_mk_of_injective hinj
  rwa [lift_umax, lift_id'.{u, v}] at h

end Subcategory

end Set
