/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Wedge decompositions of diagrams of pointed types

Let `X : C ⥤ Pointed` be a diagram of pointed types, and label the elements of all `X c` by a type
`L` so that `X f` preserves the label of every element which it does not send to the basepoint. Then
`X` is the wedge, over `l : L`, of the diagrams consisting of the basepoints and the elements with
label `l`. The labels of the basepoints play no role.

## Main definitions

* `Pointed.wedgeSummand ℓ hℓ l`: the summand of `X` with label `l`.
* `Pointed.wedgeSummandι ℓ hℓ l`: its inclusion into `X`.
* `Pointed.wedgeSummandπ ℓ hℓ l`: the projection of `X` onto it, a retraction of the inclusion.
* `Pointed.isColimitWedgeSummand ℓ hℓ`: `X` is the coproduct of the summands.
-/

public section

open CategoryTheory Limits

universe v u u' w

namespace Pointed

variable {C : Type u'} [Category.{v} C] {X : C ⥤ Pointed.{u}} {L : Type w}
  (ℓ : ∀ c, X.obj c → L)
  (hℓ : ∀ ⦃c d : C⦄ (f : c ⟶ d) (a : X.obj c), (X.map f).toFun a ≠ (X.obj d).point →
    ℓ d ((X.map f).toFun a) = ℓ c a)

/-- The summand with label `l` of a diagram of pointed types with labelled elements: the basepoints
and the elements of label `l`. -/
-- The body is exposed so that the elements are those of a subtype.
@[expose]
def wedgeSummand (l : L) : C ⥤ Pointed.{u} where
  obj c := of (⟨(X.obj c).point, .inl rfl⟩ : {a : X.obj c // a = (X.obj c).point ∨ ℓ c a = l})
  map {c d} f :=
    { toFun a := ⟨(X.map f).toFun a.val, by
        rcases a with ⟨a, rfl | ha⟩
        · exact .inl (X.map f).map_point
        · exact or_iff_not_imp_left.2 fun h ↦ (hℓ f a h).trans ha⟩
      map_point := Subtype.ext (X.map f).map_point }
  map_id c := Hom.ext (funext fun a ↦ Subtype.ext (by simp))
  map_comp f g := Hom.ext (funext fun a ↦ Subtype.ext (by simp))

/-- The basepoints of a summand are those of `X`. -/
@[simp]
lemma wedgeSummand_obj_point_val (l : L) (c : C) :
    ((wedgeSummand ℓ hℓ l).obj c).point.val = (X.obj c).point :=
  rfl

/-- The structure maps of a summand are the restrictions of those of `X`. -/
@[simp]
lemma wedgeSummand_map_toFun_val (l : L) {c d : C} (f : c ⟶ d) (a : (wedgeSummand ℓ hℓ l).obj c) :
    (((wedgeSummand ℓ hℓ l).map f).toFun a).val = (X.map f).toFun a.val :=
  rfl

/-- The inclusion of the summand with label `l`. -/
def wedgeSummandι (l : L) : wedgeSummand ℓ hℓ l ⟶ X where
  app c := ⟨Subtype.val, rfl⟩

/-- The inclusion of a summand sends an element to the underlying element of `X`. -/
@[simp]
lemma wedgeSummandι_app_toFun (l : L) (c : C) (a : (wedgeSummand ℓ hℓ l).obj c) :
    ((wedgeSummandι ℓ hℓ l).app c).toFun a = a.val :=
  (rfl)

/-- An element of `X` lies in the summand of label `l` exactly when it is the basepoint or has label
`l`. -/
lemma mem_range_wedgeSummandι_app {l : L} {c : C} {a : X.obj c} :
    a ∈ Set.range ((wedgeSummandι ℓ hℓ l).app c).toFun ↔ a = (X.obj c).point ∨ ℓ c a = l :=
  ⟨fun ⟨b, hb⟩ ↦ hb ▸ b.property, fun h ↦ ⟨⟨a, h⟩, rfl⟩⟩

/-- In every degree, the inclusion of the summand with label `l` is injective. -/
lemma wedgeSummandι_app_injective (l : L) (c : C) :
    Function.Injective ((wedgeSummandι ℓ hℓ l).app c).toFun :=
  Subtype.val_injective

/-- If a structure map of `X` sends `a` to an element of the summand with label `l` other than the
basepoint, then `a` lies in that summand. So a structure map of the summand has the same elements
other than the basepoint in its image as the structure map of `X` has in the summand. -/
lemma exists_wedgeSummand_map_eq {l : L} {c d : C} (f : c ⟶ d) {a : X.obj c}
    {z : (wedgeSummand ℓ hℓ l).obj d} (hz : z ≠ ((wedgeSummand ℓ hℓ l).obj d).point)
    (h : (X.map f).toFun a = ((wedgeSummandι ℓ hℓ l).app d).toFun z) :
    ∃ y, ((wedgeSummandι ℓ hℓ l).app c).toFun y = a ∧
      ((wedgeSummand ℓ hℓ l).map f).toFun y = z := by
  have hz' : z.val ≠ (X.obj d).point := fun h ↦ hz (Subtype.ext h)
  rw [wedgeSummandι_app_toFun] at h
  have ha : ℓ c a = l := (hℓ f a (h ▸ hz')).symm.trans (h ▸ z.property.resolve_left hz')
  exact ⟨⟨a, .inr ha⟩, wedgeSummandι_app_toFun .., Subtype.ext <|
    (wedgeSummand_map_toFun_val ..).trans h⟩

instance (l : L) : Mono (wedgeSummandι ℓ hℓ l) :=
  have (c : C) := ConcreteCategory.mono_of_injective
    ((wedgeSummandι ℓ hℓ l).app c) (wedgeSummandι_app_injective ℓ hℓ l c)
  NatTrans.mono_of_mono_app _

variable {ℓ hℓ}

/-- The maps out of the summands given by a cofan agree on the elements lying in two summands: such
an element is the basepoint. -/
private lemma cofan_inj_app_eq (s : Cofan (wedgeSummand ℓ hℓ)) {c : C} {l l' : L} (a : X.obj c)
    (h : a = (X.obj c).point ∨ ℓ c a = l) (h' : a = (X.obj c).point ∨ ℓ c a = l') :
    ((s.inj l).app c).toFun ⟨a, h⟩ = ((s.inj l').app c).toFun ⟨a, h'⟩ := by
  by_cases ha : a = (X.obj c).point
  · subst ha
    exact ((s.inj l).app c).map_point.trans ((s.inj l').app c).map_point.symm
  · obtain rfl := h.resolve_left ha
    obtain rfl := h'.resolve_left ha
    rfl

variable (ℓ hℓ)

/-- **The wedge decomposition.** A diagram of pointed types with labelled elements is the coproduct
of the summands of the different labels. -/
def isColimitWedgeSummand : IsColimit (Cofan.mk X (wedgeSummandι ℓ hℓ)) :=
  Cofan.IsColimit.mk _
    (fun s ↦
      { app c :=
          { toFun a := ((s.inj (ℓ c a)).app c).toFun ⟨a, .inr rfl⟩
            map_point := ((s.inj _).app c).map_point }
        naturality c d f := Hom.ext (funext fun a ↦ by
          have h (l : L) (b : (wedgeSummand ℓ hℓ l).obj c) :=
            congrFun (congrArg Hom.toFun ((s.inj l).naturality f)) b
          simp only [Hom.comp_toFun', Function.comp_apply, Cofan.mk_pt] at h ⊢
          exact (cofan_inj_app_eq s _ _ _).trans (h (ℓ c a) ⟨a, .inr rfl⟩)) })
    (fun s l ↦ by
      refine NatTrans.ext (funext fun c ↦ Hom.ext (funext fun a ↦ ?_))
      simp only [cofan_mk_inj, NatTrans.comp_app, Hom.comp_toFun', Function.comp_apply,
        wedgeSummandι_app_toFun]
      exact cofan_inj_app_eq s _ _ a.property)
    fun s m hm ↦ by
      refine NatTrans.ext (funext fun c ↦ Hom.ext (funext fun a ↦ ?_))
      have h (l : L) (b : (wedgeSummand ℓ hℓ l).obj c) :=
        congrFun (congrArg Hom.toFun (NatTrans.congr_app (hm l) c)) b
      simp only [cofan_mk_inj, NatTrans.comp_app, Hom.comp_toFun', Function.comp_apply,
        wedgeSummandι_app_toFun] at h
      exact h (ℓ c a) ⟨a, .inr rfl⟩

/-! ### The projections onto the summands -/

open scoped Classical in
/-- The components of `wedgeSummandπ`: the identity of the summand with label `l`, and the constant
maps to the basepoint on the other summands. -/
private noncomputable def wedgeSummandπComponent (l : L) :
    ∀ l', wedgeSummand ℓ hℓ l' ⟶ wedgeSummand ℓ hℓ l :=
  Function.update
    (fun _ ↦
      { app c := ⟨fun _ ↦ ((wedgeSummand ℓ hℓ l).obj c).point, rfl⟩
        naturality _ _ f := Hom.ext (funext fun _ ↦ ((wedgeSummand ℓ hℓ l).map f).map_point.symm) })
    l (𝟙 _)

/-- The projection onto the summand with label `l`, which sends the elements of the other labels to
the basepoint. -/
noncomputable def wedgeSummandπ (l : L) : X ⟶ wedgeSummand ℓ hℓ l :=
  Cofan.IsColimit.desc (isColimitWedgeSummand ℓ hℓ) (wedgeSummandπComponent ℓ hℓ l)

private lemma wedgeSummandι_comp_wedgeSummandπ_eq_component (l l' : L) :
    wedgeSummandι ℓ hℓ l' ≫ wedgeSummandπ ℓ hℓ l = wedgeSummandπComponent ℓ hℓ l l' :=
  Cofan.IsColimit.fac (isColimitWedgeSummand ℓ hℓ) (wedgeSummandπComponent ℓ hℓ l) l'

/-- The projection onto a summand is a retraction of its inclusion. -/
@[reassoc (attr := simp)]
lemma wedgeSummandι_comp_wedgeSummandπ (l : L) :
    wedgeSummandι ℓ hℓ l ≫ wedgeSummandπ ℓ hℓ l = 𝟙 _ := by
  classical
  exact (wedgeSummandι_comp_wedgeSummandπ_eq_component ℓ hℓ l l).trans (Function.update_self ..)

/-- The projection onto the summand with label `l` is the identity on the elements of label `l`. -/
lemma wedgeSummandπ_app_toFun_of_eq {l : L} {c : C} {a : X.obj c} (h : ℓ c a = l) :
    ((wedgeSummandπ ℓ hℓ l).app c).toFun a = ⟨a, .inr h⟩ :=
  congrArg (fun f ↦ (f.app c).toFun ⟨a, .inr h⟩) (wedgeSummandι_comp_wedgeSummandπ ℓ hℓ l)

/-- The projection onto the summand with label `l` sends the elements of other labels to the
basepoint. -/
lemma wedgeSummandπ_app_toFun_of_ne {l : L} {c : C} {a : X.obj c} (h : ℓ c a ≠ l) :
    ((wedgeSummandπ ℓ hℓ l).app c).toFun a = ((wedgeSummand ℓ hℓ l).obj c).point := by
  classical
  exact congrArg (fun f ↦ (f.app c).toFun ⟨a, .inr rfl⟩)
    ((wedgeSummandι_comp_wedgeSummandπ_eq_component ℓ hℓ l (ℓ c a)).trans
      (Function.update_of_ne h ..))

end Pointed
