/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Reedy.Basic
public import Mathlib.CategoryTheory.Category.Factorisation
public import Mathlib.CategoryTheory.IsConnected

/-!
# Degree and factorisations of a Reedy morphism

Following Riehl, *Inductive presentations of generalized Reedy categories*, Lemma 4.4,
we compare any factorisation with a Reedy one by a span. Both the span vertex and the
Reedy midpoint have degree at most that of the original midpoint. This works for any
downward closed set of degrees, including strict bounds at limit ordinals.
-/

public section

open CategoryTheory MorphismProperty

namespace TauCeti.ReedyData

variable {C : Type*} [Category* C] {W₁ W₂ : MorphismProperty C}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative]
  {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
  (R : ReedyData W₁ W₂ α) {X Y Z : C}

/-- The degree of a morphism is the degree of the midpoint of a Reedy factorisation. -/
noncomputable def homDegree (f : X ⟶ Y) : α := R.deg (R.mapFactorizationData f).Z

/-- All choices of Reedy factorisation give the same degree. -/
lemma homDegree_eq {f : X ⟶ Y} (p : W₁.MapFactorizationData W₂ f) :
    R.homDegree f = R.deg p.Z := by
  obtain ⟨e, -, -⟩ := R.exists_iso f (R.mapFactorizationData f) p
  exact R.deg_eq_of_iso e

/-- Composing a decreasing and an increasing map computes the degree at their common object. -/
lemma homDegree_comp (f : X ⟶ Y) (g : Y ⟶ Z) (hf : W₁ f) (hg : W₂ g) :
    R.homDegree (f ≫ g) = R.deg Y :=
  R.homDegree_eq ⟨Y, f, g, rfl, hf, hg⟩

/-- A factorisation through any object bounds the degree from above. -/
lemma homDegree_comp_le (f : X ⟶ Y) (g : Y ⟶ Z) :
    R.homDegree (f ≫ g) ≤ R.deg Y := by
  obtain ⟨p⟩ := R.exists_fac f
  obtain ⟨q⟩ := R.exists_fac (p.p ≫ g)
  have he : (p.i ≫ q.i) ≫ q.p = f ≫ g := by simp
  rw [← he, R.homDegree_comp _ _ (W₁.comp_mem _ _ p.hi q.hi) q.hp]
  exact (R.le₁ _ q.hi).trans (R.le₂ _ p.hp)

/-- The factorisations through objects of least possible degree are exactly the Reedy ones. -/
lemma homDegree_comp_eq_iff (f : X ⟶ Y) (g : Y ⟶ Z) :
    R.homDegree (f ≫ g) = R.deg Y ↔ W₁ f ∧ W₂ g := by
  refine ⟨fun h ↦ ?_, fun h ↦ R.homDegree_comp f g h.1 h.2⟩
  obtain ⟨p⟩ := R.exists_fac f
  obtain ⟨q⟩ := R.exists_fac g
  have hp : IsIso p.p := R.isIso_of_prop₂_of_le p.hp (by
    rw [← h]
    simpa using R.homDegree_comp_le p.i (p.p ≫ g))
  have hq : IsIso q.i := R.isIso_of_prop₁_of_le q.hi (by
    rw [← h]
    simpa using R.homDegree_comp_le (f ≫ q.i) q.p)
  exact ⟨p.fac ▸ W₁.comp_mem _ _ p.hi (R.prop₁_of_isIso p.p),
    q.fac ▸ W₂.comp_mem _ _ (R.prop₂_of_isIso q.i) q.hp⟩

/-- A map has degree at most a given bound precisely when it factors through that bound. -/
lemma homDegree_le_iff (f : X ⟶ Y) (n : α) :
    R.homDegree f ≤ n ↔ ∃ p : Factorisation f, R.deg p.mid ≤ n := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · let p := R.mapFactorizationData f
    exact ⟨⟨p.Z, p.i, p.p, p.fac⟩, h⟩
  · rintro ⟨p, hp⟩
    exact le_trans (by simpa using R.homDegree_comp_le p.ι p.π) hp

/-- Factorisations whose midpoint has degree in the specified set. -/
def factorisations (f : X ⟶ Y) (s : Set α) : ObjectProperty (Factorisation f) :=
  fun p ↦ R.deg p.mid ∈ s

private lemma span (f : X ⟶ Y) (p : Factorisation f) (q : W₁.MapFactorizationData W₂ f) :
    ∃ r : Factorisation f, R.deg r.mid ≤ R.deg p.mid ∧ Nonempty (r ⟶ p) ∧
      Nonempty (r ⟶ (⟨q.Z, q.i, q.p, q.fac⟩ : Factorisation f)) := by
  obtain ⟨left⟩ := R.exists_fac p.ι
  obtain ⟨right⟩ := R.exists_fac (left.p ≫ p.π)
  let reduced : W₁.MapFactorizationData W₂ f :=
    ⟨right.Z, left.i ≫ right.i, right.p, by simp, W₁.comp_mem _ _ left.hi right.hi, right.hp⟩
  obtain ⟨e, hi, hp⟩ := R.exists_iso f reduced q
  refine ⟨⟨left.Z, left.i, left.p ≫ p.π, by simp⟩, R.le₂ _ left.hp,
    ⟨⟨left.p, left.fac, rfl⟩⟩, ⟨⟨right.i ≫ e.hom, ?_, ?_⟩⟩⟩
  · exact (Category.assoc _ _ _).symm.trans hi
  · exact (Category.assoc _ _ _).trans ((congrArg (right.i ≫ ·) hp).trans right.fac)

/-- The degree-restricted category of factorisations is empty or connected. -/
theorem isPreconnected_factorisations (f : X ⟶ Y) {s : Set α} (hs : IsLowerSet s) :
    IsPreconnected (R.factorisations f s).FullSubcategory := by
  apply zigzag_isPreconnected
  intro p q
  let chosen := R.mapFactorizationData f
  have h : R.deg chosen.Z ≤ R.deg p.obj.mid := by
    change R.homDegree f ≤ _
    simpa using R.homDegree_comp_le p.obj.ι p.obj.π
  let target : (R.factorisations f s).FullSubcategory :=
    ⟨⟨chosen.Z, chosen.i, chosen.p, chosen.fac⟩, hs h p.property⟩
  suffices ∀ x, Zigzag x target from (this p).trans (this q).symm
  intro x
  obtain ⟨r, hr, ⟨a⟩, ⟨b⟩⟩ := R.span f x.obj chosen
  let middle : (R.factorisations f s).FullSubcategory := ⟨r, hs hr x.property⟩
  exact Zigzag.of_inv_hom (j₂ := middle) (ObjectProperty.homMk a) (ObjectProperty.homMk b)

end TauCeti.ReedyData
