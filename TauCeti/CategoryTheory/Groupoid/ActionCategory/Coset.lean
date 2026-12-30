/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Ker
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.TwoSided
public import TauCeti.GroupTheory.GroupAction.Quotient.Hom

/-!
# Removing the right action from a two-sided action category

For homomorphisms `φ : H →* G` and `ψ : K →* G`, send a representative `g` to its coset
`g ψ(K)` and the arrow labelled `(h, k)` to the arrow labelled `h`. This functor is always
full and surjective on objects. It is an equivalence precisely when `ψ` is injective:
otherwise labels in its kernel give distinct arrows over the identity.

For positive loops included in full loops on both sides, this identifies the double
action groupoid with the positive-loop action groupoid on Grassmannian representatives.
It keeps the left stabilizers, including the whole positive-loop group at the unit coset.
The comparison is at the level of action categories, before sheafification or stackification.

For group-valued functors, `CategoryTheory.NatTrans.twoSidedToCoset` assembles these
comparisons into a natural transformation. Apply
`MonoidHom.isEquivalence_map_twoSidedActToCoset_iff` to test each component.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  §VI.1, for the quotient presentations of the local Hecke stack and the Grassmannian.
-/

public section

open CategoryTheory

namespace MonoidHom

open TauCeti

variable {H K G : Type*} [Monoid H] [Group K] [Group G]

section

variable (φ : H →* G) (ψ : K →* G)

/-- Passing to cosets of the right image is surjective on objects. -/
theorem map_twoSidedActToCoset_obj_surjective :
    letI := MulAction.compHom (G ⧸ ψ.range) φ
    Function.Surjective (ActionCategory.map _ (twoSidedActToCoset φ ψ)).obj := by
  let := MulAction.compHom (G ⧸ ψ.range) φ
  intro y
  obtain ⟨q, rfl⟩ := (ActionCategory.objEquiv H (G ⧸ ψ.range)).surjective y
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨ActionCategory.objEquiv (H × K) (TwoSidedAct φ ψ) ⟨g⟩, by
    rw [ActionCategory.map_obj, twoSidedActToCoset_apply]⟩

instance :
    letI := MulAction.compHom (G ⧸ ψ.range) φ
    (ActionCategory.map _ (twoSidedActToCoset φ ψ)).EssSurj :=
  Functor.essSurj_of_surj (map_twoSidedActToCoset_obj_surjective φ ψ)

instance :
    letI := MulAction.compHom (G ⧸ ψ.range) φ
    (ActionCategory.map _ (twoSidedActToCoset φ ψ)).Full := by
  let := MulAction.compHom (G ⧸ ψ.range) φ
  refine (ActionCategory.full_map_iff _ _).2 fun x y h e ↦ ?_
  obtain ⟨k, hk⟩ := (smul_twoSidedActToCoset_eq_iff φ ψ x y h).mp e
  exact ⟨(h, k), rfl, hk⟩

/-- The left label determines an arrow between representatives exactly when the right
homomorphism is injective. -/
theorem faithful_map_twoSidedActToCoset_iff :
    letI := MulAction.compHom (G ⧸ ψ.range) φ
    (ActionCategory.map _ (twoSidedActToCoset φ ψ)).Faithful ↔ Function.Injective ψ := by
  let := MulAction.compHom (G ⧸ ψ.range) φ
  rw [ActionCategory.faithful_map_iff]
  constructor
  · intro h k k' e
    exact congrArg Prod.snd (h ⟨1⟩ (1, k) (1, k') (TwoSidedAct.ext (by simp [e])) rfl)
  · intro h x p q e hp
    have hl : p.1 = q.1 := hp
    rw [TwoSidedAct.ext_iff, TwoSidedAct.val_smul, TwoSidedAct.val_smul, hl] at e
    exact Prod.ext hl (h (inv_injective (mul_left_cancel e)))

/-- The double action presents the action category on cosets if and only if the
right action is free. No normality of the image or injectivity on the left is needed. -/
theorem isEquivalence_map_twoSidedActToCoset_iff :
    letI := MulAction.compHom (G ⧸ ψ.range) φ
    (ActionCategory.map _ (twoSidedActToCoset φ ψ)).IsEquivalence ↔ Function.Injective ψ := by
  let := MulAction.compHom (G ⧸ ψ.range) φ
  rw [← faithful_map_twoSidedActToCoset_iff φ ψ]
  exact ⟨fun h ↦ h.faithful, fun h ↦ { faithful := h }⟩

end

variable {H' K' G' : Type*} [Monoid H'] [Group K'] [Group G']
  (a : H →* H') (b : K →* K') (γ : G →* G')
  {φ : H →* G} {ψ : K →* G} {φ' : H' →* G'} {ψ' : K' →* G'}

/-- The comparison commutes strictly with a compatible change of all three monoids. -/
theorem map_comp_map_twoSidedActToCoset
    (hφ : ∀ h, γ (φ h) = φ' (a h)) (hψ : ∀ k, γ (ψ k) = ψ' (b k)) :
    letI := MulAction.compHom (G ⧸ ψ.range) φ
    letI := MulAction.compHom (G' ⧸ ψ'.range) φ'
    ActionCategory.map _ (TwoSidedAct.map a b γ hφ hψ) ⋙
      ActionCategory.map _ (twoSidedActToCoset φ' ψ') =
      ActionCategory.map _ (twoSidedActToCoset φ ψ) ⋙
        ActionCategory.map _ (mapCoset a γ hφ
          (range_le_comap_range_of_comp_eq (f₀ := b) (MonoidHom.ext hψ))) := by
  let := MulAction.compHom (G ⧸ ψ.range) φ
  let := MulAction.compHom (G' ⧸ ψ'.range) φ'
  let r := a.comp (MonoidHom.fst H K)
  have : MonoidHom.CompTriple (a.prodMap b) (MonoidHom.fst H' K') r := ⟨rfl⟩
  have : MonoidHom.CompTriple (MonoidHom.fst H K) a r := ⟨rfl⟩
  refine (ActionCategory.map_comp (χ := r) _ _ _).trans ?_
  refine Eq.trans ?_ (ActionCategory.map_comp (χ := r) _ _ _).symm
  exact ActionCategory.map_congr rfl fun x ↦ by
    rw [MulActionHom.comp_apply, MulActionHom.comp_apply, twoSidedActToCoset_apply,
      TwoSidedAct.val_map, twoSidedActToCoset_apply, mapCoset_mk]

end MonoidHom

namespace CategoryTheory.NatTrans

universe w v u

variable {D : Type u} [Category.{v} D] {N M G : D ⥤ GrpCat.{w}} (i : N ⟶ G) (j : M ⟶ G)

-- As for twoSidedActionGroupoid, the object and arrow types must reduce for the
-- components of the comparison to have their usual action-category types.
/-- The action groupoids of `N(X)` on the cosets of the image of `M(X)` in `G(X)`,
with transition maps induced by those of `N` and `G`. -/
@[expose] def cosetActionGroupoid : D ⥤ Grpd.{w, w} where
  obj X :=
    letI := MulAction.compHom (G.obj X ⧸ (j.app X).hom.range) (i.app X).hom
    Grpd.of (ActionCategory (N.obj X) (G.obj X ⧸ (j.app X).hom.range))
  map {X Y} f := by
    letI := MulAction.compHom (G.obj X ⧸ (j.app X).hom.range) (i.app X).hom
    letI := MulAction.compHom (G.obj Y ⧸ (j.app Y).hom.range) (i.app Y).hom
    exact ActionCategory.map _ ((N.map f).hom.mapCoset (G.map f).hom
      (fun n ↦ (ConcreteCategory.congr_hom (i.naturality f) n).symm)
      (MonoidHom.range_le_comap_range_of_comp_eq (f₀ := (M.map f).hom)
        (congrArg GrpCat.Hom.hom (j.naturality f).symm)))
  map_id X := by
    let := MulAction.compHom (G.obj X ⧸ (j.app X).hom.range) (i.app X).hom
    refine (ActionCategory.map_congr (by ext; simp) ?_).trans (ActionCategory.map_id _ _)
    intro q
    induction q using QuotientGroup.induction_on
    simp
  map_comp {X Y Z} f g := by
    let := MulAction.compHom (G.obj X ⧸ (j.app X).hom.range) (i.app X).hom
    let := MulAction.compHom (G.obj Y ⧸ (j.app Y).hom.range) (i.app Y).hom
    let := MulAction.compHom (G.obj Z ⧸ (j.app Z).hom.range) (i.app Z).hom
    have : MonoidHom.CompTriple (N.map f).hom (N.map g).hom (N.map (f ≫ g)).hom :=
      ⟨by ext; simp⟩
    refine (ActionCategory.map_congr rfl ?_).trans (ActionCategory.map_comp _ _ _).symm
    intro q
    induction q using QuotientGroup.induction_on
    rw [MulActionHom.comp_apply]
    simp

@[simp]
theorem cosetActionGroupoid_obj (X : D) :
    letI := MulAction.compHom (G.obj X ⧸ (j.app X).hom.range) (i.app X).hom
    (cosetActionGroupoid i j).obj X =
      Grpd.of (ActionCategory (N.obj X) (G.obj X ⧸ (j.app X).hom.range)) := (rfl)

@[simp]
theorem cosetActionGroupoid_map {X Y : D} (f : X ⟶ Y) :
    letI := MulAction.compHom (G.obj X ⧸ (j.app X).hom.range) (i.app X).hom
    letI := MulAction.compHom (G.obj Y ⧸ (j.app Y).hom.range) (i.app Y).hom
    (cosetActionGroupoid i j).map f =
      ActionCategory.map _ ((N.map f).hom.mapCoset (G.map f).hom
        (fun n ↦ (ConcreteCategory.congr_hom (i.naturality f) n).symm)
        (MonoidHom.range_le_comap_range_of_comp_eq (f₀ := (M.map f).hom)
          (congrArg GrpCat.Hom.hom (j.naturality f).symm))) := (rfl)

/-- The natural comparison from double actions to actions on cosets. -/
def twoSidedToCoset : twoSidedActionGroupoid i j ⟶ cosetActionGroupoid i j where
  app X := by
    letI := MulAction.compHom (G.obj X ⧸ (j.app X).hom.range) (i.app X).hom
    exact ActionCategory.map _ ((i.app X).hom.twoSidedActToCoset (j.app X).hom)
  naturality X Y f :=
    (N.map f).hom.map_comp_map_twoSidedActToCoset (M.map f).hom (G.map f).hom
      (fun n ↦ (ConcreteCategory.congr_hom (i.naturality f) n).symm)
      fun m ↦ (ConcreteCategory.congr_hom (j.naturality f) m).symm

@[simp]
theorem twoSidedToCoset_app (X : D) :
    letI := MulAction.compHom (G.obj X ⧸ (j.app X).hom.range) (i.app X).hom
    (twoSidedToCoset i j).app X =
      ActionCategory.map _ ((i.app X).hom.twoSidedActToCoset (j.app X).hom) := (rfl)

end CategoryTheory.NatTrans
