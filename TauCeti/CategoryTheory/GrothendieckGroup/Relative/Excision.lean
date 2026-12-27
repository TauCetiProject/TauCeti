/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Retract
public import TauCeti.CategoryTheory.Functor.SummandDense
public import TauCeti.CategoryTheory.GrothendieckGroup.Relative
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

import TauCeti.CategoryTheory.GrothendieckGroup.Relative.StableIso

/-!
# Excision for the relative Grothendieck group of a functor

Consider a square of additive functors, commuting up to a natural isomorphism `e`:
```
C --F--> C'
|        |
T        T'
v        v
D --G--> D'
```
It induces a homomorphism `TauCeti.RelativeK0.map F G e : K₀(T) → K₀(T')` of relative Grothendieck
groups. This file proves that it is an isomorphism when the square behaves like the square of
categories of bundles attached to a relative homeomorphism of pairs:

* morphisms of `C` patch: the functor `CategoricalPullback.patchingFunctor e` from `C` to the
  categorical pullback of `G` and `T'` is fully faithful, so a morphism `P ⟶ Q` is the same thing
  as morphisms `T P ⟶ T Q` and `F P ⟶ F Q` that agree in `D'`;
* `T'` is full, as restriction of bundles to a closed subspace is;
* every object of `C'` is a direct summand of an object `F R`;
* idempotents split in `C`, for the surjectivity.

Objects are not assumed to patch. That those objects of the categorical pullback which matter do
come from `C` is part of the proof of surjectivity. Given an isomorphism `σ : T' A ≅ T' (F Q)` with
`A` a summand of `F R`, fullness of `T'` gives a second presentation of `A` as a summand, now of
`F (Q ⊞ R)`, whose inclusion and projection lie over `σ` and `σ⁻¹`. The resulting idempotent of
`F (Q ⊞ R)` lies over the projection of `T (Q ⊞ R)` to `T Q`, so it patches with that projection to
an idempotent of `Q ⊞ R`, and its image in `C` is the object sought.

## Main results

* `TauCeti.RelativeK0.map_injective_of_fullyFaithful_patchingFunctor`: the induced map is injective.
* `TauCeti.RelativeK0.map_surjective_of_fullyFaithful_patchingFunctor`: the induced map is
  surjective when idempotents split in `C`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, §2, for the
  relative group of a functor and excision for ideals of rings.
* J. Milnor, *Introduction to Algebraic K-Theory*, §2, for patching projective modules over a
  fibre square of rings, one of whose maps is surjective.
* M. Karoubi, *K-Theory: An Introduction*, Chapter II, §2, for the group of a functor and its
  excision property.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback

universe w w' v v' v'' v''' u u' u'' u'''

namespace RelativeK0

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  {C' : Type u''} [Category.{v''} C'] [Preadditive C']
  {D' : Type u'''} [Category.{v'''} D'] [Preadditive D']
  {T : C ⥤ D} {T' : C' ⥤ D'} [T'.Additive] {F : C ⥤ C'} {G : D ⥤ D'} {e : T ⋙ G ≅ F ⋙ T'}

/-- If `T'` is full and `A` is a retract of `F R`, then an isomorphism `σ : T' A ≅ T' (F Q)` lifts
to a presentation of `A` as a retract of `F (Q ⊞ R)`: its inclusion and retraction lie over `σ` and
`σ⁻¹`, through the first summand. -/
private theorem exists_retract_map_eq [F.Additive] [T'.Full] {A : C'} {Q R : C}
    (σ : T'.obj A ≅ T'.obj (F.obj Q)) (k : Retract A (F.obj R)) :
    ∃ l : Retract A (F.obj (Q ⊞ R)), T'.map l.i = σ.hom ≫ T'.map (F.map biprod.inl) ∧
      T'.map l.r = T'.map (F.map biprod.fst) ≫ σ.inv := by
  obtain ⟨s, hs⟩ := T'.map_surjective σ.hom
  obtain ⟨t, ht⟩ := T'.map_surjective σ.inv
  -- The defect `d` of `t` from being a retraction of `s` is corrected through `F R`.
  let d : A ⟶ A := 𝟙 A - s ≫ t
  have hd : T'.map d = 0 := by simp [d, hs, ht]
  let r : F.obj (Q ⊞ R) ⟶ A := F.map biprod.fst ≫ t ≫ (𝟙 A + d) + F.map biprod.snd ≫ k.r ≫ d
  have h₁ : F.map (biprod.inl : Q ⟶ Q ⊞ R) ≫ r = t ≫ (𝟙 A + d) := by
    simp [r, ← F.map_comp_assoc]
  have h₂ : F.map (biprod.inr : R ⟶ Q ⊞ R) ≫ r = k.r ≫ d := by
    simp [r, ← F.map_comp_assoc]
  have h₃ : s ≫ t = 𝟙 A - d := by simp [d]
  refine ⟨⟨s ≫ F.map biprod.inl + d ≫ k.i ≫ F.map biprod.inr, r, ?_⟩, by simp [hd, hs],
    by simp [r, hd, ht]⟩
  simp only [Preadditive.add_comp, Category.assoc, h₁, h₂, k.retract_assoc, h₃, reassoc_of% h₃,
    Preadditive.sub_comp, Preadditive.comp_add, Category.id_comp, Category.comp_id]
  abel

omit [Preadditive D] in
/-- **Lifting triples.** If morphisms of `C` patch, idempotents split in `C` and `T'` is full, then
a triple `(A, F Q, σ)` over `T'` with `A` a retract of some `F R` is isomorphic to the image of a
triple over `T`. -/
theorem exists_tripleMap_iso [F.Additive] [IsIdempotentComplete C] [T'.Full]
    (h : (patchingFunctor e).FullyFaithful) {A : C'} {Q R : C} (σ : T'.obj A ≅ T'.obj (F.obj Q))
    (k : Retract A (F.obj R)) :
    ∃ x : T ⊡ T, Nonempty ((tripleMap F G e).obj x ≅ ⟨A, F.obj Q, σ⟩) := by
  obtain ⟨⟨i, r, hir⟩, hi, hr⟩ := exists_retract_map_eq σ k
  -- The idempotent `r ≫ i` patches with a projection of `T (Q ⊞ R)`, and the result splits.
  have hri : G.map (T.map (biprod.fst ≫ biprod.inl)) ≫ e.hom.app (Q ⊞ R) =
      e.hom.app (Q ⊞ R) ≫ T'.map (r ≫ i) := by
    simpa [hi, hr] using e.hom.naturality (biprod.fst ≫ biprod.inl : Q ⊞ R ⟶ Q ⊞ R)
  obtain ⟨p, hp⟩ := h.map_surjective (X := Q ⊞ R) (Y := Q ⊞ R) ⟨_, r ≫ i, hri⟩
  have hpT : T.map p = T.map (biprod.fst ≫ biprod.inl) :=
    (patchingFunctor_map_fst e p).symm.trans (congrArg Hom.fst hp)
  have hpF : F.map p = r ≫ i :=
    (patchingFunctor_map_snd e p).symm.trans (congrArg Hom.snd hp)
  have hTp : T.map (p ≫ p) = T.map p := by rw [T.map_comp, hpT, ← T.map_comp]; simp
  have hFp : F.map (p ≫ p) = F.map p := by simp [hpF, reassoc_of% hir]
  obtain ⟨P, j, q, hjq, hqj⟩ := IsIdempotentComplete.idempotents_split _ p <|
    h.map_injective <| CategoricalPullback.hom_ext (by simpa only [patchingFunctor_map_fst])
      (by simpa only [patchingFunctor_map_snd])
  have hjpq : j ≫ p ≫ q = 𝟙 P := by rw [← hqj, Category.assoc, reassoc_of% hjq, hjq]
  -- The image of `p` is identified with `Q` over `D` and with `A` over `C'`.
  let α : T.obj P ≅ T.obj Q :=
    { hom := T.map (j ≫ biprod.fst)
      inv := T.map (biprod.inl ≫ q)
      hom_inv_id := by simpa [hpT] using congrArg T.map hjpq
      inv_hom_id := by
        rw [← T.map_comp, Category.assoc, reassoc_of% hqj, T.map_comp, T.map_comp, hpT,
          ← T.map_comp, ← T.map_comp]
        simp }
  let θ : F.obj P ≅ A :=
    { hom := F.map j ≫ r
      inv := i ≫ F.map q
      hom_inv_id := by simpa [hpF] using congrArg F.map hjpq
      inv_hom_id := by
        have : i ≫ F.map p ≫ r = 𝟙 A := by simp [hpF, hir]
        simpa [← hqj] using this }
  have hθ : T'.map θ.hom ≫ σ.hom =
      (e.inv.app P ≫ G.map α.hom ≫ e.hom.app Q) ≫ T'.map (𝟙 (F.obj Q)) := by
    simpa [θ, α, hr] using
      congrArg (e.inv.app P ≫ ·) (e.hom.naturality (j ≫ biprod.fst)).symm
  -- The isomorphism of the image triple is replaced as a term, because rewriting it leaves the
  -- image in the types of the composites, where the category laws no longer match. The next two
  -- proofs do the same.
  exact ⟨⟨P, Q, α⟩, ⟨mkIso θ (Iso.refl _) (hθ.trans
    congr($(tripleMap_obj_iso_hom F G e ⟨P, Q, α⟩) ≫ T'.map (𝟙 (F.obj Q))).symm)⟩⟩

variable [T.Additive] [EssentiallySmall.{w} C] [LocallySmall.{w} D]

omit [Preadditive C'] [Preadditive D'] [T'.Additive] in
/-- If morphisms of `C` patch, then a triple over `T` whose image over `T'` is isomorphic to an
identity triple has class zero in `K₀(T)`. -/
theorem of_eq_zero_of_tripleMap_iso (h : (patchingFunctor e).FullyFaithful) {x : T ⊡ T} {S : C'}
    (φ : (tripleMap F G e).obj x ≅ ⟨S, S, Iso.refl _⟩) : (of x : RelativeK0.{w} T) = 0 := by
  obtain ⟨P, Q, α⟩ := x
  obtain ⟨e₁, e₂, he⟩ : ∃ (e₁ : F.obj P ≅ S) (e₂ : F.obj Q ≅ S),
      T'.map e₁.hom = (e.inv.app P ≫ G.map α.hom ≫ e.hom.app Q) ≫ T'.map e₂.hom :=
    ⟨⟨φ.hom.fst, φ.inv.fst, congrArg Hom.fst φ.hom_inv_id, congrArg Hom.fst φ.inv_hom_id⟩,
      ⟨φ.hom.snd, φ.inv.snd, congrArg Hom.snd φ.hom_inv_id, congrArg Hom.snd φ.inv_hom_id⟩,
      ((Category.comp_id _).symm.trans φ.hom.w).trans
        congr($(tripleMap_obj_iso_hom F G e ⟨P, Q, α⟩) ≫ T'.map φ.hom.snd)⟩
  have hα : G.map α.hom ≫ e.hom.app Q = e.hom.app P ≫ T'.map (e₁ ≪≫ e₂.symm).hom := by simp [he]
  -- The isomorphism over `T'` patches with that of the triple to an isomorphism of `C`.
  let γ : P ≅ Q := h.preimageIso (mkIso α (e₁ ≪≫ e₂.symm) hα)
  have hγ : T.mapIso γ = α := Iso.ext <|
    (patchingFunctor_map_fst e γ.hom).symm.trans <| congrArg Hom.fst <| h.map_preimage _
  rw [← hγ, of_mapIso]

variable [HasBinaryBiproducts C'] [F.Additive] [EssentiallySmall.{w'} C'] [LocallySmall.{w'} D']
  [T'.Full] [F.IsSummandDense]

/-- **Excision, injectivity.** In a commuting square of additive functors, suppose that morphisms of
`C` patch, that `T'` is full and that every object of `C'` is a direct summand of an object in the
image of `F`. Then the induced map `K₀(T) → K₀(T')` is injective. -/
theorem map_injective_of_fullyFaithful_patchingFunctor [HasZeroObject C]
    (h : (patchingFunctor e).FullyFaithful) : Function.Injective (map.{w, w'} F G e) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  obtain ⟨x, rfl⟩ := exists_eq_of z
  rw [map_of, of_eq_zero_iff] at hz
  obtain ⟨S, S', ⟨f⟩⟩ := hz
  obtain ⟨S₂, R, ⟨g⟩⟩ := Functor.IsSummandDense.exists_biprod_iso F S
  have hg : T'.map g.inv ≫ 𝟙 (T'.obj (S ⊞ S₂)) =
      (e.inv.app R ≫ G.map (𝟙 (T.obj R)) ≫ e.hom.app R) ≫ T'.map g.inv := by simp
  -- Adding the identity triple of `R` makes the image triple isomorphic to an identity triple.
  let φ := tripleMapTripleBiprodIso F G e x ⟨R, R, Iso.refl _⟩ ≪≫
    tripleBiprodMapIso (Iso.refl _) (y' := ⟨S ⊞ S₂, S ⊞ S₂, Iso.refl _⟩)
      (mkIso g.symm g.symm (hg.trans
        congr($(tripleMap_obj_iso_hom F G e ⟨R, R, Iso.refl _⟩) ≫ T'.map g.inv).symm)) ≪≫
    (tripleBiprodReflAssoc _ S S₂).symm ≪≫ tripleBiprodMapIso f (Iso.refl _) ≪≫
    tripleBiprodReflIso S' S₂
  rw [← of_eq_zero_of_tripleMap_iso h φ, of_tripleBiprod, of_refl, add_zero]

/-- **Excision, surjectivity.** In a commuting square of additive functors, suppose that morphisms
of `C` patch, that idempotents split in `C`, that `T'` is full and that every object of `C'` is a
direct summand of an object in the image of `F`. Then the induced map `K₀(T) → K₀(T')` is
surjective. -/
theorem map_surjective_of_fullyFaithful_patchingFunctor [IsIdempotentComplete C]
    (h : (patchingFunctor e).FullyFaithful) : Function.Surjective (map.{w, w'} F G e) := by
  rw [← AddMonoidHom.range_eq_top, ← top_le_iff, ← closure_range_of (T := T'),
    AddSubgroup.closure_le]
  rintro _ ⟨⟨A, B, σ⟩, rfl⟩
  -- Add an identity triple so that the second object is in the image of `F`.
  obtain ⟨S, Q, ⟨g⟩⟩ := Functor.IsSummandDense.exists_biprod_iso F B
  obtain ⟨S', R, ⟨k⟩⟩ := Functor.IsSummandDense.exists_biprod_iso F (A ⊞ S)
  obtain ⟨x, ⟨f⟩⟩ := exists_tripleMap_iso h (Functor.mapBiprodIso σ
    (Iso.refl (T'.obj S)) ≪≫ T'.mapIso g)
      ((BinaryBiproduct.bicone (A ⊞ S) S').retract_left.trans (.ofIso k))
  exact ⟨of x, (map_of F G e x).trans ((of_congr f).trans (of_biprod_refl_trans_mapIso σ S g))⟩

end RelativeK0

end TauCeti
