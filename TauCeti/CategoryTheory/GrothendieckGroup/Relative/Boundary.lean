/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.CategoryTheory.Functor.SummandDense
public import TauCeti.CategoryTheory.GrothendieckGroup.BassK1
public import TauCeti.CategoryTheory.GrothendieckGroup.Relative

import TauCeti.CategoryTheory.GrothendieckGroup.Relative.StableIso
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Elementary
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# The boundary map `K₁ᴮ(D) → K₀(T)` of a summand-dense functor

Let `T : C ⥤ D` be a functor preserving zero morphisms and binary biproducts, such as an additive
functor between additive categories, and suppose that `T` is summand-dense: every object `X` of
`D` has a complement `Y` with `X ⊞ Y ≅ T P` for some object `P` of `C`. The boundary map
`TauCeti.RelativeK0.boundary T` goes from Bass's automorphism presentation `K₁ᴮ(D)` of `K₁` of
`D` (`TauCeti.BassK1`) to the relative Grothendieck group `K₀(T)` (`TauCeti.RelativeK0`). It sends
the class of an automorphism `α` of `X` to the class of the triple `(P, e⁻¹ (α ⊞ 1_Y) e, P)`: the
automorphism `α ⊞ 1_Y` transported to `T P` along an isomorphism `e : X ⊞ Y ≅ T P`
(`TauCeti.RelativeK0.boundary_of`).

This class depends neither on `Y`, `P` nor `e`. By the composition relation, conjugating the
automorphism of a triple `(P, β, P)` by an isomorphism `T P ≅ T Q`, which need not come from `C`,
does not change its class (`TauCeti.RelativeK0.of_conjugate`), and two choices `X ⊞ Y ≅ T P` and
`X ⊞ Y' ≅ T P'` are compared on `T (P ⊞ P') ≅ (X ⊞ Y) ⊞ (X ⊞ Y')` through the automorphism
exchanging the two copies of `X`.

Fullness of `T` is used neither for this nor for exactness at `K₀(T)`: if a triple `(P, α, Q)` has
difference `[P] - [Q] = 0`, then `P ⊞ S ≅ Q ⊞ S` for some `S`, and after adding the identity
triple `(S, 1, S)` and composing with the image of this isomorphism it becomes a triple
`(R, β, R)`, the boundary of the class of `β`. For a full additive functor the sequence is also
exact at `K₁ᴮ(D)`: if the boundary of `[X, α]` vanishes, the zero-class criterion
`TauCeti.RelativeK0.of_eq_zero_iff` exhibits `α ⊞ 1_Y`, after stabilization and transport, as the
image of an automorphism of `C`. Together with `TauCeti.RelativeK0.exact_toSplitK0_splitK0Map`,
the sequence

```text
K₁ᴮ(C) ──▶ K₁ᴮ(D) ──δ──▶ K₀(T) ──[P, α, Q] ↦ [P] - [Q]──▶ K₀(C) ──▶ K₀(D)
```

is exact at `K₀(T)` and `K₀(C)` for every summand-dense `T` out of a category with a zero object,
and at `K₁ᴮ(D)` for every full additive summand-dense `T`. Extension of scalars along a ring
homomorphism, on finitely generated projective modules, is summand-dense
(`RingHom.isSummandDense_finiteProjectiveModulesExtendScalars`) and, along a surjective one, full
(`RingHom.full_finiteProjectiveModulesExtendScalars`). For the base change `P ↦ P ⊗_R R/I` of
right modules along the quotient by a two-sided ideal, `K₀(T)` is the relative group `K₀(R, I)`
and the sequence is exact at its three interior terms.

## Main definitions

* `TauCeti.RelativeK0.boundary T`: the boundary map `K₁ᴮ(D) → K₀(T)` of a summand-dense functor.

## Main results

* `TauCeti.RelativeK0.boundary_of`: the boundary of `[X, α]` is the class of
  `(P, e⁻¹ (α ⊞ 1_Y) e, P)` for every complement `Y` and every isomorphism `e : X ⊞ Y ≅ T P`.
* `TauCeti.RelativeK0.boundary_of_obj`: the boundary of the class of an automorphism `β` of `T P`
  is the class of `(P, β, P)`.
* `TauCeti.RelativeK0.map_comp_boundary`: the boundary maps are natural in commuting squares of
  summand-dense functors.
* `TauCeti.RelativeK0.exact_boundary_toSplitK0`: the sequence `K₁ᴮ(D) → K₀(T) → K₀(C)` is exact
  at `K₀(T)`.
* `TauCeti.RelativeK0.exact_bassK1Map_boundary`: for a full additive `T`, the sequence
  `K₁ᴮ(C) → K₁ᴮ(D) → K₀(T)` is exact at `K₁ᴮ(D)`.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II,
  Definition 2.10, (2.10.2) and Exercise 2.17 (the relative group of a cofinal functor and its
  exact sequence).
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback

universe w w' v v' v'' v''' u u' u'' u'''

namespace RelativeK0

section Boundary

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]
  {T : C ⥤ D} [T.PreservesZeroMorphisms] [PreservesBiproductsOfShape WalkingPair T]
  [EssentiallySmall.{w} C] [LocallySmall.{w} D]

/-- The class of the triple `(P, e⁻¹ β e, P)`: the automorphism `β` of `W` transported to `T P`
along `e : W ≅ T P`. -/
private noncomputable def autClass {W : D} {P : C} (e : W ≅ T.obj P) (β : W ≅ W) :
    RelativeK0.{w} T :=
  of ⟨P, P, e.symm ≪≫ β ≪≫ e⟩

/-- Automorphisms intertwined by an isomorphism of `D` have the same transported class, whatever
the transports. -/
private lemma autClass_congr {W W' : D} {P P' : C} (e : W ≅ T.obj P) (e' : W' ≅ T.obj P')
    {β : W ≅ W} {β' : W' ≅ W'} (f : W ≅ W') (h : β.hom ≫ f.hom = f.hom ≫ β'.hom) :
    autClass.{w} e β = autClass e' β' := by
  have he : e'.symm ≪≫ β' ≪≫ e' =
      (e.symm ≪≫ f ≪≫ e').symm ≪≫ (e.symm ≪≫ β ≪≫ e) ≪≫ (e.symm ≪≫ f ≪≫ e') := by
    ext
    simp [reassoc_of% h]
  simp only [autClass]
  rw [he, of_conjugate]

/-- The identity of `W` has transported class zero. -/
private lemma autClass_refl {W : D} {P : C} (e : W ≅ T.obj P) :
    autClass.{w} e (Iso.refl W) = 0 := by
  simp [autClass]

/-- Transported classes are additive under composition of automorphisms. -/
private lemma autClass_trans {W : D} {P : C} (e : W ≅ T.obj P) (β β' : W ≅ W) :
    autClass.{w} e (β ≪≫ β') = autClass e β + autClass e β' := by
  have he : e.symm ≪≫ (β ≪≫ β') ≪≫ e = (e.symm ≪≫ β ≪≫ e) ≪≫ (e.symm ≪≫ β' ≪≫ e) := by
    ext
    simp
  simp only [autClass]
  rw [he, of_trans]

variable [HasBinaryBiproducts D]

/-- A direct sum of transported automorphisms is transported along the direct sum of the
transports. -/
private lemma autClass_biprod {W W' : D} {P P' : C} (e : W ≅ T.obj P) (e' : W' ≅ T.obj P')
    (β : W ≅ W) (β' : W' ≅ W') :
    autClass.{w} (biprod.mapIso e e' ≪≫ (T.mapBiprod P P').symm) (biprod.mapIso β β') =
      autClass e β + autClass e' β' := by
  rw [autClass_congr _ (T.mapBiprod P P').symm (β := biprod.mapIso β β')
    (β' := biprod.mapIso (e.symm ≪≫ β ≪≫ e) (e'.symm ≪≫ β' ≪≫ e')) (biprod.mapIso e e')
    (by ext <;> simp)]
  simp only [autClass, Iso.symm_symm_eq]
  -- The triple on the left is the direct sum of the two triples on the right, by the definition
  -- of `tripleBiprod`.
  exact of_tripleBiprod ⟨P, P, e.symm ≪≫ β ≪≫ e⟩ ⟨P', P', e'.symm ≪≫ β' ≪≫ e'⟩

/-- The transported class of `α ⊞ 1` does not depend on the complement: two complements are
compared on `(X ⊞ Y) ⊞ (X ⊞ Y')` through the automorphism exchanging the two copies of `X`. -/
private lemma autClass_biprodMapIso_refl {X Y Y' : D} {P P' : C} (e : X ⊞ Y ≅ T.obj P)
    (e' : X ⊞ Y' ≅ T.obj P') (α : X ≅ X) :
    autClass.{w} e (biprod.mapIso α (Iso.refl Y)) =
      autClass e' (biprod.mapIso α (Iso.refl Y')) := by
  have h := autClass_congr.{w} (biprod.mapIso e e' ≪≫ (T.mapBiprod P P').symm)
    (biprod.mapIso e e' ≪≫ (T.mapBiprod P P').symm)
    (β := biprod.mapIso (biprod.mapIso α (Iso.refl Y)) (Iso.refl (X ⊞ Y')))
    (β' := biprod.mapIso (Iso.refl (X ⊞ Y)) (biprod.mapIso α (Iso.refl Y')))
    (biprodFourMiddleIso X Y X Y' ≪≫ biprod.mapIso (biprod.braiding X X) (Iso.refl _) ≪≫
      biprodFourMiddleIso X X Y Y') (by ext <;> simp)
  rwa [autClass_biprod, autClass_biprod, autClass_refl, autClass_refl, add_zero, zero_add] at h

variable (T) [T.IsSummandDense]

/-- The boundary of the class of `α`, computed through a chosen complement. -/
private noncomputable def boundaryAux {X : D} (α : X ≅ X) : RelativeK0.{w} T :=
  autClass (Functor.IsSummandDense.exists_biprod_iso T X).choose_spec.choose_spec.some
    (biprod.mapIso α (Iso.refl _))

variable {T}

/-- The boundary of the class of `α` may be computed through any complement. -/
private lemma boundaryAux_eq {X Y : D} {P : C} (e : X ⊞ Y ≅ T.obj P) (α : X ≅ X) :
    boundaryAux.{w} T α = autClass e (biprod.mapIso α (Iso.refl Y)) :=
  autClass_biprodMapIso_refl _ e α

/-- Automorphisms intertwined by an isomorphism have the same boundary. -/
private lemma boundaryAux_congr {X Z : D} (a : X ≅ X) (b : Z ≅ Z) (f : X ≅ Z)
    (h : a.hom ≫ f.hom = f.hom ≫ b.hom) : boundaryAux.{w} T a = boundaryAux T b := by
  obtain ⟨Y, P, ⟨e⟩⟩ := Functor.IsSummandDense.exists_biprod_iso T X
  rw [boundaryAux_eq e, boundaryAux_eq (biprod.mapIso f.symm (Iso.refl Y) ≪≫ e)]
  exact autClass_congr _ _ (biprod.mapIso f (Iso.refl Y)) (by ext <;> simp [reassoc_of% h])

/-- The boundary is additive under composition of automorphisms. -/
private lemma boundaryAux_trans {X : D} (a b : X ≅ X) :
    boundaryAux.{w} T (a ≪≫ b) = boundaryAux T a + boundaryAux T b := by
  obtain ⟨Y, P, ⟨e⟩⟩ := Functor.IsSummandDense.exists_biprod_iso T X
  rw [boundaryAux_eq e, boundaryAux_eq e, boundaryAux_eq e, ← autClass_trans]
  exact autClass_congr _ _ (Iso.refl _) (by ext <;> simp)

/-- The boundary is additive under direct sums of automorphisms. -/
private lemma boundaryAux_biprod {X Z : D} (a : X ≅ X) (b : Z ≅ Z) :
    boundaryAux.{w} T (biprod.mapIso a b) = boundaryAux T a + boundaryAux T b := by
  obtain ⟨Y, P, ⟨e⟩⟩ := Functor.IsSummandDense.exists_biprod_iso T X
  obtain ⟨Y', P', ⟨e'⟩⟩ := Functor.IsSummandDense.exists_biprod_iso T Z
  rw [boundaryAux_eq (biprodFourMiddleIso X Z Y Y' ≪≫ biprod.mapIso e e' ≪≫
    (T.mapBiprod P P').symm), boundaryAux_eq e, boundaryAux_eq e', ← autClass_biprod]
  exact autClass_congr _ _ (biprodFourMiddleIso X Z Y Y') (by ext <;> simp)

variable (T) in
/-- **The boundary map** `δ : K₁ᴮ(D) → K₀(T)` of a summand-dense functor `T`. For an automorphism
`α` of `X`, a complement `Y` and an isomorphism `e : X ⊞ Y ≅ T P`, it sends the class of `α` to
the class of the triple `(P, e⁻¹ (α ⊞ 1_Y) e, P)`, which depends neither on `Y`, `P` nor `e`
(`TauCeti.RelativeK0.boundary_of`). -/
noncomputable def boundary : BassK1 D →+ RelativeK0.{w} T :=
  BassK1.lift (boundaryAux T) boundaryAux_congr boundaryAux_trans boundaryAux_biprod

/-- **The boundary of an automorphism class**: for every complement `Y` of `X` and every
isomorphism `e : X ⊞ Y ≅ T P`, the boundary of the class of `α` is the class of the triple
`(P, e⁻¹ (α ⊞ 1_Y) e, P)`. -/
theorem boundary_of {X Y : D} {P : C} (e : X ⊞ Y ≅ T.obj P) (α : X ≅ X) :
    boundary.{w} T (BassK1.of α) = of ⟨P, P, e.symm ≪≫ biprod.mapIso α (Iso.refl Y) ≪≫ e⟩ := by
  rw [boundary, BassK1.lift_of, boundaryAux_eq e, autClass]

/-- The boundary of the class of an automorphism `β` of `T P` is the class of the triple
`(P, β, P)`. -/
@[simp]
theorem boundary_of_obj {P : C} (β : T.obj P ≅ T.obj P) :
    boundary.{w} T (BassK1.of β) = of ⟨P, P, β⟩ := by
  rw [boundary_of (T.mapBiprod P P).symm, Iso.symm_symm_eq, of_biprod_refl]

variable (T)

/-- The composite `K₁ᴮ(D) → K₀(T) → K₀(C)` of the boundary map with the difference map
vanishes. -/
theorem toSplitK0_comp_boundary_eq_zero : (toSplitK0 T).comp (boundary.{w} T) = 0 :=
  BassK1.hom_ext fun {X} α ↦ by
    obtain ⟨Y, P, ⟨e⟩⟩ := Functor.IsSummandDense.exists_biprod_iso T X
    simp [boundary_of e]

/-- The difference `[P] - [Q]` of a boundary vanishes in `K₀(C)`. -/
@[simp]
lemma toSplitK0_boundary_eq_zero (z : BassK1 D) : toSplitK0 T (boundary.{w} T z) = 0 :=
  DFunLike.congr_fun (toSplitK0_comp_boundary_eq_zero T) z

/-- The composite `K₁ᴮ(C) → K₁ᴮ(D) → K₀(T)` of the map induced by `T` with the boundary map
vanishes: the boundary of the image of an automorphism `γ` of `P` is the class of `(P, T γ, P)`. -/
theorem boundary_comp_bassK1Map_eq_zero : (boundary.{w} T).comp (BassK1.map T) = 0 :=
  BassK1.hom_ext fun _ ↦ by simp

/-- The boundary of the image of a class of `K₁ᴮ(C)` vanishes. -/
@[simp]
lemma boundary_bassK1Map_eq_zero (z : BassK1 C) : boundary.{w} T (BassK1.map T z) = 0 :=
  DFunLike.congr_fun (boundary_comp_bassK1Map_eq_zero T) z

/-- **Exactness of `K₁ᴮ(D) → K₀(T) → K₀(C)` at `K₀(T)`** for a summand-dense functor `T`: an
element of `K₀(T)` has zero difference in `K₀(C)` exactly when it is a boundary. -/
theorem exact_boundary_toSplitK0 [HasZeroObject C] :
    Function.Exact (boundary.{w} T) (toSplitK0 T) := by
  intro z
  refine ⟨fun hz ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ toSplitK0_boundary_eq_zero T y⟩
  obtain ⟨⟨P, Q, α⟩, rfl⟩ := exists_eq_of z
  simp only [toSplitK0_of, sub_eq_zero] at hz
  obtain ⟨S, ⟨g⟩⟩ := SplitK0.of_eq_of_iff.1 hz
  -- After adding `(S, 1, S)` and composing with `T g⁻¹`, the triple is an automorphism triple.
  refine ⟨BassK1.of ((T.mapBiprod P S ≪≫ biprod.mapIso α (Iso.refl _) ≪≫
    (T.mapBiprod Q S).symm) ≪≫ T.mapIso g.symm), ?_⟩
  rw [boundary_of_obj, of_trans, of_mapIso, add_zero, of_biprod_refl]

end Boundary

section Full

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasBinaryBiproducts D]
  (T : C ⥤ D) [T.Additive] [T.Full] [T.IsSummandDense]
  [EssentiallySmall.{w} C] [LocallySmall.{w} D]

/-- **Exactness of `K₁ᴮ(C) → K₁ᴮ(D) → K₀(T)` at `K₁ᴮ(D)`** for a full additive summand-dense
functor `T`: a class in `K₁ᴮ(D)` has zero boundary exactly when it is the image of a class in
`K₁ᴮ(C)`. -/
theorem exact_bassK1Map_boundary : Function.Exact (BassK1.map T) (boundary.{w} T) := by
  intro z
  refine ⟨fun hz ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ boundary_bassK1Map_eq_zero T y⟩
  rcases isEmpty_or_nonempty D with hD | hD
  · -- Without objects the Bass group is zero.
    refine ⟨0, ?_⟩
    have h : AddMonoidHom.id (BassK1 D) = 0 := BassK1.hom_ext fun {X} _ ↦ (IsEmpty.false X).elim
    rw [map_zero, ← AddMonoidHom.id_apply (BassK1 D) z, h, AddMonoidHom.zero_apply]
  obtain ⟨X, α, rfl⟩ := BassK1.exists_eq_of z
  obtain ⟨Y, P, ⟨e⟩⟩ := Functor.IsSummandDense.exists_biprod_iso T X
  rw [boundary_of e, of_eq_zero_iff] at hz
  obtain ⟨S, S', ⟨φ⟩⟩ := hz
  -- The source of `φ` is the direct sum `(P, γ, P) ⊞ (S, 1, S)` of triples, where
  -- `γ = e⁻¹ (α ⊞ 1) e`; unfolding `tripleBiprod` writes it as `(P ⊞ S, γ', P ⊞ S)`, where `γ'` is
  -- `γ ⊞ 1` read through `T (P ⊞ S) ≅ T P ⊞ T S`.
  dsimp only [tripleBiprod] at φ
  -- The components `f` and `g` of `φ` are isomorphisms `P ⊞ S ≅ S'`, and the compatibility square
  -- of `φ` says `T f = γ' ≫ T g`.
  let f : P ⊞ S ≅ S' := asIso φ.hom.fst
  let g : P ⊞ S ≅ S' := asIso φ.hom.snd
  let γ := e.symm ≪≫ biprod.mapIso α (Iso.refl Y) ≪≫ e
  have hφ : T.mapIso f = (T.mapBiprod P S ≪≫ biprod.mapIso γ (Iso.refl _) ≪≫
      (T.mapBiprod P S).symm) ≪≫ T.mapIso g := by
    simpa only [Iso.trans_refl] using mapIso_asIso_fst_trans_iso φ.hom
  refine ⟨BassK1.of (g.symm ≪≫ f), ?_⟩
  rw [BassK1.map_of, Functor.mapIso_trans, hφ, Functor.mapIso_symm, BassK1.of_conjugate]
  refine (BassK1.of_congr (T.mapBiprod P S) (b := biprod.mapIso γ (Iso.refl _))
    (by simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id])).trans ?_
  simp [γ]

end Full

section Naturality

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] [HasBinaryBiproducts D]
  {C' : Type u''} [Category.{v''} C'] [HasZeroMorphisms C'] [HasBinaryBiproducts C']
  {D' : Type u'''} [Category.{v'''} D'] [HasZeroMorphisms D'] [HasBinaryBiproducts D']
  {T : C ⥤ D} [T.PreservesZeroMorphisms] [PreservesBiproductsOfShape WalkingPair T]
  [T.IsSummandDense]
  {T' : C' ⥤ D'} [T'.PreservesZeroMorphisms] [PreservesBiproductsOfShape WalkingPair T']
  [T'.IsSummandDense]
  (F : C ⥤ C') [F.PreservesZeroMorphisms] [PreservesBiproductsOfShape WalkingPair F]
  (G : D ⥤ D') [G.PreservesZeroMorphisms] [PreservesBinaryBiproducts G]
  (e : T ⋙ G ≅ F ⋙ T')
  [EssentiallySmall.{w} C] [LocallySmall.{w} D] [EssentiallySmall.{w'} C'] [LocallySmall.{w'} D']

/-- **Naturality of the boundary map**: for summand-dense functors `T` and `T'` and a square
`e : T ⋙ G ≅ F ⋙ T'`, the map `K₀(T) → K₀(T')` induced by the square, composed with the boundary
map of `T`, is the boundary map of `T'` composed with the map `K₁ᴮ(D) → K₁ᴮ(D')` induced by `G`. -/
theorem map_comp_boundary :
    (map F G e).comp (boundary.{w} T) = (boundary.{w'} T').comp (BassK1.map G) :=
  BassK1.hom_ext fun {X} α ↦ by
    obtain ⟨Y, P, ⟨ε⟩⟩ := Functor.IsSummandDense.exists_biprod_iso T X
    have h := autClass_congr.{w'} (T := T') (e.app P)
      ((G.mapBiprod X Y).symm ≪≫ G.mapIso ε ≪≫ e.app P)
      (β := G.mapIso (ε.symm ≪≫ biprod.mapIso α (Iso.refl Y) ≪≫ ε))
      (β' := biprod.mapIso (G.mapIso α) (Iso.refl (G.obj Y)))
      (G.mapIso ε.symm ≪≫ G.mapBiprod X Y) (by ext <;> simp [← Functor.map_comp])
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, boundary_of ε, map_of_mk,
      BassK1.map_of, boundary_of.{w'} (T := T') ((G.mapBiprod X Y).symm ≪≫ G.mapIso ε ≪≫ e.app P)]
    simp only [autClass] at h
    exact h

/-- The boundary maps are natural in commuting squares, evaluated at a class of `K₁ᴮ(D)`. -/
@[simp]
lemma map_boundary (z : BassK1 D) :
    map F G e (boundary.{w} T z) = boundary.{w'} T' (BassK1.map G z) :=
  DFunLike.congr_fun (map_comp_boundary F G e) z

end Naturality

end RelativeK0

end TauCeti
