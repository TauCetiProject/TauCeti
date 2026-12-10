/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Relative.Boundary

import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The kernel of the boundary map without fullness

Let `T : C ⥤ D` be a functor preserving zero morphisms and binary biproducts, such as an additive
functor between additive categories, and let `K₀(T)` be its relative group (`TauCeti.RelativeK0`).
This file proves that for every summand-dense `T` the sequence

```text
K₁ᴮ(C) ──▶ K₁ᴮ(D) ──δ──▶ K₀(T)
```

is exact at `K₁ᴮ(D)` (`TauCeti.RelativeK0.exact_bassK1Map_boundary`), where `δ` is the boundary
map `TauCeti.RelativeK0.boundary`. Together with `TauCeti.RelativeK0.exact_boundary_toSplitK0` and
`TauCeti.RelativeK0.exact_toSplitK0_splitK0Map`, the sequence
`K₁ᴮ(C) → K₁ᴮ(D) → K₀(T) → K₀(C) → K₀(D)` is then exact at its three interior terms for every
summand-dense `T` out of a category with a zero object. No fullness of `T` is assumed.

The input is a criterion for a triple to have class zero
(`TauCeti.RelativeK0.of_eq_zero_iff_exists_bassK1_mem_range`): `(P, α, Q)` has class zero in
`K₀(T)` iff, after adding an identity triple `(S, 1, S)`, there is an isomorphism
`g : Q ⊞ S ≅ P ⊞ S` of `C` such that the automorphism `T g ∘ (α ⊞ 1)` of `T (P ⊞ S)` has a class
in `K₁ᴮ(D)` which comes from `K₁ᴮ(C)`. For a full `T` the stronger stable isomorphism criterion
`TauCeti.RelativeK0.of_eq_zero_iff` holds, but without fullness it fails: for base change from
finitely generated free `ℤ`-modules to `ℚ`-modules, the triple `(ℤ², diag(2, 1/2), ℤ²)` has class
zero without being stably isomorphic to an identity triple. The criterion accepts it with `S = 0`
and `g = 1`: the automorphism `diag(2, 1/2)` of `ℚ²` has determinant one, so its class in `K₁ᴮ(D)`
is zero, since `K₁` of a field is detected by the determinant.

## Implementation notes

The criterion comes from an additive invariant of triples. Call two triples `x` and `y` related
when there are isomorphisms `u : x.fst ≅ y.fst` and `v : x.snd ≅ y.snd` in `C` whose square with
the isomorphisms of the triples commutes up to an automorphism of `T x.fst`, the *defect*
`T u⁻¹ ∘ y⁻¹ ∘ T v ∘ x`, whose class in `K₁ᴮ(D)` comes from `K₁ᴮ(C)`. When the square commutes the
triples are isomorphic, and stabilizing this relation by identity triples gives stable isomorphism
up to defect. Its classes form an abelian group under direct sum, as the stable isomorphism
classes of `TauCeti.RelativeK0.of_eq_of_iff` do. Unlike those, they satisfy the composition
relation without fullness: `(P, α, Q) ⊞ (Q, β, S)` and `(P, β ∘ α, S) ⊞ (Q, 1, Q)` are related by
the identity of `P ⊞ Q` and the braiding `Q ⊞ S ≅ S ⊞ Q`, with defect the automorphism
`[[0, α⁻¹], [α, 0]]` of `T P ⊞ T Q`. Transporting it along `α ⊞ 1` gives the braiding of
`T Q ⊞ T Q`, the image of the braiding of `Q ⊞ Q`. The universal property of `K₀(T)` then maps a
triple of class zero to the class of an identity triple.

## Main results

* `TauCeti.RelativeK0.of_eq_zero_iff_exists_bassK1_mem_range`: the zero criterion for `K₀(T)`.
* `TauCeti.RelativeK0.exact_bassK1Map_boundary`: for summand-dense `T`, the sequence
  `K₁ᴮ(C) → K₁ᴮ(D) → K₀(T)` is exact at `K₁ᴮ(D)`.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II,
  Definition 2.10, (2.10.2) and Exercise 2.17 (the relative group of a cofinal functor and its
  exact sequence).
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback

universe w v v' u u'

namespace RelativeK0

section Defect

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] [HasBinaryBiproducts D]
  {T : C ⥤ D} [T.PreservesZeroMorphisms] [PreservesBiproductsOfShape WalkingPair T]

/-- The defect of a pair of isomorphisms `u : x.fst ≅ y.fst` and `v : x.snd ≅ y.snd` between the
ends of two triples: the automorphism `T u⁻¹ ∘ y⁻¹ ∘ T v ∘ x` of `T x.fst`, which is the identity
exactly when `(u, v)` is an isomorphism of triples. -/
private noncomputable def defect {x y : T ⊡ T} (u : x.fst ≅ y.fst) (v : x.snd ≅ y.snd) :
    T.obj x.fst ≅ T.obj x.fst :=
  x.iso ≪≫ T.mapIso v ≪≫ y.iso.symm ≪≫ T.mapIso u.symm

/-- Two triples are related when isomorphisms of their ends have a defect whose class in `K₁ᴮ(D)`
comes from `K₁ᴮ(C)`. -/
private def DefectIso (x y : T ⊡ T) : Prop :=
  ∃ (u : x.fst ≅ y.fst) (v : x.snd ≅ y.snd), BassK1.of (defect u v) ∈ (BassK1.map T).range

/-- Isomorphic triples are related, with trivial defect. -/
private lemma defectIso_of_iso {x y : T ⊡ T} (e : x ≅ y) : DefectIso x y := by
  let u : x.fst ≅ y.fst := ⟨e.hom.fst, e.inv.fst, by simp [← comp_fst], by simp [← comp_fst]⟩
  let v : x.snd ≅ y.snd := ⟨e.hom.snd, e.inv.snd, by simp [← comp_snd], by simp [← comp_snd]⟩
  refine ⟨u, v, ?_⟩
  have h : defect u v = Iso.refl _ := by
    ext
    simp [defect, u, v, ← T.map_comp, ← comp_fst]
  rw [h, BassK1.of_refl]
  exact zero_mem _

private lemma DefectIso.symm {x y : T ⊡ T} : DefectIso x y → DefectIso y x
  | ⟨u, v, h⟩ => by
    refine ⟨u.symm, v.symm, ?_⟩
    have he : defect u.symm v.symm = (T.mapIso u).symm ≪≫ (defect u v).symm ≪≫ T.mapIso u := by
      ext
      simp [defect]
    rw [he, BassK1.of_conjugate, BassK1.of_symm]
    exact neg_mem h

private lemma DefectIso.trans {x y z : T ⊡ T} : DefectIso x y → DefectIso y z → DefectIso x z
  | ⟨u, v, h⟩, ⟨u', v', h'⟩ => by
    refine ⟨u ≪≫ u', v ≪≫ v', ?_⟩
    have he : defect (u ≪≫ u') (v ≪≫ v') =
        defect u v ≪≫ (T.mapIso u.symm).symm ≪≫ defect u' v' ≪≫ T.mapIso u.symm := by
      ext
      simp [defect]
    rw [he, BassK1.of_trans, BassK1.of_conjugate]
    exact add_mem h h'

/-- The relation is compatible with direct sums of triples: the defect of a direct sum is the
direct sum of the defects. -/
private lemma DefectIso.tripleBiprod {x x' y y' : T ⊡ T} :
    DefectIso x x' → DefectIso y y' →
      DefectIso (RelativeK0.tripleBiprod T x y) (RelativeK0.tripleBiprod T x' y')
  | ⟨u, v, h⟩, ⟨u', v', h'⟩ => by
    have := preservesBinaryBiproducts_of_preservesBiproducts T
    refine ⟨biprod.mapIso u u', biprod.mapIso v v', ?_⟩
    have hc : BassK1.of (defect (x := RelativeK0.tripleBiprod T x y)
        (y := RelativeK0.tripleBiprod T x' y')
        (biprod.mapIso u u') (biprod.mapIso v v')) =
          BassK1.of (biprod.mapIso (defect u v) (defect u' v')) := by
      refine BassK1.of_congr (T.mapBiprod x.fst y.fst) ?_
      dsimp only [defect, RelativeK0.tripleBiprod]
      have hf {A B A' B' : C} (f : A ⟶ A') (g : B ⟶ B') :
          T.map (biprod.map f g) ≫ T.map biprod.fst = T.map biprod.fst ≫ T.map f := by
        rw [← T.map_comp, ← T.map_comp, biprod.map_fst]
      have hs {A B A' B' : C} (f : A ⟶ A') (g : B ⟶ B') :
          T.map (biprod.map f g) ≫ T.map biprod.snd = T.map biprod.snd ≫ T.map g := by
        rw [← T.map_comp, ← T.map_comp, biprod.map_snd]
      apply biprod.hom_ext <;>
        simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Functor.mapIso_hom,
          biprod.mapIso_hom, biprod.mapIso_inv, Iso.symm_inv, Category.assoc, Functor.mapBiprod_hom,
          biprod.lift_fst, biprod.lift_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc, hf, hs,
          reassoc_of% hf, reassoc_of% hs, Functor.mapBiprod_inv_map_fst_assoc,
          Functor.mapBiprod_inv_map_snd_assoc, biprod.map_fst_assoc, biprod.map_snd_assoc,
          biprod.map_fst, biprod.map_snd]
    rw [hc, BassK1.of_mapIso]
    exact add_mem h h'

/-- **The composition relation up to defect.** The triples `(P, α, Q) ⊞ (Q, β, S)` and
`(P, β ∘ α, S) ⊞ (Q, 1, Q)` are related through the identity of `P ⊞ Q` and the braiding of
`Q ⊞ S`. The defect is the automorphism `[[0, α⁻¹], [α, 0]]` of `T P ⊞ T Q`, which is the
braiding of `T Q ⊞ T Q` transported along `α ⊞ 1`. -/
private lemma defectIso_trans {P Q S : C} (α : T.obj P ≅ T.obj Q) (β : T.obj Q ≅ T.obj S) :
    DefectIso (tripleBiprod T ⟨P, Q, α⟩ ⟨Q, S, β⟩)
      (tripleBiprod T ⟨P, S, α ≪≫ β⟩ ⟨Q, Q, Iso.refl _⟩) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts T
  refine ⟨Iso.refl _, biprod.braiding Q S, ?_⟩
  let e : T.obj (Q ⊞ Q) ≅ T.obj (P ⊞ Q) :=
    T.mapBiprod Q Q ≪≫ biprod.mapIso α.symm (Iso.refl _) ≪≫ (T.mapBiprod P Q).symm
  have he : defect (x := tripleBiprod T ⟨P, Q, α⟩ ⟨Q, S, β⟩)
      (y := tripleBiprod T ⟨P, S, α ≪≫ β⟩ ⟨Q, Q, Iso.refl _⟩) (Iso.refl _)
      (biprod.braiding Q S) = e.symm ≪≫ T.mapIso (biprod.braiding Q Q) ≪≫ e := by
    ext
    dsimp only [defect, RelativeK0.tripleBiprod, e]
    refine Functor.map_biprod_hom_ext ?_ ?_ <;>
      simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom,
        biprod.mapIso_hom, biprod.mapIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc,
        Functor.mapBiprod_hom, Functor.mapBiprod_inv_map_fst, Functor.mapBiprod_inv_map_snd,
        Functor.mapBiprod_inv_map_snd_assoc, biprod.map_fst, biprod.map_snd, biprod.map_snd_assoc,
        biprod.lift_fst, biprod.lift_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc,
        ← T.map_comp, ← T.map_comp_assoc, biprod.braiding_hom, T.map_id, Category.comp_id,
        Category.id_comp, Iso.hom_inv_id_assoc]
  rw [he]
  exact ⟨BassK1.of (biprod.braiding Q Q), (BassK1.map_of T _).trans (BassK1.of_conjugate e _).symm⟩

/-- Stable isomorphism up to defect: `x ⊞ (S, id, S)` and `y ⊞ (S', id, S')` are related for some
`S` and `S'`. -/
private def StablyDefectIso (x y : T ⊡ T) : Prop :=
  ∃ S S' : C,
    DefectIso (tripleBiprod T x ⟨S, S, Iso.refl _⟩) (tripleBiprod T y ⟨S', S', Iso.refl _⟩)

private lemma StablyDefectIso.symm {x y : T ⊡ T} : StablyDefectIso x y → StablyDefectIso y x
  | ⟨S, S', h⟩ => ⟨S', S, h.symm⟩

private lemma StablyDefectIso.trans {x y z : T ⊡ T} :
    StablyDefectIso x y → StablyDefectIso y z → StablyDefectIso x z
  | ⟨S₁, S₁', h₁⟩, ⟨S₂, S₂', h₂⟩ =>
    ⟨S₁ ⊞ S₂, S₂' ⊞ S₁',
      ((defectIso_of_iso (tripleBiprodReflAssoc x S₁ S₂).symm).trans
        (h₁.tripleBiprod (defectIso_of_iso (Iso.refl _)))).trans
      ((defectIso_of_iso (tripleBiprodReflSwap y S₁' S₂)).trans
        ((h₂.tripleBiprod (defectIso_of_iso (Iso.refl _))).trans
          (defectIso_of_iso (tripleBiprodReflAssoc z S₂' S₁'))))⟩

private lemma StablyDefectIso.tripleBiprod {x x' y y' : T ⊡ T} :
    StablyDefectIso x x' → StablyDefectIso y y' →
      StablyDefectIso (tripleBiprod T x y) (tripleBiprod T x' y')
  | ⟨S₁, S₁', h₁⟩, ⟨S₂, S₂', h₂⟩ =>
    ⟨S₁ ⊞ S₂, S₁' ⊞ S₂',
      (defectIso_of_iso (tripleBiprodMapIso (Iso.refl _) (tripleBiprodReflIso S₁ S₂).symm ≪≫
        tripleBiprodMiddleFour _ _ _ _)).trans
      ((h₁.tripleBiprod h₂).trans (defectIso_of_iso (tripleBiprodMiddleFour _ _ _ _ ≪≫
        tripleBiprodMapIso (Iso.refl _) (tripleBiprodReflIso S₁' S₂'))))⟩

private lemma stablyDefectIso_of_iso {x y : T ⊡ T} (e : x ≅ y) : StablyDefectIso x y :=
  ⟨x.fst, x.fst, defectIso_of_iso (tripleBiprodMapIso e (Iso.refl _))⟩

variable (T) in
/-- Stable isomorphism up to defect, as a setoid on triples. -/
private def defectSetoid : Setoid (T ⊡ T) where
  r := StablyDefectIso
  iseqv := ⟨fun x ↦ stablyDefectIso_of_iso (Iso.refl x), StablyDefectIso.symm,
    StablyDefectIso.trans⟩

variable (T) in
/-- The classes of triples up to stable isomorphism up to defect. -/
private def DefectClass : Type _ := Quotient (defectSetoid T)

/-- The class of a triple up to stable isomorphism up to defect. -/
private def DefectClass.mk (x : T ⊡ T) : DefectClass T := Quotient.mk (defectSetoid T) x

@[elab_as_elim]
private lemma DefectClass.induction_on {motive : DefectClass T → Prop} (a : DefectClass T)
    (mk : ∀ x, motive (DefectClass.mk x)) : motive a :=
  Quotient.inductionOn a mk

private lemma DefectClass.mk_eq_mk_iff {x y : T ⊡ T} :
    DefectClass.mk x = DefectClass.mk y ↔ StablyDefectIso x y :=
  Quotient.eq (r := defectSetoid T)

private lemma DefectClass.mk_eq_mk_of_iso {x y : T ⊡ T} (e : x ≅ y) :
    DefectClass.mk x = DefectClass.mk y :=
  DefectClass.mk_eq_mk_iff.2 (stablyDefectIso_of_iso e)

private noncomputable instance : Add (DefectClass T) :=
  ⟨Quotient.map₂ (tripleBiprod T) fun _ _ h₁ _ _ h₂ ↦ StablyDefectIso.tripleBiprod h₁ h₂⟩

private lemma DefectClass.mk_add_mk (x y : T ⊡ T) :
    DefectClass.mk x + DefectClass.mk y = DefectClass.mk (tripleBiprod T x y) := rfl

private lemma DefectClass.mk_tripleBiprod_refl (x : T ⊡ T) (S : C) :
    DefectClass.mk (tripleBiprod T x ⟨S, S, Iso.refl _⟩) = DefectClass.mk x :=
  DefectClass.mk_eq_mk_iff.2 ⟨S, S ⊞ S, defectIso_of_iso (tripleBiprodReflAssoc x S S)⟩

private noncomputable instance [Nonempty C] : Zero (DefectClass T) :=
  ⟨DefectClass.mk ⟨Classical.arbitrary C, _, Iso.refl _⟩⟩

private lemma DefectClass.mk_refl [Nonempty C] (S : C) :
    DefectClass.mk (T := T) ⟨S, S, Iso.refl _⟩ = 0 :=
  DefectClass.mk_eq_mk_iff.2 ⟨_, S, defectIso_of_iso (tripleBiprodComm _ _)⟩

/-- The composition relation holds for classes up to defect, without fullness. -/
private lemma DefectClass.mk_trans {P Q S : C} (α : T.obj P ≅ T.obj Q) (β : T.obj Q ≅ T.obj S) :
    DefectClass.mk (T := T) ⟨P, S, α ≪≫ β⟩ =
      DefectClass.mk ⟨P, Q, α⟩ + DefectClass.mk ⟨Q, S, β⟩ := by
  rw [DefectClass.mk_add_mk, ← DefectClass.mk_tripleBiprod_refl (T := T) ⟨P, S, α ≪≫ β⟩ Q]
  exact (DefectClass.mk_eq_mk_iff.2 ⟨P, P, ((defectIso_trans α β).tripleBiprod
    (defectIso_of_iso (Iso.refl _))).symm⟩)

private lemma DefectClass.exists_add_eq_zero [Nonempty C] (a : DefectClass T) :
    ∃ b, b + a = 0 := by
  induction a using DefectClass.induction_on with
  | mk x =>
    refine ⟨DefectClass.mk ⟨x.snd, x.fst, x.iso.symm⟩, ?_⟩
    rw [← DefectClass.mk_trans (T := T) (P := x.snd) (Q := x.fst) (S := x.snd), Iso.symm_self_id,
      DefectClass.mk_refl]

private noncomputable instance [Nonempty C] : Neg (DefectClass T) :=
  ⟨fun a ↦ (DefectClass.exists_add_eq_zero a).choose⟩

private noncomputable instance [Nonempty C] : AddCommGroup (DefectClass T) :=
  { AddGroup.ofLeftAxioms
      (fun a b c ↦ by
        induction a using DefectClass.induction_on
        induction b using DefectClass.induction_on
        induction c using DefectClass.induction_on
        exact DefectClass.mk_eq_mk_of_iso (tripleBiprodAssoc _ _ _))
      (fun a ↦ by
        induction a using DefectClass.induction_on with
        | mk x =>
          exact (DefectClass.mk_eq_mk_of_iso (tripleBiprodComm _ _)).trans
            (DefectClass.mk_tripleBiprod_refl x _))
      (fun a ↦ (DefectClass.exists_add_eq_zero a).choose_spec) with
    add_comm := fun a b ↦ by
      induction a using DefectClass.induction_on
      induction b using DefectClass.induction_on
      exact DefectClass.mk_eq_mk_of_iso (tripleBiprodComm _ _) }

variable (T) in
/-- The class of a triple up to stable isomorphism up to defect, as an additive invariant. -/
private noncomputable def defectClassInvariant [Nonempty C] :
    AdditiveInvariant T (DefectClass T) where
  obj := DefectClass.mk
  map_iso _ _ e := DefectClass.mk_eq_mk_of_iso e
  map_tripleBiprod x y := (DefectClass.mk_add_mk x y).symm
  map_trans α β := DefectClass.mk_trans α β

omit [HasBinaryBiproducts D] in
/-- The direct sum of two identity triples has the identity as its isomorphism. -/
private lemma tripleBiprod_refl_iso (A B : C) :
    (tripleBiprod T ⟨A, A, Iso.refl _⟩ ⟨B, B, Iso.refl _⟩).iso = Iso.refl _ := by
  have := preservesBinaryBiproducts_of_preservesBiproducts T
  have h : biprod.map (𝟙 (T.obj A)) (𝟙 (T.obj B)) = 𝟙 _ := biprod.hom_ext _ _ (by simp) (by simp)
  ext
  dsimp only [tripleBiprod]
  simp only [Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom, Iso.refl_hom, h, Category.id_comp,
    Iso.hom_inv_id]

end Defect

section Criterion

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] [HasBinaryBiproducts D]
  {T : C ⥤ D} [T.PreservesZeroMorphisms] [PreservesBiproductsOfShape WalkingPair T]
  [T.IsSummandDense] [EssentiallySmall.{w} C] [LocallySmall.{w} D]

/-- **The zero criterion for the relative group.** For a summand-dense functor `T`, a triple
`(P, α, Q)` has class zero in `K₀(T)` iff, for some object `S` of `C` and some isomorphism
`g : Q ⊞ S ≅ P ⊞ S` of `C`, the automorphism `T g ∘ (α ⊞ 1_S)` of `T (P ⊞ S)` has a class in
`K₁ᴮ(D)` which is the image of a class in `K₁ᴮ(C)`. Here `α ⊞ 1_S` is read through the
identifications `T (X ⊞ S) ≅ T X ⊞ T S`. -/
theorem of_eq_zero_iff_exists_bassK1_mem_range {P Q : C} (α : T.obj P ≅ T.obj Q) :
    (of ⟨P, Q, α⟩ : RelativeK0.{w} T) = 0 ↔ ∃ (S : C) (g : Q ⊞ S ≅ P ⊞ S),
      BassK1.of (T.mapBiprod P S ≪≫ biprod.mapIso α (Iso.refl _) ≪≫ (T.mapBiprod Q S).symm ≪≫
        T.mapIso g) ∈ (BassK1.map T).range := by
  refine ⟨fun h ↦ ?_, fun ⟨S, g, z, hz⟩ ↦ ?_⟩
  · have : Nonempty C := ⟨P⟩
    have h' : DefectClass.mk (T := T) ⟨P, Q, α⟩ = DefectClass.mk ⟨P, P, Iso.refl _⟩ := by
      rw [DefectClass.mk_refl]
      simpa [defectClassInvariant] using congrArg (lift (defectClassInvariant T)) h
    obtain ⟨S, S', u, v, hd⟩ := DefectClass.mk_eq_mk_iff.1 h'
    -- The ends of the two direct sums of triples are `P ⊞ S`, `Q ⊞ S` and `P ⊞ S'`.
    let u' : P ⊞ S ≅ P ⊞ S' := u
    let v' : Q ⊞ S ≅ P ⊞ S' := v
    refine ⟨S, v' ≪≫ u'.symm, ?_⟩
    -- The defect of `(u, v)` is `(α ⊞ 1_S)`, followed by `T v` and the return along `T u⁻¹`.
    have he : BassK1.of (T.mapBiprod P S ≪≫ biprod.mapIso α (Iso.refl _) ≪≫
        (T.mapBiprod Q S).symm ≪≫ T.mapIso (v' ≪≫ u'.symm)) = BassK1.of (defect u v) := by
      refine congrArg BassK1.of ?_
      rw [Functor.mapIso_trans, defect, tripleBiprod_refl_iso]
      ext
      dsimp only [tripleBiprod]
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, Category.id_comp, Category.assoc]
      -- The two sides differ only in writing `u` and `v` as `u'` and `v'`.
      rfl
    rw [he]
    exact hd
  · -- After adding `(S, 1, S)`, the isomorphism `T g` turns `(P, α, Q)` into the triple of an
    -- automorphism, whose class is the boundary of a class coming from `K₁ᴮ(C)`.
    have he : T.mapBiprod P S ≪≫ biprod.mapIso α (Iso.refl _) ≪≫ (T.mapBiprod Q S).symm =
        (T.mapBiprod P S ≪≫ biprod.mapIso α (Iso.refl _) ≪≫ (T.mapBiprod Q S).symm ≪≫
          T.mapIso g) ≪≫ T.mapIso g.symm := by
      ext
      simp
    rw [← of_biprod_refl α S, he, of_trans, of_mapIso, add_zero, ← boundary_of_obj, ← hz,
      boundary_bassK1Map_eq_zero]

variable (T) in
/-- **Exactness of `K₁ᴮ(C) → K₁ᴮ(D) → K₀(T)` at `K₁ᴮ(D)`** for a summand-dense functor `T`, which
need not be full: a class in `K₁ᴮ(D)` has zero boundary exactly when it is the image of a class in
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
  rw [boundary_of e, of_eq_zero_iff_exists_bassK1_mem_range] at hz
  obtain ⟨S, g, y, hy⟩ := hz
  refine ⟨y - BassK1.of g, ?_⟩
  have hc := BassK1.of_conjugate (T.mapBiprod P S).symm
    (biprod.mapIso (e.symm ≪≫ biprod.mapIso α (Iso.refl Y) ≪≫ e) (Iso.refl _))
  rw [Iso.symm_symm_eq] at hc
  rw [map_sub, hy, BassK1.map_of, ← Iso.trans_assoc, ← Iso.trans_assoc, BassK1.of_trans,
    Iso.trans_assoc, hc]
  simp

end Criterion

end RelativeK0

end TauCeti
