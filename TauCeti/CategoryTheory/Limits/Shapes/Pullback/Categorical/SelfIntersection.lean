/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Pi.Basic

/-!
# Pulling back the self-intersection of a diagonal

The self-intersection of the diagonal `A ⥤ (I → A)` consists of pairs of objects with an
`I`-indexed family of isomorphisms between them. A functor `F : A ⥤ B` sends such families to
families in `B`. If `I` is nonempty and `F` is fully faithful, the resulting square over `F`
is a categorical pullback. For a two-element index this is the inertia comparison for fully
faithful morphisms of stacks.
-/

public noncomputable section

namespace CategoryTheory.Functor

open Limits CategoricalPullback

universe w v₁ v₂ u₁ u₂

variable {I : Type w} {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]
  (F : A ⥤ B)

/-- Apply a functor to the isomorphisms in the self-intersection of a diagonal. -/
-- The object projections determine the dependent types of the image morphisms.
@[expose, simps]
def diagonalFamilyMap :
    (Functor.pi' (fun _ : I ↦ 𝟭 A)) ⊡ (Functor.pi' (fun _ : I ↦ 𝟭 A)) ⥤
      (Functor.pi' (fun _ : I ↦ 𝟭 B)) ⊡ (Functor.pi' (fun _ : I ↦ 𝟭 B)) where
  obj x := ⟨F.obj x.fst, F.obj x.snd, Pi.isoMk (fun i ↦ F.mapIso ((Pi.eval _ i).mapIso x.iso))⟩
  map m := ⟨F.map m.fst, F.map m.snd, funext fun i ↦ by
    have h := congrFun m.w i
    exact (F.map_comp _ _).symm.trans ((congrArg F.map h).trans (F.map_comp _ _))⟩

/-- Compare the self-intersection of the source diagonal with the pullback of that of the
target. The first projection is the first projection of the source self-intersection. -/
-- The comparison is used as a functor between concrete fibres of inertia stacks.
@[expose, simps]
def diagonalFamilyComparison :
    (Functor.pi' (fun _ : I ↦ 𝟭 A)) ⊡ (Functor.pi' (fun _ : I ↦ 𝟭 A)) ⥤
      F ⊡ (π₁ (Functor.pi' (fun _ : I ↦ 𝟭 B)) (Functor.pi' (fun _ : I ↦ 𝟭 B))) where
  obj x := ⟨x.fst, (diagonalFamilyMap F).obj x, Iso.refl _⟩
  map m := ⟨m.fst, (diagonalFamilyMap F).map m,
    (Category.comp_id _).trans (Category.id_comp _).symm⟩

/-- A faithful functor gives a faithful comparison of diagonal self-intersections. -/
instance faithful_diagonalFamilyComparison [F.Faithful] :
    (diagonalFamilyComparison (I := I) F).Faithful where
  map_injective h := by
    apply hom_ext
    · exact congrArg (fun m ↦ m.fst) h
    · exact F.map_injective (congrArg (fun m ↦ m.snd.snd) h)

/-- A fully faithful functor gives a full comparison of diagonal self-intersections. -/
instance full_diagonalFamilyComparison [F.Full] [F.Faithful] :
    (diagonalFamilyComparison (I := I) F).Full where
  map_surjective {x y} m := by
    have hfst : F.map m.fst = m.snd.fst := by
      have hw := m.w
      -- The comparison has identity structure isomorphisms; reduce the projections.
      change F.map m.fst ≫ 𝟙 _ = 𝟙 _ ≫ m.snd.fst at hw
      simpa using hw
    refine ⟨⟨m.fst, F.preimage m.snd.snd, funext fun i ↦ F.map_injective ?_⟩,
      hom_ext rfl (hom_ext hfst (F.map_preimage _))⟩
    have hw := congrFun m.snd.w i
    rw [← hfst] at hw
    simpa [diagonalFamilyComparison, diagonalFamilyMap, Functor.pi', Functor.map_comp, hfst,
      Pi.isoMk, Pi.eval] using hw

/-- A fully faithful functor identifies the self-intersection of the source diagonal with
the pullback of the target self-intersection, provided the indexing family is nonempty. -/
instance isEquivalence_diagonalFamilyComparison [Nonempty I] [F.Full] [F.Faithful] :
    (diagonalFamilyComparison (I := I) F).IsEquivalence where
  essSurj := ⟨fun x ↦ by
    let i₀ : I := Classical.choice ‹Nonempty I›
    let e (i : I) : F.obj x.fst ≅ x.snd.snd :=
      x.iso ≪≫ (Pi.eval _ i).mapIso x.snd.iso
    let a (i : I) : x.fst ≅ x.fst := F.preimageIso (e i ≪≫ (e i₀).symm)
    let y : (Functor.pi' (fun _ : I ↦ 𝟭 A)) ⊡ (Functor.pi' (fun _ : I ↦ 𝟭 A)) :=
      ⟨x.fst, x.fst, Pi.isoMk a⟩
    refine ⟨y, ⟨mkIso (Iso.refl _) (mkIso x.iso (e i₀) ?_) ?_⟩⟩
    · funext i
      -- The product diagonal evaluates to the original arrow in each component.
      change x.iso.hom ≫ x.snd.iso.hom i = F.map (a i).hom ≫ (e i₀).hom
      simp [a, e, Category.assoc]
      rfl
    · -- Both first components of this comparison are identities.
      change F.map (𝟙 _) ≫ x.iso.hom = 𝟙 _ ≫ x.iso.hom
      simp⟩

end CategoryTheory.Functor
