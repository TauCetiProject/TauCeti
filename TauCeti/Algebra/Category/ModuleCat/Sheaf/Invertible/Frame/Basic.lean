/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Category.ModuleCat.Presheaf.Restriction
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalBasis

/-!
# Frames of a sheaf of modules

Let `R` be a sheaf of rings on a site and `M` a sheaf of `R`-modules. A *frame* of `M`
over `U` is a section `s` of `M` over `U` such that, for every `V` over `U`, every section of `M`
over `V` is a unique multiple of the restriction of `s`. Multiplication by a frame over `U` is an
isomorphism from `R` to `M` over `U` (`TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul`), and a
sheaf of modules is invertible if and only if it has frames locally.

Frames restrict to frames, the units of `R(U)` act on the frames over `U`, and any two frames over
`U` differ by a unique unit. Being a frame is a local property, and it can be checked on local
representatives of sections and scalars (`SheafOfModules.isFrame_of_locally`). This last form
applies to sheaves of modules given as sheafifications
(`SheafOfModules.isFrame_sheafification_unit_app`).

## Main declarations

* `SheafOfModules.IsFrame`: the sections that are frames.
* `SheafOfModules.IsFrame.existsUnique_units_smul_eq`: two frames differ by a unique unit.
* `SheafOfModules.isFrame_of_locally`: the local criterion for being a frame.
* `SheafOfModules.isFrame_of_mem_sieve`: a section which is a frame on a cover is a frame.
* `SheafOfModules.isFrame_sheafification_unit_app`: frames of the sheafification of a presheaf of
  modules.
* `SheafOfModules.isInvertible_iff_exists_isFrame`: a sheaf of modules is invertible if and only if
  it has frames over the members of a cover.
* `TauCeti.SheafOfModules.IsInvertible.unit`: the structure sheaf is invertible, with frame `1`.

## References

* [The Stacks Project, Tag 01CR](https://stacks.math.columbia.edu/tag/01CR), for invertible modules.
-/

public section

open CategoryTheory Opposite TauCeti.SheafOfModules

universe u v₁ u₁

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {M N : SheafOfModules.{u} R} {U V W : Cᵒᵖ}

/-- A section `s` of a sheaf of `R`-modules `M` over `U` is a **frame** if, over every `V` with a
map to `U`, every section of `M` is a unique multiple of the restriction of `s`. -/
def IsFrame (s : M.val.obj U) : Prop :=
  ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V), Function.Bijective fun r : R.obj.obj V ↦ r • M.val.map f s

/-- The definition of a frame. -/
lemma isFrame_iff {s : M.val.obj U} :
    IsFrame s ↔ ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V),
      Function.Bijective fun r : R.obj.obj V ↦ r • M.val.map f s :=
  Iff.rfl

namespace IsFrame

variable {s t : M.val.obj U}

/-- The restriction of a frame is a frame. -/
lemma map (hs : IsFrame s) (f : U ⟶ V) : IsFrame (M := M) (U := V) (M.val.map f s) := fun W g ↦ by
  have h := hs (f ≫ g)
  rw [PresheafOfModules.map_comp_apply] at h
  exact h

/-- Every section over `U` is a unique multiple of a frame over `U`. -/
lemma bijective (hs : IsFrame s) : Function.Bijective fun r : R.obj.obj U ↦ r • s := by
  have h := hs (𝟙 U)
  rw [PresheafOfModules.map_id_apply] at h
  exact h

/-- A unit multiple of a frame is a frame. -/
lemma units_smul (hs : IsFrame s) (u : (R.obj.obj U)ˣ) : IsFrame ((u : R.obj.obj U) • s) :=
  fun V f ↦ by
    convert (hs f).comp (Units.mulRight_bijective (Units.map (R.obj.map f).hom.toMonoidHom u))
      using 2 with r
    rw [Units.coe_map, Function.comp_apply, mul_smul]
    exact congrArg (r • ·) (PresheafOfModules.map_smul M.val f _ s)

/-- Two frames over `U` differ by a unique unit of `R(U)`. -/
lemma existsUnique_units_smul_eq (hs : IsFrame s) (ht : IsFrame t) :
    ∃! u : (R.obj.obj U)ˣ, (u : R.obj.obj U) • s = t := by
  obtain ⟨a, ha⟩ := hs.bijective.2 t
  obtain ⟨b, hb⟩ := ht.bijective.2 s
  dsimp only at ha hb
  have hab : a * b = 1 := ht.bijective.1 <| by
    simp only [mul_smul, hb, ha, one_smul]
  have hba : b * a = 1 := hs.bijective.1 <| by
    simp only [mul_smul, hb, ha, one_smul]
  exact ⟨⟨a, b, hab, hba⟩, ha,
    fun u hu ↦ Units.ext (hs.bijective.1 (hu.trans ha.symm))⟩

/-- An isomorphism of sheaves of modules sends frames to frames. -/
lemma map_iso (hs : IsFrame s) (e : M ≅ N) : IsFrame (e.hom.val.app U s) := fun V f ↦ by
  have he : Function.Bijective (e.hom.val.app V) :=
    -- the functor of sections over `V` sends `e.hom` to `e.hom.val.app V`, by definition
    ConcreteCategory.bijective_of_isIso
      ((SheafOfModules.evaluation R V).map e.hom)
  refine (congrArg Function.Bijective (funext fun r ↦ ?_)).mp (he.comp (hs f))
  exact ((e.hom.val.app V).hom.map_smul r _).trans
    (congrArg (r • ·) (PresheafOfModules.naturality_apply e.hom.val f s))

end IsFrame

/-- **A local criterion for frames.** A section `s` is a frame as soon as, over every `V` over `U`,
scalars annihilating `s` vanish locally and sections of `M` are locally multiples of `s`. -/
theorem isFrame_of_locally {s : M.val.obj U}
    (hinj : ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (r : R.obj.obj V), r • M.val.map f s = 0 →
      ∃ S ∈ J V.unop, ∀ ⦃W : C⦄ (g : W ⟶ V.unop), S g → R.obj.map g.op r = 0)
    (hsurj : ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (y : M.val.obj V), ∃ S ∈ J V.unop,
      ∀ ⦃W : C⦄ (g : W ⟶ V.unop), S g →
        ∃ r : R.obj.obj (op W), r • M.val.map (f ≫ g.op) s = M.val.map g.op y) :
    IsFrame s := by
  -- multiplication by `s`, as a morphism from the structure sheaf over `U` to `M` over `U`
  let φ := (toSheaf _).map
    ((M.over U.unop).unitHomEquiv.symm ((M.overSectionsEquiv U.unop).symm s))
  have hφ (V : Over U.unop) (r : R.obj.obj (op V.left)) :
      φ.hom.app (op V) r = r • M.val.map V.hom.op s :=
    -- `toSheaf` does not change the maps on sections, by definition
    unitHomEquiv_symm_overSectionsEquiv_symm_val_app s V r
  -- In the next two steps, the sections and the restriction maps over `W` in `Over U` of the
  -- structure sheaf over `U` and of `M` over `U` are those of `R` and `M` over `W.left`, by
  -- definition.
  have : Sheaf.IsLocallyInjective φ := ⟨fun {X} (a b : R.obj.obj (op X.unop.left)) hab ↦ by
    obtain ⟨S, hS, h⟩ := hinj X.unop.hom.op (a - b) <| by
      rw [sub_smul, sub_eq_zero]
      exact (hφ _ a).symm.trans (hab.trans (hφ _ b))
    refine (J.over _).superset_covering (fun W g hg ↦ ?_) (J.overEquiv_symm_mem_over _ S hS)
    exact sub_eq_zero.1 (((R.obj.map g.left.op).hom.map_sub a b).symm.trans
      (h g.left ((Sieve.overEquiv_symm_iff _ _).1 hg)))⟩
  have : Sheaf.IsLocallySurjective φ := ⟨fun {X} y ↦ by
    obtain ⟨S, hS, h⟩ := hsurj X.hom.op y
    refine (J.over _).superset_covering (fun W g hg ↦ ?_) (J.overEquiv_symm_mem_over _ S hS)
    obtain ⟨r, hr⟩ := h g.left ((Sieve.overEquiv_symm_iff _ _).1 hg)
    refine ⟨r, (hφ W r).trans ?_⟩
    rw [← Over.w g, op_comp]
    exact hr⟩
  have : IsIso φ := (Sheaf.isLocallyBijective_iff_isIso φ).1 ⟨‹_›, ‹_›⟩
  intro V f
  have h := (ConcreteCategory.isIso_iff_bijective (φ.hom.app (op (Over.mk f.unop)))).1
    inferInstance
  -- the arrow of `Over.mk f.unop` is `f.unop`, by definition
  rwa [funext (hφ (Over.mk f.unop))] at h

/-- Being a frame is local: a section which restricts to frames on a covering sieve is a frame. -/
theorem isFrame_of_mem_sieve {s : M.val.obj U} {S : Sieve U.unop} (hS : S ∈ J U.unop)
    (hs : ∀ ⦃V : C⦄ (g : V ⟶ U.unop), S g → IsFrame (M := M) (U := op V) (M.val.map g.op s)) :
    IsFrame s := by
  have key {V : Cᵒᵖ} (f : U ⟶ V) {W : C} (g : W ⟶ V.unop) (hg : S.pullback f.unop g) :
      Function.Bijective fun r : R.obj.obj (op W) ↦ r • M.val.map (f ≫ g.op) s := by
    have h := (hs _ hg).bijective
    rwa [op_comp] at h
  refine isFrame_of_locally (fun V f r hr ↦ ⟨_, J.pullback_stable f.unop hS, fun W g hg ↦ ?_⟩)
    fun V f y ↦ ⟨_, J.pullback_stable f.unop hS, fun W g hg ↦ (key f g hg).2 _⟩
  refine (key f g hg).1 ((M.val.map_smul_map f g.op r s).symm.trans ?_)
  exact ((congrArg (M.val.map g.op) hr).trans (map_zero (M.val.map g.op).hom)).trans
    (zero_smul (R.obj.obj (op W)) _).symm

/-- A section `p` of a presheaf of modules `P` such that, over every `V` over `U`, every section of
`P` is a unique multiple of the restriction of `p` becomes a frame of the sheafification of `P`. -/
theorem isFrame_sheafification_unit_app [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] {P : PresheafOfModules.{u} R.obj}
    {p : P.obj U} (hp : ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V),
      Function.Bijective fun r : R.obj.obj V ↦ r • P.map f p) :
    IsFrame (M := (PresheafOfModules.sheafification (𝟙 R.obj)).obj P)
      (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P).app
        U p) := by
  let η : P ⟶ ((PresheafOfModules.sheafification (𝟙 R.obj)).obj P).val :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P
  -- The map of abelian presheaves underlying `η` is `toSheafify`, by definition.
  have hs : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf _).map η) :=
    inferInstanceAs (Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J P.presheaf))
  have hi : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map η) :=
    inferInstanceAs (Presheaf.IsLocallyInjective J (CategoryTheory.toSheafify J P.presheaf))
  have hη ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (r : R.obj.obj V) :
      r • ((PresheafOfModules.sheafification (𝟙 R.obj)).obj P).val.map f
        (η.app U p) = η.app V (r • P.map f p) :=
    (congrArg (r • ·) (PresheafOfModules.naturality_apply η f p)).symm.trans
      ((η.app V).hom.map_smul r _).symm
  refine isFrame_of_locally (fun V f r hr ↦ ?_) fun V f y ↦ ?_
  · refine ⟨_, Presheaf.equalizerSieve_mem J ((PresheafOfModules.toPresheaf _).map η)
      (X := V) (r • P.map f p : P.obj V) (0 : P.obj V) ?_, fun W g hg ↦ ?_⟩
    · exact ((hη f r).symm.trans hr).trans (map_zero (η.app V).hom).symm
    · -- the restriction maps of the abelian presheaf underlying `P` are those of `P`, by definition
      have h : (P.map g.op) (r • P.map f p) = P.map g.op 0 :=
        (Presheaf.equalizerSieve_apply ..).mp hg
      refine (hp (f ≫ g.op)).1 ((P.map_smul_map f g.op r p).symm.trans ?_)
      exact (h.trans (map_zero (P.map g.op).hom)).trans (zero_smul (R.obj.obj (op W)) _).symm
  · refine ⟨_, Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf _).map η) (U := V) y,
      fun W g ⟨t, ht⟩ ↦ ?_⟩
    obtain ⟨r, hr⟩ := (hp (f ≫ g.op)).2 t
    exact ⟨r, (hη _ r).trans ((congrArg (η.app (op W)) hr).trans ht)⟩

/-- A sheaf of modules is invertible if and only if it has frames over the members of a cover. -/
theorem isInvertible_iff_exists_isFrame [∀ Y : C, HasWeakSheafify (J.over Y) AddCommGrpCat.{u}]
    [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    IsInvertible M ↔ ∃ (ι : Type u₁) (X : ι → C), J.CoversTop X ∧
      ∀ i, ∃ s : M.val.obj (op (X i)), IsFrame s := by
  refine ⟨fun _ ↦ ?_, fun ⟨ι, X, hX, h⟩ ↦ ?_⟩
  · obtain ⟨ι, X, hX, s, hs⟩ := IsInvertible.exists_bijective_smul M
    exact ⟨ι, X, hX, fun i ↦ ⟨s i, fun V f ↦ hs i V.unop f.unop⟩⟩
  · choose s hs using h
    exact IsInvertible.of_bijective_smul X hX s fun i Y f ↦ hs i f.op

/-- The section `1` is a frame of the structure sheaf. -/
lemma isFrame_one (U : Cᵒᵖ) :
    IsFrame (M := unit R) (U := U) (1 : R.obj.obj U) := fun V f ↦ by
  -- the action of `R(V)` on the sections `R(V)` of `unit R` is the multiplication, by definition
  have h : (fun r : R.obj.obj V ↦ r • (unit R).val.map f (1 : R.obj.obj U)) = id :=
    funext fun r ↦ (congrArg (r * ·) (PresheafOfModules.unit_map_one R.obj f)).trans (mul_one r)
  rw [h]
  exact Function.bijective_id

variable (R) in
/-- The structure sheaf is an invertible sheaf of modules: `1` is a frame over every object. -/
instance _root_.TauCeti.SheafOfModules.IsInvertible.unit
    [∀ Y : C, HasWeakSheafify (J.over Y) AddCommGrpCat.{u}]
    [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    IsInvertible (unit R) :=
  isInvertible_iff_exists_isFrame.2 ⟨C, id, fun W ↦ J.superset_covering
    (fun _ _ _ ↦ ⟨_, ⟨𝟙 _⟩⟩) (J.top_mem W), fun U ↦ ⟨_, isFrame_one (op U)⟩⟩

end SheafOfModules
