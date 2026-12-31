/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalBasis
import Mathlib.Algebra.Category.Ring.Adjunctions

/-!
# Frames of a sheaf of modules

Let `R` be a sheaf of commutative rings on a site and `M` a sheaf of `R`-modules. A *frame* of `M`
over `U` is a section `s` of `M` over `U` such that, for every `V` over `U`, every section of `M`
over `V` is a unique multiple of the restriction of `s`. Frames over `U` are the same as
isomorphisms from `R` to `M` over `U`, so a sheaf of modules is invertible if and only if it has
frames locally.

Frames restrict to frames, the units of `R(U)` act on the frames over `U`, and any two frames over
`U` differ by a unique unit. Being a frame is a local property, and it can be checked on local
representatives of sections and scalars (`SheafOfModules.isFrame_of_locally`). This last form
applies to sheaves of modules given as sheafifications.

## Main declarations

* `SheafOfModules.IsFrame`: the sections that are frames.
* `SheafOfModules.IsFrame.existsUnique_units_smul_eq`: two frames differ by a unique unit.
* `SheafOfModules.isFrame_of_locally`: the local criterion for being a frame.
* `SheafOfModules.isFrame_of_mem_sieve`: a section which is a frame on a cover is a frame.
* `SheafOfModules.isInvertible_iff_exists_isFrame`: a sheaf of modules is invertible if and only if
  it has frames over the members of a cover.
* `SheafOfModules.isInvertible_unit`: the structure sheaf is invertible, with frame `1`.

## References

* [The Stacks Project, Tag 01CR](https://stacks.math.columbia.edu/tag/01CR), for invertible modules.
-/

public section

open CategoryTheory Opposite TauCeti.SheafOfModules

universe u v₁ u₁

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J CommRingCat.{u}}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  {M N : SheafOfModules.{u} (ringCatSheaf R)} {U V W : Cᵒᵖ}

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
    exact (congrArg (r • ·) (PresheafOfModules.map_smul M.val f _ s)).trans (mul_smul _ _ _).symm

/-- Two frames over `U` differ by a unique unit of `R(U)`. -/
lemma existsUnique_units_smul_eq (hs : IsFrame s) (ht : IsFrame t) :
    ∃! u : (R.obj.obj U)ˣ, (u : R.obj.obj U) • s = t := by
  obtain ⟨a, ha⟩ := hs.bijective.2 t
  obtain ⟨b, hb⟩ := ht.bijective.2 s
  dsimp only at ha hb
  have hab : a * b = 1 := ht.bijective.1 <| by
    simp only [mul_smul, hb, ha, one_smul]
  exact ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, ha,
    fun u hu ↦ Units.ext (hs.bijective.1 (hu.trans ha.symm))⟩

/-- An isomorphism of sheaves of modules sends frames to frames. -/
lemma map_iso (hs : IsFrame s) (e : M ≅ N) : IsFrame (e.hom.val.app U s) := fun V f ↦ by
  have he : Function.Bijective (e.hom.val.app V) :=
    ConcreteCategory.bijective_of_isIso
      ((SheafOfModules.evaluation (ringCatSheaf R) V).map e.hom)
  refine (congrArg Function.Bijective (funext fun r ↦ ?_)).mp (he.comp (hs f))
  exact (val_app_smul e.hom r _).trans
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
  have hR := (isSheaf_iff_isSheaf_of_type _ _).1
    ((sheafCompose J (CategoryTheory.forget CommRingCat.{u})).obj R).property
  have hM := (isSheaf_iff_isSheaf_of_type _ _).1
    ((sheafCompose J (CategoryTheory.forget AddCommGrpCat.{u})).obj ((toSheaf _).obj M)).property
  have map_smul_map ⦃V W : Cᵒᵖ⦄ (f : U ⟶ V) (g : V ⟶ W) (r : R.obj.obj V) :
      R.obj.map g r • M.val.map (f ≫ g) s = M.val.map g (r • M.val.map f s) :=
    (congrArg _ (PresheafOfModules.map_comp_apply M.val f g s)).trans
      (PresheafOfModules.map_smul M.val g r _).symm
  have inj ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) :
      Function.Injective fun r : R.obj.obj V ↦ r • M.val.map f s := fun a b hab ↦ by
    obtain ⟨S, hS, h⟩ := hinj f (a - b) (by simpa only [sub_smul, sub_eq_zero] using hab)
    refine (hR.isSeparated S hS).ext fun W g hg ↦ ?_
    have h₀ : R.obj.map g.op a - R.obj.map g.op b = 0 :=
      ((R.obj.map g.op).hom.map_sub a b).symm.trans (h g hg)
    exact (sub_eq_zero (G := R.obj.obj (op W))).1 h₀
  refine fun V f ↦ ⟨inj f, fun y ↦ ?_⟩
  obtain ⟨S, hS, h⟩ := hsurj f y
  choose r hr using h
  -- the local coefficients of `y` are unique, so they agree on overlaps and glue
  have hc ⦃W W' : C⦄ (g : W ⟶ V.unop) (k : W' ⟶ W) (hg : S g) :
      r (k ≫ g) (S.downward_closed hg k) = R.obj.map k.op (r g hg) :=
    inj (f ≫ (k ≫ g).op) <| by
      have h₁ := map_smul_map (f ≫ g.op) k.op (r g hg)
      rw [Category.assoc, ← op_comp] at h₁
      exact (hr _ _).trans ((PresheafOfModules.map_comp_apply M.val g.op k.op y).trans
        ((congrArg (M.val.map k.op) (hr g hg)).symm.trans h₁.symm))
  obtain ⟨a, ha, -⟩ := hR S hS r ((Presieve.compatible_iff_sieveCompatible _).2 hc)
  refine ⟨a, (hM.isSeparated S hS).ext fun W g hg ↦ ?_⟩
  refine (map_smul_map f g.op a).symm.trans (Eq.trans ?_ (hr g hg))
  exact congrArg (· • M.val.map (f ≫ g.op) s) (ha g hg)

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
  refine (key f g hg).1 ?_
  refine ((congrArg _ (PresheafOfModules.map_comp_apply M.val f g.op s)).trans
    (PresheafOfModules.map_smul M.val g.op r _).symm).trans ?_
  exact ((congrArg (M.val.map g.op) hr).trans (map_zero (M.val.map g.op).hom)).trans
    (zero_smul (R.obj.obj (op W)) _).symm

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
    IsFrame (M := unit (ringCatSheaf R)) (U := U) (1 : R.obj.obj U) := fun V f ↦ by
  have h : (fun r : R.obj.obj V ↦ r • (unit (ringCatSheaf R)).val.map f (1 : R.obj.obj U)) = id :=
    funext fun r ↦ (congrArg (r * ·) (map_one (R.obj.map f).hom)).trans (mul_one r)
  rw [h]
  exact Function.bijective_id

variable (R) in
/-- The structure sheaf is an invertible sheaf of modules: `1` is a frame over every object. -/
instance isInvertible_unit [∀ Y : C, HasWeakSheafify (J.over Y) AddCommGrpCat.{u}]
    [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    IsInvertible (unit (ringCatSheaf R)) :=
  isInvertible_iff_exists_isFrame.2 ⟨C, id, fun W ↦ J.superset_covering
    (fun _ _ _ ↦ ⟨_, ⟨𝟙 _⟩⟩) (J.top_mem W), fun U ↦ ⟨_, isFrame_one (op U)⟩⟩

end SheafOfModules
