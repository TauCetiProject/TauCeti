/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Submodule
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Opposite

/-!
# One-sided ideals of a preadditive category

A left ideal is a family of submodules of the left slices of the regular bimodule.
A right ideal is a family of submodules of its right slices. Thus left ideals are
closed under precomposition and right ideals under postcomposition. Taking opposites
exchanges the two operations.

Forgetting either closure condition of a two-sided ideal gives its corresponding one-sided ideal.
Left ideals pull back along additive functors, by testing the image of each morphism.

A submodule of `Hom(X, -)` extends to a right ideal family with zero components at sources other
than `X`. In particular, the principal right ideal of `f : X ⟶ Y` has components at source `X`
consisting of the composites `f ≫ g`.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161, §3, p. 18.
* U. Oberst and H. Röhrl, *Flat and coherent functors*, J. Algebra 14 (1970),
  91–105, §1, pp. 93–94.
-/

public section

open CategoryTheory Opposite

universe u v

namespace TauCeti

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- A left ideal of `C` is a submodule of `Hom(-, Y)` for each `Y`. -/
abbrev LeftMorphismIdeal := ModCat.LinearBimod.LeftSubmodule (ModCat.regularBimod C)

/-- A right ideal of `C` is a submodule of `Hom(X, -)` for each `X`. -/
abbrev RightMorphismIdeal := ModCat.LinearBimod.RightSubmodule (ModCat.regularBimod C)

variable {C}

namespace LeftMorphismIdeal

/-- The subgroup of maps `X ⟶ Y` belonging to a left ideal. -/
abbrev hom (I : LeftMorphismIdeal C) (X Y : C) : AddSubgroup (X ⟶ Y) :=
  (I Y).carrier (op X)

/-- Construct a left ideal from a family of subgroups closed under precomposition. -/
def ofHom (S : ∀ X Y : C, AddSubgroup (X ⟶ Y))
    (hS : ∀ {X Y Z : C} (f : X ⟶ Y) {g : Y ⟶ Z}, g ∈ S Y Z → f ≫ g ∈ S X Z) :
    LeftMorphismIdeal C :=
  fun Y ↦
    { carrier X := S X.unop Y
      map_mem := fun f g hg ↦
        (ModCat.linearRegularBimod_sliceLeft_obj_map_apply ℤ C Y f g).symm ▸ hS f.unop hg }

@[simp]
theorem hom_ofHom (S : ∀ X Y : C, AddSubgroup (X ⟶ Y)) (hS) (X Y : C) :
    (ofHom S hS).hom X Y = S X Y := (rfl)

/-- Left ideals are closed under precomposition. -/
theorem comp_mem (I : LeftMorphismIdeal C) {X Y Z : C} (f : X ⟶ Y)
    {g : Y ⟶ Z} (hg : g ∈ I.hom Y Z) : f ≫ g ∈ I.hom X Z :=
  ModCat.linearRegularBimod_sliceLeft_obj_map_apply ℤ C Z f.op g ▸ (I Z).map_mem f.op hg

/-- Inclusion of left ideals is pointwise inclusion of their subgroups. -/
theorem le_def {I J : LeftMorphismIdeal C} :
    I ≤ J ↔ ∀ X Y : C, I.hom X Y ≤ J.hom X Y :=
  ⟨fun h X Y ↦ ModCat.Submodule.le_def.mp (h Y) (op X),
    fun h Y ↦ ModCat.Submodule.le_def.mpr fun X ↦ h X.unop Y⟩

/-- Two left ideals with the same members are equal. -/
@[ext]
theorem ext {I J : LeftMorphismIdeal C}
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), f ∈ I.hom X Y ↔ f ∈ J.hom X Y) : I = J :=
  le_antisymm (le_def.mpr fun _ _ _ hf ↦ (h _).mp hf) (le_def.mpr fun _ _ _ hf ↦ (h _).mpr hf)

@[simp]
theorem top_hom (X Y : C) : (⊤ : LeftMorphismIdeal C).hom X Y = ⊤ :=
  ModCat.Submodule.carrier_top (op X)

@[simp]
theorem bot_hom (X Y : C) : (⊥ : LeftMorphismIdeal C).hom X Y = ⊥ :=
  ModCat.Submodule.carrier_bot (op X)

@[simp]
theorem inf_hom (I J : LeftMorphismIdeal C) (X Y : C) :
    (I ⊓ J).hom X Y = I.hom X Y ⊓ J.hom X Y :=
  ModCat.Submodule.carrier_inf (I Y) (J Y) (op X)

@[simp]
theorem sup_hom (I J : LeftMorphismIdeal C) (X Y : C) :
    (I ⊔ J).hom X Y = I.hom X Y ⊔ J.hom X Y :=
  ModCat.Submodule.carrier_sup (I Y) (J Y) (op X)

@[simp]
theorem sInf_hom (S : Set (LeftMorphismIdeal C)) (X Y : C) :
    (sInf S).hom X Y = ⨅ I ∈ S, I.hom X Y := by
  rw [hom, sInf_apply, iInf, ModCat.Submodule.carrier_sInf, iInf_range, iInf_subtype]
  -- The two sides differ only by unfolding the abbreviation `LeftMorphismIdeal`.
  rfl

@[simp]
theorem sSup_hom (S : Set (LeftMorphismIdeal C)) (X Y : C) :
    (sSup S).hom X Y = ⨆ I ∈ S, I.hom X Y := by
  rw [hom, sSup_apply, iSup, ModCat.Submodule.carrier_sSup, iSup_range, iSup_subtype]
  -- The two sides differ only by unfolding the abbreviation `LeftMorphismIdeal`.
  rfl

/-- The inverse image of a left ideal under an additive functor. A morphism belongs to
`J.comap F` precisely when its image under `F` belongs to `J`. -/
def comap {D : Type*} [Category* D] [Preadditive D] (J : LeftMorphismIdeal D) (F : C ⥤ D)
    [F.Additive] : LeftMorphismIdeal C :=
  ofHom (fun X Y ↦ (J.hom (F.obj X) (F.obj Y)).comap F.mapAddHom) (by
    intro X Y Z f g hg
    rw [AddSubgroup.mem_comap, Functor.coe_mapAddHom] at hg ⊢
    rw [F.map_comp]
    exact J.comp_mem (F.map f) hg)

/-- A morphism belongs to the pullback left ideal exactly when its image belongs to the
original left ideal. -/
@[simp]
theorem mem_comap_hom {D : Type*} [Category* D] [Preadditive D] (J : LeftMorphismIdeal D)
    (F : C ⥤ D) [F.Additive] {X Y : C} {f : X ⟶ Y} :
    f ∈ (J.comap F).hom X Y ↔ F.map f ∈ J.hom (F.obj X) (F.obj Y) := by
  rw [comap, hom_ofHom, AddSubgroup.mem_comap, Functor.coe_mapAddHom]

/-- Pullback of left ideals is monotone. -/
theorem comap_mono {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {J J' : LeftMorphismIdeal D} (h : J ≤ J') : J.comap F ≤ J'.comap F :=
  le_def.mpr fun _ _ _ hf ↦ (mem_comap_hom J' F).mpr (le_def.mp h _ _ ((mem_comap_hom J F).mp hf))

/-- Pulling back along the identity functor leaves a left ideal unchanged. -/
@[simp]
theorem comap_id (J : LeftMorphismIdeal C) : J.comap (𝟭 C) = J :=
  ext fun _ _ _ ↦ by simp

/-- Pulling back along a composite of additive functors is pulling back along each in turn. -/
@[simp]
theorem comap_comp {D E : Type*} [Category* D] [Preadditive D] [Category* E] [Preadditive E]
    (J : LeftMorphismIdeal E) (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] :
    J.comap (F ⋙ G) = (J.comap G).comap F :=
  ext fun _ _ _ ↦ by simp

end LeftMorphismIdeal

namespace RightMorphismIdeal

/-- The subgroup of maps `X ⟶ Y` belonging to a right ideal. -/
abbrev hom (I : RightMorphismIdeal C) (X Y : C) : AddSubgroup (X ⟶ Y) :=
  (I X).carrier (op (op Y))

/-- Construct a right ideal from a family of subgroups closed under postcomposition. -/
def ofHom (S : ∀ X Y : C, AddSubgroup (X ⟶ Y))
    (hS : ∀ {X Y Z : C} {f : X ⟶ Y} (g : Y ⟶ Z), f ∈ S X Y → f ≫ g ∈ S X Z) :
    RightMorphismIdeal C :=
  fun X ↦
    { carrier Y := S X Y.unop.unop
      map_mem := fun g f hf ↦
        (ModCat.linearRegularBimod_sliceRight_obj_map_apply ℤ C X g f).symm ▸ hS g.unop.unop hf }

@[simp]
theorem hom_ofHom (S : ∀ X Y : C, AddSubgroup (X ⟶ Y)) (hS) (X Y : C) :
    (ofHom S hS).hom X Y = S X Y := (rfl)

/-- Right ideals are closed under postcomposition. -/
theorem comp_mem (I : RightMorphismIdeal C) {X Y Z : C} {f : X ⟶ Y}
    (g : Y ⟶ Z) (hf : f ∈ I.hom X Y) : f ≫ g ∈ I.hom X Z :=
  ModCat.linearRegularBimod_sliceRight_obj_map_apply ℤ C X g.op.op f ▸ (I X).map_mem g.op.op hf

/-- Inclusion of right ideals is pointwise inclusion of their subgroups. -/
theorem le_def {I J : RightMorphismIdeal C} :
    I ≤ J ↔ ∀ X Y : C, I.hom X Y ≤ J.hom X Y :=
  ⟨fun h X Y ↦ ModCat.Submodule.le_def.mp (h X) (op (op Y)),
    fun h X ↦ ModCat.Submodule.le_def.mpr fun Y ↦ h X Y.unop.unop⟩

/-- Two right ideals with the same members are equal. -/
@[ext]
theorem ext {I J : RightMorphismIdeal C}
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), f ∈ I.hom X Y ↔ f ∈ J.hom X Y) : I = J :=
  le_antisymm (le_def.mpr fun _ _ _ hf ↦ (h _).mp hf) (le_def.mpr fun _ _ _ hf ↦ (h _).mpr hf)

@[simp]
theorem top_hom (X Y : C) : (⊤ : RightMorphismIdeal C).hom X Y = ⊤ :=
  ModCat.Submodule.carrier_top (op (op Y))

@[simp]
theorem bot_hom (X Y : C) : (⊥ : RightMorphismIdeal C).hom X Y = ⊥ :=
  ModCat.Submodule.carrier_bot (op (op Y))

@[simp]
theorem inf_hom (I J : RightMorphismIdeal C) (X Y : C) :
    (I ⊓ J).hom X Y = I.hom X Y ⊓ J.hom X Y :=
  ModCat.Submodule.carrier_inf (I X) (J X) (op (op Y))

@[simp]
theorem sup_hom (I J : RightMorphismIdeal C) (X Y : C) :
    (I ⊔ J).hom X Y = I.hom X Y ⊔ J.hom X Y :=
  ModCat.Submodule.carrier_sup (I X) (J X) (op (op Y))

@[simp]
theorem sInf_hom (S : Set (RightMorphismIdeal C)) (X Y : C) :
    (sInf S).hom X Y = ⨅ I ∈ S, I.hom X Y := by
  rw [hom, sInf_apply, iInf, ModCat.Submodule.carrier_sInf, iInf_range, iInf_subtype]
  -- The two sides differ only by unfolding the abbreviation `RightMorphismIdeal`.
  rfl

@[simp]
theorem sSup_hom (S : Set (RightMorphismIdeal C)) (X Y : C) :
    (sSup S).hom X Y = ⨆ I ∈ S, I.hom X Y := by
  rw [hom, sSup_apply, iSup, ModCat.Submodule.carrier_sSup, iSup_range, iSup_subtype]
  -- The two sides differ only by unfolding the abbreviation `RightMorphismIdeal`.
  rfl

/-- Taking opposites sends a right ideal of `C` to a left ideal of `Cᵒᵖ`. -/
def op (I : RightMorphismIdeal C) : LeftMorphismIdeal Cᵒᵖ :=
  LeftMorphismIdeal.ofHom (fun X Y ↦ (I.hom Y.unop X.unop).comap (unopHom X Y))
    (by
      intro X Y Z f g hg
      simp only [AddSubgroup.mem_comap, unopHom_apply] at hg ⊢
      rw [unop_comp]
      exact I.comp_mem f.unop hg)

/-- A morphism `f : X ⟶ Y` of `Cᵒᵖ` belongs to `I.op` exactly when `f.unop : Y.unop ⟶ X.unop`,
with source and target exchanged, belongs to `I`. -/
@[simp]
theorem mem_op_hom (I : RightMorphismIdeal C) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    f ∈ I.op.hom X Y ↔ f.unop ∈ I.hom Y.unop X.unop := by
  simp only [op, LeftMorphismIdeal.hom_ofHom, AddSubgroup.mem_comap, unopHom_apply]

end RightMorphismIdeal

namespace LeftMorphismIdeal

/-- Taking unopposites sends a left ideal of `Cᵒᵖ` to a right ideal of `C`. -/
def unop (I : LeftMorphismIdeal Cᵒᵖ) : RightMorphismIdeal C :=
  RightMorphismIdeal.ofHom (fun X Y ↦ (I.hom (op Y) (op X)).comap (opHom X Y))
    (by
      intro X Y Z f g hf
      simp only [AddSubgroup.mem_comap, opHom_apply] at hf ⊢
      rw [op_comp]
      exact I.comp_mem g.op hf)

/-- A morphism `f : X ⟶ Y` of `C` belongs to `I.unop` exactly when `f.op : op Y ⟶ op X`,
with source and target exchanged, belongs to `I`. -/
@[simp]
theorem mem_unop_hom (I : LeftMorphismIdeal Cᵒᵖ) {X Y : C} (f : X ⟶ Y) :
    f ∈ I.unop.hom X Y ↔ f.op ∈ I.hom (op Y) (op X) := by
  simp only [unop, RightMorphismIdeal.hom_ofHom, AddSubgroup.mem_comap, opHom_apply]

end LeftMorphismIdeal

namespace RightMorphismIdeal

/-- Reversing morphisms identifies right ideals of `C` with left ideals of `Cᵒᵖ`. -/
def opOrderIso (C : Type u) [Category.{v} C] [Preadditive C] :
    RightMorphismIdeal C ≃o LeftMorphismIdeal Cᵒᵖ where
  toFun := op
  invFun := LeftMorphismIdeal.unop
  left_inv I := RightMorphismIdeal.ext fun f ↦ by simp
  right_inv I := LeftMorphismIdeal.ext fun f ↦ by simp
  map_rel_iff' := by
    intro I J
    rw [LeftMorphismIdeal.le_def, RightMorphismIdeal.le_def]
    exact ⟨fun h X Y f hf ↦ (J.mem_op_hom f.op).mp
      (h (Opposite.op Y) (Opposite.op X) ((I.mem_op_hom f.op).mpr hf)),
      fun h X Y f hf ↦ (J.mem_op_hom f).mpr (h Y.unop X.unop ((I.mem_op_hom f).mp hf))⟩

@[simp]
theorem opOrderIso_apply (I : RightMorphismIdeal C) : opOrderIso C I = I.op :=
  (rfl)

@[simp]
theorem opOrderIso_symm_apply (I : LeftMorphismIdeal Cᵒᵖ) :
    (opOrderIso C).symm I = I.unop := (rfl)

@[simp]
theorem unop_op (I : RightMorphismIdeal C) : I.op.unop = I :=
  (opOrderIso C).symm_apply_apply I

/-- Taking opposites preserves and reflects inclusion of right ideals. -/
@[simp]
theorem op_le_op_iff {I J : RightMorphismIdeal C} : I.op ≤ J.op ↔ I ≤ J :=
  (opOrderIso C).le_iff_le

/-- Extend a submodule of `Hom(X, -)` by zero at every source other than `X`. -/
noncomputable def ofSubmodule {X : C}
    (S : ModCat.Submodule ((ModCat.regularBimod C).sliceRight X)) : RightMorphismIdeal C := by
  classical
  exact Function.update ⊥ X S

@[simp]
theorem ofSubmodule_apply_self {X : C}
    (S : ModCat.Submodule ((ModCat.regularBimod C).sliceRight X)) : ofSubmodule S X = S := by
  classical
  simp [ofSubmodule]

@[simp]
theorem ofSubmodule_apply_ne {X Y : C}
    (S : ModCat.Submodule ((ModCat.regularBimod C).sliceRight X)) (h : Y ≠ X) :
    ofSubmodule S Y = ⊥ := by
  classical
  simp [ofSubmodule, h]

/-- Extension by zero is left adjoint, in the order sense, to taking the slice at `X`. -/
@[simp]
theorem ofSubmodule_le_iff {X : C} {S : ModCat.Submodule ((ModCat.regularBimod C).sliceRight X)}
    {I : RightMorphismIdeal C} : ofSubmodule S ≤ I ↔ S ≤ I X := by
  classical
  simp [ofSubmodule, update_le_iff]

-- Transport the Yoneda map along the right-slice identifications.
private noncomputable def principalMap {X Y : C} (f : X ⟶ Y) :
    (ModCat.regularBimod C).sliceRight Y ⟶ (ModCat.regularBimod C).sliceRight X :=
  (ModCat.linearRegularBimodSliceRightIso ℤ C Y).hom ≫
    (ModCat.yoneda Cᵒᵖ).map f.op ≫ (ModCat.linearRegularBimodSliceRightIso ℤ C X).inv

-- The Yoneda component is precomposition by `f.op` in `Cᵒᵖ`. The `change` exposes this opposite
-- composite, which is identified with `f ≫ h` by `unop_comp`.
private theorem principalMap_app {X Y Z : C} (f : X ⟶ Y) (h : Y ⟶ Z) :
    (principalMap f).hom.app (Opposite.op (Opposite.op Z)) h = f ≫ h := by
  simp only [principalMap, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ModCat.linearRegularBimodSliceRightIso_hom_hom_app,
    ModCat.linearRegularBimodSliceRightIso_inv_hom_app]
  change (h.op ≫ f.op).unop = f ≫ h
  rw [unop_comp, Quiver.Hom.unop_op, Quiver.Hom.unop_op]

/-- The right ideal generated by `f : X ⟶ Y` in the right slice at `X`. -/
noncomputable def principal {X Y : C} (f : X ⟶ Y) : RightMorphismIdeal C :=
  ofSubmodule (ModCat.Submodule.range (principalMap f))

/-- The components at the source of the generator consist of its right multiples. -/
@[simp]
theorem mem_principal_hom {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) :
    g ∈ (principal f).hom X Z ↔ ∃ h : Y ⟶ Z, f ≫ h = g := by
  simp only [principal, hom, ofSubmodule_apply_self]
  refine (ModCat.Submodule.mem_range (principalMap f)
    (X := Opposite.op (Opposite.op Z)) (x := g)).trans ?_
  -- The range quantifies over the right slice at `Y`, whose carrier at `Z` is `Y ⟶ Z`.
  exact exists_congr fun h ↦ Iff.of_eq (congrArg (· = g) (principalMap_app f h))

-- Simplify the generator's membership before expanding it to a factorization.
/-- The generator belongs to its principal right ideal. -/
@[simp↓]
theorem mem_principal_self {X Y : C} (f : X ⟶ Y) : f ∈ (principal f).hom X Y :=
  (mem_principal_hom f f).2 ⟨𝟙 Y, Category.comp_id f⟩

/-- The components at sources other than the source of the generator are zero. -/
@[simp]
theorem principal_hom_of_ne {X X' Y Z : C} (f : X ⟶ Y) (h : X' ≠ X) :
    (principal f).hom X' Z = ⊥ := by
  simp only [principal, hom, ofSubmodule_apply_ne _ h]
  exact ModCat.Submodule.carrier_bot (Opposite.op (Opposite.op Z))

/-- The principal right ideal is the least right ideal containing its generator. -/
@[simp]
theorem principal_le_iff {X Y : C} {f : X ⟶ Y} {I : RightMorphismIdeal C} :
    principal f ≤ I ↔ f ∈ I.hom X Y := by
  constructor
  · exact fun h ↦ le_def.mp h X Y (mem_principal_self f)
  · intro hf
    rw [principal, ofSubmodule_le_iff]
    rintro ⟨⟨Z⟩⟩ g hg
    have hg' : g ∈ (principal f).hom X Z := by
      simp only [principal, hom, ofSubmodule_apply_self]
      exact hg
    obtain ⟨k, rfl⟩ := (mem_principal_hom f g).mp hg'
    exact I.comp_mem k hf

end RightMorphismIdeal

@[simp]
theorem LeftMorphismIdeal.op_unop (I : LeftMorphismIdeal Cᵒᵖ) : I.unop.op = I :=
  (RightMorphismIdeal.opOrderIso C).apply_symm_apply I

/-- Taking unopposites preserves and reflects inclusion of left ideals. -/
@[simp]
theorem LeftMorphismIdeal.unop_le_unop_iff {I J : LeftMorphismIdeal Cᵒᵖ} :
    I.unop ≤ J.unop ↔ I ≤ J :=
  (RightMorphismIdeal.opOrderIso C).symm.le_iff_le

namespace MorphismIdeal

/-- Forget postcomposition closure of a two-sided ideal. -/
def toLeftMorphismIdeal (I : MorphismIdeal C) : LeftMorphismIdeal C :=
  LeftMorphismIdeal.ofHom I.hom I.comp_mem_left

/-- Forget precomposition closure of a two-sided ideal. -/
def toRightMorphismIdeal (I : MorphismIdeal C) : RightMorphismIdeal C :=
  RightMorphismIdeal.ofHom I.hom I.comp_mem_right

instance : Coe (MorphismIdeal C) (LeftMorphismIdeal C) := ⟨toLeftMorphismIdeal⟩
instance : Coe (MorphismIdeal C) (RightMorphismIdeal C) := ⟨toRightMorphismIdeal⟩

@[simp]
theorem toLeftMorphismIdeal_hom (I : MorphismIdeal C) (X Y : C) :
    (I : LeftMorphismIdeal C).hom X Y = I.hom X Y := (rfl)

@[simp]
theorem toRightMorphismIdeal_hom (I : MorphismIdeal C) (X Y : C) :
    (I : RightMorphismIdeal C).hom X Y = I.hom X Y := (rfl)

/-- Viewing two-sided ideals as left ideals preserves and reflects inclusion. -/
@[simp]
theorem toLeftMorphismIdeal_le_toLeftMorphismIdeal_iff {I J : MorphismIdeal C} :
    (I : LeftMorphismIdeal C) ≤ (J : LeftMorphismIdeal C) ↔ I ≤ J := by
  simp only [LeftMorphismIdeal.le_def, toLeftMorphismIdeal_hom, MorphismIdeal.le_def]
  rfl

/-- Viewing two-sided ideals as right ideals preserves and reflects inclusion. -/
@[simp]
theorem toRightMorphismIdeal_le_toRightMorphismIdeal_iff {I J : MorphismIdeal C} :
    (I : RightMorphismIdeal C) ≤ (J : RightMorphismIdeal C) ↔ I ≤ J := by
  simp only [RightMorphismIdeal.le_def, toRightMorphismIdeal_hom, MorphismIdeal.le_def]
  rfl

/-- The opposite of the right ideal underlying `I` is the left ideal underlying `I.op`. -/
@[simp]
theorem op_toRightMorphismIdeal (I : MorphismIdeal C) :
    (I : RightMorphismIdeal C).op = (I.op : LeftMorphismIdeal Cᵒᵖ) := by
  apply LeftMorphismIdeal.ext
  intro X Y f
  simp

/-- The unopposite of the left ideal underlying `J` is the right ideal underlying `J.unop`. -/
@[simp]
theorem unop_toLeftMorphismIdeal (J : MorphismIdeal Cᵒᵖ) :
    (J : LeftMorphismIdeal Cᵒᵖ).unop = (J.unop : RightMorphismIdeal C) := by
  apply RightMorphismIdeal.ext
  intro X Y f
  simp

end MorphismIdeal

end TauCeti
