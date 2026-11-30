/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Creates
public import Mathlib.CategoryTheory.Monoidal.CommGrp_
public import Mathlib.CategoryTheory.Monoidal.Limits.Colimits
public import TauCeti.CategoryTheory.Limits.Sifted
public import TauCeti.CategoryTheory.Monoidal.Limits

/-!
# Sifted colimits of monoid and group objects

In a monoidal category `C` where tensoring on each side preserves colimits of sifted shape `J`
(for example, any braided monoidal closed category), the forgetful functor from `Mon C` creates
colimits of shape `J`, and when `C` is braided (so left-tensoring preservation suffices), so does
the forgetful functor from `CommMon C`. If moreover `C` is Cartesian monoidal, the forgetful
functor from `Grp C` (and, when `C` is also braided, `CommGrp C`) creates colimits of shape `J`.

Since filtered categories (in particular `ℕ`) are sifted (`IsFiltered.isSifted`), this provides
filtered and sequential colimits of monoid and group objects in Cartesian closed categories such as
`CompactlyGenerated`, computed on the underlying colimit in `C`.

The construction follows `CategoryTheory.Mod.ColimitConstruction`
(`TauCeti/CategoryTheory/Monoidal/Mod/Colimits.lean`), itself modelled on
`Monad.ForgetCreatesColimits` in Mathlib's `CategoryTheory/Monad/Limits`.

## Main results

* `CategoryTheory.Mon.isColimitOfForget`, `CategoryTheory.Mon.forgetCreatesColimitsOfShape`:
  `Mon.forget C` creates colimits of sifted shape `J` when tensoring preserves `J`-colimits.
* `CategoryTheory.CommMon.forgetCreatesColimitsOfShape`: `CommMon.forget C` creates colimits of
  sifted shape `J` when `C` is braided and tensoring preserves `J`-colimits.
* `CategoryTheory.Grp.isColimitOfForget`, `CategoryTheory.Grp.forgetCreatesColimitsOfShape`:
  `Grp.forget C` creates colimits of sifted shape `J` in a Cartesian monoidal category when
  tensoring preserves `J`-colimits.
* `CategoryTheory.CommGrp.forgetCreatesColimitsOfShape`: the corresponding creation instance for
  commutative group objects.
-/

public section

universe w w' v u

namespace CategoryTheory

open CategoryTheory Limits MonoidalCategory MonObj

section Mon

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
  {J : Type w} [Category.{w'} J] [IsSifted J]

/-- A cocone in `Mon C` over a sifted diagram whose underlying cocone in `C` is colimiting and
whose tensor square is preserved as a colimit is itself colimiting. -/
noncomputable def Mon.isColimitOfForget (F : J ⥤ Mon C) (c : Cocone F)
    (hc : IsColimit ((Mon.forget C).mapCocone c))
    [PreservesColimit₂ (F ⋙ Mon.forget C) (F ⋙ Mon.forget C) (curriedTensor C)] :
    IsColimit c where
  desc s := Mon.Hom.mk' (hc.desc ((Mon.forget C).mapCocone s))
    (one_f := by
      obtain ⟨j₀⟩ := IsSifted.nonempty (C := J)
      have hfac : (c.ι.app j₀).hom ≫ hc.desc ((Mon.forget C).mapCocone s) = (s.ι.app j₀).hom :=
        hc.fac ((Mon.forget C).mapCocone s) j₀
      dsimp only [Mon.forget] at hfac ⊢
      rw [← IsMonHom.one_hom (c.ι.app j₀).hom, Category.assoc, hfac, IsMonHom.one_hom])
    (mul_f := (hc.tensor hc).hom_ext fun j ↦ by
      let desc : c.pt.X ⟶ s.pt.X := hc.desc ((Mon.forget C).mapCocone s)
      have hfac : (c.ι.app j).hom ≫ desc = (s.ι.app j).hom :=
        hc.fac ((Mon.forget C).mapCocone s) j
      dsimp only [Mon.forget] at hfac ⊢
      -- Unfold the tensor cocone leg and `(Mon.forget C).map` on `Mon.Hom.mk'`.
      change ((c.ι.app j).hom ⊗ₘ (c.ι.app j).hom) ≫ μ[c.pt.X] ≫ desc =
        ((c.ι.app j).hom ⊗ₘ (c.ι.app j).hom) ≫ (desc ⊗ₘ desc) ≫ μ[s.pt.X]
      rw [← IsMonHom.mul_hom_assoc, hfac, tensorHom_comp_tensorHom_assoc, hfac, ← IsMonHom.mul_hom])
  fac s j := Mon.Hom.ext (hc.fac ((Mon.forget C).mapCocone s) j)
  uniq s m hm :=
    Mon.Hom.ext (hc.uniq ((Mon.forget C).mapCocone s) m.hom fun j ↦ congrArg Mon.Hom.hom (hm j))

/-- The underlying morphism of `Mon.isColimitOfForget` descent is the underlying descent. -/
theorem Mon.isColimitOfForget_desc_hom (F : J ⥤ Mon C) (c : Cocone F)
    (hc : IsColimit ((Mon.forget C).mapCocone c))
    [PreservesColimit₂ (F ⋙ Mon.forget C) (F ⋙ Mon.forget C) (curriedTensor C)]
    (s : Cocone F) :
    ((Mon.isColimitOfForget F c hc).desc s).hom = hc.desc ((Mon.forget C).mapCocone s) := (rfl)

namespace Mon.ColimitConstruction

variable [∀ X : C, PreservesColimitsOfShape J (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfShape J (tensorRight X)]
  (F : J ⥤ Mon C) (c : Cocone (F ⋙ Mon.forget C)) (hc : IsColimit c)

private noncomputable def mulCocone : Cocone ((F ⋙ Mon.forget C) ⊗ (F ⋙ Mon.forget C)) :=
  Cocone.mk c.pt
    { app j := μ[(F.obj j).X] ≫ c.ι.app j
      naturality i j f := by
        let ιi : (F.obj i).X ⟶ c.pt := c.ι.app i
        let ιj : (F.obj j).X ⟶ c.pt := c.ι.app j
        -- Unfold `(F ⋙ Mon.forget C).map f` and `(Functor.const J).map f`.
        change ((F.map f).hom ⊗ₘ (F.map f).hom) ≫ μ[(F.obj j).X] ≫ ιj =
          (μ[(F.obj i).X] ≫ ιi) ≫ 𝟙 c.pt
        rw [← IsMonHom.mul_hom_assoc (F.map f).hom,
          show (F.map f).hom ≫ ιj = ιi from c.w f, Category.comp_id] }

private noncomputable def colimitMul : c.pt ⊗ c.pt ⟶ c.pt := (hc.tensor hc).desc (mulCocone F c)

private theorem tensor_ι_colimitMul (j : J) :
    ((c.ι.app j : (F.obj j).X ⟶ c.pt) ⊗ₘ c.ι.app j) ≫ colimitMul F c hc =
      μ[(F.obj j).X] ≫ c.ι.app j := (hc.tensor hc).fac (mulCocone F c) j

private noncomputable def colimitOne : 𝟙_ C ⟶ c.pt :=
  η[(F.obj (Nonempty.some IsSifted.nonempty)).X] ≫ c.ι.app (Nonempty.some IsSifted.nonempty)

omit [∀ X : C, PreservesColimitsOfShape J (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfShape J (tensorRight X)] in
private theorem one_comp_colimitOne (j : J) :
    η[(F.obj j).X] ≫ (c.ι.app j : (F.obj j).X ⟶ c.pt) = colimitOne F c := by
  let j₀ : J := Nonempty.some IsSifted.nonempty
  obtain ⟨k, ⟨f₁⟩, ⟨f₂⟩⟩ := IsSifted.cocone_objs j j₀
  let ιj : (F.obj j).X ⟶ c.pt := c.ι.app j
  let ιk : (F.obj k).X ⟶ c.pt := c.ι.app k
  let ι₀ : (F.obj j₀).X ⟶ c.pt := c.ι.app j₀
  have hw₁ : (F.map f₁).hom ≫ ιk = ιj := c.w f₁
  have hw₂ : (F.map f₂).hom ≫ ιk = ι₀ := c.w f₂
  -- Unfold `colimitOne`, the local `let`s, and `(F ⋙ Mon.forget C).obj` on the cocone legs.
  change η[(F.obj j).X] ≫ ιj = η[(F.obj j₀).X] ≫ ι₀
  rw [← hw₁, IsMonHom.one_hom_assoc, ← IsMonHom.one_hom_assoc (F.map f₂).hom, hw₂]

private theorem one_mul_colimitMul :
    colimitOne F c ▷ c.pt ≫ colimitMul F c hc = (λ_ c.pt).hom := by
  refine IsColimit.hom_ext_whiskerLeft hc fun j ↦ ?_
  let ιj : (F.obj j).X ⟶ c.pt := c.ι.app j
  have hone : η[(F.obj j).X] ≫ ιj = colimitOne F c := one_comp_colimitOne F c j
  have hmul : (ιj ⊗ₘ ιj) ≫ colimitMul F c hc = μ[(F.obj j).X] ≫ ιj := tensor_ι_colimitMul F c hc j
  -- Unfold `(F ⋙ Mon.forget C).obj j` and the whiskered cocone leg `𝟙_ C ◁ c.ι.app j`.
  change (𝟙_ C ◁ ιj) ≫ colimitOne F c ▷ c.pt ≫ colimitMul F c hc = (𝟙_ C ◁ ιj) ≫ (λ_ c.pt).hom
  rw [← Category.assoc, whisker_exchange, Category.assoc, ← hone, comp_whiskerRight_assoc,
    ← tensorHom_def_assoc, hmul, MonObj.one_mul_assoc, leftUnitor_naturality]

private theorem mul_one_colimitMul :
    c.pt ◁ colimitOne F c ≫ colimitMul F c hc = (ρ_ c.pt).hom := by
  refine IsColimit.hom_ext_whiskerRight hc fun j ↦ ?_
  let ιj : (F.obj j).X ⟶ c.pt := c.ι.app j
  have hone : η[(F.obj j).X] ≫ ιj = colimitOne F c := one_comp_colimitOne F c j
  have hmul : (ιj ⊗ₘ ιj) ≫ colimitMul F c hc = μ[(F.obj j).X] ≫ ιj := tensor_ι_colimitMul F c hc j
  -- Unfold `(F ⋙ Mon.forget C).obj j` and the whiskered cocone leg `c.ι.app j ▷ 𝟙_ C`.
  change (ιj ▷ 𝟙_ C) ≫ c.pt ◁ colimitOne F c ≫ colimitMul F c hc = (ιj ▷ 𝟙_ C) ≫ (ρ_ c.pt).hom
  rw [← Category.assoc, ← whisker_exchange, Category.assoc, ← hone,
    MonoidalCategory.whiskerLeft_comp_assoc, ← tensorHom_def'_assoc, hmul, MonObj.mul_one_assoc,
    rightUnitor_naturality]

private theorem mul_assoc_colimitMul_lhs (j : J) :
    (((c.ι.app j : (F.obj j).X ⟶ c.pt) ⊗ₘ c.ι.app j) ⊗ₘ c.ι.app j) ≫
        (colimitMul F c hc ▷ c.pt) ≫ colimitMul F c hc =
      ((μ[(F.obj j).X] ▷ (F.obj j).X) ≫ μ[(F.obj j).X]) ≫ c.ι.app j := by
  let ιj : (F.obj j).X ⟶ c.pt := c.ι.app j
  have hmul : (ιj ⊗ₘ ιj) ≫ colimitMul F c hc = μ[(F.obj j).X] ≫ ιj := tensor_ι_colimitMul F c hc j
  calc ((ιj ⊗ₘ ιj) ⊗ₘ ιj) ≫ (colimitMul F c hc ▷ c.pt) ≫ colimitMul F c hc
      = ((μ[(F.obj j).X] ≫ ιj) ⊗ₘ (𝟙 (F.obj j).X ≫ ιj)) ≫ colimitMul F c hc := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, hmul, Category.comp_id,
          Category.id_comp]
    _ = ((μ[(F.obj j).X] ▷ (F.obj j).X) ≫ μ[(F.obj j).X]) ≫ ιj := by
        rw [← tensorHom_comp_tensorHom, tensorHom_id, Category.assoc, hmul, ← Category.assoc]

private theorem mul_assoc_colimitMul_rhs (j : J) :
    (((c.ι.app j : (F.obj j).X ⟶ c.pt) ⊗ₘ c.ι.app j) ⊗ₘ c.ι.app j) ≫
        (α_ c.pt c.pt c.pt).hom ≫ (c.pt ◁ colimitMul F c hc) ≫ colimitMul F c hc =
      ((α_ (F.obj j).X (F.obj j).X (F.obj j).X).hom ≫
        ((F.obj j).X ◁ μ[(F.obj j).X]) ≫ μ[(F.obj j).X]) ≫ c.ι.app j := by
  let ιj : (F.obj j).X ⟶ c.pt := c.ι.app j
  have hmul : (ιj ⊗ₘ ιj) ≫ colimitMul F c hc = μ[(F.obj j).X] ≫ ιj := tensor_ι_colimitMul F c hc j
  calc ((ιj ⊗ₘ ιj) ⊗ₘ ιj) ≫ (α_ c.pt c.pt c.pt).hom ≫ (c.pt ◁ colimitMul F c hc) ≫ colimitMul F c hc
      = (α_ (F.obj j).X (F.obj j).X (F.obj j).X).hom ≫
          ((𝟙 (F.obj j).X ≫ ιj) ⊗ₘ (μ[(F.obj j).X] ≫ ιj)) ≫ colimitMul F c hc := by
        rw [← Category.assoc, associator_naturality, Category.assoc, ← id_tensorHom,
          tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp, hmul]
    _ = ((α_ (F.obj j).X (F.obj j).X (F.obj j).X).hom ≫
          ((F.obj j).X ◁ μ[(F.obj j).X]) ≫ μ[(F.obj j).X]) ≫ ιj := by
        rw [← tensorHom_comp_tensorHom, id_tensorHom]; simp only [Category.assoc, hmul]

private theorem mul_assoc_colimitMul :
    colimitMul F c hc ▷ c.pt ≫ colimitMul F c hc =
      (α_ c.pt c.pt c.pt).hom ≫ c.pt ◁ colimitMul F c hc ≫ colimitMul F c hc := by
  refine ((hc.tensor hc).tensor hc).hom_ext fun j ↦ ?_
  -- Unfold the tensor-cube cocone leg `((c.tensor c).tensor c).ι.app j`.
  change (((c.ι.app j : (F.obj j).X ⟶ c.pt) ⊗ₘ c.ι.app j) ⊗ₘ c.ι.app j) ≫ _ =
    (((c.ι.app j : (F.obj j).X ⟶ c.pt) ⊗ₘ c.ι.app j) ⊗ₘ c.ι.app j) ≫ _
  exact (mul_assoc_colimitMul_lhs F c hc j).trans <| by
    rw [mul_assoc_colimitMul_rhs F c hc j, MonObj.mul_assoc]

/-- The monoid object structure induced on the underlying colimit of a sifted diagram in `Mon C`. -/
@[instance_reducible]
noncomputable def monObj : MonObj c.pt where
  one := colimitOne F c
  mul := colimitMul F c hc
  one_mul := one_mul_colimitMul F c hc
  mul_one := mul_one_colimitMul F c hc
  mul_assoc := mul_assoc_colimitMul F c hc

/-- Each stage unit commutes with the colimit inclusion into `monObj F c hc`. -/
theorem one_comp_ι (j : J) :
    let _ := monObj F c hc; η[(F.obj j).X] ≫ c.ι.app j = η[c.pt] :=
  one_comp_colimitOne F c j

/-- Each stage multiplication commutes with the colimit inclusion into `monObj F c hc`. -/
theorem tensor_ι_mul (j : J) :
    let _ := monObj F c hc
    ((c.ι.app j : (F.obj j).X ⟶ c.pt) ⊗ₘ c.ι.app j) ≫ μ[c.pt] = μ[(F.obj j).X] ≫ c.ι.app j :=
  tensor_ι_colimitMul F c hc j

/-- The lifted cocone in `Mon C` over an underlying colimiting cocone. -/
noncomputable def cocone : Cocone F :=
  let _ := monObj F c hc
  Cocone.mk { X := c.pt, mon := monObj F c hc }
    { app j := Mon.Hom.mk' (c.ι.app j) (one_comp_ι F c hc j) (tensor_ι_mul F c hc j).symm
      naturality _ _ f := Mon.Hom.ext ((c.w f).trans (Category.comp_id _).symm) }

/-- The underlying object of the lifted cocone is `c.pt`. -/
theorem cocone_pt_X : (cocone F c hc).pt.X = c.pt := (rfl)

/-- The lifted inclusions recover `c.ι` after carrier transport. -/
theorem cocone_ι_hom (j : J) : ((cocone F c hc).ι.app j).hom ≫
    eqToHom (cocone_pt_X F c hc) = c.ι.app j := Category.comp_id _

/-- Forgetting the monoid structure of the lifted cocone recovers the underlying cocone. -/
noncomputable def forgetCoconeIso : (Mon.forget C).mapCocone (cocone F c hc) ≅ c :=
  Cocone.ext (Iso.refl _) fun j ↦ by dsimp [cocone]; exact Category.comp_id _

/-- The lifted cocone in `Mon C` is colimiting. -/
noncomputable def isColimit : IsColimit (cocone F c hc) :=
  isColimitOfForget F _ (IsColimit.ofIsoColimit hc (forgetCoconeIso F c hc).symm)

end Mon.ColimitConstruction

variable [∀ X : C, PreservesColimitsOfShape J (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfShape J (tensorRight X)]

/-- The forgetful functor `Mon.forget C` creates colimits of sifted shape `J` when tensoring on
either side preserves `J`-colimits. -/
noncomputable instance Mon.forgetCreatesColimitsOfShape :
    CreatesColimitsOfShape J (Mon.forget C) where
  CreatesColimit {F} :=
    { lifts c hc := ⟨Mon.ColimitConstruction.cocone F c hc,
        Mon.ColimitConstruction.forgetCoconeIso F c hc⟩
      reflects {c} hc := ⟨Mon.isColimitOfForget F c hc⟩ }

/-- `Mon C` has colimits of sifted shape `J` whenever `C` does and tensoring preserves them. -/
noncomputable instance Mon.hasColimitsOfShape [HasColimitsOfShape J C] :
    HasColimitsOfShape J (Mon C) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (Mon.forget C)

end Mon

section CommMon

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory.{v} C]
  {J : Type w} [Category.{w'} J] [IsSifted J]

/-- A cocone in `CommMon C` over a sifted diagram whose underlying cocone in `C` is colimiting and
whose tensor square is preserved as a colimit is itself colimiting. -/
noncomputable def CommMon.isColimitOfForget (F : J ⥤ CommMon C) (c : Cocone F)
    (hc : IsColimit ((CommMon.forget C).mapCocone c))
    [PreservesColimit₂ (F ⋙ CommMon.forget C) (F ⋙ CommMon.forget C) (curriedTensor C)] :
    IsColimit c :=
  letI : PreservesColimit₂ ((F ⋙ CommMon.forget₂Mon C) ⋙ Mon.forget C)
      ((F ⋙ CommMon.forget₂Mon C) ⋙ Mon.forget C) (curriedTensor C) :=
    ‹PreservesColimit₂ (F ⋙ CommMon.forget C) (F ⋙ CommMon.forget C) (curriedTensor C)›
  isColimitOfReflects (CommMon.forget₂Mon C)
    (Mon.isColimitOfForget (F ⋙ CommMon.forget₂Mon C) ((CommMon.forget₂Mon C).mapCocone c) hc)

/-- The underlying morphism of `CommMon.isColimitOfForget` descent is the underlying descent. -/
theorem CommMon.isColimitOfForget_desc_hom (F : J ⥤ CommMon C) (c : Cocone F)
    (hc : IsColimit ((CommMon.forget C).mapCocone c))
    [PreservesColimit₂ (F ⋙ CommMon.forget C) (F ⋙ CommMon.forget C) (curriedTensor C)]
    (s : Cocone F) :
    ((CommMon.isColimitOfForget F c hc).desc s).hom.hom =
      hc.desc ((CommMon.forget C).mapCocone s) :=
  hc.uniq ((CommMon.forget C).mapCocone s) _ fun j ↦
    congrArg (fun k ↦ k.hom.hom) ((CommMon.isColimitOfForget F c hc).fac s j)

variable [∀ X : C, PreservesColimitsOfShape J (tensorLeft X)]

namespace CommMon.ColimitConstruction

variable (F : J ⥤ CommMon C) (c : Cocone (F ⋙ CommMon.forget C)) (hc : IsColimit c)

private lemma isCommMonObj_colimit :
    let _ := preservesColimitsOfShape_tensorRight_of_braided (C := C) (J := J)
    let _ := Mon.ColimitConstruction.monObj (F ⋙ CommMon.forget₂Mon C) c hc
    IsCommMonObj c.pt := by
  let _ := preservesColimitsOfShape_tensorRight_of_braided (C := C) (J := J)
  let _ := Mon.ColimitConstruction.monObj (F ⋙ CommMon.forget₂Mon C) c hc
  refine ⟨(hc.tensor hc).hom_ext fun j ↦ ?_⟩
  let ιj : (F.obj j).X ⟶ c.pt := c.ι.app j
  -- Unfold `(c.tensor c).ι.app j` to `ιj ⊗ₘ ιj`.
  change (ιj ⊗ₘ ιj) ≫ (β_ c.pt c.pt).hom ≫ μ[c.pt] = (ιj ⊗ₘ ιj) ≫ μ[c.pt]
  have hnat : (ιj ⊗ₘ ιj) ≫ (β_ c.pt c.pt).hom =
      (β_ (F.obj j).X (F.obj j).X).hom ≫ (ιj ⊗ₘ ιj) := BraidedCategory.braiding_naturality _ _
  have hmul : (ιj ⊗ₘ ιj) ≫ μ[c.pt] = μ[(F.obj j).X] ≫ ιj :=
    Mon.ColimitConstruction.tensor_ι_mul (F ⋙ CommMon.forget₂Mon C) c hc j
  rw [← Category.assoc, hnat, Category.assoc, hmul, IsCommMonObj.mul_comm_assoc]

/-- The lifted cocone in `CommMon C` over an underlying colimiting cocone. -/
noncomputable def cocone : Cocone F :=
  let _ := preservesColimitsOfShape_tensorRight_of_braided (C := C) (J := J)
  let mc := Mon.ColimitConstruction.cocone (F ⋙ CommMon.forget₂Mon C) c hc
  Cocone.mk
    { X := c.pt
      mon := Mon.ColimitConstruction.monObj (F ⋙ CommMon.forget₂Mon C) c hc
      comm := isCommMonObj_colimit F c hc }
    { app j := CommMon.homMk (mc.ι.app j)
      naturality _ _ f := CommMon.hom_ext _ _ ((c.w f).trans (Category.comp_id _).symm) }

/-- The underlying object of the lifted cocone is `c.pt`. -/
theorem cocone_pt_X : (cocone F c hc).pt.X = c.pt := (rfl)

/-- The lifted inclusions recover `c.ι` after carrier transport. -/
theorem cocone_ι_hom (j : J) : ((cocone F c hc).ι.app j).hom.hom ≫
    eqToHom (cocone_pt_X F c hc) = c.ι.app j := Category.comp_id _

/-- Forgetting the commutative monoid structure recovers the underlying cocone. -/
noncomputable def forgetCoconeIso : (CommMon.forget C).mapCocone (cocone F c hc) ≅ c :=
  Cocone.ext (Iso.refl _) fun j ↦ cocone_ι_hom F c hc j

/-- The lifted cocone in `CommMon C` is colimiting. -/
noncomputable def isColimit : IsColimit (cocone F c hc) :=
  isColimitOfForget F _ (IsColimit.ofIsoColimit hc (forgetCoconeIso F c hc).symm)

end CommMon.ColimitConstruction

/-- The forgetful functor `CommMon.forget C` creates colimits of sifted shape `J` when `C` is
braided and left-tensoring preserves `J`-colimits. -/
noncomputable instance CommMon.forgetCreatesColimitsOfShape :
    CreatesColimitsOfShape J (CommMon.forget C) where
  CreatesColimit {F} :=
    { lifts c hc := ⟨CommMon.ColimitConstruction.cocone F c hc,
        CommMon.ColimitConstruction.forgetCoconeIso F c hc⟩
      reflects {c} hc :=
        have := preservesColimitsOfShape_tensorRight_of_braided (C := C) (J := J)
        ⟨CommMon.isColimitOfForget F c hc⟩ }

/-- `CommMon C` has colimits of sifted shape `J` whenever `C` does and `tensorLeft` preserves
them. -/
noncomputable instance CommMon.hasColimitsOfShape [HasColimitsOfShape J C] :
    HasColimitsOfShape J (CommMon C) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (CommMon.forget C)

end CommMon

section Grp

open CartesianMonoidalCategory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory.{v} C]
  {J : Type w} [Category.{w'} J] [IsSifted J]

/-- A cocone in `Grp C` over a sifted diagram whose underlying cocone in `C` is colimiting and
whose tensor square is preserved as a colimit is itself colimiting. -/
noncomputable def Grp.isColimitOfForget (F : J ⥤ Grp C) (c : Cocone F)
    (hc : IsColimit ((Grp.forget C).mapCocone c))
    [PreservesColimit₂ (F ⋙ Grp.forget C) (F ⋙ Grp.forget C) (curriedTensor C)] :
    IsColimit c :=
  letI : PreservesColimit₂ ((F ⋙ Grp.forget₂Mon C) ⋙ Mon.forget C)
      ((F ⋙ Grp.forget₂Mon C) ⋙ Mon.forget C) (curriedTensor C) :=
    ‹PreservesColimit₂ (F ⋙ Grp.forget C) (F ⋙ Grp.forget C) (curriedTensor C)›
  isColimitOfReflects (Grp.forget₂Mon C)
    (Mon.isColimitOfForget (F ⋙ Grp.forget₂Mon C) ((Grp.forget₂Mon C).mapCocone c) hc)

/-- The underlying morphism of `Grp.isColimitOfForget` descent is the underlying descent. -/
theorem Grp.isColimitOfForget_desc_hom (F : J ⥤ Grp C) (c : Cocone F)
    (hc : IsColimit ((Grp.forget C).mapCocone c))
    [PreservesColimit₂ (F ⋙ Grp.forget C) (F ⋙ Grp.forget C) (curriedTensor C)] (s : Cocone F) :
    ((Grp.isColimitOfForget F c hc).desc s).hom.hom = hc.desc ((Grp.forget C).mapCocone s) :=
  hc.uniq ((Grp.forget C).mapCocone s) _ fun j ↦
    congrArg (fun k ↦ k.hom.hom) ((Grp.isColimitOfForget F c hc).fac s j)

variable [∀ X : C, PreservesColimitsOfShape J (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfShape J (tensorRight X)]

namespace Grp.ColimitConstruction

variable (F : J ⥤ Grp C) (c : Cocone (F ⋙ Grp.forget C)) (hc : IsColimit c)

private noncomputable def invCocone : Cocone (F ⋙ Grp.forget C) :=
  Cocone.mk c.pt
    { app j := ι[(F.obj j).X] ≫ c.ι.app j
      naturality i j f := by
        let ιi : (F.obj i).X ⟶ c.pt := c.ι.app i
        let ιj : (F.obj j).X ⟶ c.pt := c.ι.app j
        -- Unfold `(F ⋙ Grp.forget C).map f` and `(Functor.const J).map f`.
        change (F.map f).hom.hom ≫ ι[(F.obj j).X] ≫ ιj = (ι[(F.obj i).X] ≫ ιi) ≫ 𝟙 c.pt
        rw [← Category.assoc, ← GrpObj.inv_hom, Category.assoc,
          show (F.map f).hom.hom ≫ ιj = ιi from c.w f, Category.comp_id] }

private noncomputable def colimitInv : c.pt ⟶ c.pt := hc.desc (invCocone F c)

omit [IsSifted J] [∀ X : C, PreservesColimitsOfShape J (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfShape J (tensorRight X)] in
private theorem ι_colimitInv (j : J) :
    (c.ι.app j : (F.obj j).X ⟶ c.pt) ≫ colimitInv F c hc = ι[(F.obj j).X] ≫ c.ι.app j :=
  hc.fac (invCocone F c) j

private theorem inv_colimitInv_aux (j : J) (f₁ f₂ : c.pt ⟶ c.pt) (g₁ g₂ : (F.obj j).X ⟶ (F.obj j).X)
    (h₁ : (c.ι.app j : (F.obj j).X ⟶ c.pt) ≫ f₁ = g₁ ≫ c.ι.app j)
    (h₂ : (c.ι.app j : (F.obj j).X ⟶ c.pt) ≫ f₂ = g₂ ≫ c.ι.app j)
    (hinv : lift g₁ g₂ ≫ μ[(F.obj j).X] = toUnit (F.obj j).X ≫ η[(F.obj j).X]) :
    letI := Mon.ColimitConstruction.monObj (F ⋙ Grp.forget₂Mon C) c hc
    (c.ι.app j : (F.obj j).X ⟶ c.pt) ≫ lift f₁ f₂ ≫ μ[c.pt] =
      (c.ι.app j : (F.obj j).X ⟶ c.pt) ≫ toUnit c.pt ≫ η[c.pt] := by
  let _ := Mon.ColimitConstruction.monObj (F ⋙ Grp.forget₂Mon C) c hc
  let ιj : (F.obj j).X ⟶ c.pt := c.ι.app j
  have hmul : (ιj ⊗ₘ ιj) ≫ μ[c.pt] = μ[(F.obj j).X] ≫ ιj :=
    Mon.ColimitConstruction.tensor_ι_mul (F ⋙ Grp.forget₂Mon C) c hc j
  have hone : η[(F.obj j).X] ≫ ιj = η[c.pt] :=
    Mon.ColimitConstruction.one_comp_ι (F ⋙ Grp.forget₂Mon C) c hc j
  have hpair : ιj ≫ lift f₁ f₂ = lift g₁ g₂ ≫ (ιj ⊗ₘ ιj) := by
    ext <;> simp [show ιj ≫ f₁ = g₁ ≫ ιj from h₁, show ιj ≫ f₂ = g₂ ≫ ιj from h₂]
  -- Unfold the `(F ⋙ Grp.forget C)` cocone leg `c.ι.app j` and `monObj` instance projections.
  change ιj ≫ lift f₁ f₂ ≫ μ[c.pt] = ιj ≫ toUnit c.pt ≫ η[c.pt]
  rw [← Category.assoc, hpair, Category.assoc, hmul, reassoc_of% hinv, hone,
    ← Category.assoc, toUnit_unique (ιj ≫ toUnit c.pt) (toUnit (F.obj j).X)]

private theorem left_inv_colimitInv :
    letI := Mon.ColimitConstruction.monObj (F ⋙ Grp.forget₂Mon C) c hc
    lift (colimitInv F c hc) (𝟙 c.pt) ≫ μ[c.pt] = toUnit c.pt ≫ η[c.pt] :=
  hc.hom_ext fun j ↦ inv_colimitInv_aux F c hc j _ _ _ _ (ι_colimitInv F c hc j)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (GrpObj.left_inv _)

private theorem right_inv_colimitInv :
    letI := Mon.ColimitConstruction.monObj (F ⋙ Grp.forget₂Mon C) c hc
    lift (𝟙 c.pt) (colimitInv F c hc) ≫ μ[c.pt] = toUnit c.pt ≫ η[c.pt] :=
  hc.hom_ext fun j ↦ inv_colimitInv_aux F c hc j _ _ _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm) (ι_colimitInv F c hc j)
    (GrpObj.right_inv _)

/-- The group object structure induced on the underlying colimit of a sifted diagram in `Grp C`. -/
@[instance_reducible]
noncomputable def grpObj : GrpObj c.pt where
  toMonObj := Mon.ColimitConstruction.monObj (F ⋙ Grp.forget₂Mon C) c hc
  inv := colimitInv F c hc
  left_inv := left_inv_colimitInv F c hc
  right_inv := right_inv_colimitInv F c hc

/-- The monoid object underlying `grpObj F c hc` is `Mon.ColimitConstruction.monObj`. -/
theorem grpObj_toMonObj : (grpObj F c hc).toMonObj =
    Mon.ColimitConstruction.monObj (F ⋙ Grp.forget₂Mon C) c hc := (rfl)

/-- Each stage inclusion commutes with inversion on `grpObj F c hc`. -/
theorem ι_inv (j : J) :
    let _ := grpObj F c hc; c.ι.app j ≫ ι[c.pt] = ι[(F.obj j).X] ≫ c.ι.app j :=
  ι_colimitInv F c hc j

/-- The lifted cocone in `Grp C` over an underlying colimiting cocone. -/
noncomputable def cocone : Cocone F :=
  let mc := Mon.ColimitConstruction.cocone (F ⋙ Grp.forget₂Mon C) c hc
  Cocone.mk { X := c.pt, grp := grpObj F c hc }
    { app j := Grp.homMk' (mc.ι.app j)
      naturality _ _ f := Grp.hom_ext _ _ ((c.w f).trans (Category.comp_id _).symm) }

/-- The underlying object of the lifted cocone is `c.pt`. -/
theorem cocone_pt_X : (cocone F c hc).pt.X = c.pt := (rfl)

/-- The lifted inclusions recover `c.ι` after carrier transport. -/
theorem cocone_ι_hom (j : J) : ((cocone F c hc).ι.app j).hom.hom ≫
    eqToHom (cocone_pt_X F c hc) = c.ι.app j := Category.comp_id _

/-- Forgetting the group structure of the lifted cocone recovers the underlying cocone. -/
noncomputable def forgetCoconeIso : (Grp.forget C).mapCocone (cocone F c hc) ≅ c :=
  Cocone.ext (Iso.refl _) fun j ↦ cocone_ι_hom F c hc j

/-- The lifted cocone in `Grp C` is colimiting. -/
noncomputable def isColimit : IsColimit (cocone F c hc) :=
  isColimitOfForget F _ (IsColimit.ofIsoColimit hc (forgetCoconeIso F c hc).symm)

end Grp.ColimitConstruction

/-- The forgetful functor `Grp.forget C` creates colimits of sifted shape `J` in a Cartesian
monoidal category when tensoring on either side preserves `J`-colimits. -/
noncomputable instance Grp.forgetCreatesColimitsOfShape :
    CreatesColimitsOfShape J (Grp.forget C) where
  CreatesColimit {F} :=
    { lifts c hc := ⟨Grp.ColimitConstruction.cocone F c hc,
        Grp.ColimitConstruction.forgetCoconeIso F c hc⟩
      reflects {c} hc := ⟨Grp.isColimitOfForget F c hc⟩ }

/-- `Grp C` has colimits of sifted shape `J` whenever `C` does and tensoring preserves them. -/
noncomputable instance Grp.hasColimitsOfShape [HasColimitsOfShape J C] :
    HasColimitsOfShape J (Grp C) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (Grp.forget C)

end Grp

section CommGrp

open CartesianMonoidalCategory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory.{v} C] [BraidedCategory.{v} C]
  {J : Type w} [Category.{w'} J] [IsSifted J]

/-- A cocone in `CommGrp C` over a sifted diagram whose underlying cocone in `C` is colimiting and
whose tensor square is preserved as a colimit is itself colimiting. -/
noncomputable def CommGrp.isColimitOfForget (F : J ⥤ CommGrp C) (c : Cocone F)
    (hc : IsColimit ((CommGrp.forget C).mapCocone c))
    [PreservesColimit₂ (F ⋙ CommGrp.forget C) (F ⋙ CommGrp.forget C) (curriedTensor C)] :
    IsColimit c :=
  letI : PreservesColimit₂ ((F ⋙ CommGrp.forget₂Grp C) ⋙ Grp.forget C)
      ((F ⋙ CommGrp.forget₂Grp C) ⋙ Grp.forget C) (curriedTensor C) :=
    ‹PreservesColimit₂ (F ⋙ CommGrp.forget C) (F ⋙ CommGrp.forget C) (curriedTensor C)›
  isColimitOfReflects (CommGrp.forget₂Grp C)
    (Grp.isColimitOfForget (F ⋙ CommGrp.forget₂Grp C) ((CommGrp.forget₂Grp C).mapCocone c) hc)

/-- The underlying morphism of `CommGrp.isColimitOfForget` descent is the underlying descent. -/
theorem CommGrp.isColimitOfForget_desc_hom (F : J ⥤ CommGrp C) (c : Cocone F)
    (hc : IsColimit ((CommGrp.forget C).mapCocone c))
    [PreservesColimit₂ (F ⋙ CommGrp.forget C) (F ⋙ CommGrp.forget C) (curriedTensor C)]
    (s : Cocone F) :
    ((CommGrp.isColimitOfForget F c hc).desc s).hom.hom.hom =
      hc.desc ((CommGrp.forget C).mapCocone s) :=
  hc.uniq ((CommGrp.forget C).mapCocone s) _ fun j ↦
    congrArg (fun k ↦ k.hom.hom.hom) ((CommGrp.isColimitOfForget F c hc).fac s j)

variable [∀ X : C, PreservesColimitsOfShape J (tensorLeft X)]

namespace CommGrp.ColimitConstruction

variable (F : J ⥤ CommGrp C) (c : Cocone (F ⋙ CommGrp.forget C)) (hc : IsColimit c)

/-- The lifted cocone in `CommGrp C` over an underlying colimiting cocone. -/
noncomputable def cocone : Cocone F :=
  let _ := preservesColimitsOfShape_tensorRight_of_braided (C := C) (J := J)
  let gc := Grp.ColimitConstruction.cocone (F ⋙ CommGrp.forget₂Grp C) c hc
  Cocone.mk
    { X := c.pt
      grp := Grp.ColimitConstruction.grpObj (F ⋙ CommGrp.forget₂Grp C) c hc
      comm :=
        CommMon.ColimitConstruction.isCommMonObj_colimit (F ⋙ CommGrp.forget₂CommMon C) c hc }
    { app j := InducedCategory.homMk (gc.ι.app j)
      naturality _ _ f := CommGrp.hom_ext _ _ ((c.w f).trans (Category.comp_id _).symm) }

/-- The underlying object of the lifted cocone is `c.pt`. -/
theorem cocone_pt_X : (cocone F c hc).pt.X = c.pt := (rfl)

/-- The lifted inclusions recover `c.ι` after carrier transport. -/
theorem cocone_ι_hom (j : J) : ((cocone F c hc).ι.app j).hom.hom.hom ≫
    eqToHom (cocone_pt_X F c hc) = c.ι.app j := Category.comp_id _

/-- Forgetting the commutative group structure recovers the underlying cocone. -/
noncomputable def forgetCoconeIso : (CommGrp.forget C).mapCocone (cocone F c hc) ≅ c :=
  Cocone.ext (Iso.refl _) fun j ↦ cocone_ι_hom F c hc j

/-- The lifted cocone in `CommGrp C` is colimiting. -/
noncomputable def isColimit : IsColimit (cocone F c hc) :=
  isColimitOfForget F _ (IsColimit.ofIsoColimit hc (forgetCoconeIso F c hc).symm)

end CommGrp.ColimitConstruction

/-- The forgetful functor `CommGrp.forget C` creates colimits of sifted shape `J` when `C` is
Cartesian and braided and left-tensoring preserves `J`-colimits. -/
noncomputable instance CommGrp.forgetCreatesColimitsOfShape :
    CreatesColimitsOfShape J (CommGrp.forget C) where
  CreatesColimit {F} :=
    { lifts c hc := ⟨CommGrp.ColimitConstruction.cocone F c hc,
        CommGrp.ColimitConstruction.forgetCoconeIso F c hc⟩
      reflects {c} hc :=
        have := preservesColimitsOfShape_tensorRight_of_braided (C := C) (J := J)
        ⟨CommGrp.isColimitOfForget F c hc⟩ }

/-- `CommGrp C` has colimits of sifted shape `J` whenever `C` does and `tensorLeft` preserves
them. -/
noncomputable instance CommGrp.hasColimitsOfShape [HasColimitsOfShape J C] :
    HasColimitsOfShape J (CommGrp C) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (CommGrp.forget C)

end CommGrp

end CategoryTheory
