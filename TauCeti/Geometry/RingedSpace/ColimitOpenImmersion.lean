/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.Basic
import Mathlib.Geometry.RingedSpace.PresheafedSpace.HasColimits

/-!
# Open immersions between colimits of presheafed spaces

Let `G` and `H` be diagrams of presheafed spaces with values in a concrete category `C` whose
forgetful functor reflects isomorphisms, and let `a : G ⟶ H` be a natural transformation whose
components are open immersions. Assume that the index category is nonempty, that the legs of two
cocones over `G` and `H` are homeomorphisms and that the sections of the cocone points are the
limits of the sections of the diagrams. Then a compatible morphism between the cocone points is an
open immersion (`PresheafedSpace.IsSectionwiseLimit.isOpenImmersion`).
A colimit cocone whose legs are homeomorphisms has these properties if `C` has limits of the shape
of the index category and its forgetful functor preserves them
(`PresheafedSpace.IsSectionwiseLimit.of_isColimit`).

## Main definitions

* `AlgebraicGeometry.PresheafedSpace.IsSectionwiseLimit`: the property of a cocone described above.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I, 10.6.2.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Topology
open scoped CategoryTheory.ConcreteCategory

universe w w' t v u

namespace AlgebraicGeometry.PresheafedSpace

variable {C : Type u} [Category.{v} C] {FC : C → C → Type*} {CC : C → Type v}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{v} C FC]

section AppLE

variable {X Y Z : PresheafedSpace.{v, u, t} C}

private theorem appLE_self_apply (f : X ⟶ Y) (U : Opens Y) (s : ToType (Y.presheaf.obj (op U))) :
    Hom.appLE f U _ le_rfl s = f.c.app (op U) s := by
  rw [Hom.appLE_eq_app]

private theorem map_appLE_apply (f : X ⟶ Y) {U : Opens Y} {V W : Opens X}
    (h : V ≤ (Opens.map f.base).obj U) (i : W ≤ V) (s : ToType (Y.presheaf.obj (op U))) :
    X.presheaf.map (homOfLE i).op (Hom.appLE f U V h s) = Hom.appLE f U W (i.trans h) s := by
  rw [← ConcreteCategory.comp_apply, Hom.appLE_map]

private theorem appLE_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) {U : Opens Z} {V : Opens Y}
    {W : Opens X} (h : V ≤ (Opens.map g.base).obj U) (k : W ≤ (Opens.map f.base).obj V)
    (l : W ≤ (Opens.map (f ≫ g).base).obj U) (s : ToType (Z.presheaf.obj (op U))) :
    Hom.appLE (f ≫ g) U W l s = Hom.appLE f V W k (Hom.appLE g U V h s) := by
  rw [← ConcreteCategory.comp_apply, Hom.appLE_comp_appLE]

private theorem appLE_congr_apply {f g : X ⟶ Y} (e : f = g) {U : Opens Y} {V : Opens X}
    (h : V ≤ (Opens.map f.base).obj U) (s : ToType (Y.presheaf.obj (op U))) :
    Hom.appLE f U V h s = Hom.appLE g U V (e ▸ h) s := by
  subst e
  rfl

end AppLE

variable {J : Type w} [Category.{w'} J]
  {G H : J ⥤ PresheafedSpace.{v, u, t} C}
  {P Q : PresheafedSpace.{v, u, t} C}

/-- The compatible morphisms `p j : G.obj j ⟶ P` are homeomorphisms, and the sections of `P` over
each open are the compatible families of sections over its inverse images. -/
structure IsSectionwiseLimit (p : ∀ j, G.obj j ⟶ P) : Prop where
  /-- The morphisms are compatible with the diagram. -/
  w : ∀ {i j : J} (f : i ⟶ j), G.map f ≫ p j = p i
  /-- The morphisms are homeomorphisms. -/
  isHomeomorph : ∀ j, IsHomeomorph (p j).base
  /-- Sections are determined by their images in the diagram. -/
  ext : ∀ {U : Opens P} {s t : ToType (P.presheaf.obj (op U))},
    (∀ j, (p j).c.app (op U) s = (p j).c.app (op U) t) → s = t
  /-- Compatible families of sections come from a section. -/
  exists_eq : ∀ {U : Opens P}
    (t : ∀ j, ToType ((G.obj j).presheaf.obj (op ((Opens.map (p j).base).obj U)))),
    (∀ {i j : J} (f : i ⟶ j) (h : (Opens.map (p i).base).obj U ≤
        (Opens.map (G.map f).base).obj ((Opens.map (p j).base).obj U)),
      Hom.appLE (G.map f) _ _ h (t j) = t i) →
    ∃ s, ∀ j, (p j).c.app (op U) s = t j

private theorem preimage_le {X Y Z W : PresheafedSpace.{v, u, t} C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ W} {g' : W ⟶ Z} (e : f ≫ g = f' ≫ g') (U : Opens Z) :
    (Opens.map f.base).obj ((Opens.map g.base).obj U) ≤
      (Opens.map f'.base).obj ((Opens.map g'.base).obj U) := by
  have : (Opens.map (f ≫ g).base).obj U = (Opens.map (f' ≫ g').base).obj U := by rw [e]
  exact this.le

namespace IsSectionwiseLimit

private theorem isOpenEmbedding_base [Nonempty J] {p : ∀ j, G.obj j ⟶ P}
    {q : ∀ j, H.obj j ⟶ Q} (hc : IsSectionwiseLimit p) (hd : IsSectionwiseLimit q) (a : G ⟶ H)
    [∀ j, IsOpenImmersion (a.app j)] (f : P ⟶ Q)
    (hbase : ∀ j (x : G.obj j), f.base ((p j).base x) = (q j).base ((a.app j).base x)) :
    IsOpenEmbedding f.base := by
  obtain ⟨j⟩ := ‹Nonempty J›
  let e := (hc.isHomeomorph j).homeomorph
  have h : IsOpenEmbedding (f.base ∘ e) := by
    have : f.base ∘ e = (q j).base ∘ (a.app j).base := funext (hbase j)
    rw [this]
    exact (hd.isHomeomorph j).isOpenEmbedding.comp (IsOpenImmersion.base_open (f := a.app j))
  have := h.comp e.symm.isOpenEmbedding
  rwa [Function.comp_assoc, e.self_comp_symm, Function.comp_id] at this

/-- A morphism of sectionwise limit cocones is an open immersion if the components of the
morphism of diagrams are open immersions. -/
theorem isOpenImmersion [(CategoryTheory.forget C).ReflectsIsomorphisms] [Nonempty J]
    {p : ∀ j, G.obj j ⟶ P} {q : ∀ j, H.obj j ⟶ Q}
    (hc : IsSectionwiseLimit p) (hd : IsSectionwiseLimit q) (a : G ⟶ H)
    [∀ j, IsOpenImmersion (a.app j)] (f : P ⟶ Q)
    (hf : ∀ j, p j ≫ f = a.app j ≫ q j) : IsOpenImmersion f := by
  -- One step: every section is compared on each level, and both halves use the formula `key`.
  have hbase (j : J) (x : G.obj j) :
      f.base ((p j).base x) = (q j).base ((a.app j).base x) :=
    congrArg (fun g : G.obj j ⟶ Q ↦ g.base x) (hf j)
  have hopen := isOpenEmbedding_base hc hd a f hbase
  refine ⟨hopen, fun V ↦ ?_⟩
  let U : Opens Q := hopen.functor.obj V
  let Uj (j : J) := (Opens.map (q j).base).obj U
  have hsub (j : J) : (Uj j : Set (H.obj j)) ⊆ Set.range (a.app j).base := by
    rintro x ⟨v, -, hv⟩
    obtain ⟨y, rfl⟩ := (hc.isHomeomorph j).surjective v
    exact ⟨y, (hd.isHomeomorph j).injective ((hbase j y).symm.trans hv)⟩
  have hbij (j : J) : Function.Bijective ((a.app j).c.app (op (Uj j))) := by
    have := IsOpenImmersion.isIso_of_subset (a.app j) (Uj j) (hsub j)
    exact ConcreteCategory.bijective_of_isIso _
  have hle (j : J) := preimage_le (hf j) U
  have hge (j : J) := preimage_le (hf j).symm U
  have key (j : J) (s : ToType (Q.presheaf.obj (op U))) {W : Opens (G.obj j)}
      (h₁ : W ≤ (Opens.map (p j).base).obj ((Opens.map f.base).obj U))
      (h₂ : W ≤ (Opens.map (a.app j).base).obj (Uj j)) :
      Hom.appLE (p j) _ W h₁ (f.c.app (op U) s) =
        Hom.appLE (a.app j) _ W h₂ ((q j).c.app (op U) s) := by
    rw [← appLE_self_apply f, ← appLE_self_apply (q j),
      ← appLE_comp_apply (p j) f le_rfl h₁ h₁, ← appLE_comp_apply (a.app j) _ le_rfl h₂ h₂]
    exact appLE_congr_apply (hf j) h₁ s
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun s t hst ↦ ?_, fun y ↦ ?_⟩
  · refine hd.ext fun j ↦ (hbij j).1 ?_
    rw [← appLE_self_apply (a.app j), ← appLE_self_apply (a.app j), ← key j s (hge j) le_rfl,
      ← key j t (hge j) le_rfl]
    exact congrArg _ hst
  · choose t ht using fun j ↦ (hbij j).2 (Hom.appLE (p j) _ _ (hge j) y)
    obtain ⟨s, hs⟩ := hd.exists_eq t fun {i j} g h ↦ (hbij i).1 (by
      have hW : (Opens.map (a.app i).base).obj (Uj i) ≤
          (Opens.map (G.map g).base).obj ((Opens.map (a.app j).base).obj (Uj j)) :=
        le_trans (fun _ hx ↦ h hx) (preimage_le (a.naturality g).symm (Uj j))
      have hW' : (Opens.map (a.app i).base).obj (Uj i) ≤
          (Opens.map (G.map g ≫ a.app j).base).obj (Uj j) := hW
      rw [← appLE_self_apply (a.app i), ← appLE_self_apply (a.app i),
        ← appLE_comp_apply (a.app i) (H.map g) h le_rfl (fun _ hx ↦ h hx),
        ← appLE_congr_apply (a.naturality g) hW', appLE_comp_apply _ _ le_rfl hW hW',
        appLE_self_apply, appLE_self_apply, ht, ht,
        ← appLE_comp_apply (G.map g) (p j) (hge j) hW (hW.trans fun _ hx ↦ hge j hx)]
      exact appLE_congr_apply (hc.w g) _ y)
    refine ⟨s, hc.ext fun j ↦ ?_⟩
    rw [← appLE_self_apply (p j), key j s le_rfl (hle j), hs j,
      ← map_appLE_apply (a.app j) le_rfl (hle j), appLE_self_apply, ht, map_appLE_apply,
      appLE_self_apply]

private theorem exists_colimit_eq {G : J ⥤ PresheafedSpace.{v, u, v} C} [Small.{v} J] [HasColimit G]
    [HasLimitsOfShape Jᵒᵖ C] [PreservesLimitsOfShape Jᵒᵖ (CategoryTheory.forget C)]
    {U : Opens (Limits.colimit G : PresheafedSpace.{v, u, v} C)}
    (t : ∀ j, ToType ((G.obj j).presheaf.obj (op ((Opens.map (colimit.ι G j).base).obj U))))
    (ht : ∀ {i j : J} (f : i ⟶ j) (h : (Opens.map (colimit.ι G i).base).obj U ≤
        (Opens.map (G.map f).base).obj ((Opens.map (colimit.ι G j).base).obj U)),
      Hom.appLE (G.map f) _ _ h (t j) = t i) :
    ∃ s, ∀ j, (colimit.ι G j).c.app (op U) s = t j := by
  let D := componentwiseDiagram G U
  let x : (D ⋙ CategoryTheory.forget C).sections :=
    ⟨fun j ↦ t j.unop, fun {i j} f ↦
      have h := preimage_le ((colimit.w G f.unop).trans (Category.id_comp _).symm).symm U
      (ConcreteCategory.congr_hom (Hom.appLE_def (G.map f.unop) _ _ h) _).symm.trans
        (ht f.unop h)⟩
  let hL := isLimitOfPreserves (CategoryTheory.forget C) (limit.isLimit D)
  let y : ToType (limit D) := (Types.isLimitEquivSections hL).symm x
  have hy (j : J) : limit.π D (op j) y = t j :=
    Types.isLimitEquivSections_symm_apply hL x (op j)
  refine ⟨(colimitPresheafObjIsoComponentwiseLimit G U).inv y, fun j ↦ ?_⟩
  exact (ConcreteCategory.comp_apply _ _ _).symm.trans ((ConcreteCategory.congr_hom
    (colimitPresheafObjIsoComponentwiseLimit_inv_ι_app G U j) y).trans (hy j))

private theorem colimit_ext {G : J ⥤ PresheafedSpace.{v, u, v} C} [Small.{v} J] [HasColimit G]
    [HasLimitsOfShape Jᵒᵖ C] [PreservesLimitsOfShape Jᵒᵖ (CategoryTheory.forget C)]
    {U : Opens (Limits.colimit G : PresheafedSpace.{v, u, v} C)}
    {s t : ToType ((Limits.colimit G).presheaf.obj (op U))}
    (h : ∀ j, (colimit.ι G j).c.app (op U) s = (colimit.ι G j).c.app (op U) t) : s = t := by
  apply (ConcreteCategory.bijective_of_isIso
    (colimitPresheafObjIsoComponentwiseLimit G U).hom).1
  refine Concrete.limit_ext _ _ _ fun j ↦ ?_
  have e := ConcreteCategory.congr_hom
    (colimitPresheafObjIsoComponentwiseLimit_hom_π G U j.unop)
  exact (ConcreteCategory.comp_apply _ _ _).symm.trans ((e s).trans ((h j.unop).trans
    ((e t).symm.trans (ConcreteCategory.comp_apply _ _ _))))

/-- The legs of a colimit cocone form a sectionwise limit if they are homeomorphisms. -/
theorem of_isColimit {G : J ⥤ PresheafedSpace.{v, u, v} C} [Small.{v} J] [HasLimitsOfShape Jᵒᵖ C]
    [PreservesLimitsOfShape Jᵒᵖ (CategoryTheory.forget C)]
    {c : Cocone G} (hc : IsColimit c)
    (h : ∀ j, IsHomeomorph (c.ι.app j).base) :
    IsSectionwiseLimit (G := G) (P := c.pt) c.ι.app := by
  -- One step: every section is compared on each level, and both halves use the formula `key`.
  have : HasColimit G := ⟨⟨c, hc⟩⟩
  let e : Limits.colimit G ≅ c.pt := (colimit.isColimit G).coconePointUniqueUpToIso hc
  have he (j : J) : colimit.ι G j ≫ e.hom = c.ι.app j :=
    (colimit.isColimit G).comp_coconePointUniqueUpToIso_hom hc j
  have hbij (U : Opens c.pt) : Function.Bijective (e.hom.c.app (op U)) :=
    ConcreteCategory.bijective_of_isIso _
  have hle (j : J) (U : Opens c.pt) : (Opens.map (c.ι.app j).base).obj U ≤
      (Opens.map (colimit.ι G j).base).obj ((Opens.map e.hom.base).obj U) :=
    preimage_le ((Category.id_comp _).trans (he j).symm) U
  have hge (j : J) (U : Opens c.pt) :
      (Opens.map (colimit.ι G j).base).obj ((Opens.map e.hom.base).obj U) ≤
        (Opens.map (c.ι.app j).base).obj U :=
    preimage_le ((he j).trans (Category.id_comp _).symm) U
  have key (j : J) {U : Opens c.pt} (s : ToType (c.pt.presheaf.obj (op U))) {W : Opens (G.obj j)}
      (h₁ : W ≤ (Opens.map (colimit.ι G j).base).obj ((Opens.map e.hom.base).obj U))
      (h₂ : W ≤ (Opens.map (c.ι.app j).base).obj U) :
      Hom.appLE (colimit.ι G j) _ W h₁ (e.hom.c.app (op U) s) =
        Hom.appLE (Y := c.pt) (c.ι.app j) U W h₂ s := by
    rw [← appLE_self_apply e.hom, ← appLE_comp_apply (colimit.ι G j) e.hom le_rfl h₁ h₁]
    exact appLE_congr_apply (he j) h₁ s
  refine ⟨fun f ↦ c.w f, h, fun {U s t} hst ↦ (hbij U).1 (colimit_ext fun j ↦ ?_),
    fun {U} t ht ↦ ?_⟩
  · rw [← appLE_self_apply (colimit.ι G j), ← appLE_self_apply (colimit.ι G j),
      key j s le_rfl (hge j U), key j t le_rfl (hge j U),
      ← map_appLE_apply (Y := c.pt) (c.ι.app j) le_rfl (hge j U),
      ← map_appLE_apply (Y := c.pt) (c.ι.app j) le_rfl (hge j U)]
    exact congrArg _ ((appLE_self_apply (Y := c.pt) (c.ι.app j) U s).trans
      ((hst j).trans (appLE_self_apply (Y := c.pt) (c.ι.app j) U t).symm))
  · obtain ⟨y, hy⟩ := exists_colimit_eq (G := G) (U := (Opens.map e.hom.base).obj U)
      (fun j ↦ (G.obj j).presheaf.map (homOfLE (hge j U)).op (t j)) (fun {i j} f k ↦ by
        have k' : (Opens.map (c.ι.app i).base).obj U ≤
            (Opens.map (G.map f).base).obj ((Opens.map (c.ι.app j).base).obj U) :=
          preimage_le (Z := c.pt) ((Category.id_comp _).trans (c.w f).symm) U
        rw [← ht f k', map_appLE_apply]
        exact (ConcreteCategory.comp_apply _ _ _).symm.trans
          (ConcreteCategory.congr_hom (Hom.map_appLE (G.map f) k (homOfLE (hge j U)).op) (t j)))
    obtain ⟨s, rfl⟩ := (hbij U).2 y
    refine ⟨s, fun j ↦ ?_⟩
    have := congrArg ((G.obj j).presheaf.map (homOfLE (hle j U)).op) (hy j)
    rw [← appLE_self_apply (colimit.ι G j), map_appLE_apply, key j s (hle j U) le_rfl] at this
    refine (appLE_self_apply (Y := c.pt) (c.ι.app j) U s).symm.trans (this.trans ?_)
    exact (ConcreteCategory.comp_apply _ _ _).symm.trans
      ((ConcreteCategory.congr_hom ((G.obj j).presheaf.map_comp _ _).symm _).trans
        ((ConcreteCategory.congr_hom ((G.obj j).presheaf.map_id _) _).trans
          (ConcreteCategory.id_apply _)))

end IsSectionwiseLimit

end AlgebraicGeometry.PresheafedSpace
