/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Adjunction.Doctrinal
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Adjunction.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Equivalence

/-!
# Doctrinal adjunction in `DblCat`

This module characterizes adjunctions in the strict `2`-category `DblCat` of pseudo double
categories, pseudo double functors, and tight transformations:

* `TauCeti.DblCat.oplaxLaxAdjunctionEquiv`: adjunctions `F ⊣ G` in `DblCat` are equivalent to
  oplax–lax adjunctions `OplaxLaxAdjunction F.toOplax G.toLax` (Grandis–Paré [GP04, §4.1]).
* `TauCeti.DblCat.adjunctionOfLaxRightAdjoint`, `TauCeti.DblCat.exists_adjunction_iff_isIso_mates`,
  and `TauCeti.DblCat.exists_adjunction_ofLooseArrow_iff_isIso_mates`: doctrinal adjunction in
  `DblCat`, building on the colax–lax doctrinal adjunction construction in
  `TauCeti.CategoryTheory.DoubleCategory.Pseudo.Adjunction.Doctrinal` ([GP04, §3.3(a)] and the
  dual of [GP04, Theorem 3.6]) to upgrade a prelax left adjoint of `G : E ⟶ D` to a `DblCat`
  adjunction precisely when both inverse-mate comparison natural transformations are isomorphisms
  (Grandis–Paré [GP04, §4.1 and Theorem 4.3]).

## References

* M. Grandis and R. Paré, *Adjoint for double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **45** (2004), no. 3, 193–240, §3.3(a), Theorem 3.6, §4.1, and
  Theorem 4.3.
-/

public section

universe u v w x

namespace TauCeti.DblCat

open CategoryTheory Bicategory

variable {D E : DblCat.{u, v, w, x}}

section OplaxLax

/-- An oplax–lax adjunction between pseudo double functors induces an adjunction in `DblCat`. -/
def adjunctionOfOplaxLax {F : D ⟶ E} {G : E ⟶ D}
    (adj : OplaxLaxAdjunction F.toOplax G.toLax) : Bicategory.Adjunction F G :=
  adjunctionOfLooseArrow adj.pseudoUnit adj.pseudoCounit adj.adj₁
    adj.pseudoUnit_toLooseArrowNatTrans adj.pseudoCounit_toLooseArrowNatTrans

@[simp]
theorem adjunctionOfOplaxLax_unit {F : D ⟶ E} {G : E ⟶ D}
    (adj : OplaxLaxAdjunction F.toOplax G.toLax) :
    (adjunctionOfOplaxLax adj).unit = adj.pseudoUnit :=
  adjunctionOfLooseArrow_unit _ _ _ _ _

@[simp]
theorem adjunctionOfOplaxLax_counit {F : D ⟶ E} {G : E ⟶ D}
    (adj : OplaxLaxAdjunction F.toOplax G.toLax) :
    (adjunctionOfOplaxLax adj).counit = adj.pseudoCounit :=
  adjunctionOfLooseArrow_counit _ _ _ _ _

@[simp]
theorem toTight_adjunctionOfOplaxLax {F : D ⟶ E} {G : E ⟶ D}
    (adj : OplaxLaxAdjunction F.toOplax G.toLax) :
    (adjunctionOfOplaxLax adj).toTight = adj.adj₀ := by
  apply CategoryTheory.Adjunction.ext
  rw [Bicategory.Adjunction.toTight_unit, adjunctionOfOplaxLax_unit]
  exact (congrArg PrelaxTightTrans.toNatTrans
    (OplaxLaxAdjunction.pseudoUnit_toPrelaxTightTrans adj)).trans adj.unit_toNatTrans

@[simp]
theorem toLooseArrow_adjunctionOfOplaxLax {F : D ⟶ E} {G : E ⟶ D}
    (adj : OplaxLaxAdjunction F.toOplax G.toLax) :
    (adjunctionOfOplaxLax adj).toLooseArrow = adj.adj₁ :=
  toLooseArrow_adjunctionOfLooseArrow _ _ _ _ _

end OplaxLax

end TauCeti.DblCat

namespace CategoryTheory.Bicategory.Adjunction

open TauCeti

variable {D E : DblCat.{u, v, w, x}}

/-- Unpack an adjunction in `DblCat` into an oplax–lax adjunction between the underlying pseudo
double functors. -/
def toOplaxLax {F : D ⟶ E} {G : E ⟶ D} (adj : Bicategory.Adjunction F G) :
    OplaxLaxAdjunction F.toOplax G.toLax :=
  let padj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor :=
    { adj₀ := adj.toTight
      adj₁ := adj.toLooseArrow
      adj₁_unit_app_left := fun X => by
        simpa using adj.toDoubleAdjunctionData.looseArrow_unit_app_left X
      adj₁_unit_app_right := fun X => by
        simpa using adj.toDoubleAdjunctionData.looseArrow_unit_app_right X
      adj₁_counit_app_left := fun Y => by
        simpa using adj.toDoubleAdjunctionData.looseArrow_counit_app_left Y
      adj₁_counit_app_right := fun Y => by
        simpa using adj.toDoubleAdjunctionData.looseArrow_counit_app_right Y }
  OplaxLaxAdjunction.ofPseudoUnit padj adj.unit <| by
    apply (PrelaxTightTrans.mapLooseArrowFunctor D D).map_injective
    dsimp only [PrelaxTightTrans.mapLooseArrowFunctor]
    exact adj.toLooseArrow_unit.symm.trans padj.unit_toLooseArrowNatTrans.symm

@[simp]
theorem toOplaxLax_adj₀ {F : D ⟶ E} {G : E ⟶ D} (adj : Bicategory.Adjunction F G) :
    adj.toOplaxLax.adj₀ = adj.toTight := by
  rw [toOplaxLax, OplaxLaxAdjunction.ofPseudoUnit_toPrelaxAdjunction]

@[simp]
theorem toOplaxLax_adj₁ {F : D ⟶ E} {G : E ⟶ D} (adj : Bicategory.Adjunction F G) :
    adj.toOplaxLax.adj₁ = adj.toLooseArrow := by
  rw [toOplaxLax, OplaxLaxAdjunction.ofPseudoUnit_toPrelaxAdjunction]

@[simp]
theorem toOplaxLax_pseudoUnit {F : D ⟶ E} {G : E ⟶ D} (adj : Bicategory.Adjunction F G) :
    adj.toOplaxLax.pseudoUnit = adj.unit := by
  apply LaxTightTrans.ext_toPrelax
  apply (PrelaxTightTrans.mapLooseArrowFunctor D D).map_injective
  dsimp only [PrelaxTightTrans.mapLooseArrowFunctor]
  rw [OplaxLaxAdjunction.pseudoUnit_toLooseArrowNatTrans, toOplaxLax_adj₁]
  exact adj.toLooseArrow_unit

@[simp]
theorem toOplaxLax_pseudoCounit {F : D ⟶ E} {G : E ⟶ D} (adj : Bicategory.Adjunction F G) :
    adj.toOplaxLax.pseudoCounit = adj.counit := by
  apply LaxTightTrans.ext_toPrelax
  apply (PrelaxTightTrans.mapLooseArrowFunctor E E).map_injective
  dsimp only [PrelaxTightTrans.mapLooseArrowFunctor]
  rw [OplaxLaxAdjunction.pseudoCounit_toLooseArrowNatTrans, toOplaxLax_adj₁]
  exact adj.toLooseArrow_counit

end CategoryTheory.Bicategory.Adjunction

namespace TauCeti.DblCat

open CategoryTheory Bicategory

variable {D E : DblCat.{u, v, w, x}}

section Doctrinal

/-- Adjunctions in `DblCat` are equivalent to oplax–lax adjunctions between the underlying
pseudo double functors. -/
def oplaxLaxAdjunctionEquiv (F : D ⟶ E) (G : E ⟶ D) :
    OplaxLaxAdjunction F.toOplax G.toLax ≃ Bicategory.Adjunction F G where
  toFun := adjunctionOfOplaxLax
  invFun := Bicategory.Adjunction.toOplaxLax
  left_inv adj := OplaxLaxAdjunction.ext (PrelaxAdjunction.ext
    (by rw [Bicategory.Adjunction.toOplaxLax_adj₀, toTight_adjunctionOfOplaxLax])
    (by rw [Bicategory.Adjunction.toOplaxLax_adj₁, toLooseArrow_adjunctionOfOplaxLax]))
  right_inv adj := Bicategory.Adjunction.toLooseArrow_injective (by
    apply CategoryTheory.Adjunction.ext
    rw [Bicategory.Adjunction.toLooseArrow_unit, adjunctionOfOplaxLax_unit,
      adj.toOplaxLax_pseudoUnit, adj.toLooseArrow_unit])

@[simp]
theorem oplaxLaxAdjunctionEquiv_apply {F : D ⟶ E} {G : E ⟶ D}
    (adj : OplaxLaxAdjunction F.toOplax G.toLax) :
    oplaxLaxAdjunctionEquiv F G adj = adjunctionOfOplaxLax adj :=
  (rfl)

@[simp]
theorem oplaxLaxAdjunctionEquiv_symm_apply {F : D ⟶ E} {G : E ⟶ D}
    (adj : Bicategory.Adjunction F G) :
    (oplaxLaxAdjunctionEquiv F G).symm adj = adj.toOplaxLax :=
  (rfl)

/-- Doctrinal adjunction in `DblCat`: when both inverse-mate comparison natural transformations
are invertible, a prelax left adjoint of `G : E ⟶ D` upgrades to a pseudo double functor
`PseudoDoubleFunctor.ofLaxRightAdjoint G.toLax adj` left adjoint to `G` in `DblCat`. -/
noncomputable def adjunctionOfLaxRightAdjoint {F : PrelaxDoubleFunctor D E} (G : E ⟶ D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    [hUnit : IsIso ((mateEquiv adj.adj₀ adj.adj₁).symm G.toLax.mapUnitNatTrans)]
    [hComp : IsIso ((mateEquiv adj.adjPair adj.adj₁).symm G.toLax.mapCompNatTrans)] :
    Bicategory.Adjunction (PseudoDoubleFunctor.ofLaxRightAdjoint G.toLax adj
      (hUnit := hUnit) (hComp := hComp) : D ⟶ E) G :=
  let adj' : PrelaxAdjunction F G.toLax.toPrelaxDoubleFunctor := adj
  adjunctionOfOplaxLax (cast
    (congrArg (fun X => OplaxLaxAdjunction X G.toLax)
      (PseudoDoubleFunctor.ofLaxRightAdjoint_toOplax G.toLax adj'
        (hUnit := hUnit) (hComp := hComp)).symm)
    (OplaxLaxAdjunction.ofLaxRightAdjoint G.toLax adj'))

private theorem adjunctionOfLaxRightAdjoint_proj_heq {F : PrelaxDoubleFunctor D E} (G : E ⟶ D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    [hUnit : IsIso ((mateEquiv adj.adj₀ adj.adj₁).symm G.toLax.mapUnitNatTrans)]
    [hComp : IsIso ((mateEquiv adj.adjPair adj.adj₁).symm G.toLax.mapCompNatTrans)]
    {β : PrelaxDoubleFunctor D E → Sort*}
    (f : ∀ {Fp : D ⟶ E}, Bicategory.Adjunction Fp G → β Fp.toPrelaxDoubleFunctor)
    (g : ∀ {F' : PrelaxDoubleFunctor D E},
      PrelaxAdjunction F' G.toLax.toPrelaxDoubleFunctor → β F')
    (hfg : ∀ {Fp : D ⟶ E} (A : OplaxLaxAdjunction Fp.toOplax G.toLax),
      f (adjunctionOfOplaxLax A) = g A.toPrelaxAdjunction) :
    HEq (f (adjunctionOfLaxRightAdjoint G adj)) (g adj) := by
  let adj' : PrelaxAdjunction F G.toLax.toPrelaxDoubleFunctor := adj
  have key : ∀ {Fp : D ⟶ E} {Fo : OplaxDoubleFunctor D E} (h : Fo = Fp.toOplax)
      (A : OplaxLaxAdjunction Fo G.toLax),
      HEq (f (adjunctionOfOplaxLax
        (cast (congrArg (fun X => OplaxLaxAdjunction X G.toLax) h) A)))
        (g A.toPrelaxAdjunction) := by
    rintro Fp _ rfl A
    exact heq_of_eq (hfg A)
  rw [adjunctionOfLaxRightAdjoint]
  exact (key (PseudoDoubleFunctor.ofLaxRightAdjoint_toOplax G.toLax adj'
    (hUnit := hUnit) (hComp := hComp)).symm
    (OplaxLaxAdjunction.ofLaxRightAdjoint G.toLax adj')).trans
    (heq_of_eq (congrArg g
      (OplaxLaxAdjunction.ofLaxRightAdjoint_toPrelaxAdjunction G.toLax adj')))

/-- The tight adjunction underlying `adjunctionOfLaxRightAdjoint G adj` is `adj.adj₀`, up to
heterogeneous equality across the cast of the left adjoint. -/
theorem toTight_adjunctionOfLaxRightAdjoint {F : PrelaxDoubleFunctor D E} (G : E ⟶ D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    [IsIso ((mateEquiv adj.adj₀ adj.adj₁).symm G.toLax.mapUnitNatTrans)]
    [IsIso ((mateEquiv adj.adjPair adj.adj₁).symm G.toLax.mapCompNatTrans)] :
    (adjunctionOfLaxRightAdjoint G adj).toTight ≍ adj.adj₀ :=
  adjunctionOfLaxRightAdjoint_proj_heq G adj
    (β := fun F' => F'.toFunctor ⊣ G.toFunctor)
    (fun A => A.toTight) (fun A => A.adj₀) (fun A => toTight_adjunctionOfOplaxLax A)

/-- The loose-arrow adjunction underlying `adjunctionOfLaxRightAdjoint G adj` is `adj.adj₁`, up to
heterogeneous equality across the cast of the left adjoint. -/
theorem toLooseArrow_adjunctionOfLaxRightAdjoint {F : PrelaxDoubleFunctor D E} (G : E ⟶ D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    [IsIso ((mateEquiv adj.adj₀ adj.adj₁).symm G.toLax.mapUnitNatTrans)]
    [IsIso ((mateEquiv adj.adjPair adj.adj₁).symm G.toLax.mapCompNatTrans)] :
    (adjunctionOfLaxRightAdjoint G adj).toLooseArrow ≍ adj.adj₁ :=
  adjunctionOfLaxRightAdjoint_proj_heq G adj
    (β := fun F' => F'.mapLooseArrow ⊣ G.toPrelaxDoubleFunctor.mapLooseArrow)
    (fun A => A.toLooseArrow) (fun A => A.adj₁) (fun A => toLooseArrow_adjunctionOfOplaxLax A)

/-- The prelax unit underlying `adjunctionOfLaxRightAdjoint G adj` is `adj.unit`, up to
heterogeneous equality across the cast of the left adjoint. -/
theorem adjunctionOfLaxRightAdjoint_unit_toPrelaxTightTrans {F : PrelaxDoubleFunctor D E}
    (G : E ⟶ D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    [IsIso ((mateEquiv adj.adj₀ adj.adj₁).symm G.toLax.mapUnitNatTrans)]
    [IsIso ((mateEquiv adj.adjPair adj.adj₁).symm G.toLax.mapCompNatTrans)] :
    (adjunctionOfLaxRightAdjoint G adj).unit.toPrelaxTightTrans ≍ adj.unit :=
  adjunctionOfLaxRightAdjoint_proj_heq G adj
    (β := fun F' => PrelaxDoubleFunctor.id D ⟶ F'.comp G.toPrelaxDoubleFunctor)
    (fun A => A.unit.toPrelaxTightTrans) (fun A => A.unit)
    (fun A => (congrArg (·.toPrelaxTightTrans) (adjunctionOfOplaxLax_unit A)).trans
      (OplaxLaxAdjunction.pseudoUnit_toPrelaxTightTrans A))

/-- The prelax counit underlying `adjunctionOfLaxRightAdjoint G adj` is `adj.counit`, up to
heterogeneous equality across the cast of the left adjoint. -/
theorem adjunctionOfLaxRightAdjoint_counit_toPrelaxTightTrans {F : PrelaxDoubleFunctor D E}
    (G : E ⟶ D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    [IsIso ((mateEquiv adj.adj₀ adj.adj₁).symm G.toLax.mapUnitNatTrans)]
    [IsIso ((mateEquiv adj.adjPair adj.adj₁).symm G.toLax.mapCompNatTrans)] :
    (adjunctionOfLaxRightAdjoint G adj).counit.toPrelaxTightTrans ≍ adj.counit :=
  adjunctionOfLaxRightAdjoint_proj_heq G adj
    (β := fun F' => G.toPrelaxDoubleFunctor.comp F' ⟶ PrelaxDoubleFunctor.id E)
    (fun A => A.counit.toPrelaxTightTrans) (fun A => A.counit)
    (fun A => (congrArg (·.toPrelaxTightTrans) (adjunctionOfOplaxLax_counit A)).trans
      (OplaxLaxAdjunction.pseudoCounit_toPrelaxTightTrans A))

/-- A prelax adjunction `adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor` upgrades to a `DblCat`
adjunction with right adjoint `G` iff both inverse-mate comparison transformations are
isomorphisms. -/
theorem exists_adjunction_iff_isIso_mates {F : PrelaxDoubleFunctor D E} (G : E ⟶ D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) :
    (∃ (Fp : D ⟶ E) (A : Bicategory.Adjunction Fp G),
        Fp.toPrelaxDoubleFunctor = F ∧ A.toTight ≍ adj.adj₀ ∧ A.toLooseArrow ≍ adj.adj₁) ↔
      IsIso ((mateEquiv adj.adj₀ adj.adj₁).symm G.toLax.mapUnitNatTrans) ∧
        IsIso ((mateEquiv adj.adjPair adj.adj₁).symm G.toLax.mapCompNatTrans) := by
  constructor
  · rintro ⟨Fp, A, rfl, h₀, h₁⟩
    have hp : A.toOplaxLax.toPrelaxAdjunction = adj := PrelaxAdjunction.ext
      (by rw [A.toOplaxLax_adj₀]; exact eq_of_heq h₀)
      (by rw [A.toOplaxLax_adj₁]; exact eq_of_heq h₁)
    have hF : Fp.toOplax = OplaxDoubleFunctor.ofLaxRightAdjoint G.toLax adj :=
      (OplaxDoubleFunctor.eq_ofLaxRightAdjoint A.toOplaxLax).trans
        (congrArg (OplaxDoubleFunctor.ofLaxRightAdjoint G.toLax) hp)
    exact (PseudoDoubleFunctor.exists_toOplax_eq_ofLaxRightAdjoint_iff G.toLax adj).mp ⟨Fp, hF⟩
  · rintro ⟨hUnit, hComp⟩
    let adj' : PrelaxAdjunction F G.toLax.toPrelaxDoubleFunctor := adj
    have : IsIso ((mateEquiv adj'.adj₀ adj'.adj₁).symm G.toLax.mapUnitNatTrans) := hUnit
    have : IsIso ((mateEquiv adj'.adjPair adj'.adj₁).symm G.toLax.mapCompNatTrans) := hComp
    exact ⟨_, adjunctionOfLaxRightAdjoint G adj,
      PseudoDoubleFunctor.ofLaxRightAdjoint_toPrelaxDoubleFunctor G.toLax adj',
      toTight_adjunctionOfLaxRightAdjoint G adj,
      toLooseArrow_adjunctionOfLaxRightAdjoint G adj⟩

/-- Raw-functor form of doctrinal adjunction in `DblCat`: given functors `F₀ : D ⥤ E` and
`F₁ : LooseArrow D ⥤ LooseArrow E` commuting strictly with `src` and `tgt`, left adjoint to
`G.toFunctor` and `G.mapLooseArrow` with compatible units, they lift to a `DblCat` adjunction
with right adjoint `G` iff both inverse-mate comparison transformations are isomorphisms. -/
theorem exists_adjunction_ofLooseArrow_iff_isIso_mates (G : E ⟶ D) (F₀ : D ⥤ E)
    (F₁ : LooseArrow.{u, v, w, x} D ⥤ LooseArrow.{u, v, w, x} E)
    (hsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (htgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    (adj₀ : F₀ ⊣ G.toFunctor) (adj₁ : F₁ ⊣ G.toPrelaxDoubleFunctor.mapLooseArrow)
    (hunit_left : ∀ X : LooseArrow D, (adj₁.unit.app X).left ≍ adj₀.unit.app X.src)
    (hunit_right : ∀ X : LooseArrow D, (adj₁.unit.app X).right ≍ adj₀.unit.app X.tgt) :
    (∃ (Fp : D ⟶ E) (A : Bicategory.Adjunction Fp G),
        Fp.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.ofLooseArrow F₀ F₁ hsrc htgt ∧
          A.toTight ≍ adj₀ ∧
          A.toLooseArrow ≍ adj₁.ofNatIsoLeft (eqToIso
            (PrelaxDoubleFunctor.ofLooseArrow_mapLooseArrow F₀ F₁ hsrc htgt).symm)) ↔
      let adj := PrelaxAdjunction.ofLooseArrowLeft G.toPrelaxDoubleFunctor
        F₀ F₁ hsrc htgt adj₀ adj₁ hunit_left hunit_right
      IsIso ((mateEquiv adj.adj₀ adj.adj₁).symm G.toLax.mapUnitNatTrans) ∧
        IsIso ((mateEquiv adj.adjPair adj.adj₁).symm G.toLax.mapCompNatTrans) := by
  have hiff := exists_adjunction_iff_isIso_mates G
    (PrelaxAdjunction.ofLooseArrowLeft G.toPrelaxDoubleFunctor F₀ F₁ hsrc htgt adj₀ adj₁
      hunit_left hunit_right)
  conv at hiff =>
    lhs
    simp only [PrelaxAdjunction.ofLooseArrowLeft_adj₀, PrelaxAdjunction.ofLooseArrowLeft_adj₁]
  exact hiff

end Doctrinal

end TauCeti.DblCat
