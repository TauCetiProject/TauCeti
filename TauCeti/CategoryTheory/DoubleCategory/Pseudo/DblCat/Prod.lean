/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Equivalence
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Terminal
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Prod

/-!
# Finite products and the diagonal in DblCat

`DblCat.prod` bundles the Cartesian product `D × E` as an object of the strict 2-category `DblCat`
of pseudo double categories, pseudo double functors, and tight transformations. It comes equipped
with strict projection morphisms `DblCat.fst` and `DblCat.snd`, the strict diagonal `DblCat.diag`,
and the hom-category isomorphism `DblCat.prodHomIso : IsoCat (K ⟶ prod D E) ((K ⟶ D) × (K ⟶ E))`.

For the terminal double category `DblCat.terminal`, the diagonal `diag terminal` is a strict
isomorphism of pseudo double categories (`DblCat.diagTerminalIso`) with inverse
`fst terminal terminal` (which equals `toTerminal`). The induced adjoint equivalence
`DblCat.diagTerminalEquivalence` shows that `fst terminal terminal` is both a right adjoint
(`DblCat.diagTerminalRightAdj`) and a left adjoint (`DblCat.diagTerminalLeftAdj`) to
`diag terminal` in `DblCat`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738, §2 and Proposition 6.8
  ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2), Proposition 6.17).
* M. Grandis and R. Paré, *Limits in double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **40** (1999), no. 3, 162–220, §1.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory Bicategory

namespace DblCat

/-- The binary product of two pseudo double categories, bundled as an object of `DblCat`. -/
-- Exposed to recover the tight and pseudo double category instances from the bundled object.
@[expose, implicit_reducible]
def prod (D E : DblCat.{u, v, w, x}) : DblCat.{u, v, w, x} := of (D × E)

@[simp]
theorem coe_prod (D E : DblCat.{u, v, w, x}) : (prod D E : Type u) = (D × E) := (rfl)

/-- First projection from a product double category in `DblCat`. -/
-- Exposed so the projected hom-category objects in `prodHomIso_functor_map` identify
-- the endpoints of the whiskered transformations in its statement.
@[expose] def fst (D E : DblCat.{u, v, w, x}) : prod D E ⟶ D :=
  (StrictPseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor

@[simp]
theorem fst_def (D E : DblCat.{u, v, w, x}) :
    fst D E = (StrictPseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor := (rfl)

/-- Second projection from a product double category in `DblCat`. -/
-- Exposed so the projected hom-category objects in `prodHomIso_functor_map` identify
-- the endpoints of the whiskered transformations in its statement.
@[expose] def snd (D E : DblCat.{u, v, w, x}) : prod D E ⟶ E :=
  (StrictPseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor

@[simp]
theorem snd_def (D E : DblCat.{u, v, w, x}) :
    snd D E = (StrictPseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor := (rfl)

/-- The diagonal double functor `D ⟶ prod D D` in `DblCat`. -/
def diag (D : DblCat.{u, v, w, x}) : D ⟶ prod D D :=
  (StrictPseudoDoubleFunctor.diag D).toPseudoDoubleFunctor

@[simp]
theorem diag_def (D : DblCat.{u, v, w, x}) :
    diag D = (StrictPseudoDoubleFunctor.diag D).toPseudoDoubleFunctor := (rfl)

/-- The binary product universal property, including tight transformations, as an isomorphism of
hom-categories in `DblCat`. -/
-- Exposed so `functor` and `inverse` compute via `PseudoDoubleFunctor.prodHomIso`.
@[expose] def prodHomIso (K D E : DblCat.{u, v, w, x}) :
    IsoCat (K ⟶ prod D E) ((K ⟶ D) × (K ⟶ E)) :=
  PseudoDoubleFunctor.prodHomIso K D E

@[simp]
theorem prodHomIso_functor_obj {K D E : DblCat.{u, v, w, x}} (H : K ⟶ prod D E) :
    (prodHomIso K D E).functor.obj H = (H ≫ fst D E, H ≫ snd D E) := (rfl)

@[simp]
theorem prodHomIso_functor_map {K D E : DblCat.{u, v, w, x}} {H₁ H₂ : K ⟶ prod D E}
    (ρ : H₁ ⟶ H₂) :
    (prodHomIso K D E).functor.map ρ = (ρ ▷ fst D E, ρ ▷ snd D E) := (rfl)

@[simp]
theorem prodHomIso_inverse_obj {K D E : DblCat.{u, v, w, x}} (p : (K ⟶ D) × (K ⟶ E)) :
    (prodHomIso K D E).inverse.obj p = PseudoDoubleFunctor.prod' p.1 p.2 := (rfl)

@[simp]
theorem prodHomIso_inverse_map {K D E : DblCat.{u, v, w, x}} {p q : (K ⟶ D) × (K ⟶ E)}
    (α : p ⟶ q) :
    (prodHomIso K D E).inverse.map α = PseudoDoubleFunctor.prodTrans α.1 α.2 := (rfl)

-- Simplify composites before the projection/diagonal definitions and `comp_def` unfold.
@[simp↓]
theorem prod'_comp_fst {K D E : DblCat.{u, v, w, x}} (F : K ⟶ D) (G : K ⟶ E) :
    PseudoDoubleFunctor.prod' F G ≫ fst D E = F := by
  rw [comp_def, fst_def, PseudoDoubleFunctor.prod'_comp_fst]

@[simp↓]
theorem prod'_comp_snd {K D E : DblCat.{u, v, w, x}} (F : K ⟶ D) (G : K ⟶ E) :
    PseudoDoubleFunctor.prod' F G ≫ snd D E = G := by
  rw [comp_def, snd_def, PseudoDoubleFunctor.prod'_comp_snd]

/-- Maps into a bundled product agree when both their projections agree. -/
theorem prod_ext {K D E : DblCat.{u, v, w, x}} {H₁ H₂ : K ⟶ prod D E}
    (h₁ : H₁ ≫ fst D E = H₂ ≫ fst D E)
    (h₂ : H₁ ≫ snd D E = H₂ ≫ snd D E) : H₁ = H₂ :=
  PseudoDoubleFunctor.prod_ext (by simpa only [comp_def, fst_def] using h₁)
    (by simpa only [comp_def, snd_def] using h₂)

@[simp↓]
theorem diag_comp_fst (D : DblCat.{u, v, w, x}) : diag D ≫ fst D D = 𝟙 D :=
  (StrictPseudoDoubleFunctor.comp_toPseudoDoubleFunctor _ _).symm.trans <|
    (congrArg StrictPseudoDoubleFunctor.toPseudoDoubleFunctor
      StrictPseudoDoubleFunctor.diag_comp_fst).trans
      StrictPseudoDoubleFunctor.id_toPseudoDoubleFunctor

@[simp↓]
theorem diag_comp_snd (D : DblCat.{u, v, w, x}) : diag D ≫ snd D D = 𝟙 D :=
  (StrictPseudoDoubleFunctor.comp_toPseudoDoubleFunctor _ _).symm.trans <|
    (congrArg StrictPseudoDoubleFunctor.toPseudoDoubleFunctor
      StrictPseudoDoubleFunctor.diag_comp_snd).trans
      StrictPseudoDoubleFunctor.id_toPseudoDoubleFunctor

@[simp↓]
theorem comp_diag {K D : DblCat.{u, v, w, x}} (F : K ⟶ D) :
    F ≫ diag D = PseudoDoubleFunctor.prod' F F :=
  PseudoDoubleFunctor.comp_diag F

/-! ### The diagonal of the terminal double category -/

/-- The diagonal of the terminal double category `terminal` is a strict isomorphism of pseudo
double categories with inverse `fst terminal terminal`. -/
-- Exposed so `hom` and `inv` reduce to `diag` and `fst` in equivalence and adjunction types.
@[expose] def diagTerminalIso :
    PseudoDoubleIso terminal.{u, w, x} (prod terminal.{u, w, x} terminal.{u, w, x}) :=
  @StrictPseudoDoubleFunctor.diagIsoOfSubsingleton terminal.{u, w, x} _ _
    (PseudoDoubleFunctor.subsingletonToTerminal (terminal.{u, w, x} × terminal.{u, w, x}))

@[simp]
theorem diagTerminalIso_hom :
    diagTerminalIso.{u, w, x}.hom = StrictPseudoDoubleFunctor.diag terminal.{u, w, x} :=
  (rfl)

@[simp]
theorem diagTerminalIso_inv :
    diagTerminalIso.{u, w, x}.inv =
      StrictPseudoDoubleFunctor.fst terminal.{u, w, x} terminal.{u, w, x} :=
  (rfl)

/-- The adjoint equivalence in `DblCat` induced by `diagTerminalIso`. -/
-- Exposed so `hom` and `inv` reduce to `diag` and `fst` in the induced adjunctions.
@[expose] def diagTerminalEquivalence :
    Bicategory.Equivalence terminal.{u, w, x} (prod terminal.{u, w, x} terminal.{u, w, x}) :=
  diagTerminalIso.toDoubleEquivalence

@[simp]
theorem diagTerminalEquivalence_hom :
    diagTerminalEquivalence.{u, w, x}.hom = diag terminal.{u, w, x} := (rfl)

@[simp]
theorem diagTerminalEquivalence_inv :
    diagTerminalEquivalence.{u, w, x}.inv = fst terminal.{u, w, x} terminal.{u, w, x} := (rfl)

/-- Composing `fst terminal terminal` with `diag terminal` is the identity on
`prod terminal terminal`. -/
theorem fst_comp_diag_terminal :
    fst terminal.{u, w, x} terminal.{u, w, x} ≫ diag terminal.{u, w, x} =
      𝟙 (prod terminal.{u, w, x} terminal.{u, w, x}) :=
  (StrictPseudoDoubleFunctor.comp_toPseudoDoubleFunctor _ _).symm.trans <|
    (congrArg StrictPseudoDoubleFunctor.toPseudoDoubleFunctor
      diagTerminalIso.{u, w, x}.inv_hom_id).trans
      StrictPseudoDoubleFunctor.id_toPseudoDoubleFunctor

/-- `fst terminal terminal` is right adjoint to `diag terminal` in `DblCat`. -/
def diagTerminalRightAdj :
    diag terminal.{u, w, x} ⊣ fst terminal.{u, w, x} terminal.{u, w, x} :=
  diagTerminalEquivalence.adj

@[simp]
theorem diagTerminalRightAdj_unit :
    diagTerminalRightAdj.{u, w, x}.unit =
      eqToHom (diag_comp_fst terminal.{u, w, x}).symm := by
  simp only [diagTerminalRightAdj, diagTerminalEquivalence,
    Bicategory.Equivalence.adj_unit, PseudoDoubleIso.toDoubleEquivalence_unit, eqToIso.hom]
  -- Both sides are `eqToHom` between definitionally equal composites.
  rfl

@[simp]
theorem diagTerminalRightAdj_counit :
    diagTerminalRightAdj.{u, w, x}.counit =
      eqToHom fst_comp_diag_terminal.{u, w, x} := by
  simp only [diagTerminalRightAdj, diagTerminalEquivalence,
    Bicategory.Equivalence.adj_counit, PseudoDoubleIso.toDoubleEquivalence_counit, eqToIso.hom]
  -- Both sides are `eqToHom` between definitionally equal composites.
  rfl

/-- `fst terminal terminal` is left adjoint to `diag terminal` in `DblCat`. -/
def diagTerminalLeftAdj :
    fst terminal.{u, w, x} terminal.{u, w, x} ⊣ diag terminal.{u, w, x} :=
  diagTerminalEquivalence.symm.adj

@[simp]
theorem diagTerminalLeftAdj_unit :
    diagTerminalLeftAdj.{u, w, x}.unit =
      eqToHom fst_comp_diag_terminal.{u, w, x}.symm := by
  rw [diagTerminalLeftAdj, Bicategory.Equivalence.adj_unit, Bicategory.Equivalence.symm_unit,
    Iso.symm_hom]
  simp only [diagTerminalEquivalence, PseudoDoubleIso.toDoubleEquivalence_counit, eqToIso.inv]
  -- Both sides are `eqToHom` between definitionally equal composites.
  rfl

@[simp]
theorem diagTerminalLeftAdj_counit :
    diagTerminalLeftAdj.{u, w, x}.counit =
      eqToHom (diag_comp_fst terminal.{u, w, x}) := by
  rw [diagTerminalLeftAdj, Bicategory.Equivalence.adj_counit, Bicategory.Equivalence.symm_counit,
    Iso.symm_hom]
  simp only [diagTerminalEquivalence, PseudoDoubleIso.toDoubleEquivalence_unit, eqToIso.inv]
  -- Both sides are `eqToHom` between definitionally equal composites.
  rfl

theorem fst_terminal_eq_toTerminal :
    fst terminal.{u, w, x} terminal.{u, w, x} =
      (StrictPseudoDoubleFunctor.toTerminal
        (prod terminal.{u, w, x} terminal.{u, w, x})).toPseudoDoubleFunctor :=
  (PseudoDoubleFunctor.subsingletonToTerminal
    (prod terminal.{u, w, x} terminal.{u, w, x})).elim _ _

end DblCat

end TauCeti
