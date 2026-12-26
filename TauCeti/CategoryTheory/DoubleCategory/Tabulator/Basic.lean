/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Flat
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.LooseArrow.Basic

/-!
# Tabulators of loose arrows

A *tabulator* (`TauCeti.Tabulator m`) of a loose arrow `m : Loose a b` in a pseudo double category
`D` is an object `T` with tight arrows `l : T ⟶ a`, `r : T ⟶ b` and a cell
`τ : Cell (looseId T) m l r` such that every cell `θ : Cell (looseId h) m f g` factors as
`vcomp (unitCell u) τ` for a unique tight arrow `u : h ⟶ T` with `u ≫ l = f` and `u ≫ r = g`.
This is the one-dimensional universal property of a tabulator in the sense of Grandis and Paré.

Equivalently, a tabulator of `m` is a terminal object of the category of costructured arrows
from the loose-unit functor `PseudoDoubleCategory.unit D : D ⥤ LooseArrow D` to `m`
(`Tabulator.isTerminal`, `Tabulator.ofIsTerminal`). Consequently every loose arrow has a
tabulator (`TauCeti.HasTabulators D`) exactly when the loose-unit functor has a right adjoint
(`TauCeti.hasTabulators_iff_isLeftAdjoint_unit`). Chosen tabulators assemble into the right
adjoint `TauCeti.tab D : LooseArrow D ⥤ D` (`TauCeti.tabAdjunction`), whose legs are natural
transformations to the source and target functors (`TauCeti.tabLeft`, `TauCeti.tabRight`).

Tabulators are bundled with their chosen factorizations, like restrictions and extensions; they
are extensional in their apex, legs and cell (`Tabulator.ext`) and unique up to unique isomorphism
compatible with the legs and cells (`Tabulator.uniqueUpToIso`). Joint monicity of the legs is
therefore a property of the loose arrow and not of the chosen tabulator
(`Tabulator.jointlyMono₂_iff_jointlyMono₂`). In a flat pseudo double category the legs of a
tabulator are jointly monic (`Tabulator.hom_ext_of_isFlat`, `Tabulator.jointlyMono₂_of_isFlat`).

## Main declarations

* `TauCeti.Tabulator`: a tabulator of a loose arrow, with its factorization `Tabulator.lift`.
* `TauCeti.Tabulator.homEquiv`: tight arrows into the apex correspond to morphisms from loose
  units to `m` in `LooseArrow D`.
* `TauCeti.Tabulator.uniqueUpToIso`: the canonical isomorphism between the apexes of two
  tabulators of the same loose arrow.
* `TauCeti.HasTabulators`, `TauCeti.hasTabulators_iff_isLeftAdjoint_unit`, `TauCeti.tab`,
  `TauCeti.tabAdjunction`.

## References

* M. Grandis and R. Paré, *Limits in double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **40** (1999), no. 3, 162–220, §5.3.
* E. Aleiferi, *Cartesian double categories with an emphasis on characterizing spans*, PhD thesis,
  Dalhousie University, 2018 ([arXiv:1809.06940](https://arxiv.org/abs/1809.06940)),
  Definition 5.1.1.
* M. Lambert, *Double categories of relations*, Theory and Applications of Categories **38**
  (2022), no. 33, 1249–1283 ([arXiv:2107.07621](https://arxiv.org/abs/2107.07621)),
  Definition 4.1.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory Limits PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

section Struct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- A tabulator of `m : Loose a b`: an apex `pt` with legs `left : pt ⟶ a`, `right : pt ⟶ b` and
a cell `cell : Cell (looseId pt) m left right` through which every cell
`θ : Cell (looseId h) m f g` factors as `vcomp (unitCell u) cell` for a unique `u : h ⟶ pt` with
`u ≫ left = f` and `u ≫ right = g`. The chosen factorization is `lift θ`. -/
structure Tabulator {a b : D} (m : Loose a b) where
  /-- The apex of the tabulator. -/
  pt : D
  /-- The leg to the source of the loose arrow. -/
  left : pt ⟶ a
  /-- The leg to the target of the loose arrow. -/
  right : pt ⟶ b
  /-- The universal cell from the loose unit on the apex. -/
  cell : Cell (looseId pt) m left right
  /-- The factorization of a cell from a loose unit through `cell`. -/
  lift : ∀ {h : D} {f : h ⟶ a} {g : h ⟶ b}, Cell (looseId h) m f g → (h ⟶ pt)
  lift_left : ∀ {h : D} {f : h ⟶ a} {g : h ⟶ b} (θ : Cell (looseId h) m f g),
    lift θ ≫ left = f
  lift_right : ∀ {h : D} {f : h ⟶ a} {g : h ⟶ b} (θ : Cell (looseId h) m f g),
    lift θ ≫ right = g
  unitCell_lift_vcomp : ∀ {h : D} {f : h ⟶ a} {g : h ⟶ b} (θ : Cell (looseId h) m f g),
    vcomp (unitCell (lift θ)) cell (lift_left θ) (lift_right θ) = θ
  lift_unique : ∀ {h : D} {f : h ⟶ a} {g : h ⟶ b} (θ : Cell (looseId h) m f g) (u : h ⟶ pt)
    (hl : u ≫ left = f) (hr : u ≫ right = g), vcomp (unitCell u) cell hl hr = θ → u = lift θ

attribute [reassoc (attr := simp)] Tabulator.lift_left Tabulator.lift_right
attribute [simp] Tabulator.unitCell_lift_vcomp

namespace Tabulator

/-- Two tabulators of the same loose arrow with the same apex, legs and cell are equal. -/
@[ext (iff := false)]
theorem ext {a b : D} {m : Loose a b} {T₁ T₂ : Tabulator m} (hpt : T₁.pt = T₂.pt)
    (hl : T₁.left ≍ T₂.left) (hr : T₁.right ≍ T₂.right) (hc : T₁.cell ≍ T₂.cell) :
    T₁ = T₂ := by
  rcases T₁ with ⟨p₁, l₁, r₁, c₁, lift₁, hl₁, hr₁, hv₁, hu₁⟩
  rcases T₂ with ⟨p₂, l₂, r₂, c₂, lift₂, hl₂, hr₂, hv₂, hu₂⟩
  dsimp at hpt hl hr hc
  subst hpt
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hr
  obtain rfl := eq_of_heq hc
  congr
  funext h f g θ
  exact (hu₁ θ (lift₂ θ) (hl₂ θ) (hr₂ θ) (hv₂ θ)).symm

variable {a b : D} {m : Loose a b} (T : Tabulator m)

/-- Factoring the composite of a unit cell with the tabulator cell recovers the tight arrow. -/
@[simp]
theorem lift_unitCell_vcomp_cell {h : D} (u : h ⟶ T.pt) {f : h ⟶ a} {g : h ⟶ b}
    (hl : u ≫ T.left = f) (hr : u ≫ T.right = g) :
    T.lift (vcomp (unitCell u) T.cell hl hr) = u :=
  (T.lift_unique _ u hl hr rfl).symm

/-- Tight arrows into the apex of a tabulator are determined by their composites with the legs
together with the cell they induce. -/
theorem hom_ext {h : D} {u v : h ⟶ T.pt} {f : h ⟶ a} {g : h ⟶ b}
    (hlu : u ≫ T.left = f) (hru : u ≫ T.right = g) (hlv : v ≫ T.left = f)
    (hrv : v ≫ T.right = g)
    (hc : vcomp (unitCell u) T.cell hlu hru = vcomp (unitCell v) T.cell hlv hrv) : u = v := by
  rw [← T.lift_unitCell_vcomp_cell u hlu hru, hc, T.lift_unitCell_vcomp_cell]

/-- In a flat pseudo double category the legs of a tabulator are jointly monic. -/
theorem hom_ext_of_isFlat [IsFlat D] {h : D} {u v : h ⟶ T.pt}
    (hl : u ≫ T.left = v ≫ T.left) (hr : u ≫ T.right = v ≫ T.right) : u = v :=
  T.hom_ext hl hr rfl rfl (Subsingleton.elim _ _)

/-- In a flat pseudo double category the legs of a tabulator are jointly monic. -/
instance jointlyMono₂_of_isFlat [IsFlat D] : JointlyMono₂ T.left T.right :=
  ⟨fun _ _ _ hl hr => T.hom_ext_of_isFlat hl hr⟩

end Tabulator

/-- A pseudo double category *has tabulators* when every loose arrow has a tabulator. -/
class HasTabulators (D : Type u) [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D] :
    Prop where
  nonempty_tabulator : ∀ {a b : D} (m : Loose a b), Nonempty (Tabulator m)

/-- A chosen tabulator of a loose arrow in a pseudo double category with tabulators. -/
noncomputable def tabulator [HasTabulators D] {a b : D} (m : Loose a b) : Tabulator m :=
  Classical.choice (HasTabulators.nonempty_tabulator m)

end Struct

section Pseudo

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

namespace Tabulator

variable {a b : D} {m : Loose a b} (T : Tabulator m)

/-- Factorization through a tabulator is natural in the domain: precomposing a cell with a unit
cell precomposes its factorization with the tight arrow. -/
@[simp]
theorem lift_unitCell_vcomp {h' h : D} (k : h' ⟶ h) {f : h ⟶ a} {g : h ⟶ b} {f' : h' ⟶ a}
    {g' : h' ⟶ b} (θ : Cell (looseId h) m f g) (hf : k ≫ f = f') (hg : k ≫ g = g') :
    T.lift (vcomp (unitCell k) θ hf hg) = k ≫ T.lift θ := by
  refine (T.lift_unique _ (k ≫ T.lift θ) (by simp [hf]) (by simp [hg]) ?_).symm
  rw [← unitCell_comp k (T.lift θ) rfl,
    vcomp_assoc (hf₂₃ := T.lift_left θ) (hg₂₃ := T.lift_right θ), T.unitCell_lift_vcomp]

/-- The tabulator cell factors through itself via the identity. -/
@[simp]
theorem lift_cell : T.lift T.cell = 𝟙 T.pt := by
  refine (T.lift_unique T.cell (𝟙 T.pt) (Category.id_comp _) (Category.id_comp _) ?_).symm
  rw [unitCell_id]
  exact id_vcomp T.cell

/-- The tabulator cell as a morphism from the loose unit on the apex to `m` in `LooseArrow D`. -/
-- Exposed so that the components of `looseArrowHom` reduce to the legs and the cell, which the
-- statements of `looseArrowHom_left`, `looseArrowHom_right` and `looseArrowHom_cell` require.
@[expose]
def looseArrowHom : (unit D).obj T.pt ⟶ (⟨a, b, m⟩ : LooseArrow D) :=
  ⟨T.left, T.right, T.cell⟩

@[simp]
theorem looseArrowHom_left : T.looseArrowHom.left = T.left := (rfl)

@[simp]
theorem looseArrowHom_right : T.looseArrowHom.right = T.right := (rfl)

@[simp]
theorem looseArrowHom_cell : T.looseArrowHom.cell = T.cell := (rfl)

/-- Tight arrows into the apex of a tabulator of `m` correspond to morphisms from loose units to
`m` in `LooseArrow D`, by composition with the tabulator cell. -/
def homEquiv (h : D) : (h ⟶ T.pt) ≃ ((unit D).obj h ⟶ (⟨a, b, m⟩ : LooseArrow D)) where
  toFun u := (unit D).map u ≫ T.looseArrowHom
  invFun φ := T.lift φ.cell
  left_inv u := T.lift_unitCell_vcomp_cell u rfl rfl
  right_inv φ := LooseArrow.hom_ext (T.lift_left _) (T.lift_right _) <|
    (cast_vcomp (unitCell (T.lift φ.cell)) T.cell rfl rfl _ _).trans
      (T.unitCell_lift_vcomp φ.cell)

@[simp]
theorem homEquiv_apply {h : D} (u : h ⟶ T.pt) :
    T.homEquiv h u = (unit D).map u ≫ T.looseArrowHom := (rfl)

@[simp]
theorem homEquiv_symm_apply {h : D} (φ : (unit D).obj h ⟶ (⟨a, b, m⟩ : LooseArrow D)) :
    (T.homEquiv h).symm φ = T.lift φ.cell := (rfl)

/-- The bijection `Tabulator.homEquiv` is natural in the domain. -/
theorem homEquiv_comp {h' h : D} (k : h' ⟶ h) (u : h ⟶ T.pt) :
    T.homEquiv h' (k ≫ u) = (unit D).map k ≫ T.homEquiv h u := by
  rw [homEquiv_apply, homEquiv_apply, Functor.map_comp, Category.assoc]

/-- The inverse of `Tabulator.homEquiv` is natural in the domain. -/
theorem homEquiv_symm_comp {h' h : D} (k : h' ⟶ h)
    (φ : (unit D).obj h ⟶ (⟨a, b, m⟩ : LooseArrow D)) :
    (T.homEquiv h').symm ((unit D).map k ≫ φ) = k ≫ (T.homEquiv h).symm φ :=
  T.lift_unitCell_vcomp k φ.cell rfl rfl

/-- The tabulator cell corresponds to the identity of the apex under `Tabulator.homEquiv`. -/
theorem homEquiv_id : T.homEquiv T.pt (𝟙 T.pt) = T.looseArrowHom := by
  rw [homEquiv_apply, (unit D).map_id, Category.id_comp]

/-- A tabulator is a terminal object of the category of costructured arrows from the loose-unit
functor to `m`. -/
def isTerminal : IsTerminal (CostructuredArrow.mk T.looseArrowHom) :=
  IsTerminal.ofUniqueHom
    (fun Y => CostructuredArrow.homMk ((T.homEquiv Y.left).symm Y.hom)
      ((T.homEquiv Y.left).apply_symm_apply Y.hom))
    (fun Y φ => CostructuredArrow.hom_ext _ _ <|
      (T.homEquiv Y.left).eq_symm_apply.mpr (CostructuredArrow.w φ))

/-- A terminal costructured arrow from the loose-unit functor to `m` is a tabulator of `m`. -/
-- Exposed so that the apex and the legs of `ofIsTerminal hc` reduce to those of `c`, which the
-- statements of `ofIsTerminal_pt` and `ofIsTerminal_looseArrowHom` require.
@[expose]
noncomputable def ofIsTerminal {c : CostructuredArrow (unit D) (⟨a, b, m⟩ : LooseArrow D)}
    (hc : IsTerminal c) : Tabulator m where
  pt := c.left
  left := c.hom.left
  right := c.hom.right
  cell := c.hom.cell
  lift θ := (hc.from (CostructuredArrow.mk (⟨_, _, θ⟩ : (unit D).obj _ ⟶ _))).left
  lift_left θ := congrArg LooseArrow.Hom.left (CostructuredArrow.w (hc.from _))
  lift_right θ := congrArg LooseArrow.Hom.right (CostructuredArrow.w (hc.from _))
  unitCell_lift_vcomp θ := by
    have := LooseArrow.cell_cast_eq_of_eq (CostructuredArrow.w (hc.from
      (CostructuredArrow.mk (⟨_, _, θ⟩ : (unit D).obj _ ⟶ (⟨a, b, m⟩ : LooseArrow D)))))
    exact (cast_vcomp (unitCell _) c.hom.cell rfl rfl _ _).symm.trans this
  lift_unique θ u hl hr hθ := by
    let φ : CostructuredArrow.mk (⟨_, _, θ⟩ : (unit D).obj _ ⟶ (⟨a, b, m⟩ : LooseArrow D)) ⟶ c :=
      CostructuredArrow.homMk u <| LooseArrow.hom_ext hl hr <|
        (cast_vcomp (unitCell u) c.hom.cell rfl rfl hl hr).trans hθ
    exact congrArg CommaMorphism.left (hc.hom_ext φ (hc.from _))

@[simp]
theorem ofIsTerminal_pt {c : CostructuredArrow (unit D) (⟨a, b, m⟩ : LooseArrow D)}
    (hc : IsTerminal c) : (ofIsTerminal hc).pt = c.left := (rfl)

@[simp]
theorem ofIsTerminal_looseArrowHom
    {c : CostructuredArrow (unit D) (⟨a, b, m⟩ : LooseArrow D)} (hc : IsTerminal c) :
    (ofIsTerminal hc).looseArrowHom = c.hom := (rfl)

/-- The canonical isomorphism between the apexes of two tabulators of the same loose arrow. -/
def uniqueUpToIso (T T' : Tabulator m) : T.pt ≅ T'.pt where
  hom := T'.lift T.cell
  inv := T.lift T'.cell
  hom_inv_id := by
    rw [← T.lift_unitCell_vcomp _ T'.cell (T'.lift_left T.cell) (T'.lift_right T.cell),
      T'.unitCell_lift_vcomp, T.lift_cell]
  inv_hom_id := by
    rw [← T'.lift_unitCell_vcomp _ T.cell (T.lift_left T'.cell) (T.lift_right T'.cell),
      T.unitCell_lift_vcomp, T'.lift_cell]

@[simp]
theorem uniqueUpToIso_hom (T T' : Tabulator m) : (uniqueUpToIso T T').hom = T'.lift T.cell :=
  (rfl)

@[simp]
theorem uniqueUpToIso_inv (T T' : Tabulator m) : (uniqueUpToIso T T').inv = T.lift T'.cell :=
  (rfl)

/-- The canonical isomorphism between the apexes of two tabulators is the unique tight arrow
compatible with their legs and cells. -/
theorem eq_uniqueUpToIso_hom (T T' : Tabulator m) (u : T.pt ⟶ T'.pt)
    (hl : u ≫ T'.left = T.left) (hr : u ≫ T'.right = T.right)
    (hc : vcomp (unitCell u) T'.cell hl hr = T.cell) : u = (uniqueUpToIso T T').hom :=
  T'.lift_unique T.cell u hl hr hc

/-- Joint monicity of the legs is invariant under the canonical isomorphism between two tabulators
of the same loose arrow: the legs of one tabulator of `m` are jointly monic iff those of every
other are. -/
theorem jointlyMono₂_iff_jointlyMono₂ (T T' : Tabulator m) :
    JointlyMono₂ T.left T.right ↔ JointlyMono₂ T'.left T'.right := by
  have key (S S' : Tabulator m) (hS : JointlyMono₂ S.left S.right) :
      JointlyMono₂ S'.left S'.right := by
    refine ⟨fun _ f g hl hr => ?_⟩
    rw [← cancel_mono (uniqueUpToIso S' S).hom]
    exact hS.right_cancellation _ _ (by simpa using hl) (by simpa using hr)
  exact ⟨key T T', key T' T⟩

end Tabulator

variable (D) in
/-- Every loose arrow has a tabulator if and only if the loose-unit functor
`PseudoDoubleCategory.unit D : D ⥤ LooseArrow D` has a right adjoint. -/
theorem hasTabulators_iff_isLeftAdjoint_unit : HasTabulators D ↔ (unit D).IsLeftAdjoint := by
  rw [isLeftAdjoint_iff_hasTerminal_costructuredArrow]
  refine ⟨fun h X => ?_, fun h => ⟨fun m => ⟨Tabulator.ofIsTerminal terminalIsTerminal⟩⟩⟩
  exact (tabulator X.loose).isTerminal.hasTerminal

instance [HasTabulators D] : (unit D).IsLeftAdjoint :=
  (hasTabulators_iff_isLeftAdjoint_unit D).mp inferInstance

variable [HasTabulators D]

variable (D) in
/-- The tabulator functor `LooseArrow D ⥤ D`, sending a loose arrow to the apex of its chosen
tabulator. It is right adjoint to the loose-unit functor (`TauCeti.tabAdjunction`). -/
-- Exposed so that `(tab D).obj X` is definitionally the apex of the chosen tabulator of `X`, which
-- the statements about the legs `tabLeft` and `tabRight` and the counit require.
@[expose]
noncomputable def tab : LooseArrow.{u, v, w, x} D ⥤ D :=
  Adjunction.rightAdjointOfEquiv (fun h X => ((tabulator X.loose).homEquiv h).symm)
    fun _ _ X k φ => (tabulator X.loose).homEquiv_symm_comp k φ

@[simp]
theorem tab_obj (X : LooseArrow.{u, v, w, x} D) : (tab D).obj X = (tabulator X.loose).pt := (rfl)

@[simp]
theorem tab_map {X Y : LooseArrow.{u, v, w, x} D} (φ : X ⟶ Y) :
    (tab D).map φ = (tabulator Y.loose).lift (vcomp (tabulator X.loose).cell φ.cell rfl rfl) := by
  unfold tab
  rw [Adjunction.rightAdjointOfEquiv_map, Equiv.symm_symm, Tabulator.homEquiv_id,
    Tabulator.homEquiv_symm_apply]
  -- The cell of `looseArrowHom ≫ φ` is `vcomp looseArrowHom.cell φ.cell` (`LooseArrow.comp_cell`)
  -- and `looseArrowHom.cell` is the tabulator cell (`Tabulator.looseArrowHom_cell`); both hold by
  -- `rfl`, and the cell cannot be rewritten in place because its frames are implicit arguments.
  rfl

variable (D) in
/-- The loose-unit functor is left adjoint to the tabulator functor. -/
noncomputable def tabAdjunction : unit D ⊣ tab D :=
  Adjunction.adjunctionOfEquivRight _ _

/-- The unit of `TauCeti.tabAdjunction` at `h` factors the identity cell of the loose unit on `h`
through the chosen tabulator of that loose unit. -/
@[simp]
theorem tabAdjunction_unit_app (h : D) :
    (tabAdjunction D).unit.app h = (tabulator (looseId h)).lift (cellId (looseId h)) := by
  unfold tabAdjunction
  rw [Adjunction.adjunctionOfEquivRight_unit_app]
  exact (tabulator (looseId h)).homEquiv_symm_apply _

@[simp]
theorem tabAdjunction_counit_app (X : LooseArrow.{u, v, w, x} D) :
    (tabAdjunction D).counit.app X = (tabulator X.loose).looseArrowHom := by
  unfold tabAdjunction
  rw [Adjunction.adjunctionOfEquivRight_counit_app, Equiv.symm_symm]
  exact (tabulator X.loose).homEquiv_id

@[simp]
theorem tabAdjunction_homEquiv (h : D) (X : LooseArrow.{u, v, w, x} D) :
    (tabAdjunction D).homEquiv h X = ((tabulator X.loose).homEquiv h).symm := by
  refine Equiv.symm_bijective.injective (Equiv.ext fun g => ?_)
  rw [Adjunction.homEquiv_counit, tabAdjunction_counit_app]
  -- `((tabulator X.loose).homEquiv h).symm.symm` is `(tabulator X.loose).homEquiv h` by
  -- `Equiv.symm_symm`, which holds by `rfl`.
  exact ((tabulator X.loose).homEquiv_apply g).symm

variable (D) in
/-- The left legs of the chosen tabulators, as a natural transformation from the tabulator
functor to the source functor. -/
noncomputable def tabLeft : tab D ⟶ src D where
  app X := (tabulator X.loose).left
  naturality X Y φ := by
    rw [tab_map]
    exact (tabulator Y.loose).lift_left _

variable (D) in
/-- The right legs of the chosen tabulators, as a natural transformation from the tabulator
functor to the target functor. -/
noncomputable def tabRight : tab D ⟶ tgt D where
  app X := (tabulator X.loose).right
  naturality X Y φ := by
    rw [tab_map]
    exact (tabulator Y.loose).lift_right _

@[simp]
theorem tabLeft_app (X : LooseArrow.{u, v, w, x} D) :
    (tabLeft D).app X = (tabulator X.loose).left := (rfl)

@[simp]
theorem tabRight_app (X : LooseArrow.{u, v, w, x} D) :
    (tabRight D).app X = (tabulator X.loose).right := (rfl)

end Pseudo

end TauCeti
