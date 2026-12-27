/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Tabulator.Basic

/-!
# Strong tabulators

A tabulator `(T, l, r, τ)` of a loose arrow `m : Loose a b` is *strong*
(`TauCeti.Tabulator.IsStrong`) when its cell `τ : Cell (looseId T) m l r` is opcartesian, that is,
when `τ` exhibits `m` as the extension of the loose unit on `T` along the legs `(l, r)`.

Given a conjoint `l^* : Loose a T` of `l` and a companion `r_! : Loose T b` of `r`, the cell `τ`
corresponds under the sliding bijection to a globular cell
`Tabulator.strongCell : l^* ⊙ r_! ⟶ m`, which is the composite of `hcomp (hcomp ε τ) ε'` with
unitors, for `ε` the counit of `l^*` and `ε'` the counit of `r_!` (`Tabulator.strongCell_eq`).
The tabulator is strong exactly when this globular cell is invertible
(`Tabulator.isStrong_iff_isIsoCell_strongCell`); this is the form in which strongness is usually
stated, and it does not depend on the chosen conjoint and companion. Strongness is invariant
under the canonical isomorphism between tabulators of the same loose arrow
(`Tabulator.isStrong_iff_isStrong`).

For a strong tabulator, globular cells out of `m` correspond to cells out of the loose unit on
the apex with frames `(l, r)` (`Tabulator.globularEquiv`). A pseudo double category has strong
tabulators (`TauCeti.HasStrongTabulators`) when every loose arrow has a strong tabulator; then
every tabulator, in particular the chosen one, is strong.

A pseudo double category is *functionally complete* (`TauCeti.IsFunctionallyComplete`) when it
has strong tabulators whose legs are jointly monic. It is enough that every loose arrow has one
strong tabulator with jointly monic legs (`TauCeti.IsFunctionallyComplete.of_exists`), and a flat
pseudo double category with strong tabulators is functionally complete
(`TauCeti.IsFunctionallyComplete.of_isFlat`).

Strong tabulators are the hypothesis under which, in a unit-pure equipment, tabulators of
`f_! ⊙ g^*` are pullback squares satisfying the Beck–Chevalley condition and every monomorphism
of the tight category is an inclusion (Lambert, Lemmas 4.6 and 7.2).

## Main declarations

* `TauCeti.Tabulator.IsStrong`, `TauCeti.HasStrongTabulators`.
* `TauCeti.Tabulator.strongCell`: the globular cell `l^* ⊙ r_! ⟶ m` of a tabulator.
* `TauCeti.Tabulator.isStrong_iff_isIsoCell_strongCell`: a tabulator is strong iff its cell
  `l^* ⊙ r_! ⟶ m` is invertible.
* `TauCeti.Tabulator.strongCellIso`: the globular isomorphism `l^* ⊙ r_! ≅ m` of a strong
  tabulator.
* `TauCeti.IsFunctionallyComplete`, `TauCeti.IsFunctionallyComplete.of_exists`,
  `TauCeti.IsFunctionallyComplete.of_isFlat`.

## References

* E. Aleiferi, *Cartesian double categories with an emphasis on characterizing spans*, PhD thesis,
  Dalhousie University, 2018 ([arXiv:1809.06940](https://arxiv.org/abs/1809.06940)), the
  paragraph after Definition 5.1.1.
* M. Lambert, *Double categories of relations*, Theory and Applications of Categories **38**
  (2022), no. 33, 1249–1283 ([arXiv:2107.07621](https://arxiv.org/abs/2107.07621)),
  Definitions 4.5 and 4.8.
* K. Hoshino and H. Nasu, *Double categories of relations relative to factorisation systems*,
  Applied Categorical Structures **33** (2025), no. 2
  ([arXiv:2310.19428](https://arxiv.org/abs/2310.19428)), Definition 2.1.14.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

section Struct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- A tabulator is *strong* when its cell `Cell (looseId T) m l r` is opcartesian, so that it
exhibits `m` as the extension of the loose unit on the apex along the legs. In an equipment this
is equivalent to invertibility of the globular cell `l^* ⊙ r_! ⟶ m`
(`TauCeti.Tabulator.isStrong_iff_isIsoCell_strongCell`). -/
class Tabulator.IsStrong {a b : D} {m : Loose a b} (T : Tabulator m) : Prop where
  /-- The cell of a strong tabulator is opcartesian. -/
  isOpcartesianCell_cell : IsOpcartesianCell T.cell

attribute [instance] Tabulator.IsStrong.isOpcartesianCell_cell

/-- A tabulator is strong iff its cell is opcartesian. -/
theorem Tabulator.isStrong_iff {a b : D} {m : Loose a b} (T : Tabulator m) :
    T.IsStrong ↔ IsOpcartesianCell T.cell :=
  ⟨fun h => h.isOpcartesianCell_cell, fun h => ⟨h⟩⟩

/-- A pseudo double category *has strong tabulators* when every loose arrow has a strong
tabulator. -/
class HasStrongTabulators (D : Type u) [Category.{v} D]
    [PseudoDoubleCategoryStruct.{u, v, w, x} D] : Prop where
  exists_isStrong : ∀ {a b : D} (m : Loose a b), ∃ T : Tabulator m, T.IsStrong

instance (priority := 100) HasStrongTabulators.hasTabulators [HasStrongTabulators D] :
    HasTabulators D :=
  ⟨fun m => let ⟨T, _⟩ := HasStrongTabulators.exists_isStrong m; ⟨T⟩⟩

/-- A pseudo double category is *functionally complete* when it has strong tabulators and the
legs of every tabulator are jointly monic. It suffices to check this on one strong tabulator of
each loose arrow (`TauCeti.IsFunctionallyComplete.of_exists`). -/
class IsFunctionallyComplete (D : Type u) [Category.{v} D]
    [PseudoDoubleCategoryStruct.{u, v, w, x} D] : Prop extends HasStrongTabulators D where
  /-- The legs of every tabulator are jointly monic. -/
  jointlyMono₂ : ∀ {a b : D} {m : Loose a b} (T : Tabulator m), JointlyMono₂ T.left T.right

attribute [instance] IsFunctionallyComplete.jointlyMono₂

/-- A flat pseudo double category with strong tabulators is functionally complete. -/
theorem IsFunctionallyComplete.of_isFlat [IsFlat D] [HasStrongTabulators D] :
    IsFunctionallyComplete D where
  jointlyMono₂ _ := inferInstance

end Struct

section Pseudo

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

namespace Tabulator

variable {a b : D} {m : Loose a b}

/-- Strongness is invariant under the canonical isomorphism between two tabulators of the same
loose arrow: one tabulator of `m` is strong iff every other is. -/
theorem isStrong_iff_isStrong (T T' : Tabulator m) : T.IsStrong ↔ T'.IsStrong := by
  rw [isStrong_iff, isStrong_iff, ← T'.unitCell_lift_vcomp T.cell]
  -- `T'.lift T.cell` is the hom of the canonical isomorphism `uniqueUpToIso T T'`.
  have : IsIso (T'.lift T.cell) := by
    rw [← uniqueUpToIso_hom]
    infer_instance
  exact IsOpcartesianCell.vcomp_iff_of_isOpcartesianCell _ _ _ _

/-- In a pseudo double category with strong tabulators every tabulator is strong. -/
theorem isStrong [HasStrongTabulators D] (T : Tabulator m) : T.IsStrong :=
  let ⟨_, hT⟩ := HasStrongTabulators.exists_isStrong m
  (isStrong_iff_isStrong _ T).mp hT

instance isStrong_tabulator [HasStrongTabulators D] (m : Loose a b) : (tabulator m).IsStrong :=
  (tabulator m).isStrong

variable (T : Tabulator m)

/-- The globular cell `l^* ⊙ r_! ⟶ m` of a tabulator with legs `l`, `r`, for a conjoint `L` of
`l` and a companion `R` of `r`: the cell corresponding to the tabulator cell under the sliding
bijection `TauCeti.slideExtensionEquiv`, precomposed with the right unitor of `l^*`. -/
def strongCell (L : Conjoint T.left) (R : Companion T.right) : Globular (L.loose ⊙ R.loose) m :=
  vcomp (hcomp (rightUnitorInv L.loose) (cellId R.loose)) (slideExtensionEquiv L R T.cell)
    (Category.id_comp _) (Category.id_comp _)

/-- The globular cell `l^* ⊙ r_! ⟶ m` of a tabulator is the composite of
`hcomp (hcomp ε τ) ε'` with unitors, for `ε` the counit of `l^*`, `τ` the tabulator cell and
`ε'` the counit of `r_!`. -/
theorem strongCell_eq (L : Conjoint T.left) (R : Companion T.right) :
    T.strongCell L R =
      vcomp (hcomp (rightUnitorInv L.loose) (cellId R.loose))
        (vcomp (hcomp (vcomp (hcomp L.counit T.cell) (leftUnitor m) (Category.comp_id _)
            (Category.comp_id _)) R.counit) (rightUnitor m)
          (Category.comp_id _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [strongCell, slideExtensionEquiv_apply, Extension.ofConjointCompanion_desc]
  simp only [unitCell_id, vcomp_id]

/-- Composing the right unitor of `l^*` with the globular cell `l^* ⊙ r_! ⟶ m` recovers the
image of the tabulator cell under the sliding bijection `TauCeti.slideExtensionEquiv`. -/
theorem hcomp_rightUnitor_vcomp_strongCell (L : Conjoint T.left) (R : Companion T.right) :
    vcomp (hcomp (rightUnitor L.loose) (cellId R.loose)) (T.strongCell L R)
        (Category.id_comp _) (Category.id_comp _) =
      slideExtensionEquiv L R T.cell := by
  rw [strongCell, ← vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b), ← interchange
    (hf := Category.id_comp _) (hg := Category.id_comp _) (hh := Category.id_comp _),
    rightUnitor_vcomp_inv, vcomp_id, hcomp_cellId, id_vcomp]

/-- A tabulator is strong iff its globular cell `l^* ⊙ r_! ⟶ m` is invertible, for any conjoint
`l^*` of its left leg and companion `r_!` of its right leg. -/
theorem isStrong_iff_isIsoCell_strongCell (L : Conjoint T.left) (R : Companion T.right) :
    T.IsStrong ↔ IsIsoCell (T.strongCell L R) := by
  rw [isStrong_iff, isIsoCell_iff_isOpcartesianCell, strongCell,
    IsOpcartesianCell.vcomp_iff_of_isOpcartesianCell
      (hcomp (rightUnitorInv L.loose) (cellId R.loose)),
    ← isIsoCell_iff_isOpcartesianCell (slideExtensionEquiv L R T.cell), slideExtensionEquiv_apply]
  exact (Extension.ofConjointCompanion L (looseId T.pt) R).isOpcartesianCell_iff_isIsoCell_desc _

instance isIsoCell_strongCell [T.IsStrong] (L : Conjoint T.left) (R : Companion T.right) :
    IsIsoCell (T.strongCell L R) :=
  (T.isStrong_iff_isIsoCell_strongCell L R).mp inferInstance

/-- The globular isomorphism `l^* ⊙ r_! ≅ m` of a strong tabulator, whose forward cell is
`TauCeti.Tabulator.strongCell`. -/
noncomputable def strongCellIso [T.IsStrong] (L : Conjoint T.left) (R : Companion T.right) :
    GlobularIso (L.loose ⊙ R.loose) m :=
  IsIsoCell.toGlobularIso (T.strongCell L R)

@[simp]
theorem strongCellIso_hom [T.IsStrong] (L : Conjoint T.left) (R : Companion T.right) :
    (T.strongCellIso L R).hom = T.strongCell L R :=
  IsIsoCell.toGlobularIso_hom _

/-- A strong tabulator exhibits `m` as the extension of the loose unit on its apex along its
legs. -/
-- Exposed so that the extended loose arrow and the universal cell of `T.extension` reduce to `m`
-- and the tabulator cell, which the statements of `extension_loose` and `extension_cell` require.
@[expose]
noncomputable def extension [T.IsStrong] : Extension T.left (looseId T.pt) T.right :=
  Extension.ofIsOpcartesianCell T.cell

@[simp]
theorem extension_loose [T.IsStrong] : T.extension.loose = m := (rfl)

@[simp]
theorem extension_cell [T.IsStrong] : T.extension.cell = T.cell := (rfl)

/-- For a strong tabulator of `m` and any loose arrow `p` parallel to `m`, globular cells
`m ⟶ p` correspond to cells from the loose unit on the apex to `p` with the legs as frames, by
precomposition with the tabulator cell. -/
noncomputable def globularEquiv [T.IsStrong] (p : Loose a b) :
    Globular m p ≃ Cell (looseId T.pt) p T.left T.right :=
  T.extension.homEquiv p (𝟙 a) (𝟙 b) (Category.comp_id _) (Category.comp_id _)

@[simp]
theorem globularEquiv_apply [T.IsStrong] {p : Loose a b} (φ : Globular m p) :
    T.globularEquiv p φ = vcomp T.cell φ (Category.comp_id _) (Category.comp_id _) :=
  T.extension.homEquiv_apply p (𝟙 a) (𝟙 b) _ _ φ

@[simp]
theorem globularEquiv_symm_apply [T.IsStrong] {p : Loose a b}
    (θ : Cell (looseId T.pt) p T.left T.right) :
    (T.globularEquiv p).symm θ =
      IsOpcartesianCell.desc T.cell θ (Category.comp_id _) (Category.comp_id _) :=
  T.extension.homEquiv_symm_apply p (𝟙 a) (𝟙 b) _ _ θ

end Tabulator

/-- A pseudo double category in which every loose arrow has a strong tabulator with jointly monic
legs is functionally complete. -/
theorem IsFunctionallyComplete.of_exists
    (h : ∀ {a b : D} (m : Loose a b),
      ∃ T : Tabulator m, T.IsStrong ∧ JointlyMono₂ T.left T.right) :
    IsFunctionallyComplete D where
  exists_isStrong m := let ⟨T, hT, _⟩ := h m; ⟨T, hT⟩
  jointlyMono₂ {_ _ m} T :=
    let ⟨T', _, hT'⟩ := h m
    (T'.jointlyMono₂_iff_jointlyMono₂ T).mp hT'

end Pseudo

end TauCeti
