/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Cartesian

/-!
# Restrictions and extensions along tight arrows

A *restriction* (`TauCeti.Restriction f n g`) of a loose arrow `n : Loose c d` along tight arrows
`f : a ⟶ c` and `g : b ⟶ d` is a loose arrow `loose : Loose a b` equipped with a cartesian cell
`cell : Cell loose n f g` and its chosen factorization `lift`. Dually, an *extension*
(`TauCeti.Extension f m g`) of `m : Loose a b` along `f : a ⟶ c` and `g : b ⟶ d` is a loose arrow
`loose : Loose c d` equipped with an opcartesian cell `cell : Cell m loose f g` and its chosen
factorization `desc`.

Both structures are extensional in their loose arrow and universal cell (`Restriction.ext`,
`Extension.ext`), unique up to unique globular isomorphism (`Restriction.uniqueUpToIso`,
`Extension.uniqueUpToIso`), send identity frames and invertible cells to globular/cell isomorphisms
(`Restriction.id`, `Restriction.toGlobularIso`, `Extension.id`, `Extension.toGlobularIso`), and
compose along composable tight frames (`Restriction.comp`, `Extension.comp`).

## Main declarations

* `TauCeti.Restriction` and `TauCeti.Extension`: bundled restrictions and extensions carrying
  their universal factorizations.
* `TauCeti.Restriction.uniqueUpToIso` and `TauCeti.Extension.uniqueUpToIso`: canonical globular
  isomorphisms between any two restrictions or extensions with the same boundary.
* `TauCeti.Restriction.ofCellIso`, `TauCeti.Restriction.id`, `TauCeti.Restriction.toCellIso`,
  `TauCeti.Restriction.toGlobularIso`, and their duals for `Extension`: invertible-frame and
  identity restrictions and extensions.
* `TauCeti.Restriction.comp`, `TauCeti.Restriction.compIso`, `TauCeti.Extension.comp`, and
  `TauCeti.Extension.compIso`: composition of restrictions and extensions along tight arrows.
* `TauCeti.isFibered_srcTgt_iff_nonempty_restriction` and
  `TauCeti.isFibered_srcTgt_op_iff_nonempty_extension`: fibration and opfibration
  characterizations of `srcTgt D` via existence of restrictions and extensions.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §4.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-! ### Restriction and extension structures -/

section Struct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- A restriction of `n : Loose c d` along tight arrows `f : a ⟶ c` and `g : b ⟶ d`: a loose
arrow `loose : Loose a b` with a cartesian cell `cell : Cell loose n f g`. -/
structure Restriction {a b c d : D} (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d) where
  /-- The restricted loose arrow. -/
  loose : Loose a b
  /-- The cartesian cell witnessing the restriction. -/
  cell : Cell loose n f g
  /-- Factorization of a cell into `n` through `cell`. -/
  lift : ∀ {a' b' : D} {p : Loose a' b'} {h : a' ⟶ a} {k : b' ⟶ b}
    {f' : a' ⟶ c} {g' : b' ⟶ d}, Cell p n f' g' →
    (hf : h ≫ f = f' := by cat_disch) → (hg : k ≫ g = g' := by cat_disch) → Cell p loose h k
  lift_vcomp : ∀ {a' b' : D} {p : Loose a' b'} {h : a' ⟶ a} {k : b' ⟶ b}
    {f' : a' ⟶ c} {g' : b' ⟶ d} (θ : Cell p n f' g')
    (hf : h ≫ f = f' := by cat_disch) (hg : k ≫ g = g' := by cat_disch),
    vcomp (lift θ hf hg) cell hf hg = θ
  lift_unique : ∀ {a' b' : D} {p : Loose a' b'} {h : a' ⟶ a} {k : b' ⟶ b}
    {f' : a' ⟶ c} {g' : b' ⟶ d} (θ : Cell p n f' g')
    (hf : h ≫ f = f' := by cat_disch) (hg : k ≫ g = g' := by cat_disch)
    (φ : Cell p loose h k), vcomp φ cell hf hg = θ → φ = lift θ hf hg

attribute [simp] Restriction.lift_vcomp

namespace Restriction

/-- Two restrictions with the same loose arrow and universal cell are equal. -/
@[ext (iff := false)]
theorem ext {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    {R₁ R₂ : Restriction f n g} (hl : R₁.loose = R₂.loose) (hc : R₁.cell ≍ R₂.cell) :
    R₁ = R₂ := by
  rcases R₁ with ⟨l₁, c₁, lift₁, hv₁, hu₁⟩
  rcases R₂ with ⟨l₂, c₂, lift₂, hv₂, hu₂⟩
  dsimp at hl hc
  subst hl
  obtain rfl := eq_of_heq hc
  congr
  funext a' b' p h k f' g' θ hf hg
  exact (hu₁ θ hf hg (lift₂ θ hf hg) (hv₂ θ hf hg)).symm

@[simp]
theorem lift_vcomp_self {a b c d a' b' : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R : Restriction f n g) {p : Loose a' b'} {h : a' ⟶ a} {k : b' ⟶ b}
    {f' : a' ⟶ c} {g' : b' ⟶ d} (φ : Cell p R.loose h k)
    (hf : h ≫ f = f' := by cat_disch) (hg : k ≫ g = g' := by cat_disch) :
    R.lift (vcomp φ R.cell hf hg) hf hg = φ :=
  (R.lift_unique _ hf hg φ rfl).symm

/-- The bijection between cells into `R.loose` and cells into `n` along composed frames. -/
def homEquiv {a b c d a' b' : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R : Restriction f n g) (p : Loose a' b') (h : a' ⟶ a) (k : b' ⟶ b)
    {f' : a' ⟶ c} {g' : b' ⟶ d}
    (hf : h ≫ f = f' := by cat_disch) (hg : k ≫ g = g' := by cat_disch) :
    Cell p R.loose h k ≃ Cell p n f' g' where
  toFun φ := vcomp φ R.cell hf hg
  invFun θ := R.lift θ hf hg
  left_inv φ := R.lift_vcomp_self φ hf hg
  right_inv θ := R.lift_vcomp θ hf hg

@[simp]
theorem homEquiv_apply {a b c d a' b' : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R : Restriction f n g) (p : Loose a' b') (h : a' ⟶ a) (k : b' ⟶ b)
    {f' : a' ⟶ c} {g' : b' ⟶ d} (hf : h ≫ f = f') (hg : k ≫ g = g')
    (φ : Cell p R.loose h k) :
    R.homEquiv p h k hf hg φ = vcomp φ R.cell hf hg := (rfl)

@[simp]
theorem homEquiv_symm_apply {a b c d a' b' : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R : Restriction f n g) (p : Loose a' b') (h : a' ⟶ a) (k : b' ⟶ b)
    {f' : a' ⟶ c} {g' : b' ⟶ d} (hf : h ≫ f = f') (hg : k ≫ g = g')
    (θ : Cell p n f' g') :
    (R.homEquiv p h k hf hg).symm θ = R.lift θ hf hg := (rfl)

instance isCartesianCell {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R : Restriction f n g) : IsCartesianCell R.cell where
  universal_property θ hf hg := ⟨R.lift θ hf hg, R.lift_vcomp θ hf hg, R.lift_unique θ hf hg⟩

/-- Package a cartesian cell as a `Restriction`.
Its body is exposed so the restricted loose arrow retains its definitional type. -/
@[expose]
noncomputable def ofIsCartesianCell {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    {m : Loose a b} (α : Cell m n f g) [IsCartesianCell α] : Restriction f n g where
  loose := m
  cell := α
  lift θ hf hg := IsCartesianCell.lift α θ hf hg
  lift_vcomp θ hf hg := IsCartesianCell.lift_vcomp α θ hf hg
  lift_unique θ hf hg φ hφ := IsCartesianCell.lift_unique α θ hf hg φ hφ

@[simp]
theorem ofIsCartesianCell_loose {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    {m : Loose a b} (α : Cell m n f g) [IsCartesianCell α] :
    (ofIsCartesianCell α).loose = m := (rfl)

@[simp]
theorem ofIsCartesianCell_cell {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    {m : Loose a b} (α : Cell m n f g) [IsCartesianCell α] :
    (ofIsCartesianCell α).cell = α := (rfl)

@[simp]
theorem ofIsCartesianCell_lift {a b c d a' b' : D}
    {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d} {m : Loose a b}
    (α : Cell m n f g) [IsCartesianCell α]
    {p : Loose a' b'} {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ c} {g' : b' ⟶ d}
    (θ : Cell p n f' g') (hf : h ≫ f = f') (hg : k ≫ g = g') :
    (ofIsCartesianCell α).lift θ hf hg = IsCartesianCell.lift α θ hf hg := (rfl)

/-- Transport a restriction along equalities of its tight frames.
Its body is exposed so the restricted loose arrow retains its definitional type. -/
@[expose]
def cast {a b c d : D} {f f' : a ⟶ c} {n : Loose c d} {g g' : b ⟶ d}
    (R : Restriction f n g) (hf : f = f') (hg : g = g') : Restriction f' n g' where
  loose := R.loose
  cell := R.cell.cast hf hg
  lift θ hf' hg' := R.lift θ (by rw [hf, ← hf']) (by rw [hg, ← hg'])
  lift_vcomp θ hf' hg' := by
    rw [PseudoDoubleCategory.vcomp_cast_right]
    exact R.lift_vcomp θ _ _
  lift_unique θ hf' hg' φ hφ := by
    rw [PseudoDoubleCategory.vcomp_cast_right] at hφ
    exact R.lift_unique θ (by rw [hf, ← hf']) (by rw [hg, ← hg']) φ hφ

@[simp]
theorem cast_rfl {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R : Restriction f n g) : R.cast rfl rfl = R :=
  ext rfl (heq_of_eq (Cell.cast_rfl _))

@[simp]
theorem cast_loose {a b c d : D} {f f' : a ⟶ c} {n : Loose c d} {g g' : b ⟶ d}
    (R : Restriction f n g) (hf : f = f') (hg : g = g') :
    (R.cast hf hg).loose = R.loose := (rfl)

@[simp]
theorem cast_cell {a b c d : D} {f f' : a ⟶ c} {n : Loose c d} {g g' : b ⟶ d}
    (R : Restriction f n g) (hf : f = f') (hg : g = g') :
    (R.cast hf hg).cell = R.cell.cast hf hg := (rfl)

@[simp]
theorem cast_lift {a b c d a' b' : D}
    {f f' : a ⟶ c} {n : Loose c d} {g g' : b ⟶ d}
    (R : Restriction f n g) (hf : f = f') (hg : g = g')
    {p : Loose a' b'} {h : a' ⟶ a} {k : b' ⟶ b} {f'' : a' ⟶ c} {g'' : b' ⟶ d}
    (θ : Cell p n f'' g'')
    (hf' : h ≫ f' = f'') (hg' : k ≫ g' = g'') :
    (R.cast hf hg).lift θ hf' hg' =
      R.lift θ (by rw [hf, ← hf']) (by rw [hg, ← hg']) := (rfl)

end Restriction

/-- A restriction of `n` along `(f, g)` exists iff `n` admits a cartesian cell with frames
`(f, g)`. -/
theorem nonempty_restriction_iff_exists_isCartesianCell {a b c d : D}
    (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d) :
    Nonempty (Restriction f n g) ↔ ∃ (m : Loose a b) (α : Cell m n f g), IsCartesianCell α :=
  ⟨fun ⟨R⟩ => ⟨R.loose, R.cell, inferInstance⟩,
    fun ⟨_, α, _⟩ => ⟨Restriction.ofIsCartesianCell α⟩⟩

/-- An extension of `m : Loose a b` along tight arrows `f : a ⟶ c` and `g : b ⟶ d`: a loose
arrow `loose : Loose c d` with an opcartesian cell `cell : Cell m loose f g`. -/
structure Extension {a b c d : D} (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d) where
  /-- The extended loose arrow. -/
  loose : Loose c d
  /-- The opcartesian cell witnessing the extension. -/
  cell : Cell m loose f g
  /-- Factorization of a cell out of `m` through `cell`. -/
  desc : ∀ {c' d' : D} {p : Loose c' d'} {h : c ⟶ c'} {k : d ⟶ d'}
    {f' : a ⟶ c'} {g' : b ⟶ d'}, Cell m p f' g' →
    (hf : f ≫ h = f' := by cat_disch) → (hg : g ≫ k = g' := by cat_disch) → Cell loose p h k
  vcomp_desc : ∀ {c' d' : D} {p : Loose c' d'} {h : c ⟶ c'} {k : d ⟶ d'}
    {f' : a ⟶ c'} {g' : b ⟶ d'} (θ : Cell m p f' g')
    (hf : f ≫ h = f' := by cat_disch) (hg : g ≫ k = g' := by cat_disch),
    vcomp cell (desc θ hf hg) hf hg = θ
  desc_unique : ∀ {c' d' : D} {p : Loose c' d'} {h : c ⟶ c'} {k : d ⟶ d'}
    {f' : a ⟶ c'} {g' : b ⟶ d'} (θ : Cell m p f' g')
    (hf : f ≫ h = f' := by cat_disch) (hg : g ≫ k = g' := by cat_disch)
    (φ : Cell loose p h k), vcomp cell φ hf hg = θ → φ = desc θ hf hg

attribute [simp] Extension.vcomp_desc

namespace Extension

/-- Two extensions with the same loose arrow and universal cell are equal. -/
@[ext (iff := false)]
theorem ext {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    {E₁ E₂ : Extension f m g} (hl : E₁.loose = E₂.loose) (hc : E₁.cell ≍ E₂.cell) :
    E₁ = E₂ := by
  rcases E₁ with ⟨l₁, c₁, desc₁, hv₁, hu₁⟩
  rcases E₂ with ⟨l₂, c₂, desc₂, hv₂, hu₂⟩
  dsimp at hl hc
  subst hl
  obtain rfl := eq_of_heq hc
  congr
  funext c' d' p h k f' g' θ hf hg
  exact (hu₁ θ hf hg (desc₂ θ hf hg) (hv₂ θ hf hg)).symm

@[simp]
theorem desc_vcomp_self {a b c d c' d' : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E : Extension f m g) {p : Loose c' d'} {h : c ⟶ c'} {k : d ⟶ d'}
    {f' : a ⟶ c'} {g' : b ⟶ d'} (φ : Cell E.loose p h k)
    (hf : f ≫ h = f' := by cat_disch) (hg : g ≫ k = g' := by cat_disch) :
    E.desc (vcomp E.cell φ hf hg) hf hg = φ :=
  (E.desc_unique _ hf hg φ rfl).symm

/-- The bijection between cells out of `E.loose` and cells out of `m` along composed frames. -/
def homEquiv {a b c d c' d' : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E : Extension f m g) (p : Loose c' d') (h : c ⟶ c') (k : d ⟶ d')
    {f' : a ⟶ c'} {g' : b ⟶ d'}
    (hf : f ≫ h = f' := by cat_disch) (hg : g ≫ k = g' := by cat_disch) :
    Cell E.loose p h k ≃ Cell m p f' g' where
  toFun φ := vcomp E.cell φ hf hg
  invFun θ := E.desc θ hf hg
  left_inv φ := E.desc_vcomp_self φ hf hg
  right_inv θ := E.vcomp_desc θ hf hg

@[simp]
theorem homEquiv_apply {a b c d c' d' : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E : Extension f m g) (p : Loose c' d') (h : c ⟶ c') (k : d ⟶ d')
    {f' : a ⟶ c'} {g' : b ⟶ d'} (hf : f ≫ h = f') (hg : g ≫ k = g')
    (φ : Cell E.loose p h k) :
    E.homEquiv p h k hf hg φ = vcomp E.cell φ hf hg := (rfl)

@[simp]
theorem homEquiv_symm_apply {a b c d c' d' : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E : Extension f m g) (p : Loose c' d') (h : c ⟶ c') (k : d ⟶ d')
    {f' : a ⟶ c'} {g' : b ⟶ d'} (hf : f ≫ h = f') (hg : g ≫ k = g')
    (θ : Cell m p f' g') :
    (E.homEquiv p h k hf hg).symm θ = E.desc θ hf hg := (rfl)

instance isOpcartesianCell {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E : Extension f m g) : IsOpcartesianCell E.cell where
  universal_property θ hf hg := ⟨E.desc θ hf hg, E.vcomp_desc θ hf hg, E.desc_unique θ hf hg⟩

/-- Package an opcartesian cell as an `Extension`.
Its body is exposed so the extended loose arrow retains its definitional type. -/
@[expose]
noncomputable def ofIsOpcartesianCell {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    {n : Loose c d} (α : Cell m n f g) [IsOpcartesianCell α] : Extension f m g where
  loose := n
  cell := α
  desc θ hf hg := IsOpcartesianCell.desc α θ hf hg
  vcomp_desc θ hf hg := IsOpcartesianCell.vcomp_desc α θ hf hg
  desc_unique θ hf hg φ hφ := IsOpcartesianCell.desc_unique α θ hf hg φ hφ

@[simp]
theorem ofIsOpcartesianCell_loose {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    {n : Loose c d} (α : Cell m n f g) [IsOpcartesianCell α] :
    (ofIsOpcartesianCell α).loose = n := (rfl)

@[simp]
theorem ofIsOpcartesianCell_cell {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    {n : Loose c d} (α : Cell m n f g) [IsOpcartesianCell α] :
    (ofIsOpcartesianCell α).cell = α := (rfl)

@[simp]
theorem ofIsOpcartesianCell_desc {a b c d c' d' : D}
    {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d} {n : Loose c d}
    (α : Cell m n f g) [IsOpcartesianCell α]
    {p : Loose c' d'} {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (θ : Cell m p f' g') (hf : f ≫ h = f') (hg : g ≫ k = g') :
    (ofIsOpcartesianCell α).desc θ hf hg = IsOpcartesianCell.desc α θ hf hg := (rfl)

/-- Transport an extension along equalities of its tight frames.
Its body is exposed so the extended loose arrow retains its definitional type. -/
@[expose]
def cast {a b c d : D} {f f' : a ⟶ c} {m : Loose a b} {g g' : b ⟶ d}
    (E : Extension f m g) (hf : f = f') (hg : g = g') : Extension f' m g' where
  loose := E.loose
  cell := E.cell.cast hf hg
  desc θ hf' hg' := E.desc θ (by rw [hf, ← hf']) (by rw [hg, ← hg'])
  vcomp_desc θ hf' hg' := by
    rw [PseudoDoubleCategory.vcomp_cast_left]
    exact E.vcomp_desc θ _ _
  desc_unique θ hf' hg' φ hφ := by
    rw [PseudoDoubleCategory.vcomp_cast_left] at hφ
    exact E.desc_unique θ (by rw [hf, ← hf']) (by rw [hg, ← hg']) φ hφ

@[simp]
theorem cast_rfl {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E : Extension f m g) : E.cast rfl rfl = E :=
  ext rfl (heq_of_eq (Cell.cast_rfl _))

@[simp]
theorem cast_loose {a b c d : D} {f f' : a ⟶ c} {m : Loose a b} {g g' : b ⟶ d}
    (E : Extension f m g) (hf : f = f') (hg : g = g') :
    (E.cast hf hg).loose = E.loose := (rfl)

@[simp]
theorem cast_cell {a b c d : D} {f f' : a ⟶ c} {m : Loose a b} {g g' : b ⟶ d}
    (E : Extension f m g) (hf : f = f') (hg : g = g') :
    (E.cast hf hg).cell = E.cell.cast hf hg := (rfl)

@[simp]
theorem cast_desc {a b c d c' d' : D}
    {f f' : a ⟶ c} {m : Loose a b} {g g' : b ⟶ d}
    (E : Extension f m g) (hf : f = f') (hg : g = g')
    {p : Loose c' d'} {h : c ⟶ c'} {k : d ⟶ d'} {f'' : a ⟶ c'} {g'' : b ⟶ d'}
    (θ : Cell m p f'' g'')
    (hf' : f' ≫ h = f'') (hg' : g' ≫ k = g'') :
    (E.cast hf hg).desc θ hf' hg' =
      E.desc θ (by rw [hf, ← hf']) (by rw [hg, ← hg']) := (rfl)

end Extension

/-- An extension of `m` along `(f, g)` exists iff `m` admits an opcartesian cell with frames
`(f, g)`. -/
theorem nonempty_extension_iff_exists_isOpcartesianCell {a b c d : D}
    (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d) :
    Nonempty (Extension f m g) ↔ ∃ (n : Loose c d) (α : Cell m n f g), IsOpcartesianCell α :=
  ⟨fun ⟨E⟩ => ⟨E.loose, E.cell, inferInstance⟩,
    fun ⟨_, α, _⟩ => ⟨Extension.ofIsOpcartesianCell α⟩⟩

end Struct

/-! ### Lawful restriction API -/

section LawfulRestriction

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

namespace Restriction

@[simp]
theorem lift_self {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R : Restriction f n g) (hf : 𝟙 a ≫ f = f := by cat_disch)
    (hg : 𝟙 b ≫ g = g := by cat_disch) :
    R.lift R.cell hf hg = cellId R.loose :=
  (R.lift_unique R.cell hf hg (cellId R.loose) (PseudoDoubleCategory.id_vcomp R.cell)).symm

/-- Tight composition with a lift factors as a single lift. -/
theorem vcomp_lift {a b c d a' b' a'' b'' : D}
    {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d} (R : Restriction f n g)
    {p : Loose a' b'} {q : Loose a'' b''}
    {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ c} {g' : b' ⟶ d}
    {h' : a'' ⟶ a'} {k' : b'' ⟶ b'} {h'' : a'' ⟶ a} {k'' : b'' ⟶ b}
    {f'' : a'' ⟶ c} {g'' : b'' ⟶ d}
    (φ : Cell q p h' k') (θ : Cell p n f' g')
    (hf : h ≫ f = f' := by cat_disch) (hg : k ≫ g = g' := by cat_disch)
    (hf' : h' ≫ h = h'' := by cat_disch) (hg' : k' ≫ k = k'' := by cat_disch)
    (hf'' : h' ≫ f' = f'' := by cat_disch) (hg'' : k' ≫ g' = g'' := by cat_disch)
    (hf''' : h'' ≫ f = f'' := by cat_disch) (hg''' : k'' ≫ g = g'' := by cat_disch) :
    vcomp φ (R.lift θ hf hg) hf' hg' = R.lift (vcomp φ θ hf'' hg'') hf''' hg''' := by
  refine R.lift_unique (vcomp φ θ hf'' hg'') hf''' hg''' _ ?_
  rw [PseudoDoubleCategory.vcomp_assoc φ (R.lift θ hf hg) R.cell
      hf' hg' hf hg hf''' hg''' hf'' hg'',
    R.lift_vcomp]

/-- A cell is cartesian if a comparison from a restriction composes to its universal cell
and the induced lift followed by the comparison is the identity. The tight frames may be
propositionally equal. -/
theorem isCartesianCell_of_comparison {a b c d : D} {f f' : a ⟶ c} {g g' : b ⟶ d}
    {n : Loose c d} (R : Restriction f n g) {m : Loose a b} (θ : Cell m n f' g')
    (φ : Globular R.loose m) (hf : f = f') (hg : g = g')
    (hc : vcomp φ θ (by rw [Category.id_comp, hf]) (by rw [Category.id_comp, hg]) = R.cell)
    (hl : Globular.comp
      (R.lift θ (by rw [Category.id_comp, hf]) (by rw [Category.id_comp, hg])) φ = cellId m) :
    IsCartesianCell θ := by
  subst f' g'
  let ψ : Globular m R.loose := R.lift θ (Category.id_comp _) (Category.id_comp _)
  have hφψ : Globular.comp φ ψ = cellId R.loose := by
    rw [Globular.comp_def, vcomp_lift (f'' := f) (g'' := g), hc, lift_self]
  let e : GlobularIso m R.loose :=
    { hom := ψ
      inv := φ
      hom_inv_id := (Globular.comp_def ψ φ).symm.trans hl
      inv_hom_id := (Globular.comp_def φ ψ).symm.trans hφψ }
  have hcell : θ = vcomp e.hom R.cell (Category.id_comp _) (Category.id_comp _) :=
    (R.lift_vcomp θ _ _).symm
  rw [hcell]
  have : IsIsoCell e.hom := e.isIsoCell
  exact (IsCartesianCell.iso_vcomp_iff e.hom R.cell _ _).mpr R.isCartesianCell

/-- A cell into `n` with the frames `(f, g)` of a restriction is cartesian iff its factorization
through the restriction is an invertible globular cell. -/
theorem isCartesianCell_iff_isIsoCell_lift {a b c d : D} {f : a ⟶ c} {n : Loose c d}
    {g : b ⟶ d} (R : Restriction f n g) {m : Loose a b} (θ : Cell m n f g) :
    IsCartesianCell θ ↔ IsIsoCell (R.lift θ (Category.id_comp f) (Category.id_comp g)) := by
  rw [isIsoCell_iff_isCartesianCell]
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · have : IsCartesianCell (vcomp (R.lift θ (Category.id_comp f) (Category.id_comp g)) R.cell
        (Category.id_comp f) (Category.id_comp g)) := by
      rwa [R.lift_vcomp]
    exact IsCartesianCell.of_vcomp _ R.cell (Category.id_comp f) (Category.id_comp g)
  · rw [← R.lift_vcomp θ (Category.id_comp f) (Category.id_comp g)]
    exact isCartesianCell_vcomp_of_eq _ _ _ _

/-- Any two restrictions of `n` along `(f, g)` are isomorphic by a canonical globular
isomorphism commuting with their cartesian cells. -/
def uniqueUpToIso {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R₁ R₂ : Restriction f n g) : GlobularIso R₁.loose R₂.loose where
  hom := R₂.lift R₁.cell
  inv := R₁.lift R₂.cell
  hom_inv_id := by
    rw [R₁.vcomp_lift (f'' := f) (g'' := g) (R₂.lift R₁.cell) R₂.cell, R₂.lift_vcomp, R₁.lift_self]
  inv_hom_id := by
    rw [R₂.vcomp_lift (f'' := f) (g'' := g) (R₁.lift R₂.cell) R₁.cell, R₁.lift_vcomp, R₂.lift_self]

@[simp]
theorem uniqueUpToIso_hom {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R₁ R₂ : Restriction f n g) : (R₁.uniqueUpToIso R₂).hom = R₂.lift R₁.cell := (rfl)

@[simp]
theorem uniqueUpToIso_inv {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R₁ R₂ : Restriction f n g) : (R₁.uniqueUpToIso R₂).inv = R₁.lift R₂.cell := (rfl)

theorem uniqueUpToIso_hom_vcomp_cell {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R₁ R₂ : Restriction f n g)
    (hf : 𝟙 a ≫ f = f := by cat_disch) (hg : 𝟙 b ≫ g = g := by cat_disch) :
    vcomp (R₁.uniqueUpToIso R₂).hom R₂.cell hf hg = R₁.cell :=
  R₂.lift_vcomp R₁.cell hf hg

theorem uniqueUpToIso_inv_vcomp_cell {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R₁ R₂ : Restriction f n g)
    (hf : 𝟙 a ≫ f = f := by cat_disch) (hg : 𝟙 b ≫ g = g := by cat_disch) :
    vcomp (R₁.uniqueUpToIso R₂).inv R₁.cell hf hg = R₂.cell :=
  R₁.lift_vcomp R₂.cell hf hg

@[simp]
theorem uniqueUpToIso_refl {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R : Restriction f n g) : R.uniqueUpToIso R = CellIso.refl R.loose :=
  CellIso.ext_hom (by simp)

theorem uniqueUpToIso_symm {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R₁ R₂ : Restriction f n g) : (R₁.uniqueUpToIso R₂).symm = R₂.uniqueUpToIso R₁ :=
  CellIso.ext_hom (by simp)

theorem uniqueUpToIso_trans {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R₁ R₂ R₃ : Restriction f n g) :
    (R₁.uniqueUpToIso R₂).trans (R₂.uniqueUpToIso R₃) = R₁.uniqueUpToIso R₃ := by
  apply CellIso.ext_hom
  simp only [CellIso.trans_hom, Iso.refl_hom, uniqueUpToIso_hom]
  rw [R₃.vcomp_lift (R₂.lift R₁.cell) R₂.cell (Category.id_comp f) (Category.id_comp g)
    (Category.id_comp _) (Category.id_comp _) (Category.id_comp f) (Category.id_comp g)
    (Category.id_comp f) (Category.id_comp g), R₂.lift_vcomp]

/-- A globular cell between two restrictions commuting with their cartesian cells equals the
canonical globular isomorphism. -/
theorem uniqueUpToIso_unique_hom {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R₁ R₂ : Restriction f n g) (φ : Globular R₁.loose R₂.loose)
    (hφ : vcomp φ R₂.cell (Category.id_comp f) (Category.id_comp g) = R₁.cell) :
    φ = (R₁.uniqueUpToIso R₂).hom :=
  R₂.lift_unique R₁.cell (Category.id_comp f) (Category.id_comp g) φ hφ

/-- Any globular isomorphism between two restrictions commuting with their cartesian cells equals
the canonical globular isomorphism. -/
theorem uniqueUpToIso_unique {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    (R₁ R₂ : Restriction f n g) (φ : GlobularIso R₁.loose R₂.loose)
    (hφ : vcomp φ.hom R₂.cell (Category.id_comp f) (Category.id_comp g) = R₁.cell) :
    φ = R₁.uniqueUpToIso R₂ :=
  CellIso.ext_hom (uniqueUpToIso_unique_hom R₁ R₂ φ.hom hφ)

/-- An invertible cell exhibits its top loose arrow as a restriction of its bottom loose arrow.
Its body is exposed so the restricted loose arrow retains its definitional type. -/
@[expose]
def ofCellIso {a b c d : D} {m : Loose a b} {n : Loose c d} {e₁ : a ≅ c} {e₂ : b ≅ d}
    (α : CellIso m n e₁ e₂) : Restriction e₁.hom n e₂.hom where
  loose := m
  cell := α.hom
  lift θ hf hg := vcomp θ α.inv
    (by rw [← hf, Category.assoc, e₁.hom_inv_id, Category.comp_id])
    (by rw [← hg, Category.assoc, e₂.hom_inv_id, Category.comp_id])
  lift_vcomp θ hf hg := by
    rw [PseudoDoubleCategory.vcomp_assoc θ α.inv α.hom (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 d)
      (f₁₂₃ := _) (g₁₂₃ := _)]
    simp
  lift_unique θ hf hg φ hφ := by
    subst hφ
    rw [PseudoDoubleCategory.vcomp_assoc φ α.hom α.inv (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b)
      (f₁₂₃ := _) (g₁₂₃ := _)]
    simp

@[simp]
theorem ofCellIso_loose {a b c d : D} {m : Loose a b} {n : Loose c d} {e₁ : a ≅ c} {e₂ : b ≅ d}
    (α : CellIso m n e₁ e₂) : (ofCellIso α).loose = m := (rfl)

@[simp]
theorem ofCellIso_cell {a b c d : D} {m : Loose a b} {n : Loose c d} {e₁ : a ≅ c} {e₂ : b ≅ d}
    (α : CellIso m n e₁ e₂) : (ofCellIso α).cell = α.hom := (rfl)

@[simp]
theorem ofCellIso_lift {a b c d a' b' : D} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : CellIso m n e₁ e₂)
    {p : Loose a' b'} {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ c} {g' : b' ⟶ d}
    (θ : Cell p n f' g') (hf : h ≫ e₁.hom = f') (hg : k ≫ e₂.hom = g') :
    (ofCellIso α).lift θ hf hg = vcomp θ α.inv
      (by rw [← hf, Category.assoc, e₁.hom_inv_id, Category.comp_id])
      (by rw [← hg, Category.assoc, e₂.hom_inv_id, Category.comp_id]) := (rfl)

/-- Every loose arrow is its own restriction along identity tight arrows.
Its body is exposed so the restricted loose arrow retains its definitional type. -/
@[expose]
def id {c d : D} (n : Loose c d) : Restriction (𝟙 c) n (𝟙 d) :=
  ofCellIso (CellIso.refl n)

@[simp]
theorem id_loose {c d : D} (n : Loose c d) : (Restriction.id n).loose = n := (rfl)

@[simp]
theorem id_cell {c d : D} (n : Loose c d) : (Restriction.id n).cell = cellId n :=
  CellIso.refl_hom n

@[simp]
theorem id_lift {c d a' b' : D} (n : Loose c d) {p : Loose a' b'}
    {h : a' ⟶ c} {k : b' ⟶ d} {f' : a' ⟶ c} {g' : b' ⟶ d}
    (θ : Cell p n f' g') (hf : h ≫ 𝟙 c = f') (hg : k ≫ 𝟙 d = g') :
    (Restriction.id n).lift θ hf hg =
      θ.cast (by rw [← hf, Category.comp_id]) (by rw [← hg, Category.comp_id]) := by
  have hf' : h = f' := by rw [← hf, Category.comp_id]
  have hg' : k = g' := by rw [← hg, Category.comp_id]
  subst hf' hg'
  simp only [Restriction.id, ofCellIso, CellIso.refl_inv,
    PseudoDoubleCategory.vcomp_id, Cell.cast_rfl]

/-- A restriction along tight isomorphisms gives an invertible cell. -/
def toCellIso {a b c d : D} {e₁ : a ≅ c} {e₂ : b ≅ d} {n : Loose c d}
    (R : Restriction e₁.hom n e₂.hom) : CellIso R.loose n e₁ e₂ where
  hom := R.cell
  inv := R.lift (cellId n) e₁.inv_hom_id e₂.inv_hom_id
  hom_inv_id := by
    rw [R.vcomp_lift (f'' := e₁.hom) (g'' := e₂.hom) R.cell (cellId n) e₁.inv_hom_id e₂.inv_hom_id,
      PseudoDoubleCategory.vcomp_id, R.lift_self]
  inv_hom_id := R.lift_vcomp (cellId n) e₁.inv_hom_id e₂.inv_hom_id

@[simp]
theorem toCellIso_hom {a b c d : D} {e₁ : a ≅ c} {e₂ : b ≅ d} {n : Loose c d}
    (R : Restriction e₁.hom n e₂.hom) : R.toCellIso.hom = R.cell := (rfl)

@[simp]
theorem toCellIso_inv {a b c d : D} {e₁ : a ≅ c} {e₂ : b ≅ d} {n : Loose c d}
    (R : Restriction e₁.hom n e₂.hom) :
    R.toCellIso.inv = R.lift (cellId n) e₁.inv_hom_id e₂.inv_hom_id := (rfl)

/-- A restriction along `(𝟙, 𝟙)` is canonically globularly isomorphic to the original loose
arrow. -/
def toGlobularIso {c d : D} {n : Loose c d} (R : Restriction (𝟙 c) n (𝟙 d)) :
    GlobularIso R.loose n :=
  R.toCellIso (e₁ := Iso.refl c) (e₂ := Iso.refl d)

@[simp]
theorem toGlobularIso_hom {c d : D} {n : Loose c d} (R : Restriction (𝟙 c) n (𝟙 d)) :
    R.toGlobularIso.hom = R.cell := (rfl)

@[simp]
theorem toGlobularIso_inv {c d : D} {n : Loose c d} (R : Restriction (𝟙 c) n (𝟙 d)) :
    R.toGlobularIso.inv =
      R.lift (cellId n) (Category.id_comp _) (Category.id_comp _) := (rfl)

/-- Restricting along `(h, k)` after restricting along `(f, g)` is a restriction along
`(h ≫ f, k ≫ g)`. Its body is exposed so the restricted loose arrow retains its definitional
type. -/
@[expose]
def comp {a b c d a' b' : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ c} {g' : b' ⟶ d}
    (R₂ : Restriction f n g) (R₁ : Restriction h R₂.loose k)
    (hf : h ≫ f = f' := by cat_disch) (hg : k ≫ g = g' := by cat_disch) :
    Restriction f' n g' where
  loose := R₁.loose
  cell := vcomp R₁.cell R₂.cell hf hg
  lift {a'' b'' p h' k' f'' g''} θ hf' hg' :=
    R₁.lift (R₂.lift θ (by rw [← hf', ← hf, Category.assoc])
      (by rw [← hg', ← hg, Category.assoc])) rfl rfl
  lift_vcomp {a'' b'' p h' k' f'' g''} θ hf' hg' := by
    rw [← PseudoDoubleCategory.vcomp_assoc _ R₁.cell R₂.cell
      (f₁₂ := h' ≫ h) (g₁₂ := k' ≫ k) (hf₂₃ := hf) (hg₂₃ := hg)]
    simp
  lift_unique {a'' b'' p h' k' f'' g''} θ hf' hg' φ hφ := by
    refine R₁.lift_unique _ rfl rfl φ (R₂.lift_unique θ _ _ (vcomp φ R₁.cell rfl rfl) ?_)
    rw [PseudoDoubleCategory.vcomp_assoc φ R₁.cell R₂.cell rfl rfl hf hg]
    exact hφ

@[simp]
theorem comp_loose {a b c d a' b' : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ c} {g' : b' ⟶ d}
    (R₂ : Restriction f n g) (R₁ : Restriction h R₂.loose k)
    (hf : h ≫ f = f') (hg : k ≫ g = g') : (R₂.comp R₁ hf hg).loose = R₁.loose := (rfl)

@[simp]
theorem comp_cell {a b c d a' b' : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ c} {g' : b' ⟶ d}
    (R₂ : Restriction f n g) (R₁ : Restriction h R₂.loose k)
    (hf : h ≫ f = f') (hg : k ≫ g = g') :
    (R₂.comp R₁ hf hg).cell = vcomp R₁.cell R₂.cell hf hg := (rfl)

@[simp]
theorem comp_lift {a b c d a' b' a'' b'' : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ c} {g' : b' ⟶ d}
    (R₂ : Restriction f n g) (R₁ : Restriction h R₂.loose k)
    (hf : h ≫ f = f') (hg : k ≫ g = g')
    {p : Loose a'' b''} {h' : a'' ⟶ a'} {k' : b'' ⟶ b'} {f'' : a'' ⟶ c} {g'' : b'' ⟶ d}
    (θ : Cell p n f'' g'') (hf' : h' ≫ f' = f'') (hg' : k' ≫ g' = g'') :
    (R₂.comp R₁ hf hg).lift θ hf' hg' =
      R₁.lift (R₂.lift θ (by rw [← hf', ← hf, Category.assoc])
        (by rw [← hg', ← hg, Category.assoc])) rfl rfl := (rfl)

/-- The canonical globular isomorphism comparing a restriction along `(h ≫ f, k ≫ g)` with an
iterated restriction. -/
def compIso {a b c d a' b' : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ c} {g' : b' ⟶ d}
    (R₂ : Restriction f n g) (R₁ : Restriction h R₂.loose k) (R : Restriction f' n g')
    (hf : h ≫ f = f' := by cat_disch) (hg : k ≫ g = g' := by cat_disch) :
    GlobularIso R.loose R₁.loose :=
  R.uniqueUpToIso (R₂.comp R₁ hf hg)

@[simp]
theorem compIso_hom_vcomp_cell {a b c d a' b' : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ c} {g' : b' ⟶ d}
    (R₂ : Restriction f n g) (R₁ : Restriction h R₂.loose k) (R : Restriction f' n g')
    (hf : h ≫ f = f' := by cat_disch) (hg : k ≫ g = g' := by cat_disch) :
    vcomp (compIso R₂ R₁ R hf hg).hom (vcomp R₁.cell R₂.cell hf hg)
      (Category.id_comp f') (Category.id_comp g') = R.cell :=
  R.uniqueUpToIso_hom_vcomp_cell (R₂.comp R₁ hf hg)

@[simp]
theorem compIso_inv_vcomp_cell {a b c d a' b' : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d}
    {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ c} {g' : b' ⟶ d}
    (R₂ : Restriction f n g) (R₁ : Restriction h R₂.loose k) (R : Restriction f' n g')
    (hf : h ≫ f = f' := by cat_disch) (hg : k ≫ g = g' := by cat_disch) :
    vcomp (compIso R₂ R₁ R hf hg).inv R.cell (Category.id_comp f') (Category.id_comp g') =
      vcomp R₁.cell R₂.cell hf hg :=
  R.uniqueUpToIso_inv_vcomp_cell (R₂.comp R₁ hf hg)

end Restriction

/-- `srcTgt D` is a fibration iff every loose arrow admits a restriction along every pair of
target tight arrows. -/
theorem isFibered_srcTgt_iff_nonempty_restriction (D : Type u) [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] :
    (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsFibered ↔
      ∀ {a b c d : D} (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d),
        Nonempty (Restriction f n g) := by
  rw [isFibered_srcTgt_iff_exists_isCartesianCell]
  exact ⟨fun h _ _ _ _ f n g =>
      (nonempty_restriction_iff_exists_isCartesianCell f n g).mpr (h f n g),
    fun h _ _ _ _ f n g =>
      (nonempty_restriction_iff_exists_isCartesianCell f n g).mp (h f n g)⟩

end LawfulRestriction

/-! ### Lawful extension API -/

section LawfulExtension

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

namespace Extension

@[simp]
theorem desc_self {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E : Extension f m g) (hf : f ≫ 𝟙 c = f := by cat_disch)
    (hg : g ≫ 𝟙 d = g := by cat_disch) :
    E.desc E.cell hf hg = cellId E.loose :=
  (E.desc_unique E.cell hf hg (cellId E.loose) (PseudoDoubleCategory.vcomp_id E.cell)).symm

/-- Tight composition with a desc factors as a single desc. -/
theorem desc_vcomp {a b c d c' d' c'' d'' : D}
    {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d} (E : Extension f m g)
    {p : Loose c' d'} {q : Loose c'' d''}
    {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    {h' : c' ⟶ c''} {k' : d' ⟶ d''} {h'' : c ⟶ c''} {k'' : d ⟶ d''}
    {f'' : a ⟶ c''} {g'' : b ⟶ d''}
    (θ : Cell m p f' g') (φ : Cell p q h' k')
    (hf : f ≫ h = f' := by cat_disch) (hg : g ≫ k = g' := by cat_disch)
    (hf' : h ≫ h' = h'' := by cat_disch) (hg' : k ≫ k' = k'' := by cat_disch)
    (hf'' : f' ≫ h' = f'' := by cat_disch) (hg'' : g' ≫ k' = g'' := by cat_disch)
    (hf''' : f ≫ h'' = f'' := by cat_disch) (hg''' : g ≫ k'' = g'' := by cat_disch) :
    vcomp (E.desc θ hf hg) φ hf' hg' = E.desc (vcomp θ φ hf'' hg'') hf''' hg''' := by
  refine E.desc_unique (vcomp θ φ hf'' hg'') hf''' hg''' _ ?_
  rw [← PseudoDoubleCategory.vcomp_assoc E.cell (E.desc θ hf hg) φ
      hf hg hf' hg' hf'' hg'' hf''' hg''',
    E.vcomp_desc]

/-- A cell is opcartesian if a comparison to an extension composes to its universal cell
and the comparison followed by the induced descent is the identity. The tight frames may be
propositionally equal. -/
theorem isOpcartesianCell_of_comparison {a b c d : D} {f f' : a ⟶ c} {g g' : b ⟶ d}
    {m : Loose a b} (E : Extension f m g) {n : Loose c d} (θ : Cell m n f' g')
    (φ : Globular n E.loose) (hf : f = f') (hg : g = g')
    (hc : vcomp θ φ (by rw [Category.comp_id, hf]) (by rw [Category.comp_id, hg]) = E.cell)
    (hd : Globular.comp φ
      (E.desc θ (by rw [Category.comp_id, hf]) (by rw [Category.comp_id, hg])) = cellId n) :
    IsOpcartesianCell θ := by
  subst f' g'
  let ψ : Globular E.loose n := E.desc θ (Category.comp_id _) (Category.comp_id _)
  have hψφ : Globular.comp ψ φ = cellId E.loose := by
    rw [Globular.comp_def, desc_vcomp (f'' := f) (g'' := g), hc, desc_self]
  let e : GlobularIso n E.loose :=
    { hom := φ
      inv := ψ
      hom_inv_id := (Globular.comp_def φ ψ).symm.trans hd
      inv_hom_id := (Globular.comp_def ψ φ).symm.trans hψφ }
  have hcell : θ = vcomp E.cell e.inv (Category.comp_id _) (Category.comp_id _) :=
    (E.vcomp_desc θ _ _).symm
  rw [hcell]
  have : IsIsoCell e.inv := by
    rw [← CellIso.symm_hom]
    exact e.symm.isIsoCell
  exact (IsOpcartesianCell.vcomp_iso_iff E.cell e.inv _ _).mpr E.isOpcartesianCell

/-- A cell out of `m` with the frames `(f, g)` of an extension is opcartesian iff its
factorization through the extension is an invertible globular cell. -/
theorem isOpcartesianCell_iff_isIsoCell_desc {a b c d : D} {f : a ⟶ c} {m : Loose a b}
    {g : b ⟶ d} (E : Extension f m g) {n : Loose c d} (θ : Cell m n f g) :
    IsOpcartesianCell θ ↔ IsIsoCell (E.desc θ (Category.comp_id f) (Category.comp_id g)) := by
  rw [isIsoCell_iff_isOpcartesianCell]
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · have : IsOpcartesianCell (vcomp E.cell (E.desc θ (Category.comp_id f) (Category.comp_id g))
        (Category.comp_id f) (Category.comp_id g)) := by
      rwa [E.vcomp_desc]
    exact IsOpcartesianCell.of_vcomp E.cell _ (Category.comp_id f) (Category.comp_id g)
  · rw [← E.vcomp_desc θ (Category.comp_id f) (Category.comp_id g)]
    exact isOpcartesianCell_vcomp_of_eq _ _ _ _

/-- Any two extensions of `m` along `(f, g)` are isomorphic by a canonical globular
isomorphism commuting with their opcartesian cells. -/
def uniqueUpToIso {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E₁ E₂ : Extension f m g) : GlobularIso E₁.loose E₂.loose where
  hom := E₁.desc E₂.cell
  inv := E₂.desc E₁.cell
  hom_inv_id := by
    rw [E₁.desc_vcomp (f'' := f) (g'' := g) E₂.cell (E₂.desc E₁.cell), E₂.vcomp_desc, E₁.desc_self]
  inv_hom_id := by
    rw [E₂.desc_vcomp (f'' := f) (g'' := g) E₁.cell (E₁.desc E₂.cell), E₁.vcomp_desc, E₂.desc_self]

@[simp]
theorem uniqueUpToIso_hom {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E₁ E₂ : Extension f m g) : (E₁.uniqueUpToIso E₂).hom = E₁.desc E₂.cell := (rfl)

@[simp]
theorem uniqueUpToIso_inv {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E₁ E₂ : Extension f m g) : (E₁.uniqueUpToIso E₂).inv = E₂.desc E₁.cell := (rfl)

theorem cell_vcomp_uniqueUpToIso_hom {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E₁ E₂ : Extension f m g)
    (hf : f ≫ 𝟙 c = f := by cat_disch) (hg : g ≫ 𝟙 d = g := by cat_disch) :
    vcomp E₁.cell (E₁.uniqueUpToIso E₂).hom hf hg = E₂.cell :=
  E₁.vcomp_desc E₂.cell hf hg

theorem cell_vcomp_uniqueUpToIso_inv {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E₁ E₂ : Extension f m g)
    (hf : f ≫ 𝟙 c = f := by cat_disch) (hg : g ≫ 𝟙 d = g := by cat_disch) :
    vcomp E₂.cell (E₁.uniqueUpToIso E₂).inv hf hg = E₁.cell :=
  E₂.vcomp_desc E₁.cell hf hg

@[simp]
theorem uniqueUpToIso_refl {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E : Extension f m g) : E.uniqueUpToIso E = CellIso.refl E.loose :=
  CellIso.ext_hom (by simp)

theorem uniqueUpToIso_symm {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E₁ E₂ : Extension f m g) : (E₁.uniqueUpToIso E₂).symm = E₂.uniqueUpToIso E₁ :=
  CellIso.ext_hom (by simp)

theorem uniqueUpToIso_trans {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E₁ E₂ E₃ : Extension f m g) :
    (E₁.uniqueUpToIso E₂).trans (E₂.uniqueUpToIso E₃) = E₁.uniqueUpToIso E₃ := by
  apply CellIso.ext_hom
  simp only [CellIso.trans_hom, Iso.refl_hom, uniqueUpToIso_hom]
  rw [E₁.desc_vcomp E₂.cell (E₂.desc E₃.cell) (Category.comp_id f) (Category.comp_id g)
    (Category.id_comp _) (Category.id_comp _) (Category.comp_id f) (Category.comp_id g)
    (Category.comp_id f) (Category.comp_id g), E₂.vcomp_desc]

/-- A globular cell between two extensions commuting with their opcartesian cells equals the
canonical globular isomorphism. -/
theorem uniqueUpToIso_unique_hom {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E₁ E₂ : Extension f m g) (φ : Globular E₁.loose E₂.loose)
    (hφ : vcomp E₁.cell φ (Category.comp_id f) (Category.comp_id g) = E₂.cell) :
    φ = (E₁.uniqueUpToIso E₂).hom :=
  E₁.desc_unique E₂.cell (Category.comp_id f) (Category.comp_id g) φ hφ

/-- Any globular isomorphism between two extensions commuting with their opcartesian cells equals
the canonical globular isomorphism. -/
theorem uniqueUpToIso_unique {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    (E₁ E₂ : Extension f m g) (φ : GlobularIso E₁.loose E₂.loose)
    (hφ : vcomp E₁.cell φ.hom (Category.comp_id f) (Category.comp_id g) = E₂.cell) :
    φ = E₁.uniqueUpToIso E₂ :=
  CellIso.ext_hom (uniqueUpToIso_unique_hom E₁ E₂ φ.hom hφ)

/-- An invertible cell exhibits its bottom loose arrow as an extension of its top loose arrow.
Its body is exposed so the extended loose arrow retains its definitional type. -/
@[expose]
def ofCellIso {a b c d : D} {m : Loose a b} {n : Loose c d} {e₁ : a ≅ c} {e₂ : b ≅ d}
    (α : CellIso m n e₁ e₂) : Extension e₁.hom m e₂.hom where
  loose := n
  cell := α.hom
  desc θ hf hg := vcomp α.inv θ
    (by rw [← hf, Iso.inv_hom_id_assoc])
    (by rw [← hg, Iso.inv_hom_id_assoc])
  vcomp_desc θ hf hg := by
    rw [← PseudoDoubleCategory.vcomp_assoc α.hom α.inv θ (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b)
      (f₁₂₃ := _) (g₁₂₃ := _)]
    simp
  desc_unique θ hf hg φ hφ := by
    subst hφ
    rw [← PseudoDoubleCategory.vcomp_assoc α.inv α.hom φ (f₁₂ := 𝟙 c) (g₁₂ := 𝟙 d)
      (f₁₂₃ := _) (g₁₂₃ := _)]
    simp

@[simp]
theorem ofCellIso_loose {a b c d : D} {m : Loose a b} {n : Loose c d} {e₁ : a ≅ c} {e₂ : b ≅ d}
    (α : CellIso m n e₁ e₂) : (ofCellIso α).loose = n := (rfl)

@[simp]
theorem ofCellIso_cell {a b c d : D} {m : Loose a b} {n : Loose c d} {e₁ : a ≅ c} {e₂ : b ≅ d}
    (α : CellIso m n e₁ e₂) : (ofCellIso α).cell = α.hom := (rfl)

@[simp]
theorem ofCellIso_desc {a b c d c' d' : D} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : CellIso m n e₁ e₂)
    {p : Loose c' d'} {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (θ : Cell m p f' g') (hf : e₁.hom ≫ h = f') (hg : e₂.hom ≫ k = g') :
    (ofCellIso α).desc θ hf hg = vcomp α.inv θ
      (by rw [← hf, Iso.inv_hom_id_assoc])
      (by rw [← hg, Iso.inv_hom_id_assoc]) := (rfl)

/-- Every loose arrow is its own extension along identity tight arrows.
Its body is exposed so the extended loose arrow retains its definitional type. -/
@[expose]
def id {a b : D} (m : Loose a b) : Extension (𝟙 a) m (𝟙 b) :=
  ofCellIso (CellIso.refl m)

@[simp]
theorem id_loose {a b : D} (m : Loose a b) : (Extension.id m).loose = m := (rfl)

@[simp]
theorem id_cell {a b : D} (m : Loose a b) : (Extension.id m).cell = cellId m :=
  CellIso.refl_hom m

@[simp]
theorem id_desc {a b c' d' : D} (m : Loose a b) {p : Loose c' d'}
    {h : a ⟶ c'} {k : b ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (θ : Cell m p f' g') (hf : 𝟙 a ≫ h = f') (hg : 𝟙 b ≫ k = g') :
    (Extension.id m).desc θ hf hg =
      θ.cast (by rw [← hf, Category.id_comp]) (by rw [← hg, Category.id_comp]) := by
  have hf' : h = f' := by rw [← hf, Category.id_comp]
  have hg' : k = g' := by rw [← hg, Category.id_comp]
  subst hf' hg'
  simp only [Extension.id, ofCellIso, CellIso.refl_inv,
    PseudoDoubleCategory.id_vcomp, Cell.cast_rfl]

/-- An extension along tight isomorphisms gives an invertible cell. -/
def toCellIso {a b c d : D} {e₁ : a ≅ c} {e₂ : b ≅ d} {m : Loose a b}
    (E : Extension e₁.hom m e₂.hom) : CellIso m E.loose e₁ e₂ where
  hom := E.cell
  inv := E.desc (cellId m) e₁.hom_inv_id e₂.hom_inv_id
  hom_inv_id := E.vcomp_desc (cellId m) e₁.hom_inv_id e₂.hom_inv_id
  inv_hom_id := by
    rw [E.desc_vcomp (f'' := e₁.hom) (g'' := e₂.hom) (cellId m) E.cell e₁.hom_inv_id e₂.hom_inv_id,
      PseudoDoubleCategory.id_vcomp, E.desc_self]

@[simp]
theorem toCellIso_hom {a b c d : D} {e₁ : a ≅ c} {e₂ : b ≅ d} {m : Loose a b}
    (E : Extension e₁.hom m e₂.hom) : E.toCellIso.hom = E.cell := (rfl)

@[simp]
theorem toCellIso_inv {a b c d : D} {e₁ : a ≅ c} {e₂ : b ≅ d} {m : Loose a b}
    (E : Extension e₁.hom m e₂.hom) :
    E.toCellIso.inv = E.desc (cellId m) e₁.hom_inv_id e₂.hom_inv_id := (rfl)

/-- An extension along `(𝟙, 𝟙)` is canonically globularly isomorphic to the original loose
arrow. -/
def toGlobularIso {a b : D} {m : Loose a b} (E : Extension (𝟙 a) m (𝟙 b)) :
    GlobularIso m E.loose :=
  E.toCellIso (e₁ := Iso.refl a) (e₂ := Iso.refl b)

@[simp]
theorem toGlobularIso_hom {a b : D} {m : Loose a b} (E : Extension (𝟙 a) m (𝟙 b)) :
    E.toGlobularIso.hom = E.cell := (rfl)

@[simp]
theorem toGlobularIso_inv {a b : D} {m : Loose a b} (E : Extension (𝟙 a) m (𝟙 b)) :
    E.toGlobularIso.inv =
      E.desc (cellId m) (Category.id_comp _) (Category.id_comp _) := (rfl)

/-- Extending along `(h, k)` after extending along `(f, g)` is an extension along
`(f ≫ h, g ≫ k)`. Its body is exposed so the extended loose arrow retains its definitional
type. -/
@[expose]
def comp {a b c d c' d' : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (E₁ : Extension f m g) (E₂ : Extension h E₁.loose k)
    (hf : f ≫ h = f' := by cat_disch) (hg : g ≫ k = g' := by cat_disch) :
    Extension f' m g' where
  loose := E₂.loose
  cell := vcomp E₁.cell E₂.cell hf hg
  desc {c'' d'' p h' k' f'' g''} θ hf' hg' :=
    E₂.desc (E₁.desc θ (by rw [← hf', ← hf, Category.assoc])
      (by rw [← hg', ← hg, Category.assoc])) rfl rfl
  vcomp_desc {c'' d'' p h' k' f'' g''} θ hf' hg' := by
    rw [PseudoDoubleCategory.vcomp_assoc E₁.cell E₂.cell _
      (f₂₃ := h ≫ h') (g₂₃ := k ≫ k') (hf₁₂ := hf) (hg₁₂ := hg)]
    simp
  desc_unique {c'' d'' p h' k' f'' g''} θ hf' hg' φ hφ := by
    refine E₂.desc_unique _ rfl rfl φ (E₁.desc_unique θ _ _ (vcomp E₂.cell φ rfl rfl) ?_)
    rw [← PseudoDoubleCategory.vcomp_assoc E₁.cell E₂.cell φ hf hg rfl rfl]
    exact hφ

@[simp]
theorem comp_loose {a b c d c' d' : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (E₁ : Extension f m g) (E₂ : Extension h E₁.loose k)
    (hf : f ≫ h = f') (hg : g ≫ k = g') : (E₁.comp E₂ hf hg).loose = E₂.loose := (rfl)

@[simp]
theorem comp_cell {a b c d c' d' : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (E₁ : Extension f m g) (E₂ : Extension h E₁.loose k)
    (hf : f ≫ h = f') (hg : g ≫ k = g') :
    (E₁.comp E₂ hf hg).cell = vcomp E₁.cell E₂.cell hf hg := (rfl)

@[simp]
theorem comp_desc {a b c d c' d' c'' d'' : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (E₁ : Extension f m g) (E₂ : Extension h E₁.loose k)
    (hf : f ≫ h = f') (hg : g ≫ k = g')
    {p : Loose c'' d''} {h' : c' ⟶ c''} {k' : d' ⟶ d''} {f'' : a ⟶ c''} {g'' : b ⟶ d''}
    (θ : Cell m p f'' g'') (hf' : f' ≫ h' = f'') (hg' : g' ≫ k' = g'') :
    (E₁.comp E₂ hf hg).desc θ hf' hg' =
      E₂.desc (E₁.desc θ (by rw [← hf', ← hf, Category.assoc])
        (by rw [← hg', ← hg, Category.assoc])) rfl rfl := (rfl)

/-- The canonical globular isomorphism comparing an extension along `(f ≫ h, g ≫ k)` with an
iterated extension. -/
def compIso {a b c d c' d' : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (E₁ : Extension f m g) (E₂ : Extension h E₁.loose k) (E : Extension f' m g')
    (hf : f ≫ h = f' := by cat_disch) (hg : g ≫ k = g' := by cat_disch) :
    GlobularIso E.loose E₂.loose :=
  E.uniqueUpToIso (E₁.comp E₂ hf hg)

@[simp]
theorem cell_vcomp_compIso_hom {a b c d c' d' : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (E₁ : Extension f m g) (E₂ : Extension h E₁.loose k) (E : Extension f' m g')
    (hf : f ≫ h = f' := by cat_disch) (hg : g ≫ k = g' := by cat_disch) :
    vcomp E.cell (compIso E₁ E₂ E hf hg).hom (Category.comp_id f') (Category.comp_id g') =
      vcomp E₁.cell E₂.cell hf hg :=
  E.cell_vcomp_uniqueUpToIso_hom (E₁.comp E₂ hf hg)

@[simp]
theorem cell_vcomp_compIso_inv {a b c d c' d' : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d}
    {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (E₁ : Extension f m g) (E₂ : Extension h E₁.loose k) (E : Extension f' m g')
    (hf : f ≫ h = f' := by cat_disch) (hg : g ≫ k = g' := by cat_disch) :
    vcomp (vcomp E₁.cell E₂.cell hf hg) (compIso E₁ E₂ E hf hg).inv
      (Category.comp_id f') (Category.comp_id g') = E.cell :=
  E.cell_vcomp_uniqueUpToIso_inv (E₁.comp E₂ hf hg)

end Extension

/-- `(srcTgt D).op` is a fibration iff every loose arrow admits an extension along every pair of
source tight arrows. -/
theorem isFibered_srcTgt_op_iff_nonempty_extension (D : Type u) [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] :
    (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).op.IsFibered ↔
      ∀ {a b c d : D} (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d),
        Nonempty (Extension f m g) := by
  rw [isFibered_srcTgt_op_iff_exists_isOpcartesianCell]
  exact ⟨fun h _ _ _ _ f m g =>
      (nonempty_extension_iff_exists_isOpcartesianCell f m g).mpr (h f m g),
    fun h _ _ _ _ f m g =>
      (nonempty_extension_iff_exists_isOpcartesianCell f m g).mp (h f m g)⟩

end LawfulExtension

end TauCeti
