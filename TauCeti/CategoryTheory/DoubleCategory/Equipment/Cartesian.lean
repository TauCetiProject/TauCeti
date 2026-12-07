/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.LooseArrow.Basic
public import TauCeti.CategoryTheory.FiberedCategory.Opposite

/-!
# Cartesian and opcartesian cells in pseudo double categories

A cell `α : Cell m n f g` in a pseudo double category `D` is *cartesian* (`TauCeti.IsCartesianCell`)
when every cell `θ : Cell p n f' g'` with `h ≫ f = f'` and `k ≫ g = g'` factors uniquely through
`α` as `vcomp φ α`. Dually, `α` is *opcartesian* (`TauCeti.IsOpcartesianCell`) when every cell
`θ : Cell m p f' g'` with `f ≫ h = f'` and `g ≫ k = g'` factors uniquely as `vcomp α φ`.

Under `TauCeti.PseudoDoubleCategory.srcTgt D : LooseArrow D ⥤ D × D`, cartesian cells are
precisely the strongly cartesian morphisms (`Functor.IsStronglyCartesian`) and opcartesian cells are
precisely the strongly cocartesian morphisms (`Functor.IsStronglyCocartesian`), equivalently the
strongly cartesian morphisms for `(srcTgt D).op`. Composition, cancellation, stability under
invertible cells, and invertibility over tight isomorphisms all follow from Mathlib's fibered
category API via this correspondence.

## Main declarations

* `TauCeti.IsCartesianCell` and `TauCeti.IsOpcartesianCell`: cartesian and opcartesian cell
  predicates, with universal factorizations `IsCartesianCell.lift` and `IsOpcartesianCell.desc`.
* `TauCeti.isCartesianCell_iff_isStronglyCartesian`,
  `TauCeti.isOpcartesianCell_iff_isStronglyCocartesian`, and
  `TauCeti.isOpcartesianCell_iff_isStronglyCartesian_op`: equivalence with strongly
  cartesian/cocartesian morphisms for `srcTgt D`.
* `TauCeti.isCartesianCell_vcomp`, `TauCeti.IsCartesianCell.of_vcomp`,
  `TauCeti.isCartesianCell_of_isIsoCell`, `TauCeti.isIsoCell_iff_isCartesianCell`, and their duals
  for `IsOpcartesianCell`: composition, cancellation, and invertibility properties.
* `TauCeti.isFibered_srcTgt_iff_exists_isCartesianCell` and
  `TauCeti.isFibered_srcTgt_op_iff_exists_isOpcartesianCell`: characterization of when `srcTgt D`
  or `(srcTgt D).op` is fibered in terms of cartesian and opcartesian lifts.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §4.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-! ### Cartesian and opcartesian cell predicates -/

section Predicates

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- A cell `α : Cell m n f g` is cartesian if every cell `θ : Cell p n f' g'` with `h ≫ f = f'`
and `k ≫ g = g'` factors uniquely as `vcomp φ α`. -/
class IsCartesianCell {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) : Prop where
  universal_property : ∀ {a' b' : D} {p : Loose a' b'} {h : a' ⟶ a} {k : b' ⟶ b}
    {f' : a' ⟶ c} {g' : b' ⟶ d} (θ : Cell p n f' g')
    (hf : h ≫ f = f' := by cat_disch) (hg : k ≫ g = g' := by cat_disch),
    ∃! φ : Cell p m h k, vcomp φ α hf hg = θ

/-- Convenience constructor for `IsCartesianCell` using composite frames `h ≫ f` and `k ≫ g`
directly. -/
theorem IsCartesianCell.mk' {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g)
    (h : ∀ {a' b' : D} {p : Loose a' b'} {h : a' ⟶ a} {k : b' ⟶ b}
      (θ : Cell p n (h ≫ f) (k ≫ g)), ∃! φ : Cell p m h k, vcomp φ α rfl rfl = θ) :
    IsCartesianCell α where
  universal_property := by
    intro a' b' p h' k' f' g' θ hf hg
    subst hf hg
    exact h θ

namespace IsCartesianCell

/-- The unique cell factoring `θ` through a cartesian cell `α`. -/
noncomputable def lift {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) [IsCartesianCell α] {a' b' : D} {p : Loose a' b'}
    {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ c} {g' : b' ⟶ d} (θ : Cell p n f' g')
    (hf : h ≫ f = f' := by cat_disch) (hg : k ≫ g = g' := by cat_disch) : Cell p m h k :=
  Classical.choose (IsCartesianCell.universal_property (α := α) θ hf hg)

@[simp]
theorem lift_vcomp {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) [IsCartesianCell α] {a' b' : D} {p : Loose a' b'}
    {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ c} {g' : b' ⟶ d} (θ : Cell p n f' g')
    (hf : h ≫ f = f' := by cat_disch) (hg : k ≫ g = g' := by cat_disch) :
    vcomp (lift α θ hf hg) α hf hg = θ :=
  (Classical.choose_spec (IsCartesianCell.universal_property (α := α) θ hf hg)).1

theorem lift_unique {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) [IsCartesianCell α] {a' b' : D} {p : Loose a' b'}
    {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ c} {g' : b' ⟶ d} (θ : Cell p n f' g')
    (hf : h ≫ f = f' := by cat_disch) (hg : k ≫ g = g' := by cat_disch)
    (φ : Cell p m h k) (hφ : vcomp φ α hf hg = θ) : φ = lift α θ hf hg :=
  (Classical.choose_spec (IsCartesianCell.universal_property (α := α) θ hf hg)).2 φ hφ

/-- Right cancellation for tight composition with a cartesian cell. -/
theorem ext {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) [IsCartesianCell α] {a' b' : D} {p : Loose a' b'}
    {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ c} {g' : b' ⟶ d}
    {φ ψ : Cell p m h k} (hf : h ≫ f = f' := by cat_disch) (hg : k ≫ g = g' := by cat_disch)
    (heq : vcomp φ α hf hg = vcomp ψ α hf hg) : φ = ψ :=
  (lift_unique α (vcomp ψ α hf hg) hf hg φ heq).trans
    (lift_unique α (vcomp ψ α hf hg) hf hg ψ rfl).symm

@[simp]
theorem lift_vcomp_self {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) [IsCartesianCell α]
    {a' b' : D} {p : Loose a' b'} {h : a' ⟶ a} {k : b' ⟶ b}
    {f' : a' ⟶ c} {g' : b' ⟶ d} (φ : Cell p m h k)
    (hf : h ≫ f = f' := by cat_disch) (hg : k ≫ g = g' := by cat_disch) :
    lift α (vcomp φ α hf hg) hf hg = φ :=
  (lift_unique α (vcomp φ α hf hg) hf hg φ rfl).symm

theorem cast {a b c d : D} {m : Loose a b} {n : Loose c d} {f f' : a ⟶ c} {g g' : b ⟶ d}
    (α : Cell m n f g) (hf : f = f') (hg : g = g') [hα : IsCartesianCell α] :
    IsCartesianCell (α.cast hf hg) := by
  subst hf hg
  simpa using hα

@[simp]
theorem cast_iff {a b c d : D} {m : Loose a b} {n : Loose c d} {f f' : a ⟶ c} {g g' : b ⟶ d}
    (α : Cell m n f g) (hf : f = f') (hg : g = g') :
    IsCartesianCell (α.cast hf hg) ↔ IsCartesianCell α := by
  subst hf hg
  simp

end IsCartesianCell

/-- A cell `α : Cell m n f g` is opcartesian if every cell `θ : Cell m p f' g'` with `f ≫ h = f'`
and `g ≫ k = g'` factors uniquely as `vcomp α φ`. -/
class IsOpcartesianCell {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) : Prop where
  universal_property : ∀ {c' d' : D} {p : Loose c' d'} {h : c ⟶ c'} {k : d ⟶ d'}
    {f' : a ⟶ c'} {g' : b ⟶ d'} (θ : Cell m p f' g')
    (hf : f ≫ h = f' := by cat_disch) (hg : g ≫ k = g' := by cat_disch),
    ∃! φ : Cell n p h k, vcomp α φ hf hg = θ

/-- Convenience constructor for `IsOpcartesianCell` using composite frames `f ≫ h` and `g ≫ k`
directly. -/
theorem IsOpcartesianCell.mk' {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g)
    (h : ∀ {c' d' : D} {p : Loose c' d'} {h : c ⟶ c'} {k : d ⟶ d'}
      (θ : Cell m p (f ≫ h) (g ≫ k)), ∃! φ : Cell n p h k, vcomp α φ rfl rfl = θ) :
    IsOpcartesianCell α where
  universal_property := by
    intro c' d' p h' k' f' g' θ hf hg
    subst hf hg
    exact h θ

namespace IsOpcartesianCell

/-- The unique cell factoring `θ` through an opcartesian cell `α`. -/
noncomputable def desc {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) [IsOpcartesianCell α] {c' d' : D} {p : Loose c' d'}
    {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'} (θ : Cell m p f' g')
    (hf : f ≫ h = f' := by cat_disch) (hg : g ≫ k = g' := by cat_disch) : Cell n p h k :=
  Classical.choose (IsOpcartesianCell.universal_property (α := α) θ hf hg)

@[simp]
theorem vcomp_desc {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) [IsOpcartesianCell α] {c' d' : D} {p : Loose c' d'}
    {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'} (θ : Cell m p f' g')
    (hf : f ≫ h = f' := by cat_disch) (hg : g ≫ k = g' := by cat_disch) :
    vcomp α (desc α θ hf hg) hf hg = θ :=
  (Classical.choose_spec (IsOpcartesianCell.universal_property (α := α) θ hf hg)).1

theorem desc_unique {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) [IsOpcartesianCell α] {c' d' : D} {p : Loose c' d'}
    {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'} (θ : Cell m p f' g')
    (hf : f ≫ h = f' := by cat_disch) (hg : g ≫ k = g' := by cat_disch)
    (φ : Cell n p h k) (hφ : vcomp α φ hf hg = θ) : φ = desc α θ hf hg :=
  (Classical.choose_spec (IsOpcartesianCell.universal_property (α := α) θ hf hg)).2 φ hφ

/-- Left cancellation for tight composition with an opcartesian cell. -/
theorem ext {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) [IsOpcartesianCell α] {c' d' : D} {p : Loose c' d'}
    {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    {φ ψ : Cell n p h k} (hf : f ≫ h = f' := by cat_disch) (hg : g ≫ k = g' := by cat_disch)
    (heq : vcomp α φ hf hg = vcomp α ψ hf hg) : φ = ψ :=
  (desc_unique α (vcomp α ψ hf hg) hf hg φ heq).trans
    (desc_unique α (vcomp α ψ hf hg) hf hg ψ rfl).symm

@[simp]
theorem desc_vcomp_self {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) [IsOpcartesianCell α]
    {c' d' : D} {p : Loose c' d'} {h : c ⟶ c'} {k : d ⟶ d'}
    {f' : a ⟶ c'} {g' : b ⟶ d'} (φ : Cell n p h k)
    (hf : f ≫ h = f' := by cat_disch) (hg : g ≫ k = g' := by cat_disch) :
    desc α (vcomp α φ hf hg) hf hg = φ :=
  (desc_unique α (vcomp α φ hf hg) hf hg φ rfl).symm

theorem cast {a b c d : D} {m : Loose a b} {n : Loose c d} {f f' : a ⟶ c} {g g' : b ⟶ d}
    (α : Cell m n f g) (hf : f = f') (hg : g = g') [hα : IsOpcartesianCell α] :
    IsOpcartesianCell (α.cast hf hg) := by
  subst hf hg
  simpa using hα

@[simp]
theorem cast_iff {a b c d : D} {m : Loose a b} {n : Loose c d} {f f' : a ⟶ c} {g g' : b ⟶ d}
    (α : Cell m n f g) (hf : f = f') (hg : g = g') :
    IsOpcartesianCell (α.cast hf hg) ↔ IsOpcartesianCell α := by
  subst hf hg
  simp

end IsOpcartesianCell

end Predicates

/-! ### Correspondence with `srcTgt D` -/

section SrcTgt

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

@[simp]
theorem IsCartesianCell.lift_self {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) [IsCartesianCell α]
    (hf : 𝟙 a ≫ f = f := by cat_disch) (hg : 𝟙 b ≫ g = g := by cat_disch) :
    IsCartesianCell.lift α α hf hg = cellId m :=
  (IsCartesianCell.lift_unique α α hf hg (cellId m) (PseudoDoubleCategory.id_vcomp α)).symm

@[simp]
theorem IsOpcartesianCell.desc_self {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) [IsOpcartesianCell α]
    (hf : f ≫ 𝟙 c = f := by cat_disch) (hg : g ≫ 𝟙 d = g := by cat_disch) :
    IsOpcartesianCell.desc α α hf hg = cellId n :=
  (IsOpcartesianCell.desc_unique α α hf hg (cellId n) (PseudoDoubleCategory.vcomp_id α)).symm

/-- A cell `α : Cell m n f g` is cartesian iff its morphism `⟨f, g, α⟩` in `LooseArrow D` is
strongly cartesian for `PseudoDoubleCategory.srcTgt D`. -/
theorem isCartesianCell_iff_isStronglyCartesian {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    IsCartesianCell α ↔
      (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian (CategoryTheory.Prod.mkHom f g)
        (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow.{u, v, w, x} D) ⟶ ⟨c, d, n⟩) := by
  constructor
  · intro hα
    refine {
      toIsHomLift := LooseArrow.isHomLift_srcTgt_mk (X := ⟨a, b, m⟩) (Y := ⟨c, d, n⟩) f g α
      universal_property' := fun {X'} hk φ' hφ' => ?_ }
    rcases X' with ⟨a', b', p⟩
    rcases hk with ⟨h, k⟩
    rcases φ' with ⟨f', g', θ⟩
    obtain ⟨hf', hg'⟩ :=
      (LooseArrow.isHomLift_srcTgt_iff (h ≫ f) (k ≫ g) ⟨f', g', θ⟩).mp hφ'
    dsimp at hf' hg'
    obtain ⟨ψ, hψ, huniq⟩ := IsCartesianCell.universal_property (α := α) θ hf'.symm hg'.symm
    refine ⟨⟨h, k, ψ⟩,
      ⟨LooseArrow.isHomLift_srcTgt_mk (X := ⟨a', b', p⟩) (Y := ⟨a, b, m⟩) h k ψ, ?_⟩, ?_⟩
    · exact LooseArrow.Hom.ext hf'.symm hg'.symm (by
        rw [LooseArrow.comp_cell, PseudoDoubleCategory.cast_vcomp]
        exact hψ)
    · rintro ⟨hl, hr, χ⟩ ⟨hχ₁, hχ₂⟩
      obtain ⟨rfl, rfl⟩ := (LooseArrow.isHomLift_srcTgt_iff h k ⟨hl, hr, χ⟩).mp hχ₁
      have hcomp : vcomp χ α hf'.symm hg'.symm = θ := by
        have hc := LooseArrow.cell_cast_eq_of_eq hχ₂
        simpa only [LooseArrow.comp_cell, PseudoDoubleCategory.cast_vcomp] using hc
      exact congrArg (LooseArrow.Hom.mk hl hr) (huniq χ hcomp)
  · intro hα
    refine IsCartesianCell.mk' α fun {a' b' p h k} θ => ?_
    let φ' : (⟨a', b', p⟩ : LooseArrow.{u, v, w, x} D) ⟶ ⟨c, d, n⟩ := ⟨h ≫ f, k ≫ g, θ⟩
    have hlift : (PseudoDoubleCategory.srcTgt D).IsHomLift
        (CategoryTheory.Prod.mkHom h k ≫ CategoryTheory.Prod.mkHom f g) φ' :=
      LooseArrow.isHomLift_srcTgt_mk (X := ⟨a', b', p⟩) (Y := ⟨c, d, n⟩) (h ≫ f) (k ≫ g) θ
    obtain ⟨χ, ⟨hχ₁, hχ₂⟩, huniq⟩ :=
      @Functor.IsStronglyCartesian.universal_property' _ _ _ _ _ _ _ _ _ _ _ hα
        (⟨a', b', p⟩ : LooseArrow.{u, v, w, x} D) (CategoryTheory.Prod.mkHom h k) φ' hlift
    rcases χ with ⟨hl', hr', χc⟩
    obtain ⟨rfl, rfl⟩ := (LooseArrow.isHomLift_srcTgt_iff h k ⟨hl', hr', χc⟩).mp hχ₁
    refine ⟨χc, ?_, ?_⟩
    · have hc := LooseArrow.cell_cast_eq_of_eq hχ₂
      simpa only [LooseArrow.comp_cell, PseudoDoubleCategory.cast_vcomp] using hc
    · intro ψ hψ
      have hχψ : (⟨hl', hr', ψ⟩ : (⟨a', b', p⟩ : LooseArrow D) ⟶ ⟨a, b, m⟩) = ⟨hl', hr', χc⟩ :=
        huniq ⟨hl', hr', ψ⟩ ⟨LooseArrow.isHomLift_srcTgt_mk (X := ⟨a', b', p⟩)
          (Y := ⟨a, b, m⟩) hl' hr' ψ, LooseArrow.Hom.ext rfl rfl (by
            rw [LooseArrow.comp_cell, PseudoDoubleCategory.cast_vcomp]
            exact hψ)⟩
      simpa using LooseArrow.cell_cast_eq_of_eq hχψ

instance IsCartesianCell.isStronglyCartesian {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) [h : IsCartesianCell α] :
    (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian (CategoryTheory.Prod.mkHom f g)
      (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow.{u, v, w, x} D) ⟶ ⟨c, d, n⟩) :=
  (isCartesianCell_iff_isStronglyCartesian α).mp h

theorem IsCartesianCell.of_isStronglyCartesian {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g)
    [h : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian (CategoryTheory.Prod.mkHom f g)
      (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow.{u, v, w, x} D) ⟶ ⟨c, d, n⟩)] :
    IsCartesianCell α :=
  (isCartesianCell_iff_isStronglyCartesian α).mpr h

/-- A morphism `φ` in `LooseArrow D` lifting `(f, g)` along `srcTgt D` is strongly cartesian iff
its underlying cell is cartesian. -/
theorem isStronglyCartesian_srcTgt_iff {X Y : LooseArrow.{u, v, w, x} D}
    {f : X.src ⟶ Y.src} {g : X.tgt ⟶ Y.tgt} (φ : X ⟶ Y)
    [(PseudoDoubleCategory.srcTgt D).IsHomLift (CategoryTheory.Prod.mkHom f g) φ] :
    (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian (CategoryTheory.Prod.mkHom f g) φ ↔
      IsCartesianCell (LooseArrow.cellOfIsHomLift (f := f) (g := g) φ) := by
  rcases X with ⟨a, b, m⟩
  rcases Y with ⟨c, d, n⟩
  rcases φ with ⟨f', g', α⟩
  obtain ⟨rfl, rfl⟩ := (LooseArrow.isHomLift_srcTgt_iff f g ⟨f', g', α⟩).mp inferInstance
  simpa using (isCartesianCell_iff_isStronglyCartesian α).symm

/-- A cell `α : Cell m n f g` is opcartesian iff its morphism `⟨f, g, α⟩` in `LooseArrow D` is
strongly cocartesian for `PseudoDoubleCategory.srcTgt D`. -/
theorem isOpcartesianCell_iff_isStronglyCocartesian {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    IsOpcartesianCell α ↔
      (PseudoDoubleCategory.srcTgt D).IsStronglyCocartesian (CategoryTheory.Prod.mkHom f g)
        (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow.{u, v, w, x} D) ⟶ ⟨c, d, n⟩) := by
  constructor
  · intro hα
    refine {
      toIsHomLift := LooseArrow.isHomLift_srcTgt_mk (X := ⟨a, b, m⟩) (Y := ⟨c, d, n⟩) f g α
      universal_property' := fun {Y'} hk φ' hφ' => ?_ }
    rcases Y' with ⟨c', d', p⟩
    rcases hk with ⟨h, k⟩
    rcases φ' with ⟨f', g', θ⟩
    obtain ⟨hf', hg'⟩ :=
      (LooseArrow.isHomLift_srcTgt_iff (f ≫ h) (g ≫ k) ⟨f', g', θ⟩).mp hφ'
    dsimp at hf' hg'
    obtain ⟨ψ, hψ, huniq⟩ := IsOpcartesianCell.universal_property (α := α) θ hf'.symm hg'.symm
    refine ⟨⟨h, k, ψ⟩,
      ⟨LooseArrow.isHomLift_srcTgt_mk (X := ⟨c, d, n⟩) (Y := ⟨c', d', p⟩) h k ψ, ?_⟩, ?_⟩
    · exact LooseArrow.Hom.ext hf'.symm hg'.symm (by
        rw [LooseArrow.comp_cell, PseudoDoubleCategory.cast_vcomp]
        exact hψ)
    · rintro ⟨hl, hr, χ⟩ ⟨hχ₁, hχ₂⟩
      obtain ⟨rfl, rfl⟩ := (LooseArrow.isHomLift_srcTgt_iff h k ⟨hl, hr, χ⟩).mp hχ₁
      have hcomp : vcomp α χ hf'.symm hg'.symm = θ := by
        have hc := LooseArrow.cell_cast_eq_of_eq hχ₂
        simpa only [LooseArrow.comp_cell, PseudoDoubleCategory.cast_vcomp] using hc
      exact congrArg (LooseArrow.Hom.mk hl hr) (huniq χ hcomp)
  · intro hα
    refine IsOpcartesianCell.mk' α fun {c' d' p h k} θ => ?_
    let φ' : (⟨a, b, m⟩ : LooseArrow.{u, v, w, x} D) ⟶ ⟨c', d', p⟩ := ⟨f ≫ h, g ≫ k, θ⟩
    have hlift : (PseudoDoubleCategory.srcTgt D).IsHomLift
        (CategoryTheory.Prod.mkHom f g ≫ CategoryTheory.Prod.mkHom h k) φ' :=
      LooseArrow.isHomLift_srcTgt_mk (X := ⟨a, b, m⟩) (Y := ⟨c', d', p⟩) (f ≫ h) (g ≫ k) θ
    obtain ⟨χ, ⟨hχ₁, hχ₂⟩, huniq⟩ :=
      @Functor.IsStronglyCocartesian.universal_property' _ _ _ _ _ _ _ _ _ _ _ hα
        (⟨c', d', p⟩ : LooseArrow.{u, v, w, x} D) (CategoryTheory.Prod.mkHom h k) φ' hlift
    rcases χ with ⟨hl', hr', χc⟩
    obtain ⟨rfl, rfl⟩ := (LooseArrow.isHomLift_srcTgt_iff h k ⟨hl', hr', χc⟩).mp hχ₁
    refine ⟨χc, ?_, ?_⟩
    · have hc := LooseArrow.cell_cast_eq_of_eq hχ₂
      simpa only [LooseArrow.comp_cell, PseudoDoubleCategory.cast_vcomp] using hc
    · intro ψ hψ
      have hχψ : (⟨hl', hr', ψ⟩ : (⟨c, d, n⟩ : LooseArrow D) ⟶ ⟨c', d', p⟩) = ⟨hl', hr', χc⟩ :=
        huniq ⟨hl', hr', ψ⟩ ⟨LooseArrow.isHomLift_srcTgt_mk (X := ⟨c, d, n⟩)
          (Y := ⟨c', d', p⟩) hl' hr' ψ, LooseArrow.Hom.ext rfl rfl (by
            rw [LooseArrow.comp_cell, PseudoDoubleCategory.cast_vcomp]
            exact hψ)⟩
      simpa using LooseArrow.cell_cast_eq_of_eq hχψ

/-- A cell `α : Cell m n f g` is opcartesian iff the opposite of `⟨f, g, α⟩` in `(LooseArrow D)ᵒᵖ`
is strongly cartesian for `(PseudoDoubleCategory.srcTgt D).op`. -/
theorem isOpcartesianCell_iff_isStronglyCartesian_op {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    IsOpcartesianCell α ↔
      (PseudoDoubleCategory.srcTgt D).op.IsStronglyCartesian
        (CategoryTheory.Prod.mkHom f g).op
        (Quiver.Hom.op
          (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow.{u, v, w, x} D) ⟶ ⟨c, d, n⟩)) :=
  (isOpcartesianCell_iff_isStronglyCocartesian α).trans
    (Functor.isStronglyCartesian_op_iff (p := PseudoDoubleCategory.srcTgt D)
      (CategoryTheory.Prod.mkHom f g)
      (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow.{u, v, w, x} D) ⟶ ⟨c, d, n⟩)).symm

instance IsOpcartesianCell.isStronglyCocartesian {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) [h : IsOpcartesianCell α] :
    (PseudoDoubleCategory.srcTgt D).IsStronglyCocartesian (CategoryTheory.Prod.mkHom f g)
      (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow.{u, v, w, x} D) ⟶ ⟨c, d, n⟩) :=
  (isOpcartesianCell_iff_isStronglyCocartesian α).mp h

instance IsOpcartesianCell.isStronglyCartesian_op {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) [h : IsOpcartesianCell α] :
    (PseudoDoubleCategory.srcTgt D).op.IsStronglyCartesian (CategoryTheory.Prod.mkHom f g).op
      (Quiver.Hom.op
        (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow.{u, v, w, x} D) ⟶ ⟨c, d, n⟩)) :=
  (isOpcartesianCell_iff_isStronglyCartesian_op α).mp h

theorem IsOpcartesianCell.of_isStronglyCocartesian {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g)
    [h : (PseudoDoubleCategory.srcTgt D).IsStronglyCocartesian (CategoryTheory.Prod.mkHom f g)
      (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow.{u, v, w, x} D) ⟶ ⟨c, d, n⟩)] :
    IsOpcartesianCell α :=
  (isOpcartesianCell_iff_isStronglyCocartesian α).mpr h

theorem IsOpcartesianCell.of_isStronglyCartesian_op {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g)
    [h : (PseudoDoubleCategory.srcTgt D).op.IsStronglyCartesian (CategoryTheory.Prod.mkHom f g).op
      (Quiver.Hom.op
        (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow.{u, v, w, x} D) ⟶ ⟨c, d, n⟩))] :
    IsOpcartesianCell α :=
  (isOpcartesianCell_iff_isStronglyCartesian_op α).mpr h

/-- A morphism `φ` in `LooseArrow D` lifting `(f, g)` along `srcTgt D` is strongly cocartesian
iff its underlying cell is opcartesian. -/
theorem isStronglyCocartesian_srcTgt_iff {X Y : LooseArrow.{u, v, w, x} D}
    {f : X.src ⟶ Y.src} {g : X.tgt ⟶ Y.tgt} (φ : X ⟶ Y)
    [(PseudoDoubleCategory.srcTgt D).IsHomLift (CategoryTheory.Prod.mkHom f g) φ] :
    (PseudoDoubleCategory.srcTgt D).IsStronglyCocartesian (CategoryTheory.Prod.mkHom f g) φ ↔
      IsOpcartesianCell (LooseArrow.cellOfIsHomLift (f := f) (g := g) φ) := by
  rcases X with ⟨a, b, m⟩
  rcases Y with ⟨c, d, n⟩
  rcases φ with ⟨f', g', α⟩
  obtain ⟨rfl, rfl⟩ := (LooseArrow.isHomLift_srcTgt_iff f g ⟨f', g', α⟩).mp inferInstance
  simpa using (isOpcartesianCell_iff_isStronglyCocartesian α).symm

end SrcTgt

/-! ### Composition, cancellation, and invertibility -/

section CompositionAndIso

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- The tight composite of two cartesian cells is cartesian. -/
theorem isCartesianCell_vcomp_of_eq {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    {f'' : a ⟶ e} {g'' : b ⟶ e'} (α : Cell m n f g) (β : Cell n p f' g')
    [IsCartesianCell α] [IsCartesianCell β]
    (hf : f ≫ f' = f'' := by cat_disch) (hg : g ≫ g' = g'' := by cat_disch) :
    IsCartesianCell (vcomp α β hf hg) := by
  subst hf hg
  refine IsCartesianCell.of_isStronglyCartesian (vcomp α β rfl rfl)
    (h := Functor.IsStronglyCartesian.comp (p := PseudoDoubleCategory.srcTgt D)
      (f := CategoryTheory.Prod.mkHom f g) (g := CategoryTheory.Prod.mkHom f' g')
      (φ := (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩))
      (ψ := (⟨f', g', β⟩ : (⟨c, d, n⟩ : LooseArrow D) ⟶ ⟨e, e', p⟩)))

instance isCartesianCell_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    (α : Cell m n f g) (β : Cell n p f' g') [IsCartesianCell α] [IsCartesianCell β] :
    IsCartesianCell (vcomp α β rfl rfl) :=
  isCartesianCell_vcomp_of_eq α β rfl rfl

/-- If `vcomp α β` and `β` are cartesian, then `α` is cartesian. -/
theorem IsCartesianCell.of_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    {f'' : a ⟶ e} {g'' : b ⟶ e'} (α : Cell m n f g) (β : Cell n p f' g')
    [IsCartesianCell β] (hf : f ≫ f' = f'') (hg : g ≫ g' = g'')
    [h : IsCartesianCell (vcomp α β hf hg)] : IsCartesianCell α := by
  subst hf hg
  have : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian
      (CategoryTheory.Prod.mkHom f g ≫ CategoryTheory.Prod.mkHom f' g')
      ((⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩) ≫
        (⟨f', g', β⟩ : (⟨c, d, n⟩ : LooseArrow D) ⟶ ⟨e, e', p⟩)) :=
    IsCartesianCell.isStronglyCartesian (vcomp α β rfl rfl)
  have := LooseArrow.isHomLift_srcTgt_mk (X := ⟨a, b, m⟩) (Y := ⟨c, d, n⟩) f g α
  exact IsCartesianCell.of_isStronglyCartesian α
    (h := Functor.IsStronglyCartesian.of_comp (p := PseudoDoubleCategory.srcTgt D)
      (f := CategoryTheory.Prod.mkHom f g) (g := CategoryTheory.Prod.mkHom f' g')
      (φ := (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩))
      (ψ := (⟨f', g', β⟩ : (⟨c, d, n⟩ : LooseArrow D) ⟶ ⟨e, e', p⟩)))

/-- Every invertible cell is cartesian. -/
instance isCartesianCell_of_isIsoCell {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g] (α : Cell m n f g) [IsIsoCell α] :
    IsCartesianCell α := by
  have : IsIso (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow.{u, v, w, x} D) ⟶ ⟨c, d, n⟩) :=
    LooseArrow.isIso_of_isIsoCell _
  have := LooseArrow.isHomLift_srcTgt_mk (X := ⟨a, b, m⟩) (Y := ⟨c, d, n⟩) f g α
  exact IsCartesianCell.of_isStronglyCartesian α
    (h := Functor.IsStronglyCartesian.of_isIso (PseudoDoubleCategory.srcTgt D)
      (CategoryTheory.Prod.mkHom f g)
      (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩))

/-- Postcomposing a cell with an invertible cell preserves and reflects being cartesian. -/
theorem IsCartesianCell.vcomp_iso_iff {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    {f'' : a ⟶ e} {g'' : b ⟶ e'} [IsIso f'] [IsIso g']
    (α : Cell m n f g) (β : Cell n p f' g') [IsIsoCell β]
    (hf : f ≫ f' = f'' := by cat_disch) (hg : g ≫ g' = g'' := by cat_disch) :
    IsCartesianCell (vcomp α β hf hg) ↔ IsCartesianCell α :=
  ⟨fun h => IsCartesianCell.of_vcomp α β hf hg (h := h),
    fun _ => isCartesianCell_vcomp_of_eq α β hf hg⟩

/-- Precomposing a cell with an invertible cell preserves and reflects being cartesian. -/
theorem IsCartesianCell.iso_vcomp_iff {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    {f'' : a ⟶ e} {g'' : b ⟶ e'} [IsIso f] [IsIso g]
    (α : Cell m n f g) [IsIsoCell α] (β : Cell n p f' g')
    (hf : f ≫ f' = f'' := by cat_disch) (hg : g ≫ g' = g'' := by cat_disch) :
    IsCartesianCell (vcomp α β hf hg) ↔ IsCartesianCell β := by
  constructor
  · intro h
    have heq : vcomp (invCell α) (vcomp α β hf hg)
        (by rw [← hf, IsIso.inv_hom_id_assoc]) (by rw [← hg, IsIso.inv_hom_id_assoc]) = β := by
      rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 c) (g₁₂ := 𝟙 d)]
      simp
    rw [← heq]
    exact isCartesianCell_vcomp_of_eq (invCell α) (vcomp α β hf hg) _ _
  · intro _
    exact isCartesianCell_vcomp_of_eq α β hf hg

/-- A cartesian cell whose tight frames are isomorphisms is an invertible cell. -/
theorem IsCartesianCell.isIsoCell_of_isIso {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g] (α : Cell m n f g) [IsCartesianCell α] :
    IsIsoCell α := by
  have := LooseArrow.isHomLift_srcTgt_mk (X := ⟨a, b, m⟩) (Y := ⟨c, d, n⟩) f g α
  have : IsIso (CategoryTheory.Prod.mkHom f g) :=
    (CategoryTheory.isIso_prod_iff (f := CategoryTheory.Prod.mkHom f g)).mpr ⟨‹_›, ‹_›⟩
  have : IsIso (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow.{u, v, w, x} D) ⟶ ⟨c, d, n⟩) :=
    Functor.IsStronglyCartesian.isIso_of_base_isIso (PseudoDoubleCategory.srcTgt D)
      (CategoryTheory.Prod.mkHom f g) _
  exact LooseArrow.isIsoCell_cell (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩)

/-- A cell over invertible tight frames is invertible iff it is cartesian. -/
theorem isIsoCell_iff_isCartesianCell {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g] (α : Cell m n f g) :
    IsIsoCell α ↔ IsCartesianCell α :=
  ⟨fun _ => inferInstance, fun _ => IsCartesianCell.isIsoCell_of_isIso α⟩

/-- Bundle a cartesian cell over tight isomorphisms as a `CellIso`. -/
noncomputable def IsCartesianCell.toCellIso {a b c d : D} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : Cell m n e₁.hom e₂.hom) [IsCartesianCell α] :
    CellIso m n e₁ e₂ :=
  letI : IsIsoCell α := IsCartesianCell.isIsoCell_of_isIso α
  { hom := α
    inv := (invCell α).cast (IsIso.inv_eq_of_hom_inv_id e₁.hom_inv_id)
      (IsIso.inv_eq_of_hom_inv_id e₂.hom_inv_id)
    hom_inv_id := by simp
    inv_hom_id := by simp }

@[simp]
theorem IsCartesianCell.toCellIso_hom {a b c d : D} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : Cell m n e₁.hom e₂.hom) [IsCartesianCell α] :
    (IsCartesianCell.toCellIso α).hom = α := (rfl)

/-- Bundle a cartesian globular cell as a `GlobularIso`. -/
noncomputable def IsCartesianCell.toGlobularIso {a b : D} {m n : Loose a b} (α : Globular m n)
    [IsCartesianCell α] : GlobularIso m n :=
  IsCartesianCell.toCellIso α

@[simp]
theorem IsCartesianCell.toGlobularIso_hom {a b : D} {m n : Loose a b} (α : Globular m n)
    [IsCartesianCell α] : (IsCartesianCell.toGlobularIso α).hom = α := (rfl)

/-- The tight composite of two opcartesian cells is opcartesian. -/
theorem isOpcartesianCell_vcomp_of_eq {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    {f'' : a ⟶ e} {g'' : b ⟶ e'} (α : Cell m n f g) (β : Cell n p f' g')
    [IsOpcartesianCell α] [IsOpcartesianCell β]
    (hf : f ≫ f' = f'' := by cat_disch) (hg : g ≫ g' = g'' := by cat_disch) :
    IsOpcartesianCell (vcomp α β hf hg) := by
  subst hf hg
  refine IsOpcartesianCell.of_isStronglyCocartesian (vcomp α β rfl rfl)
    (h := Functor.IsStronglyCocartesian.comp (p := PseudoDoubleCategory.srcTgt D)
      (f := CategoryTheory.Prod.mkHom f g) (g := CategoryTheory.Prod.mkHom f' g')
      (φ := (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩))
      (ψ := (⟨f', g', β⟩ : (⟨c, d, n⟩ : LooseArrow D) ⟶ ⟨e, e', p⟩)))

instance isOpcartesianCell_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    (α : Cell m n f g) (β : Cell n p f' g') [IsOpcartesianCell α] [IsOpcartesianCell β] :
    IsOpcartesianCell (vcomp α β rfl rfl) :=
  isOpcartesianCell_vcomp_of_eq α β rfl rfl

/-- If `α` and `vcomp α β` are opcartesian, then `β` is opcartesian. -/
theorem IsOpcartesianCell.of_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    {f'' : a ⟶ e} {g'' : b ⟶ e'} (α : Cell m n f g) (β : Cell n p f' g')
    [IsOpcartesianCell α] (hf : f ≫ f' = f'') (hg : g ≫ g' = g'')
    [h : IsOpcartesianCell (vcomp α β hf hg)] : IsOpcartesianCell β := by
  subst hf hg
  have : (PseudoDoubleCategory.srcTgt D).IsStronglyCocartesian
      (CategoryTheory.Prod.mkHom f g ≫ CategoryTheory.Prod.mkHom f' g')
      ((⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩) ≫
        (⟨f', g', β⟩ : (⟨c, d, n⟩ : LooseArrow D) ⟶ ⟨e, e', p⟩)) :=
    IsOpcartesianCell.isStronglyCocartesian (vcomp α β rfl rfl)
  have := LooseArrow.isHomLift_srcTgt_mk (X := ⟨c, d, n⟩) (Y := ⟨e, e', p⟩) f' g' β
  exact IsOpcartesianCell.of_isStronglyCocartesian β
    (h := Functor.IsStronglyCocartesian.of_comp (p := PseudoDoubleCategory.srcTgt D)
      (f := CategoryTheory.Prod.mkHom f g) (g := CategoryTheory.Prod.mkHom f' g')
      (φ := (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩))
      (ψ := (⟨f', g', β⟩ : (⟨c, d, n⟩ : LooseArrow D) ⟶ ⟨e, e', p⟩)))

/-- Every invertible cell is opcartesian. -/
instance isOpcartesianCell_of_isIsoCell {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g] (α : Cell m n f g) [IsIsoCell α] :
    IsOpcartesianCell α := by
  have : IsIso (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow.{u, v, w, x} D) ⟶ ⟨c, d, n⟩) :=
    LooseArrow.isIso_of_isIsoCell _
  have := LooseArrow.isHomLift_srcTgt_mk (X := ⟨a, b, m⟩) (Y := ⟨c, d, n⟩) f g α
  exact IsOpcartesianCell.of_isStronglyCocartesian α
    (h := Functor.IsStronglyCocartesian.of_isIso (PseudoDoubleCategory.srcTgt D)
      (CategoryTheory.Prod.mkHom f g)
      (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩))

/-- Precomposing a cell with an invertible cell preserves and reflects being opcartesian. -/
theorem IsOpcartesianCell.iso_vcomp_iff {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    {f'' : a ⟶ e} {g'' : b ⟶ e'} [IsIso f] [IsIso g]
    (α : Cell m n f g) [IsIsoCell α] (β : Cell n p f' g')
    (hf : f ≫ f' = f'' := by cat_disch) (hg : g ≫ g' = g'' := by cat_disch) :
    IsOpcartesianCell (vcomp α β hf hg) ↔ IsOpcartesianCell β :=
  ⟨fun h => IsOpcartesianCell.of_vcomp α β hf hg (h := h),
    fun _ => isOpcartesianCell_vcomp_of_eq α β hf hg⟩

/-- Postcomposing a cell with an invertible cell preserves and reflects being opcartesian. -/
theorem IsOpcartesianCell.vcomp_iso_iff {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    {f'' : a ⟶ e} {g'' : b ⟶ e'} [IsIso f'] [IsIso g']
    (α : Cell m n f g) (β : Cell n p f' g') [IsIsoCell β]
    (hf : f ≫ f' = f'' := by cat_disch) (hg : g ≫ g' = g'' := by cat_disch) :
    IsOpcartesianCell (vcomp α β hf hg) ↔ IsOpcartesianCell α := by
  constructor
  · intro h
    have heq : vcomp (vcomp α β hf hg) (invCell β)
        (by rw [← hf, Category.assoc, IsIso.hom_inv_id, Category.comp_id])
        (by rw [← hg, Category.assoc, IsIso.hom_inv_id, Category.comp_id]) = α := by
      rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 d)]
      simp
    rw [← heq]
    exact isOpcartesianCell_vcomp_of_eq (vcomp α β hf hg) (invCell β) _ _
  · intro _
    exact isOpcartesianCell_vcomp_of_eq α β hf hg

/-- An opcartesian cell whose tight frames are isomorphisms is an invertible cell. -/
theorem IsOpcartesianCell.isIsoCell_of_isIso {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g] (α : Cell m n f g) [IsOpcartesianCell α] :
    IsIsoCell α := by
  have := LooseArrow.isHomLift_srcTgt_mk (X := ⟨a, b, m⟩) (Y := ⟨c, d, n⟩) f g α
  have : IsIso (CategoryTheory.Prod.mkHom f g) :=
    (CategoryTheory.isIso_prod_iff (f := CategoryTheory.Prod.mkHom f g)).mpr ⟨‹_›, ‹_›⟩
  have : IsIso (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow.{u, v, w, x} D) ⟶ ⟨c, d, n⟩) :=
    Functor.IsStronglyCocartesian.isIso_of_base_isIso (PseudoDoubleCategory.srcTgt D)
      (CategoryTheory.Prod.mkHom f g) _
  exact LooseArrow.isIsoCell_cell (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩)

/-- A cell over invertible tight frames is invertible iff it is opcartesian. -/
theorem isIsoCell_iff_isOpcartesianCell {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g] (α : Cell m n f g) :
    IsIsoCell α ↔ IsOpcartesianCell α :=
  ⟨fun _ => inferInstance, fun _ => IsOpcartesianCell.isIsoCell_of_isIso α⟩

/-- Bundle an opcartesian cell over tight isomorphisms as a `CellIso`. -/
noncomputable def IsOpcartesianCell.toCellIso {a b c d : D} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : Cell m n e₁.hom e₂.hom) [IsOpcartesianCell α] :
    CellIso m n e₁ e₂ :=
  letI : IsIsoCell α := IsOpcartesianCell.isIsoCell_of_isIso α
  { hom := α
    inv := (invCell α).cast (IsIso.inv_eq_of_hom_inv_id e₁.hom_inv_id)
      (IsIso.inv_eq_of_hom_inv_id e₂.hom_inv_id)
    hom_inv_id := by simp
    inv_hom_id := by simp }

@[simp]
theorem IsOpcartesianCell.toCellIso_hom {a b c d : D} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (α : Cell m n e₁.hom e₂.hom) [IsOpcartesianCell α] :
    (IsOpcartesianCell.toCellIso α).hom = α := (rfl)

/-- Bundle an opcartesian globular cell as a `GlobularIso`. -/
noncomputable def IsOpcartesianCell.toGlobularIso {a b : D} {m n : Loose a b} (α : Globular m n)
    [IsOpcartesianCell α] : GlobularIso m n :=
  IsOpcartesianCell.toCellIso α

@[simp]
theorem IsOpcartesianCell.toGlobularIso_hom {a b : D} {m n : Loose a b} (α : Globular m n)
    [IsOpcartesianCell α] : (IsOpcartesianCell.toGlobularIso α).hom = α := (rfl)

end CompositionAndIso

/-! ### Fibered and opfibered characterizations of `srcTgt D` -/

section Fibered

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- `srcTgt D` is a fibration iff every loose arrow admits a cartesian cell along every pair of
target tight arrows. -/
theorem isFibered_srcTgt_iff_exists_isCartesianCell :
    (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsFibered ↔
      ∀ {a b c d : D} (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d),
        ∃ (m : Loose a b) (α : Cell m n f g), IsCartesianCell α := by
  rw [Functor.IsFibered.iff_exists_isStronglyCartesian]
  constructor
  · intro h a b c d f n g
    obtain ⟨⟨sx, tx, mx⟩, φ, hφ⟩ := h ⟨c, d, n⟩ (a, b) (CategoryTheory.Prod.mkHom f g)
    have : (PseudoDoubleCategory.srcTgt D).IsHomLift (CategoryTheory.Prod.mkHom f g) φ :=
      hφ.toIsHomLift
    have hdom := IsHomLift.domain_eq (PseudoDoubleCategory.srcTgt D)
      (CategoryTheory.Prod.mkHom f g) φ
    obtain ⟨hsx, htx⟩ := Prod.mk.inj hdom
    dsimp at hsx htx
    subst sx tx
    exact ⟨mx, LooseArrow.cellOfIsHomLift (f := f) (g := g) φ,
      (isStronglyCartesian_srcTgt_iff φ).mp hφ⟩
  · intro h ⟨c, d, n⟩ ⟨a, b⟩ ⟨f, g⟩
    obtain ⟨m, α, hα⟩ := h f n g
    exact ⟨⟨a, b, m⟩, ⟨f, g, α⟩, IsCartesianCell.isStronglyCartesian α⟩

/-- `(srcTgt D).op` is a fibration iff every loose arrow admits an opcartesian cell along every
pair of source tight arrows. -/
theorem isFibered_srcTgt_op_iff_exists_isOpcartesianCell :
    (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).op.IsFibered ↔
      ∀ {a b c d : D} (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d),
        ∃ (n : Loose c d) (α : Cell m n f g), IsOpcartesianCell α := by
  rw [Functor.IsFibered.op_iff_exists_isStronglyCocartesian]
  constructor
  · intro h a b c d f m g
    obtain ⟨⟨sy, ty, ny⟩, φ, hφ⟩ := h ⟨a, b, m⟩ (c, d) (CategoryTheory.Prod.mkHom f g)
    have : (PseudoDoubleCategory.srcTgt D).IsHomLift (CategoryTheory.Prod.mkHom f g) φ :=
      hφ.toIsHomLift
    have hcod := IsHomLift.codomain_eq (PseudoDoubleCategory.srcTgt D)
      (CategoryTheory.Prod.mkHom f g) φ
    obtain ⟨hsy, hty⟩ := Prod.mk.inj hcod
    dsimp at hsy hty
    subst sy ty
    exact ⟨ny, LooseArrow.cellOfIsHomLift (f := f) (g := g) φ,
      (isStronglyCocartesian_srcTgt_iff φ).mp hφ⟩
  · intro h ⟨a, b, m⟩ ⟨c, d⟩ ⟨f, g⟩
    obtain ⟨n, α, hα⟩ := h f m g
    exact ⟨⟨c, d, n⟩, ⟨f, g, α⟩, IsOpcartesianCell.isStronglyCocartesian α⟩

end Fibered

end TauCeti
