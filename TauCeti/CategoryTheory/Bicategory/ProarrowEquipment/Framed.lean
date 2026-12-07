/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor
public import TauCeti.CategoryTheory.Bicategory.ProarrowEquipment.Basic

/-!
# Framed cells from a proarrow equipment

Given a pseudofunctor `F : K ⥤ᵖ M`, a *framed cell* `F.ProarrowCell m n f g` with loose arrows
`m : F.obj a ⟶ F.obj b`, `n : F.obj c ⟶ F.obj d` and tight frames `f : a ⟶ c`, `g : b ⟶ d`
is a `2`-morphism `m ≫ F.map g ⟶ F.map f ≫ n` in `M` (Shulman [Sh, Propositions C.2 and C.3]).

This module develops the framed-cell calculus for `F`:

* Tight identity, unit cells, loose composition (`hcomp`), and tight composition (`vcomp` with
  supplied composite frames and auto-parameter frame equalities), together with interchange
  and (when `K` is strict) all pseudo double category axioms (unitality, associativity,
  functoriality, unitor and associator inverses, arbitrary-cell naturality, pentagon, and
  triangle).
* Equivalence `globularEquiv` between globular cells and `2`-morphisms in `M`, and equivalences
  `tightTwoCellEquiv` and `unitCellEquiv` with `2`-morphisms in `K` when `F` is locally full and
  faithful.
* Companions `F.map f` (without adjunction hypotheses) and conjoints `r` from any adjunction
  `F.map f ⊣ r` in `M`.
* Sliding bijections (`restrictEquiv`, `extendEquiv`, `mateEquiv`), cartesian restrictions
  `(F.map f ≫ n) ≫ r_g`, and opcartesian extensions `(r_f ≫ m) ≫ F.map g` with their universal
  factorization properties.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  20 (2008), no. 18, 650–738 ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2)),
  Propositions C.2 and C.3.
-/

public section

namespace CategoryTheory.Pseudofunctor

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {K : Type u₁} [Bicategory.{w₁, v₁} K]
variable {M : Type u₂} [Bicategory.{w₂, v₂} M]

/-- A framed cell with boundary `(m, n, f, g)` induced by a pseudofunctor `F : K ⥤ᵖ M`,
defined as a `2`-morphism `m ≫ F.map g ⟶ F.map f ≫ n` in `M`. -/
@[ext]
structure ProarrowCell (F : K ⥤ᵖ M) {a b c d : K}
    (m : F.obj a ⟶ F.obj b) (n : F.obj c ⟶ F.obj d) (f : a ⟶ c) (g : b ⟶ d) where
  /-- The underlying `2`-morphism `m ≫ F.map g ⟶ F.map f ≫ n` in `M`. -/
  hom : m ≫ F.map g ⟶ F.map f ≫ n

namespace ProarrowCell

section Operations

/-- The tight identity cell of a loose arrow `m : F.obj a ⟶ F.obj b`. -/
def cellId (F : K ⥤ᵖ M) {a b : K} (m : F.obj a ⟶ F.obj b) : F.ProarrowCell m m (𝟙 a) (𝟙 b) where
  hom := m ◁ (F.mapId b).hom ≫ (ρ_ m).hom ≫ (λ_ m).inv ≫ (F.mapId a).inv ▷ m

@[simp]
theorem cellId_hom (F : K ⥤ᵖ M) {a b : K} (m : F.obj a ⟶ F.obj b) :
    (cellId F m).hom =
      m ◁ (F.mapId b).hom ≫ (ρ_ m).hom ≫ (λ_ m).inv ≫ (F.mapId a).inv ▷ m :=
  (rfl)

/-- Tight composition of framed cells, with the composite frames supplied together with
equality proofs. -/
def vcomp {F : K ⥤ᵖ M} {a b c d e e' : K}
    {m : F.obj a ⟶ F.obj b} {n : F.obj c ⟶ F.obj d} {p : F.obj e ⟶ F.obj e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (α : F.ProarrowCell m n f g) (β : F.ProarrowCell n p f' g')
    (hf : f ≫ f' = f'' := by cat_disch) (hg : g ≫ g' = g'' := by cat_disch) :
    F.ProarrowCell m p f'' g'' where
  hom :=
    m ◁ (F.mapComp' g g' g'' hg).hom ≫ (α_ m (F.map g) (F.map g')).inv ≫
      α.hom ▷ F.map g' ≫ (α_ (F.map f) n (F.map g')).hom ≫
      F.map f ◁ β.hom ≫ (α_ (F.map f) (F.map f') p).inv ≫
      (F.mapComp' f f' f'' hf).inv ▷ p

@[simp]
theorem vcomp_hom {F : K ⥤ᵖ M} {a b c d e e' : K}
    {m : F.obj a ⟶ F.obj b} {n : F.obj c ⟶ F.obj d} {p : F.obj e ⟶ F.obj e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (α : F.ProarrowCell m n f g) (β : F.ProarrowCell n p f' g')
    (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') :
    (vcomp α β hf hg).hom =
      m ◁ (F.mapComp' g g' g'' hg).hom ≫ (α_ m (F.map g) (F.map g')).inv ≫
        α.hom ▷ F.map g' ≫ (α_ (F.map f) n (F.map g')).hom ≫
        F.map f ◁ β.hom ≫ (α_ (F.map f) (F.map f') p).inv ≫
        (F.mapComp' f f' f'' hf).inv ▷ p :=
  (rfl)

/-- The unit cell of a tight `1`-morphism `f : a ⟶ c`. -/
def unitCell (F : K ⥤ᵖ M) {a c : K} (f : a ⟶ c) :
    F.ProarrowCell (𝟙 (F.obj a)) (𝟙 (F.obj c)) f f where
  hom := (λ_ (F.map f)).hom ≫ (ρ_ (F.map f)).inv

@[simp]
theorem unitCell_hom (F : K ⥤ᵖ M) {a c : K} (f : a ⟶ c) :
    (unitCell F f).hom = (λ_ (F.map f)).hom ≫ (ρ_ (F.map f)).inv :=
  (rfl)

/-- Loose composition of framed cells. -/
def hcomp {F : K ⥤ᵖ M} {a b c a' b' c' : K}
    {m : F.obj a ⟶ F.obj b} {m' : F.obj b ⟶ F.obj c}
    {n : F.obj a' ⟶ F.obj b'} {n' : F.obj b' ⟶ F.obj c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : F.ProarrowCell m n f g) (β : F.ProarrowCell m' n' g h) :
    F.ProarrowCell (m ≫ m') (n ≫ n') f h where
  hom :=
    (α_ m m' (F.map h)).hom ≫ m ◁ β.hom ≫ (α_ m (F.map g) n').inv ≫
      α.hom ▷ n' ≫ (α_ (F.map f) n n').hom

@[simp]
theorem hcomp_hom {F : K ⥤ᵖ M} {a b c a' b' c' : K}
    {m : F.obj a ⟶ F.obj b} {m' : F.obj b ⟶ F.obj c}
    {n : F.obj a' ⟶ F.obj b'} {n' : F.obj b' ⟶ F.obj c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : F.ProarrowCell m n f g) (β : F.ProarrowCell m' n' g h) :
    (hcomp α β).hom =
      (α_ m m' (F.map h)).hom ≫ m ◁ β.hom ≫ (α_ m (F.map g) n').inv ≫
        α.hom ▷ n' ≫ (α_ (F.map f) n n').hom :=
  (rfl)

end Operations

section Helpers

private theorem cancel_mapId_whiskerLeft (F : K ⥤ᵖ M) (a : K) {d : K}
    {x y : F.obj a ⟶ F.obj d} (θ : x ⟶ y) :
    (F.mapId a).inv ▷ x ≫ F.map (𝟙 a) ◁ θ ≫ (F.mapId a).hom ▷ y =
      (λ_ x).hom ≫ θ ≫ (λ_ y).inv := by
  rw [← whisker_exchange_assoc, ← comp_whiskerRight, Iso.inv_hom_id]
  bicategory

private theorem cancel_mapId_whiskerRight (F : K ⥤ᵖ M) {a b c d : K}
    {x : F.obj a ⟶ F.obj b} {y : F.obj b ⟶ F.obj d}
    {x' : F.obj a ⟶ F.obj c} {y' : F.obj c ⟶ F.obj d} (θ : x ≫ y ⟶ x' ≫ y') :
    x ◁ (y ◁ (F.mapId d).inv) ≫ (α_ x y (F.map (𝟙 d))).inv ≫ θ ▷ F.map (𝟙 d) ≫
      (α_ x' y' (F.map (𝟙 d))).hom ≫ x' ◁ (y' ◁ (F.mapId d).hom) =
      (α_ x y (𝟙 (F.obj d))).inv ≫ (ρ_ (x ≫ y)).hom ≫ θ ≫ (ρ_ (x' ≫ y')).inv ≫
        (α_ x' y' (𝟙 (F.obj d))).hom := by
  calc
    _ = 𝟙 _ ⊗≫ ((x ≫ y) ◁ (F.mapId d).inv ≫ θ ▷ F.map (𝟙 d)) ⊗≫
          (x' ≫ y') ◁ (F.mapId d).hom ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ θ ▷ 𝟙 (F.obj d) ⊗≫
          ((x' ≫ y') ◁ (F.mapId d).inv ≫ (x' ≫ y') ◁ (F.mapId d).hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [← whiskerLeft_comp, Iso.inv_hom_id]; bicategory

end Helpers

section Laws

variable {F : K ⥤ᵖ M}

@[simp]
theorem id_vcomp [Bicategory.Strict K] {a b c d : K}
    {m : F.obj a ⟶ F.obj b} {n : F.obj c ⟶ F.obj d} {f : a ⟶ c} {g : b ⟶ d}
    (α : F.ProarrowCell m n f g) :
    vcomp (cellId F m) α (Category.id_comp f) (Category.id_comp g) = α := by
  ext
  simp only [vcomp_hom, cellId_hom, mapComp'_id_comp_hom, mapComp'_id_comp_inv]
  have hc := cancel_mapId_whiskerLeft F a α.hom
  calc
    _ = m ◁ (λ_ (F.map g)).inv ≫ m ◁ ((F.mapId b).inv ≫ (F.mapId b).hom) ▷ F.map g ≫
          (α_ m (𝟙 (F.obj b)) (F.map g)).inv ≫ ((ρ_ m).hom ≫ (λ_ m).inv) ▷ F.map g ≫
          (α_ (𝟙 (F.obj a)) m (F.map g)).hom ≫
          ((F.mapId a).inv ▷ (m ≫ F.map g) ≫ F.map (𝟙 a) ◁ α.hom ≫
            (F.mapId a).hom ▷ (F.map f ≫ n)) ≫
          (α_ (𝟙 (F.obj a)) (F.map f) n).inv ≫ (λ_ (F.map f)).hom ▷ n := by
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id, hc]
      simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp]
      bicategory

@[simp]
theorem vcomp_id [Bicategory.Strict K] {a b c d : K}
    {m : F.obj a ⟶ F.obj b} {n : F.obj c ⟶ F.obj d} {f : a ⟶ c} {g : b ⟶ d}
    (α : F.ProarrowCell m n f g) :
    vcomp α (cellId F n) (Category.comp_id f) (Category.comp_id g) = α := by
  ext
  simp only [vcomp_hom, cellId_hom, mapComp'_comp_id_hom, mapComp'_comp_id_inv]
  have hc := cancel_mapId_whiskerRight F α.hom
  calc
    _ = 𝟙 _ ⊗≫ (m ◁ (F.map g ◁ (F.mapId d).inv) ≫ (α_ m (F.map g) (F.map (𝟙 d))).inv ≫
            α.hom ▷ F.map (𝟙 d) ≫ (α_ (F.map f) n (F.map (𝟙 d))).hom ≫
            F.map f ◁ (n ◁ (F.mapId d).hom)) ⊗≫
          F.map f ◁ ((F.mapId c).inv ≫ (F.mapId c).hom) ▷ n ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [hc, Iso.inv_hom_id]; bicategory

theorem vcomp_assoc [Bicategory.Strict K] {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : K}
    {m₀ : F.obj a₀ ⟶ F.obj b₀} {m₁ : F.obj a₁ ⟶ F.obj b₁}
    {m₂ : F.obj a₂ ⟶ F.obj b₂} {m₃ : F.obj a₃ ⟶ F.obj b₃}
    {f₁ : a₀ ⟶ a₁} {g₁ : b₀ ⟶ b₁} {f₂ : a₁ ⟶ a₂} {g₂ : b₁ ⟶ b₂} {f₃ : a₂ ⟶ a₃} {g₃ : b₂ ⟶ b₃}
    {f₁₂ : a₀ ⟶ a₂} {g₁₂ : b₀ ⟶ b₂} {f₂₃ : a₁ ⟶ a₃} {g₂₃ : b₁ ⟶ b₃}
    {f₁₂₃ : a₀ ⟶ a₃} {g₁₂₃ : b₀ ⟶ b₃}
    (α : F.ProarrowCell m₀ m₁ f₁ g₁) (β : F.ProarrowCell m₁ m₂ f₂ g₂)
    (γ : F.ProarrowCell m₂ m₃ f₃ g₃)
    (hf₁₂ : f₁ ≫ f₂ = f₁₂) (hg₁₂ : g₁ ≫ g₂ = g₁₂)
    (hf₂₃ : f₂ ≫ f₃ = f₂₃) (hg₂₃ : g₂ ≫ g₃ = g₂₃)
    (hf : f₁₂ ≫ f₃ = f₁₂₃) (hg : g₁₂ ≫ g₃ = g₁₂₃)
    (hf' : f₁ ≫ f₂₃ = f₁₂₃) (hg' : g₁ ≫ g₂₃ = g₁₂₃) :
    vcomp (vcomp α β hf₁₂ hg₁₂) γ hf hg = vcomp α (vcomp β γ hf₂₃ hg₂₃) hf' hg' := by
  ext
  simp only [vcomp_hom]
  have hL_g :=
    F.mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight g₁ g₂ g₃ g₁₂ g₂₃ g₁₂₃ hg₁₂ hg₂₃ hg
  have hL_f :=
    F.mapComp'_inv_whiskerRight_mapComp'₀₂₃_inv f₁ f₂ f₃ f₁₂ f₂₃ f₁₂₃ hf₁₂ hf₂₃ hf
  have hswap_g :
      (m₀ ≫ F.map g₁) ◁ (F.mapComp' g₂ g₃ g₂₃ hg₂₃).hom ≫ α.hom ▷ (F.map g₂ ≫ F.map g₃) =
        α.hom ▷ F.map g₂₃ ≫ (F.map f₁ ≫ m₁) ◁ (F.mapComp' g₂ g₃ g₂₃ hg₂₃).hom :=
    whisker_exchange α.hom (F.mapComp' g₂ g₃ g₂₃ hg₂₃).hom
  have hswap_f :
      (F.mapComp' f₁ f₂ f₁₂ hf₁₂).inv ▷ (m₂ ≫ F.map g₃) ≫ F.map f₁₂ ◁ γ.hom =
        (F.map f₁ ≫ F.map f₂) ◁ γ.hom ≫ (F.mapComp' f₁ f₂ f₁₂ hf₁₂).inv ▷ (F.map f₃ ≫ m₃) :=
    (whisker_exchange (F.mapComp' f₁ f₂ f₁₂ hf₁₂).inv γ.hom).symm
  calc
    _ = 𝟙 _ ⊗≫ m₀ ◁ ((F.mapComp' g₁₂ g₃ g₁₂₃ hg).hom ≫
          (F.mapComp' g₁ g₂ g₁₂ hg₁₂).hom ▷ F.map g₃) ⊗≫
          α.hom ▷ (F.map g₂ ≫ F.map g₃) ⊗≫ F.map f₁ ◁ (β.hom ▷ F.map g₃) ⊗≫
          ((F.mapComp' f₁ f₂ f₁₂ hf₁₂).inv ▷ (m₂ ≫ F.map g₃) ≫ F.map f₁₂ ◁ γ.hom) ⊗≫
          (F.mapComp' f₁₂ f₃ f₁₂₃ hf).inv ▷ m₃ ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ m₀ ◁ (F.mapComp' g₁ g₂₃ g₁₂₃ hg').hom ⊗≫
          ((m₀ ≫ F.map g₁) ◁ (F.mapComp' g₂ g₃ g₂₃ hg₂₃).hom ≫
            α.hom ▷ (F.map g₂ ≫ F.map g₃)) ⊗≫
          F.map f₁ ◁ (β.hom ▷ F.map g₃) ⊗≫ F.map f₁ ◁ (F.map f₂ ◁ γ.hom) ⊗≫
          ((F.mapComp' f₁ f₂ f₁₂ hf₁₂).inv ▷ F.map f₃ ≫
            (F.mapComp' f₁₂ f₃ f₁₂₃ hf).inv) ▷ m₃ ⊗≫ 𝟙 _ := by
      rw [hL_g, hswap_f]; bicategory
    _ = _ := by
      rw [hswap_g, hL_f]; bicategory

@[simp]
theorem unitCell_id {a : K} : unitCell F (𝟙 a) = cellId F (𝟙 (F.obj a)) := by
  ext; simp

@[simp]
theorem unitCell_comp {a b c : K} (f : a ⟶ b) (g : b ⟶ c) (fg : a ⟶ c)
    (h : f ≫ g = fg) :
    vcomp (unitCell F f) (unitCell F g) h h = unitCell F fg := by
  ext
  simp only [vcomp_hom, unitCell_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  calc
    _ = (λ_ (F.map fg)).hom ≫ (F.mapComp' f g fg h).hom ≫ (F.mapComp' f g fg h).inv ≫
          (ρ_ (F.map fg)).inv := by
      bicategory
    _ = _ := by rw [Iso.hom_inv_id_assoc]

@[simp]
theorem hcomp_cellId {a b c : K} (m : F.obj a ⟶ F.obj b) (m' : F.obj b ⟶ F.obj c) :
    hcomp (cellId F m) (cellId F m') = cellId F (m ≫ m') := by
  ext; simp

theorem interchange {a b c a' b' c' a'' b'' c'' : K}
    {m : F.obj a ⟶ F.obj b} {m' : F.obj b ⟶ F.obj c}
    {n : F.obj a' ⟶ F.obj b'} {n' : F.obj b' ⟶ F.obj c'}
    {p : F.obj a'' ⟶ F.obj b''} {p' : F.obj b'' ⟶ F.obj c''}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    {f' : a' ⟶ a''} {g' : b' ⟶ b''} {h' : c' ⟶ c''}
    {f'' : a ⟶ a''} {g'' : b ⟶ b''} {h'' : c ⟶ c''}
    (α : F.ProarrowCell m n f g) (α' : F.ProarrowCell n p f' g')
    (β : F.ProarrowCell m' n' g h) (β' : F.ProarrowCell n' p' g' h')
    (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') (hh : h ≫ h' = h'') :
    hcomp (vcomp α α' hf hg) (vcomp β β' hg hh) =
      vcomp (hcomp α β) (hcomp α' β') hf hh := by
  ext
  simp only [hcomp_hom, vcomp_hom]
  calc
    _ = 𝟙 _ ⊗≫ (m ≫ m') ◁ (F.mapComp' h h' h'' hh).hom ⊗≫ m ◁ (β.hom ▷ F.map h') ⊗≫
          m ◁ (F.map g ◁ β'.hom) ⊗≫
          m ◁ ((F.mapComp' g g' g'' hg).inv ≫ (F.mapComp' g g' g'' hg).hom) ▷ p' ⊗≫
          α.hom ▷ (F.map g' ≫ p') ⊗≫ F.map f ◁ (α'.hom ▷ p') ⊗≫
          (F.mapComp' f f' f'' hf).inv ▷ (p ≫ p') ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (m ≫ m') ◁ (F.mapComp' h h' h'' hh).hom ⊗≫ m ◁ (β.hom ▷ F.map h') ⊗≫
          ((m ≫ F.map g) ◁ β'.hom ≫ α.hom ▷ (F.map g' ≫ p')) ⊗≫
          F.map f ◁ (α'.hom ▷ p') ⊗≫
          (F.mapComp' f f' f'' hf).inv ▷ (p ≫ p') ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by
      rw [whisker_exchange α.hom β'.hom]; bicategory

end Laws

section Globular

variable (F : K ⥤ᵖ M)

/-- Embed a `2`-morphism `m ⟶ n` in `M` as a globular framed cell. -/
def ofHom₂ {a b : K} {m n : F.obj a ⟶ F.obj b} (φ : m ⟶ n) :
    F.ProarrowCell m n (𝟙 a) (𝟙 b) where
  hom := m ◁ (F.mapId b).hom ≫ (ρ_ m).hom ≫ φ ≫ (λ_ n).inv ≫ (F.mapId a).inv ▷ n

@[simp]
theorem ofHom₂_hom {a b : K} {m n : F.obj a ⟶ F.obj b} (φ : m ⟶ n) :
    (ofHom₂ F φ).hom =
      m ◁ (F.mapId b).hom ≫ (ρ_ m).hom ≫ φ ≫ (λ_ n).inv ≫ (F.mapId a).inv ▷ n :=
  (rfl)

/-- Extract the underlying `2`-morphism `m ⟶ n` from a globular framed cell. -/
def toHom₂ {a b : K} {m n : F.obj a ⟶ F.obj b}
    (α : F.ProarrowCell m n (𝟙 a) (𝟙 b)) : m ⟶ n :=
  (ρ_ m).inv ≫ m ◁ (F.mapId b).inv ≫ α.hom ≫ (F.mapId a).hom ▷ n ≫ (λ_ n).hom

@[simp]
theorem toHom₂_ofHom₂ {a b : K} {m n : F.obj a ⟶ F.obj b} (φ : m ⟶ n) :
    toHom₂ F (ofHom₂ F φ) = φ := by
  simp [toHom₂]

@[simp]
theorem ofHom₂_toHom₂ {a b : K} {m n : F.obj a ⟶ F.obj b}
    (α : F.ProarrowCell m n (𝟙 a) (𝟙 b)) :
    ofHom₂ F (toHom₂ F α) = α := by
  ext; simp [toHom₂]

/-- Globular framed cells between `m` and `n` are equivalent to `2`-morphisms `m ⟶ n` in `M`. -/
def globularEquiv {a b : K} (m n : F.obj a ⟶ F.obj b) :
    F.ProarrowCell m n (𝟙 a) (𝟙 b) ≃ (m ⟶ n) where
  toFun := toHom₂ F
  invFun := ofHom₂ F
  left_inv := ofHom₂_toHom₂ F
  right_inv := toHom₂_ofHom₂ F

@[simp]
theorem globularEquiv_apply {a b : K} {m n : F.obj a ⟶ F.obj b}
    (α : F.ProarrowCell m n (𝟙 a) (𝟙 b)) :
    globularEquiv F m n α = toHom₂ F α :=
  (rfl)

@[simp]
theorem globularEquiv_symm_apply {a b : K} {m n : F.obj a ⟶ F.obj b} (φ : m ⟶ n) :
    (globularEquiv F m n).symm φ = ofHom₂ F φ :=
  (rfl)

@[simp]
theorem ofHom₂_id {a b : K} (m : F.obj a ⟶ F.obj b) :
    ofHom₂ F (𝟙 m) = cellId F m := by
  ext; simp

@[simp]
theorem ofHom₂_comp [Bicategory.Strict K] {a b : K} {m n p : F.obj a ⟶ F.obj b}
    (φ : m ⟶ n) (ψ : n ⟶ p) :
    vcomp (ofHom₂ F φ) (ofHom₂ F ψ) (Category.id_comp _) (Category.id_comp _) =
      ofHom₂ F (φ ≫ ψ) := by
  ext
  simp only [vcomp_hom, ofHom₂_hom, mapComp'_id_comp_hom, mapComp'_id_comp_inv]
  have hc := cancel_mapId_whiskerLeft F a (ofHom₂ F ψ).hom
  calc
    _ = 𝟙 _ ⊗≫ m ◁ ((F.mapId b).inv ≫ (F.mapId b).hom) ▷ F.map (𝟙 b) ⊗≫
          φ ▷ F.map (𝟙 b) ⊗≫
          ((F.mapId a).inv ▷ (n ≫ F.map (𝟙 b)) ≫ F.map (𝟙 a) ◁ (ofHom₂ F ψ).hom ≫
            (F.mapId a).hom ▷ (F.map (𝟙 a) ≫ p)) ⊗≫ 𝟙 _ := by
      simp only [ofHom₂_hom]; bicategory
    _ = 𝟙 _ ⊗≫ (φ ▷ F.map (𝟙 b) ≫ n ◁ (F.mapId b).hom) ⊗≫ ψ ⊗≫
          (F.mapId a).inv ▷ p ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, hc]; simp only [ofHom₂_hom]; bicategory
    _ = _ := by
      rw [← whisker_exchange φ (F.mapId b).hom]; bicategory

@[simp]
theorem hcomp_ofHom₂ {a b c : K} {m n : F.obj a ⟶ F.obj b} {m' n' : F.obj b ⟶ F.obj c}
    (φ : m ⟶ n) (ψ : m' ⟶ n') :
    hcomp (ofHom₂ F φ) (ofHom₂ F ψ) = ofHom₂ F (φ ▷ m' ≫ n ◁ ψ) := by
  ext
  simp only [hcomp_hom, ofHom₂_hom]
  calc
    _ = 𝟙 _ ⊗≫ (m ≫ m') ◁ (F.mapId c).hom ⊗≫ (ρ_ (m ≫ m')).hom ⊗≫
          m ◁ ψ ⊗≫ (m ◁ ((F.mapId b).inv ≫ (F.mapId b).hom)) ▷ n' ⊗≫
          φ ▷ n' ⊗≫ (λ_ (n ≫ n')).inv ⊗≫ (F.mapId a).inv ▷ (n ≫ n') ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (m ≫ m') ◁ (F.mapId c).hom ⊗≫ (ρ_ (m ≫ m')).hom ⊗≫
          (m ◁ ψ ≫ φ ▷ n') ⊗≫ (λ_ (n ≫ n')).inv ⊗≫ (F.mapId a).inv ▷ (n ≫ n') ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by
      rw [whisker_exchange φ ψ]; bicategory

end Globular

section Coherence

variable (F : K ⥤ᵖ M)

/-- The left unitor as a globular framed cell. -/
def leftUnitorCell {a b : K} (m : F.obj a ⟶ F.obj b) :
    F.ProarrowCell (𝟙 (F.obj a) ≫ m) m (𝟙 a) (𝟙 b) :=
  ofHom₂ F (λ_ m).hom

/-- The inverse left unitor as a globular framed cell. -/
def leftUnitorInvCell {a b : K} (m : F.obj a ⟶ F.obj b) :
    F.ProarrowCell m (𝟙 (F.obj a) ≫ m) (𝟙 a) (𝟙 b) :=
  ofHom₂ F (λ_ m).inv

/-- The right unitor as a globular framed cell. -/
def rightUnitorCell {a b : K} (m : F.obj a ⟶ F.obj b) :
    F.ProarrowCell (m ≫ 𝟙 (F.obj b)) m (𝟙 a) (𝟙 b) :=
  ofHom₂ F (ρ_ m).hom

/-- The inverse right unitor as a globular framed cell. -/
def rightUnitorInvCell {a b : K} (m : F.obj a ⟶ F.obj b) :
    F.ProarrowCell m (m ≫ 𝟙 (F.obj b)) (𝟙 a) (𝟙 b) :=
  ofHom₂ F (ρ_ m).inv

/-- The associator as a globular framed cell. -/
def associatorCell {a b c d : K}
    (m : F.obj a ⟶ F.obj b) (n : F.obj b ⟶ F.obj c) (p : F.obj c ⟶ F.obj d) :
    F.ProarrowCell ((m ≫ n) ≫ p) (m ≫ n ≫ p) (𝟙 a) (𝟙 d) :=
  ofHom₂ F (α_ m n p).hom

/-- The inverse associator as a globular framed cell. -/
def associatorInvCell {a b c d : K}
    (m : F.obj a ⟶ F.obj b) (n : F.obj b ⟶ F.obj c) (p : F.obj c ⟶ F.obj d) :
    F.ProarrowCell (m ≫ n ≫ p) ((m ≫ n) ≫ p) (𝟙 a) (𝟙 d) :=
  ofHom₂ F (α_ m n p).inv

@[simp]
theorem leftUnitorCell_eq {a b : K} (m : F.obj a ⟶ F.obj b) :
    leftUnitorCell F m = ofHom₂ F (λ_ m).hom := (rfl)

@[simp]
theorem leftUnitorInvCell_eq {a b : K} (m : F.obj a ⟶ F.obj b) :
    leftUnitorInvCell F m = ofHom₂ F (λ_ m).inv := (rfl)

@[simp]
theorem rightUnitorCell_eq {a b : K} (m : F.obj a ⟶ F.obj b) :
    rightUnitorCell F m = ofHom₂ F (ρ_ m).hom := (rfl)

@[simp]
theorem rightUnitorInvCell_eq {a b : K} (m : F.obj a ⟶ F.obj b) :
    rightUnitorInvCell F m = ofHom₂ F (ρ_ m).inv := (rfl)

@[simp]
theorem associatorCell_eq {a b c d : K}
    (m : F.obj a ⟶ F.obj b) (n : F.obj b ⟶ F.obj c) (p : F.obj c ⟶ F.obj d) :
    associatorCell F m n p = ofHom₂ F (α_ m n p).hom := (rfl)

@[simp]
theorem associatorInvCell_eq {a b c d : K}
    (m : F.obj a ⟶ F.obj b) (n : F.obj b ⟶ F.obj c) (p : F.obj c ⟶ F.obj d) :
    associatorInvCell F m n p = ofHom₂ F (α_ m n p).inv := (rfl)

section StrictLaws

variable [Bicategory.Strict K]

theorem leftUnitorCell_vcomp_inv {a b : K} (m : F.obj a ⟶ F.obj b) :
    vcomp (leftUnitorCell F m) (leftUnitorInvCell F m)
      (Category.id_comp _) (Category.id_comp _) = cellId F (𝟙 (F.obj a) ≫ m) := by
  simp

theorem leftUnitorInvCell_vcomp {a b : K} (m : F.obj a ⟶ F.obj b) :
    vcomp (leftUnitorInvCell F m) (leftUnitorCell F m)
      (Category.id_comp _) (Category.id_comp _) = cellId F m := by
  simp

theorem rightUnitorCell_vcomp_inv {a b : K} (m : F.obj a ⟶ F.obj b) :
    vcomp (rightUnitorCell F m) (rightUnitorInvCell F m)
      (Category.id_comp _) (Category.id_comp _) = cellId F (m ≫ 𝟙 (F.obj b)) := by
  simp

theorem rightUnitorInvCell_vcomp {a b : K} (m : F.obj a ⟶ F.obj b) :
    vcomp (rightUnitorInvCell F m) (rightUnitorCell F m)
      (Category.id_comp _) (Category.id_comp _) = cellId F m := by
  simp

theorem associatorCell_vcomp_inv {a b c d : K}
    (m : F.obj a ⟶ F.obj b) (n : F.obj b ⟶ F.obj c) (p : F.obj c ⟶ F.obj d) :
    vcomp (associatorCell F m n p) (associatorInvCell F m n p)
      (Category.id_comp _) (Category.id_comp _) = cellId F ((m ≫ n) ≫ p) := by
  simp

theorem associatorInvCell_vcomp {a b c d : K}
    (m : F.obj a ⟶ F.obj b) (n : F.obj b ⟶ F.obj c) (p : F.obj c ⟶ F.obj d) :
    vcomp (associatorInvCell F m n p) (associatorCell F m n p)
      (Category.id_comp _) (Category.id_comp _) = cellId F (m ≫ n ≫ p) := by
  simp

theorem leftUnitor_naturality {a b c d : K}
    {m : F.obj a ⟶ F.obj b} {n : F.obj c ⟶ F.obj d} {f : a ⟶ c} {g : b ⟶ d}
    (α : F.ProarrowCell m n f g) :
    vcomp (hcomp (unitCell F f) α) (leftUnitorCell F n)
        (Category.comp_id f) (Category.comp_id g) =
      vcomp (leftUnitorCell F m) α (Category.id_comp f) (Category.id_comp g) := by
  ext
  simp only [vcomp_hom, leftUnitorCell_eq, ofHom₂_hom,
    mapComp'_comp_id_hom, mapComp'_comp_id_inv, mapComp'_id_comp_hom, mapComp'_id_comp_inv]
  have hcL := cancel_mapId_whiskerRight F (hcomp (unitCell F f) α).hom
  have hcR := cancel_mapId_whiskerLeft F a α.hom
  calc
    _ = 𝟙 _ ⊗≫
          ((𝟙 (F.obj a) ≫ m) ◁ (F.map g ◁ (F.mapId d).inv) ≫
            (α_ (𝟙 (F.obj a) ≫ m) (F.map g) (F.map (𝟙 d))).inv ≫
            (hcomp (unitCell F f) α).hom ▷ F.map (𝟙 d) ≫
            (α_ (F.map f) (𝟙 (F.obj c) ≫ n) (F.map (𝟙 d))).hom ≫
            F.map f ◁ ((𝟙 (F.obj c) ≫ n) ◁ (F.mapId d).hom)) ⊗≫
          (F.map f ◁ ((F.mapId c).inv ≫ (F.mapId c).hom)) ▷ n ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ 𝟙 (F.obj a) ◁ α.hom ⊗≫ 𝟙 _ := by
      rw [hcL, Iso.inv_hom_id]
      simp only [hcomp_hom, unitCell_hom]
      bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (F.obj a) ≫ m) ◁ ((F.mapId b).inv ≫ (F.mapId b).hom) ▷ F.map g ⊗≫
          ((F.mapId a).inv ▷ (m ≫ F.map g) ≫ F.map (𝟙 a) ◁ α.hom ≫
            (F.mapId a).hom ▷ (F.map f ≫ n)) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, hcR]; bicategory
    _ = _ := by bicategory

theorem rightUnitor_naturality {a b c d : K}
    {m : F.obj a ⟶ F.obj b} {n : F.obj c ⟶ F.obj d} {f : a ⟶ c} {g : b ⟶ d}
    (α : F.ProarrowCell m n f g) :
    vcomp (hcomp α (unitCell F g)) (rightUnitorCell F n)
        (Category.comp_id f) (Category.comp_id g) =
      vcomp (rightUnitorCell F m) α (Category.id_comp f) (Category.id_comp g) := by
  ext
  simp only [vcomp_hom, rightUnitorCell_eq, ofHom₂_hom,
    mapComp'_comp_id_hom, mapComp'_comp_id_inv, mapComp'_id_comp_hom, mapComp'_id_comp_inv]
  have hcL := cancel_mapId_whiskerRight F (hcomp α (unitCell F g)).hom
  have hcR := cancel_mapId_whiskerLeft F a α.hom
  calc
    _ = 𝟙 _ ⊗≫
          ((m ≫ 𝟙 (F.obj b)) ◁ (F.map g ◁ (F.mapId d).inv) ≫
            (α_ (m ≫ 𝟙 (F.obj b)) (F.map g) (F.map (𝟙 d))).inv ≫
            (hcomp α (unitCell F g)).hom ▷ F.map (𝟙 d) ≫
            (α_ (F.map f) (n ≫ 𝟙 (F.obj d)) (F.map (𝟙 d))).hom ≫
            F.map f ◁ ((n ≫ 𝟙 (F.obj d)) ◁ (F.mapId d).hom)) ⊗≫
          (F.map f ◁ ((F.mapId c).inv ≫ (F.mapId c).hom)) ▷ n ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ α.hom ▷ 𝟙 (F.obj d) ⊗≫ 𝟙 _ := by
      rw [hcL, Iso.inv_hom_id]
      simp only [hcomp_hom, unitCell_hom]
      bicategory
    _ = 𝟙 _ ⊗≫ (m ≫ 𝟙 (F.obj b)) ◁ ((F.mapId b).inv ≫ (F.mapId b).hom) ▷ F.map g ⊗≫
          ((F.mapId a).inv ▷ (m ≫ F.map g) ≫ F.map (𝟙 a) ◁ α.hom ≫
            (F.mapId a).hom ▷ (F.map f ≫ n)) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, hcR]; bicategory
    _ = _ := by bicategory

theorem associator_naturality {a b c d a' b' c' d' : K}
    {m : F.obj a ⟶ F.obj b} {m' : F.obj b ⟶ F.obj c} {m'' : F.obj c ⟶ F.obj d}
    {n : F.obj a' ⟶ F.obj b'} {n' : F.obj b' ⟶ F.obj c'} {n'' : F.obj c' ⟶ F.obj d'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} {k : d ⟶ d'}
    (α : F.ProarrowCell m n f g) (β : F.ProarrowCell m' n' g h)
    (γ : F.ProarrowCell m'' n'' h k) :
    vcomp (hcomp (hcomp α β) γ) (associatorCell F n n' n'')
        (Category.comp_id f) (Category.comp_id k) =
      vcomp (associatorCell F m m' m'') (hcomp α (hcomp β γ))
        (Category.id_comp f) (Category.id_comp k) := by
  ext
  simp only [vcomp_hom, associatorCell_eq, ofHom₂_hom,
    mapComp'_comp_id_hom, mapComp'_comp_id_inv, mapComp'_id_comp_hom, mapComp'_id_comp_inv]
  have hcL := cancel_mapId_whiskerRight F (hcomp (hcomp α β) γ).hom
  have hcR := cancel_mapId_whiskerLeft F a (hcomp α (hcomp β γ)).hom
  have hex : (hcomp (hcomp α β) γ).hom ≫ F.map f ◁ (α_ n n' n'').hom =
      (α_ m m' m'').hom ▷ F.map k ≫ (hcomp α (hcomp β γ)).hom := by
    simp only [hcomp_hom]
    calc
      _ = 𝟙 _ ⊗≫ (m ≫ m') ◁ γ.hom ⊗≫ (m ◁ β.hom) ▷ n'' ⊗≫
            (α.hom ▷ n') ▷ n'' ⊗≫ 𝟙 _ := by
        bicategory
      _ = _ := by bicategory
  calc
    _ = 𝟙 _ ⊗≫
          (((m ≫ m') ≫ m'') ◁ (F.map k ◁ (F.mapId d').inv) ≫
            (α_ ((m ≫ m') ≫ m'') (F.map k) (F.map (𝟙 d'))).inv ≫
            (hcomp (hcomp α β) γ).hom ▷ F.map (𝟙 d') ≫
            (α_ (F.map f) ((n ≫ n') ≫ n'') (F.map (𝟙 d'))).hom ≫
            F.map f ◁ (((n ≫ n') ≫ n'') ◁ (F.mapId d').hom)) ⊗≫
          F.map f ◁ (α_ n n' n'').hom ⊗≫
          (F.map f ◁ ((F.mapId a').inv ≫ (F.mapId a').hom)) ▷ (n ≫ n' ≫ n'') ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ ((hcomp (hcomp α β) γ).hom ≫ F.map f ◁ (α_ n n' n'').hom) ⊗≫ 𝟙 _ := by
      rw [hcL, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (α_ m m' m'').hom ▷ F.map k ⊗≫ (hcomp α (hcomp β γ)).hom ⊗≫ 𝟙 _ := by
      rw [hex]; bicategory
    _ = 𝟙 _ ⊗≫ ((m ≫ m') ≫ m'') ◁ ((F.mapId d).inv ≫ (F.mapId d).hom) ▷ F.map k ⊗≫
          (α_ m m' m'').hom ▷ F.map k ⊗≫
          ((F.mapId a).inv ▷ ((m ≫ m' ≫ m'') ≫ F.map k) ≫
            F.map (𝟙 a) ◁ (hcomp α (hcomp β γ)).hom ≫
            (F.mapId a).hom ▷ (F.map f ≫ (n ≫ n' ≫ n''))) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, hcR]; bicategory
    _ = _ := by bicategory

theorem pentagon {a b c d e : K}
    (m : F.obj a ⟶ F.obj b) (n : F.obj b ⟶ F.obj c)
    (p : F.obj c ⟶ F.obj d) (q : F.obj d ⟶ F.obj e) :
    vcomp
        (vcomp (hcomp (associatorCell F m n p) (cellId F q))
          (associatorCell F m (n ≫ p) q) (Category.id_comp _) (Category.id_comp _))
        (hcomp (cellId F m) (associatorCell F n p q))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (associatorCell F (m ≫ n) p q) (associatorCell F m n (p ≫ q))
        (Category.id_comp _) (Category.id_comp _) := by
  simp only [associatorCell_eq, ← ofHom₂_id, hcomp_ofHom₂, ofHom₂_comp]
  congr 1
  bicategory

theorem triangle {a b c : K} (m : F.obj a ⟶ F.obj b) (n : F.obj b ⟶ F.obj c) :
    vcomp (associatorCell F m (𝟙 (F.obj b)) n) (hcomp (cellId F m) (leftUnitorCell F n))
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (rightUnitorCell F m) (cellId F n) := by
  simp only [associatorCell_eq, leftUnitorCell_eq, rightUnitorCell_eq, ← ofHom₂_id,
    hcomp_ofHom₂, ofHom₂_comp]
  congr 1
  bicategory

end StrictLaws

end Coherence

section TightTwoCell

variable (F : K ⥤ᵖ M)

/-- When `F` is locally full and faithful, globular framed cells `F.map f ⇒ F.map g` correspond
bijectively to `2`-morphisms `f ⟶ g` in `K`. -/
noncomputable def tightTwoCellEquiv {a b : K}
    [(F.mapFunctor a b).Full] [(F.mapFunctor a b).Faithful] (f g : a ⟶ b) :
    F.ProarrowCell (F.map f) (F.map g) (𝟙 a) (𝟙 b) ≃ (f ⟶ g) :=
  (globularEquiv F (F.map f) (F.map g)).trans
    (Functor.FullyFaithful.ofFullyFaithful (F.mapFunctor a b)).homEquiv.symm

@[simp]
theorem tightTwoCellEquiv_symm_apply {a b : K}
    [(F.mapFunctor a b).Full] [(F.mapFunctor a b).Faithful] {f g : a ⟶ b} (η : f ⟶ g) :
    (tightTwoCellEquiv F f g).symm η = ofHom₂ F (F.map₂ η) :=
  (rfl)

@[simp]
theorem tightTwoCellEquiv_cellId {a b : K}
    [(F.mapFunctor a b).Full] [(F.mapFunctor a b).Faithful] (f : a ⟶ b) :
    tightTwoCellEquiv F f f (cellId F (F.map f)) = 𝟙 f := by
  apply (tightTwoCellEquiv F f f).symm.injective
  simp

@[simp]
theorem tightTwoCellEquiv_vcomp [Bicategory.Strict K] {a b : K}
    [(F.mapFunctor a b).Full] [(F.mapFunctor a b).Faithful] {f g h : a ⟶ b}
    (α : F.ProarrowCell (F.map f) (F.map g) (𝟙 a) (𝟙 b))
    (β : F.ProarrowCell (F.map g) (F.map h) (𝟙 a) (𝟙 b)) :
    tightTwoCellEquiv F f h (vcomp α β (Category.id_comp _) (Category.id_comp _)) =
      tightTwoCellEquiv F f g α ≫ tightTwoCellEquiv F g h β := by
  have hα := (tightTwoCellEquiv F f g).symm_apply_apply α
  have hβ := (tightTwoCellEquiv F g h).symm_apply_apply β
  simp only [tightTwoCellEquiv_symm_apply] at hα hβ
  conv_lhs => rw [← hα, ← hβ, ofHom₂_comp, ← F.map₂_comp, ← tightTwoCellEquiv_symm_apply]
  exact (tightTwoCellEquiv F f h).apply_symm_apply _

/-- When `F` is locally full and faithful, framed cells `𝟙 (F.obj a) ⇒ 𝟙 (F.obj b)` with
frames `(f, g)` correspond bijectively to `2`-morphisms `g ⟶ f` in `K`. -/
noncomputable def unitCellEquiv {a b : K}
    [(F.mapFunctor a b).Full] [(F.mapFunctor a b).Faithful] (f g : a ⟶ b) :
    F.ProarrowCell (𝟙 (F.obj a)) (𝟙 (F.obj b)) f g ≃ (g ⟶ f) :=
  Equiv.trans
    { toFun := fun α ↦ α.hom
      invFun := fun h ↦ ⟨h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    ((Iso.homCongr (λ_ (F.map g)) (ρ_ (F.map f))).trans
      (Functor.FullyFaithful.ofFullyFaithful (F.mapFunctor a b)).homEquiv.symm)

@[simp]
theorem unitCellEquiv_symm_hom {a b : K}
    [(F.mapFunctor a b).Full] [(F.mapFunctor a b).Faithful] {f g : a ⟶ b} (η : g ⟶ f) :
    ((unitCellEquiv F f g).symm η).hom =
      (λ_ (F.map g)).hom ≫ F.map₂ η ≫ (ρ_ (F.map f)).inv :=
  (rfl)

@[simp]
theorem unitCellEquiv_unitCell {a b : K}
    [(F.mapFunctor a b).Full] [(F.mapFunctor a b).Faithful] (f : a ⟶ b) :
    unitCellEquiv F f f (unitCell F f) = 𝟙 f := by
  apply (unitCellEquiv F f f).symm.injective
  ext
  simp

end TightTwoCell

section CompanionsConjoints

variable (F : K ⥤ᵖ M)

/-- The unit cell exhibiting `F.map f` as a companion of `f`. -/
def companionUnit {a b : K} (f : a ⟶ b) :
    F.ProarrowCell (𝟙 (F.obj a)) (F.map f) (𝟙 a) f where
  hom := (F.mapId a).inv ▷ F.map f

@[simp]
theorem companionUnit_hom {a b : K} (f : a ⟶ b) :
    (companionUnit F f).hom = (F.mapId a).inv ▷ F.map f :=
  (rfl)

/-- The counit cell exhibiting `F.map f` as a companion of `f`. -/
def companionCounit {a b : K} (f : a ⟶ b) :
    F.ProarrowCell (F.map f) (𝟙 (F.obj b)) f (𝟙 b) where
  hom := F.map f ◁ (F.mapId b).hom

@[simp]
theorem companionCounit_hom {a b : K} (f : a ⟶ b) :
    (companionCounit F f).hom = F.map f ◁ (F.mapId b).hom :=
  (rfl)

theorem companionUnit_vcomp_counit [Bicategory.Strict K] {a b : K} (f : a ⟶ b) :
    vcomp (companionUnit F f) (companionCounit F f)
        (Category.id_comp f) (Category.comp_id f) =
      unitCell F f := by
  ext
  simp only [vcomp_hom, companionUnit_hom, companionCounit_hom, unitCell_hom,
    mapComp'_comp_id_hom, mapComp'_id_comp_inv]
  have hc := cancel_mapId_whiskerLeft F a (F.map f ◁ (F.mapId b).hom)
  calc
    _ = 𝟙 _ ⊗≫ F.map f ◁ (F.mapId b).inv ⊗≫
          ((F.mapId a).inv ▷ (F.map f ≫ F.map (𝟙 b)) ≫
            F.map (𝟙 a) ◁ (F.map f ◁ (F.mapId b).hom) ≫
            (F.mapId a).hom ▷ (F.map f ≫ 𝟙 (F.obj b))) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ F.map f ◁ ((F.mapId b).inv ≫ (F.mapId b).hom) ⊗≫ 𝟙 _ := by
      rw [hc]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

theorem companionUnit_hcomp_counit [Bicategory.Strict K] {a b : K} (f : a ⟶ b) :
    vcomp
        (vcomp (leftUnitorInvCell F (F.map f)) (hcomp (companionUnit F f) (companionCounit F f))
          (Category.id_comp _) (Category.id_comp _))
        (rightUnitorCell F (F.map f)) (Category.id_comp _) (Category.id_comp _) =
      cellId F (F.map f) := by
  ext
  simp only [vcomp_hom, leftUnitorInvCell_eq, ofHom₂_hom, cellId_hom,
    mapComp'_id_comp_hom, mapComp'_id_comp_inv]
  have h1 := cancel_mapId_whiskerLeft F a (hcomp (companionUnit F f) (companionCounit F f)).hom
  have h2 := cancel_mapId_whiskerLeft F a (rightUnitorCell F (F.map f)).hom
  calc
    _ = 𝟙 _ ⊗≫ F.map f ◁ (F.mapId b).inv ▷ F.map (𝟙 b) ⊗≫
          (F.map f ◁ ((F.mapId b).inv ≫ (F.mapId b).hom)) ▷ F.map (𝟙 b) ▷ F.map (𝟙 b) ⊗≫
          ((F.mapId a).inv ▷ ((𝟙 (F.obj a) ≫ F.map f) ≫ F.map (𝟙 b)) ≫
            F.map (𝟙 a) ◁ (hcomp (companionUnit F f) (companionCounit F f)).hom ≫
            (F.mapId a).hom ▷ (F.map (𝟙 a) ≫ F.map f ≫ 𝟙 (F.obj b))) ▷ F.map (𝟙 b) ⊗≫
          F.map (𝟙 a) ◁ (rightUnitorCell F (F.map f)).hom ⊗≫
          (F.mapId a).hom ▷ (F.map (𝟙 a) ≫ F.map f) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫
          (F.map f ◁ (F.mapId b).inv ▷ F.map (𝟙 b) ≫
            F.map f ◁ (F.mapId b).hom ▷ F.map (𝟙 b)) ⊗≫
          ((F.mapId a).inv ▷ ((F.map f ≫ 𝟙 (F.obj b)) ≫ F.map (𝟙 b)) ≫
            F.map (𝟙 a) ◁ (rightUnitorCell F (F.map f)).hom ≫
            (F.mapId a).hom ▷ (F.map (𝟙 a) ≫ F.map f)) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, h1]
      simp only [hcomp_hom, companionUnit_hom, companionCounit_hom, id_whiskerRight, whiskerLeft_id]
      bicategory
    _ = _ := by
      rw [← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, h2]
      simp only [rightUnitorCell_eq, ofHom₂_hom, id_whiskerRight, whiskerLeft_id]
      bicategory

/-- The unit cell exhibiting a right adjoint `r` of `F.map f` as a conjoint of `f`. -/
def conjointUnit {a b : K} {f : a ⟶ b} {r : F.obj b ⟶ F.obj a} (adj : F.map f ⊣ r) :
    F.ProarrowCell (𝟙 (F.obj a)) r f (𝟙 a) where
  hom := 𝟙 (F.obj a) ◁ (F.mapId a).hom ≫ (λ_ (𝟙 (F.obj a))).hom ≫ adj.unit

@[simp]
theorem conjointUnit_hom {a b : K} {f : a ⟶ b} {r : F.obj b ⟶ F.obj a} (adj : F.map f ⊣ r) :
    (conjointUnit F adj).hom =
      𝟙 (F.obj a) ◁ (F.mapId a).hom ≫ (λ_ (𝟙 (F.obj a))).hom ≫ adj.unit :=
  (rfl)

/-- The counit cell exhibiting a right adjoint `r` of `F.map f` as a conjoint of `f`. -/
def conjointCounit {a b : K} {f : a ⟶ b} {r : F.obj b ⟶ F.obj a} (adj : F.map f ⊣ r) :
    F.ProarrowCell r (𝟙 (F.obj b)) (𝟙 b) f where
  hom := adj.counit ≫ (ρ_ (𝟙 (F.obj b))).inv ≫ (F.mapId b).inv ▷ 𝟙 (F.obj b)

@[simp]
theorem conjointCounit_hom {a b : K} {f : a ⟶ b} {r : F.obj b ⟶ F.obj a} (adj : F.map f ⊣ r) :
    (conjointCounit F adj).hom =
      adj.counit ≫ (ρ_ (𝟙 (F.obj b))).inv ≫ (F.mapId b).inv ▷ 𝟙 (F.obj b) :=
  (rfl)

theorem conjointUnit_vcomp_counit [Bicategory.Strict K] {a b : K} {f : a ⟶ b}
    {r : F.obj b ⟶ F.obj a} (adj : F.map f ⊣ r) :
    vcomp (conjointUnit F adj) (conjointCounit F adj)
        (Category.comp_id f) (Category.id_comp f) =
      unitCell F f := by
  ext
  simp only [vcomp_hom, conjointUnit_hom, conjointCounit_hom, unitCell_hom,
    mapComp'_id_comp_hom, mapComp'_comp_id_inv]
  have htri : adj.unit ▷ F.map f ≫ (α_ (F.map f) r (F.map f)).hom ≫ F.map f ◁ adj.counit =
      (λ_ (F.map f)).hom ≫ (ρ_ (F.map f)).inv := by
    simpa [leftZigzag, bicategoricalComp] using adj.left_triangle
  calc
    _ = 𝟙 _ ⊗≫ ((F.mapId a).inv ≫ (F.mapId a).hom) ▷ F.map f ⊗≫
          (adj.unit ▷ F.map f ≫ (α_ (F.map f) r (F.map f)).hom ≫ F.map f ◁ adj.counit) ⊗≫
          F.map f ◁ ((F.mapId b).inv ≫ (F.mapId b).hom) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id, htri]; bicategory

theorem conjointCounit_hcomp_unit [Bicategory.Strict K] {a b : K} {f : a ⟶ b}
    {r : F.obj b ⟶ F.obj a} (adj : F.map f ⊣ r) :
    vcomp
        (vcomp (rightUnitorInvCell F r) (hcomp (conjointCounit F adj) (conjointUnit F adj))
          (Category.id_comp _) (Category.id_comp _))
        (leftUnitorCell F r) (Category.id_comp _) (Category.id_comp _) =
      cellId F r := by
  ext
  simp only [vcomp_hom, rightUnitorInvCell_eq, ofHom₂_hom, cellId_hom,
    mapComp'_id_comp_hom, mapComp'_id_comp_inv]
  have htri : r ◁ adj.unit ≫ (α_ r (F.map f) r).inv ≫ adj.counit ▷ r =
      (ρ_ r).hom ≫ (λ_ r).inv := by
    simpa [rightZigzag, bicategoricalComp] using adj.right_triangle
  have h1 := cancel_mapId_whiskerLeft F b (hcomp (conjointCounit F adj) (conjointUnit F adj)).hom
  have h2 := cancel_mapId_whiskerLeft F b (leftUnitorCell F r).hom
  calc
    _ = 𝟙 _ ⊗≫ r ◁ (F.mapId a).inv ▷ F.map (𝟙 a) ⊗≫
          (r ◁ ((F.mapId a).inv ≫ (F.mapId a).hom)) ▷ F.map (𝟙 a) ▷ F.map (𝟙 a) ⊗≫
          ((F.mapId b).inv ▷ ((r ≫ 𝟙 (F.obj a)) ≫ F.map (𝟙 a)) ≫
            F.map (𝟙 b) ◁ (hcomp (conjointCounit F adj) (conjointUnit F adj)).hom ≫
            (F.mapId b).hom ▷ (F.map (𝟙 b) ≫ 𝟙 (F.obj b) ≫ r)) ▷ F.map (𝟙 a) ⊗≫
          F.map (𝟙 b) ◁ (leftUnitorCell F r).hom ⊗≫
          (F.mapId b).hom ▷ (F.map (𝟙 b) ≫ r) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫
          (r ◁ (F.mapId a).inv ▷ F.map (𝟙 a) ≫ r ◁ (F.mapId a).hom ▷ F.map (𝟙 a)) ⊗≫
          (r ◁ adj.unit ≫ (α_ r (F.map f) r).inv ≫ adj.counit ▷ r) ▷ F.map (𝟙 a) ⊗≫
          ((F.mapId b).inv ▷ ((𝟙 (F.obj b) ≫ r) ≫ F.map (𝟙 a)) ≫
            F.map (𝟙 b) ◁ (leftUnitorCell F r).hom ≫
            (F.mapId b).hom ▷ (F.map (𝟙 b) ≫ r)) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, h1]
      simp only [hcomp_hom, conjointCounit_hom, conjointUnit_hom, id_whiskerRight, whiskerLeft_id]
      bicategory
    _ = _ := by
      rw [← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, htri, h2]
      simp only [leftUnitorCell_eq, ofHom₂_hom, id_whiskerRight, whiskerLeft_id]
      bicategory

end CompanionsConjoints

section SlidingAndRestrictions

variable (F : K ⥤ᵖ M)

/-- Sliding along the right frame: framed cells `m ⇒ n` over `(f, g)` correspond bijectively
to `2`-morphisms `m ⟶ (F.map f ≫ n) ≫ r_g` in `M` for any right adjoint `r_g` of `F.map g`. -/
def restrictEquiv {a b c d : K}
    {m : F.obj a ⟶ F.obj b} {n : F.obj c ⟶ F.obj d} {f : a ⟶ c} {g : b ⟶ d}
    {r_g : F.obj d ⟶ F.obj b} (adj_g : F.map g ⊣ r_g) :
    F.ProarrowCell m n f g ≃ (m ⟶ (F.map f ≫ n) ≫ r_g) where
  toFun α := adj_g.homEquiv₂ α.hom
  invFun θ := ⟨adj_g.homEquiv₂.symm θ⟩
  left_inv α := by ext; exact adj_g.homEquiv₂.left_inv α.hom
  right_inv θ := adj_g.homEquiv₂.right_inv θ

@[simp]
theorem restrictEquiv_apply {a b c d : K}
    {m : F.obj a ⟶ F.obj b} {n : F.obj c ⟶ F.obj d} {f : a ⟶ c} {g : b ⟶ d}
    {r_g : F.obj d ⟶ F.obj b} (adj_g : F.map g ⊣ r_g) (α : F.ProarrowCell m n f g) :
    restrictEquiv F adj_g α = adj_g.homEquiv₂ α.hom :=
  (rfl)

@[simp]
theorem restrictEquiv_symm_hom {a b c d : K}
    {m : F.obj a ⟶ F.obj b} {n : F.obj c ⟶ F.obj d} {f : a ⟶ c} {g : b ⟶ d}
    {r_g : F.obj d ⟶ F.obj b} (adj_g : F.map g ⊣ r_g) (θ : m ⟶ (F.map f ≫ n) ≫ r_g) :
    ((restrictEquiv F adj_g).symm θ).hom = adj_g.homEquiv₂.symm θ :=
  (rfl)

/-- Sliding along the left frame: framed cells `m ⇒ n` over `(f, g)` correspond bijectively
to `2`-morphisms `(r_f ≫ m) ≫ F.map g ⟶ n` in `M` for any right adjoint `r_f` of `F.map f`. -/
def extendEquiv {a b c d : K}
    {m : F.obj a ⟶ F.obj b} {n : F.obj c ⟶ F.obj d} {f : a ⟶ c} {g : b ⟶ d}
    {r_f : F.obj c ⟶ F.obj a} (adj_f : F.map f ⊣ r_f) :
    F.ProarrowCell m n f g ≃ ((r_f ≫ m) ≫ F.map g ⟶ n) where
  toFun α := (α_ r_f m (F.map g)).hom ≫ adj_f.homEquiv₁ α.hom
  invFun θ := ⟨adj_f.homEquiv₁.symm ((α_ r_f m (F.map g)).inv ≫ θ)⟩
  left_inv α := by ext; simp
  right_inv θ := by simp

@[simp]
theorem extendEquiv_apply {a b c d : K}
    {m : F.obj a ⟶ F.obj b} {n : F.obj c ⟶ F.obj d} {f : a ⟶ c} {g : b ⟶ d}
    {r_f : F.obj c ⟶ F.obj a} (adj_f : F.map f ⊣ r_f) (α : F.ProarrowCell m n f g) :
    extendEquiv F adj_f α = (α_ r_f m (F.map g)).hom ≫ adj_f.homEquiv₁ α.hom :=
  (rfl)

@[simp]
theorem extendEquiv_symm_hom {a b c d : K}
    {m : F.obj a ⟶ F.obj b} {n : F.obj c ⟶ F.obj d} {f : a ⟶ c} {g : b ⟶ d}
    {r_f : F.obj c ⟶ F.obj a} (adj_f : F.map f ⊣ r_f) (θ : (r_f ≫ m) ≫ F.map g ⟶ n) :
    ((extendEquiv F adj_f).symm θ).hom =
      adj_f.homEquiv₁.symm ((α_ r_f m (F.map g)).inv ≫ θ) :=
  (rfl)

/-- Framed mate correspondence: framed cells `m ⇒ n` over `(f, g)` correspond bijectively to
`2`-morphisms `r_f ≫ m ⟶ n ≫ r_g` in `M`. -/
def mateEquiv {a b c d : K}
    {m : F.obj a ⟶ F.obj b} {n : F.obj c ⟶ F.obj d} {f : a ⟶ c} {g : b ⟶ d}
    {r_f : F.obj c ⟶ F.obj a} {r_g : F.obj d ⟶ F.obj b}
    (adj_f : F.map f ⊣ r_f) (adj_g : F.map g ⊣ r_g) :
    F.ProarrowCell m n f g ≃ (r_f ≫ m ⟶ n ≫ r_g) where
  toFun α := Bicategory.mateEquiv adj_f adj_g α.hom
  invFun θ := ⟨(Bicategory.mateEquiv adj_f adj_g).symm θ⟩
  left_inv α := by ext; exact (Bicategory.mateEquiv adj_f adj_g).left_inv α.hom
  right_inv θ := (Bicategory.mateEquiv adj_f adj_g).right_inv θ

@[simp]
theorem mateEquiv_apply {a b c d : K}
    {m : F.obj a ⟶ F.obj b} {n : F.obj c ⟶ F.obj d} {f : a ⟶ c} {g : b ⟶ d}
    {r_f : F.obj c ⟶ F.obj a} {r_g : F.obj d ⟶ F.obj b}
    (adj_f : F.map f ⊣ r_f) (adj_g : F.map g ⊣ r_g) (α : F.ProarrowCell m n f g) :
    mateEquiv F adj_f adj_g α = Bicategory.mateEquiv adj_f adj_g α.hom :=
  (rfl)

@[simp]
theorem mateEquiv_symm_hom {a b c d : K}
    {m : F.obj a ⟶ F.obj b} {n : F.obj c ⟶ F.obj d} {f : a ⟶ c} {g : b ⟶ d}
    {r_f : F.obj c ⟶ F.obj a} {r_g : F.obj d ⟶ F.obj b}
    (adj_f : F.map f ⊣ r_f) (adj_g : F.map g ⊣ r_g) (θ : r_f ≫ m ⟶ n ≫ r_g) :
    ((mateEquiv F adj_f adj_g).symm θ).hom = (Bicategory.mateEquiv adj_f adj_g).symm θ :=
  (rfl)

/-- The cartesian restriction cell of `n` along `(f, g)` for a right adjoint `r_g` of
`F.map g`. -/
def restrictCell {a b c d : K} (f : a ⟶ c) (n : F.obj c ⟶ F.obj d)
    {g : b ⟶ d} {r_g : F.obj d ⟶ F.obj b} (adj_g : F.map g ⊣ r_g) :
    F.ProarrowCell ((F.map f ≫ n) ≫ r_g) n f g where
  hom := (α_ (F.map f ≫ n) r_g (F.map g)).hom ≫
    (F.map f ≫ n) ◁ adj_g.counit ≫ (ρ_ (F.map f ≫ n)).hom

@[simp]
theorem restrictCell_hom {a b c d : K} (f : a ⟶ c) (n : F.obj c ⟶ F.obj d)
    {g : b ⟶ d} {r_g : F.obj d ⟶ F.obj b} (adj_g : F.map g ⊣ r_g) :
    (restrictCell F f n adj_g).hom =
      (α_ (F.map f ≫ n) r_g (F.map g)).hom ≫
        (F.map f ≫ n) ◁ adj_g.counit ≫ (ρ_ (F.map f ≫ n)).hom :=
  (rfl)

/-- Factorization of a framed cell `θ : p ⇒ n` through the cartesian restriction cell
`restrictCell F f n adj_g`. -/
def restrictLift {a b c d : K} (f : a ⟶ c) (n : F.obj c ⟶ F.obj d)
    {g : b ⟶ d} {r_g : F.obj d ⟶ F.obj b} (adj_g : F.map g ⊣ r_g)
    {a' b' : K} {p : F.obj a' ⟶ F.obj b'} {h : a' ⟶ a} {k : b' ⟶ b}
    {f' : a' ⟶ c} {g' : b' ⟶ d} (hf : h ≫ f = f') (hg : k ≫ g = g')
    (θ : F.ProarrowCell p n f' g') :
    F.ProarrowCell p ((F.map f ≫ n) ≫ r_g) h k where
  hom :=
    (ρ_ (p ≫ F.map k)).inv ≫ (p ≫ F.map k) ◁ adj_g.unit ≫
      (α_ (p ≫ F.map k) (F.map g) r_g).inv ≫
      (α_ p (F.map k) (F.map g)).hom ▷ r_g ≫
      (p ◁ (F.mapComp' k g g' hg).inv) ▷ r_g ≫
      θ.hom ▷ r_g ≫
      ((F.mapComp' h f f' hf).hom ▷ n) ▷ r_g ≫
      (α_ (F.map h) (F.map f) n).hom ▷ r_g ≫
      (α_ (F.map h) (F.map f ≫ n) r_g).hom

@[simp]
theorem restrictLift_hom {a b c d : K} (f : a ⟶ c) (n : F.obj c ⟶ F.obj d)
    {g : b ⟶ d} {r_g : F.obj d ⟶ F.obj b} (adj_g : F.map g ⊣ r_g)
    {a' b' : K} {p : F.obj a' ⟶ F.obj b'} {h : a' ⟶ a} {k : b' ⟶ b}
    {f' : a' ⟶ c} {g' : b' ⟶ d} (hf : h ≫ f = f') (hg : k ≫ g = g')
    (θ : F.ProarrowCell p n f' g') :
    (restrictLift F f n adj_g hf hg θ).hom =
      (ρ_ (p ≫ F.map k)).inv ≫ (p ≫ F.map k) ◁ adj_g.unit ≫
        (α_ (p ≫ F.map k) (F.map g) r_g).inv ≫
        (α_ p (F.map k) (F.map g)).hom ▷ r_g ≫
        (p ◁ (F.mapComp' k g g' hg).inv) ▷ r_g ≫
        θ.hom ▷ r_g ≫
        ((F.mapComp' h f f' hf).hom ▷ n) ▷ r_g ≫
        (α_ (F.map h) (F.map f) n).hom ▷ r_g ≫
        (α_ (F.map h) (F.map f ≫ n) r_g).hom :=
  (rfl)

@[simp]
theorem restrictLift_vcomp {a b c d : K} (f : a ⟶ c) (n : F.obj c ⟶ F.obj d)
    {g : b ⟶ d} {r_g : F.obj d ⟶ F.obj b} (adj_g : F.map g ⊣ r_g)
    {a' b' : K} {p : F.obj a' ⟶ F.obj b'} {h : a' ⟶ a} {k : b' ⟶ b}
    {f' : a' ⟶ c} {g' : b' ⟶ d} (hf : h ≫ f = f') (hg : k ≫ g = g')
    (θ : F.ProarrowCell p n f' g') :
    vcomp (restrictLift F f n adj_g hf hg θ) (restrictCell F f n adj_g) hf hg = θ := by
  ext
  simp only [vcomp_hom, restrictLift_hom, restrictCell_hom]
  have htri : adj_g.unit ▷ F.map g ≫ (α_ (F.map g) r_g (F.map g)).hom ≫
      F.map g ◁ adj_g.counit = (λ_ (F.map g)).hom ≫ (ρ_ (F.map g)).inv := by
    simpa [leftZigzag, bicategoricalComp] using adj_g.left_triangle
  let ψ : p ≫ (F.map k ≫ F.map g) ⟶ F.map h ≫ (F.map f ≫ n) :=
    p ◁ (F.mapComp' k g g' hg).inv ≫ θ.hom ≫ (F.mapComp' h f f' hf).hom ▷ n ≫
      (α_ (F.map h) (F.map f) n).hom
  have hswap : ψ ▷ (r_g ≫ F.map g) ≫ (F.map h ≫ (F.map f ≫ n)) ◁ adj_g.counit =
      (p ≫ (F.map k ≫ F.map g)) ◁ adj_g.counit ≫ ψ ▷ 𝟙 (F.obj d) := by
    simpa using (whisker_exchange ψ adj_g.counit).symm
  calc
    _ = 𝟙 _ ⊗≫ p ◁ (F.mapComp' k g g' hg).hom ⊗≫ (p ≫ F.map k) ◁ adj_g.unit ▷ F.map g ⊗≫
          (ψ ▷ (r_g ≫ F.map g) ≫ (F.map h ≫ (F.map f ≫ n)) ◁ adj_g.counit) ⊗≫
          (F.mapComp' h f f' hf).inv ▷ n ⊗≫ 𝟙 _ := by
      dsimp only [ψ]; bicategory
    _ = 𝟙 _ ⊗≫ p ◁ (F.mapComp' k g g' hg).hom ⊗≫
          (p ≫ F.map k) ◁ (adj_g.unit ▷ F.map g ≫ (α_ (F.map g) r_g (F.map g)).hom ≫
            F.map g ◁ adj_g.counit) ⊗≫
          ψ ▷ 𝟙 (F.obj d) ⊗≫ (F.mapComp' h f f' hf).inv ▷ n ⊗≫ 𝟙 _ := by
      rw [hswap]; bicategory
    _ = 𝟙 _ ⊗≫ p ◁ ((F.mapComp' k g g' hg).hom ≫ (F.mapComp' k g g' hg).inv) ⊗≫
          θ.hom ⊗≫ ((F.mapComp' h f f' hf).hom ≫ (F.mapComp' h f f' hf).inv) ▷ n ⊗≫ 𝟙 _ := by
      rw [htri]; dsimp only [ψ]; bicategory
    _ = _ := by rw [Iso.hom_inv_id, Iso.hom_inv_id]; bicategory

theorem restrictLift_unique {a b c d : K} (f : a ⟶ c) (n : F.obj c ⟶ F.obj d)
    {g : b ⟶ d} {r_g : F.obj d ⟶ F.obj b} (adj_g : F.map g ⊣ r_g)
    {a' b' : K} {p : F.obj a' ⟶ F.obj b'} {h : a' ⟶ a} {k : b' ⟶ b}
    {f' : a' ⟶ c} {g' : b' ⟶ d} (hf : h ≫ f = f') (hg : k ≫ g = g')
    (θ : F.ProarrowCell p n f' g') (φ : F.ProarrowCell p ((F.map f ≫ n) ≫ r_g) h k)
    (hφ : vcomp φ (restrictCell F f n adj_g) hf hg = θ) :
    φ = restrictLift F f n adj_g hf hg θ := by
  subst hφ
  ext
  simp only [restrictLift_hom, vcomp_hom, restrictCell_hom]
  have htri : r_g ◁ adj_g.unit ≫ (α_ r_g (F.map g) r_g).inv ≫ adj_g.counit ▷ r_g =
      (ρ_ r_g).hom ≫ (λ_ r_g).inv := by
    simpa [rightZigzag, bicategoricalComp] using adj_g.right_triangle
  symm
  calc
    _ = 𝟙 _ ⊗≫ (p ≫ F.map k) ◁ adj_g.unit ⊗≫
          p ◁ ((F.mapComp' k g g' hg).inv ≫ (F.mapComp' k g g' hg).hom) ▷ r_g ⊗≫
          φ.hom ▷ F.map g ▷ r_g ⊗≫
          (F.map h ≫ (F.map f ≫ n)) ◁ adj_g.counit ▷ r_g ⊗≫
          ((F.mapComp' h f f' hf).inv ≫ (F.mapComp' h f f' hf).hom) ▷ n ▷ r_g ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ ((p ≫ F.map k) ◁ adj_g.unit ≫ φ.hom ▷ (F.map g ≫ r_g)) ⊗≫
          (F.map h ≫ (F.map f ≫ n)) ◁ adj_g.counit ▷ r_g ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ φ.hom ⊗≫ (F.map h ≫ (F.map f ≫ n)) ◁ (r_g ◁ adj_g.unit ≫
          (α_ r_g (F.map g) r_g).inv ≫ adj_g.counit ▷ r_g) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange φ.hom adj_g.unit]; bicategory
    _ = _ := by rw [htri]; bicategory

/-- The opcartesian extension cell of `m` along `(f, g)` for a right adjoint `r_f` of
`F.map f`. -/
def extendCell {a b c d : K} {f : a ⟶ c} {r_f : F.obj c ⟶ F.obj a}
    (adj_f : F.map f ⊣ r_f) (m : F.obj a ⟶ F.obj b) (g : b ⟶ d) :
    F.ProarrowCell m ((r_f ≫ m) ≫ F.map g) f g where
  hom :=
    (λ_ m).inv ▷ F.map g ≫ (adj_f.unit ▷ m) ▷ F.map g ≫
      (α_ (F.map f) r_f m).hom ▷ F.map g ≫
      (α_ (F.map f) (r_f ≫ m) (F.map g)).hom

@[simp]
theorem extendCell_hom {a b c d : K} {f : a ⟶ c} {r_f : F.obj c ⟶ F.obj a}
    (adj_f : F.map f ⊣ r_f) (m : F.obj a ⟶ F.obj b) (g : b ⟶ d) :
    (extendCell F adj_f m g).hom =
      (λ_ m).inv ▷ F.map g ≫ (adj_f.unit ▷ m) ▷ F.map g ≫
        (α_ (F.map f) r_f m).hom ▷ F.map g ≫
        (α_ (F.map f) (r_f ≫ m) (F.map g)).hom :=
  (rfl)

/-- Factorization of a framed cell `θ : m ⇒ p` through the opcartesian extension cell
`extendCell F adj_f m g`. -/
def extendDesc {a b c d : K} {f : a ⟶ c} {r_f : F.obj c ⟶ F.obj a}
    (adj_f : F.map f ⊣ r_f) (m : F.obj a ⟶ F.obj b) (g : b ⟶ d)
    {c' d' : K} {p : F.obj c' ⟶ F.obj d'} {h : c ⟶ c'} {k : d ⟶ d'}
    {f' : a ⟶ c'} {g' : b ⟶ d'} (hf : f ≫ h = f') (hg : g ≫ k = g')
    (θ : F.ProarrowCell m p f' g') :
    F.ProarrowCell ((r_f ≫ m) ≫ F.map g) p h k where
  hom :=
    (α_ (r_f ≫ m) (F.map g) (F.map k)).hom ≫
      (r_f ≫ m) ◁ (F.mapComp' g k g' hg).inv ≫
      (α_ r_f m (F.map g')).hom ≫
      r_f ◁ θ.hom ≫
      r_f ◁ ((F.mapComp' f h f' hf).hom ▷ p) ≫
      r_f ◁ (α_ (F.map f) (F.map h) p).hom ≫
      (α_ r_f (F.map f) (F.map h ≫ p)).inv ≫
      adj_f.counit ▷ (F.map h ≫ p) ≫
      (λ_ (F.map h ≫ p)).hom

@[simp]
theorem extendDesc_hom {a b c d : K} {f : a ⟶ c} {r_f : F.obj c ⟶ F.obj a}
    (adj_f : F.map f ⊣ r_f) (m : F.obj a ⟶ F.obj b) (g : b ⟶ d)
    {c' d' : K} {p : F.obj c' ⟶ F.obj d'} {h : c ⟶ c'} {k : d ⟶ d'}
    {f' : a ⟶ c'} {g' : b ⟶ d'} (hf : f ≫ h = f') (hg : g ≫ k = g')
    (θ : F.ProarrowCell m p f' g') :
    (extendDesc F adj_f m g hf hg θ).hom =
      (α_ (r_f ≫ m) (F.map g) (F.map k)).hom ≫
        (r_f ≫ m) ◁ (F.mapComp' g k g' hg).inv ≫
        (α_ r_f m (F.map g')).hom ≫
        r_f ◁ θ.hom ≫
        r_f ◁ ((F.mapComp' f h f' hf).hom ▷ p) ≫
        r_f ◁ (α_ (F.map f) (F.map h) p).hom ≫
        (α_ r_f (F.map f) (F.map h ≫ p)).inv ≫
        adj_f.counit ▷ (F.map h ≫ p) ≫
        (λ_ (F.map h ≫ p)).hom :=
  (rfl)

@[simp]
theorem vcomp_extendDesc {a b c d : K} {f : a ⟶ c} {r_f : F.obj c ⟶ F.obj a}
    (adj_f : F.map f ⊣ r_f) (m : F.obj a ⟶ F.obj b) (g : b ⟶ d)
    {c' d' : K} {p : F.obj c' ⟶ F.obj d'} {h : c ⟶ c'} {k : d ⟶ d'}
    {f' : a ⟶ c'} {g' : b ⟶ d'} (hf : f ≫ h = f') (hg : g ≫ k = g')
    (θ : F.ProarrowCell m p f' g') :
    vcomp (extendCell F adj_f m g) (extendDesc F adj_f m g hf hg θ) hf hg = θ := by
  ext
  simp only [vcomp_hom, extendCell_hom, extendDesc_hom]
  have htri : adj_f.unit ▷ F.map f ≫ (α_ (F.map f) r_f (F.map f)).hom ≫
      F.map f ◁ adj_f.counit = (λ_ (F.map f)).hom ≫ (ρ_ (F.map f)).inv := by
    simpa [leftZigzag, bicategoricalComp] using adj_f.left_triangle
  let ψ : m ≫ (F.map g ≫ F.map k) ⟶ F.map f ≫ (F.map h ≫ p) :=
    m ◁ (F.mapComp' g k g' hg).inv ≫ θ.hom ≫ (F.mapComp' f h f' hf).hom ▷ p ≫
      (α_ (F.map f) (F.map h) p).hom
  have hswap : adj_f.unit ▷ (m ≫ (F.map g ≫ F.map k)) ≫ (F.map f ≫ r_f) ◁ ψ =
      𝟙 (F.obj a) ◁ ψ ≫ adj_f.unit ▷ (F.map f ≫ (F.map h ≫ p)) := by
    simpa using (whisker_exchange adj_f.unit ψ).symm
  calc
    _ = 𝟙 _ ⊗≫ m ◁ (F.mapComp' g k g' hg).hom ⊗≫
          (adj_f.unit ▷ (m ≫ (F.map g ≫ F.map k)) ≫ (F.map f ≫ r_f) ◁ ψ) ⊗≫
          F.map f ◁ (adj_f.counit ▷ (F.map h ≫ p)) ⊗≫
          (F.mapComp' f h f' hf).inv ▷ p ⊗≫ 𝟙 _ := by
      dsimp only [ψ]; bicategory
    _ = 𝟙 _ ⊗≫ m ◁ (F.mapComp' g k g' hg).hom ⊗≫ 𝟙 (F.obj a) ◁ ψ ⊗≫
          (adj_f.unit ▷ F.map f ≫ (α_ (F.map f) r_f (F.map f)).hom ≫
            F.map f ◁ adj_f.counit) ▷ (F.map h ≫ p) ⊗≫
          (F.mapComp' f h f' hf).inv ▷ p ⊗≫ 𝟙 _ := by
      rw [hswap]; bicategory
    _ = 𝟙 _ ⊗≫ m ◁ ((F.mapComp' g k g' hg).hom ≫ (F.mapComp' g k g' hg).inv) ⊗≫
          θ.hom ⊗≫ ((F.mapComp' f h f' hf).hom ≫ (F.mapComp' f h f' hf).inv) ▷ p ⊗≫ 𝟙 _ := by
      rw [htri]; dsimp only [ψ]; bicategory
    _ = _ := by rw [Iso.hom_inv_id, Iso.hom_inv_id]; bicategory

theorem extendDesc_unique {a b c d : K} {f : a ⟶ c}
    {r_f : F.obj c ⟶ F.obj a} (adj_f : F.map f ⊣ r_f) (m : F.obj a ⟶ F.obj b) (g : b ⟶ d)
    {c' d' : K} {p : F.obj c' ⟶ F.obj d'} {h : c ⟶ c'} {k : d ⟶ d'}
    {f' : a ⟶ c'} {g' : b ⟶ d'} (hf : f ≫ h = f') (hg : g ≫ k = g')
    (θ : F.ProarrowCell m p f' g') (φ : F.ProarrowCell ((r_f ≫ m) ≫ F.map g) p h k)
    (hφ : vcomp (extendCell F adj_f m g) φ hf hg = θ) :
    φ = extendDesc F adj_f m g hf hg θ := by
  subst hφ
  ext
  simp only [extendDesc_hom, vcomp_hom, extendCell_hom]
  have htri : r_f ◁ adj_f.unit ≫ (α_ r_f (F.map f) r_f).inv ≫ adj_f.counit ▷ r_f =
      (ρ_ r_f).hom ≫ (λ_ r_f).inv := by
    simpa [rightZigzag, bicategoricalComp] using adj_f.right_triangle
  symm
  calc
    _ = 𝟙 _ ⊗≫ (r_f ≫ m) ◁ ((F.mapComp' g k g' hg).inv ≫ (F.mapComp' g k g' hg).hom) ⊗≫
          r_f ◁ (adj_f.unit ▷ m ▷ (F.map g ≫ F.map k)) ⊗≫
          r_f ◁ F.map f ◁ φ.hom ⊗≫
          r_f ◁ (((F.mapComp' f h f' hf).inv ≫ (F.mapComp' f h f' hf).hom) ▷ p) ⊗≫
          adj_f.counit ▷ (F.map h ≫ p) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ r_f ◁ (adj_f.unit ▷ m ▷ (F.map g ≫ F.map k)) ⊗≫
          ((r_f ≫ F.map f) ◁ φ.hom ≫ adj_f.counit ▷ (F.map h ≫ p)) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (r_f ◁ adj_f.unit ≫ (α_ r_f (F.map f) r_f).inv ≫ adj_f.counit ▷ r_f) ▷
          (m ≫ (F.map g ≫ F.map k)) ⊗≫ φ.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange adj_f.counit φ.hom]; bicategory
    _ = _ := by rw [htri]; bicategory

end SlidingAndRestrictions

end ProarrowCell

end CategoryTheory.Pseudofunctor
