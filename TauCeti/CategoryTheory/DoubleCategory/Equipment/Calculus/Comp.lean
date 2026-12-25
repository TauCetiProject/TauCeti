/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp

/-!
# Tight-composition calculus of restriction and extension

In an equipment `D`, restriction along `(h ≫ f, k ≫ g)` and extension along `(f ≫ h, g ≫ k)`
agree with iterated restriction and iterated extension up to canonical natural globular
isomorphisms compatible with the companion and conjoint composition comparisons (`Companion.compIso`
and `Conjoint.compIso`):

* `Restriction.compOfCompanionConjointIso` and `Extension.compOfConjointCompanionIso`: explicit
  formulas in `LooseBicat D` built from `Companion.compIso`, `Conjoint.compIso`, and the
  associators of `D`, together with their characterizing vertical-composition identities
  (`Restriction.compOfCompanionConjointIso_hom_vcomp`,
  `Restriction.compOfCompanionConjointIso_inv_vcomp`,
  `Extension.cell_vcomp_compOfConjointCompanionIso_hom`,
  `Extension.cell_vcomp_compOfConjointCompanionIso_inv`).
* `IsEquipment.restrictCompIso` and `IsEquipment.extendCompIso`: canonical natural globular
  isomorphisms comparing `restrict (h ≫ f) n (k ≫ g)` with `restrict h (restrict f n g) k` and
  `extend (f ≫ h) m (g ≫ k)` with `extend h (extend f m g) k`, together with
  `IsEquipment.restrictCompIso_toIso_eq` and `IsEquipment.extendCompIso_toIso_eq`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §4.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory Opposite PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

/-! ### Tight-composition compatibility (choice-free) -/

section TightCompHelpers

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private theorem associator_vcomp_ofCompanionLeft_comp {a' a c d : D}
    {h : a' ⟶ a} {f : a ⟶ c} (H : Companion h) (F : Companion f) (n : Loose c d) :
    vcomp (associator H.loose F.loose n)
        (vcomp (Restriction.ofCompanionLeft H (F.loose ⊙ n)).cell
          (Restriction.ofCompanionLeft F n).cell rfl (Category.id_comp (𝟙 d)))
        (Category.id_comp (h ≫ f)) (Category.id_comp (𝟙 d)) =
      (Restriction.ofCompanionLeft (H.comp F) n).cell := by
  -- Move the first counit through the associator, use unitor coherence, then interchange.
  dsimp only [Restriction.ofCompanionLeft]
  rw [Companion.comp_counit]
  simp only [← PseudoDoubleCategory.globular_vcomp_vcomp]
  rw [← PseudoDoubleCategory.hcomp_cellId F.loose n,
    ← PseudoDoubleCategory.associator_naturality H.counit (cellId F.loose) (cellId n)]
  simp only [PseudoDoubleCategory.vcomp_vcomp_globular,
    PseudoDoubleCategory.associator_vcomp_leftUnitor]
  simp only [← PseudoDoubleCategory.interchange (hf := Category.comp_id h)
      (hg := Category.id_comp (𝟙 c)) (hh := Category.id_comp (𝟙 d)),
    PseudoDoubleCategory.id_vcomp]
  rw [← PseudoDoubleCategory.vcomp_assoc _ _ (leftUnitor n)
    (f₁₂ := h ≫ f) (g₁₂ := 𝟙 d)]
  simp only [← PseudoDoubleCategory.interchange (hf := Eq.refl (h ≫ f))
      (hg := Category.comp_id (𝟙 c)) (hh := Category.id_comp (𝟙 d)),
    PseudoDoubleCategory.id_vcomp]
  -- The remaining indices agree by the exposed companion composite and frame proof irrelevance.
  rfl

private theorem associatorInv_vcomp_ofConjointRight_comp {a b' b d : D}
    (m : Loose a d) {k : b' ⟶ b} {g : b ⟶ d} (K : Conjoint k) (G : Conjoint g) :
    vcomp (associatorInv m G.loose K.loose)
        (vcomp (Restriction.ofConjointRight (m ⊙ G.loose) K).cell
          (Restriction.ofConjointRight m G).cell (Category.id_comp (𝟙 a)) rfl)
        (Category.id_comp (𝟙 a)) (Category.id_comp (k ≫ g)) =
      (Restriction.ofConjointRight m (K.comp G)).cell :=
  congrArg LooseOp.Cell.unlop
    (associator_vcomp_ofCompanionLeft_comp
      ((Companion.looseOpEquivConjoint k).symm K)
      ((Companion.looseOpEquivConjoint g).symm G)
      (LooseOp.lopLoose m))

/-- Canonical five-fold reassociation isomorphism
`((p ⊙ q) ⊙ m) ⊙ (r ⊙ s) ≅ (p ⊙ ((q ⊙ m) ⊙ r)) ⊙ s` in `LooseHom`, relating a three-factor
loose composite with paired outer factors to the nested two-sided restriction/extension
parenthesization. -/
def looseCompFiveIso {a' a c d b b' : D}
    (p : Loose a' a) (q : Loose a c) (m : Loose c d) (r : Loose d b) (s : Loose b b') :
    Iso (C := LooseHom a' b') (((p ⊙ q) ⊙ m) ⊙ (r ⊙ s)) ((p ⊙ ((q ⊙ m) ⊙ r)) ⊙ s) :=
  let p' : (⟨a'⟩ : LooseBicat D) ⟶ ⟨a⟩ := p
  let q' : (⟨a⟩ : LooseBicat D) ⟶ ⟨c⟩ := q
  let m' : (⟨c⟩ : LooseBicat D) ⟶ ⟨d⟩ := m
  let r' : (⟨d⟩ : LooseBicat D) ⟶ ⟨b⟩ := r
  let s' : (⟨b⟩ : LooseBicat D) ⟶ ⟨b'⟩ := s
  ((α_ p' q' m') ▷ᵢ (r' ≫ s')) ≪≫
    (α_ (p' ≫ (q' ≫ m')) r' s').symm ≪≫
    ((α_ p' (q' ≫ m') r') ▷ᵢ s')

/-- Explicit cell formula for `(looseCompFiveIso p q m r s).hom`. -/
theorem looseCompFiveIso_hom_eq {a' a c d b b' : D}
    (p : Loose a' a) (q : Loose a c) (m : Loose c d) (r : Loose d b) (s : Loose b b') :
    (looseCompFiveIso p q m r s).hom =
      vcomp
        (vcomp (hcomp (associator p q m) (cellId (r ⊙ s)))
          (associatorInv (p ⊙ (q ⊙ m)) r s) (Category.id_comp _) (Category.id_comp _))
        (hcomp (associator p (q ⊙ m) r) (cellId s))
        (Category.id_comp _) (Category.id_comp _) := by
  simp only [looseCompFiveIso, Iso.trans_hom, Bicategory.whiskerRightIso_hom, Iso.symm_hom,
    LooseHom.comp_def, LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerRight_def, Globular.whiskerRight_def]
  exact (PseudoDoubleCategory.vcomp_assoc
    (hcomp (associator p q m) (cellId (r ⊙ s)))
    (associatorInv (p ⊙ (q ⊙ m)) r s)
    (hcomp (associator p (q ⊙ m) r) (cellId s))
    (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 b') (f₂₃ := 𝟙 a') (g₂₃ := 𝟙 b')).symm

/-- Naturality of `(looseCompFiveIso _ _ _ _ _).hom` against five arbitrary cells. -/
theorem hcomp_vcomp_looseCompFiveIso_hom
    {a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : D}
    {p₁ : Loose a₀ a₁} {q₁ : Loose a₁ a₂} {m₁ : Loose a₂ a₃}
    {r₁ : Loose a₃ a₄} {s₁ : Loose a₄ a₅}
    {p₂ : Loose b₀ b₁} {q₂ : Loose b₁ b₂} {m₂ : Loose b₂ b₃}
    {r₂ : Loose b₃ b₄} {s₂ : Loose b₄ b₅}
    {f₀ : a₀ ⟶ b₀} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    {f₃ : a₃ ⟶ b₃} {f₄ : a₄ ⟶ b₄} {f₅ : a₅ ⟶ b₅}
    (α₁ : Cell p₁ p₂ f₀ f₁) (α₂ : Cell q₁ q₂ f₁ f₂) (α₃ : Cell m₁ m₂ f₂ f₃)
    (α₄ : Cell r₁ r₂ f₃ f₄) (α₅ : Cell s₁ s₂ f₄ f₅) :
    vcomp (hcomp (hcomp (hcomp α₁ α₂) α₃) (hcomp α₄ α₅))
        (looseCompFiveIso p₂ q₂ m₂ r₂ s₂).hom
        (Category.comp_id f₀) (Category.comp_id f₅) =
      vcomp (looseCompFiveIso p₁ q₁ m₁ r₁ s₁).hom
        (hcomp (hcomp α₁ (hcomp (hcomp α₂ α₃) α₄)) α₅)
        (Category.id_comp f₀) (Category.id_comp f₅) := by
  simp only [looseCompFiveIso_hom_eq]
  rw [← PseudoDoubleCategory.vcomp_assoc _
      (vcomp (hcomp (associator p₂ q₂ m₂) (cellId (r₂ ⊙ s₂)))
        (associatorInv (p₂ ⊙ (q₂ ⊙ m₂)) r₂ s₂) (Category.id_comp _) (Category.id_comp _)) _
      (f₁₂ := f₀) (g₁₂ := f₅) (f₂₃ := 𝟙 b₀) (g₂₃ := 𝟙 b₅),
    ← PseudoDoubleCategory.vcomp_assoc _
      (hcomp (associator p₂ q₂ m₂) (cellId (r₂ ⊙ s₂))) _
      (f₁₂ := f₀) (g₁₂ := f₅) (f₂₃ := 𝟙 b₀) (g₂₃ := 𝟙 b₅),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id f₀) (hg := Category.comp_id f₃)
      (hh := Category.comp_id f₅),
    PseudoDoubleCategory.associator_naturality α₁ α₂ α₃, PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.id_vcomp (hcomp α₄ α₅),
    PseudoDoubleCategory.interchange (hf := Category.id_comp f₀) (hg := Category.id_comp f₃)
      (hh := Category.id_comp f₅),
    PseudoDoubleCategory.vcomp_assoc _ _ (associatorInv (p₂ ⊙ (q₂ ⊙ m₂)) r₂ s₂)
      (f₂₃ := f₀) (g₂₃ := f₅),
    PseudoDoubleCategory.associatorInv_naturality (hcomp α₁ (hcomp α₂ α₃)) α₄ α₅,
    PseudoDoubleCategory.vcomp_assoc
      (hcomp (associator p₁ q₁ m₁) (cellId (r₁ ⊙ s₁))) _ _
      (f₂₃ := f₀) (g₂₃ := f₅),
    PseudoDoubleCategory.vcomp_assoc
      (associatorInv (p₁ ⊙ (q₁ ⊙ m₁)) r₁ s₁) _ _
      (f₂₃ := f₀) (g₂₃ := f₅),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id f₀) (hg := Category.comp_id f₄)
      (hh := Category.comp_id f₅),
    PseudoDoubleCategory.associator_naturality α₁ (hcomp α₂ α₃) α₄, PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.id_vcomp α₅,
    PseudoDoubleCategory.interchange (hf := Category.id_comp f₀) (hg := Category.id_comp f₄)
      (hh := Category.id_comp f₅),
    PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.vcomp_assoc (associatorInv (p₁ ⊙ (q₁ ⊙ m₁)) r₁ s₁) _ _
      (f₁₂ := 𝟙 a₀) (g₁₂ := 𝟙 a₅),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (associator p₁ q₁ m₁) (cellId (r₁ ⊙ s₁))) _ _
      (f₁₂ := 𝟙 a₀) (g₁₂ := 𝟙 a₅),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (associator p₁ q₁ m₁) (cellId (r₁ ⊙ s₁)))
      (associatorInv (p₁ ⊙ (q₁ ⊙ m₁)) r₁ s₁) _ (f₁₂ := 𝟙 a₀) (g₁₂ := 𝟙 a₅)]

/-- Naturality of `(looseCompFiveIso _ _ _ _ _).inv` against five arbitrary cells. -/
theorem hcomp_vcomp_looseCompFiveIso_inv
    {a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : D}
    {p₁ : Loose a₀ a₁} {q₁ : Loose a₁ a₂} {m₁ : Loose a₂ a₃}
    {r₁ : Loose a₃ a₄} {s₁ : Loose a₄ a₅}
    {p₂ : Loose b₀ b₁} {q₂ : Loose b₁ b₂} {m₂ : Loose b₂ b₃}
    {r₂ : Loose b₃ b₄} {s₂ : Loose b₄ b₅}
    {f₀ : a₀ ⟶ b₀} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    {f₃ : a₃ ⟶ b₃} {f₄ : a₄ ⟶ b₄} {f₅ : a₅ ⟶ b₅}
    (α₁ : Cell p₁ p₂ f₀ f₁) (α₂ : Cell q₁ q₂ f₁ f₂) (α₃ : Cell m₁ m₂ f₂ f₃)
    (α₄ : Cell r₁ r₂ f₃ f₄) (α₅ : Cell s₁ s₂ f₄ f₅) :
    vcomp (hcomp (hcomp α₁ (hcomp (hcomp α₂ α₃) α₄)) α₅)
        (looseCompFiveIso p₂ q₂ m₂ r₂ s₂).inv
        (Category.comp_id f₀) (Category.comp_id f₅) =
      vcomp (looseCompFiveIso p₁ q₁ m₁ r₁ s₁).inv
        (hcomp (hcomp (hcomp α₁ α₂) α₃) (hcomp α₄ α₅))
        (Category.id_comp f₀) (Category.id_comp f₅) := by
  have h1 : vcomp (looseCompFiveIso p₁ q₁ m₁ r₁ s₁).inv (looseCompFiveIso p₁ q₁ m₁ r₁ s₁).hom
      (Category.id_comp _) (Category.id_comp _) = cellId _ := by
    simpa only [LooseHom.comp_def, LooseHom.id_def] using
      (looseCompFiveIso p₁ q₁ m₁ r₁ s₁).inv_hom_id
  have h2 : vcomp (looseCompFiveIso p₂ q₂ m₂ r₂ s₂).hom (looseCompFiveIso p₂ q₂ m₂ r₂ s₂).inv
      (Category.id_comp _) (Category.id_comp _) = cellId _ := by
    simpa only [LooseHom.comp_def, LooseHom.id_def] using
      (looseCompFiveIso p₂ q₂ m₂ r₂ s₂).hom_inv_id
  calc
    vcomp (hcomp (hcomp α₁ (hcomp (hcomp α₂ α₃) α₄)) α₅)
        (looseCompFiveIso p₂ q₂ m₂ r₂ s₂).inv (Category.comp_id f₀) (Category.comp_id f₅)
      = vcomp (looseCompFiveIso p₁ q₁ m₁ r₁ s₁).inv
          (vcomp (looseCompFiveIso p₁ q₁ m₁ r₁ s₁).hom
            (vcomp (hcomp (hcomp α₁ (hcomp (hcomp α₂ α₃) α₄)) α₅)
              (looseCompFiveIso p₂ q₂ m₂ r₂ s₂).inv (Category.comp_id f₀) (Category.comp_id f₅))
            (Category.id_comp f₀) (Category.id_comp f₅))
          (Category.id_comp f₀) (Category.id_comp f₅) := by
        rw [← PseudoDoubleCategory.vcomp_assoc _ (looseCompFiveIso p₁ q₁ m₁ r₁ s₁).hom _
            (f₁₂ := 𝟙 a₀) (g₁₂ := 𝟙 a₅), h1, PseudoDoubleCategory.id_vcomp]
    _ = vcomp (looseCompFiveIso p₁ q₁ m₁ r₁ s₁).inv
          (vcomp (hcomp (hcomp (hcomp α₁ α₂) α₃) (hcomp α₄ α₅))
            (vcomp (looseCompFiveIso p₂ q₂ m₂ r₂ s₂).hom (looseCompFiveIso p₂ q₂ m₂ r₂ s₂).inv
              (Category.id_comp _) (Category.id_comp _))
            (Category.comp_id f₀) (Category.comp_id f₅))
          (Category.id_comp f₀) (Category.id_comp f₅) := by
        rw [← PseudoDoubleCategory.vcomp_assoc (looseCompFiveIso p₁ q₁ m₁ r₁ s₁).hom _ _
            (f₁₂ := f₀) (g₁₂ := f₅),
          ← hcomp_vcomp_looseCompFiveIso_hom α₁ α₂ α₃ α₄ α₅,
          PseudoDoubleCategory.vcomp_assoc _ (looseCompFiveIso p₂ q₂ m₂ r₂ s₂).hom _
            (f₂₃ := 𝟙 b₀) (g₂₃ := 𝟙 b₅)]
    _ = _ := by rw [h2, PseudoDoubleCategory.vcomp_id]

private theorem unitors_vcomp_looseCompFiveIso_inv {a' a b b' : D}
    (l : Loose a' a) (m : Loose a b) (r : Loose b b') :
    vcomp
        (vcomp (leftUnitorInv ((l ⊙ m) ⊙ r)) (rightUnitorInv (looseId a' ⊙ ((l ⊙ m) ⊙ r)))
          (Category.id_comp (𝟙 a')) (Category.id_comp (𝟙 b')))
        (looseCompFiveIso (looseId a') l m r (looseId b')).inv
        (Category.id_comp (𝟙 a')) (Category.id_comp (𝟙 b')) =
      hcomp (hcomp (leftUnitorInv l) (cellId m)) (rightUnitorInv r) := by
  let a₀ : LooseBicat D := ⟨a'⟩; let a₁ : LooseBicat D := ⟨a⟩
  let b₁ : LooseBicat D := ⟨b⟩; let b₀ : LooseBicat D := ⟨b'⟩
  let l' : a₀ ⟶ a₁ := l; let m' : a₁ ⟶ b₁ := m; let r' : b₁ ⟶ b₀ := r
  have hbicat :
      ((λ_ ((l' ≫ m') ≫ r')).inv ≫ (ρ_ (𝟙 a₀ ≫ ((l' ≫ m') ≫ r'))).inv) ≫
          (((α_ (𝟙 a₀) (l' ≫ m') r').inv ▷ 𝟙 b₀ ≫
            (α_ (𝟙 a₀ ≫ (l' ≫ m')) r' (𝟙 b₀)).hom) ≫
            (α_ (𝟙 a₀) l' m').inv ▷ (r' ≫ 𝟙 b₀)) =
        ((λ_ l').inv ▷ m') ▷ r' ≫ ((𝟙 a₀ ≫ l') ≫ m') ◁ (ρ_ r').inv := by
    bicategory
  have hlhs :
      hcomp (hcomp (leftUnitorInv l) (cellId m)) (rightUnitorInv r) =
        vcomp (hcomp (hcomp (leftUnitorInv l) (cellId m)) (cellId r))
          (hcomp (cellId ((looseId a' ⊙ l) ⊙ m)) (rightUnitorInv r))
          (Category.id_comp (𝟙 a')) (Category.id_comp (𝟙 b')) := by
    rw [← PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 a'))
        (hg := Category.id_comp (𝟙 b)) (hh := Category.id_comp (𝟙 b')),
      PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]
  rw [hlhs]
  simp only [looseCompFiveIso, Iso.trans_inv, Bicategory.whiskerRightIso_inv, Iso.symm_inv,
    LooseHom.comp_def, LooseBicat.hom_comp_def,
    LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def,
    a₀, a₁, b₁, b₀, l', m', r'] at hbicat ⊢
  exact hbicat

private theorem looseCompFiveIso_hom_vcomp_unitors {c a b d : D}
    (l : Loose c a) (m : Loose a b) (r : Loose b d) :
    vcomp (looseCompFiveIso (looseId c) l m r (looseId d)).hom
        (vcomp (rightUnitor (looseId c ⊙ ((l ⊙ m) ⊙ r))) (leftUnitor ((l ⊙ m) ⊙ r))
          (Category.id_comp (𝟙 c)) (Category.id_comp (𝟙 d)))
        (Category.id_comp (𝟙 c)) (Category.id_comp (𝟙 d)) =
      hcomp (hcomp (leftUnitor l) (cellId m)) (rightUnitor r) := by
  let c₀ : LooseBicat D := ⟨c⟩; let a₀ : LooseBicat D := ⟨a⟩
  let b₀ : LooseBicat D := ⟨b⟩; let d₀ : LooseBicat D := ⟨d⟩
  let l' : c₀ ⟶ a₀ := l; let m' : a₀ ⟶ b₀ := m; let r' : b₀ ⟶ d₀ := r
  have hbicat :
      ((α_ (𝟙 c₀) l' m').hom ▷ (r' ≫ 𝟙 d₀) ≫
          ((α_ (𝟙 c₀ ≫ (l' ≫ m')) r' (𝟙 d₀)).inv ≫
          (α_ (𝟙 c₀) (l' ≫ m') r').hom ▷ 𝟙 d₀)) ≫
        ((ρ_ (𝟙 c₀ ≫ ((l' ≫ m') ≫ r'))).hom ≫ (λ_ ((l' ≫ m') ≫ r')).hom) =
        ((λ_ l').hom ▷ m') ▷ (r' ≫ 𝟙 d₀) ≫ (l' ≫ m') ◁ (ρ_ r').hom := by
    bicategory
  have hlhs :
      hcomp (hcomp (leftUnitor l) (cellId m)) (rightUnitor r) =
        vcomp (hcomp (hcomp (leftUnitor l) (cellId m)) (cellId (r ⊙ looseId d)))
          (hcomp (cellId (l ⊙ m)) (rightUnitor r))
          (Category.id_comp (𝟙 c)) (Category.id_comp (𝟙 d)) := by
    rw [← PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 c))
        (hg := Category.id_comp (𝟙 b)) (hh := Category.id_comp (𝟙 d)),
      PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]
  rw [hlhs]
  simp only [looseCompFiveIso, Iso.trans_hom, Bicategory.whiskerRightIso_hom, Iso.symm_hom,
    LooseHom.comp_def, LooseBicat.hom_comp_def,
    LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_hom,
    LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def,
    c₀, a₀, b₀, d₀, l', m', r'] at hbicat ⊢
  exact hbicat

/-- Composing a two-sided extension cell on `(l ⊙ m) ⊙ r` with the inverse five-fold
reassociation isomorphism splits it into the loose composite of a left conjoint extension cell,
`cellId m`, and a right companion extension cell. -/
theorem Extension.ofConjointCompanion_cell_vcomp_looseCompFiveIso_inv
    {a' a b b' c d : D} {f : a' ⟶ c} {g : b' ⟶ d}
    (F' : Conjoint f) (l : Loose a' a) (m : Loose a b) (r : Loose b b') (G : Companion g) :
    vcomp (Extension.ofConjointCompanion F' ((l ⊙ m) ⊙ r) G).cell
        (looseCompFiveIso F'.loose l m r G.loose).inv
        (Category.comp_id f) (Category.comp_id g) =
      hcomp (hcomp (Extension.ofConjointLeft F' l).cell (cellId m))
        (Extension.ofCompanionRight r G).cell := by
  suffices hcell :
      vcomp
          (vcomp
            (vcomp (leftUnitorInv ((l ⊙ m) ⊙ r)) (rightUnitorInv (looseId a' ⊙ ((l ⊙ m) ⊙ r)))
              (Category.id_comp (𝟙 a')) (Category.id_comp (𝟙 b')))
            (hcomp (hcomp F'.unit (cellId ((l ⊙ m) ⊙ r))) G.unit)
            (Category.id_comp f) (Category.id_comp g))
          (looseCompFiveIso F'.loose l m r G.loose).inv
          (Category.comp_id f) (Category.comp_id g) =
        hcomp (hcomp (Extension.ofConjointLeft F' l).cell (cellId m))
          (Extension.ofCompanionRight r G).cell by
    rw [Extension.ofConjointCompanion_cell_eq]
    exact hcell
  rw [PseudoDoubleCategory.vcomp_assoc _ (hcomp (hcomp F'.unit (cellId ((l ⊙ m) ⊙ r))) G.unit) _
      (f₂₃ := f) (g₂₃ := g),
    ← PseudoDoubleCategory.hcomp_cellId (l ⊙ m) r,
    ← PseudoDoubleCategory.hcomp_cellId l m,
    hcomp_vcomp_looseCompFiveIso_inv F'.unit (cellId l) (cellId m) (cellId r) G.unit,
    ← PseudoDoubleCategory.vcomp_assoc _ (looseCompFiveIso (looseId a') l m r (looseId b')).inv _
      (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 b'),
    unitors_vcomp_looseCompFiveIso_inv l m r,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 b))
      (hh := Category.id_comp g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 a))
      (hh := Category.id_comp (𝟙 b)),
    PseudoDoubleCategory.id_vcomp,
    ← Extension.ofConjointLeft_cell, ← Extension.ofCompanionRight_cell]
  -- `ofConjointLeft_loose` and `ofCompanionRight_loose` are `@[expose]` defeq.
  rfl

/-- Composing the five-fold reassociation isomorphism with a two-sided restriction cell on
`(l ⊙ m) ⊙ r` splits it into the loose composite of a left companion restriction cell,
`cellId m`, and a right conjoint restriction cell. -/
theorem Restriction.looseCompFiveIso_hom_vcomp_ofCompanionConjoint_cell
    {a' a b b' c d : D} {u : a' ⟶ c} {v : b' ⟶ d}
    (U : Companion u) (l : Loose c a) (m : Loose a b) (r : Loose b d) (V' : Conjoint v) :
    vcomp (looseCompFiveIso U.loose l m r V'.loose).hom
        (Restriction.ofCompanionConjoint U ((l ⊙ m) ⊙ r) V').cell
        (Category.id_comp u) (Category.id_comp v) =
      hcomp (hcomp (Restriction.ofCompanionLeft U l).cell (cellId m))
        (Restriction.ofConjointRight r V').cell := by
  suffices hcell :
      vcomp (looseCompFiveIso U.loose l m r V'.loose).hom
          (vcomp
            (vcomp (hcomp (hcomp U.counit (cellId ((l ⊙ m) ⊙ r))) V'.counit)
              (rightUnitor (looseId c ⊙ ((l ⊙ m) ⊙ r))) (Category.comp_id u) (Category.comp_id v))
            (leftUnitor ((l ⊙ m) ⊙ r)) (Category.comp_id u) (Category.comp_id v))
          (Category.id_comp u) (Category.id_comp v) =
        hcomp (hcomp (Restriction.ofCompanionLeft U l).cell (cellId m))
          (Restriction.ofConjointRight r V').cell by
    rw [Restriction.ofCompanionConjoint_cell_eq]
    exact hcell
  rw [PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp U.counit (cellId ((l ⊙ m) ⊙ r))) V'.counit) _ _
      (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 d),
    ← PseudoDoubleCategory.vcomp_assoc (looseCompFiveIso U.loose l m r V'.loose).hom _ _
      (f₁₂ := u) (g₁₂ := v),
    ← PseudoDoubleCategory.hcomp_cellId (l ⊙ m) r,
    ← PseudoDoubleCategory.hcomp_cellId l m,
    ← hcomp_vcomp_looseCompFiveIso_hom U.counit (cellId l) (cellId m) (cellId r) V'.counit,
    PseudoDoubleCategory.vcomp_assoc _ (looseCompFiveIso (looseId c) l m r (looseId d)).hom _
      (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 d),
    looseCompFiveIso_hom_vcomp_unitors l m r,
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id u) (hg := Category.comp_id (𝟙 b))
      (hh := Category.comp_id v),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id u) (hg := Category.comp_id (𝟙 a))
      (hh := Category.comp_id (𝟙 b)),
    PseudoDoubleCategory.vcomp_id,
    ← Restriction.ofCompanionLeft_cell, ← Restriction.ofConjointRight_cell]
  -- `ofCompanionLeft_loose` and `ofConjointRight_loose` are `@[expose]` defeq.
  rfl

private def compReassocIso {a' a c b' b d : D}
    {x : Loose a' c} {p : Loose a' a} {q : Loose a c}
    {y : Loose d b'} {r : Loose d b} {s : Loose b b'}
    (e₁ : Iso (C := LooseHom a' c) x (p ⊙ q))
    (e₂ : Iso (C := LooseHom d b') y (r ⊙ s))
    (m : Loose c d) :
    Iso (C := LooseHom a' b') ((x ⊙ m) ⊙ y) ((p ⊙ ((q ⊙ m) ⊙ r)) ⊙ s) :=
  let p' : (⟨a'⟩ : LooseBicat D) ⟶ ⟨a⟩ := p
  let q' : (⟨a⟩ : LooseBicat D) ⟶ ⟨c⟩ := q
  let m' : (⟨c⟩ : LooseBicat D) ⟶ ⟨d⟩ := m
  ((e₁ ▷ᵢ m') ▷ᵢ y) ≪≫
    (((p' ≫ q') ≫ m') ◁ᵢ e₂) ≪≫
    looseCompFiveIso p q m r s

/-- Explicit isomorphism in `LooseBicat D` comparing `(HF.loose ⊙ n) ⊙ KG.loose` with the
iterated restriction `(H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose)) ⊙ K.loose`. -/
def Restriction.compOfCompanionConjointIso {a' a c b' b d : D} {h : a' ⟶ a} {f : a ⟶ c}
    {k : b' ⟶ b} {g : b ⟶ d} (HF : Companion (h ≫ f)) (H : Companion h) (F : Companion f)
    (KG : Conjoint (k ≫ g)) (K : Conjoint k) (G : Conjoint g) (n : Loose c d) :
    Iso (C := LooseHom a' b') ((HF.loose ⊙ n) ⊙ KG.loose)
      ((H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose)) ⊙ K.loose) :=
  compReassocIso (HF.compIso H F) (KG.compIso K G) n

/-- Precomposing the restriction cell of `(H.comp F, K.comp G)` with `HF.compIso H F` and
`KG.compIso K G` recovers the restriction cell of `(HF, KG)`. -/
private theorem compIso_hcomp_vcomp_ofCompanionConjoint_cell {a' a c b' b d : D} {h : a' ⟶ a}
    {f : a ⟶ c} {k : b' ⟶ b} {g : b ⟶ d} (HF : Companion (h ≫ f)) (H : Companion h)
    (F : Companion f) (KG : Conjoint (k ≫ g)) (K : Conjoint k) (G : Conjoint g) (n : Loose c d) :
    vcomp (hcomp (hcomp (HF.compIso H F).hom (cellId n)) (KG.compIso K G).hom)
        (Restriction.ofCompanionConjoint (H.comp F) n (K.comp G)).cell
        (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
      (Restriction.ofCompanionConjoint HF n KG).cell := by
  let φH : Cell HF.loose (H.comp F).loose (𝟙 a') (𝟙 c) := (HF.uniqueUpToIso (H.comp F)).hom
  let φK : Cell KG.loose (K.comp G).loose (𝟙 d) (𝟙 b') := (KG.uniqueUpToIso (K.comp G)).hom
  have hinner :
      vcomp (hcomp (hcomp φH (cellId n)) φK)
        (vcomp
          (vcomp (hcomp (hcomp (H.comp F).counit (cellId n)) (K.comp G).counit)
            (rightUnitor (looseId c ⊙ n)) (Category.comp_id (h ≫ f)) (Category.comp_id (k ≫ g)))
          (leftUnitor n) (Category.comp_id (h ≫ f)) (Category.comp_id (k ≫ g)))
        (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
      vcomp
        (vcomp (hcomp (hcomp HF.counit (cellId n)) KG.counit)
          (rightUnitor (looseId c ⊙ n)) (Category.comp_id (h ≫ f)) (Category.comp_id (k ≫ g)))
        (leftUnitor n) (Category.comp_id (h ≫ f)) (Category.comp_id (k ≫ g)) := by
    rw [← PseudoDoubleCategory.vcomp_assoc _ _ (leftUnitor n)
        (f₁₂ := h ≫ f) (g₁₂ := k ≫ g) (f₂₃ := h ≫ f) (g₂₃ := k ≫ g),
      ← PseudoDoubleCategory.vcomp_assoc _ (hcomp (hcomp (H.comp F).counit (cellId n))
          (K.comp G).counit)
        (rightUnitor (looseId c ⊙ n)) (f₁₂ := h ≫ f) (g₁₂ := k ≫ g),
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp (h ≫ f))
        (hg := Category.id_comp (𝟙 d)) (hh := Category.id_comp (k ≫ g)),
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp (h ≫ f))
        (hg := Category.id_comp (𝟙 c)) (hh := Category.id_comp (𝟙 d)),
      Companion.uniqueUpToIso_hom_vcomp_counit, Conjoint.uniqueUpToIso_hom_vcomp_counit,
      PseudoDoubleCategory.id_vcomp]
  have h0 :
      vcomp (hcomp (hcomp (HF.compIso H F).hom (cellId n)) (KG.compIso K G).hom)
          (Restriction.ofCompanionConjoint (H.comp F) n (K.comp G)).cell
          (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
        vcomp (hcomp (hcomp φH (cellId n)) φK)
          (vcomp
            (vcomp (hcomp (hcomp (H.comp F).counit (cellId n)) (K.comp G).counit)
              (rightUnitor (looseId c ⊙ n)) (Category.comp_id (h ≫ f))
              (Category.comp_id (k ≫ g)))
            (leftUnitor n) (Category.comp_id (h ≫ f)) (Category.comp_id (k ≫ g)))
          (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) := by
    rw [Companion.compIso_hom, Conjoint.compIso_hom]
    exact congrArg (fun z => vcomp _ z (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)))
      (Restriction.ofCompanionConjoint_cell_eq (H.comp F) n (K.comp G))
  exact h0.trans (hinner.trans (Restriction.ofCompanionConjoint_cell_eq HF n KG).symm)

/-- Slide `associator H.loose (F.loose ⊙ n) G.loose ▷ K.loose` past the outer right
restriction along `K` and regroup `ofCompanionLeft H` with `ofConjointRight G`. -/
private theorem associator_whiskerRight_vcomp_ofConjointRight_slide {a' a c b' b d : D}
    {h : a' ⟶ a} {f : a ⟶ c} {k : b' ⟶ b} {g : b ⟶ d} (H : Companion h) (F : Companion f)
    (K : Conjoint k) (G : Conjoint g) (n : Loose c d) :
    vcomp (hcomp (associator H.loose (F.loose ⊙ n) G.loose) (cellId K.loose))
        (vcomp (Restriction.ofConjointRight (H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose)) K).cell
          (vcomp (Restriction.ofCompanionLeft H ((F.loose ⊙ n) ⊙ G.loose)).cell
            (vcomp (Restriction.ofConjointRight (F.loose ⊙ n) G).cell
              (Restriction.ofCompanionLeft F n).cell (Category.id_comp f) (Category.comp_id g))
            rfl (Category.id_comp g))
          (Category.id_comp (h ≫ f)) rfl)
        (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
      vcomp (Restriction.ofConjointRight ((H.loose ⊙ (F.loose ⊙ n)) ⊙ G.loose) K).cell
        (vcomp (associator H.loose (F.loose ⊙ n) G.loose)
          (vcomp
            (vcomp (Restriction.ofCompanionLeft H ((F.loose ⊙ n) ⊙ G.loose)).cell
              (Restriction.ofConjointRight (F.loose ⊙ n) G).cell
              (Category.comp_id h) (Category.id_comp g))
            (Restriction.ofCompanionLeft F n).cell rfl (Category.comp_id g))
          (Category.id_comp (h ≫ f)) (Category.id_comp g))
        (Category.id_comp (h ≫ f)) rfl := by
  let cH := (Restriction.ofCompanionLeft H ((F.loose ⊙ n) ⊙ G.loose)).cell
  let cG := (Restriction.ofConjointRight (F.loose ⊙ n) G).cell
  let cF := (Restriction.ofCompanionLeft F n).cell
  let cK' := (Restriction.ofConjointRight ((H.loose ⊙ (F.loose ⊙ n)) ⊙ G.loose) K).cell
  let α := associator H.loose (F.loose ⊙ n) G.loose
  let mid := vcomp cH (vcomp cG cF (Category.id_comp f) (Category.comp_id g))
    rfl (Category.id_comp g)
  have step4 :
      vcomp cK' (vcomp α mid (Category.id_comp (h ≫ f)) (Category.id_comp g))
          (Category.id_comp (h ≫ f)) rfl =
        vcomp cK' (vcomp α (vcomp (vcomp cH cG (Category.comp_id h) (Category.id_comp g))
            cF rfl (Category.comp_id g)) (Category.id_comp (h ≫ f)) (Category.id_comp g))
          (Category.id_comp (h ≫ f)) rfl :=
    congrArg
      (fun z : Cell ((H.loose ⊙ (F.loose ⊙ n)) ⊙ G.loose) n (h ≫ f) g =>
        vcomp cK' z (Category.id_comp (h ≫ f)) rfl)
      (congrArg (fun z : Cell (H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose)) n (h ≫ f) g =>
          vcomp α z (Category.id_comp (h ≫ f)) (Category.id_comp g))
        (PseudoDoubleCategory.vcomp_assoc cH cG cF (f₁₂ := h) (g₁₂ := g)).symm)
  exact (Restriction.hcomp_vcomp_ofConjointRight_cell_vcomp α K mid rfl).trans step4

/-- Reorder the iterated restriction cell so both right restrictions (`K`, then `G`) precede
both left restrictions (`H`, then `F`), absorbing `associator H (F ⊙ n) G ▷ K`. -/
private theorem associator_whiskerRight_vcomp_iterated_ofConjointRight_ofCompanionLeft
    {a' a c b' b d : D} {h : a' ⟶ a} {f : a ⟶ c} {k : b' ⟶ b} {g : b ⟶ d} (H : Companion h)
    (F : Companion f) (K : Conjoint k) (G : Conjoint g) (n : Loose c d) :
    vcomp (hcomp (associator H.loose (F.loose ⊙ n) G.loose) (cellId K.loose))
        (vcomp (Restriction.ofConjointRight (H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose)) K).cell
          (vcomp (Restriction.ofCompanionLeft H ((F.loose ⊙ n) ⊙ G.loose)).cell
            (vcomp (Restriction.ofConjointRight (F.loose ⊙ n) G).cell
              (Restriction.ofCompanionLeft F n).cell (Category.id_comp f) (Category.comp_id g))
            rfl (Category.id_comp g))
          (Category.id_comp (h ≫ f)) rfl)
        (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
      vcomp (Restriction.ofConjointRight ((H.loose ⊙ (F.loose ⊙ n)) ⊙ G.loose) K).cell
        (vcomp (Restriction.ofConjointRight (H.loose ⊙ (F.loose ⊙ n)) G).cell
          (vcomp (Restriction.ofCompanionLeft H (F.loose ⊙ n)).cell
            (Restriction.ofCompanionLeft F n).cell rfl (Category.id_comp (𝟙 d)))
          (Category.id_comp (h ≫ f)) (Category.comp_id g))
        (Category.id_comp (h ≫ f)) rfl := by
  -- Slide `associator` past `ofConjointRight ... K`, then swap `ofCompanionLeft H` past
  -- `ofConjointRight ... G` via
  -- `Restriction.associator_vcomp_ofCompanionLeft_cell_vcomp_ofConjointRight_cell`.
  have hswap :
      vcomp (associator H.loose (F.loose ⊙ n) G.loose)
          (vcomp
            (vcomp (Restriction.ofCompanionLeft H ((F.loose ⊙ n) ⊙ G.loose)).cell
              (Restriction.ofConjointRight (F.loose ⊙ n) G).cell
              (Category.comp_id h) (Category.id_comp g))
            (Restriction.ofCompanionLeft F n).cell rfl (Category.comp_id g))
          (Category.id_comp (h ≫ f)) (Category.id_comp g) =
        vcomp (Restriction.ofConjointRight (H.loose ⊙ (F.loose ⊙ n)) G).cell
          (vcomp (Restriction.ofCompanionLeft H (F.loose ⊙ n)).cell
            (Restriction.ofCompanionLeft F n).cell rfl (Category.id_comp (𝟙 d)))
          (Category.id_comp (h ≫ f)) (Category.comp_id g) := by
    refine (PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := h) (g₁₂ := g)).symm.trans ?_
    refine (congrArg (fun z : Cell ((H.loose ⊙ (F.loose ⊙ n)) ⊙ G.loose) (F.loose ⊙ n) h g =>
        vcomp z (Restriction.ofCompanionLeft F n).cell rfl (Category.comp_id g))
      (Restriction.associator_vcomp_ofCompanionLeft_cell_vcomp_ofConjointRight_cell
        H (F.loose ⊙ n) G)).trans ?_
    exact PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := h) (g₁₂ := g) (f₂₃ := h ≫ f) (g₂₃ := 𝟙 d)
  exact (associator_whiskerRight_vcomp_ofConjointRight_slide H F K G n).trans
    (congrArg (fun z : Cell ((H.loose ⊙ (F.loose ⊙ n)) ⊙ G.loose) n (h ≫ f) g =>
      vcomp (Restriction.ofConjointRight ((H.loose ⊙ (F.loose ⊙ n)) ⊙ G.loose) K).cell
        z (Category.id_comp (h ≫ f)) rfl) hswap)

/-- Combine the adjacent right restrictions along `K` and `G` into
`ofConjointRight ... (K.comp G)` ahead of the left-restriction tail. -/
private theorem associatorInv_vcomp_ofConjointRight_comp_tail {a' a c b' b d : D} {h : a' ⟶ a}
    {f : a ⟶ c} {k : b' ⟶ b} {g : b ⟶ d} (H : Companion h) (F : Companion f)
    (K : Conjoint k) (G : Conjoint g) (n : Loose c d) :
    vcomp (associatorInv (H.loose ⊙ (F.loose ⊙ n)) G.loose K.loose)
        (vcomp (Restriction.ofConjointRight ((H.loose ⊙ (F.loose ⊙ n)) ⊙ G.loose) K).cell
          (vcomp (Restriction.ofConjointRight (H.loose ⊙ (F.loose ⊙ n)) G).cell
            (vcomp (Restriction.ofCompanionLeft H (F.loose ⊙ n)).cell
              (Restriction.ofCompanionLeft F n).cell rfl (Category.id_comp (𝟙 d)))
            (Category.id_comp (h ≫ f)) (Category.comp_id g))
          (Category.id_comp (h ≫ f)) rfl)
        (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
      vcomp (Restriction.ofConjointRight (H.loose ⊙ (F.loose ⊙ n)) (K.comp G)).cell
        (vcomp (Restriction.ofCompanionLeft H (F.loose ⊙ n)).cell
          (Restriction.ofCompanionLeft F n).cell rfl (Category.id_comp (𝟙 d)))
        (Category.id_comp (h ≫ f)) (Category.comp_id (k ≫ g)) := by
  let tail := vcomp (Restriction.ofCompanionLeft H (F.loose ⊙ n)).cell
    (Restriction.ofCompanionLeft F n).cell rfl (Category.id_comp (𝟙 d))
  let cK := (Restriction.ofConjointRight ((H.loose ⊙ (F.loose ⊙ n)) ⊙ G.loose) K).cell
  let cG := (Restriction.ofConjointRight (H.loose ⊙ (F.loose ⊙ n)) G).cell
  let αinv := associatorInv (H.loose ⊙ (F.loose ⊙ n)) G.loose K.loose
  have s2 :
      vcomp cK (vcomp cG tail (Category.id_comp (h ≫ f)) (Category.comp_id g))
          (Category.id_comp (h ≫ f)) rfl =
        vcomp (vcomp cK cG (Category.id_comp (𝟙 a')) rfl) tail
          (Category.id_comp (h ≫ f)) (Category.comp_id (k ≫ g)) :=
    (PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := 𝟙 a') (g₁₂ := k ≫ g)
      (f₂₃ := h ≫ f) (g₂₃ := g)).symm
  have s3 :
      vcomp αinv (vcomp (vcomp cK cG (Category.id_comp (𝟙 a')) rfl) tail
            (Category.id_comp (h ≫ f)) (Category.comp_id (k ≫ g)))
          (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
        vcomp (vcomp αinv (vcomp cK cG (Category.id_comp (𝟙 a')) rfl)
            (Category.id_comp (𝟙 a')) (Category.id_comp (k ≫ g)))
          tail (Category.id_comp (h ≫ f)) (Category.comp_id (k ≫ g)) :=
    (PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := 𝟙 a') (g₁₂ := k ≫ g)
      (f₂₃ := h ≫ f) (g₂₃ := k ≫ g)).symm
  have s4 := congrArg
    (fun z : Cell ((H.loose ⊙ (F.loose ⊙ n)) ⊙ (K.comp G).loose) (H.loose ⊙ (F.loose ⊙ n))
        (𝟙 a') (k ≫ g) =>
      vcomp z tail (Category.id_comp (h ≫ f)) (Category.comp_id (k ≫ g)))
    (associatorInv_vcomp_ofConjointRight_comp (H.loose ⊙ (F.loose ⊙ n)) K G)
  have s23 := congrArg
    (fun z : Cell (((H.loose ⊙ (F.loose ⊙ n)) ⊙ G.loose) ⊙ K.loose) n (h ≫ f) (k ≫ g) =>
      vcomp αinv z (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g))) s2
  exact s23.trans (s3.trans s4)

/-- Reassociate `associator H F n ▷ (G ⊙ K)` with `associatorInv` and merge the right
restrictions along `K` and `G` into `ofConjointRight ... (K.comp G)`. -/
private theorem associator_vcomp_associatorInv_merge_conjoints {a' a c b' b d : D} {h : a' ⟶ a}
    {f : a ⟶ c} {k : b' ⟶ b} {g : b ⟶ d} (H : Companion h) (F : Companion f)
    (K : Conjoint k) (G : Conjoint g) (n : Loose c d) :
    vcomp
        (vcomp (hcomp (associator H.loose F.loose n) (cellId (G.loose ⊙ K.loose)))
          (associatorInv (H.loose ⊙ (F.loose ⊙ n)) G.loose K.loose)
          (Category.id_comp _) (Category.id_comp _))
        (vcomp (Restriction.ofConjointRight ((H.loose ⊙ (F.loose ⊙ n)) ⊙ G.loose) K).cell
          (vcomp (Restriction.ofConjointRight (H.loose ⊙ (F.loose ⊙ n)) G).cell
            (vcomp (Restriction.ofCompanionLeft H (F.loose ⊙ n)).cell
              (Restriction.ofCompanionLeft F n).cell rfl (Category.id_comp (𝟙 d)))
            (Category.id_comp (h ≫ f)) (Category.comp_id g))
          (Category.id_comp (h ≫ f)) rfl)
        (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
      vcomp (hcomp (associator H.loose F.loose n) (cellId (K.comp G).loose))
        (vcomp (Restriction.ofConjointRight (H.loose ⊙ (F.loose ⊙ n)) (K.comp G)).cell
          (vcomp (Restriction.ofCompanionLeft H (F.loose ⊙ n)).cell
            (Restriction.ofCompanionLeft F n).cell rfl (Category.id_comp (𝟙 d)))
          (Category.id_comp (h ≫ f)) (Category.comp_id (k ≫ g)))
        (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) := by
  let α := associator H.loose F.loose n
  let tail := vcomp (Restriction.ofCompanionLeft H (F.loose ⊙ n)).cell
    (Restriction.ofCompanionLeft F n).cell rfl (Category.id_comp (𝟙 d))
  have s1 := PseudoDoubleCategory.vcomp_assoc
    (hcomp α (cellId (G.loose ⊙ K.loose)))
    (associatorInv (H.loose ⊙ (F.loose ⊙ n)) G.loose K.loose)
    (vcomp (Restriction.ofConjointRight ((H.loose ⊙ (F.loose ⊙ n)) ⊙ G.loose) K).cell
      (vcomp (Restriction.ofConjointRight (H.loose ⊙ (F.loose ⊙ n)) G).cell
        tail (Category.id_comp (h ≫ f)) (Category.comp_id g))
      (Category.id_comp (h ≫ f)) rfl)
    (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 b') (f₂₃ := h ≫ f) (g₂₃ := k ≫ g)
    (f₁₂₃ := h ≫ f) (g₁₂₃ := k ≫ g)
  have h1 := s1.trans (congrArg (fun z :
      Cell ((H.loose ⊙ (F.loose ⊙ n)) ⊙ (G.loose ⊙ K.loose)) n (h ≫ f) (k ≫ g) =>
      vcomp (hcomp α (cellId (G.loose ⊙ K.loose))) z
        (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)))
    (associatorInv_vcomp_ofConjointRight_comp_tail H F K G n))
  simp only [Conjoint.comp_loose]
  exact h1

/-- Merge the grouped right restrictions `(K, G)` and left restrictions `(H, F)` under the
associators into `(Restriction.ofCompanionConjoint (H.comp F) n (K.comp G)).cell`. -/
private theorem associator_vcomp_associatorInv_merge_companion_conjoint
    {a' a c b' b d : D} {h : a' ⟶ a} {f : a ⟶ c} {k : b' ⟶ b} {g : b ⟶ d} (H : Companion h)
    (F : Companion f) (K : Conjoint k) (G : Conjoint g) (n : Loose c d) :
    vcomp
        (vcomp (hcomp (associator H.loose F.loose n) (cellId (G.loose ⊙ K.loose)))
          (associatorInv (H.loose ⊙ (F.loose ⊙ n)) G.loose K.loose)
          (Category.id_comp _) (Category.id_comp _))
        (vcomp (Restriction.ofConjointRight ((H.loose ⊙ (F.loose ⊙ n)) ⊙ G.loose) K).cell
          (vcomp (Restriction.ofConjointRight (H.loose ⊙ (F.loose ⊙ n)) G).cell
            (vcomp (Restriction.ofCompanionLeft H (F.loose ⊙ n)).cell
              (Restriction.ofCompanionLeft F n).cell rfl (Category.id_comp (𝟙 d)))
            (Category.id_comp (h ≫ f)) (Category.comp_id g))
          (Category.id_comp (h ≫ f)) rfl)
        (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
      (Restriction.ofCompanionConjoint (H.comp F) n (K.comp G)).cell := by
  have h1 :
      vcomp (Restriction.ofConjointRight ((H.loose ⊙ F.loose) ⊙ n) (K.comp G)).cell
          (vcomp (associator H.loose F.loose n)
            (vcomp (Restriction.ofCompanionLeft H (F.loose ⊙ n)).cell
              (Restriction.ofCompanionLeft F n).cell rfl (Category.id_comp (𝟙 d)))
            (Category.id_comp (h ≫ f)) (Category.id_comp (𝟙 d)))
          (Category.id_comp (h ≫ f)) (Category.comp_id (k ≫ g)) =
        (Restriction.ofCompanionConjoint (H.comp F) n (K.comp G)).cell := by
    rw [Restriction.ofCompanionConjoint_cell]
    exact congrArg (fun z : Cell ((H.loose ⊙ F.loose) ⊙ n) n (h ≫ f) (𝟙 d) =>
        vcomp (Restriction.ofConjointRight ((H.loose ⊙ F.loose) ⊙ n) (K.comp G)).cell z
          (Category.id_comp (h ≫ f)) (Category.comp_id (k ≫ g)))
      (associator_vcomp_ofCompanionLeft_comp H F n)
  exact (associator_vcomp_associatorInv_merge_conjoints H F K G n).trans
    ((Restriction.hcomp_vcomp_ofConjointRight_cell_vcomp (associator H.loose F.loose n)
      (K.comp G) (vcomp (Restriction.ofCompanionLeft H (F.loose ⊙ n)).cell
        (Restriction.ofCompanionLeft F n).cell rfl (Category.id_comp (𝟙 d)))
      (Category.comp_id (k ≫ g))).trans h1)

/-- Cell-level expansion of `(Restriction.compOfCompanionConjointIso HF H F KG K G n).hom`
grouped into the `compIso` factor and the associator stages. -/
private theorem restrictCompExplicitIso_hom_eq {a' a c b' b d : D} {h : a' ⟶ a} {f : a ⟶ c}
    {k : b' ⟶ b} {g : b ⟶ d} (HF : Companion (h ≫ f)) (H : Companion h) (F : Companion f)
    (KG : Conjoint (k ≫ g)) (K : Conjoint k) (G : Conjoint g) (n : Loose c d) :
    (Restriction.compOfCompanionConjointIso HF H F KG K G n).hom =
      vcomp (hcomp (hcomp (HF.compIso H F).hom (cellId n)) (KG.compIso K G).hom)
        (vcomp
          (vcomp (hcomp (associator H.loose F.loose n) (cellId (G.loose ⊙ K.loose)))
            (associatorInv (H.loose ⊙ (F.loose ⊙ n)) G.loose K.loose)
            (Category.id_comp _) (Category.id_comp _))
          (hcomp (associator H.loose (F.loose ⊙ n) G.loose) (cellId K.loose))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  have hs := (Globular.hcomp_eq_whiskerRight_comp_whiskerLeft
    (hcomp (HF.compIso H F).hom (cellId n)) ((KG.compIso K G).hom : Globular _ _)).symm
  simp only [Globular.comp_def, Globular.whiskerRight_def, Globular.whiskerLeft_def] at hs
  -- Prove the equation in cells first. The iso expansion has bicategory 1-cell indices,
  -- which compute to loose composites by LooseBicat.comp_def; exact transports those indices.
  suffices hcell :
      vcomp (hcomp (hcomp (HF.compIso H F).hom (cellId n)) (cellId KG.loose))
        (vcomp (hcomp (cellId ((H.loose ⊙ F.loose) ⊙ n)) (KG.compIso K G).hom)
          (vcomp (hcomp (associator H.loose F.loose n) (cellId (G.loose ⊙ K.loose)))
            (vcomp (associatorInv (H.loose ⊙ (F.loose ⊙ n)) G.loose K.loose)
              (hcomp (associator H.loose (F.loose ⊙ n) G.loose) (cellId K.loose))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) = _ by
    simp only [Restriction.compOfCompanionConjointIso, compReassocIso, looseCompFiveIso,
      Iso.trans_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom, Iso.symm_hom,
      LooseHom.comp_def, LooseBicat.associator_hom, LooseBicat.associator_inv,
      LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
      Globular.whiskerLeft_def, Globular.whiskerRight_def]
    exact hcell
  rw [← PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp (HF.compIso H F).hom (cellId n))
        (cellId KG.loose))
      (hcomp (cellId ((H.loose ⊙ F.loose) ⊙ n)) (KG.compIso K G).hom) _
      (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 b'),
    hs,
    ← PseudoDoubleCategory.vcomp_assoc
      (hcomp (associator H.loose F.loose n) (cellId (G.loose ⊙ K.loose)))
      (associatorInv (H.loose ⊙ (F.loose ⊙ n)) G.loose K.loose) _
      (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 b')]

-- Stages: (1) expand the iterated `ofCompanionConjoint` cells and `compOfCompanionConjointIso.hom`,
-- reassociating the `vcomp` chain; (2) reorder the right and left restrictions via
-- `associator_whiskerRight_vcomp_iterated_ofConjointRight_ofCompanionLeft`; (3) merge the
-- grouped conjoints `(K, G)` and companions `(H, F)` via
-- `associator_vcomp_associatorInv_merge_companion_conjoint`; (4) absorb `HF.compIso` and
-- `KG.compIso` via `compIso_hcomp_vcomp_ofCompanionConjoint_cell`.
/-- Vertically composing `Restriction.compOfCompanionConjointIso.hom` with the iterated
restriction cell recovers the composite restriction cell. -/
@[simp]
theorem Restriction.compOfCompanionConjointIso_hom_vcomp {a' a c b' b d : D} {h : a' ⟶ a}
    {f : a ⟶ c} {k : b' ⟶ b} {g : b ⟶ d} (HF : Companion (h ≫ f)) (H : Companion h)
    (F : Companion f) (KG : Conjoint (k ≫ g)) (K : Conjoint k) (G : Conjoint g)
    (n : Loose c d) :
    vcomp (Restriction.compOfCompanionConjointIso HF H F KG K G n).hom
        (vcomp (Restriction.ofCompanionConjoint H ((F.loose ⊙ n) ⊙ G.loose) K).cell
          (Restriction.ofCompanionConjoint F n G).cell rfl rfl)
        (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
      (Restriction.ofCompanionConjoint HF n KG).cell := by
  let cK := (Restriction.ofConjointRight (H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose)) K).cell
  let cH := (Restriction.ofCompanionLeft H ((F.loose ⊙ n) ⊙ G.loose)).cell
  let cG := (Restriction.ofConjointRight (F.loose ⊙ n) G).cell
  let cF := (Restriction.ofCompanionLeft F n).cell
  let tail := vcomp cK (vcomp cH (vcomp cG cF (Category.id_comp f) (Category.comp_id g))
    rfl (Category.id_comp g)) (Category.id_comp (h ≫ f)) rfl
  let a1 := vcomp (hcomp (associator H.loose F.loose n) (cellId (G.loose ⊙ K.loose)))
    (associatorInv (H.loose ⊙ (F.loose ⊙ n)) G.loose K.loose)
    (Category.id_comp _) (Category.id_comp _)
  let a2 := hcomp (associator H.loose (F.loose ⊙ n) G.loose) (cellId K.loose)
  let compIsoH := hcomp (hcomp (HF.compIso H F).hom (cellId n)) (KG.compIso K G).hom
  have hmid :
      vcomp (Restriction.ofCompanionConjoint H ((F.loose ⊙ n) ⊙ G.loose) K).cell
          (Restriction.ofCompanionConjoint F n G).cell rfl rfl = tail := by
    rw [Restriction.ofCompanionConjoint_cell, Restriction.ofCompanionConjoint_cell]
    exact PseudoDoubleCategory.vcomp_assoc _ _ _
  have h23 :
      vcomp a1 (vcomp a2 tail (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)))
          (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
        (Restriction.ofCompanionConjoint (H.comp F) n (K.comp G)).cell :=
    (congrArg (fun z => vcomp a1 z (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)))
      (associator_whiskerRight_vcomp_iterated_ofConjointRight_ofCompanionLeft H F K G n)).trans
      (associator_vcomp_associatorInv_merge_companion_conjoint H F K G n)
  refine (congrArg (fun z :
      Cell ((H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose)) ⊙ K.loose) n (h ≫ f) (k ≫ g) =>
      vcomp (Restriction.compOfCompanionConjointIso HF H F KG K G n).hom
        z (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g))) hmid).trans ?_
  rw [restrictCompExplicitIso_hom_eq]
  refine (PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 b')
    (f₂₃ := h ≫ f) (g₂₃ := k ≫ g)).trans ?_
  refine (congrArg (fun z :
      Cell (((H.loose ⊙ F.loose) ⊙ n) ⊙ (G.loose ⊙ K.loose)) n (h ≫ f) (k ≫ g) =>
      vcomp compIsoH z (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g))) ?_).trans
    (compIso_hcomp_vcomp_ofCompanionConjoint_cell HF H F KG K G n)
  exact (PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 b')
    (f₂₃ := h ≫ f) (g₂₃ := k ≫ g)).trans h23

/-- Vertically composing `(Restriction.compOfCompanionConjointIso HF H F KG K G n).inv` with the
composite restriction cell recovers the iterated restriction cell. -/
@[simp]
theorem Restriction.compOfCompanionConjointIso_inv_vcomp {a' a c b' b d : D} {h : a' ⟶ a}
    {f : a ⟶ c} {k : b' ⟶ b} {g : b ⟶ d} (HF : Companion (h ≫ f)) (H : Companion h)
    (F : Companion f) (KG : Conjoint (k ≫ g)) (K : Conjoint k) (G : Conjoint g)
    (n : Loose c d) :
    vcomp (Restriction.compOfCompanionConjointIso HF H F KG K G n).inv
        (Restriction.ofCompanionConjoint HF n KG).cell
        (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
      vcomp (Restriction.ofCompanionConjoint H ((F.loose ⊙ n) ⊙ G.loose) K).cell
        (Restriction.ofCompanionConjoint F n G).cell rfl rfl := by
  rw [← Iso.toGlobularIso_inv]
  refine ((Restriction.compOfCompanionConjointIso HF H F KG K G n).toGlobularIso.inv_vcomp_eq_iff
    _ _ (hf := Category.id_comp (h ≫ f)) (hg := Category.id_comp (k ≫ g))
    (hf' := Category.id_comp (h ≫ f)) (hg' := Category.id_comp (k ≫ g))).mpr ?_
  rw [Iso.toGlobularIso_hom]
  exact (Restriction.compOfCompanionConjointIso_hom_vcomp HF H F KG K G n).symm

/-- Explicit isomorphism in `LooseBicat D` comparing `(FH.loose ⊙ m) ⊙ GK.loose` with the
iterated extension `(H.loose ⊙ ((F.loose ⊙ m) ⊙ G.loose)) ⊙ K.loose`. -/
def Extension.compOfConjointCompanionIso {a c e b d e' : D} {f : a ⟶ c} {h : c ⟶ e}
    {g : b ⟶ d} {k : d ⟶ e'} (FH : Conjoint (f ≫ h)) (H : Conjoint h) (F : Conjoint f)
    (GK : Companion (g ≫ k)) (K : Companion k) (G : Companion g) (m : Loose a b) :
    Iso (C := LooseHom e e') ((FH.loose ⊙ m) ⊙ GK.loose)
      ((H.loose ⊙ ((F.loose ⊙ m) ⊙ G.loose)) ⊙ K.loose) :=
  compReassocIso (FH.compIso F H) (GK.compIso G K) m

private theorem tightOp_unop_compReassocIso_inv {a' a c b' b d : D}
    {x : Loose a' c} {p : Loose a' a} {q : Loose a c}
    {y : Loose d b'} {r : Loose d b} {s : Loose b b'}
    {e₁' : Iso (C := LooseHom (op a') (op c)) (TightOp.opLoose x)
      (TightOp.opLoose p ⊙ TightOp.opLoose q)}
    {e₂' : Iso (C := LooseHom (op d) (op b')) (TightOp.opLoose y)
      (TightOp.opLoose r ⊙ TightOp.opLoose s)}
    {e₁ : Iso (C := LooseHom a' c) x (p ⊙ q)}
    {e₂ : Iso (C := LooseHom d b') y (r ⊙ s)}
    (he₁ : TightOp.Cell.unop e₁'.inv = e₁.hom)
    (he₂ : TightOp.Cell.unop e₂'.inv = e₂.hom)
    (m : Loose c d) :
    TightOp.Cell.unop (compReassocIso e₁' e₂' (TightOp.opLoose m)).inv =
      (compReassocIso e₁ e₂ m).hom := by
  simp only [compReassocIso, looseCompFiveIso, Iso.trans_inv, Iso.trans_hom,
    Bicategory.whiskerRightIso_inv, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_inv, Bicategory.whiskerLeftIso_hom,
    Iso.symm_inv, Iso.symm_hom, LooseHom.comp_def, LooseBicat.associator_hom,
    LooseBicat.associator_inv, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def, TightOp.unop_vcomp, TightOp.unop_hcomp,
    TightOp.unop_cellId, TightOp.unop_associator, TightOp.unop_associatorInv, he₁, he₂]
  -- `(op _).unop = _` and `(opLoose _).unop = _` hold definitionally in `vcomp` endpoints and
  -- frame equality proofs.
  rfl

/-- Tight duality takes the inverse composite-restriction comparison to the forward
composite-extension comparison. -/
theorem Extension.compOfConjointCompanionIso_hom_eq_unop {a c e b d e' : D}
    {f : a ⟶ c} {h : c ⟶ e} {g : b ⟶ d} {k : d ⟶ e'}
    (FH : Conjoint (f ≫ h)) (H : Conjoint h) (F : Conjoint f)
    (GK : Companion (g ≫ k)) (K : Companion k) (G : Companion g) (m : Loose a b) :
    (Extension.compOfConjointCompanionIso FH H F GK K G m).hom =
      TightOp.Cell.unop
        (Restriction.compOfCompanionConjointIso
          ((Companion.tightOpEquivConjoint (f ≫ h)).symm FH)
          ((Companion.tightOpEquivConjoint h).symm H)
          ((Companion.tightOpEquivConjoint f).symm F)
          ((Conjoint.tightOpEquivCompanion (g ≫ k)).symm GK)
          ((Conjoint.tightOpEquivCompanion k).symm K)
          ((Conjoint.tightOpEquivCompanion g).symm G) (TightOp.opLoose m)).inv :=
  (tightOp_unop_compReassocIso_inv
    (Companion.tightOpEquivConjoint_symm_compIso_inv FH F H)
    (Conjoint.tightOpEquivCompanion_symm_compIso_inv GK G K) m).symm

/-- Vertically composing the composite extension cell with
`Extension.compOfConjointCompanionIso.hom` recovers the iterated extension cell. -/
@[simp]
theorem Extension.cell_vcomp_compOfConjointCompanionIso_hom {a c e b d e' : D} {f : a ⟶ c}
    {h : c ⟶ e} {g : b ⟶ d} {k : d ⟶ e'} (FH : Conjoint (f ≫ h)) (H : Conjoint h)
    (F : Conjoint f) (GK : Companion (g ≫ k)) (K : Companion k) (G : Companion g)
    (m : Loose a b) :
    vcomp (Extension.ofConjointCompanion FH m GK).cell
        (Extension.compOfConjointCompanionIso FH H F GK K G m).hom
        (Category.comp_id (f ≫ h)) (Category.comp_id (g ≫ k)) =
      vcomp (Extension.ofConjointCompanion F m G).cell
        (Extension.ofConjointCompanion H ((F.loose ⊙ m) ⊙ G.loose) K).cell rfl rfl := by
  let H' := (Companion.tightOpEquivConjoint h).symm H
  let F' := (Companion.tightOpEquivConjoint f).symm F
  let FH' := (Companion.tightOpEquivConjoint (f ≫ h)).symm FH
  let K' := (Conjoint.tightOpEquivCompanion k).symm K
  let G' := (Conjoint.tightOpEquivCompanion g).symm G
  let GK' := (Conjoint.tightOpEquivCompanion (g ≫ k)).symm GK
  let eIso := Restriction.compOfCompanionConjointIso FH' H' F' GK' K' G' (TightOp.opLoose m)
  have h1 := TightOp.unop_vcomp_unop_inv_of_hom_vcomp_eq eIso
    (vcomp
      (Restriction.ofCompanionConjoint H' ((F'.loose ⊙ TightOp.opLoose m) ⊙ G'.loose) K').cell
      (Restriction.ofCompanionConjoint F' (TightOp.opLoose m) G').cell rfl rfl)
    (Restriction.ofCompanionConjoint FH' (TightOp.opLoose m) GK').cell
    (Restriction.compOfCompanionConjointIso_hom_vcomp FH' H' F' GK' K' G' (TightOp.opLoose m))
  rw [Extension.compOfConjointCompanionIso_hom_eq_unop]
  exact h1

/-- Vertically composing the iterated extension cell with
`(Extension.compOfConjointCompanionIso FH H F GK K G m).inv` recovers the composite extension
cell. -/
@[simp]
theorem Extension.cell_vcomp_compOfConjointCompanionIso_inv {a c e b d e' : D} {f : a ⟶ c}
    {h : c ⟶ e} {g : b ⟶ d} {k : d ⟶ e'} (FH : Conjoint (f ≫ h)) (H : Conjoint h)
    (F : Conjoint f) (GK : Companion (g ≫ k)) (K : Companion k) (G : Companion g)
    (m : Loose a b) :
    vcomp
        (vcomp (Extension.ofConjointCompanion F m G).cell
          (Extension.ofConjointCompanion H ((F.loose ⊙ m) ⊙ G.loose) K).cell rfl rfl)
        (Extension.compOfConjointCompanionIso FH H F GK K G m).inv
        (Category.comp_id (f ≫ h)) (Category.comp_id (g ≫ k)) =
      (Extension.ofConjointCompanion FH m GK).cell := by
  rw [← Iso.toGlobularIso_inv]
  refine (((Extension.compOfConjointCompanionIso FH H F GK K G m).toGlobularIso.eq_vcomp_inv_iff
    _ _ (hf := Category.comp_id (f ≫ h)) (hg := Category.comp_id (g ≫ k))
    (hf' := Category.comp_id (f ≫ h)) (hg' := Category.comp_id (g ≫ k))).mpr ?_).symm
  rw [Iso.toGlobularIso_hom]
  exact Extension.cell_vcomp_compOfConjointCompanionIso_hom FH H F GK K G m

end TightCompHelpers

/-! ### Equipment tight-composition API -/

namespace IsEquipment

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D]

section TightComp

/-- Canonical globular isomorphism comparing `restrict (h ≫ f) n (k ≫ g)` with the iterated
restriction `restrict h (restrict f n g) k`. -/
noncomputable def restrictCompIso {a' a c b' b d : D} (h : a' ⟶ a) (f : a ⟶ c) (n : Loose c d)
    (k : b' ⟶ b) (g : b ⟶ d) :
    GlobularIso (restrict (h ≫ f) n (k ≫ g)) (restrict h (restrict f n g) k) :=
  let R₂ := Restriction.ofIsCartesianCell (restrictCell f n g)
  let R₁ : Restriction h (restrict f n g) k :=
    Restriction.ofIsCartesianCell (restrictCell h (restrict f n g) k)
  let R := Restriction.ofIsCartesianCell (restrictCell (h ≫ f) n (k ≫ g))
  Restriction.compIso R₂ R₁ R rfl rfl

@[simp]
theorem restrictCompIso_hom_vcomp {a' a c b' b d : D} (h : a' ⟶ a) (f : a ⟶ c) (n : Loose c d)
    (k : b' ⟶ b) (g : b ⟶ d) :
    vcomp (restrictCompIso h f n k g).hom
        (vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) rfl rfl)
        (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
      restrictCell (h ≫ f) n (k ≫ g) :=
  Restriction.compIso_hom_vcomp_cell
    (Restriction.ofIsCartesianCell (restrictCell f n g))
    (Restriction.ofIsCartesianCell (restrictCell h (restrict f n g) k) :
      Restriction h (restrict f n g) k)
    (Restriction.ofIsCartesianCell (restrictCell (h ≫ f) n (k ≫ g))) rfl rfl

@[simp]
theorem restrictCompIso_inv_vcomp {a' a c b' b d : D} (h : a' ⟶ a) (f : a ⟶ c) (n : Loose c d)
    (k : b' ⟶ b) (g : b ⟶ d) :
    vcomp (restrictCompIso h f n k g).inv (restrictCell (h ≫ f) n (k ≫ g))
        (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
      vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) rfl rfl :=
  Restriction.compIso_inv_vcomp_cell
    (Restriction.ofIsCartesianCell (restrictCell f n g))
    (Restriction.ofIsCartesianCell (restrictCell h (restrict f n g) k) :
      Restriction h (restrict f n g) k)
    (Restriction.ofIsCartesianCell (restrictCell (h ≫ f) n (k ≫ g))) rfl rfl

/-- Naturality of `restrictCompIso` with respect to globular cells. -/
theorem restrictCompIso_naturality {a' a c b' b d : D} (h : a' ⟶ a) (f : a ⟶ c)
    (k : b' ⟶ b) (g : b ⟶ d) {n n' : Loose c d} (α : Globular n n') :
    Globular.comp (restrictMap (h ≫ f) (k ≫ g) α) (restrictCompIso h f n' k g).hom =
      Globular.comp (restrictCompIso h f n k g).hom (restrictMap h k (restrictMap f g α)) := by
  have hcart : IsCartesianCell
      (vcomp (restrictCell h (restrict f n' g) k) (restrictCell f n' g) rfl rfl) :=
    isCartesianCell_vcomp _ _
  refine IsCartesianCell.vcomp_ext
    (vcomp (restrictCell h (restrict f n' g) k) (restrictCell f n' g) rfl rfl)
    (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) ?_
  rw [Globular.comp_def, Globular.comp_def,
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := h ≫ f) (g₂₃ := k ≫ g),
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := h ≫ f) (g₂₃ := k ≫ g),
    restrictCompIso_hom_vcomp, restrictMap_vcomp_restrictCell,
    ← PseudoDoubleCategory.vcomp_assoc (restrictMap h k (restrictMap f g α))
      (restrictCell h (restrict f n' g) k) (restrictCell f n' g)
      (f₁₂ := h) (g₁₂ := k),
    restrictMap_vcomp_restrictCell,
    PseudoDoubleCategory.vcomp_assoc (restrictCell h (restrict f n g) k) (restrictMap f g α)
      (restrictCell f n' g) (f₂₃ := f) (g₂₃ := g),
    restrictMap_vcomp_restrictCell,
    ← PseudoDoubleCategory.vcomp_assoc (restrictCell h (restrict f n g) k) (restrictCell f n g) α
      (f₁₂ := h ≫ f) (g₁₂ := k ≫ g),
    ← PseudoDoubleCategory.vcomp_assoc (restrictCompIso h f n k g).hom _ α
      (f₁₂ := h ≫ f) (g₁₂ := k ≫ g),
    restrictCompIso_hom_vcomp]

/-- Explicit expression for `restrictCompIso` in `LooseBicat D` via `Companion.compIso` and
`Conjoint.compIso`. -/
theorem restrictCompIso_toIso_eq {a' a c b' b d : D} (h : a' ⟶ a) (f : a ⟶ c) (n : Loose c d)
    (k : b' ⟶ b) (g : b ⟶ d) :
    (restrictCompIso h f n k g).toIso =
      Restriction.compOfCompanionConjointIso (Companion.choose (h ≫ f)) (Companion.choose h)
        (Companion.choose f) (Conjoint.choose (k ≫ g)) (Conjoint.choose k)
        (Conjoint.choose g) n := by
  refine Iso.ext (IsCartesianCell.vcomp_ext
    (vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) rfl rfl)
    (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) ?_)
  rw [GlobularIso.toIso_hom, restrictCompIso_hom_vcomp,
    restrictCell_eq_ofCompanionConjoint, restrictCell_eq_ofCompanionConjoint,
    restrictCell_eq_ofCompanionConjoint]
  exact (Restriction.compOfCompanionConjointIso_hom_vcomp (Companion.choose (h ≫ f))
    (Companion.choose h) (Companion.choose f) (Conjoint.choose (k ≫ g)) (Conjoint.choose k)
    (Conjoint.choose g) n).symm

/-- Canonical globular isomorphism comparing `extend (f ≫ h) m (g ≫ k)` with the iterated
extension `extend h (extend f m g) k`. -/
noncomputable def extendCompIso {a c e b d e' : D} (f : a ⟶ c) (h : c ⟶ e) (m : Loose a b)
    (g : b ⟶ d) (k : d ⟶ e') :
    GlobularIso (extend (f ≫ h) m (g ≫ k)) (extend h (extend f m g) k) :=
  let E₁ := Extension.ofIsOpcartesianCell (extendCell f m g)
  let E₂ : Extension h (extend f m g) k :=
    Extension.ofIsOpcartesianCell (extendCell h (extend f m g) k)
  let E := Extension.ofIsOpcartesianCell (extendCell (f ≫ h) m (g ≫ k))
  Extension.compIso E₁ E₂ E rfl rfl

@[simp]
theorem extendCell_vcomp_extendCompIso_hom {a c e b d e' : D} (f : a ⟶ c) (h : c ⟶ e)
    (m : Loose a b) (g : b ⟶ d) (k : d ⟶ e') :
    vcomp (extendCell (f ≫ h) m (g ≫ k)) (extendCompIso f h m g k).hom
        (Category.comp_id (f ≫ h)) (Category.comp_id (g ≫ k)) =
      vcomp (extendCell f m g) (extendCell h (extend f m g) k) rfl rfl :=
  Extension.cell_vcomp_compIso_hom
    (Extension.ofIsOpcartesianCell (extendCell f m g))
    (Extension.ofIsOpcartesianCell (extendCell h (extend f m g) k) :
      Extension h (extend f m g) k)
    (Extension.ofIsOpcartesianCell (extendCell (f ≫ h) m (g ≫ k))) rfl rfl

@[simp]
theorem extendCell_vcomp_extendCompIso_inv {a c e b d e' : D} (f : a ⟶ c) (h : c ⟶ e)
    (m : Loose a b) (g : b ⟶ d) (k : d ⟶ e') :
    vcomp (vcomp (extendCell f m g) (extendCell h (extend f m g) k) rfl rfl)
        (extendCompIso f h m g k).inv (Category.comp_id (f ≫ h)) (Category.comp_id (g ≫ k)) =
      extendCell (f ≫ h) m (g ≫ k) :=
  Extension.cell_vcomp_compIso_inv
    (Extension.ofIsOpcartesianCell (extendCell f m g))
    (Extension.ofIsOpcartesianCell (extendCell h (extend f m g) k) :
      Extension h (extend f m g) k)
    (Extension.ofIsOpcartesianCell (extendCell (f ≫ h) m (g ≫ k))) rfl rfl

/-- Naturality of `extendCompIso` with respect to globular cells. -/
theorem extendCompIso_naturality {a c e b d e' : D} (f : a ⟶ c) (h : c ⟶ e)
    (g : b ⟶ d) (k : d ⟶ e') {m m' : Loose a b} (α : Globular m m') :
    Globular.comp (extendMap (f ≫ h) (g ≫ k) α) (extendCompIso f h m' g k).hom =
      Globular.comp (extendCompIso f h m g k).hom (extendMap h k (extendMap f g α)) := by
  refine IsOpcartesianCell.vcomp_ext (extendCell (f ≫ h) m (g ≫ k))
    (Category.comp_id (f ≫ h)) (Category.comp_id (g ≫ k)) ?_
  rw [Globular.comp_def, Globular.comp_def,
    ← PseudoDoubleCategory.vcomp_assoc (extendCell (f ≫ h) m (g ≫ k)) _ _
      (f₁₂ := f ≫ h) (g₁₂ := g ≫ k),
    ← PseudoDoubleCategory.vcomp_assoc (extendCell (f ≫ h) m (g ≫ k)) _ _
      (f₁₂ := f ≫ h) (g₁₂ := g ≫ k),
    extendCell_vcomp_extendMap, extendCell_vcomp_extendCompIso_hom,
    PseudoDoubleCategory.vcomp_assoc α (extendCell (f ≫ h) m' (g ≫ k)) _
      (f₂₃ := f ≫ h) (g₂₃ := g ≫ k),
    extendCell_vcomp_extendCompIso_hom,
    PseudoDoubleCategory.vcomp_assoc (extendCell f m g) (extendCell h (extend f m g) k)
      (extendMap h k (extendMap f g α)) (f₂₃ := h) (g₂₃ := k),
    extendCell_vcomp_extendMap,
    ← PseudoDoubleCategory.vcomp_assoc (extendCell f m g) (extendMap f g α)
      (extendCell h (extend f m' g) k) (f₁₂ := f) (g₁₂ := g),
    extendCell_vcomp_extendMap,
    PseudoDoubleCategory.vcomp_assoc α (extendCell f m' g) (extendCell h (extend f m' g) k)
      (f₁₂ := f) (g₁₂ := g)]

/-- Explicit expression for `extendCompIso` in `LooseBicat D` via `Conjoint.compIso` and
`Companion.compIso`. -/
theorem extendCompIso_toIso_eq {a c e b d e' : D} (f : a ⟶ c) (h : c ⟶ e) (m : Loose a b)
    (g : b ⟶ d) (k : d ⟶ e') :
    (extendCompIso f h m g k).toIso =
      Extension.compOfConjointCompanionIso (Conjoint.choose (f ≫ h)) (Conjoint.choose h)
        (Conjoint.choose f) (Companion.choose (g ≫ k)) (Companion.choose k)
        (Companion.choose g) m := by
  refine Iso.ext (IsOpcartesianCell.vcomp_ext (extendCell (f ≫ h) m (g ≫ k))
    (Category.comp_id (f ≫ h)) (Category.comp_id (g ≫ k)) ?_)
  rw [GlobularIso.toIso_hom, extendCell_vcomp_extendCompIso_hom,
    extendCell_eq_ofConjointCompanion, extendCell_eq_ofConjointCompanion,
    extendCell_eq_ofConjointCompanion]
  exact (Extension.cell_vcomp_compOfConjointCompanionIso_hom (Conjoint.choose (f ≫ h))
    (Conjoint.choose h) (Conjoint.choose f) (Companion.choose (g ≫ k)) (Companion.choose k)
    (Companion.choose g) m).symm

end TightComp

/-- Tight composition of extension cells with arbitrary equal composite frames. -/
theorem extendCell_vcomp_extendCompIso_hom_cast {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (m : Loose a b) (g : b ⟶ d) (k : d ⟶ e')
    {f' : a ⟶ e} {g' : b ⟶ e'} (hf : (f ≫ h) ≫ 𝟙 e = f') (hg : (g ≫ k) ≫ 𝟙 e' = g') :
    vcomp (IsEquipment.extendCell (f ≫ h) m (g ≫ k))
        (IsEquipment.extendCompIso f h m g k).hom hf hg =
      vcomp (IsEquipment.extendCell f m g)
        (IsEquipment.extendCell h (IsEquipment.extend f m g) k)
        (by rw [← hf, Category.comp_id]) (by rw [← hg, Category.comp_id]) := by
  have hf' : f ≫ h = f' := by rw [← hf, Category.comp_id]
  have hg' : g ≫ k = g' := by rw [← hg, Category.comp_id]
  subst hf' hg'
  exact IsEquipment.extendCell_vcomp_extendCompIso_hom f h m g k

end IsEquipment

end TauCeti
