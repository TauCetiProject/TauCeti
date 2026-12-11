/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Proarrow.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Proarrow.FromEquipment
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Pseudo
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Equivalence between equipments and proarrow equipments

Every proarrow equipment `F : K ⥤ᵖ M` out of a strict bicategory induces an equipment
`TauCeti.ProarrowDouble F` (`TauCeti.ProarrowDouble.instIsEquipment`). Conversely, sliding cells
along chosen companions in a pseudo double category `D` with companions gives a strict isomorphism
of pseudo double categories `TauCeti.ProarrowDouble.ofEquipmentIso D` between `D` and
`ProarrowDouble (TightBicat.toLooseBicat D)`, which is the identity on objects, tight arrows, and
loose arrows up to wrapper constructors.

## Main declarations

* `TauCeti.ProarrowDouble.isEquipment_of_isLeftAdjoint` and
  `TauCeti.ProarrowDouble.instIsEquipment`: `ProarrowDouble F` is an equipment whenever every
  `F.map f` has a right adjoint (in particular whenever `F.IsProarrowEquipment`).
* `TauCeti.ProarrowDouble.ofEquipmentFunctorOf`, `TauCeti.ProarrowDouble.toEquipmentFunctorOf`,
  `TauCeti.ProarrowDouble.ofEquipmentIsoOf`, and `TauCeti.ProarrowDouble.ofEquipmentIso`: the
  strict pseudo double isomorphism `D ≅ ProarrowDouble (TightBicat.toLooseBicat D)`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Definition C.1 and Proposition C.3.
-/

public section

universe w₁ w₂ v₁ v₂ u₁ u₂ u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct _root_.CategoryTheory.Bicategory

/-! ### `ProarrowDouble F` as an equipment -/

section ProarrowEquipment

variable {K : Type u₁} [Bicategory.{w₁, v₁} K] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  (F : K ⥤ᵖ M) [Bicategory.Strict K]

/-- If every `1`-morphism in the image of `F` has a right adjoint in `M`, then `ProarrowDouble F`
is an equipment. -/
theorem ProarrowDouble.isEquipment_of_isLeftAdjoint
    (h : ∀ {a b : K} (f : a ⟶ b), Bicategory.IsLeftAdjoint (F.map f)) :
    IsEquipment (ProarrowDouble F) :=
  (isEquipment_iff_isFibered_srcTgt (ProarrowDouble F)).mpr
    (ProarrowDouble.isFibered_srcTgt_of_isLeftAdjoint F h)

/-- When `F` is a proarrow equipment out of a strict bicategory, `ProarrowDouble F` is an
equipment. -/
instance ProarrowDouble.instIsEquipment [F.IsProarrowEquipment] :
    IsEquipment (ProarrowDouble F) :=
  ProarrowDouble.isEquipment_of_isLeftAdjoint F fun _ => inferInstance

end ProarrowEquipment

/-! ### Compatibility of `slideCompanionEquiv` with framed cells and the round-trip isomorphism -/

section RoundTrip

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private theorem slideCompanionEquiv_globular {a b : D} {m n : Loose a b}
    (F₀ : Companion (𝟙 a)) (G₀ : Companion (𝟙 b)) (φ : Globular m n) :
    let a' : LooseBicat D := ⟨a⟩
    let b' : LooseBicat D := ⟨b⟩
    let m' : a' ⟶ b' := m
    let n' : a' ⟶ b' := n
    let f₀ : a' ⟶ a' := F₀.loose
    let g₀ : b' ⟶ b' := G₀.loose
    (slideCompanionEquiv F₀ G₀ φ : m' ≫ g₀ ⟶ f₀ ≫ n') =
      m' ◁ (Companion.idIso G₀).hom ≫ (ρ_ m').hom ≫ φ ≫ (λ_ n').inv ≫
        (Companion.idIso F₀).inv ▷ n' := by
  intro a' b' m' n'
  have hs := slideCompanionEquiv_id_globular φ
  rw [slideCompanionEquiv_congr (Companion.id a) F₀ (Companion.id b) G₀ φ, hs,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def]
  dsimp only [Quiver.Hom, CategoryStruct.comp, Bicategory.homCategory, LooseHom.category,
    a', b', m', n']
  simp only [Companion.id_loose, LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom,
    Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def, Companion.idIso_hom,
    Companion.idIso_inv, Companion.uniqueUpToIso_inv]
  simp only [PseudoDoubleCategory.globular_vcomp_vcomp]

private theorem associatorInv_vcomp_ofCompanionLeft_comp {a b c d : D} {f : a ⟶ b} {f' : b ⟶ c}
    (F : Companion f) (F' : Companion f') (p : Loose c d) :
    vcomp (associatorInv F.loose F'.loose p)
        (vcomp (hcomp (vcomp (vcomp (hcomp F.counit (cellId F'.loose)) (leftUnitor F'.loose)
            (Category.comp_id f) (Category.comp_id (𝟙 c))) F'.counit rfl (Category.comp_id (𝟙 c)))
          (cellId p)) (leftUnitor p) (Category.comp_id (f ≫ f')) (Category.id_comp (𝟙 d)))
        (Category.id_comp (f ≫ f')) (Category.id_comp (𝟙 d)) =
      vcomp
        (vcomp (hcomp F.counit (cellId (F'.loose ⊙ p))) (leftUnitor (F'.loose ⊙ p))
          (Category.comp_id f) (Category.id_comp (𝟙 d)))
        (vcomp (hcomp F'.counit (cellId p)) (leftUnitor p)
          (Category.comp_id f') (Category.id_comp (𝟙 d)))
        rfl (Category.id_comp (𝟙 d)) := by
  have hF :
      hcomp (vcomp (vcomp (hcomp F.counit (cellId F'.loose)) (leftUnitor F'.loose)
          (Category.comp_id f) (Category.comp_id (𝟙 c))) F'.counit rfl (Category.comp_id (𝟙 c)))
        (cellId p) =
      vcomp (hcomp (hcomp F.counit (cellId F'.loose)) (cellId p))
        (vcomp (hcomp (leftUnitor F'.loose) (cellId p)) (hcomp F'.counit (cellId p))
          (Category.id_comp f') (Category.id_comp (𝟙 d)))
        rfl (Category.id_comp (𝟙 d)) := by
    have h1 : vcomp (cellId p) (cellId p) (Category.comp_id (𝟙 c)) (Category.id_comp (𝟙 d)) =
        cellId p := PseudoDoubleCategory.vcomp_id (cellId p)
    have h2 : vcomp (cellId p) (cellId p) (Category.id_comp (𝟙 c)) (Category.id_comp (𝟙 d)) =
        cellId p := PseudoDoubleCategory.id_vcomp (cellId p)
    have hA := PseudoDoubleCategory.interchange
      (hcomp F.counit (cellId F'.loose)) (leftUnitor F'.loose) (cellId p) (cellId p)
      (Category.comp_id f) (Category.id_comp (𝟙 c)) (Category.id_comp (𝟙 d))
    have hB := PseudoDoubleCategory.interchange
      (vcomp (hcomp F.counit (cellId F'.loose)) (leftUnitor F'.loose)
        (Category.comp_id f) (Category.comp_id (𝟙 c)))
      F'.counit (cellId p) (cellId p)
      rfl (Category.comp_id (𝟙 c)) (Category.id_comp (𝟙 d))
    rw [h2] at hA
    rw [h1] at hB
    rw [hA] at hB
    rw [PseudoDoubleCategory.vcomp_assoc _ (hcomp (leftUnitor F'.loose) (cellId p))
      (hcomp F'.counit (cellId p)) (f₁₂ := f) (g₁₂ := 𝟙 d) (f₂₃ := f') (g₂₃ := 𝟙 d)] at hB
    exact hB
  rw [← PseudoDoubleCategory.vcomp_assoc _ (hcomp _ (cellId p)) (leftUnitor p)
      (f₁₂ := f ≫ f') (g₁₂ := 𝟙 d),
    hF,
    ← PseudoDoubleCategory.vcomp_assoc (associatorInv F.loose F'.loose p)
      (hcomp (hcomp F.counit (cellId F'.loose)) (cellId p)) _
      (f₁₂ := f) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.associatorInv_naturality F.counit (cellId F'.loose) (cellId p),
    PseudoDoubleCategory.hcomp_cellId,
    PseudoDoubleCategory.vcomp_assoc (hcomp F.counit (cellId (F'.loose ⊙ p)))
      (associatorInv (looseId b) F'.loose p) _ (f₂₃ := f') (g₂₃ := 𝟙 d),
    ← PseudoDoubleCategory.vcomp_assoc (associatorInv (looseId b) F'.loose p)
      (hcomp (leftUnitor F'.loose) (cellId p)) (hcomp F'.counit (cellId p))
      (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.associator_vcomp_leftUnitor F'.loose p,
    PseudoDoubleCategory.vcomp_assoc_globular_left (associatorInv (looseId b) F'.loose p)
      (associator (looseId b) F'.loose p) (leftUnitor (F'.loose ⊙ p))
      (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.associatorInv_vcomp, PseudoDoubleCategory.id_vcomp]
  rw [← PseudoDoubleCategory.vcomp_assoc (hcomp F.counit (cellId (F'.loose ⊙ p)))
      (leftUnitor (F'.loose ⊙ p)) (hcomp F'.counit (cellId p)) (f₁₂ := f) (g₁₂ := 𝟙 d),
    PseudoDoubleCategory.vcomp_vcomp_globular _ (hcomp F'.counit (cellId p)) (leftUnitor p)]

private theorem associator_vcomp_ofCompanionLeft {a c d e : D} {f : a ⟶ c}
    (F : Companion f) (n : Loose c d) (p : Loose d e) :
    vcomp (associator F.loose n p)
        (vcomp (hcomp F.counit (cellId (n ⊙ p))) (leftUnitor (n ⊙ p))
          (Category.comp_id f) (Category.id_comp (𝟙 e)))
        (Category.id_comp f) (Category.id_comp (𝟙 e)) =
      hcomp (vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
        (Category.comp_id f) (Category.id_comp (𝟙 d))) (cellId p) := by
  rw [← PseudoDoubleCategory.vcomp_assoc (associator F.loose n p)
      (hcomp F.counit (cellId (n ⊙ p))) (leftUnitor (n ⊙ p)) (f₁₂ := f) (g₁₂ := 𝟙 e),
    ← PseudoDoubleCategory.hcomp_cellId n p,
    ← PseudoDoubleCategory.associator_naturality F.counit (cellId n) (cellId p),
    PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp F.counit (cellId n)) (cellId p))
      (associator (looseId c) n p) (leftUnitor (n ⊙ p)) (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 e),
    PseudoDoubleCategory.associator_vcomp_leftUnitor,
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.comp_id (𝟙 d))
      (hh := Category.id_comp (𝟙 e)),
    PseudoDoubleCategory.id_vcomp]

private theorem slideCompanionEquiv_restriction_slide {a b c d : D}
    {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (α : Cell m n f g) :
    vcomp (slideCompanionEquiv F G α)
      (vcomp (hcomp F.counit (cellId n)) (leftUnitor n)
        (Category.comp_id f) (Category.id_comp (𝟙 d)))
      (Category.id_comp f) (Category.id_comp (𝟙 d)) =
      vcomp (hcomp α G.counit) (rightUnitor n)
        (Category.comp_id f) (Category.comp_id (𝟙 d)) := by
  rw [← Restriction.ofCompanionLeft_cell]
  exact slideCompanionEquiv_vcomp_ofCompanionLeft_cell F G α

private theorem hcomp_vcomp_cellId {a₁ a₂ a₃ b c : D}
    {m₁ : Loose a₁ b} {m₂ : Loose a₂ b} {m₃ : Loose a₃ b} {q : Loose b c}
    {f₁ : a₁ ⟶ a₂} {f₂ : a₂ ⟶ a₃} {f₃ : a₁ ⟶ a₃} (hf : f₁ ≫ f₂ = f₃)
    (α : Cell m₁ m₂ f₁ (𝟙 b)) (β : Cell m₂ m₃ f₂ (𝟙 b)) :
    hcomp (vcomp α β hf (Category.id_comp (𝟙 b))) (cellId q) =
      vcomp (hcomp α (cellId q)) (hcomp β (cellId q)) hf (Category.id_comp (𝟙 c)) := by
  have hi := PseudoDoubleCategory.interchange α β (cellId q) (cellId q)
    hf (Category.id_comp (𝟙 b)) (Category.id_comp (𝟙 c))
  rw [PseudoDoubleCategory.vcomp_id] at hi
  exact hi

private theorem hcomp_vcomp_right {a b c a' b' d' c' : D}
    {m : Loose a b} {n : Loose a' b'} {m' : Loose b c} {n₁' : Loose b' d'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h₁ : c ⟶ d'} {h₂ : d' ⟶ c'} {h₃ : c ⟶ c'}
    (α : Cell m n f g) (β₁ : Cell m' n₁' g h₁) (β₂ : Cell n₁' n' (𝟙 b') h₂) (hh : h₁ ≫ h₂ = h₃) :
    hcomp α (vcomp β₁ β₂ (Category.comp_id g) hh) =
      vcomp (hcomp α β₁) (hcomp (cellId n) β₂) (Category.comp_id f) hh := by
  have hi := PseudoDoubleCategory.interchange α (cellId n) β₁ β₂
    (Category.comp_id f) (Category.comp_id g) hh
  rw [PseudoDoubleCategory.vcomp_id] at hi
  exact hi

private theorem slideCompanionEquiv_vcomp_comp_hcomm {a c d e e' : D}
    {n : Loose c d} {p : Loose e e'} {f : a ⟶ c} {f' : c ⟶ e} {g' : d ⟶ e'}
    (F : Companion f) (F' : Companion f') (G' : Companion g') (β : Cell n p f' g') :
    vcomp (hcomp (cellId F.loose) (slideCompanionEquiv F' G' β))
        (vcomp (hcomp F.counit (cellId (F'.loose ⊙ p))) (leftUnitor (F'.loose ⊙ p))
          (Category.comp_id f) (Category.id_comp (𝟙 e')))
        (Category.id_comp f) (Category.id_comp (𝟙 e')) =
      vcomp
        (vcomp (hcomp F.counit (cellId (n ⊙ G'.loose))) (leftUnitor (n ⊙ G'.loose))
          (Category.comp_id f) (Category.id_comp (𝟙 e')))
        (slideCompanionEquiv F' G' β) (Category.comp_id f) (Category.id_comp (𝟙 e')) := by
  rw [← Restriction.ofCompanionLeft_cell, ← Restriction.ofCompanionLeft_cell]
  exact Restriction.hcomp_vcomp_ofCompanionLeft_cell F (slideCompanionEquiv F' G' β)

private theorem slideCompanionEquiv_vcomp_comp_rhs {a b c d e e' : D}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    (F : Companion f) (F' : Companion f') (G : Companion g) (G' : Companion g')
    (α : Cell m n f g) (β : Cell n p f' g') :
    vcomp
        (vcomp (associatorInv m G.loose G'.loose)
          (vcomp (hcomp (slideCompanionEquiv F G α) (cellId G'.loose))
            (vcomp (associator F.loose n G'.loose)
              (vcomp (hcomp (cellId F.loose) (slideCompanionEquiv F' G' β))
                (associatorInv F.loose F'.loose p)
                (Category.id_comp _) (Category.id_comp _))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Restriction.ofCompanionLeft (F.comp F') p).cell
        (Category.id_comp (f ≫ f')) (Category.id_comp (𝟙 e')) =
      vcomp (hcomp (vcomp α β rfl rfl) (G.comp G').counit) (rightUnitor p)
        (Category.comp_id (f ≫ f')) (Category.comp_id (𝟙 e')) := by
  rw [Restriction.ofCompanionLeft_cell]
  dsimp only [Companion.comp]
  iterate 4 rw [PseudoDoubleCategory.globular_vcomp_vcomp]
  rw [associatorInv_vcomp_ofCompanionLeft_comp F F' p,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId F.loose) (slideCompanionEquiv F' G' β)) _ _
      (f₁₂ := f) (g₁₂ := 𝟙 e'),
    slideCompanionEquiv_vcomp_comp_hcomm F F' G' β,
    PseudoDoubleCategory.vcomp_assoc _ (slideCompanionEquiv F' G' β) _
      (f₂₃ := f') (g₂₃ := 𝟙 e'),
    slideCompanionEquiv_restriction_slide F' G' β,
    ← PseudoDoubleCategory.vcomp_assoc (associator F.loose n G'.loose) _ _
      (f₁₂ := f) (g₁₂ := 𝟙 e'),
    associator_vcomp_ofCompanionLeft F n G'.loose,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (slideCompanionEquiv F G α) (cellId G'.loose))
      (hcomp _ (cellId G'.loose)) _ (f₁₂ := f) (g₁₂ := 𝟙 e'),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 d))
      (hh := Category.id_comp (𝟙 e')),
    PseudoDoubleCategory.id_vcomp, slideCompanionEquiv_restriction_slide F G α,
    hcomp_vcomp_cellId (Category.comp_id f) (hcomp α G.counit) (rightUnitor n),
    ← PseudoDoubleCategory.vcomp_assoc (associatorInv m G.loose G'.loose)
      (vcomp (hcomp (hcomp α G.counit) (cellId G'.loose))
        (hcomp (rightUnitor n) (cellId G'.loose)) _ _)
      _ (f₁₂ := f) (g₁₂ := 𝟙 e'),
    ← PseudoDoubleCategory.vcomp_assoc (associatorInv m G.loose G'.loose)
      (hcomp (hcomp α G.counit) (cellId G'.loose))
      (hcomp (rightUnitor n) (cellId G'.loose)) (f₁₂ := f) (g₁₂ := 𝟙 e'),
    ← PseudoDoubleCategory.associatorInv_naturality α G.counit (cellId G'.loose),
    PseudoDoubleCategory.vcomp_assoc (hcomp α (hcomp G.counit (cellId G'.loose)))
      (associatorInv n (looseId d) G'.loose) (hcomp (rightUnitor n) (cellId G'.loose))
      (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 e'),
    PseudoDoubleCategory.triangle_assoc_comp_right,
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.comp_id g)
      (hh := Category.id_comp (𝟙 e')),
    PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp α _) (hcomp β G'.counit) (rightUnitor p)
      (f₁₂ := f ≫ f') (g₁₂ := 𝟙 e'),
    ← PseudoDoubleCategory.interchange (hf := rfl) (hg := rfl) (hh := Category.comp_id (𝟙 e')),
    ← Companion.comp_counit G G']

private theorem slideCompanionEquiv_vcomp_comp {a b c d e e' : D}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    (F : Companion f) (F' : Companion f') (G : Companion g) (G' : Companion g')
    (α : Cell m n f g) (β : Cell n p f' g') :
    let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
    let c' : LooseBicat D := ⟨c⟩; let d' : LooseBicat D := ⟨d⟩
    let e₀ : LooseBicat D := ⟨e⟩; let e₀' : LooseBicat D := ⟨e'⟩
    let m₁ : a' ⟶ b' := m; let n₁ : c' ⟶ d' := n; let p₁ : e₀ ⟶ e₀' := p
    let fl : a' ⟶ c' := F.loose; let fl' : c' ⟶ e₀ := F'.loose
    let gl : b' ⟶ d' := G.loose; let gl' : d' ⟶ e₀' := G'.loose
    slideCompanionEquiv (F.comp F') (G.comp G') (vcomp α β rfl rfl) =
      Bicategory.leftAdjointSquare.hcomp (B := LooseBicat D)
        (slideCompanionEquiv F G α : m₁ ≫ gl ⟶ fl ≫ n₁)
        (slideCompanionEquiv F' G' β : n₁ ≫ gl' ⟶ fl' ≫ p₁) := by
  intro a' b' c' d' e₀ e₀' m₁ n₁ p₁ fl fl' gl gl'
  have hh :
      (Bicategory.leftAdjointSquare.hcomp (B := LooseBicat D)
          (slideCompanionEquiv F G α : m₁ ≫ gl ⟶ fl ≫ n₁)
          (slideCompanionEquiv F' G' β : n₁ ≫ gl' ⟶ fl' ≫ p₁) :
        Globular (m ⊙ (G.loose ⊙ G'.loose)) ((F.loose ⊙ F'.loose) ⊙ p)) =
        vcomp (associatorInv m G.loose G'.loose)
          (vcomp (hcomp (slideCompanionEquiv F G α) (cellId G'.loose))
            (vcomp (associator F.loose n G'.loose)
              (vcomp (hcomp (cellId F.loose) (slideCompanionEquiv F' G' β))
                (associatorInv F.loose F'.loose p)
                (Category.id_comp _) (Category.id_comp _))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
    simp only [Bicategory.leftAdjointSquare.hcomp, LooseBicat.hom_comp_def,
      LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, LooseBicat.associator_hom,
      LooseBicat.associator_inv, Globular.whiskerLeft_def, Globular.whiskerRight_def,
      m₁, n₁, p₁]
  refine (slideCompanionEquiv_eq_iff (F.comp F') (G.comp G') _ _).mpr ?_
  dsimp only [Quiver.Hom, CategoryStruct.comp, Bicategory.toCategoryStruct,
    LooseBicat.categoryStruct, m₁, n₁, p₁, fl, fl', gl, gl']
  rw [hh]
  exact slideCompanionEquiv_vcomp_comp_rhs F F' G G' α β

private theorem slideCompanionEquiv_vcomp {a b c d e e' : D}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    (F : Companion f) (F' : Companion f') (F'' : Companion (f ≫ f'))
    (G : Companion g) (G' : Companion g') (G'' : Companion (g ≫ g'))
    (α : Cell m n f g) (β : Cell n p f' g') :
    let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
    let c' : LooseBicat D := ⟨c⟩; let d' : LooseBicat D := ⟨d⟩
    let e₀ : LooseBicat D := ⟨e⟩; let e₀' : LooseBicat D := ⟨e'⟩
    let m₁ : a' ⟶ b' := m; let n₁ : c' ⟶ d' := n; let p₁ : e₀ ⟶ e₀' := p
    let fl : a' ⟶ c' := F.loose; let fl' : c' ⟶ e₀ := F'.loose; let fl'' : a' ⟶ e₀ := F''.loose
    let gl : b' ⟶ d' := G.loose; let gl' : d' ⟶ e₀' := G'.loose; let gl'' : b' ⟶ e₀' := G''.loose
    (slideCompanionEquiv F'' G'' (vcomp α β rfl rfl) : m₁ ≫ gl'' ⟶ fl'' ≫ p₁) =
      m₁ ◁ ((Companion.compIso G'' G G').hom : gl'' ⟶ gl ≫ gl') ≫
        Bicategory.leftAdjointSquare.hcomp (B := LooseBicat D)
          (slideCompanionEquiv F G α : m₁ ≫ gl ⟶ fl ≫ n₁)
          (slideCompanionEquiv F' G' β : n₁ ≫ gl' ⟶ fl' ≫ p₁) ≫
        ((Companion.compIso F'' F F').inv : fl ≫ fl' ⟶ fl'') ▷ p₁ := by
  intro a' b' c' d' e₀ e₀' m₁ n₁ p₁ fl fl' fl'' gl gl' gl''
  dsimp only [Quiver.Hom, CategoryStruct.comp, Bicategory.homCategory, LooseHom.category,
    a', b', c', d', e₀, e₀', m₁, n₁, p₁, fl, fl', fl'', gl, gl', gl'']
  have hs := slideCompanionEquiv_vcomp_comp F F' G G' α β
  rw [slideCompanionEquiv_congr (F.comp F') F'' (G.comp G') G'' (vcomp α β rfl rfl), hs,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def]
  simp only [Companion.compIso_hom, Companion.compIso_inv, Companion.uniqueUpToIso_inv,
    Companion.comp_loose, Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def]

private theorem associator_vcomp_whiskerLeft_rightUnitor {a b c : D}
    (m : Loose a b) (n : Loose b c) :
    vcomp (associator m n (looseId c)) (hcomp (cellId m) (rightUnitor n))
        (Category.id_comp _) (Category.id_comp _) =
      rightUnitor (m ⊙ n) := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let c' : LooseBicat D := ⟨c⟩
  let m' : a' ⟶ b' := m; let n' : b' ⟶ c' := n
  have hb :
      (α_ m' n' (𝟙 c')).hom ≫ (m' ◁ (ρ_ n').hom) = (ρ_ (m' ≫ n')).hom := by
    bicategory
  dsimp only [Quiver.Hom, CategoryStruct.id, CategoryStruct.comp,
    Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at hb
  simpa only [LooseBicat.hom_comp_def, LooseBicat.associator_hom, LooseBicat.whiskerLeft_def,
    LooseBicat.rightUnitor_hom, Globular.comp_def, Globular.whiskerLeft_def,
    a', b', c', m', n'] using hb

private theorem slideCompanionEquiv_hcomp_rhs {a b c a' b' c' : D}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Companion f) (G : Companion g) (H : Companion h)
    (α : Cell m n f g) (β : Cell m' n' g h) :
    vcomp
        (vcomp (associator m m' H.loose)
          (vcomp (hcomp (cellId m) (slideCompanionEquiv G H β))
            (vcomp (associatorInv m G.loose n')
              (vcomp (hcomp (slideCompanionEquiv F G α) (cellId n'))
                (associator F.loose n n')
                (Category.id_comp _) (Category.id_comp _))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Restriction.ofCompanionLeft F (n ⊙ n')).cell
        (Category.id_comp f) (Category.id_comp (𝟙 c')) =
      vcomp (hcomp (hcomp α β) H.counit) (rightUnitor (n ⊙ n'))
        (Category.comp_id f) (Category.comp_id (𝟙 c')) := by
  rw [Restriction.ofCompanionLeft_cell]
  iterate 4 rw [PseudoDoubleCategory.globular_vcomp_vcomp]
  rw [associator_vcomp_ofCompanionLeft F n n',
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp (𝟙 b'))
      (hh := Category.id_comp (𝟙 c')),
    PseudoDoubleCategory.id_vcomp, slideCompanionEquiv_restriction_slide F G α,
    hcomp_vcomp_cellId (Category.comp_id f) (hcomp α G.counit) (rightUnitor n),
    ← PseudoDoubleCategory.vcomp_assoc (associatorInv m G.loose n')
      (hcomp (hcomp α G.counit) (cellId n')) (hcomp (rightUnitor n) (cellId n'))
      (f₁₂ := f) (g₁₂ := 𝟙 c'),
    ← PseudoDoubleCategory.associatorInv_naturality α G.counit (cellId n'),
    PseudoDoubleCategory.vcomp_assoc (hcomp α (hcomp G.counit (cellId n')))
      (associatorInv n (looseId b') n') (hcomp (rightUnitor n) (cellId n'))
      (f₂₃ := 𝟙 a') (g₂₃ := 𝟙 c'),
    PseudoDoubleCategory.triangle_assoc_comp_right,
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id f) (hg := Category.comp_id g)
      (hh := Category.id_comp (𝟙 c')),
    PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.id_comp g)
      (hh := Category.id_comp (𝟙 c')),
    PseudoDoubleCategory.id_vcomp, slideCompanionEquiv_restriction_slide G H β,
    hcomp_vcomp_right α (hcomp β H.counit) (rightUnitor n') (Category.comp_id (𝟙 c')),
    ← PseudoDoubleCategory.vcomp_assoc (associator m m' H.loose)
      (hcomp α (hcomp β H.counit)) (hcomp (cellId n) (rightUnitor n'))
      (f₁₂ := f) (g₁₂ := 𝟙 c'),
    ← PseudoDoubleCategory.associator_naturality α β H.counit,
    PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp α β) H.counit)
      (associator n n' (looseId c')) (hcomp (cellId n) (rightUnitor n'))
      (f₂₃ := 𝟙 a') (g₂₃ := 𝟙 c'),
    associator_vcomp_whiskerLeft_rightUnitor]

private theorem slideCompanionEquiv_hcomp {a b c a' b' c' : D}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Companion f) (G : Companion g) (H : Companion h)
    (α : Cell m n f g) (β : Cell m' n' g h) :
    let a₀ : LooseBicat D := ⟨a⟩; let b₀ : LooseBicat D := ⟨b⟩; let c₀ : LooseBicat D := ⟨c⟩
    let a₀' : LooseBicat D := ⟨a'⟩; let b₀' : LooseBicat D := ⟨b'⟩; let c₀' : LooseBicat D := ⟨c'⟩
    let m₁ : a₀ ⟶ b₀ := m; let m₁' : b₀ ⟶ c₀ := m'
    let n₁ : a₀' ⟶ b₀' := n; let n₁' : b₀' ⟶ c₀' := n'
    let fl : a₀ ⟶ a₀' := F.loose; let gl : b₀ ⟶ b₀' := G.loose; let hl : c₀ ⟶ c₀' := H.loose
    slideCompanionEquiv F H (hcomp α β) =
      Bicategory.leftAdjointSquare.vcomp (B := LooseBicat D)
        (slideCompanionEquiv F G α : m₁ ≫ gl ⟶ fl ≫ n₁)
        (slideCompanionEquiv G H β : m₁' ≫ hl ⟶ gl ≫ n₁') := by
  intro a₀ b₀ c₀ a₀' b₀' c₀' m₁ m₁' n₁ n₁' fl gl hl
  have hv :
      (Bicategory.leftAdjointSquare.vcomp (B := LooseBicat D)
          (slideCompanionEquiv F G α : m₁ ≫ gl ⟶ fl ≫ n₁)
          (slideCompanionEquiv G H β : m₁' ≫ hl ⟶ gl ≫ n₁') :
        Globular ((m ⊙ m') ⊙ H.loose) (F.loose ⊙ (n ⊙ n'))) =
        vcomp (associator m m' H.loose)
          (vcomp (hcomp (cellId m) (slideCompanionEquiv G H β))
            (vcomp (associatorInv m G.loose n')
              (vcomp (hcomp (slideCompanionEquiv F G α) (cellId n'))
                (associator F.loose n n')
                (Category.id_comp _) (Category.id_comp _))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
    simp only [Bicategory.leftAdjointSquare.vcomp, LooseBicat.hom_comp_def,
      LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def, LooseBicat.associator_hom,
      LooseBicat.associator_inv, Globular.whiskerLeft_def, Globular.whiskerRight_def,
      m₁, m₁', n₁, n₁']
  refine (slideCompanionEquiv_eq_iff F H (hcomp α β) _).mpr ?_
  dsimp only [Quiver.Hom, CategoryStruct.comp, Bicategory.toCategoryStruct,
    LooseBicat.categoryStruct, m₁, m₁', n₁, n₁', fl, gl, hl]
  rw [hv]
  exact slideCompanionEquiv_hcomp_rhs F G H α β

namespace ProarrowDouble

private theorem proarrowCell_ofHom₂_eq_slideCompanionEquiv
    (C : ∀ {a b : D} (f : a ⟶ b), Companion f) {a b : D} {m n : Loose a b}
    (φ : Globular m n) :
    let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
    let m' : a' ⟶ b' := m; let n' : a' ⟶ b' := n
    (m' ◁ (Companion.idIso (C (𝟙 b))).hom ≫ (ρ_ m').hom ≫ φ ≫ (λ_ n').inv ≫
      (Companion.idIso (C (𝟙 a))).inv ▷ n') = slideCompanionEquiv (C (𝟙 a)) (C (𝟙 b)) φ :=
  (slideCompanionEquiv_globular (C (𝟙 a)) (C (𝟙 b)) φ).symm

/-- The forward strict pseudo double functor `D ⥤ ProarrowDouble (TightBicat.toLooseBicatOf C)`. -/
-- Exposed so `obj`, `map`, `mapLoose`, and `mapCell` reduce in `ofEquipmentIsoOf`.
@[expose]
def ofEquipmentFunctorOf (C : ∀ {a b : D} (f : a ⟶ b), Companion f) :
    StrictPseudoDoubleFunctor D (ProarrowDouble (TightBicat.toLooseBicatOf C)) where
  obj a := ⟨⟨a⟩⟩
  map f := InducedCategory.homMk ⟨f⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  mapLoose m := m
  mapCell α := ⟨slideCompanionEquiv (C _) (C _) α⟩
  mapCell_id {a b} m := by
    apply Pseudofunctor.ProarrowCell.ext
    -- Cross the `toLooseBicatOf.obj` and `Cell.cast` wrappers around `m`.
    erw [Cell.cast_rfl, ProarrowDouble.cellId_def, Pseudofunctor.ProarrowCell.cellId_hom]
    have h := slideCompanionEquiv_globular (C (𝟙 a)) (C (𝟙 b)) (cellId m)
    nth_rw 2 [← LooseBicat.hom_id_def (m : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩)] at h
    simp only [Category.id_comp] at h
    exact h
  mapCell_vcomp α β hf hg := by
    subst hf hg
    apply Pseudofunctor.ProarrowCell.ext
    -- Cross the `toLooseBicatOf.obj` and `InducedCategory.homMk` wrappers.
    erw [ProarrowDouble.vcomp_def, Pseudofunctor.ProarrowCell.vcomp_hom,
      Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
    have h := slideCompanionEquiv_vcomp (C _) (C _) (C _) (C _) (C _) (C _) α β
    simp only [Bicategory.leftAdjointSquare.hcomp, Category.assoc] at h
    exact h
  mapUnit _ := CellIso.refl _
  mapComp _ _ := CellIso.refl _
  mapUnit_naturality f := by
    -- Cross the `toLooseBicatOf.obj` and `CellIso.refl` wrappers.
    erw [CellIso.refl_hom, CellIso.refl_hom, PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.id_vcomp]
    apply Pseudofunctor.ProarrowCell.ext
    erw [ProarrowDouble.unitCell_def, Pseudofunctor.ProarrowCell.unitCell_hom]
    have h := slideCompanionEquiv_unitCell (C f) (C f)
    rw [Companion.uniqueUpToIso_self, CellIso.refl_hom] at h
    rw [← LooseBicat.comp₂_def, ← LooseBicat.comp₂_def, ← LooseBicat.hom_id_def,
      ← LooseBicat.leftUnitor_hom, ← LooseBicat.rightUnitor_inv, Category.id_comp] at h
    exact h.symm
  mapComp_naturality α β := by
    -- Cross the `toLooseBicatOf.obj` and `CellIso.refl` wrappers.
    erw [CellIso.refl_hom, CellIso.refl_hom, PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.id_vcomp]
    apply Pseudofunctor.ProarrowCell.ext
    erw [ProarrowDouble.hcomp_def, Pseudofunctor.ProarrowCell.hcomp_hom]
    have h := (slideCompanionEquiv_hcomp (C _) (C _) (C _) α β).symm
    simp only [Bicategory.leftAdjointSquare.vcomp] at h
    exact h
  mapComp_assoc m n p := by
    erw [PrelaxDoubleFunctor.mapGlobular_def, Cell.cast_rfl]
    repeat erw [CellIso.refl_hom]
    erw [Globular.whiskerLeft_def, Globular.whiskerRight_def]
    repeat erw [PseudoDoubleCategory.hcomp_cellId]
    repeat erw [Globular.comp_def]
    repeat erw [PseudoDoubleCategory.vcomp_id]
    repeat erw [PseudoDoubleCategory.id_vcomp]
    apply Pseudofunctor.ProarrowCell.ext
    erw [ProarrowDouble.associator_def, Pseudofunctor.ProarrowCell.associatorCell_eq,
      Pseudofunctor.ProarrowCell.ofHom₂_hom, TightBicat.toLooseBicatOf_mapId,
      TightBicat.toLooseBicatOf_mapId]
    have h := slideCompanionEquiv_globular (C (𝟙 _)) (C (𝟙 _)) (associator m n p)
    nth_rw 2 [← LooseBicat.associator_hom] at h
    exact h
  mapUnit_left m := by
    erw [PrelaxDoubleFunctor.mapGlobular_def, Cell.cast_rfl]
    repeat erw [CellIso.refl_hom]
    erw [Globular.whiskerRight_def, PseudoDoubleCategory.hcomp_cellId]
    repeat erw [Globular.comp_def]
    repeat erw [PseudoDoubleCategory.id_vcomp]
    apply Pseudofunctor.ProarrowCell.ext
    erw [ProarrowDouble.leftUnitor_def, Pseudofunctor.ProarrowCell.leftUnitorCell_eq,
      Pseudofunctor.ProarrowCell.ofHom₂_hom, TightBicat.toLooseBicatOf_mapId,
      TightBicat.toLooseBicatOf_mapId]
    have h := slideCompanionEquiv_globular (C (𝟙 _)) (C (𝟙 _)) (leftUnitor m)
    nth_rw 2 [← LooseBicat.leftUnitor_hom] at h
    exact h
  mapUnit_right m := by
    -- Cross the `toLooseBicatOf.obj` wrapper around `m ⊙ looseId b`.
    erw [PrelaxDoubleFunctor.mapGlobular_def, Cell.cast_rfl]
    repeat erw [CellIso.refl_hom]
    erw [Globular.whiskerLeft_def, PseudoDoubleCategory.hcomp_cellId]
    repeat erw [Globular.comp_def]
    repeat erw [PseudoDoubleCategory.id_vcomp]
    apply Pseudofunctor.ProarrowCell.ext
    erw [ProarrowDouble.rightUnitor_def, Pseudofunctor.ProarrowCell.rightUnitorCell_eq,
      Pseudofunctor.ProarrowCell.ofHom₂_hom, TightBicat.toLooseBicatOf_mapId,
      TightBicat.toLooseBicatOf_mapId]
    have h := slideCompanionEquiv_globular (C (𝟙 _)) (C (𝟙 _)) (rightUnitor m)
    nth_rw 2 [← LooseBicat.rightUnitor_hom] at h
    exact h
  mapLoose_id _ := rfl
  mapLoose_comp _ _ := rfl
  mapUnit_eq_eqToIso _ := (GlobularIso.eqToIso_rfl _).symm
  mapComp_eq_eqToIso _ _ := (GlobularIso.eqToIso_rfl _).symm

@[simp]
theorem ofEquipmentFunctorOf_obj (C : ∀ {a b : D} (f : a ⟶ b), Companion f) (a : D) :
    (ofEquipmentFunctorOf C).obj a = ⟨⟨a⟩⟩ := (rfl)

@[simp]
theorem ofEquipmentFunctorOf_map (C : ∀ {a b : D} (f : a ⟶ b), Companion f) {a b : D} (f : a ⟶ b) :
    (ofEquipmentFunctorOf C).map f =
      (InducedCategory.homMk (⟨f⟩ : (⟨a⟩ : TightBicat D) ⟶ ⟨b⟩) :
        (ofEquipmentFunctorOf C).obj a ⟶ (ofEquipmentFunctorOf C).obj b) := (rfl)

@[simp]
theorem ofEquipmentFunctorOf_mapLoose (C : ∀ {a b : D} (f : a ⟶ b), Companion f)
    {a b : D} (m : Loose a b) :
    (ofEquipmentFunctorOf C).mapLoose m = m := (rfl)

@[simp]
theorem ofEquipmentFunctorOf_mapCell (C : ∀ {a b : D} (f : a ⟶ b), Companion f)
    {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    (ofEquipmentFunctorOf C).mapCell α = ⟨slideCompanionEquiv (C f) (C g) α⟩ := (rfl)

private theorem slideCompanionEquiv_symm_ofHom₂
    (C : ∀ {a b : D} (f : a ⟶ b), Companion f) {a b : D} {m n : Loose a b}
    (φ : Globular m n) :
    (slideCompanionEquiv (C (𝟙 a)) (C (𝟙 b))).symm
      (Pseudofunctor.ProarrowCell.ofHom₂ (TightBicat.toLooseBicatOf C)
        (a := ⟨a⟩) (b := ⟨b⟩) (m := m) (n := n) φ).hom = φ := by
  apply (slideCompanionEquiv (C (𝟙 a)) (C (𝟙 b))).injective
  erw [Equiv.apply_symm_apply, Pseudofunctor.ProarrowCell.ofHom₂_hom,
    TightBicat.toLooseBicatOf_mapId, TightBicat.toLooseBicatOf_mapId]
  exact (slideCompanionEquiv_globular (C (𝟙 a)) (C (𝟙 b)) φ).symm

private theorem ofEquipmentFunctorOf_mapCell_symm
    (C : ∀ {a b : D} (f : a ⟶ b), Companion f)
    {a b c d : ProarrowDouble (TightBicat.toLooseBicatOf C)}
    {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} (γ : Cell m n f g) :
    ((ofEquipmentFunctorOf C).mapCell
      ((slideCompanionEquiv (C f.hom.hom) (C g.hom.hom)).symm γ.hom) : Cell m n f g) = γ :=
  Pseudofunctor.ProarrowCell.ext (by erw [ofEquipmentFunctorOf_mapCell, Equiv.apply_symm_apply])

/-- The inverse strict pseudo double functor `ProarrowDouble (TightBicat.toLooseBicatOf C) ⥤ D`. -/
-- Exposed so `obj`, `map`, `mapLoose`, and `mapCell` reduce in `ofEquipmentIsoOf`.
@[expose]
def toEquipmentFunctorOf (C : ∀ {a b : D} (f : a ⟶ b), Companion f) :
    StrictPseudoDoubleFunctor (ProarrowDouble (TightBicat.toLooseBicatOf C)) D where
  obj a := a.obj.obj
  map f := f.hom.hom
  map_id _ := rfl
  map_comp _ _ := rfl
  mapLoose m := m
  mapCell β := (slideCompanionEquiv (C _) (C _)).symm β.hom
  mapCell_id m := by
    apply (slideCompanionEquiv (C _) (C _)).injective
    -- Cross the `toLooseBicatOf.obj` and `Cell.cast` wrappers around `m`.
    erw [Equiv.apply_symm_apply, Cell.cast_rfl]
    have h := congrArg Pseudofunctor.ProarrowCell.hom ((ofEquipmentFunctorOf C).mapCell_id m)
    erw [Cell.cast_rfl] at h
    exact h.symm
  mapCell_vcomp α β hf hg := by
    subst hf hg
    apply (slideCompanionEquiv (C _) (C _)).injective
    erw [Equiv.apply_symm_apply]
    have h := congrArg Pseudofunctor.ProarrowCell.hom
      ((ofEquipmentFunctorOf C).mapCell_vcomp
        ((slideCompanionEquiv (C _) (C _)).symm α.hom)
        ((slideCompanionEquiv (C _) (C _)).symm β.hom) rfl rfl)
    erw [ofEquipmentFunctorOf_mapCell_symm C α, ofEquipmentFunctorOf_mapCell_symm C β] at h
    exact h.symm
  mapUnit _ := CellIso.refl _
  mapComp _ _ := CellIso.refl _
  mapUnit_naturality f := by
    erw [CellIso.refl_hom, CellIso.refl_hom, PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.id_vcomp]
    apply (slideCompanionEquiv (C _) (C _)).injective
    erw [Equiv.apply_symm_apply]
    have h := (ofEquipmentFunctorOf C).mapUnit_naturality f.hom.hom
    erw [CellIso.refl_hom, CellIso.refl_hom, PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.id_vcomp] at h
    exact (congrArg Pseudofunctor.ProarrowCell.hom h).symm
  mapComp_naturality α β := by
    erw [CellIso.refl_hom, CellIso.refl_hom, PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.id_vcomp]
    apply (slideCompanionEquiv (C _) (C _)).injective
    erw [Equiv.apply_symm_apply]
    have h := (ofEquipmentFunctorOf C).mapComp_naturality
      ((slideCompanionEquiv (C _) (C _)).symm α.hom)
      ((slideCompanionEquiv (C _) (C _)).symm β.hom)
    erw [CellIso.refl_hom, CellIso.refl_hom, PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.id_vcomp] at h
    erw [ofEquipmentFunctorOf_mapCell_symm C α, ofEquipmentFunctorOf_mapCell_symm C β] at h
    exact (congrArg Pseudofunctor.ProarrowCell.hom h).symm
  mapComp_assoc m n p := by
    erw [PrelaxDoubleFunctor.mapGlobular_def, Cell.cast_rfl]
    repeat erw [CellIso.refl_hom]
    erw [Globular.whiskerLeft_def, Globular.whiskerRight_def]
    repeat erw [PseudoDoubleCategory.hcomp_cellId]
    repeat erw [Globular.comp_def]
    repeat erw [PseudoDoubleCategory.vcomp_id]
    repeat erw [PseudoDoubleCategory.id_vcomp]
    erw [ProarrowDouble.associator_def, Pseudofunctor.ProarrowCell.associatorCell_eq,
      LooseBicat.associator_hom]
    exact slideCompanionEquiv_symm_ofHom₂ C (PseudoDoubleCategoryStruct.associator (D := D) m n p)
  mapUnit_left m := by
    erw [PrelaxDoubleFunctor.mapGlobular_def, Cell.cast_rfl]
    repeat erw [CellIso.refl_hom]
    erw [Globular.whiskerRight_def, PseudoDoubleCategory.hcomp_cellId]
    repeat erw [Globular.comp_def]
    repeat erw [PseudoDoubleCategory.id_vcomp]
    erw [ProarrowDouble.leftUnitor_def, Pseudofunctor.ProarrowCell.leftUnitorCell_eq,
      LooseBicat.leftUnitor_hom]
    exact slideCompanionEquiv_symm_ofHom₂ C (PseudoDoubleCategoryStruct.leftUnitor (D := D) m)
  mapUnit_right m := by
    erw [PrelaxDoubleFunctor.mapGlobular_def, Cell.cast_rfl]
    repeat erw [CellIso.refl_hom]
    erw [Globular.whiskerLeft_def, PseudoDoubleCategory.hcomp_cellId]
    repeat erw [Globular.comp_def]
    repeat erw [PseudoDoubleCategory.id_vcomp]
    erw [ProarrowDouble.rightUnitor_def, Pseudofunctor.ProarrowCell.rightUnitorCell_eq,
      LooseBicat.rightUnitor_hom]
    exact slideCompanionEquiv_symm_ofHom₂ C (PseudoDoubleCategoryStruct.rightUnitor (D := D) m)
  mapLoose_id _ := rfl
  mapLoose_comp _ _ := rfl
  mapUnit_eq_eqToIso _ := (GlobularIso.eqToIso_rfl _).symm
  mapComp_eq_eqToIso _ _ := (GlobularIso.eqToIso_rfl _).symm

@[simp]
theorem toEquipmentFunctorOf_obj (C : ∀ {a b : D} (f : a ⟶ b), Companion f)
    (a : ProarrowDouble (TightBicat.toLooseBicatOf C)) :
    (toEquipmentFunctorOf C).obj a = a.obj.obj := (rfl)

@[simp]
theorem toEquipmentFunctorOf_map (C : ∀ {a b : D} (f : a ⟶ b), Companion f)
    {a b : ProarrowDouble (TightBicat.toLooseBicatOf C)} (f : a ⟶ b) :
    (toEquipmentFunctorOf C).map f = f.hom.hom := (rfl)

@[simp]
theorem toEquipmentFunctorOf_mapLoose (C : ∀ {a b : D} (f : a ⟶ b), Companion f)
    {a b : ProarrowDouble (TightBicat.toLooseBicatOf C)} (m : Loose a b) :
    (toEquipmentFunctorOf C).mapLoose m = m := (rfl)

@[simp]
theorem toEquipmentFunctorOf_mapCell (C : ∀ {a b : D} (f : a ⟶ b), Companion f)
    {a b c d : ProarrowDouble (TightBicat.toLooseBicatOf C)}
    {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} (β : Cell m n f g) :
    (toEquipmentFunctorOf C).mapCell β =
      (slideCompanionEquiv (C f.hom.hom) (C g.hom.hom)).symm β.hom := (rfl)

/-- The round-trip strict isomorphism of pseudo double categories between `D` and
`ProarrowDouble (TightBicat.toLooseBicatOf C)`, which is the identity on objects, tight arrows,
and loose arrows up to wrapper constructors. -/
def ofEquipmentIsoOf (C : ∀ {a b : D} (f : a ⟶ b), Companion f) :
    PseudoDoubleIso D (ProarrowDouble (TightBicat.toLooseBicatOf C)) where
  hom := ofEquipmentFunctorOf C
  inv := toEquipmentFunctorOf C
  hom_inv_id := by
    apply StrictPseudoDoubleFunctor.ext_toPrelax
    rw [StrictPseudoDoubleFunctor.comp_toPrelaxDoubleFunctor,
      StrictPseudoDoubleFunctor.id_toPrelaxDoubleFunctor]
    refine PrelaxDoubleFunctor.hext ?_ (fun _ => ?_) (fun α => ?_)
    · rw [PrelaxDoubleFunctor.comp_toFunctor, PrelaxDoubleFunctor.id_toFunctor]
      exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
    · rw [PrelaxDoubleFunctor.comp_mapLoose, PrelaxDoubleFunctor.id_mapLoose]
      rfl
    · rw [PrelaxDoubleFunctor.comp_mapCell, PrelaxDoubleFunctor.id_mapCell]
      exact heq_of_eq ((slideCompanionEquiv (C _) (C _)).symm_apply_apply α)
  inv_hom_id := by
    apply StrictPseudoDoubleFunctor.ext_toPrelax
    rw [StrictPseudoDoubleFunctor.comp_toPrelaxDoubleFunctor,
      StrictPseudoDoubleFunctor.id_toPrelaxDoubleFunctor]
    refine PrelaxDoubleFunctor.hext ?_ (fun _ => ?_) (fun β => ?_)
    · rw [PrelaxDoubleFunctor.comp_toFunctor, PrelaxDoubleFunctor.id_toFunctor]
      exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
    · rw [PrelaxDoubleFunctor.comp_mapLoose, PrelaxDoubleFunctor.id_mapLoose]
      rfl
    · rw [PrelaxDoubleFunctor.comp_mapCell, PrelaxDoubleFunctor.id_mapCell]
      exact heq_of_eq (Pseudofunctor.ProarrowCell.ext
        ((slideCompanionEquiv (C _) (C _)).apply_symm_apply β.hom))

@[simp]
theorem ofEquipmentIsoOf_hom (C : ∀ {a b : D} (f : a ⟶ b), Companion f) :
    (ofEquipmentIsoOf C).hom = ofEquipmentFunctorOf C := (rfl)

@[simp]
theorem ofEquipmentIsoOf_inv (C : ∀ {a b : D} (f : a ⟶ b), Companion f) :
    (ofEquipmentIsoOf C).inv = toEquipmentFunctorOf C := (rfl)

/-- The canonical round-trip strict isomorphism of pseudo double categories between `D` and
`ProarrowDouble (TightBicat.toLooseBicat D)`. -/
noncomputable def ofEquipmentIso (D : Type u) [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] [HasCompanions D] :
    PseudoDoubleIso D (ProarrowDouble (TightBicat.toLooseBicat D)) :=
  ofEquipmentIsoOf Companion.choose

@[simp]
theorem ofEquipmentIso_hom [HasCompanions D] :
    (ofEquipmentIso D).hom = ofEquipmentFunctorOf Companion.choose := (rfl)

@[simp]
theorem ofEquipmentIso_inv [HasCompanions D] :
    (ofEquipmentIso D).inv = toEquipmentFunctorOf Companion.choose := (rfl)

end ProarrowDouble

end RoundTrip

end TauCeti
