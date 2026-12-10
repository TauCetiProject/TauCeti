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
  -- Pull `H.counit` past the associator by naturality, apply `associator_vcomp_leftUnitor`,
  -- and reassemble `(H.comp F).counit`.
  rw [Restriction.ofCompanionLeft_cell, Restriction.ofCompanionLeft_cell,
    Restriction.ofCompanionLeft_cell, Companion.comp_counit,
    ← PseudoDoubleCategory.vcomp_assoc (vcomp (hcomp H.counit (cellId (F.loose ⊙ n)))
        (leftUnitor (F.loose ⊙ n)))
      (hcomp F.counit (cellId n)) (leftUnitor n) (f₁₂ := h ≫ f) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.vcomp_assoc (associator H.loose F.loose n) _ (leftUnitor n)
      (f₁₂ := h ≫ f) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.vcomp_assoc (associator H.loose F.loose n)
      (vcomp (hcomp H.counit (cellId (F.loose ⊙ n))) (leftUnitor (F.loose ⊙ n)))
      (hcomp F.counit (cellId n)) (f₁₂ := h) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.vcomp_assoc (associator H.loose F.loose n)
      (hcomp H.counit (cellId (F.loose ⊙ n))) (leftUnitor (F.loose ⊙ n))
      (f₁₂ := h) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.hcomp_cellId F.loose n,
    ← PseudoDoubleCategory.associator_naturality H.counit (cellId F.loose) (cellId n),
    PseudoDoubleCategory.vcomp_assoc _ (associator (looseId a) F.loose n)
      (leftUnitor (F.loose ⊙ n)) (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 d),
    PseudoDoubleCategory.associator_vcomp_leftUnitor,
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id h) (hg := Category.id_comp (𝟙 c))
      (hh := Category.id_comp (𝟙 d)),
    PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.interchange (hf := rfl) (hg := Category.comp_id (𝟙 c))
      (hh := Category.id_comp (𝟙 d)),
    PseudoDoubleCategory.id_vcomp]
  -- Both sides agree up to proof irrelevance on the tight frame equality arguments of `vcomp`.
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

private theorem associator_leftUnitor_ofConjointRight_mid {a c b : D}
    (m : Loose a c) {g : b ⟶ c} (G : Conjoint g) :
    vcomp (vcomp (associator (looseId a) m G.loose) (leftUnitor (m ⊙ G.loose))
        (Category.id_comp _) (Category.id_comp _))
      (Restriction.ofConjointRight m G).cell
      (Category.id_comp (𝟙 a)) (Category.id_comp g) =
    vcomp (hcomp (cellId (looseId a ⊙ m)) G.counit)
      (vcomp (rightUnitor (looseId a ⊙ m)) (leftUnitor m)
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 c)))
      (Category.comp_id (𝟙 a)) (Category.comp_id g) := by
  rw [PseudoDoubleCategory.associator_vcomp_leftUnitor,
    Restriction.hcomp_vcomp_ofConjointRight_cell (leftUnitor m) G,
    Restriction.ofConjointRight_cell,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId (looseId a ⊙ m)) G.counit)
      (rightUnitor (looseId a ⊙ m)) (leftUnitor m) (f₁₂ := 𝟙 a) (g₁₂ := g)]
  -- Both sides agree up to proof irrelevance on the tight frame equality arguments of `vcomp`.
  rfl

private theorem associator_vcomp_ofCompanionLeft_ofConjointRight {a' a c b : D}
    {h : a' ⟶ a} (H : Companion h) (m : Loose a c) {g : b ⟶ c} (G : Conjoint g) :
    vcomp (associator H.loose m G.loose)
        (vcomp (Restriction.ofCompanionLeft H (m ⊙ G.loose)).cell
          (Restriction.ofConjointRight m G).cell (Category.comp_id h) (Category.id_comp g))
        (Category.id_comp h) (Category.id_comp g) =
      vcomp (Restriction.ofConjointRight (H.loose ⊙ m) G).cell
        (Restriction.ofCompanionLeft H m).cell (Category.id_comp h) (Category.comp_id g) := by
  -- Pull `H.counit` past the associator, rewrite the middle unitor with `G` via
  -- `associator_leftUnitor_ofConjointRight_mid`, then slide `G.counit` past `ofCompanionLeft H m`.
  rw [Restriction.ofCompanionLeft_cell, Restriction.ofConjointRight_cell,
    Restriction.ofConjointRight_cell, Restriction.ofCompanionLeft_cell,
    ← PseudoDoubleCategory.vcomp_assoc (associator H.loose m G.loose)
      (vcomp (hcomp H.counit (cellId (m ⊙ G.loose))) (leftUnitor (m ⊙ G.loose)))
      (vcomp (hcomp (cellId m) G.counit) (rightUnitor m)) (f₁₂ := h) (g₁₂ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (associator H.loose m G.loose)
      (hcomp H.counit (cellId (m ⊙ G.loose))) (leftUnitor (m ⊙ G.loose))
      (f₁₂ := h) (g₁₂ := 𝟙 b),
    ← PseudoDoubleCategory.hcomp_cellId m G.loose,
    ← PseudoDoubleCategory.associator_naturality H.counit (cellId m) (cellId G.loose),
    PseudoDoubleCategory.vcomp_assoc _ (associator (looseId a) m G.loose)
      (leftUnitor (m ⊙ G.loose)) (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
    PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp H.counit (cellId m)) (cellId G.loose)) _
      (vcomp (hcomp (cellId m) G.counit) (rightUnitor m)) (f₂₃ := 𝟙 a) (g₂₃ := g),
    ← Restriction.ofConjointRight_cell m G,
    associator_leftUnitor_ofConjointRight_mid,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp H.counit (cellId m)) (cellId G.loose))
      (hcomp (cellId (looseId a ⊙ m)) G.counit) _ (f₁₂ := h) (g₁₂ := g),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id h) (hg := Category.id_comp (𝟙 c))
      (hh := Category.id_comp g),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]
  conv_lhs =>
    rw [← PseudoDoubleCategory.id_vcomp (hcomp H.counit (cellId m)),
      ← PseudoDoubleCategory.vcomp_id G.counit,
      PseudoDoubleCategory.interchange (hf := Category.id_comp h) (hg := Category.id_comp (𝟙 c))
        (hh := Category.comp_id g)]
  rw [PseudoDoubleCategory.vcomp_assoc (hcomp (cellId (H.loose ⊙ m)) G.counit)
      (hcomp (hcomp H.counit (cellId m)) (cellId (looseId c))) _ (f₂₃ := h) (g₂₃ := 𝟙 c),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp H.counit (cellId m)) (cellId (looseId c)))
      (rightUnitor (looseId a ⊙ m)) (leftUnitor m) (f₁₂ := h) (g₁₂ := 𝟙 c),
    ← PseudoDoubleCategory.unitCell_id c,
    PseudoDoubleCategory.rightUnitor_naturality (hcomp H.counit (cellId m)),
    PseudoDoubleCategory.vcomp_assoc (rightUnitor (H.loose ⊙ m)) (hcomp H.counit (cellId m))
      (leftUnitor m) (f₂₃ := h) (g₂₃ := 𝟙 c),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId (H.loose ⊙ m)) G.counit)
      (rightUnitor (H.loose ⊙ m)) _ (f₁₂ := 𝟙 a') (g₁₂ := g)]
  -- Both sides agree up to proof irrelevance on the tight frame equality arguments of `vcomp`.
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
  let r' : (⟨d⟩ : LooseBicat D) ⟶ ⟨b⟩ := r
  let s' : (⟨b⟩ : LooseBicat D) ⟶ ⟨b'⟩ := s
  ((e₁ ▷ᵢ m') ▷ᵢ y) ≪≫
    (((p' ≫ q') ≫ m') ◁ᵢ e₂) ≪≫
    ((α_ p' q' m') ▷ᵢ (r' ≫ s')) ≪≫
    (α_ (p' ≫ (q' ≫ m')) r' s').symm ≪≫
    ((α_ p' (q' ≫ m') r') ▷ᵢ s')

/-- Explicit isomorphism in `LooseBicat D` comparing `(HF.loose ⊙ n) ⊙ KG.loose` with the
iterated restriction `(H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose)) ⊙ K.loose`. -/
def Restriction.compOfCompanionConjointIso {a' a c b' b d : D} {h : a' ⟶ a} {f : a ⟶ c}
    {k : b' ⟶ b} {g : b ⟶ d} (HF : Companion (h ≫ f)) (H : Companion h) (F : Companion f)
    (KG : Conjoint (k ≫ g)) (K : Conjoint k) (G : Conjoint g) (n : Loose c d) :
    Iso (C := LooseHom a' b') ((HF.loose ⊙ n) ⊙ KG.loose)
      ((H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose)) ⊙ K.loose) :=
  compReassocIso (HF.compIso H F) (KG.compIso K G) n

private theorem restrictCompExplicitIso_hom_vcomp_step1 {a' a c b' b d : D} {h : a' ⟶ a}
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

private theorem restrictCompExplicitIso_hom_vcomp_step2_slide {a' a c b' b d : D}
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
  let cK := (Restriction.ofConjointRight (H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose)) K).cell
  let cK' := (Restriction.ofConjointRight ((H.loose ⊙ (F.loose ⊙ n)) ⊙ G.loose) K).cell
  let α := associator H.loose (F.loose ⊙ n) G.loose
  let mid := vcomp cH (vcomp cG cF (Category.id_comp f) (Category.comp_id g))
    rfl (Category.id_comp g)
  have step1 :
      vcomp (hcomp α (cellId K.loose)) (vcomp cK mid (Category.id_comp (h ≫ f)) rfl)
          (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
        vcomp (vcomp (hcomp α (cellId K.loose)) cK (Category.id_comp (𝟙 a')) (Category.id_comp k))
          mid (Category.id_comp (h ≫ f)) rfl :=
    (PseudoDoubleCategory.vcomp_assoc _ _ _).symm
  have step2 := congrArg
    (fun z : Cell (((H.loose ⊙ (F.loose ⊙ n)) ⊙ G.loose) ⊙ K.loose)
        (H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose)) (𝟙 a') k =>
      vcomp z mid (Category.id_comp (h ≫ f)) rfl)
    (Restriction.hcomp_vcomp_ofConjointRight_cell α K)
  have step3 :
      vcomp (vcomp cK' α (Category.comp_id (𝟙 a')) (Category.comp_id k)) mid
          (Category.id_comp (h ≫ f)) rfl =
        vcomp cK' (vcomp α mid (Category.id_comp (h ≫ f)) (Category.id_comp g))
          (Category.id_comp (h ≫ f)) rfl :=
    PseudoDoubleCategory.vcomp_assoc _ _ _ (f₂₃ := h ≫ f) (g₂₃ := g)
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
  exact step1.trans (step2.trans (step3.trans step4))

private theorem restrictCompExplicitIso_hom_vcomp_step2 {a' a c b' b d : D} {h : a' ⟶ a}
    {f : a ⟶ c} {k : b' ⟶ b} {g : b ⟶ d} (H : Companion h) (F : Companion f)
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
        (vcomp (Restriction.ofConjointRight (H.loose ⊙ (F.loose ⊙ n)) G).cell
          (vcomp (Restriction.ofCompanionLeft H (F.loose ⊙ n)).cell
            (Restriction.ofCompanionLeft F n).cell rfl (Category.id_comp (𝟙 d)))
          (Category.id_comp (h ≫ f)) (Category.comp_id g))
        (Category.id_comp (h ≫ f)) rfl := by
  -- Slide `associator` past `ofConjointRight ... K`, then swap `ofCompanionLeft H` past
  -- `ofConjointRight ... G` via `associator_vcomp_ofCompanionLeft_ofConjointRight`.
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
      (associator_vcomp_ofCompanionLeft_ofConjointRight H (F.loose ⊙ n) G)).trans ?_
    exact PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := h) (g₁₂ := g) (f₂₃ := h ≫ f) (g₂₃ := 𝟙 d)
  exact (restrictCompExplicitIso_hom_vcomp_step2_slide H F K G n).trans
    (congrArg (fun z : Cell ((H.loose ⊙ (F.loose ⊙ n)) ⊙ G.loose) n (h ≫ f) g =>
      vcomp (Restriction.ofConjointRight ((H.loose ⊙ (F.loose ⊙ n)) ⊙ G.loose) K).cell
        z (Category.id_comp (h ≫ f)) rfl) hswap)

private theorem restrictCompExplicitIso_hom_vcomp_step3_aux {a' a c b' b d : D} {h : a' ⟶ a}
    {f : a ⟶ c} {k : b' ⟶ b} {g : b ⟶ d} (H : Companion h) (F : Companion f)
    (K : Conjoint k) (G : Conjoint g) (n : Loose c d) :
    vcomp (hcomp (associator H.loose F.loose n) (cellId (K.comp G).loose))
        (vcomp (Restriction.ofConjointRight (H.loose ⊙ (F.loose ⊙ n)) (K.comp G)).cell
          (vcomp (Restriction.ofCompanionLeft H (F.loose ⊙ n)).cell
            (Restriction.ofCompanionLeft F n).cell rfl (Category.id_comp (𝟙 d)))
          (Category.id_comp (h ≫ f)) (Category.comp_id (k ≫ g)))
        (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
      vcomp (Restriction.ofConjointRight ((H.loose ⊙ F.loose) ⊙ n) (K.comp G)).cell
        (vcomp (associator H.loose F.loose n)
          (vcomp (Restriction.ofCompanionLeft H (F.loose ⊙ n)).cell
            (Restriction.ofCompanionLeft F n).cell rfl (Category.id_comp (𝟙 d)))
          (Category.id_comp (h ≫ f)) (Category.id_comp (𝟙 d)))
        (Category.id_comp (h ≫ f)) (Category.comp_id (k ≫ g)) := by
  -- Slide `associator H.loose F.loose n` past `ofConjointRight ... (K.comp G)`.
  let tail := vcomp (Restriction.ofCompanionLeft H (F.loose ⊙ n)).cell
    (Restriction.ofCompanionLeft F n).cell rfl (Category.id_comp (𝟙 d))
  let cKG := (Restriction.ofConjointRight (H.loose ⊙ (F.loose ⊙ n)) (K.comp G)).cell
  let cKG' := (Restriction.ofConjointRight ((H.loose ⊙ F.loose) ⊙ n) (K.comp G)).cell
  let α := associator H.loose F.loose n
  have step1 :
      vcomp (hcomp α (cellId (K.comp G).loose))
          (vcomp cKG tail (Category.id_comp (h ≫ f)) (Category.comp_id (k ≫ g)))
          (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
        vcomp (vcomp (hcomp α (cellId (K.comp G).loose)) cKG
            (Category.id_comp (𝟙 a')) (Category.id_comp (k ≫ g)))
          tail (Category.id_comp (h ≫ f)) (Category.comp_id (k ≫ g)) :=
    (PseudoDoubleCategory.vcomp_assoc _ _ _).symm
  have step2 := congrArg
    (fun z : Cell (((H.loose ⊙ F.loose) ⊙ n) ⊙ (K.comp G).loose) (H.loose ⊙ (F.loose ⊙ n))
        (𝟙 a') (k ≫ g) =>
      vcomp z tail (Category.id_comp (h ≫ f)) (Category.comp_id (k ≫ g)))
    (Restriction.hcomp_vcomp_ofConjointRight_cell α (K.comp G))
  have step3 :
      vcomp (vcomp cKG' α (Category.comp_id (𝟙 a')) (Category.comp_id (k ≫ g))) tail
          (Category.id_comp (h ≫ f)) (Category.comp_id (k ≫ g)) =
        vcomp cKG' (vcomp α tail (Category.id_comp (h ≫ f)) (Category.id_comp (𝟙 d)))
          (Category.id_comp (h ≫ f)) (Category.comp_id (k ≫ g)) :=
    PseudoDoubleCategory.vcomp_assoc _ _ _ (f₂₃ := h ≫ f) (g₂₃ := 𝟙 d)
  exact step1.trans (step2.trans step3)

private theorem restrictCompExplicitIso_hom_vcomp_step3_cancel {a' a c b' b d : D} {h : a' ⟶ a}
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

private theorem restrictCompExplicitIso_hom_vcomp_step3_h1 {a' a c b' b d : D} {h : a' ⟶ a}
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
  let cKG := (Restriction.ofConjointRight (H.loose ⊙ (F.loose ⊙ n)) (K.comp G)).cell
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
    (restrictCompExplicitIso_hom_vcomp_step3_cancel H F K G n))
  have h2 :
      vcomp (hcomp α (cellId (G.loose ⊙ K.loose)))
          (vcomp cKG tail (Category.id_comp (h ≫ f)) (Category.comp_id (k ≫ g)))
          (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
        vcomp (hcomp α (cellId (K.comp G).loose))
          (vcomp cKG tail (Category.id_comp (h ≫ f)) (Category.comp_id (k ≫ g)))
          (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) := by
    cases Conjoint.comp_loose K G
    rfl
  exact h1.trans h2

private theorem restrictCompExplicitIso_hom_vcomp_step3 {a' a c b' b d : D} {h : a' ⟶ a}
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
  exact (restrictCompExplicitIso_hom_vcomp_step3_h1 H F K G n).trans
    ((restrictCompExplicitIso_hom_vcomp_step3_aux H F K G n).trans h1)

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
  have hs :
      vcomp (hcomp (hcomp (HF.compIso H F).hom (cellId n)) (cellId KG.loose))
          (hcomp (cellId ((H.loose ⊙ F.loose) ⊙ n)) (KG.compIso K G).hom)
          (Category.id_comp _) (Category.id_comp _) =
        hcomp (hcomp (HF.compIso H F).hom (cellId n)) (KG.compIso K G).hom := by
    rw [← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.id_comp _),
      PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]
  simp only [Restriction.compOfCompanionConjointIso, compReassocIso, Iso.trans_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom, Iso.symm_hom,
    LooseHom.comp_def, LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def]
  -- Normalize `LooseBicat` 1-cell projections so `vcomp_assoc` sees loose composites.
  dsimp only [Quiver.Hom, CategoryStruct.comp, CategoryStruct.id, Bicategory.homCategory,
    LooseHom.category, Bicategory.toCategoryStruct, LooseBicat.categoryStruct]
  rw [← PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp (HF.compIso H F).hom (cellId n))
        (cellId KG.loose))
      (hcomp (cellId ((H.loose ⊙ F.loose) ⊙ n)) (KG.compIso K G).hom) _
      (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 b'),
    hs,
    ← PseudoDoubleCategory.vcomp_assoc
      (hcomp (associator H.loose F.loose n) (cellId (G.loose ⊙ K.loose)))
      (associatorInv (H.loose ⊙ (F.loose ⊙ n)) G.loose K.loose) _
      (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 b')]

private theorem restrictCompExplicitIso_hom_vcomp_expand {a' a c b' b d : D} {h : a' ⟶ a}
    {f : a ⟶ c} {k : b' ⟶ b} {g : b ⟶ d} (HF : Companion (h ≫ f)) (H : Companion h)
    (F : Companion f) (KG : Conjoint (k ≫ g)) (K : Conjoint k) (G : Conjoint g) (n : Loose c d) :
    vcomp (Restriction.compOfCompanionConjointIso HF H F KG K G n).hom
        (vcomp (Restriction.ofCompanionConjoint H ((F.loose ⊙ n) ⊙ G.loose) K).cell
          (Restriction.ofCompanionConjoint F n G).cell rfl rfl)
        (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
      vcomp (hcomp (hcomp (HF.compIso H F).hom (cellId n)) (KG.compIso K G).hom)
        (vcomp
          (vcomp (hcomp (associator H.loose F.loose n) (cellId (G.loose ⊙ K.loose)))
            (associatorInv (H.loose ⊙ (F.loose ⊙ n)) G.loose K.loose)
            (Category.id_comp _) (Category.id_comp _))
          (vcomp (hcomp (associator H.loose (F.loose ⊙ n) G.loose) (cellId K.loose))
            (vcomp (Restriction.ofConjointRight (H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose)) K).cell
              (vcomp (Restriction.ofCompanionLeft H ((F.loose ⊙ n) ⊙ G.loose)).cell
                (vcomp (Restriction.ofConjointRight (F.loose ⊙ n) G).cell
                  (Restriction.ofCompanionLeft F n).cell
                  (Category.id_comp f) (Category.comp_id g))
                rfl (Category.id_comp g))
              (Category.id_comp (h ≫ f)) rfl)
            (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)))
          (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)))
        (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) := by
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
  refine (congrArg (fun z :
      Cell ((H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose)) ⊙ K.loose) n (h ≫ f) (k ≫ g) =>
      vcomp (Restriction.compOfCompanionConjointIso HF H F KG K G n).hom
        z (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g))) hmid).trans ?_
  rw [restrictCompExplicitIso_hom_eq]
  have hassoc1 :
      vcomp (vcomp compIsoH (vcomp a1 a2 (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          tail (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
        vcomp compIsoH (vcomp (vcomp a1 a2 (Category.id_comp _) (Category.id_comp _))
            tail (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)))
          (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) :=
    PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 b')
      (f₂₃ := h ≫ f) (g₂₃ := k ≫ g)
  have hassoc2 :
      vcomp (vcomp a1 a2 (Category.id_comp _) (Category.id_comp _)) tail
          (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
        vcomp a1 (vcomp a2 tail (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)))
          (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) :=
    PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 b')
      (f₂₃ := h ≫ f) (g₂₃ := k ≫ g)
  exact hassoc1.trans (congrArg (fun z :
      Cell (((H.loose ⊙ F.loose) ⊙ n) ⊙ (G.loose ⊙ K.loose)) n (h ≫ f) (k ≫ g) =>
      vcomp compIsoH z (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)))
    hassoc2)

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
  have h23 :
      vcomp
          (vcomp (hcomp (associator H.loose F.loose n) (cellId (G.loose ⊙ K.loose)))
            (associatorInv (H.loose ⊙ (F.loose ⊙ n)) G.loose K.loose)
            (Category.id_comp _) (Category.id_comp _))
          (vcomp (hcomp (associator H.loose (F.loose ⊙ n) G.loose) (cellId K.loose))
            (vcomp (Restriction.ofConjointRight (H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose)) K).cell
              (vcomp (Restriction.ofCompanionLeft H ((F.loose ⊙ n) ⊙ G.loose)).cell
                (vcomp (Restriction.ofConjointRight (F.loose ⊙ n) G).cell
                  (Restriction.ofCompanionLeft F n).cell
                  (Category.id_comp f) (Category.comp_id g))
                rfl (Category.id_comp g))
              (Category.id_comp (h ≫ f)) rfl)
            (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)))
          (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
        (Restriction.ofCompanionConjoint (H.comp F) n (K.comp G)).cell :=
    (congrArg (fun z => vcomp _ z (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)))
      (restrictCompExplicitIso_hom_vcomp_step2 H F K G n)).trans
      (restrictCompExplicitIso_hom_vcomp_step3 H F K G n)
  exact ((restrictCompExplicitIso_hom_vcomp_expand HF H F KG K G n).trans
    (congrArg (fun z => vcomp _ z (Category.id_comp (h ≫ f))
      (Category.id_comp (k ≫ g))) h23)).trans
    (restrictCompExplicitIso_hom_vcomp_step1 HF H F KG K G n)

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
  simp only [compReassocIso, Iso.trans_inv, Iso.trans_hom, Bicategory.whiskerRightIso_inv,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerLeftIso_hom,
    Iso.symm_inv, Iso.symm_hom, LooseHom.comp_def, LooseBicat.associator_hom,
    LooseBicat.associator_inv, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def, TightOp.unop_vcomp, TightOp.unop_hcomp,
    TightOp.unop_cellId, TightOp.unop_associator, TightOp.unop_associatorInv, he₁, he₂]
  -- `(op _).unop = _` and `(opLoose _).unop = _` hold definitionally in `vcomp` endpoints and
  -- frame equality proofs.
  rfl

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
  let eIso := compReassocIso (FH'.compIso H' F') (GK'.compIso K' G') (TightOp.opLoose m)
  have h1 := TightOp.unop_vcomp_inv eIso
    (vcomp
      (Restriction.ofCompanionConjoint H' ((F'.loose ⊙ TightOp.opLoose m) ⊙ G'.loose) K').cell
      (Restriction.ofCompanionConjoint F' (TightOp.opLoose m) G').cell rfl rfl)
    (Restriction.ofCompanionConjoint FH' (TightOp.opLoose m) GK').cell
    (Restriction.compOfCompanionConjointIso_hom_vcomp FH' H' F' GK' K' G' (TightOp.opLoose m))
  have hunop :
      TightOp.Cell.unop eIso.inv =
        (Extension.compOfConjointCompanionIso FH H F GK K G m).hom :=
    tightOp_unop_compReassocIso_inv
      (Companion.tightOpEquivConjoint_symm_compIso_inv FH F H)
      (Conjoint.tightOpEquivCompanion_symm_compIso_inv GK G K) m
  rw [← hunop]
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

end IsEquipment

end TauCeti
