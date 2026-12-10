/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Tight-composition calculus of restriction and extension

In an equipment `D`, restriction along `(h ≫ f, k ≫ g)` and extension along `(f ≫ h, g ≫ k)`
agree with iterated restriction and iterated extension up to canonical natural globular
isomorphisms compatible with the companion and conjoint composition comparisons (`Companion.compIso`
and `Conjoint.compIso`):

* `Restriction.compOfCompanionConjointIso` and `Extension.compOfConjointCompanionIso`: explicit
  formulas in `LooseBicat D` built from `Companion.compIso`, `Conjoint.compIso`, and the
  associators of `D`.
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

/-! ### Tight duality helpers for companion and conjoint composition -/

section TightOpCompHelpers

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private theorem tightOp_companion_comp_counit {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Conjoint f) (G : Conjoint g) :
    (((Companion.tightOpEquivConjoint g).symm G).comp
        ((Companion.tightOpEquivConjoint f).symm F)).counit =
      ((Companion.tightOpEquivConjoint (f ≫ g)).symm (F.comp G)).counit := by
  refine TightOp.cell_ext ?_
  symm
  exact PseudoDoubleCategory.vcomp_assoc F.unit (leftUnitorInv F.loose)
    (hcomp G.unit (cellId F.loose))

private theorem tightOp_conjoint_comp_counit {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Companion f) (G : Companion g) :
    (((Conjoint.tightOpEquivCompanion g).symm G).comp
        ((Conjoint.tightOpEquivCompanion f).symm F)).counit =
      ((Conjoint.tightOpEquivCompanion (f ≫ g)).symm (F.comp G)).counit := by
  refine TightOp.cell_ext ?_
  symm
  exact PseudoDoubleCategory.vcomp_assoc F.unit (rightUnitorInv F.loose)
    (hcomp (cellId F.loose) G.unit)

private theorem tightOp_companion_compIso_inv {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (FG : Conjoint (f ≫ g)) (F : Conjoint f) (G : Conjoint g) :
    TightOp.Cell.unop (((Companion.tightOpEquivConjoint (f ≫ g)).symm FG).compIso
        ((Companion.tightOpEquivConjoint g).symm G)
        ((Companion.tightOpEquivConjoint f).symm F)).inv =
      (FG.compIso F G).hom := by
  rw [Companion.compIso_inv, Companion.uniqueUpToIso_inv, Conjoint.compIso_hom]
  let FG' := (Companion.tightOpEquivConjoint (f ≫ g)).symm FG
  let FC' := (Companion.tightOpEquivConjoint (f ≫ g)).symm (F.comp G)
  let C₁ := ((Companion.tightOpEquivConjoint g).symm G).comp
    ((Companion.tightOpEquivConjoint f).symm F)
  have hhom : (FC'.uniqueUpToIso FG').hom = (C₁.uniqueUpToIso FG').hom := by
    refine Companion.eq_uniqueUpToIso_hom_of_counit C₁ FG' (FC'.uniqueUpToIso FG').hom ?_
    have hc := Companion.uniqueUpToIso_hom_vcomp_counit FC' FG'
    rw [← tightOp_companion_comp_counit] at hc
    exact hc
  rw [← hhom]
  refine Conjoint.eq_uniqueUpToIso_hom_of_counit FG (F.comp G) _ ?_
  have hu := congrArg TightOp.Cell.unop (Companion.unit_vcomp_uniqueUpToIso_hom FC' FG')
  rw [TightOp.unop_vcomp] at hu
  exact hu

private theorem tightOp_conjoint_compIso_inv {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (FG : Companion (f ≫ g)) (F : Companion f) (G : Companion g) :
    TightOp.Cell.unop (((Conjoint.tightOpEquivCompanion (f ≫ g)).symm FG).compIso
        ((Conjoint.tightOpEquivCompanion g).symm G)
        ((Conjoint.tightOpEquivCompanion f).symm F)).inv =
      (FG.compIso F G).hom := by
  rw [Conjoint.compIso_inv, Conjoint.uniqueUpToIso_inv, Companion.compIso_hom]
  let FG' := (Conjoint.tightOpEquivCompanion (f ≫ g)).symm FG
  let FC' := (Conjoint.tightOpEquivCompanion (f ≫ g)).symm (F.comp G)
  let C₁ := ((Conjoint.tightOpEquivCompanion g).symm G).comp
    ((Conjoint.tightOpEquivCompanion f).symm F)
  have hhom : (FC'.uniqueUpToIso FG').hom = (C₁.uniqueUpToIso FG').hom := by
    refine Conjoint.eq_uniqueUpToIso_hom_of_counit C₁ FG' (FC'.uniqueUpToIso FG').hom ?_
    have hc := Conjoint.uniqueUpToIso_hom_vcomp_counit FC' FG'
    rw [← tightOp_conjoint_comp_counit] at hc
    exact hc
  rw [← hhom]
  refine Companion.eq_uniqueUpToIso_hom_of_counit FG (F.comp G) _ ?_
  have hu := congrArg TightOp.Cell.unop (Conjoint.unit_vcomp_uniqueUpToIso_hom FC' FG')
  rw [TightOp.unop_vcomp] at hu
  exact hu

private theorem tightOp_unop_vcomp_inv {a b c d : D} {f : c ⟶ a} {g : d ⟶ b}
    {m' n' : Loose (op a) (op b)} {p' : Loose (op c) (op d)}
    (e : Iso (C := LooseHom (op a) (op b)) m' n')
    (α : Cell n' p' f.op g.op) (β : Cell m' p' f.op g.op)
    (h : vcomp e.hom α (Category.id_comp f.op) (Category.id_comp g.op) = β) :
    vcomp (TightOp.Cell.unop β) (TightOp.Cell.unop e.inv)
        (Category.comp_id f) (Category.comp_id g) =
      TightOp.Cell.unop α := by
  have h1 := congrArg TightOp.Cell.unop h
  simp only [TightOp.unop_vcomp] at h1
  have hinvhom : vcomp (TightOp.Cell.unop e.hom) (TightOp.Cell.unop e.inv)
      (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)) = cellId n'.unop := by
    have hi := congrArg TightOp.Cell.unop e.inv_hom_id
    simp only [LooseHom.comp_def, LooseHom.id_def, TightOp.unop_vcomp] at hi
    exact hi
  rw [← h1, PseudoDoubleCategory.vcomp_assoc (TightOp.Cell.unop α) (TightOp.Cell.unop e.hom)
    (TightOp.Cell.unop e.inv) (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b), hinvhom, PseudoDoubleCategory.vcomp_id]

end TightOpCompHelpers

/-! ### Tight-composition compatibility (choice-free) -/

section TightCompHelpers

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private abbrev companionLeftCell {a c d : D} {f : a ⟶ c} (F : Companion f) (n : Loose c d) :
    Cell (F.loose ⊙ n) n f (𝟙 d) :=
  vcomp (hcomp F.counit (cellId n)) (leftUnitor n) (Category.comp_id f) (Category.id_comp (𝟙 d))

private abbrev conjointRightCell {a b d : D} {g : b ⟶ d} (m : Loose a d) (G : Conjoint g) :
    Cell (m ⊙ G.loose) m (𝟙 a) g :=
  vcomp (hcomp (cellId m) G.counit) (rightUnitor m) (Category.id_comp (𝟙 a)) (Category.comp_id g)

private theorem associator_vcomp_ofCompanionLeft_comp {a' a c d : D}
    {h : a' ⟶ a} {f : a ⟶ c} (H : Companion h) (F : Companion f) (n : Loose c d) :
    vcomp (associator H.loose F.loose n)
        (vcomp (companionLeftCell H (F.loose ⊙ n)) (companionLeftCell F n)
          rfl (Category.id_comp (𝟙 d)))
        (Category.id_comp (h ≫ f)) (Category.id_comp (𝟙 d)) =
      companionLeftCell (H.comp F) n := by
  have hunit :
      vcomp (associator (looseId a) F.loose n) (leftUnitor (F.loose ⊙ n))
          (Category.id_comp _) (Category.id_comp _) =
        hcomp (leftUnitor F.loose) (cellId n) := by
    let a0 : LooseBicat D := ⟨a⟩; let c0 : LooseBicat D := ⟨c⟩; let d0 : LooseBicat D := ⟨d⟩
    let f0 : a0 ⟶ c0 := F.loose; let n0 : c0 ⟶ d0 := n
    have hb : (α_ (𝟙 a0) f0 n0).hom ≫ (λ_ (f0 ≫ n0)).hom = (λ_ f0).hom ▷ n0 := by bicategory
    dsimp only [Quiver.Hom, CategoryStruct.comp, CategoryStruct.id, Bicategory.homCategory,
      LooseHom.category, Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at hb
    simpa only [LooseBicat.associator_hom, LooseBicat.leftUnitor_hom,
      LooseBicat.whiskerRight_def, Globular.comp_def, Globular.whiskerRight_def,
      a0, c0, d0, f0, n0] using hb
  have h1 : companionLeftCell (H.comp F) n =
      vcomp (hcomp (vcomp (vcomp (hcomp H.counit (cellId F.loose)) (leftUnitor F.loose)
          (Category.comp_id h) (Category.comp_id (𝟙 c))) F.counit rfl (Category.comp_id (𝟙 c)))
        (cellId n)) (leftUnitor n) (Category.comp_id (h ≫ f)) (Category.comp_id (𝟙 d)) := rfl
  rw [h1,
    ← PseudoDoubleCategory.vcomp_assoc (companionLeftCell H (F.loose ⊙ n))
      (hcomp F.counit (cellId n)) (leftUnitor n) (f₁₂ := h ≫ f) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.vcomp_assoc (associator H.loose F.loose n) _ (leftUnitor n)
      (f₁₂ := h ≫ f) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.vcomp_assoc (associator H.loose F.loose n)
      (companionLeftCell H (F.loose ⊙ n)) (hcomp F.counit (cellId n))
      (f₁₂ := h) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.vcomp_assoc (associator H.loose F.loose n)
      (hcomp H.counit (cellId (F.loose ⊙ n))) (leftUnitor (F.loose ⊙ n))
      (f₁₂ := h) (g₁₂ := 𝟙 d),
    ← PseudoDoubleCategory.hcomp_cellId F.loose n,
    ← PseudoDoubleCategory.associator_naturality H.counit (cellId F.loose) (cellId n),
    PseudoDoubleCategory.vcomp_assoc _ (associator (looseId a) F.loose n)
      (leftUnitor (F.loose ⊙ n)) (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 d),
    hunit,
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id h) (hg := Category.id_comp (𝟙 c))
      (hh := Category.id_comp (𝟙 d)),
    PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.interchange (hf := rfl) (hg := Category.comp_id (𝟙 c))
      (hh := Category.id_comp (𝟙 d)),
    PseudoDoubleCategory.id_vcomp]

private theorem associatorInv_vcomp_ofConjointRight_comp {a b' b d : D}
    (m : Loose a d) {k : b' ⟶ b} {g : b ⟶ d} (K : Conjoint k) (G : Conjoint g) :
    vcomp (associatorInv m G.loose K.loose)
        (vcomp (conjointRightCell (m ⊙ G.loose) K) (conjointRightCell m G)
          (Category.id_comp (𝟙 a)) rfl)
        (Category.id_comp (𝟙 a)) (Category.id_comp (k ≫ g)) =
      conjointRightCell m (K.comp G) :=
  congrArg LooseOp.Cell.unlop
    (associator_vcomp_ofCompanionLeft_comp
      ((Companion.looseOpEquivConjoint k).symm K)
      ((Companion.looseOpEquivConjoint g).symm G)
      (LooseOp.lopLoose m))

private theorem associator_leftUnitor_ofConjointRight_mid {a c b : D}
    (m : Loose a c) {g : b ⟶ c} (G : Conjoint g) :
    vcomp (vcomp (associator (looseId a) m G.loose) (leftUnitor (m ⊙ G.loose))
        (Category.id_comp _) (Category.id_comp _))
      (conjointRightCell m G)
      (Category.id_comp (𝟙 a)) (Category.id_comp g) =
    vcomp (hcomp (cellId (looseId a ⊙ m)) G.counit)
      (vcomp (rightUnitor (looseId a ⊙ m)) (leftUnitor m)
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 c)))
      (Category.comp_id (𝟙 a)) (Category.comp_id g) := by
  have hunit :
      vcomp (associator (looseId a) m G.loose) (leftUnitor (m ⊙ G.loose))
          (Category.id_comp _) (Category.id_comp _) =
        hcomp (leftUnitor m) (cellId G.loose) := by
    let a0 : LooseBicat D := ⟨a⟩; let c0 : LooseBicat D := ⟨c⟩; let b0 : LooseBicat D := ⟨b⟩
    let m0 : a0 ⟶ c0 := m; let G0 : c0 ⟶ b0 := G.loose
    have hb : (α_ (𝟙 a0) m0 G0).hom ≫ (λ_ (m0 ≫ G0)).hom = (λ_ m0).hom ▷ G0 := by bicategory
    dsimp only [Quiver.Hom, CategoryStruct.comp, CategoryStruct.id, Bicategory.homCategory,
      LooseHom.category, Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at hb
    simpa only [LooseBicat.associator_hom, LooseBicat.leftUnitor_hom,
      LooseBicat.whiskerRight_def, Globular.comp_def, Globular.whiskerRight_def,
      a0, c0, b0, m0, G0] using hb
  rw [hunit, ← PseudoDoubleCategory.vcomp_assoc _ (hcomp (cellId m) G.counit) (rightUnitor m)
      (f₁₂ := 𝟙 a) (g₁₂ := g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.vcomp_id G.counit, ← PseudoDoubleCategory.id_vcomp (leftUnitor m),
    PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.comp_id _),
    PseudoDoubleCategory.vcomp_assoc _ (hcomp (leftUnitor m) (cellId (looseId c))) (rightUnitor m)
      (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 c),
    ← PseudoDoubleCategory.unitCell_id c, PseudoDoubleCategory.rightUnitor_naturality]
  simp only [PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.vcomp_id,
    PseudoDoubleCategory.id_vcomp]

private theorem associator_vcomp_ofCompanionLeft_ofConjointRight {a' a c b : D}
    {h : a' ⟶ a} (H : Companion h) (m : Loose a c) {g : b ⟶ c} (G : Conjoint g) :
    vcomp (associator H.loose m G.loose)
        (vcomp (companionLeftCell H (m ⊙ G.loose)) (conjointRightCell m G)
          (Category.comp_id h) (Category.id_comp g))
        (Category.id_comp h) (Category.id_comp g) =
      vcomp (conjointRightCell (H.loose ⊙ m) G) (companionLeftCell H m)
        (Category.id_comp h) (Category.comp_id g) := by
  rw [← PseudoDoubleCategory.vcomp_assoc (associator H.loose m G.loose) _
      (conjointRightCell m G) (f₁₂ := h) (g₁₂ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (associator H.loose m G.loose)
      (hcomp H.counit (cellId (m ⊙ G.loose))) (leftUnitor (m ⊙ G.loose))
      (f₁₂ := h) (g₁₂ := 𝟙 b),
    ← PseudoDoubleCategory.hcomp_cellId m G.loose,
    ← PseudoDoubleCategory.associator_naturality H.counit (cellId m) (cellId G.loose),
    PseudoDoubleCategory.vcomp_assoc _ (associator (looseId a) m G.loose)
      (leftUnitor (m ⊙ G.loose)) (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
    PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp H.counit (cellId m)) (cellId G.loose)) _
      (conjointRightCell m G) (f₂₃ := 𝟙 a) (g₂₃ := g),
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

/-- Explicit isomorphism in `LooseBicat D` comparing `(HF.loose ⊙ n) ⊙ KG.loose` with the
iterated restriction `(H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose)) ⊙ K.loose`. -/
def Restriction.compOfCompanionConjointIso {a' a c b' b d : D} {h : a' ⟶ a} {f : a ⟶ c}
    {k : b' ⟶ b} {g : b ⟶ d} (HF : Companion (h ≫ f)) (H : Companion h) (F : Companion f)
    (KG : Conjoint (k ≫ g)) (K : Conjoint k) (G : Conjoint g) (n : Loose c d) :
    Iso (C := LooseHom a' b') ((HF.loose ⊙ n) ⊙ KG.loose)
      ((H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose)) ⊙ K.loose) :=
  let H' : (⟨a'⟩ : LooseBicat D) ⟶ ⟨a⟩ := H.loose
  let F' : (⟨a⟩ : LooseBicat D) ⟶ ⟨c⟩ := F.loose
  let n' : (⟨c⟩ : LooseBicat D) ⟶ ⟨d⟩ := n
  let G' : (⟨d⟩ : LooseBicat D) ⟶ ⟨b⟩ := G.loose
  let K' : (⟨b⟩ : LooseBicat D) ⟶ ⟨b'⟩ := K.loose
  (((HF.compIso H F) ▷ᵢ n') ▷ᵢ KG.loose) ≪≫
    (((H' ≫ F') ≫ n') ◁ᵢ (KG.compIso K G)) ≪≫
    ((α_ H' F' n') ▷ᵢ (G' ≫ K')) ≪≫
    (α_ (H' ≫ (F' ≫ n')) G' K').symm ≪≫
    ((α_ H' (F' ≫ n') G') ▷ᵢ K')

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

private theorem restrictCompExplicitIso_hom_vcomp_step2 {a' a c b' b d : D} {h : a' ⟶ a}
    {f : a ⟶ c} {k : b' ⟶ b} {g : b ⟶ d} (H : Companion h) (F : Companion f)
    (K : Conjoint k) (G : Conjoint g) (n : Loose c d) :
    vcomp (hcomp (associator H.loose (F.loose ⊙ n) G.loose) (cellId K.loose))
        (vcomp (conjointRightCell (H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose)) K)
          (vcomp (companionLeftCell H ((F.loose ⊙ n) ⊙ G.loose))
            (vcomp (conjointRightCell (F.loose ⊙ n) G) (companionLeftCell F n)
              (Category.id_comp f) (Category.comp_id g))
            rfl (Category.id_comp g))
          (Category.id_comp (h ≫ f)) rfl)
        (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
      vcomp (conjointRightCell ((H.loose ⊙ (F.loose ⊙ n)) ⊙ G.loose) K)
        (vcomp (conjointRightCell (H.loose ⊙ (F.loose ⊙ n)) G)
          (vcomp (companionLeftCell H (F.loose ⊙ n)) (companionLeftCell F n)
            rfl (Category.id_comp (𝟙 d)))
          (Category.id_comp (h ≫ f)) (Category.comp_id g))
        (Category.id_comp (h ≫ f)) rfl := by
  rw [← PseudoDoubleCategory.vcomp_assoc _ _
      (vcomp (companionLeftCell H _) _ rfl (Category.id_comp g)) (f₁₂ := 𝟙 a') (g₁₂ := k),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (associator H.loose (F.loose ⊙ n) G.loose)
        (cellId K.loose))
      (hcomp (cellId (H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose))) K.counit)
      (rightUnitor (H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose))) (f₁₂ := 𝟙 a') (g₁₂ := k),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]
  conv_lhs =>
    rw [← PseudoDoubleCategory.vcomp_id K.counit,
      ← PseudoDoubleCategory.id_vcomp (associator H.loose (F.loose ⊙ n) G.loose),
      PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.comp_id _)]
  rw [PseudoDoubleCategory.vcomp_assoc _ (hcomp (associator H.loose (F.loose ⊙ n) G.loose)
      (cellId (looseId b))) (rightUnitor (H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose)))
      (f₂₃ := 𝟙 a') (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.unitCell_id b, PseudoDoubleCategory.rightUnitor_naturality,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId _) K.counit) (rightUnitor _)
      (associator H.loose (F.loose ⊙ n) G.loose) (f₁₂ := 𝟙 a') (g₁₂ := k)
      (f₂₃ := 𝟙 a') (g₂₃ := 𝟙 b),
    PseudoDoubleCategory.vcomp_assoc (conjointRightCell _ K)
      (associator H.loose (F.loose ⊙ n) G.loose) _ (f₂₃ := h ≫ f) (g₂₃ := g),
    ← PseudoDoubleCategory.vcomp_assoc (companionLeftCell H ((F.loose ⊙ n) ⊙ G.loose))
      (conjointRightCell (F.loose ⊙ n) G) (companionLeftCell F n) (f₁₂ := h) (g₁₂ := g)]
  refine congrArg (fun z => vcomp (conjointRightCell ((H.loose ⊙ (F.loose ⊙ n)) ⊙ G.loose) K)
    z (Category.id_comp (h ≫ f)) rfl) ?_
  rw [← PseudoDoubleCategory.vcomp_assoc (associator H.loose (F.loose ⊙ n) G.loose) _
      (companionLeftCell F n) (f₁₂ := h) (g₁₂ := g)]
  exact (congrArg (fun z => vcomp z (companionLeftCell F n) rfl (Category.comp_id g))
    (associator_vcomp_ofCompanionLeft_ofConjointRight H (F.loose ⊙ n) G)).trans
    (PseudoDoubleCategory.vcomp_assoc (conjointRightCell (H.loose ⊙ (F.loose ⊙ n)) G)
      (companionLeftCell H (F.loose ⊙ n)) (companionLeftCell F n)
      (f₁₂ := h) (g₁₂ := g) (f₂₃ := h ≫ f) (g₂₃ := 𝟙 d))

private theorem restrictCompExplicitIso_hom_vcomp_step3_aux {a' a c b' b d : D} {h : a' ⟶ a}
    {f : a ⟶ c} {k : b' ⟶ b} {g : b ⟶ d} (H : Companion h) (F : Companion f)
    (K : Conjoint k) (G : Conjoint g) (n : Loose c d) :
    vcomp (hcomp (associator H.loose F.loose n) (cellId (K.comp G).loose))
        (vcomp (conjointRightCell (H.loose ⊙ (F.loose ⊙ n)) (K.comp G))
          (vcomp (companionLeftCell H (F.loose ⊙ n)) (companionLeftCell F n)
            rfl (Category.id_comp (𝟙 d)))
          (Category.id_comp (h ≫ f)) (Category.comp_id (k ≫ g)))
        (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
      vcomp (conjointRightCell ((H.loose ⊙ F.loose) ⊙ n) (K.comp G))
        (vcomp (associator H.loose F.loose n)
          (vcomp (companionLeftCell H (F.loose ⊙ n)) (companionLeftCell F n)
            rfl (Category.id_comp (𝟙 d)))
          (Category.id_comp (h ≫ f)) (Category.id_comp (𝟙 d)))
        (Category.id_comp (h ≫ f)) (Category.comp_id (k ≫ g)) := by
  rw [← PseudoDoubleCategory.vcomp_assoc (hcomp (associator H.loose F.loose n)
        (cellId (K.comp G).loose))
      (conjointRightCell (H.loose ⊙ (F.loose ⊙ n)) (K.comp G)) _ (f₁₂ := 𝟙 a') (g₁₂ := k ≫ g),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (associator H.loose F.loose n)
        (cellId (K.comp G).loose))
      (hcomp (cellId (H.loose ⊙ (F.loose ⊙ n))) (K.comp G).counit)
      (rightUnitor (H.loose ⊙ (F.loose ⊙ n))) (f₁₂ := 𝟙 a') (g₁₂ := k ≫ g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]
  conv_lhs =>
    rw [← PseudoDoubleCategory.vcomp_id (K.comp G).counit,
      ← PseudoDoubleCategory.id_vcomp (associator H.loose F.loose n),
      PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.comp_id _)]
  rw [PseudoDoubleCategory.vcomp_assoc _ (hcomp (associator H.loose F.loose n)
      (cellId (looseId d))) (rightUnitor (H.loose ⊙ (F.loose ⊙ n)))
      (f₂₃ := 𝟙 a') (g₂₃ := 𝟙 d),
    ← PseudoDoubleCategory.unitCell_id d, PseudoDoubleCategory.rightUnitor_naturality,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId ((H.loose ⊙ F.loose) ⊙ n))
      (K.comp G).counit) (rightUnitor ((H.loose ⊙ F.loose) ⊙ n))
      (associator H.loose F.loose n) (f₁₂ := 𝟙 a') (g₁₂ := k ≫ g),
    PseudoDoubleCategory.vcomp_assoc (conjointRightCell ((H.loose ⊙ F.loose) ⊙ n) (K.comp G))
      (associator H.loose F.loose n) _ (f₂₃ := h ≫ f) (g₂₃ := 𝟙 d)]

private theorem restrictCompExplicitIso_hom_vcomp_step3_h1 {a' a c b' b d : D} {h : a' ⟶ a}
    {f : a ⟶ c} {k : b' ⟶ b} {g : b ⟶ d} (H : Companion h) (F : Companion f)
    (K : Conjoint k) (G : Conjoint g) (n : Loose c d) :
    vcomp
        (vcomp (hcomp (associator H.loose F.loose n) (cellId (G.loose ⊙ K.loose)))
          (associatorInv (H.loose ⊙ (F.loose ⊙ n)) G.loose K.loose)
          (Category.id_comp _) (Category.id_comp _))
        (vcomp (conjointRightCell ((H.loose ⊙ (F.loose ⊙ n)) ⊙ G.loose) K)
          (vcomp (conjointRightCell (H.loose ⊙ (F.loose ⊙ n)) G)
            (vcomp (companionLeftCell H (F.loose ⊙ n)) (companionLeftCell F n)
              rfl (Category.id_comp (𝟙 d)))
            (Category.id_comp (h ≫ f)) (Category.comp_id g))
          (Category.id_comp (h ≫ f)) rfl)
        (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
      vcomp (hcomp (associator H.loose F.loose n) (cellId (K.comp G).loose))
        (vcomp (conjointRightCell (H.loose ⊙ (F.loose ⊙ n)) (K.comp G))
          (vcomp (companionLeftCell H (F.loose ⊙ n)) (companionLeftCell F n)
            rfl (Category.id_comp (𝟙 d)))
          (Category.id_comp (h ≫ f)) (Category.comp_id (k ≫ g)))
        (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) := by
  have h1 :
      vcomp
          (vcomp (hcomp (associator H.loose F.loose n) (cellId (G.loose ⊙ K.loose)))
            (associatorInv (H.loose ⊙ (F.loose ⊙ n)) G.loose K.loose)
            (Category.id_comp _) (Category.id_comp _))
          (vcomp (conjointRightCell ((H.loose ⊙ (F.loose ⊙ n)) ⊙ G.loose) K)
            (vcomp (conjointRightCell (H.loose ⊙ (F.loose ⊙ n)) G)
              (vcomp (companionLeftCell H (F.loose ⊙ n)) (companionLeftCell F n)
                rfl (Category.id_comp (𝟙 d)))
              (Category.id_comp (h ≫ f)) (Category.comp_id g))
            (Category.id_comp (h ≫ f)) rfl)
          (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
        vcomp (hcomp (associator H.loose F.loose n) (cellId (G.loose ⊙ K.loose)))
          (vcomp (conjointRightCell (H.loose ⊙ (F.loose ⊙ n)) (K.comp G))
            (vcomp (companionLeftCell H (F.loose ⊙ n)) (companionLeftCell F n)
              rfl (Category.id_comp (𝟙 d)))
            (Category.id_comp (h ≫ f)) (Category.comp_id (k ≫ g)))
          (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) := by
    rw [PseudoDoubleCategory.vcomp_assoc (hcomp (associator H.loose F.loose n)
          (cellId (G.loose ⊙ K.loose)))
        (associatorInv (H.loose ⊙ (F.loose ⊙ n)) G.loose K.loose) _
        (f₂₃ := h ≫ f) (g₂₃ := k ≫ g),
      ← PseudoDoubleCategory.vcomp_assoc (conjointRightCell _ K) (conjointRightCell _ G) _
        (f₁₂ := 𝟙 a') (g₁₂ := k ≫ g) (f₂₃ := h ≫ f) (g₂₃ := g),
      ← PseudoDoubleCategory.vcomp_assoc (associatorInv (H.loose ⊙ (F.loose ⊙ n)) G.loose K.loose)
        (vcomp (conjointRightCell _ K) (conjointRightCell _ G) (Category.id_comp _) rfl) _
        (f₁₂ := 𝟙 a') (g₁₂ := k ≫ g) (f₂₃ := h ≫ f) (g₂₃ := k ≫ g)]
    exact congrArg (fun z => vcomp (hcomp (associator H.loose F.loose n)
        (cellId (G.loose ⊙ K.loose)))
      (vcomp z (vcomp (companionLeftCell H (F.loose ⊙ n)) (companionLeftCell F n)
        rfl (Category.id_comp (𝟙 d))) (Category.id_comp (h ≫ f)) (Category.comp_id (k ≫ g)))
      (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)))
      (associatorInv_vcomp_ofConjointRight_comp (H.loose ⊙ (F.loose ⊙ n)) K G)
  exact h1.trans rfl

private theorem restrictCompExplicitIso_hom_vcomp_step3 {a' a c b' b d : D} {h : a' ⟶ a}
    {f : a ⟶ c} {k : b' ⟶ b} {g : b ⟶ d} (H : Companion h) (F : Companion f)
    (K : Conjoint k) (G : Conjoint g) (n : Loose c d) :
    vcomp
        (vcomp (hcomp (associator H.loose F.loose n) (cellId (G.loose ⊙ K.loose)))
          (associatorInv (H.loose ⊙ (F.loose ⊙ n)) G.loose K.loose)
          (Category.id_comp _) (Category.id_comp _))
        (vcomp (conjointRightCell ((H.loose ⊙ (F.loose ⊙ n)) ⊙ G.loose) K)
          (vcomp (conjointRightCell (H.loose ⊙ (F.loose ⊙ n)) G)
            (vcomp (companionLeftCell H (F.loose ⊙ n)) (companionLeftCell F n)
              rfl (Category.id_comp (𝟙 d)))
            (Category.id_comp (h ≫ f)) (Category.comp_id g))
          (Category.id_comp (h ≫ f)) rfl)
        (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
      (Restriction.ofCompanionConjoint (H.comp F) n (K.comp G)).cell :=
  (restrictCompExplicitIso_hom_vcomp_step3_h1 H F K G n).trans
    ((restrictCompExplicitIso_hom_vcomp_step3_aux H F K G n).trans
      (congrArg (fun z => vcomp (conjointRightCell ((H.loose ⊙ F.loose) ⊙ n) (K.comp G)) z _ _)
        (associator_vcomp_ofCompanionLeft_comp H F n)))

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
  simp only [Restriction.compOfCompanionConjointIso, Iso.trans_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom, Iso.symm_hom,
    LooseHom.comp_def, LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def]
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
            (vcomp (conjointRightCell (H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose)) K)
              (vcomp (companionLeftCell H ((F.loose ⊙ n) ⊙ G.loose))
                (vcomp (conjointRightCell (F.loose ⊙ n) G) (companionLeftCell F n)
                  (Category.id_comp f) (Category.comp_id g))
                rfl (Category.id_comp g))
              (Category.id_comp (h ≫ f)) rfl)
            (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)))
          (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)))
        (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) := by
  have hmid :
      vcomp (Restriction.ofCompanionConjoint H ((F.loose ⊙ n) ⊙ G.loose) K).cell
          (Restriction.ofCompanionConjoint F n G).cell rfl rfl =
        vcomp (conjointRightCell (H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose)) K)
          (vcomp (companionLeftCell H ((F.loose ⊙ n) ⊙ G.loose))
            (vcomp (conjointRightCell (F.loose ⊙ n) G) (companionLeftCell F n)
              (Category.id_comp f) (Category.comp_id g))
            rfl (Category.id_comp g))
          (Category.id_comp (h ≫ f)) rfl :=
    PseudoDoubleCategory.vcomp_assoc
      (conjointRightCell (H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose)) K)
      (companionLeftCell H ((F.loose ⊙ n) ⊙ G.loose))
      (vcomp (conjointRightCell (F.loose ⊙ n) G) (companionLeftCell F n)
        (Category.id_comp f) (Category.comp_id g))
  refine (congrArg (fun z => vcomp (Restriction.compOfCompanionConjointIso HF H F KG K G n).hom
    z (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g))) hmid).trans ?_
  rw [restrictCompExplicitIso_hom_eq,
    PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 b')
      (f₂₃ := h ≫ f) (g₂₃ := k ≫ g)]
  exact congrArg (fun z => vcomp _ z (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)))
    (PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 b')
      (f₂₃ := h ≫ f) (g₂₃ := k ≫ g))

private theorem restrictCompExplicitIso_hom_vcomp {a' a c b' b d : D} {h : a' ⟶ a} {f : a ⟶ c}
    {k : b' ⟶ b} {g : b ⟶ d} (HF : Companion (h ≫ f)) (H : Companion h) (F : Companion f)
    (KG : Conjoint (k ≫ g)) (K : Conjoint k) (G : Conjoint g) (n : Loose c d) :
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
            (vcomp (conjointRightCell (H.loose ⊙ ((F.loose ⊙ n) ⊙ G.loose)) K)
              (vcomp (companionLeftCell H ((F.loose ⊙ n) ⊙ G.loose))
                (vcomp (conjointRightCell (F.loose ⊙ n) G) (companionLeftCell F n)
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

/-- Explicit isomorphism in `LooseBicat D` comparing `(FH.loose ⊙ m) ⊙ GK.loose` with the
iterated extension `(H.loose ⊙ ((F.loose ⊙ m) ⊙ G.loose)) ⊙ K.loose`. -/
def Extension.compOfConjointCompanionIso {a c e b d e' : D} {f : a ⟶ c} {h : c ⟶ e}
    {g : b ⟶ d} {k : d ⟶ e'} (FH : Conjoint (f ≫ h)) (H : Conjoint h) (F : Conjoint f)
    (GK : Companion (g ≫ k)) (K : Companion k) (G : Companion g) (m : Loose a b) :
    Iso (C := LooseHom e e') ((FH.loose ⊙ m) ⊙ GK.loose)
      ((H.loose ⊙ ((F.loose ⊙ m) ⊙ G.loose)) ⊙ K.loose) :=
  let H' : (⟨e⟩ : LooseBicat D) ⟶ ⟨c⟩ := H.loose
  let F' : (⟨c⟩ : LooseBicat D) ⟶ ⟨a⟩ := F.loose
  let m' : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩ := m
  let G' : (⟨b⟩ : LooseBicat D) ⟶ ⟨d⟩ := G.loose
  let K' : (⟨d⟩ : LooseBicat D) ⟶ ⟨e'⟩ := K.loose
  (((FH.compIso F H) ▷ᵢ m') ▷ᵢ GK.loose) ≪≫
    (((H' ≫ F') ≫ m') ◁ᵢ (GK.compIso G K)) ≪≫
    ((α_ H' F' m') ▷ᵢ (G' ≫ K')) ≪≫
    (α_ (H' ≫ (F' ≫ m')) G' K').symm ≪≫
    ((α_ H' (F' ≫ m') G') ▷ᵢ K')

private theorem extendCompExplicitIso_hom_unop_eq {a c e b d e' : D} {f : a ⟶ c} {h : c ⟶ e}
    {g : b ⟶ d} {k : d ⟶ e'} (FH : Conjoint (f ≫ h)) (H : Conjoint h) (F : Conjoint f)
    (GK : Companion (g ≫ k)) (K : Companion k) (G : Companion g) (m : Loose a b) :
    TightOp.Cell.unop (Restriction.compOfCompanionConjointIso
        ((Companion.tightOpEquivConjoint (f ≫ h)).symm FH)
        ((Companion.tightOpEquivConjoint h).symm H)
        ((Companion.tightOpEquivConjoint f).symm F)
        ((Conjoint.tightOpEquivCompanion (g ≫ k)).symm GK)
        ((Conjoint.tightOpEquivCompanion k).symm K)
        ((Conjoint.tightOpEquivCompanion g).symm G)
        (TightOp.opLoose m)).inv =
      (Extension.compOfConjointCompanionIso FH H F GK K G m).hom := by
  simp only [Restriction.compOfCompanionConjointIso, Extension.compOfConjointCompanionIso,
    Iso.trans_inv, Iso.trans_hom, Bicategory.whiskerRightIso_inv, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_inv, Bicategory.whiskerLeftIso_hom, Iso.symm_inv, Iso.symm_hom,
    LooseHom.comp_def, LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def,
    TightOp.unop_vcomp, TightOp.unop_hcomp, TightOp.unop_cellId,
    TightOp.unop_associator, TightOp.unop_associatorInv,
    tightOp_companion_compIso_inv, tightOp_conjoint_compIso_inv]
  dsimp only [Quiver.Hom, CategoryStruct.comp, CategoryStruct.id, Bicategory.homCategory,
    LooseHom.category, Bicategory.toCategoryStruct, LooseBicat.categoryStruct]
  rfl

private theorem extendCompExplicitIso_vcomp_hom {a c e b d e' : D} {f : a ⟶ c} {h : c ⟶ e}
    {g : b ⟶ d} {k : d ⟶ e'} (FH : Conjoint (f ≫ h)) (H : Conjoint h) (F : Conjoint f)
    (GK : Companion (g ≫ k)) (K : Companion k) (G : Companion g) (m : Loose a b) :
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
  have h1 := tightOp_unop_vcomp_inv eIso
    (vcomp
      (Restriction.ofCompanionConjoint H' ((F'.loose ⊙ TightOp.opLoose m) ⊙ G'.loose) K').cell
      (Restriction.ofCompanionConjoint F' (TightOp.opLoose m) G').cell rfl rfl)
    (Restriction.ofCompanionConjoint FH' (TightOp.opLoose m) GK').cell
    (restrictCompExplicitIso_hom_vcomp FH' H' F' GK' K' G' (TightOp.opLoose m))
  rw [← extendCompExplicitIso_hom_unop_eq]
  exact h1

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
  exact (restrictCompExplicitIso_hom_vcomp (Companion.choose (h ≫ f)) (Companion.choose h)
    (Companion.choose f) (Conjoint.choose (k ≫ g)) (Conjoint.choose k) (Conjoint.choose g) n).symm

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
  exact (extendCompExplicitIso_vcomp_hom (Conjoint.choose (f ≫ h)) (Conjoint.choose h)
    (Conjoint.choose f) (Companion.choose (g ≫ k)) (Companion.choose k) (Companion.choose g) m).symm

end TightComp

end IsEquipment

end TauCeti
